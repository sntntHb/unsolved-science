/- ===== Module: ASMS_Defs.lean ===== -/
/-!
# Core Definitions for Abe (1994), Conjecture 2.12 (ASMS)

Pure `Init`-only Lean 4 (`v4.36.0`) formalization of:
- General magic squares `GMS(k)`
- Centered magic squares `MS(n)` over `[-(n^2-1)/2, (n^2-1)/2]`
- Normal magic squares `NormalMS(n)` over `[1, n^2]`
- Magic squares with all subsquares of possible orders `ASMS(n)` (both centered and normal)
- Equivalence: shifting a centered `ASMS(n)` by `+(n^2+1)/2` yields a normal `ASMS(n)` over `[1, n^2]`.
-/

namespace AbeASMS

/-- Sum of `f 0 + f 1 + ... + f (k - 1)`. -/
def finSum : (k : Nat) → (Fin k → Int) → Int
  | 0, _ => 0
  | k + 1, f => finSum k (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨k, Nat.lt_succ_self k⟩

theorem finSum_congr {k : Nat} {f g : Fin k → Int} (h : ∀ i, f i = g i) :
    finSum k f = finSum k g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), h ⟨k, Nat.lt_succ_self k⟩]

theorem finSum_add {k : Nat} (f g : Fin k → Int) :
    finSum k (fun i => f i + g i) = finSum k f + finSum k g := by
  induction k with
  | zero => simp [finSum]
  | succ k ih =>
    simp only [finSum]
    rw [ih]
    omega

theorem finSum_const {k : Nat} (c : Int) :
    finSum k (fun _ => c) = (k : Int) * c := by
  induction k with
  | zero => simp [finSum]
  | succ k ih =>
    simp only [finSum]
    rw [ih]
    have : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
    rw [this, Int.add_mul, Int.one_mul]

theorem finSum_neg {k : Nat} (f : Fin k → Int) :
    finSum k (fun i => -f i) = -finSum k f := by
  induction k with
  | zero => simp [finSum]
  | succ k ih =>
    simp only [finSum]
    rw [ih]
    omega

theorem finSum_zero {k : Nat} : finSum k (fun _ => 0) = 0 := by
  rw [finSum_const]
  simp

/-- A `k × k` integer matrix is a General Magic Square `GMS(k)` with magic sum `S`. -/
def IsGMSWith (k : Nat) (M : Fin k → Fin k → Int) (S : Int) : Prop :=
  (∀ i : Fin k, finSum k (fun j => M i j) = S) ∧
  (∀ j : Fin k, finSum k (fun i => M i j) = S) ∧
  (finSum k (fun i => M i i) = S) ∧
  (finSum k (fun i => M i ⟨k - 1 - i.val, by omega⟩) = S)

/-- A `k × k` integer matrix is a General Magic Square `GMS(k)`. -/
def IsGMS (k : Nat) (M : Fin k → Fin k → Int) : Prop :=
  ∃ S : Int, IsGMSWith k M S

/-- Contiguous `k × k` submatrix of `M` with top-left corner `(r0, c0)`. -/
def submatrix {n k : Nat} (M : Fin n → Fin n → Int) (r0 c0 : Nat)
    (hr : r0 + k ≤ n) (hc : c0 + k ≤ n) : Fin k → Fin k → Int :=
  fun i j => M ⟨r0 + i.val, by omega⟩ ⟨c0 + j.val, by omega⟩

/-- `M` contains a contiguous `k × k` general magic subsquare `GMS(k)`. -/
def HasSubsquare (n k : Nat) (M : Fin n → Fin n → Int) : Prop :=
  ∃ (r0 c0 : Nat) (hr : r0 + k ≤ n) (hc : c0 + k ≤ n),
    IsGMS k (submatrix M r0 c0 hr hc)

/-- `M` is a bijection between `Fin n × Fin n` and the integer interval `[lo, hi]`. -/
def IsBijectionOntoRange (n : Nat) (M : Fin n → Fin n → Int) (lo hi : Int) : Prop :=
  (∀ i j : Fin n, lo ≤ M i j ∧ M i j ≤ hi) ∧
  (∀ i1 j1 i2 j2 : Fin n, M i1 j1 = M i2 j2 → i1 = i2 ∧ j1 = j2) ∧
  (∀ v : Int, lo ≤ v → v ≤ hi → ∃ i j : Fin n, M i j = v)

/-- Centered magic square `MS(n)` over `[-(n^2-1)/2, (n^2-1)/2]` (for odd `n`). -/
def IsCenteredMS (n : Nat) (M : Fin n → Fin n → Int) : Prop :=
  let lam : Int := ((n * n - 1) / 2 : Nat)
  IsGMSWith n M 0 ∧ IsBijectionOntoRange n M (-lam) lam

/-- Normal magic square `MS(n)` over `[1, n^2]`. -/
def IsNormalMS (n : Nat) (M : Fin n → Fin n → Int) : Prop :=
  IsGMS n M ∧ IsBijectionOntoRange n M 1 (n * n : Nat)

/-- Centered `ASMS(n)`: centered `MS(n)` containing a contiguous `GMS(k)` for every `3 ≤ k ≤ n - 2`. -/
def IsCenteredASMS (n : Nat) (M : Fin n → Fin n → Int) : Prop :=
  IsCenteredMS n M ∧ ∀ k : Nat, 3 ≤ k → k ≤ n - 2 → HasSubsquare n k M

/-- Normal `ASMS(n)`: normal `MS(n)` over `[1, n^2]` containing a contiguous `GMS(k)` for every `3 ≤ k ≤ n - 2`. -/
def IsNormalASMS (n : Nat) (M : Fin n → Fin n → Int) : Prop :=
  IsNormalMS n M ∧ ∀ k : Nat, 3 ≤ k → k ≤ n - 2 → HasSubsquare n k M

/-- Shifting every entry of a `GMS(k)` by a constant `c` preserves `IsGMS k`. -/
theorem isGMS_shift {k : Nat} {M : Fin k → Fin k → Int} (h : IsGMS k M) (c : Int) :
    IsGMS k (fun i j => M i j + c) := by
  rcases h with ⟨S, hr, hc, hd1, hd2⟩
  refine ⟨S + (k : Int) * c, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [finSum_add, hr i, finSum_const]
  · intro j
    rw [finSum_add, hc j, finSum_const]
  · rw [finSum_add, hd1, finSum_const]
  · rw [finSum_add, hd2, finSum_const]

/-- Any centered `ASMS(n)` for odd `n` yields a normal `ASMS(n)` over `[1, n^2]` by adding `(n^2+1)/2`. -/
theorem centered_to_normal_ASMS {n : Nat} (hodd : n % 2 = 1) {M : Fin n → Fin n → Int}
    (h : IsCenteredASMS n M) :
    IsNormalASMS n (fun i j => M i j + (((n * n + 1) / 2 : Nat) : Int)) := by
  have hnn_odd : (n * n) % 2 = 1 := by
    rw [Nat.mul_mod, hodd]
  have hshift_eq : (((n * n + 1) / 2 : Nat) : Int) = (((n * n - 1) / 2 : Nat) : Int) + 1 := by
    omega
  have hhi_eq : (((n * n - 1) / 2 : Nat) : Int) + (((n * n + 1) / 2 : Nat) : Int) = ((n * n : Nat) : Int) := by
    omega
  rcases h with ⟨⟨hgms, hbounds, hinj, hsurj⟩, hsub⟩
  refine ⟨⟨isGMS_shift ⟨0, hgms⟩ _, ?_, ?_, ?_⟩, ?_⟩
  · intro i j
    dsimp only
    have ⟨hlo, hhi⟩ := hbounds i j
    omega
  · intro i1 j1 i2 j2 heq
    dsimp only at heq
    apply hinj i1 j1 i2 j2
    omega
  · intro v hv1 hv2
    let shift : Int := (((n * n + 1) / 2 : Nat) : Int)
    have hlo : -(((n * n - 1) / 2 : Nat) : Int) ≤ v - shift := by omega
    have hhi : v - shift ≤ (((n * n - 1) / 2 : Nat) : Int) := by omega
    rcases hsurj (v - shift) hlo hhi with ⟨i, j, hij⟩
    exact ⟨i, j, by dsimp only; omega⟩
  · intro k hk1 hk2
    rcases hsub k hk1 hk2 with ⟨r0, c0, hr, hc, hgk⟩
    refine ⟨r0, c0, hr, hc, ?_⟩
    exact isGMS_shift hgk _

end AbeASMS

/- ===== Module: ASMS_Small.lean ===== -/
/-!
# Small Odd Orders for Abe (1994), Conjecture 2.12: n ∈ {5, 7, 9, 11, 13, 15, 17, 19}

Pure `Init`-only Lean 4 (`v4.36.0`) kernel-verified proofs of `∃ M, IsCenteredASMS n M`
for all eight small odd orders `n ∈ {5, 7, 9, 11, 13, 15, 17, 19}`.
-/

namespace AbeASMS

/-- Complete binary tree for O(log N) kernel lookup. -/
inductive BTree (α : Type) where
  | leaf (v : α)
  | node (l r : BTree α)

def BTree.get {α : Type} : BTree α → Nat → α
  | .leaf v, _ => v
  | .node l r, idx =>
    if idx % 2 == 0 then l.get (idx / 2) else r.get (idx / 2)

def allRangePow2 : Nat → Nat → Nat → (Nat → Bool) → Bool
  | 0, lo, lim, p => if lo < lim then p lo else true
  | d + 1, lo, lim, p =>
    allRangePow2 d lo lim p && allRangePow2 d (lo + 2 ^ d) lim p

theorem allRangePow2_iff (d lo lim : Nat) (p : Nat → Bool) :
    allRangePow2 d lo lim p = true ↔ ∀ i, lo ≤ i → i < lo + 2 ^ d → i < lim → p i = true := by
  induction d generalizing lo with
  | zero =>
    simp only [allRangePow2, Nat.pow_zero]
    constructor
    · intro h i h1 h2 h3
      have : i = lo := by omega
      subst this
      simp [h3] at h
      exact h
    · intro h
      by_cases hlt : lo < lim
      · simp [hlt]; exact h lo (by omega) (by omega) hlt
      · simp [hlt]
  | succ d ih =>
    simp only [allRangePow2, Bool.and_eq_true, ih]
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by
      rw [Nat.pow_succ]; omega
    constructor
    · intro ⟨hl, hr⟩ i hi1 hi2 hi3
      by_cases hlt : i < lo + 2 ^ d
      · exact hl i hi1 hlt hi3
      · exact hr i (by omega) (by omega) hi3
    · intro h
      exact ⟨fun i h1 h2 h3 => h i h1 (by omega) h3,
             fun i h1 h2 h3 => h i (by omega) (by omega) h3⟩

def allRange (m : Nat) (p : Nat → Bool) : Bool :=
  allRangePow2 9 0 m p

theorem allRange_iff (m : Nat) (hm : m ≤ 512) (p : Nat → Bool) :
    allRange m p = true ↔ ∀ i, i < m → p i = true := by
  simp only [allRange, allRangePow2_iff]
  constructor
  · intro h i hi; exact h i (Nat.zero_le _) (by omega) hi
  · intro h i _ _ hi; exact h i hi

def sumRange : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | k + 1, f => sumRange k f + f k

theorem finSum_eq_sumRange (k : Nat) (f : Nat → Int) :
    finSum k (fun i => f i.val) = sumRange k f := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [finSum, sumRange]
    rw [ih]

def matFnT (n : Nat) (M : BTree Int) : Fin n → Fin n → Int :=
  fun i j => M.get (i.val * n + j.val)

def checkGMSWithT (n k r0 c0 : Nat) (M : BTree Int) (S : Int) : Bool :=
  decide (r0 + k ≤ n) &&
  decide (c0 + k ≤ n) &&
  decide (k ≤ 512) &&
  allRange k (fun i => sumRange k (fun j => M.get ((r0 + i) * n + (c0 + j))) == S) &&
  allRange k (fun j => sumRange k (fun i => M.get ((r0 + i) * n + (c0 + j))) == S) &&
  (sumRange k (fun i => M.get ((r0 + i) * n + (c0 + i))) == S) &&
  (sumRange k (fun i => M.get ((r0 + i) * n + (c0 + (k - 1 - i)))) == S)

theorem checkGMSWithT_sound (n k r0 c0 : Nat) (M : BTree Int) (S : Int)
    (h : checkGMSWithT n k r0 c0 M S = true) :
    ∃ (hr : r0 + k ≤ n) (hc : c0 + k ≤ n),
      IsGMSWith k (submatrix (matFnT n M) r0 c0 hr hc) S := by
  simp only [checkGMSWithT, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨hr, hc⟩, hk512⟩, hrows⟩, hcols⟩, hd1⟩, hd2⟩
  rw [allRange_iff k hk512] at hrows hcols
  refine ⟨hr, hc, ?_, ?_, ?_, ?_⟩
  · intro i
    have h1 := finSum_eq_sumRange k (fun j => M.get ((r0 + i.val) * n + (c0 + j)))
    exact h1.trans (beq_iff_eq.mp (hrows i.val i.isLt))
  · intro j
    have h1 := finSum_eq_sumRange k (fun i => M.get ((r0 + i) * n + (c0 + j.val)))
    exact h1.trans (beq_iff_eq.mp (hcols j.val j.isLt))
  · have h1 := finSum_eq_sumRange k (fun i => M.get ((r0 + i) * n + (c0 + i)))
    exact h1.trans hd1
  · have h1 := finSum_eq_sumRange k (fun i => M.get ((r0 + i) * n + (c0 + (k - 1 - i))))
    exact h1.trans hd2

def checkBijectionT (n : Nat) (M : BTree Int) (inv : BTree Nat) : Bool :=
  let lam : Int := ((n * n - 1) / 2 : Nat)
  decide (n % 2 = 1) &&
  decide (n ≥ 1) &&
  decide (n * n ≤ 512) &&
  allRange (n * n) (fun idx =>
    let p := inv.get idx
    decide (p < n * n) && (M.get p == (idx : Int) - lam)) &&
  allRange (n * n) (fun p =>
    let v := M.get p
    decide (-lam ≤ v) && decide (v ≤ lam) && (inv.get (Int.toNat (v + lam)) == p))

theorem checkBijectionT_sound (n : Nat) (M : BTree Int) (inv : BTree Nat)
    (h : checkBijectionT n M inv = true) :
    IsBijectionOntoRange n (matFnT n M) (-(((n * n - 1) / 2 : Nat) : Int)) (((n * n - 1) / 2 : Nat) : Int) := by
  simp only [checkBijectionT, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨hodd, hge1⟩, hnn512⟩, hsurj⟩, hinj⟩
  rw [allRange_iff (n * n) hnn512] at hsurj hinj
  let lam : Int := ((n * n - 1) / 2 : Nat)
  have hnn_odd : (n * n) % 2 = 1 := by rw [Nat.mul_mod, hodd]
  have h2lam : 2 * lam + 1 = (n * n : Int) := by omega
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    have hp : i.val * n + j.val < n * n := by
      have : i.val * n + j.val < (i.val + 1) * n := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      exact Nat.lt_of_lt_of_le this (Nat.mul_le_mul_right n i.isLt)
    have h1 := hinj (i.val * n + j.val) hp
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
    exact ⟨h1.1.1, h1.1.2⟩
  · intro i1 j1 i2 j2 heq
    have hp1 : i1.val * n + j1.val < n * n := by
      have : i1.val * n + j1.val < (i1.val + 1) * n := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      exact Nat.lt_of_lt_of_le this (Nat.mul_le_mul_right n i1.isLt)
    have hp2 : i2.val * n + j2.val < n * n := by
      have : i2.val * n + j2.val < (i2.val + 1) * n := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      exact Nat.lt_of_lt_of_le this (Nat.mul_le_mul_right n i2.isLt)
    have h1 := hinj (i1.val * n + j1.val) hp1
    have h2 := hinj (i2.val * n + j2.val) hp2
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1 h2
    dsimp only [matFnT] at heq
    have h1' := h1.2
    rw [heq] at h1'
    have hpeq : i1.val * n + j1.val = i2.val * n + j2.val := h1'.symm.trans h2.2
    have hi_eq : i1.val = i2.val := by
      have hq1 : (i1.val * n + j1.val) / n = i1.val := by
        rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt j1.isLt]; omega
      have hq2 : (i2.val * n + j2.val) / n = i2.val := by
        rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt j2.isLt]; omega
      rw [← hq1, ← hq2, hpeq]
    have hj_eq : j1.val = j2.val := by rw [hi_eq] at hpeq; omega
    exact ⟨Fin.ext hi_eq, Fin.ext hj_eq⟩
  · intro v hlo hhi
    let idx : Nat := Int.toNat (v + lam)
    have hidx_lt : idx < n * n := by omega
    have hidx_eq : (idx : Int) - lam = v := by omega
    have hs := hsurj idx hidx_lt
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hs
    let p := inv.get idx
    have hp_lt : p < n * n := hs.1
    have hval : M.get p = v := hs.2.trans hidx_eq
    have hr_lt : p / n < n := Nat.div_lt_of_lt_mul hp_lt
    have hc_lt : p % n < n := Nat.mod_lt p (by omega)
    refine ⟨⟨p / n, hr_lt⟩, ⟨p % n, hc_lt⟩, ?_⟩
    dsimp only [matFnT]
    have hdiv : p / n * n + p % n = p := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod p n
    rw [hdiv]
    exact hval

def checkCenteredASMST (n : Nat) (M : BTree Int) (inv : BTree Nat)
    (wits : BTree (Nat × Nat × Int)) : Bool :=
  decide (n - 4 ≤ 512) &&
  checkGMSWithT n n 0 0 M 0 &&
  checkBijectionT n M inv &&
  allRange (n - 4) (fun idx =>
    let w := wits.get idx
    checkGMSWithT n (idx + 3) w.1 w.2.1 M w.2.2)

theorem checkCenteredASMST_sound (n : Nat) (M : BTree Int) (inv : BTree Nat)
    (wits : BTree (Nat × Nat × Int))
    (h : checkCenteredASMST n M inv wits = true) :
    IsCenteredASMS n (matFnT n M) := by
  simp only [checkCenteredASMST, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨hn512, hgms⟩, hbij⟩, hwits⟩
  rw [allRange_iff (n - 4) hn512] at hwits
  refine ⟨⟨?_, checkBijectionT_sound n M inv hbij⟩, ?_⟩
  · rcases checkGMSWithT_sound n n 0 0 M 0 hgms with ⟨hr, hc, hM⟩
    rcases hM with ⟨hrows, hcols, hd1, hd2⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i; simpa [submatrix, matFnT] using hrows i
    · intro j; simpa [submatrix, matFnT] using hcols j
    · simpa [submatrix, matFnT] using hd1
    · simpa [submatrix, matFnT] using hd2
  · intro k hk1 hk2
    have hidx : k - 3 < n - 4 := by omega
    have hw := hwits (k - 3) hidx
    have hk_eq : k - 3 + 3 = k := by omega
    rw [hk_eq] at hw
    rcases checkGMSWithT_sound n k (wits.get (k - 3)).1
        (wits.get (k - 3)).2.1 M (wits.get (k - 3)).2.2 hw with ⟨hr, hc, hgk⟩
    exact ⟨_, _, hr, hc, _, hgk⟩


def mat_5 : BTree Int := .node (.node (.node (.node (.node (.leaf (5)) (.leaf (3))) (.node (.leaf (-3)) (.leaf (-5)))) (.node (.node (.leaf (7)) (.leaf (-7))) (.node (.leaf (0)) (.leaf (0))))) (.node (.node (.node (.leaf (-10)) (.leaf (1))) (.node (.leaf (8)) (.leaf (0)))) (.node (.node (.leaf (-1)) (.leaf (10))) (.node (.leaf (-8)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (9)) (.leaf (-4))) (.node (.leaf (-6)) (.leaf (0)))) (.node (.node (.leaf (6)) (.leaf (-9))) (.node (.leaf (2)) (.leaf (0))))) (.node (.node (.node (.leaf (-11)) (.leaf (12))) (.node (.leaf (-2)) (.leaf (0)))) (.node (.node (.leaf (4)) (.leaf (11))) (.node (.leaf (-12)) (.leaf (0))))))
def inv_5 : BTree Nat := .node (.node (.node (.node (.node (.leaf (15)) (.leaf (7))) (.node (.leaf (17)) (.leaf (19)))) (.node (.node (.leaf (14)) (.leaf (10))) (.node (.leaf (12)) (.leaf (0))))) (.node (.node (.node (.leaf (2)) (.leaf (5))) (.node (.leaf (11)) (.leaf (0)))) (.node (.node (.leaf (9)) (.leaf (22))) (.node (.leaf (13)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (3)) (.leaf (0))) (.node (.leaf (8)) (.leaf (0)))) (.node (.node (.leaf (20)) (.leaf (1))) (.node (.leaf (18)) (.leaf (0))))) (.node (.node (.node (.leaf (21)) (.leaf (4))) (.node (.leaf (6)) (.leaf (0)))) (.node (.node (.leaf (24)) (.leaf (23))) (.node (.leaf (16)) (.leaf (0))))))
def wits_5 : BTree (Nat × Nat × Int) := .leaf ((1, 1, 0))
theorem exists_centered_asms_5 : ∃ M, IsCenteredASMS 5 M :=
  ⟨matFnT 5 mat_5, checkCenteredASMST_sound 5 mat_5 inv_5 wits_5 (by decide)⟩

def mat_7 : BTree Int := .node (.node (.node (.node (.node (.node (.leaf (14)) (.leaf (12))) (.node (.leaf (-12)) (.leaf (-14)))) (.node (.node (.leaf (-1)) (.leaf (1))) (.node (.leaf (0)) (.leaf (0))))) (.node (.node (.node (.leaf (13)) (.leaf (3))) (.node (.leaf (2)) (.leaf (0)))) (.node (.node (.leaf (-3)) (.leaf (10))) (.node (.leaf (-8)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (-10)) (.leaf (8))) (.node (.leaf (-7)) (.leaf (0)))) (.node (.node (.leaf (6)) (.leaf (-9))) (.node (.leaf (15)) (.leaf (0))))) (.node (.node (.node (.leaf (9)) (.leaf (-6))) (.node (.leaf (-15)) (.leaf (0)))) (.node (.node (.leaf (-2)) (.leaf (-13))) (.node (.leaf (7)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (21)) (.leaf (-17))) (.node (.leaf (19)) (.leaf (0)))) (.node (.node (.leaf (18)) (.leaf (-16))) (.node (.leaf (-5)) (.leaf (0))))) (.node (.node (.node (.leaf (-23)) (.leaf (-18))) (.node (.leaf (11)) (.leaf (0)))) (.node (.node (.leaf (22)) (.leaf (24))) (.node (.leaf (17)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (-24)) (.leaf (16))) (.node (.leaf (4)) (.leaf (0)))) (.node (.node (.leaf (-20)) (.leaf (-21))) (.node (.leaf (-11)) (.leaf (0))))) (.node (.node (.node (.leaf (-22)) (.leaf (20))) (.node (.leaf (5)) (.leaf (0)))) (.node (.node (.leaf (-4)) (.leaf (23))) (.node (.leaf (-19)) (.leaf (0)))))))
def inv_7 : BTree Nat := .node (.node (.node (.node (.node (.node (.leaf (3)) (.leaf (34))) (.node (.leaf (28)) (.leaf (45)))) (.node (.node (.leaf (41)) (.leaf (35))) (.node (.leaf (24)) (.leaf (0))))) (.node (.node (.node (.leaf (11)) (.leaf (32))) (.node (.leaf (15)) (.leaf (0)))) (.node (.node (.leaf (16)) (.leaf (39))) (.node (.leaf (19)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (7)) (.leaf (44))) (.node (.leaf (38)) (.leaf (0)))) (.node (.node (.leaf (48)) (.leaf (9))) (.node (.leaf (20)) (.leaf (0))))) (.node (.node (.node (.leaf (37)) (.leaf (0))) (.node (.leaf (14)) (.leaf (0)))) (.node (.node (.leaf (2)) (.leaf (13))) (.node (.leaf (10)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (5)) (.leaf (6))) (.node (.leaf (18)) (.leaf (0)))) (.node (.node (.leaf (22)) (.leaf (29))) (.node (.leaf (40)) (.leaf (0))))) (.node (.node (.node (.leaf (31)) (.leaf (4))) (.node (.leaf (12)) (.leaf (0)))) (.node (.node (.leaf (27)) (.leaf (1))) (.node (.leaf (23)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (43)) (.leaf (21))) (.node (.leaf (25)) (.leaf (0)))) (.node (.node (.leaf (46)) (.leaf (17))) (.node (.leaf (36)) (.leaf (0))))) (.node (.node (.node (.leaf (33)) (.leaf (26))) (.node (.leaf (8)) (.leaf (0)))) (.node (.node (.leaf (42)) (.leaf (47))) (.node (.leaf (30)) (.leaf (0)))))))
def wits_7 : BTree (Nat × Nat × Int) := .node (.node (.leaf ((2, 2, 0))) (.leaf ((1, 1, 0)))) (.node (.leaf ((0, 0, 1))) (.leaf ((0, 0, 0))))
theorem exists_centered_asms_7 : ∃ M, IsCenteredASMS 7 M :=
  ⟨matFnT 7 mat_7, checkCenteredASMST_sound 7 mat_7 inv_7 wits_7 (by decide)⟩

def mat_9 : BTree Int := .node (.node (.node (.node (.node (.node (.node (.leaf (30)) (.leaf (14))) (.node (.leaf (1)) (.leaf (0)))) (.node (.node (.leaf (-14)) (.leaf (-30))) (.node (.leaf (-1)) (.leaf (0))))) (.node (.node (.node (.leaf (-40)) (.leaf (40))) (.node (.leaf (0)) (.leaf (0)))) (.node (.node (.leaf (-12)) (.leaf (0))) (.node (.leaf (12)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (-39)) (.leaf (-31))) (.node (.leaf (-37)) (.leaf (0)))) (.node (.node (.leaf (-10)) (.leaf (0))) (.node (.leaf (2)) (.leaf (0))))) (.node (.node (.node (.leaf (-29)) (.leaf (39))) (.node (.leaf (37)) (.leaf (0)))) (.node (.node (.leaf (7)) (.leaf (0))) (.node (.leaf (10)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (-25)) (.leaf (29))) (.node (.leaf (-7)) (.leaf (0)))) (.node (.node (.leaf (15)) (.leaf (0))) (.node (.leaf (-34)) (.leaf (0))))) (.node (.node (.node (.leaf (-19)) (.leaf (25))) (.node (.leaf (-18)) (.leaf (0)))) (.node (.node (.leaf (-15)) (.leaf (0))) (.node (.leaf (-36)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (16)) (.leaf (19))) (.node (.leaf (18)) (.leaf (0)))) (.node (.node (.leaf (36)) (.leaf (0))) (.node (.leaf (-9)) (.leaf (0))))) (.node (.node (.node (.leaf (31)) (.leaf (-16))) (.node (.leaf (-2)) (.leaf (0)))) (.node (.node (.leaf (34)) (.leaf (0))) (.node (.leaf (9)) (.leaf (0)))))))) (.node (.node (.node (.node (.node (.node (.leaf (21)) (.leaf (-38))) (.node (.leaf (28)) (.leaf (0)))) (.node (.node (.leaf (24)) (.leaf (0))) (.node (.leaf (35)) (.leaf (0))))) (.node (.node (.node (.leaf (-24)) (.leaf (-21))) (.node (.leaf (33)) (.leaf (0)))) (.node (.node (.leaf (26)) (.leaf (0))) (.node (.leaf (-13)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (-3)) (.leaf (11))) (.node (.leaf (20)) (.leaf (0)))) (.node (.node (.leaf (13)) (.leaf (0))) (.node (.leaf (5)) (.leaf (0))))) (.node (.node (.node (.leaf (4)) (.leaf (3))) (.node (.leaf (-5)) (.leaf (0)))) (.node (.node (.leaf (-28)) (.leaf (0))) (.node (.leaf (-6)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (17)) (.leaf (-4))) (.node (.leaf (-22)) (.leaf (0)))) (.node (.node (.leaf (-26)) (.leaf (0))) (.node (.leaf (-8)) (.leaf (0))))) (.node (.node (.node (.leaf (38)) (.leaf (-17))) (.node (.leaf (-20)) (.leaf (0)))) (.node (.node (.leaf (22)) (.leaf (0))) (.node (.leaf (27)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (23)) (.leaf (32))) (.node (.leaf (-33)) (.leaf (0)))) (.node (.node (.leaf (-27)) (.leaf (0))) (.node (.leaf (6)) (.leaf (0))))) (.node (.node (.node (.leaf (-11)) (.leaf (-23))) (.node (.leaf (8)) (.leaf (0)))) (.node (.node (.leaf (-35)) (.leaf (0))) (.node (.leaf (-32)) (.leaf (0))))))))
def inv_9 : BTree Nat := .node (.node (.node (.node (.node (.node (.node (.leaf (8)) (.leaf (17))) (.node (.leaf (51)) (.leaf (0)))) (.node (.node (.leaf (9)) (.leaf (72))) (.node (.leaf (47)) (.leaf (0))))) (.node (.node (.node (.leaf (63)) (.leaf (71))) (.node (.leaf (40)) (.leaf (0)))) (.node (.node (.leaf (78)) (.leaf (0))) (.node (.leaf (6)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (58)) (.leaf (33))) (.node (.leaf (67)) (.leaf (0)))) (.node (.node (.leaf (43)) (.leaf (0))) (.node (.leaf (56)) (.leaf (0))))) (.node (.node (.node (.leaf (29)) (.leaf (22))) (.node (.leaf (13)) (.leaf (0)))) (.node (.node (.leaf (24)) (.leaf (0))) (.node (.leaf (37)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (65)) (.leaf (25))) (.node (.leaf (61)) (.leaf (0)))) (.node (.node (.leaf (35)) (.leaf (0))) (.node (.leaf (60)) (.leaf (0))))) (.node (.node (.node (.leaf (80)) (.leaf (30))) (.node (.leaf (52)) (.leaf (0)))) (.node (.node (.leaf (16)) (.leaf (0))) (.node (.leaf (38)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (50)) (.leaf (0))) (.node (.leaf (46)) (.leaf (0)))) (.node (.node (.leaf (42)) (.leaf (0))) (.node (.leaf (64)) (.leaf (0))))) (.node (.node (.node (.leaf (19)) (.leaf (11))) (.node (.leaf (55)) (.leaf (0)))) (.node (.node (.leaf (20)) (.leaf (0))) (.node (.leaf (27)) (.leaf (0)))))))) (.node (.node (.node (.node (.node (.node (.leaf (4)) (.leaf (74))) (.node (.leaf (34)) (.leaf (0)))) (.node (.node (.leaf (79)) (.leaf (0))) (.node (.leaf (62)) (.leaf (0))))) (.node (.node (.node (.leaf (68)) (.leaf (41))) (.node (.leaf (32)) (.leaf (0)))) (.node (.node (.leaf (26)) (.leaf (0))) (.node (.leaf (3)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (31)) (.leaf (66))) (.node (.leaf (5)) (.leaf (0)))) (.node (.node (.leaf (10)) (.leaf (0))) (.node (.leaf (21)) (.leaf (0))))) (.node (.node (.node (.leaf (23)) (.leaf (44))) (.node (.leaf (53)) (.leaf (0)))) (.node (.node (.leaf (15)) (.leaf (0))) (.node (.leaf (1)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (36)) (.leaf (59))) (.node (.leaf (45)) (.leaf (0)))) (.node (.node (.leaf (73)) (.leaf (0))) (.node (.leaf (69)) (.leaf (0))))) (.node (.node (.node (.leaf (12)) (.leaf (49))) (.node (.leaf (77)) (.leaf (0)))) (.node (.node (.leaf (57)) (.leaf (0))) (.node (.leaf (70)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (39)) (.leaf (14))) (.node (.leaf (48)) (.leaf (0)))) (.node (.node (.leaf (75)) (.leaf (0))) (.node (.leaf (18)) (.leaf (0))))) (.node (.node (.node (.leaf (2)) (.leaf (76))) (.node (.leaf (28)) (.leaf (0)))) (.node (.node (.leaf (54)) (.leaf (0))) (.node (.leaf (7)) (.leaf (0))))))))
def wits_9 : BTree (Nat × Nat × Int) := .node (.node (.node (.leaf ((3, 3, 0))) (.leaf ((1, 1, 0)))) (.node (.leaf ((2, 2, 0))) (.leaf ((0, 0, 0))))) (.node (.node (.leaf ((4, 4, -5))) (.leaf ((0, 0, 0)))) (.node (.leaf ((0, 0, 1))) (.leaf ((0, 0, 0)))))
theorem exists_centered_asms_9 : ∃ M, IsCenteredASMS 9 M :=
  ⟨matFnT 9 mat_9, checkCenteredASMST_sound 9 mat_9 inv_9 wits_9 (by decide)⟩

def mat_11 : BTree Int := .node (.node (.node (.node (.node (.node (.node (.leaf (-15)) (.leaf (43))) (.node (.leaf (-20)) (.leaf (8)))) (.node (.node (.leaf (31)) (.leaf (27))) (.node (.leaf (-19)) (.leaf (48))))) (.node (.node (.node (.leaf (17)) (.leaf (-25))) (.node (.leaf (2)) (.leaf (-30)))) (.node (.node (.leaf (-5)) (.leaf (-56))) (.node (.leaf (-59)) (.leaf (-8)))))) (.node (.node (.node (.node (.leaf (41)) (.leaf (38))) (.node (.leaf (5)) (.leaf (-32)))) (.node (.node (.leaf (-23)) (.leaf (45))) (.node (.leaf (-14)) (.leaf (36))))) (.node (.node (.node (.leaf (15)) (.leaf (7))) (.node (.leaf (-49)) (.leaf (0)))) (.node (.node (.leaf (-47)) (.leaf (28))) (.node (.leaf (-1)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (-6)) (.leaf (51))) (.node (.leaf (44)) (.leaf (26)))) (.node (.node (.leaf (-42)) (.leaf (1))) (.node (.leaf (25)) (.leaf (-58))))) (.node (.node (.node (.leaf (-40)) (.leaf (-11))) (.node (.leaf (-33)) (.leaf (-10)))) (.node (.node (.leaf (39)) (.leaf (12))) (.node (.leaf (22)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (-50)) (.leaf (19))) (.node (.leaf (-52)) (.leaf (60)))) (.node (.node (.leaf (54)) (.leaf (-4))) (.node (.leaf (57)) (.leaf (-26))))) (.node (.node (.node (.leaf (-16)) (.leaf (53))) (.node (.leaf (-21)) (.leaf (24)))) (.node (.node (.leaf (-13)) (.leaf (-46))) (.node (.leaf (-45)) (.leaf (0)))))))) (.node (.node (.node (.node (.node (.node (.leaf (3)) (.leaf (-57))) (.node (.leaf (-44)) (.leaf (-34)))) (.node (.node (.leaf (50)) (.leaf (-55))) (.node (.leaf (-35)) (.leaf (-48))))) (.node (.node (.node (.leaf (23)) (.leaf (-29))) (.node (.leaf (13)) (.leaf (10)))) (.node (.node (.leaf (-37)) (.leaf (56))) (.node (.leaf (-22)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (-31)) (.leaf (-38))) (.node (.leaf (-39)) (.leaf (-60)))) (.node (.node (.leaf (40)) (.leaf (11))) (.node (.leaf (-43)) (.leaf (-36))))) (.node (.node (.node (.leaf (6)) (.leaf (-53))) (.node (.leaf (49)) (.leaf (-18)))) (.node (.node (.leaf (-2)) (.leaf (-28))) (.node (.leaf (-9)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (16)) (.leaf (-51))) (.node (.leaf (37)) (.leaf (32)))) (.node (.node (.leaf (-17)) (.leaf (9))) (.node (.leaf (29)) (.leaf (58))))) (.node (.node (.node (.leaf (-3)) (.leaf (4))) (.node (.leaf (20)) (.leaf (18)))) (.node (.node (.leaf (52)) (.leaf (-12))) (.node (.leaf (55)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (42)) (.leaf (35))) (.node (.leaf (47)) (.leaf (30)))) (.node (.node (.leaf (-54)) (.leaf (-7))) (.node (.leaf (59)) (.leaf (34))))) (.node (.node (.node (.leaf (-41)) (.leaf (-27))) (.node (.leaf (21)) (.leaf (-24)))) (.node (.node (.leaf (33)) (.leaf (46))) (.node (.leaf (14)) (.leaf (0))))))))
def inv_11 : BTree Nat := .node (.node (.node (.node (.node (.node (.node (.leaf (101)) (.leaf (75))) (.node (.leaf (93)) (.leaf (116)))) (.node (.node (.leaf (33)) (.leaf (43))) (.node (.leaf (91)) (.leaf (27))))) (.node (.node (.node (.leaf (38)) (.leaf (90))) (.node (.leaf (32)) (.leaf (34)))) (.node (.node (.leaf (117)) (.leaf (92))) (.node (.leaf (86)) (.leaf (102)))))) (.node (.node (.node (.node (.leaf (88)) (.leaf (96))) (.node (.leaf (111)) (.leaf (21)))) (.node (.node (.leaf (10)) (.leaf (110))) (.node (.leaf (120)) (.leaf (89))))) (.node (.node (.node (.leaf (113)) (.leaf (3))) (.node (.leaf (14)) (.leaf (112)))) (.node (.node (.leaf (100)) (.leaf (99))) (.node (.leaf (108)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (114)) (.leaf (13))) (.node (.leaf (118)) (.leaf (68)))) (.node (.node (.leaf (18)) (.leaf (58))) (.node (.leaf (106)) (.leaf (22))))) (.node (.node (.node (.leaf (6)) (.leaf (63))) (.node (.leaf (109)) (.leaf (95)))) (.node (.node (.leaf (97)) (.leaf (103))) (.node (.leaf (29)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (23)) (.leaf (105))) (.node (.leaf (57)) (.leaf (7)))) (.node (.node (.leaf (69)) (.leaf (98))) (.node (.leaf (2)) (.leaf (115))))) (.node (.node (.node (.leaf (94)) (.leaf (107))) (.node (.leaf (52)) (.leaf (17)))) (.node (.node (.leaf (104)) (.leaf (119))) (.node (.leaf (40)) (.leaf (0)))))))) (.node (.node (.node (.node (.node (.node (.leaf (56)) (.leaf (36))) (.node (.leaf (79)) (.leaf (35)))) (.node (.node (.leaf (53)) (.leaf (47))) (.node (.leaf (74)) (.leaf (78))))) (.node (.node (.node (.leaf (67)) (.leaf (41))) (.node (.leaf (48)) (.leaf (84)))) (.node (.node (.leaf (49)) (.leaf (51))) (.node (.leaf (11)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (81)) (.leaf (83))) (.node (.leaf (20)) (.leaf (4)))) (.node (.node (.leaf (37)) (.leaf (50))) (.node (.leaf (87)) (.leaf (54))))) (.node (.node (.node (.leaf (28)) (.leaf (8))) (.node (.leaf (0)) (.leaf (45)))) (.node (.node (.leaf (5)) (.leaf (31))) (.node (.leaf (82)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (65)) (.leaf (76))) (.node (.leaf (72)) (.leaf (26)))) (.node (.node (.leaf (15)) (.leaf (9))) (.node (.leaf (61)) (.leaf (59))))) (.node (.node (.node (.leaf (44)) (.leaf (12))) (.node (.leaf (19)) (.leaf (39)))) (.node (.node (.leaf (42)) (.leaf (16))) (.node (.leaf (60)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (77)) (.leaf (85))) (.node (.leaf (46)) (.leaf (64)))) (.node (.node (.leaf (25)) (.leaf (80))) (.node (.leaf (24)) (.leaf (55))))) (.node (.node (.node (.leaf (62)) (.leaf (70))) (.node (.leaf (30)) (.leaf (66)))) (.node (.node (.leaf (73)) (.leaf (71))) (.node (.leaf (1)) (.leaf (0))))))))
def wits_11 : BTree (Nat × Nat × Int) := .node (.node (.node (.leaf ((8, 8, 0))) (.leaf ((4, 4, 0)))) (.node (.leaf ((1, 1, -5))) (.leaf ((2, 2, 0))))) (.node (.node (.leaf ((4, 4, 0))) (.leaf ((0, 0, 0)))) (.node (.leaf ((2, 2, 0))) (.leaf ((0, 0, 0)))))
theorem exists_centered_asms_11 : ∃ M, IsCenteredASMS 11 M :=
  ⟨matFnT 11 mat_11, checkCenteredASMST_sound 11 mat_11 inv_11 wits_11 (by decide)⟩

def mat_13 : BTree Int := .node (.node (.node (.node (.node (.node (.node (.node (.leaf (-9)) (.leaf (27))) (.node (.leaf (-60)) (.leaf (0)))) (.node (.node (.leaf (79)) (.leaf (60))) (.node (.leaf (-18)) (.leaf (0))))) (.node (.node (.node (.leaf (35)) (.leaf (-23))) (.node (.leaf (-36)) (.leaf (0)))) (.node (.node (.leaf (-25)) (.leaf (0))) (.node (.leaf (0)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (-82)) (.leaf (61))) (.node (.leaf (73)) (.leaf (0)))) (.node (.node (.leaf (70)) (.leaf (20))) (.node (.leaf (50)) (.leaf (0))))) (.node (.node (.node (.leaf (29)) (.leaf (-26))) (.node (.leaf (-61)) (.leaf (0)))) (.node (.node (.leaf (-13)) (.leaf (0))) (.node (.leaf (42)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (-58)) (.leaf (24))) (.node (.leaf (-84)) (.leaf (0)))) (.node (.node (.leaf (-30)) (.leaf (-27))) (.node (.leaf (-1)) (.leaf (0))))) (.node (.node (.node (.leaf (-51)) (.leaf (59))) (.node (.leaf (-20)) (.leaf (0)))) (.node (.node (.leaf (81)) (.leaf (0))) (.node (.leaf (26)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (72)) (.leaf (13))) (.node (.leaf (-59)) (.leaf (0)))) (.node (.node (.leaf (54)) (.leaf (0))) (.node (.leaf (-73)) (.leaf (0))))) (.node (.node (.node (.leaf (8)) (.leaf (-69))) (.node (.leaf (10)) (.leaf (0)))) (.node (.node (.leaf (18)) (.leaf (0))) (.node (.leaf (1)) (.leaf (0)))))))) (.node (.node (.node (.node (.node (.node (.leaf (-6)) (.leaf (46))) (.node (.leaf (-53)) (.leaf (0)))) (.node (.node (.leaf (-80)) (.leaf (-64))) (.node (.leaf (-66)) (.leaf (0))))) (.node (.node (.node (.leaf (52)) (.leaf (68))) (.node (.leaf (34)) (.leaf (0)))) (.node (.node (.leaf (-71)) (.leaf (0))) (.node (.leaf (-75)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (-43)) (.leaf (76))) (.node (.leaf (-17)) (.leaf (0)))) (.node (.node (.leaf (-8)) (.leaf (0))) (.node (.leaf (37)) (.leaf (0))))) (.node (.node (.node (.leaf (7)) (.leaf (-33))) (.node (.leaf (-2)) (.leaf (0)))) (.node (.node (.leaf (32)) (.leaf (0))) (.node (.leaf (-38)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (83)) (.leaf (2))) (.node (.leaf (33)) (.leaf (0)))) (.node (.node (.leaf (-41)) (.leaf (-34))) (.node (.leaf (-76)) (.leaf (0))))) (.node (.node (.node (.leaf (-31)) (.leaf (75))) (.node (.leaf (38)) (.leaf (0)))) (.node (.node (.leaf (-11)) (.leaf (0))) (.node (.leaf (40)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (9)) (.leaf (-32))) (.node (.leaf (15)) (.leaf (0)))) (.node (.node (.leaf (-55)) (.leaf (0))) (.node (.leaf (17)) (.leaf (0))))) (.node (.node (.node (.leaf (-78)) (.leaf (44))) (.node (.leaf (-5)) (.leaf (0)))) (.node (.node (.leaf (64)) (.leaf (0))) (.node (.leaf (66)) (.leaf (0))))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf (77)) (.leaf (-74))) (.node (.leaf (53)) (.leaf (0)))) (.node (.node (.leaf (55)) (.leaf (4))) (.node (.leaf (-39)) (.leaf (0))))) (.node (.node (.node (.leaf (58)) (.leaf (-68))) (.node (.leaf (36)) (.leaf (0)))) (.node (.node (.leaf (30)) (.leaf (0))) (.node (.leaf (-65)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (31)) (.leaf (-28))) (.node (.leaf (-56)) (.leaf (0)))) (.node (.node (.leaf (-45)) (.leaf (0))) (.node (.leaf (-50)) (.leaf (0))))) (.node (.node (.node (.leaf (-72)) (.leaf (21))) (.node (.leaf (63)) (.leaf (0)))) (.node (.node (.leaf (-19)) (.leaf (0))) (.node (.leaf (16)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (-52)) (.leaf (-24))) (.node (.leaf (-21)) (.leaf (0)))) (.node (.node (.leaf (71)) (.leaf (74))) (.node (.leaf (28)) (.leaf (0))))) (.node (.node (.node (.leaf (82)) (.leaf (3))) (.node (.leaf (-16)) (.leaf (0)))) (.node (.node (.leaf (-81)) (.leaf (0))) (.node (.leaf (-40)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (-77)) (.leaf (19))) (.node (.leaf (62)) (.leaf (0)))) (.node (.node (.leaf (-79)) (.leaf (0))) (.node (.leaf (56)) (.leaf (0))))) (.node (.node (.node (.leaf (45)) (.leaf (69))) (.node (.leaf (5)) (.leaf (0)))) (.node (.node (.leaf (39)) (.leaf (0))) (.node (.leaf (-67)) (.leaf (0)))))))) (.node (.node (.node (.node (.node (.node (.leaf (-35)) (.leaf (-46))) (.node (.leaf (84)) (.leaf (0)))) (.node (.node (.leaf (25)) (.leaf (-47))) (.node (.leaf (67)) (.leaf (0))))) (.node (.node (.node (.leaf (-83)) (.leaf (-62))) (.node (.leaf (-14)) (.leaf (0)))) (.node (.node (.leaf (41)) (.leaf (0))) (.node (.leaf (49)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (-29)) (.leaf (-48))) (.node (.leaf (-3)) (.leaf (0)))) (.node (.node (.leaf (78)) (.leaf (0))) (.node (.leaf (-37)) (.leaf (0))))) (.node (.node (.node (.leaf (-7)) (.leaf (12))) (.node (.leaf (-10)) (.leaf (0)))) (.node (.node (.leaf (-57)) (.leaf (0))) (.node (.leaf (22)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (51)) (.leaf (-63))) (.node (.leaf (-12)) (.leaf (0)))) (.node (.node (.leaf (-70)) (.leaf (14))) (.node (.leaf (48)) (.leaf (0))))) (.node (.node (.node (.leaf (43)) (.leaf (-49))) (.node (.leaf (-22)) (.leaf (0)))) (.node (.node (.leaf (11)) (.leaf (0))) (.node (.leaf (-42)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (6)) (.leaf (23))) (.node (.leaf (-15)) (.leaf (0)))) (.node (.node (.leaf (80)) (.leaf (0))) (.node (.leaf (65)) (.leaf (0))))) (.node (.node (.node (.leaf (-54)) (.leaf (-44))) (.node (.leaf (57)) (.leaf (0)))) (.node (.node (.leaf (-4)) (.leaf (0))) (.node (.leaf (47)) (.leaf (0)))))))))
def inv_13 : BTree Nat := .node (.node (.node (.node (.node (.node (.node (.node (.leaf (68)) (.leaf (158))) (.node (.leaf (84)) (.leaf (0)))) (.node (.node (.leaf (5)) (.leaf (138))) (.node (.leaf (155)) (.leaf (0))))) (.node (.node (.node (.leaf (145)) (.leaf (160))) (.node (.leaf (63)) (.leaf (0)))) (.node (.node (.leaf (80)) (.leaf (0))) (.node (.leaf (101)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (102)) (.leaf (18))) (.node (.leaf (71)) (.leaf (0)))) (.node (.node (.leaf (159)) (.leaf (67))) (.node (.leaf (168)) (.leaf (0))))) (.node (.node (.node (.leaf (64)) (.leaf (146))) (.node (.leaf (161)) (.leaf (0)))) (.node (.node (.leaf (137)) (.leaf (0))) (.node (.leaf (81)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (34)) (.leaf (103))) (.node (.leaf (85)) (.leaf (0)))) (.node (.node (.leaf (139)) (.leaf (47))) (.node (.leaf (121)) (.leaf (0))))) (.node (.node (.node (.leaf (162)) (.leaf (62))) (.node (.leaf (112)) (.leaf (0)))) (.node (.node (.leaf (142)) (.leaf (0))) (.node (.leaf (58)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (25)) (.leaf (109))) (.node (.leaf (42)) (.leaf (0)))) (.node (.node (.leaf (117)) (.leaf (0))) (.node (.leaf (132)) (.leaf (0))))) (.node (.node (.node (.leaf (73)) (.leaf (12))) (.node (.leaf (28)) (.leaf (0)))) (.node (.node (.leaf (133)) (.leaf (0))) (.node (.leaf (118)) (.leaf (0)))))))) (.node (.node (.node (.node (.node (.node (.leaf (8)) (.leaf (130))) (.node (.leaf (96)) (.leaf (0)))) (.node (.node (.leaf (105)) (.leaf (43))) (.node (.leaf (167)) (.leaf (0))))) (.node (.node (.node (.leaf (98)) (.leaf (77))) (.node (.leaf (90)) (.leaf (0)))) (.node (.node (.leaf (166)) (.leaf (0))) (.node (.leaf (49)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (129)) (.leaf (44))) (.node (.leaf (91)) (.leaf (0)))) (.node (.node (.leaf (119)) (.leaf (0))) (.node (.leaf (123)) (.leaf (0))))) (.node (.node (.node (.leaf (4)) (.leaf (40))) (.node (.leaf (15)) (.leaf (0)))) (.node (.node (.leaf (152)) (.leaf (0))) (.node (.leaf (86)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (30)) (.leaf (104))) (.node (.leaf (83)) (.leaf (0)))) (.node (.node (.leaf (131)) (.leaf (21))) (.node (.leaf (60)) (.leaf (0))))) (.node (.node (.node (.leaf (147)) (.leaf (126))) (.node (.leaf (134)) (.leaf (0)))) (.node (.node (.leaf (36)) (.leaf (0))) (.node (.leaf (82)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (39)) (.leaf (17))) (.node (.leaf (2)) (.leaf (0)))) (.node (.node (.leaf (122)) (.leaf (0))) (.node (.leaf (116)) (.leaf (0))))) (.node (.node (.node (.leaf (31)) (.leaf (165))) (.node (.leaf (92)) (.leaf (0)))) (.node (.node (.leaf (87)) (.leaf (0))) (.node (.leaf (120)) (.leaf (0))))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf (19)) (.leaf (29))) (.node (.leaf (57)) (.leaf (0)))) (.node (.node (.leaf (20)) (.leaf (1))) (.node (.leaf (140)) (.leaf (0))))) (.node (.node (.node (.leaf (125)) (.leaf (136))) (.node (.leaf (75)) (.leaf (0)))) (.node (.node (.leaf (3)) (.leaf (0))) (.node (.leaf (24)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (114)) (.leaf (65))) (.node (.leaf (54)) (.leaf (0)))) (.node (.node (.leaf (10)) (.leaf (0))) (.node (.leaf (153)) (.leaf (0))))) (.node (.node (.node (.leaf (76)) (.leaf (157))) (.node (.leaf (93)) (.leaf (0)))) (.node (.node (.leaf (164)) (.leaf (0))) (.node (.leaf (106)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (45)) (.leaf (115))) (.node (.leaf (79)) (.leaf (0)))) (.node (.node (.leaf (163)) (.leaf (52))) (.node (.leaf (110)) (.leaf (0))))) (.node (.node (.node (.leaf (135)) (.leaf (111))) (.node (.leaf (124)) (.leaf (0)))) (.node (.node (.leaf (22)) (.leaf (0))) (.node (.leaf (70)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (50)) (.leaf (95))) (.node (.leaf (27)) (.leaf (0)))) (.node (.node (.leaf (97)) (.leaf (0))) (.node (.leaf (35)) (.leaf (0))))) (.node (.node (.node (.leaf (46)) (.leaf (72))) (.node (.leaf (14)) (.leaf (0)))) (.node (.node (.leaf (144)) (.leaf (0))) (.node (.leaf (51)) (.leaf (0)))))))) (.node (.node (.node (.node (.node (.node (.leaf (53)) (.leaf (127))) (.node (.leaf (74)) (.leaf (0)))) (.node (.node (.leaf (151)) (.leaf (32))) (.node (.leaf (78)) (.leaf (0))))) (.node (.node (.node (.leaf (113)) (.leaf (89))) (.node (.leaf (100)) (.leaf (0)))) (.node (.node (.leaf (154)) (.leaf (0))) (.node (.leaf (9)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (108)) (.leaf (33))) (.node (.leaf (0)) (.leaf (0)))) (.node (.node (.leaf (38)) (.leaf (0))) (.node (.leaf (143)) (.leaf (0))))) (.node (.node (.node (.leaf (59)) (.leaf (37))) (.node (.leaf (26)) (.leaf (0)))) (.node (.node (.leaf (48)) (.leaf (0))) (.node (.leaf (61)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (13)) (.leaf (7))) (.node (.leaf (56)) (.leaf (0)))) (.node (.node (.leaf (41)) (.leaf (6))) (.node (.leaf (141)) (.leaf (0))))) (.node (.node (.node (.leaf (88)) (.leaf (99))) (.node (.leaf (149)) (.leaf (0)))) (.node (.node (.leaf (11)) (.leaf (0))) (.node (.leaf (16)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (156)) (.leaf (148))) (.node (.leaf (94)) (.leaf (0)))) (.node (.node (.leaf (107)) (.leaf (0))) (.node (.leaf (128)) (.leaf (0))))) (.node (.node (.node (.leaf (66)) (.leaf (150))) (.node (.leaf (55)) (.leaf (0)))) (.node (.node (.leaf (69)) (.leaf (0))) (.node (.leaf (23)) (.leaf (0)))))))))
def wits_13 : BTree (Nat × Nat × Int) := .node (.node (.node (.node (.leaf ((7, 7, 0))) (.leaf ((2, 2, 0)))) (.node (.leaf ((0, 0, 0))) (.leaf ((0, 0, 0))))) (.node (.node (.leaf ((2, 2, 0))) (.leaf ((0, 0, 0)))) (.node (.leaf ((4, 4, 0))) (.leaf ((0, 0, 0)))))) (.node (.node (.node (.leaf ((0, 5, 0))) (.leaf ((0, 0, 0)))) (.node (.leaf ((2, 2, 0))) (.leaf ((0, 0, 0))))) (.node (.node (.leaf ((4, 4, 0))) (.leaf ((0, 0, 0)))) (.node (.leaf ((0, 0, 0))) (.leaf ((0, 0, 0))))))
theorem exists_centered_asms_13 : ∃ M, IsCenteredASMS 13 M :=
  ⟨matFnT 13 mat_13, checkCenteredASMST_sound 13 mat_13 inv_13 wits_13 (by decide)⟩

def mat_15 : BTree Int := .node (.node (.node (.node (.node (.node (.node (.node (.leaf (-17)) (.leaf (-16))) (.node (.leaf (-11)) (.leaf (5)))) (.node (.node (.leaf (14)) (.leaf (0))) (.node (.leaf (-5)) (.leaf (16))))) (.node (.node (.node (.leaf (17)) (.leaf (-48))) (.node (.leaf (11)) (.leaf (-21)))) (.node (.node (.leaf (-14)) (.leaf (48))) (.node (.leaf (21)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (-99)) (.leaf (8))) (.node (.leaf (-30)) (.leaf (59)))) (.node (.node (.leaf (81)) (.leaf (-19))) (.node (.leaf (-42)) (.leaf (0))))) (.node (.node (.node (.leaf (-106)) (.leaf (-90))) (.node (.leaf (-62)) (.leaf (42)))) (.node (.node (.leaf (12)) (.leaf (24))) (.node (.leaf (-52)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (55)) (.leaf (-43))) (.node (.leaf (-78)) (.leaf (61)))) (.node (.node (.leaf (-70)) (.leaf (26))) (.node (.leaf (91)) (.leaf (0))))) (.node (.node (.node (.leaf (-89)) (.leaf (-67))) (.node (.leaf (-108)) (.leaf (-60)))) (.node (.node (.leaf (88)) (.leaf (25))) (.node (.leaf (86)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (-31)) (.leaf (72))) (.node (.leaf (111)) (.leaf (66)))) (.node (.node (.leaf (63)) (.leaf (100))) (.node (.leaf (-75)) (.leaf (0))))) (.node (.node (.node (.leaf (-64)) (.leaf (95))) (.node (.leaf (-80)) (.leaf (-27)))) (.node (.node (.leaf (20)) (.leaf (43))) (.node (.leaf (98)) (.leaf (0)))))))) (.node (.node (.node (.node (.node (.node (.leaf (93)) (.leaf (-100))) (.node (.leaf (96)) (.leaf (68)))) (.node (.node (.leaf (-112)) (.leaf (-66))) (.node (.leaf (-68)) (.leaf (0))))) (.node (.node (.node (.leaf (54)) (.leaf (-1))) (.node (.leaf (-97)) (.leaf (36)))) (.node (.node (.leaf (-77)) (.leaf (27))) (.node (.leaf (-95)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (-58)) (.leaf (-71))) (.node (.leaf (-32)) (.leaf (41)))) (.node (.node (.leaf (-34)) (.leaf (7))) (.node (.leaf (-53)) (.leaf (0))))) (.node (.node (.node (.leaf (92)) (.leaf (79))) (.node (.leaf (13)) (.leaf (-46)))) (.node (.node (.leaf (29)) (.leaf (2))) (.node (.leaf (-87)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (-18)) (.leaf (-2))) (.node (.leaf (-102)) (.leaf (-23)))) (.node (.node (.leaf (76)) (.leaf (-50))) (.node (.leaf (46)) (.leaf (0))))) (.node (.node (.node (.leaf (-51)) (.leaf (57))) (.node (.leaf (6)) (.leaf (35)))) (.node (.node (.leaf (69)) (.leaf (37))) (.node (.leaf (-41)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (-33)) (.leaf (-91))) (.node (.leaf (-74)) (.leaf (-26)))) (.node (.node (.leaf (-22)) (.leaf (1))) (.node (.leaf (82)) (.leaf (0))))) (.node (.node (.node (.leaf (-83)) (.leaf (-86))) (.node (.leaf (-109)) (.leaf (-110)))) (.node (.node (.leaf (107)) (.leaf (67))) (.node (.leaf (110)) (.leaf (0))))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf (-56)) (.leaf (85))) (.node (.leaf (-104)) (.leaf (-73)))) (.node (.node (.leaf (103)) (.leaf (-47))) (.node (.leaf (73)) (.leaf (0))))) (.node (.node (.node (.leaf (-93)) (.leaf (49))) (.node (.leaf (-96)) (.leaf (-84)))) (.node (.node (.leaf (112)) (.leaf (38))) (.node (.leaf (84)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (106)) (.leaf (71))) (.node (.leaf (62)) (.leaf (-44)))) (.node (.node (.leaf (-12)) (.leaf (-7))) (.node (.leaf (53)) (.leaf (0))))) (.node (.node (.node (.leaf (58)) (.leaf (90))) (.node (.leaf (32)) (.leaf (4)))) (.node (.node (.leaf (34)) (.leaf (-24))) (.node (.leaf (52)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (89)) (.leaf (45))) (.node (.leaf (108)) (.leaf (23)))) (.node (.node (.leaf (-88)) (.leaf (50))) (.node (.leaf (-101)) (.leaf (0))))) (.node (.node (.node (.leaf (18)) (.leaf (39))) (.node (.leaf (102)) (.leaf (60)))) (.node (.node (.leaf (-76)) (.leaf (-25))) (.node (.leaf (-3)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (64)) (.leaf (-10))) (.node (.leaf (74)) (.leaf (-40)))) (.node (.node (.leaf (22)) (.leaf (-15))) (.node (.leaf (-82)) (.leaf (0))))) (.node (.node (.node (.leaf (33)) (.leaf (-9))) (.node (.leaf (80)) (.leaf (65)))) (.node (.node (.leaf (-20)) (.leaf (-28))) (.node (.leaf (-98)) (.leaf (0)))))))) (.node (.node (.node (.node (.node (.node (.leaf (-54)) (.leaf (15))) (.node (.leaf (97)) (.leaf (-61)))) (.node (.node (.leaf (77)) (.leaf (40))) (.node (.leaf (10)) (.leaf (0))))) (.node (.node (.node (.leaf (-55)) (.leaf (28))) (.node (.leaf (78)) (.leaf (-36)))) (.node (.node (.leaf (70)) (.leaf (-65))) (.node (.leaf (9)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (-92)) (.leaf (-72))) (.node (.leaf (-111)) (.leaf (3)))) (.node (.node (.leaf (-29)) (.leaf (-85))) (.node (.leaf (75)) (.leaf (0))))) (.node (.node (.node (.leaf (31)) (.leaf (-79))) (.node (.leaf (-13)) (.leaf (-38)))) (.node (.node (.leaf (-63)) (.leaf (-45))) (.node (.leaf (87)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (51)) (.leaf (-8))) (.node (.leaf (-6)) (.leaf (-59)))) (.node (.node (.leaf (-69)) (.leaf (19))) (.node (.leaf (-4)) (.leaf (0))))) (.node (.node (.node (.leaf (99)) (.leaf (-57))) (.node (.leaf (30)) (.leaf (-35)))) (.node (.node (.leaf (-81)) (.leaf (-37))) (.node (.leaf (44)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (56)) (.leaf (101))) (.node (.leaf (104)) (.leaf (105)))) (.node (.node (.leaf (-103)) (.leaf (-49))) (.node (.leaf (-105)) (.leaf (0))))) (.node (.node (.node (.leaf (83)) (.leaf (47))) (.node (.leaf (109)) (.leaf (94)))) (.node (.node (.leaf (-107)) (.leaf (-39))) (.node (.leaf (-94)) (.leaf (0)))))))))
def inv_15 : BTree Nat := .node (.node (.node (.node (.node (.node (.node (.node (.leaf (34)) (.leaf (224))) (.node (.leaf (144)) (.leaf (93)))) (.node (.node (.leaf (92)) (.leaf (176))) (.node (.leaf (128)) (.leaf (49))))) (.node (.node (.node (.leaf (81)) (.leaf (89))) (.node (.leaf (74)) (.leaf (66)))) (.node (.node (.leaf (28)) (.leaf (13))) (.node (.leaf (160)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (65)) (.leaf (184))) (.node (.leaf (205)) (.leaf (52)))) (.node (.node (.leaf (139)) (.leaf (15))) (.node (.leaf (135)) (.leaf (0))))) (.node (.node (.node (.leaf (37)) (.leaf (163))) (.node (.leaf (185)) (.leaf (79)))) (.node (.node (.leaf (1)) (.leaf (140))) (.node (.leaf (136)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (84)) (.leaf (60))) (.node (.leaf (201)) (.leaf (113)))) (.node (.node (.leaf (53)) (.leaf (121))) (.node (.leaf (41)) (.leaf (0))))) (.node (.node (.node (.leaf (11)) (.leaf (210))) (.node (.leaf (189)) (.leaf (172)))) (.node (.node (.leaf (212)) (.leaf (194))) (.node (.leaf (217)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (130)) (.leaf (147))) (.node (.leaf (211)) (.leaf (26)))) (.node (.node (.leaf (98)) (.leaf (213))) (.node (.leaf (103)) (.leaf (0))))) (.node (.node (.node (.leaf (209)) (.leaf (119))) (.node (.leaf (61)) (.leaf (69)))) (.node (.node (.leaf (120)) (.leaf (38))) (.node (.leaf (56)) (.leaf (0)))))))) (.node (.node (.node (.node (.node (.node (.leaf (222)) (.leaf (21))) (.node (.leaf (218)) (.leaf (110)))) (.node (.node (.leaf (68)) (.leaf (165))) (.node (.leaf (48)) (.leaf (0))))) (.node (.node (.node (.leaf (127)) (.leaf (57))) (.node (.leaf (72)) (.leaf (124)))) (.node (.node (.leaf (88)) (.leaf (204))) (.node (.leaf (186)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (70)) (.leaf (164))) (.node (.leaf (219)) (.leaf (153)))) (.node (.node (.leaf (36)) (.leaf (25))) (.node (.leaf (71)) (.leaf (0))))) (.node (.node (.node (.leaf (158)) (.leaf (216))) (.node (.leaf (46)) (.leaf (9)))) (.node (.node (.leaf (3)) (.leaf (77))) (.node (.leaf (99)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (24)) (.leaf (45))) (.node (.leaf (104)) (.leaf (116)))) (.node (.node (.leaf (78)) (.leaf (18))) (.node (.leaf (141)) (.leaf (0))))) (.node (.node (.node (.leaf (152)) (.leaf (177))) (.node (.leaf (206)) (.leaf (85)))) (.node (.node (.leaf (10)) (.leaf (51))) (.node (.leaf (86)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (125)) (.leaf (87))) (.node (.leaf (42)) (.leaf (223)))) (.node (.node (.leaf (162)) (.leaf (73))) (.node (.leaf (134)) (.leaf (0))))) (.node (.node (.node (.leaf (109)) (.leaf (102))) (.node (.leaf (6)) (.leaf (126)))) (.node (.node (.leaf (166)) (.leaf (83))) (.node (.leaf (32)) (.leaf (0))))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf (75)) (.leaf (16))) (.node (.leaf (161)) (.leaf (40)))) (.node (.node (.leaf (155)) (.leaf (145))) (.node (.leaf (173)) (.leaf (0))))) (.node (.node (.node (.leaf (114)) (.leaf (29))) (.node (.leaf (12)) (.leaf (67)))) (.node (.node (.leaf (59)) (.leaf (221))) (.node (.leaf (174)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (47)) (.leaf (180))) (.node (.leaf (191)) (.leaf (5)))) (.node (.node (.leaf (138)) (.leaf (150))) (.node (.leaf (169)) (.leaf (0))))) (.node (.node (.node (.leaf (122)) (.leaf (202))) (.node (.leaf (198)) (.leaf (207)))) (.node (.node (.leaf (19)) (.leaf (97))) (.node (.leaf (115)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (63)) (.leaf (112))) (.node (.leaf (132)) (.leaf (129)))) (.node (.node (.leaf (108)) (.leaf (105))) (.node (.leaf (64)) (.leaf (0))))) (.node (.node (.node (.leaf (142)) (.leaf (182))) (.node (.leaf (220)) (.leaf (143)))) (.node (.node (.leaf (199)) (.leaf (54))) (.node (.leaf (192)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (8)) (.leaf (58))) (.node (.leaf (215)) (.leaf (2)))) (.node (.node (.leaf (148)) (.leaf (196))) (.node (.leaf (117)) (.leaf (0))))) (.node (.node (.node (.leaf (30)) (.leaf (133))) (.node (.leaf (168)) (.leaf (95)))) (.node (.node (.leaf (22)) (.leaf (35))) (.node (.leaf (90)) (.leaf (0)))))))) (.node (.node (.node (.node (.node (.node (.leaf (94)) (.leaf (167))) (.node (.leaf (187)) (.leaf (31)))) (.node (.node (.leaf (50)) (.leaf (7))) (.node (.leaf (91)) (.leaf (0))))) (.node (.node (.node (.leaf (17)) (.leaf (214))) (.node (.leaf (43)) (.leaf (23)))) (.node (.node (.leaf (195)) (.leaf (190))) (.node (.leaf (203)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (101)) (.leaf (178))) (.node (.leaf (183)) (.leaf (100)))) (.node (.node (.leaf (39)) (.leaf (200))) (.node (.leaf (96)) (.leaf (0))))) (.node (.node (.node (.leaf (171)) (.leaf (188))) (.node (.leaf (208)) (.leaf (62)))) (.node (.node (.leaf (106)) (.leaf (107))) (.node (.leaf (80)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (111)) (.leaf (197))) (.node (.leaf (118)) (.leaf (123)))) (.node (.node (.leaf (193)) (.leaf (4))) (.node (.leaf (157)) (.leaf (0))))) (.node (.node (.node (.leaf (20)) (.leaf (149))) (.node (.leaf (181)) (.leaf (33)))) (.node (.node (.leaf (151)) (.leaf (137))) (.node (.leaf (170)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (82)) (.leaf (27))) (.node (.leaf (14)) (.leaf (156)))) (.node (.node (.leaf (179)) (.leaf (44))) (.node (.leaf (146)) (.leaf (0))))) (.node (.node (.node (.leaf (55)) (.leaf (159))) (.node (.leaf (0)) (.leaf (76)))) (.node (.node (.leaf (175)) (.leaf (154))) (.node (.leaf (131)) (.leaf (0)))))))))
def wits_15 : BTree (Nat × Nat × Int) := .node (.node (.node (.node (.leaf ((9, 9, 0))) (.leaf ((4, 4, 0)))) (.node (.leaf ((2, 2, 0))) (.leaf ((0, 0, 0))))) (.node (.node (.leaf ((4, 4, 0))) (.leaf ((2, 2, 0)))) (.node (.leaf ((6, 6, 0))) (.leaf ((0, 0, 0)))))) (.node (.node (.node (.leaf ((0, 7, 0))) (.leaf ((0, 0, 0)))) (.node (.leaf ((4, 4, 0))) (.leaf ((0, 0, 0))))) (.node (.node (.leaf ((6, 6, 0))) (.leaf ((0, 0, 0)))) (.node (.leaf ((2, 2, 0))) (.leaf ((0, 0, 0))))))
theorem exists_centered_asms_15 : ∃ M, IsCenteredASMS 15 M :=
  ⟨matFnT 15 mat_15, checkCenteredASMST_sound 15 mat_15 inv_15 wits_15 (by decide)⟩

def mat_17 : BTree Int := .node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (19)) (.leaf (-89))) (.node (.leaf (-129)) (.leaf (0)))) (.node (.node (.leaf (-94)) (.leaf (0))) (.node (.leaf (-113)) (.leaf (0))))) (.node (.node (.node (.leaf (88)) (.leaf (16))) (.node (.leaf (114)) (.leaf (0)))) (.node (.node (.leaf (93)) (.leaf (0))) (.node (.leaf (125)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (-44)) (.leaf (49))) (.node (.leaf (-5)) (.leaf (0)))) (.node (.node (.leaf (103)) (.leaf (0))) (.node (.leaf (-121)) (.leaf (0))))) (.node (.node (.node (.leaf (64)) (.leaf (0))) (.node (.leaf (130)) (.leaf (0)))) (.node (.node (.leaf (-110)) (.leaf (0))) (.node (.leaf (-61)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (96)) (.leaf (50))) (.node (.leaf (41)) (.leaf (0)))) (.node (.node (.leaf (14)) (.leaf (0))) (.node (.leaf (-1)) (.leaf (0))))) (.node (.node (.node (.leaf (-13)) (.leaf (0))) (.node (.leaf (-50)) (.leaf (0)))) (.node (.node (.leaf (-122)) (.leaf (0))) (.node (.leaf (1)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (80)) (.leaf (51))) (.node (.leaf (-51)) (.leaf (0)))) (.node (.node (.leaf (-101)) (.leaf (0))) (.node (.leaf (0)) (.leaf (0))))) (.node (.node (.node (.leaf (-18)) (.leaf (0))) (.node (.leaf (-52)) (.leaf (0)))) (.node (.node (.leaf (-46)) (.leaf (0))) (.node (.leaf (52)) (.leaf (0)))))))) (.node (.node (.node (.node (.node (.node (.leaf (-73)) (.leaf (-23))) (.node (.leaf (6)) (.leaf (0)))) (.node (.node (.leaf (-144)) (.leaf (0))) (.node (.leaf (-76)) (.leaf (0))))) (.node (.node (.node (.leaf (79)) (.leaf (0))) (.node (.leaf (-117)) (.leaf (0)))) (.node (.node (.leaf (29)) (.leaf (0))) (.node (.leaf (7)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (-84)) (.leaf (-60))) (.node (.leaf (76)) (.leaf (0)))) (.node (.node (.leaf (63)) (.leaf (0))) (.node (.leaf (117)) (.leaf (0))))) (.node (.node (.node (.leaf (120)) (.leaf (0))) (.node (.leaf (-16)) (.leaf (0)))) (.node (.node (.leaf (-30)) (.leaf (0))) (.node (.leaf (24)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (48)) (.leaf (-26))) (.node (.leaf (-92)) (.leaf (0)))) (.node (.node (.leaf (-123)) (.leaf (0))) (.node (.leaf (107)) (.leaf (0))))) (.node (.node (.node (.leaf (-127)) (.leaf (0))) (.node (.leaf (70)) (.leaf (0)))) (.node (.node (.leaf (-11)) (.leaf (0))) (.node (.leaf (27)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (47)) (.leaf (-27))) (.node (.leaf (-71)) (.leaf (0)))) (.node (.node (.leaf (-115)) (.leaf (0))) (.node (.leaf (26)) (.leaf (0))))) (.node (.node (.node (.leaf (-69)) (.leaf (0))) (.node (.leaf (22)) (.leaf (0)))) (.node (.node (.leaf (-106)) (.leaf (0))) (.node (.leaf (5)) (.leaf (0))))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf (-72)) (.leaf (-36))) (.node (.leaf (-140)) (.leaf (0)))) (.node (.node (.leaf (33)) (.leaf (0))) (.node (.leaf (104)) (.leaf (0))))) (.node (.node (.node (.leaf (118)) (.leaf (0))) (.node (.leaf (21)) (.leaf (0)))) (.node (.node (.leaf (10)) (.leaf (0))) (.node (.leaf (-8)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (-19)) (.leaf (25))) (.node (.leaf (-100)) (.leaf (0)))) (.node (.node (.leaf (-34)) (.leaf (0))) (.node (.leaf (111)) (.leaf (0))))) (.node (.node (.node (.leaf (-31)) (.leaf (0))) (.node (.leaf (142)) (.leaf (0)))) (.node (.node (.leaf (-134)) (.leaf (0))) (.node (.leaf (37)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (-45)) (.leaf (66))) (.node (.leaf (-83)) (.leaf (0)))) (.node (.node (.leaf (-131)) (.leaf (0))) (.node (.leaf (-67)) (.leaf (0))))) (.node (.node (.node (.leaf (20)) (.leaf (0))) (.node (.leaf (-42)) (.leaf (0)))) (.node (.node (.leaf (139)) (.leaf (0))) (.node (.leaf (57)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (124)) (.leaf (-55))) (.node (.leaf (12)) (.leaf (0)))) (.node (.node (.leaf (-14)) (.leaf (0))) (.node (.leaf (-66)) (.leaf (0))))) (.node (.node (.node (.leaf (-43)) (.leaf (0))) (.node (.leaf (-2)) (.leaf (0)))) (.node (.node (.leaf (78)) (.leaf (0))) (.node (.leaf (67)) (.leaf (0)))))))) (.node (.node (.node (.node (.node (.node (.leaf (77)) (.leaf (59))) (.node (.leaf (-62)) (.leaf (0)))) (.node (.node (.leaf (-82)) (.leaf (0))) (.node (.leaf (-57)) (.leaf (0))))) (.node (.node (.node (.leaf (-98)) (.leaf (0))) (.node (.leaf (108)) (.leaf (0)))) (.node (.node (.leaf (81)) (.leaf (0))) (.node (.leaf (85)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (-90)) (.leaf (35))) (.node (.leaf (55)) (.leaf (0)))) (.node (.node (.leaf (-97)) (.leaf (0))) (.node (.leaf (-108)) (.leaf (0))))) (.node (.node (.node (.leaf (-79)) (.leaf (0))) (.node (.leaf (-85)) (.leaf (0)))) (.node (.node (.leaf (-32)) (.leaf (0))) (.node (.leaf (2)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (132)) (.leaf (-21))) (.node (.leaf (-141)) (.leaf (0)))) (.node (.node (.leaf (99)) (.leaf (0))) (.node (.leaf (112)) (.leaf (0))))) (.node (.node (.node (.leaf (-75)) (.leaf (0))) (.node (.leaf (-119)) (.leaf (0)))) (.node (.node (.leaf (128)) (.leaf (0))) (.node (.leaf (-138)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (68)) (.leaf (-142))) (.node (.leaf (-87)) (.leaf (0)))) (.node (.node (.leaf (109)) (.leaf (0))) (.node (.leaf (74)) (.leaf (0))))) (.node (.node (.node (.leaf (-133)) (.leaf (0))) (.node (.leaf (86)) (.leaf (0)))) (.node (.node (.leaf (11)) (.leaf (0))) (.node (.leaf (100)) (.leaf (0)))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (95)) (.leaf (36))) (.node (.leaf (110)) (.leaf (0)))) (.node (.node (.leaf (-64)) (.leaf (0))) (.node (.leaf (-104)) (.leaf (0))))) (.node (.node (.node (.leaf (44)) (.leaf (0))) (.node (.leaf (-137)) (.leaf (0)))) (.node (.node (.leaf (-103)) (.leaf (0))) (.node (.leaf (8)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (-95)) (.leaf (-49))) (.node (.leaf (105)) (.leaf (0)))) (.node (.node (.leaf (-10)) (.leaf (0))) (.node (.leaf (121)) (.leaf (0))))) (.node (.node (.node (.leaf (-33)) (.leaf (0))) (.node (.leaf (-130)) (.leaf (0)))) (.node (.node (.leaf (140)) (.leaf (0))) (.node (.leaf (61)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (-124)) (.leaf (3))) (.node (.leaf (-41)) (.leaf (0)))) (.node (.node (.leaf (135)) (.leaf (0))) (.node (.leaf (28)) (.leaf (0))))) (.node (.node (.node (.leaf (43)) (.leaf (0))) (.node (.leaf (53)) (.leaf (0)))) (.node (.node (.leaf (122)) (.leaf (0))) (.node (.leaf (-58)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (-96)) (.leaf (4))) (.node (.leaf (-12)) (.leaf (0)))) (.node (.node (.leaf (-135)) (.leaf (0))) (.node (.leaf (-56)) (.leaf (0))))) (.node (.node (.node (.leaf (13)) (.leaf (0))) (.node (.leaf (54)) (.leaf (0)))) (.node (.node (.leaf (-78)) (.leaf (0))) (.node (.leaf (-28)) (.leaf (0)))))))) (.node (.node (.node (.node (.node (.node (.leaf (90)) (.leaf (-59))) (.node (.leaf (30)) (.leaf (0)))) (.node (.node (.leaf (144)) (.leaf (0))) (.node (.leaf (91)) (.leaf (0))))) (.node (.node (.node (.leaf (-143)) (.leaf (0))) (.node (.leaf (9)) (.leaf (0)))) (.node (.node (.leaf (-63)) (.leaf (0))) (.node (.leaf (-102)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (73)) (.leaf (60))) (.node (.leaf (-91)) (.leaf (0)))) (.node (.node (.leaf (97)) (.leaf (0))) (.node (.leaf (-9)) (.leaf (0))))) (.node (.node (.node (.leaf (143)) (.leaf (0))) (.node (.leaf (102)) (.leaf (0)))) (.node (.node (.leaf (62)) (.leaf (0))) (.node (.leaf (-24)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (-68)) (.leaf (137))) (.node (.leaf (92)) (.leaf (0)))) (.node (.node (.leaf (-109)) (.leaf (0))) (.node (.leaf (-107)) (.leaf (0))))) (.node (.node (.node (.leaf (133)) (.leaf (0))) (.node (.leaf (-70)) (.leaf (0)))) (.node (.node (.leaf (-136)) (.leaf (0))) (.node (.leaf (-65)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (-48)) (.leaf (65))) (.node (.leaf (87)) (.leaf (0)))) (.node (.node (.leaf (123)) (.leaf (0))) (.node (.leaf (-74)) (.leaf (0))))) (.node (.node (.node (.leaf (127)) (.leaf (0))) (.node (.leaf (-86)) (.leaf (0)))) (.node (.node (.leaf (136)) (.leaf (0))) (.node (.leaf (-105)) (.leaf (0))))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf (84)) (.leaf (23))) (.node (.leaf (134)) (.leaf (0)))) (.node (.node (.leaf (31)) (.leaf (0))) (.node (.leaf (-15)) (.leaf (0))))) (.node (.node (.node (.leaf (-118)) (.leaf (0))) (.node (.leaf (116)) (.leaf (0)))) (.node (.node (.leaf (34)) (.leaf (0))) (.node (.leaf (-7)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (72)) (.leaf (-25))) (.node (.leaf (15)) (.leaf (0)))) (.node (.node (.leaf (-29)) (.leaf (0))) (.node (.leaf (-111)) (.leaf (0))))) (.node (.node (.node (.leaf (-120)) (.leaf (0))) (.node (.leaf (-126)) (.leaf (0)))) (.node (.node (.leaf (-6)) (.leaf (0))) (.node (.leaf (-37)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (-47)) (.leaf (-40))) (.node (.leaf (83)) (.leaf (0)))) (.node (.node (.leaf (115)) (.leaf (0))) (.node (.leaf (39)) (.leaf (0))))) (.node (.node (.node (.leaf (69)) (.leaf (0))) (.node (.leaf (42)) (.leaf (0)))) (.node (.node (.leaf (-139)) (.leaf (0))) (.node (.leaf (38)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (45)) (.leaf (-38))) (.node (.leaf (71)) (.leaf (0)))) (.node (.node (.leaf (131)) (.leaf (0))) (.node (.leaf (40)) (.leaf (0))))) (.node (.node (.node (.leaf (-20)) (.leaf (0))) (.node (.leaf (-22)) (.leaf (0)))) (.node (.node (.leaf (106)) (.leaf (0))) (.node (.leaf (-39)) (.leaf (0)))))))) (.node (.node (.node (.node (.node (.node (.leaf (-80)) (.leaf (-53))) (.node (.leaf (32)) (.leaf (0)))) (.node (.node (.leaf (82)) (.leaf (0))) (.node (.leaf (58)) (.leaf (0))))) (.node (.node (.node (.leaf (18)) (.leaf (0))) (.node (.leaf (-3)) (.leaf (0)))) (.node (.node (.leaf (-81)) (.leaf (0))) (.node (.leaf (17)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (-77)) (.leaf (-35))) (.node (.leaf (-4)) (.leaf (0)))) (.node (.node (.leaf (101)) (.leaf (0))) (.node (.leaf (56)) (.leaf (0))))) (.node (.node (.node (.leaf (98)) (.leaf (0))) (.node (.leaf (-17)) (.leaf (0)))) (.node (.node (.leaf (46)) (.leaf (0))) (.node (.leaf (-54)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (-88)) (.leaf (-116))) (.node (.leaf (141)) (.leaf (0)))) (.node (.node (.leaf (-93)) (.leaf (0))) (.node (.leaf (-112)) (.leaf (0))))) (.node (.node (.node (.leaf (94)) (.leaf (0))) (.node (.leaf (119)) (.leaf (0)))) (.node (.node (.leaf (129)) (.leaf (0))) (.node (.leaf (138)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (-132)) (.leaf (126))) (.node (.leaf (-114)) (.leaf (0)))) (.node (.node (.leaf (-99)) (.leaf (0))) (.node (.leaf (-125)) (.leaf (0))))) (.node (.node (.node (.leaf (75)) (.leaf (0))) (.node (.leaf (113)) (.leaf (0)))) (.node (.node (.leaf (-128)) (.leaf (0))) (.node (.leaf (89)) (.leaf (0))))))))))
def inv_17 : BTree Nat := .node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (68)) (.leaf (206))) (.node (.leaf (180)) (.leaf (0)))) (.node (.node (.leaf (7)) (.leaf (0))) (.node (.leaf (12)) (.leaf (0))))) (.node (.node (.node (.leaf (207)) (.leaf (69))) (.node (.leaf (288)) (.leaf (0)))) (.node (.node (.leaf (29)) (.leaf (0))) (.node (.leaf (24)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (127)) (.leaf (110))) (.node (.leaf (216)) (.leaf (0)))) (.node (.node (.leaf (65)) (.leaf (0))) (.node (.leaf (48)) (.leaf (0))))) (.node (.node (.node (.leaf (25)) (.leaf (0))) (.node (.leaf (135)) (.leaf (0)))) (.node (.node (.leaf (118)) (.leaf (0))) (.node (.leaf (8)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (109)) (.leaf (52))) (.node (.leaf (226)) (.leaf (0)))) (.node (.node (.leaf (2)) (.leaf (0))) (.node (.leaf (215)) (.leaf (0))))) (.node (.node (.node (.leaf (193)) (.leaf (0))) (.node (.leaf (244)) (.leaf (0)))) (.node (.node (.leaf (267)) (.leaf (0))) (.node (.leaf (32)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (51)) (.leaf (125))) (.node (.leaf (225)) (.leaf (0)))) (.node (.node (.leaf (217)) (.leaf (0))) (.node (.leaf (19)) (.leaf (0))))) (.node (.node (.node (.leaf (15)) (.leaf (0))) (.node (.leaf (219)) (.leaf (0)))) (.node (.node (.leaf (245)) (.leaf (0))) (.node (.leaf (194)) (.leaf (0)))))))) (.node (.node (.node (.node (.node (.node (.leaf (130)) (.leaf (163))) (.node (.leaf (153)) (.leaf (0)))) (.node (.node (.leaf (196)) (.leaf (0))) (.node (.leaf (248)) (.leaf (0))))) (.node (.node (.node (.leaf (214)) (.leaf (0))) (.node (.leaf (42)) (.leaf (0)))) (.node (.node (.leaf (16)) (.leaf (0))) (.node (.leaf (3)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (9)) (.leaf (14))) (.node (.leaf (281)) (.leaf (0)))) (.node (.node (.leaf (276)) (.leaf (0))) (.node (.leaf (30)) (.leaf (0))))) (.node (.node (.node (.leaf (140)) (.leaf (0))) (.node (.leaf (257)) (.leaf (0)))) (.node (.node (.leaf (249)) (.leaf (0))) (.node (.leaf (254)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (31)) (.leaf (26))) (.node (.leaf (151)) (.leaf (0)))) (.node (.node (.leaf (13)) (.leaf (0))) (.node (.leaf (277)) (.leaf (0))))) (.node (.node (.node (.leaf (146)) (.leaf (0))) (.node (.leaf (201)) (.leaf (0)))) (.node (.node (.leaf (258)) (.leaf (0))) (.node (.leaf (141)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (271)) (.leaf (113))) (.node (.leaf (154)) (.leaf (0)))) (.node (.node (.leaf (184)) (.leaf (0))) (.node (.leaf (148)) (.leaf (0))))) (.node (.node (.node (.leaf (20)) (.leaf (0))) (.node (.leaf (33)) (.leaf (0)))) (.node (.node (.leaf (59)) (.leaf (0))) (.node (.leaf (166)) (.leaf (0))))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf (286)) (.leaf (160))) (.node (.leaf (90)) (.leaf (0)))) (.node (.node (.leaf (121)) (.leaf (0))) (.node (.leaf (264)) (.leaf (0))))) (.node (.node (.node (.leaf (112)) (.leaf (0))) (.node (.leaf (39)) (.leaf (0)))) (.node (.node (.leaf (120)) (.leaf (0))) (.node (.leaf (71)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (179)) (.leaf (176))) (.node (.leaf (246)) (.leaf (0)))) (.node (.node (.leaf (134)) (.leaf (0))) (.node (.leaf (266)) (.leaf (0))))) (.node (.node (.node (.leaf (64)) (.leaf (0))) (.node (.leaf (99)) (.leaf (0)))) (.node (.node (.leaf (116)) (.leaf (0))) (.node (.leaf (55)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (114)) (.leaf (105))) (.node (.leaf (115)) (.leaf (0)))) (.node (.node (.leaf (173)) (.leaf (0))) (.node (.leaf (199)) (.leaf (0))))) (.node (.node (.node (.leaf (229)) (.leaf (0))) (.node (.leaf (220)) (.leaf (0)))) (.node (.node (.leaf (283)) (.leaf (0))) (.node (.leaf (5)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (35)) (.leaf (239))) (.node (.leaf (98)) (.leaf (0)))) (.node (.node (.leaf (247)) (.leaf (0))) (.node (.leaf (222)) (.leaf (0))))) (.node (.node (.node (.leaf (189)) (.leaf (0))) (.node (.leaf (171)) (.leaf (0)))) (.node (.node (.leaf (187)) (.leaf (0))) (.node (.leaf (123)) (.leaf (0)))))))) (.node (.node (.node (.node (.node (.node (.leaf (238)) (.leaf (34))) (.node (.leaf (81)) (.leaf (0)))) (.node (.node (.leaf (221)) (.leaf (0))) (.node (.leaf (185)) (.leaf (0))))) (.node (.node (.node (.leaf (124)) (.leaf (0))) (.node (.leaf (188)) (.leaf (0)))) (.node (.node (.leaf (170)) (.leaf (0))) (.node (.leaf (190)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (104)) (.leaf (131))) (.node (.leaf (132)) (.leaf (0)))) (.node (.node (.leaf (233)) (.leaf (0))) (.node (.leaf (172)) (.leaf (0))))) (.node (.node (.node (.leaf (22)) (.leaf (0))) (.node (.leaf (235)) (.leaf (0)))) (.node (.node (.leaf (268)) (.leaf (0))) (.node (.leaf (181)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (177)) (.leaf (287))) (.node (.leaf (186)) (.leaf (0)))) (.node (.node (.leaf (218)) (.leaf (0))) (.node (.leaf (117)) (.leaf (0))))) (.node (.node (.node (.leaf (38)) (.leaf (0))) (.node (.leaf (133)) (.leaf (0)))) (.node (.node (.leaf (82)) (.leaf (0))) (.node (.leaf (47)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (159)) (.leaf (178))) (.node (.leaf (72)) (.leaf (0)))) (.node (.node (.leaf (168)) (.leaf (0))) (.node (.leaf (122)) (.leaf (0))))) (.node (.node (.node (.leaf (70)) (.leaf (0))) (.node (.leaf (119)) (.leaf (0)))) (.node (.node (.leaf (56)) (.leaf (0))) (.node (.leaf (129)) (.leaf (0)))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (37)) (.leaf (191))) (.node (.leaf (195)) (.leaf (0)))) (.node (.node (.leaf (54)) (.leaf (0))) (.node (.leaf (272)) (.leaf (0))))) (.node (.node (.node (.leaf (211)) (.leaf (0))) (.node (.leaf (231)) (.leaf (0)))) (.node (.node (.leaf (11)) (.leaf (0))) (.node (.leaf (102)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (44)) (.leaf (111))) (.node (.leaf (232)) (.leaf (0)))) (.node (.node (.leaf (101)) (.leaf (0))) (.node (.leaf (285)) (.leaf (0))))) (.node (.node (.node (.leaf (17)) (.leaf (0))) (.node (.leaf (66)) (.leaf (0)))) (.node (.node (.leaf (50)) (.leaf (0))) (.node (.leaf (85)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (89)) (.leaf (209))) (.node (.leaf (227)) (.leaf (0)))) (.node (.node (.leaf (156)) (.leaf (0))) (.node (.leaf (234)) (.leaf (0))))) (.node (.node (.node (.leaf (97)) (.leaf (0))) (.node (.leaf (274)) (.leaf (0)))) (.node (.node (.leaf (251)) (.leaf (0))) (.node (.leaf (255)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (174)) (.leaf (269))) (.node (.leaf (165)) (.leaf (0)))) (.node (.node (.leaf (282)) (.leaf (0))) (.node (.leaf (21)) (.leaf (0))))) (.node (.node (.node (.leaf (158)) (.leaf (0))) (.node (.leaf (136)) (.leaf (0)))) (.node (.node (.leaf (260)) (.leaf (0))) (.node (.leaf (145)) (.leaf (0)))))))) (.node (.node (.node (.node (.node (.node (.leaf (107)) (.leaf (212))) (.node (.leaf (108)) (.leaf (0)))) (.node (.node (.leaf (46)) (.leaf (0))) (.node (.leaf (169)) (.leaf (0))))) (.node (.node (.node (.leaf (205)) (.leaf (0))) (.node (.leaf (162)) (.leaf (0)))) (.node (.node (.leaf (58)) (.leaf (0))) (.node (.leaf (230)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (76)) (.leaf (45))) (.node (.leaf (252)) (.leaf (0)))) (.node (.node (.leaf (261)) (.leaf (0))) (.node (.leaf (43)) (.leaf (0))))) (.node (.node (.node (.leaf (149)) (.leaf (0))) (.node (.leaf (242)) (.leaf (0)))) (.node (.node (.leaf (284)) (.leaf (0))) (.node (.leaf (87)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (74)) (.leaf (224))) (.node (.leaf (167)) (.leaf (0)))) (.node (.node (.leaf (202)) (.leaf (0))) (.node (.leaf (241)) (.leaf (0))))) (.node (.node (.node (.leaf (95)) (.leaf (0))) (.node (.leaf (100)) (.leaf (0)))) (.node (.node (.leaf (279)) (.leaf (0))) (.node (.leaf (96)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (92)) (.leaf (143))) (.node (.leaf (57)) (.leaf (0)))) (.node (.node (.leaf (152)) (.leaf (0))) (.node (.leaf (6)) (.leaf (0))))) (.node (.node (.node (.leaf (138)) (.leaf (0))) (.node (.leaf (27)) (.leaf (0)))) (.node (.node (.leaf (18)) (.leaf (0))) (.node (.leaf (94)) (.leaf (0))))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf (142)) (.leaf (75))) (.node (.leaf (40)) (.leaf (0)))) (.node (.node (.leaf (23)) (.leaf (0))) (.node (.leaf (280)) (.leaf (0))))) (.node (.node (.node (.leaf (77)) (.leaf (0))) (.node (.leaf (0)) (.leaf (0)))) (.node (.node (.leaf (10)) (.leaf (0))) (.node (.leaf (139)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (223)) (.leaf (91))) (.node (.leaf (265)) (.leaf (0)))) (.node (.node (.leaf (240)) (.leaf (0))) (.node (.leaf (250)) (.leaf (0))))) (.node (.node (.node (.leaf (79)) (.leaf (0))) (.node (.leaf (278)) (.leaf (0)))) (.node (.node (.leaf (83)) (.leaf (0))) (.node (.leaf (78)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (62)) (.leaf (93))) (.node (.leaf (144)) (.leaf (0)))) (.node (.node (.leaf (60)) (.leaf (0))) (.node (.leaf (262)) (.leaf (0))))) (.node (.node (.node (.leaf (88)) (.leaf (0))) (.node (.leaf (236)) (.leaf (0)))) (.node (.node (.leaf (243)) (.leaf (0))) (.node (.leaf (197)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (164)) (.leaf (106))) (.node (.leaf (126)) (.leaf (0)))) (.node (.node (.leaf (263)) (.leaf (0))) (.node (.leaf (63)) (.leaf (0))))) (.node (.node (.node (.leaf (182)) (.leaf (0))) (.node (.leaf (41)) (.leaf (0)))) (.node (.node (.leaf (270)) (.leaf (0))) (.node (.leaf (204)) (.leaf (0)))))))) (.node (.node (.node (.node (.node (.node (.leaf (161)) (.leaf (175))) (.node (.leaf (213)) (.leaf (0)))) (.node (.node (.leaf (4)) (.leaf (0))) (.node (.leaf (150)) (.leaf (0))))) (.node (.node (.node (.leaf (253)) (.leaf (0))) (.node (.leaf (259)) (.leaf (0)))) (.node (.node (.leaf (137)) (.leaf (0))) (.node (.leaf (157)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (208)) (.leaf (73))) (.node (.leaf (228)) (.leaf (0)))) (.node (.node (.leaf (198)) (.leaf (0))) (.node (.leaf (155)) (.leaf (0))))) (.node (.node (.node (.leaf (256)) (.leaf (0))) (.node (.leaf (203)) (.leaf (0)))) (.node (.node (.leaf (275)) (.leaf (0))) (.node (.leaf (80)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (128)) (.leaf (61))) (.node (.leaf (200)) (.leaf (0)))) (.node (.node (.leaf (237)) (.leaf (0))) (.node (.leaf (84)) (.leaf (0))))) (.node (.node (.node (.leaf (86)) (.leaf (0))) (.node (.leaf (67)) (.leaf (0)))) (.node (.node (.leaf (49)) (.leaf (0))) (.node (.leaf (1)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (192)) (.leaf (53))) (.node (.leaf (147)) (.leaf (0)))) (.node (.node (.leaf (273)) (.leaf (0))) (.node (.leaf (36)) (.leaf (0))))) (.node (.node (.node (.leaf (103)) (.leaf (0))) (.node (.leaf (28)) (.leaf (0)))) (.node (.node (.leaf (183)) (.leaf (0))) (.node (.leaf (210)) (.leaf (0))))))))))
def wits_17 : BTree (Nat × Nat × Int) := .node (.node (.node (.node (.leaf ((11, 11, 0))) (.leaf ((6, 6, 0)))) (.node (.leaf ((4, 4, 0))) (.leaf ((2, 2, 0))))) (.node (.node (.leaf ((6, 6, 0))) (.leaf ((4, 4, 0)))) (.node (.leaf ((8, 8, 0))) (.leaf ((0, 0, 0)))))) (.node (.node (.node (.leaf ((2, 9, 0))) (.leaf ((2, 2, 0)))) (.node (.leaf ((6, 6, 0))) (.leaf ((0, 0, 0))))) (.node (.node (.leaf ((8, 8, 0))) (.leaf ((0, 0, 0)))) (.node (.leaf ((4, 4, 0))) (.leaf ((0, 0, 0))))))
theorem exists_centered_asms_17 : ∃ M, IsCenteredASMS 17 M :=
  ⟨matFnT 17 mat_17, checkCenteredASMST_sound 17 mat_17 inv_17 wits_17 (by decide)⟩

def mat_19 : BTree Int := .node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (9)) (.leaf (140))) (.node (.leaf (139)) (.leaf (0)))) (.node (.node (.leaf (-69)) (.leaf (5))) (.node (.leaf (-72)) (.leaf (0))))) (.node (.node (.node (.leaf (49)) (.leaf (-92))) (.node (.leaf (-11)) (.leaf (0)))) (.node (.node (.leaf (107)) (.leaf (51))) (.node (.leaf (121)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (154)) (.leaf (-157))) (.node (.leaf (145)) (.leaf (0)))) (.node (.node (.leaf (119)) (.leaf (66))) (.node (.leaf (-51)) (.leaf (0))))) (.node (.node (.node (.leaf (-106)) (.leaf (-116))) (.node (.leaf (112)) (.leaf (0)))) (.node (.node (.leaf (33)) (.leaf (0))) (.node (.leaf (-16)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (109)) (.leaf (-67))) (.node (.leaf (117)) (.leaf (0)))) (.node (.node (.leaf (114)) (.leaf (-36))) (.node (.leaf (-5)) (.leaf (0))))) (.node (.node (.node (.leaf (86)) (.leaf (95))) (.node (.leaf (-30)) (.leaf (0)))) (.node (.node (.leaf (98)) (.leaf (16))) (.node (.leaf (161)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (-160)) (.leaf (0))) (.node (.leaf (22)) (.leaf (0)))) (.node (.node (.leaf (-174)) (.leaf (17))) (.node (.leaf (-123)) (.leaf (0))))) (.node (.node (.node (.leaf (-15)) (.leaf (24))) (.node (.leaf (-176)) (.leaf (0)))) (.node (.node (.leaf (14)) (.leaf (0))) (.node (.leaf (42)) (.leaf (0)))))))) (.node (.node (.node (.node (.node (.node (.leaf (87)) (.leaf (-57))) (.node (.leaf (63)) (.leaf (0)))) (.node (.node (.leaf (-82)) (.leaf (-97))) (.node (.leaf (-128)) (.leaf (0))))) (.node (.node (.node (.leaf (108)) (.leaf (-8))) (.node (.leaf (-146)) (.leaf (0)))) (.node (.node (.leaf (-119)) (.leaf (-27))) (.node (.leaf (-47)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (-9)) (.leaf (133))) (.node (.leaf (10)) (.leaf (0)))) (.node (.node (.leaf (120)) (.leaf (-21))) (.node (.leaf (80)) (.leaf (0))))) (.node (.node (.node (.leaf (168)) (.leaf (-61))) (.node (.leaf (11)) (.leaf (0)))) (.node (.node (.leaf (131)) (.leaf (0))) (.node (.leaf (-52)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (-137)) (.leaf (125))) (.node (.leaf (-14)) (.leaf (0)))) (.node (.node (.leaf (163)) (.leaf (59))) (.node (.leaf (83)) (.leaf (0))))) (.node (.node (.node (.leaf (-79)) (.leaf (57))) (.node (.leaf (13)) (.leaf (0)))) (.node (.node (.leaf (-180)) (.leaf (0))) (.node (.leaf (166)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (-81)) (.leaf (26))) (.node (.leaf (126)) (.leaf (0)))) (.node (.node (.leaf (64)) (.leaf (-60))) (.node (.leaf (21)) (.leaf (0))))) (.node (.node (.node (.leaf (-86)) (.leaf (52))) (.node (.leaf (-62)) (.leaf (0)))) (.node (.node (.leaf (-159)) (.leaf (0))) (.node (.leaf (143)) (.leaf (0))))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf (-118)) (.leaf (-83))) (.node (.leaf (-34)) (.leaf (0)))) (.node (.node (.leaf (105)) (.leaf (136))) (.node (.leaf (44)) (.leaf (0))))) (.node (.node (.node (.leaf (148)) (.leaf (104))) (.node (.leaf (164)) (.leaf (0)))) (.node (.node (.leaf (-74)) (.leaf (-55))) (.node (.leaf (-50)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (-46)) (.leaf (147))) (.node (.leaf (129)) (.leaf (0)))) (.node (.node (.leaf (84)) (.leaf (-26))) (.node (.leaf (48)) (.leaf (0))))) (.node (.node (.node (.leaf (78)) (.leaf (-93))) (.node (.leaf (-142)) (.leaf (0)))) (.node (.node (.leaf (153)) (.leaf (0))) (.node (.leaf (-95)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (-132)) (.leaf (144))) (.node (.leaf (158)) (.leaf (0)))) (.node (.node (.leaf (75)) (.leaf (-23))) (.node (.leaf (-136)) (.leaf (0))))) (.node (.node (.node (.leaf (-169)) (.leaf (1))) (.node (.leaf (-32)) (.leaf (0)))) (.node (.node (.leaf (-94)) (.leaf (0))) (.node (.leaf (-155)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (122)) (.leaf (-66))) (.node (.leaf (111)) (.leaf (0)))) (.node (.node (.leaf (-100)) (.leaf (25))) (.node (.leaf (150)) (.leaf (0))))) (.node (.node (.node (.leaf (88)) (.leaf (2))) (.node (.leaf (6)) (.leaf (0)))) (.node (.node (.leaf (-167)) (.leaf (0))) (.node (.leaf (68)) (.leaf (0)))))))) (.node (.node (.node (.node (.node (.node (.leaf (179)) (.leaf (-1))) (.node (.leaf (-43)) (.leaf (0)))) (.node (.node (.leaf (71)) (.leaf (-76))) (.node (.leaf (-177)) (.leaf (0))))) (.node (.node (.node (.leaf (89)) (.leaf (7))) (.node (.leaf (-170)) (.leaf (0)))) (.node (.node (.leaf (127)) (.leaf (-178))) (.node (.leaf (-156)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (-130)) (.leaf (-121))) (.node (.leaf (29)) (.leaf (0)))) (.node (.node (.leaf (-77)) (.leaf (19))) (.node (.leaf (45)) (.leaf (0))))) (.node (.node (.node (.leaf (90)) (.leaf (37))) (.node (.leaf (-165)) (.leaf (0)))) (.node (.node (.leaf (-113)) (.leaf (0))) (.node (.leaf (-2)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (-85)) (.leaf (134))) (.node (.leaf (-151)) (.leaf (0)))) (.node (.node (.leaf (-103)) (.leaf (50))) (.node (.leaf (55)) (.leaf (0))))) (.node (.node (.node (.leaf (124)) (.leaf (27))) (.node (.leaf (96)) (.leaf (0)))) (.node (.node (.leaf (-70)) (.leaf (0))) (.node (.leaf (178)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (102)) (.leaf (99))) (.node (.leaf (175)) (.leaf (0)))) (.node (.node (.leaf (-31)) (.leaf (35))) (.node (.leaf (-133)) (.leaf (0))))) (.node (.node (.node (.leaf (-110)) (.leaf (67))) (.node (.leaf (-41)) (.leaf (0)))) (.node (.node (.leaf (135)) (.leaf (0))) (.node (.leaf (-149)) (.leaf (0)))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (138)) (.leaf (-18))) (.node (.leaf (-10)) (.leaf (0)))) (.node (.node (.leaf (-124)) (.leaf (-141))) (.node (.leaf (72)) (.leaf (0))))) (.node (.node (.node (.leaf (85)) (.leaf (-104))) (.node (.leaf (-172)) (.leaf (0)))) (.node (.node (.leaf (74)) (.leaf (4))) (.node (.leaf (-3)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (-108)) (.leaf (157))) (.node (.leaf (-135)) (.leaf (0)))) (.node (.node (.leaf (-91)) (.leaf (-40))) (.node (.leaf (-48)) (.leaf (0))))) (.node (.node (.node (.leaf (82)) (.leaf (116))) (.node (.leaf (142)) (.leaf (0)))) (.node (.node (.leaf (31)) (.leaf (0))) (.node (.leaf (115)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (81)) (.leaf (39))) (.node (.leaf (-158)) (.leaf (0)))) (.node (.node (.leaf (-90)) (.leaf (23))) (.node (.leaf (141)) (.leaf (0))))) (.node (.node (.node (.leaf (-73)) (.leaf (20))) (.node (.leaf (62)) (.leaf (0)))) (.node (.node (.leaf (77)) (.leaf (0))) (.node (.leaf (-161)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (-179)) (.leaf (-56))) (.node (.leaf (-22)) (.leaf (0)))) (.node (.node (.leaf (180)) (.leaf (-17))) (.node (.leaf (-150)) (.leaf (0))))) (.node (.node (.node (.leaf (-88)) (.leaf (-24))) (.node (.leaf (170)) (.leaf (0)))) (.node (.node (.leaf (171)) (.leaf (0))) (.node (.leaf (-68)) (.leaf (0)))))))) (.node (.node (.node (.node (.node (.node (.leaf (160)) (.leaf (58))) (.node (.leaf (43)) (.leaf (0)))) (.node (.node (.leaf (-78)) (.leaf (76))) (.node (.leaf (128)) (.leaf (0))))) (.node (.node (.node (.leaf (46)) (.leaf (-7))) (.node (.leaf (176)) (.leaf (0)))) (.node (.node (.leaf (-84)) (.leaf (65))) (.node (.leaf (47)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (118)) (.leaf (-12))) (.node (.leaf (34)) (.leaf (0)))) (.node (.node (.leaf (-98)) (.leaf (-152))) (.node (.leaf (-45)) (.leaf (0))))) (.node (.node (.node (.leaf (-114)) (.leaf (61))) (.node (.leaf (-164)) (.leaf (0)))) (.node (.node (.leaf (-131)) (.leaf (0))) (.node (.leaf (54)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (-49)) (.leaf (-125))) (.node (.leaf (167)) (.leaf (0)))) (.node (.node (.leaf (-163)) (.leaf (-53))) (.node (.leaf (-101)) (.leaf (0))))) (.node (.node (.node (.leaf (69)) (.leaf (38))) (.node (.leaf (-96)) (.leaf (0)))) (.node (.node (.leaf (100)) (.leaf (0))) (.node (.leaf (-166)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (132)) (.leaf (-99))) (.node (.leaf (-126)) (.leaf (0)))) (.node (.node (.leaf (-33)) (.leaf (60))) (.node (.leaf (152)) (.leaf (0))))) (.node (.node (.node (.leaf (169)) (.leaf (-28))) (.node (.leaf (32)) (.leaf (0)))) (.node (.node (.leaf (-145)) (.leaf (0))) (.node (.leaf (149)) (.leaf (0))))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf (130)) (.leaf (101))) (.node (.leaf (-29)) (.leaf (0)))) (.node (.node (.leaf (106)) (.leaf (97))) (.node (.leaf (-44)) (.leaf (0))))) (.node (.node (.node (.leaf (-154)) (.leaf (8))) (.node (.leaf (165)) (.leaf (0)))) (.node (.node (.leaf (91)) (.leaf (-38))) (.node (.leaf (53)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (-138)) (.leaf (-147))) (.node (.leaf (-139)) (.leaf (0)))) (.node (.node (.leaf (-127)) (.leaf (173))) (.node (.leaf (-80)) (.leaf (0))))) (.node (.node (.node (.leaf (-71)) (.leaf (93))) (.node (.leaf (172)) (.leaf (0)))) (.node (.node (.leaf (-153)) (.leaf (0))) (.node (.leaf (-20)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (-102)) (.leaf (-144))) (.node (.leaf (-171)) (.leaf (0)))) (.node (.node (.leaf (15)) (.leaf (-59))) (.node (.leaf (18)) (.leaf (0))))) (.node (.node (.node (.leaf (110)) (.leaf (-58))) (.node (.leaf (-13)) (.leaf (0)))) (.node (.node (.leaf (174)) (.leaf (0))) (.node (.leaf (155)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (-109)) (.leaf (40))) (.node (.leaf (-111)) (.leaf (0)))) (.node (.node (.leaf (70)) (.leaf (-25))) (.node (.leaf (-173)) (.leaf (0))))) (.node (.node (.node (.leaf (73)) (.leaf (-54))) (.node (.leaf (30)) (.leaf (0)))) (.node (.node (.leaf (151)) (.leaf (0))) (.node (.leaf (-143)) (.leaf (0)))))))) (.node (.node (.node (.node (.node (.node (.leaf (-122)) (.leaf (28))) (.node (.leaf (-117)) (.leaf (0)))) (.node (.node (.leaf (-168)) (.leaf (36))) (.node (.leaf (177)) (.leaf (0))))) (.node (.node (.node (.leaf (-89)) (.leaf (-115))) (.node (.leaf (-6)) (.leaf (0)))) (.node (.node (.leaf (-120)) (.leaf (162))) (.node (.leaf (156)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (-87)) (.leaf (56))) (.node (.leaf (-63)) (.leaf (0)))) (.node (.node (.leaf (94)) (.leaf (-19))) (.node (.leaf (123)) (.leaf (0))))) (.node (.node (.node (.leaf (-75)) (.leaf (-37))) (.node (.leaf (146)) (.leaf (0)))) (.node (.node (.leaf (113)) (.leaf (0))) (.node (.leaf (-42)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (-148)) (.leaf (-134))) (.node (.leaf (159)) (.leaf (0)))) (.node (.node (.leaf (103)) (.leaf (3))) (.node (.leaf (-4)) (.leaf (0))))) (.node (.node (.node (.leaf (-105)) (.leaf (-65))) (.node (.leaf (-112)) (.leaf (0)))) (.node (.node (.leaf (-64)) (.leaf (0))) (.node (.leaf (-162)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (137)) (.leaf (92))) (.node (.leaf (-175)) (.leaf (0)))) (.node (.node (.leaf (-107)) (.leaf (-35))) (.node (.leaf (12)) (.leaf (0))))) (.node (.node (.node (.leaf (79)) (.leaf (-39))) (.node (.leaf (41)) (.leaf (0)))) (.node (.node (.leaf (-129)) (.leaf (0))) (.node (.leaf (-140)) (.leaf (0))))))))))
def inv_19 : BTree Nat := .node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (108)) (.leaf (325))) (.node (.leaf (244)) (.leaf (0)))) (.node (.node (.leaf (304)) (.leaf (256))) (.node (.leaf (223)) (.leaf (0))))) (.node (.node (.node (.leaf (15)) (.leaf (36))) (.node (.leaf (243)) (.leaf (0)))) (.node (.node (.leaf (101)) (.leaf (179))) (.node (.leaf (194)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (181)) (.leaf (287))) (.node (.leaf (328)) (.leaf (0)))) (.node (.node (.leaf (90)) (.leaf (231))) (.node (.leaf (263)) (.leaf (0))))) (.node (.node (.node (.leaf (10)) (.leaf (46))) (.node (.leaf (207)) (.leaf (0)))) (.node (.node (.leaf (249)) (.leaf (0))) (.node (.leaf (349)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (161)) (.leaf (82))) (.node (.leaf (195)) (.leaf (0)))) (.node (.node (.leaf (17)) (.leaf (34))) (.node (.leaf (297)) (.leaf (0))))) (.node (.node (.node (.leaf (255)) (.leaf (305))) (.node (.leaf (277)) (.leaf (0)))) (.node (.node (.leaf (326)) (.leaf (89))) (.node (.leaf (316)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (230)) (.leaf (109))) (.node (.leaf (317)) (.leaf (0)))) (.node (.node (.leaf (288)) (.leaf (162))) (.node (.leaf (327)) (.leaf (0))))) (.node (.node (.node (.leaf (65)) (.leaf (29))) (.node (.leaf (353)) (.leaf (0)))) (.node (.node (.leaf (348)) (.leaf (0))) (.node (.leaf (250)) (.leaf (0)))))))) (.node (.node (.node (.node (.node (.node (.leaf (184)) (.leaf (212))) (.node (.leaf (209)) (.leaf (0)))) (.node (.node (.leaf (175)) (.leaf (266))) (.node (.leaf (360)) (.leaf (0))))) (.node (.node (.node (.leaf (267)) (.leaf (176))) (.node (.leaf (240)) (.leaf (0)))) (.node (.node (.leaf (211)) (.leaf (165))) (.node (.leaf (210)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (24)) (.leaf (174))) (.node (.leaf (170)) (.leaf (0)))) (.node (.node (.leaf (173)) (.leaf (5))) (.node (.leaf (189)) (.leaf (0))))) (.node (.node (.node (.leaf (196)) (.leaf (197))) (.node (.leaf (280)) (.leaf (0)))) (.node (.node (.leaf (111)) (.leaf (0))) (.node (.leaf (92)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (71)) (.leaf (58))) (.node (.leaf (337)) (.leaf (0)))) (.node (.node (.leaf (289)) (.leaf (221))) (.node (.leaf (312)) (.leaf (0))))) (.node (.node (.node (.leaf (202)) (.leaf (84))) (.node (.leaf (292)) (.leaf (0)))) (.node (.node (.leaf (192)) (.leaf (0))) (.node (.leaf (279)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (341)) (.leaf (290))) (.node (.leaf (313)) (.leaf (0)))) (.node (.node (.leaf (57)) (.leaf (52))) (.node (.leaf (283)) (.leaf (0))))) (.node (.node (.node (.leaf (103)) (.leaf (322))) (.node (.leaf (291)) (.leaf (0)))) (.node (.node (.leaf (281)) (.leaf (0))) (.node (.leaf (193)) (.leaf (0))))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf (358)) (.leaf (50))) (.node (.leaf (226)) (.leaf (0)))) (.node (.node (.leaf (53)) (.leaf (177))) (.node (.leaf (120)) (.leaf (0))))) (.node (.node (.node (.leaf (164)) (.leaf (43))) (.node (.leaf (257)) (.leaf (0)))) (.node (.node (.leaf (68)) (.leaf (107))) (.node (.leaf (37)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (239)) (.leaf (87))) (.node (.leaf (130)) (.leaf (0)))) (.node (.node (.leaf (85)) (.leaf (138))) (.node (.leaf (187)) (.leaf (0))))) (.node (.node (.node (.leaf (22)) (.leaf (156))) (.node (.leaf (246)) (.leaf (0)))) (.node (.node (.leaf (282)) (.leaf (0))) (.node (.leaf (169)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (166)) (.leaf (40))) (.node (.leaf (247)) (.leaf (0)))) (.node (.node (.leaf (48)) (.leaf (218))) (.node (.leaf (152)) (.leaf (0))))) (.node (.node (.node (.leaf (19)) (.leaf (21))) (.node (.leaf (129)) (.leaf (0)))) (.node (.node (.leaf (98)) (.leaf (0))) (.node (.leaf (245)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (35)) (.leaf (30))) (.node (.leaf (338)) (.leaf (0)))) (.node (.node (.leaf (73)) (.leaf (236))) (.node (.leaf (301)) (.leaf (0))))) (.node (.node (.node (.leaf (7)) (.leaf (270))) (.node (.leaf (186)) (.leaf (0)))) (.node (.node (.leaf (299)) (.leaf (0))) (.node (.leaf (91)) (.leaf (0)))))))) (.node (.node (.node (.node (.node (.node (.leaf (88)) (.leaf (49))) (.node (.leaf (18)) (.leaf (0)))) (.node (.node (.leaf (62)) (.leaf (183))) (.node (.leaf (203)) (.leaf (0))))) (.node (.node (.node (.leaf (178)) (.leaf (72))) (.node (.leaf (140)) (.leaf (0)))) (.node (.node (.leaf (69)) (.leaf (238))) (.node (.leaf (334)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (137)) (.leaf (104))) (.node (.leaf (168)) (.leaf (0)))) (.node (.node (.leaf (106)) (.leaf (359))) (.node (.leaf (149)) (.leaf (0))))) (.node (.node (.node (.leaf (157)) (.leaf (3))) (.node (.leaf (314)) (.leaf (0)))) (.node (.node (.leaf (188)) (.leaf (0))) (.node (.leaf (336)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (237)) (.leaf (54))) (.node (.leaf (355)) (.leaf (0)))) (.node (.node (.leaf (11)) (.leaf (16))) (.node (.leaf (284)) (.leaf (0))))) (.node (.node (.node (.leaf (271)) (.leaf (26))) (.node (.leaf (167)) (.leaf (0)))) (.node (.node (.leaf (110)) (.leaf (0))) (.node (.leaf (261)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (217)) (.leaf (67))) (.node (.leaf (153)) (.leaf (0)))) (.node (.node (.leaf (60)) (.leaf (185))) (.node (.leaf (248)) (.leaf (0))))) (.node (.node (.node (.leaf (2)) (.leaf (1))) (.node (.leaf (148)) (.leaf (0)))) (.node (.node (.leaf (315)) (.leaf (0))) (.node (.leaf (97)) (.leaf (0)))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (25)) (.leaf (105))) (.node (.leaf (208)) (.leaf (0)))) (.node (.node (.leaf (295)) (.leaf (201))) (.node (.leaf (172)) (.leaf (0))))) (.node (.node (.node (.leaf (275)) (.leaf (8))) (.node (.leaf (343)) (.leaf (0)))) (.node (.node (.leaf (258)) (.leaf (339))) (.node (.leaf (214)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (77)) (.leaf (307))) (.node (.leaf (351)) (.leaf (0)))) (.node (.node (.leaf (285)) (.leaf (273))) (.node (.leaf (150)) (.leaf (0))))) (.node (.node (.node (.leaf (117)) (.leaf (268))) (.node (.leaf (225)) (.leaf (0)))) (.node (.node (.leaf (264)) (.leaf (0))) (.node (.leaf (309)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (139)) (.leaf (33))) (.node (.leaf (134)) (.leaf (0)))) (.node (.node (.leaf (95)) (.leaf (253))) (.node (.leaf (220)) (.leaf (0))))) (.node (.node (.node (.leaf (147)) (.leaf (136))) (.node (.leaf (160)) (.leaf (0)))) (.node (.node (.leaf (55)) (.leaf (0))) (.node (.leaf (227)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (234)) (.leaf (259))) (.node (.leaf (356)) (.leaf (0)))) (.node (.node (.leaf (81)) (.leaf (163))) (.node (.leaf (310)) (.leaf (0))))) (.node (.node (.node (.leaf (216)) (.leaf (276))) (.node (.leaf (320)) (.leaf (0)))) (.node (.node (.leaf (331)) (.leaf (0))) (.node (.leaf (45)) (.leaf (0)))))))) (.node (.node (.node (.node (.node (.node (.leaf (159)) (.leaf (9))) (.node (.leaf (228)) (.leaf (0)))) (.node (.node (.leaf (155)) (.leaf (144))) (.node (.leaf (344)) (.leaf (0))))) (.node (.node (.node (.leaf (251)) (.leaf (119))) (.node (.leaf (56)) (.leaf (0)))) (.node (.node (.leaf (44)) (.leaf (199))) (.node (.leaf (32)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (124)) (.leaf (323))) (.node (.leaf (94)) (.leaf (0)))) (.node (.node (.leaf (242)) (.leaf (232))) (.node (.leaf (112)) (.leaf (0))))) (.node (.node (.node (.leaf (83)) (.leaf (146))) (.node (.leaf (298)) (.leaf (0)))) (.node (.node (.leaf (151)) (.leaf (0))) (.node (.leaf (357)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (122)) (.leaf (38))) (.node (.leaf (319)) (.leaf (0)))) (.node (.node (.leaf (78)) (.leaf (114))) (.node (.leaf (346)) (.leaf (0))))) (.node (.node (.node (.leaf (145)) (.leaf (224))) (.node (.leaf (293)) (.leaf (0)))) (.node (.node (.leaf (51)) (.leaf (0))) (.node (.leaf (300)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (142)) (.leaf (66))) (.node (.leaf (330)) (.leaf (0)))) (.node (.node (.leaf (23)) (.leaf (61))) (.node (.leaf (191)) (.leaf (0))))) (.node (.node (.node (.leaf (100)) (.leaf (31))) (.node (.leaf (0)) (.leaf (0)))) (.node (.node (.leaf (354)) (.leaf (0))) (.node (.leaf (59)) (.leaf (0))))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf (198)) (.leaf (63))) (.node (.leaf (13)) (.leaf (0)))) (.node (.node (.leaf (118)) (.leaf (252))) (.node (.leaf (75)) (.leaf (0))))) (.node (.node (.node (.leaf (125)) (.leaf (154))) (.node (.leaf (345)) (.leaf (0)))) (.node (.node (.leaf (28)) (.leaf (158))) (.node (.leaf (229)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (233)) (.leaf (296))) (.node (.leaf (93)) (.leaf (0)))) (.node (.node (.leaf (324)) (.leaf (143))) (.node (.leaf (113)) (.leaf (0))))) (.node (.node (.node (.leaf (127)) (.leaf (102))) (.node (.leaf (262)) (.leaf (0)))) (.node (.node (.leaf (303)) (.leaf (0))) (.node (.leaf (132)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (42)) (.leaf (4))) (.node (.leaf (190)) (.leaf (0)))) (.node (.node (.leaf (47)) (.leaf (123))) (.node (.leaf (329)) (.leaf (0))))) (.node (.node (.node (.leaf (12)) (.leaf (80))) (.node (.leaf (20)) (.leaf (0)))) (.node (.node (.leaf (41)) (.leaf (0))) (.node (.leaf (206)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (115)) (.leaf (79))) (.node (.leaf (347)) (.leaf (0)))) (.node (.node (.leaf (39)) (.leaf (141))) (.node (.leaf (265)) (.leaf (0))))) (.node (.node (.node (.leaf (278)) (.leaf (126))) (.node (.leaf (294)) (.leaf (0)))) (.node (.node (.leaf (260)) (.leaf (0))) (.node (.leaf (70)) (.leaf (0)))))))) (.node (.node (.node (.node (.node (.node (.leaf (219)) (.leaf (204))) (.node (.leaf (213)) (.leaf (0)))) (.node (.node (.leaf (27)) (.leaf (274))) (.node (.leaf (342)) (.leaf (0))))) (.node (.node (.node (.leaf (321)) (.leaf (241))) (.node (.leaf (171)) (.leaf (0)))) (.node (.node (.leaf (86)) (.leaf (6))) (.node (.leaf (352)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (272)) (.leaf (286))) (.node (.leaf (131)) (.leaf (0)))) (.node (.node (.leaf (306)) (.leaf (76))) (.node (.leaf (350)) (.leaf (0))))) (.node (.node (.node (.leaf (269)) (.leaf (116))) (.node (.leaf (335)) (.leaf (0)))) (.node (.node (.leaf (308)) (.leaf (0))) (.node (.leaf (318)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (182)) (.leaf (99))) (.node (.leaf (311)) (.leaf (0)))) (.node (.node (.leaf (205)) (.leaf (235))) (.node (.leaf (302)) (.leaf (0))))) (.node (.node (.node (.leaf (222)) (.leaf (215))) (.node (.leaf (200)) (.leaf (0)))) (.node (.node (.leaf (64)) (.leaf (0))) (.node (.leaf (332)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (254)) (.leaf (96))) (.node (.leaf (340)) (.leaf (0)))) (.node (.node (.leaf (14)) (.leaf (121))) (.node (.leaf (133)) (.leaf (0))))) (.node (.node (.node (.leaf (135)) (.leaf (128))) (.node (.leaf (180)) (.leaf (0)))) (.node (.node (.leaf (333)) (.leaf (0))) (.node (.leaf (74)) (.leaf (0))))))))))
def wits_19 : BTree (Nat × Nat × Int) := .node (.node (.node (.node (.leaf ((13, 13, 0))) (.leaf ((8, 8, 0)))) (.node (.leaf ((6, 6, 0))) (.leaf ((4, 4, 0))))) (.node (.node (.leaf ((8, 8, 0))) (.leaf ((6, 6, 0)))) (.node (.leaf ((10, 10, 0))) (.leaf ((2, 2, 0)))))) (.node (.node (.node (.leaf ((4, 11, 0))) (.leaf ((4, 4, 0)))) (.node (.leaf ((8, 8, 0))) (.leaf ((0, 0, 0))))) (.node (.node (.leaf ((10, 10, 0))) (.leaf ((2, 2, 0)))) (.node (.leaf ((6, 6, 0))) (.leaf ((0, 0, 0))))))
theorem exists_centered_asms_19 : ∃ M, IsCenteredASMS 19 M :=
  ⟨matFnT 19 mat_19, checkCenteredASMST_sound 19 mat_19 inv_19 wits_19 (by decide)⟩

end AbeASMS

/- ===== Module: ASMS_Langford.lean ===== -/
/-!
# Extended Langford Sequences L^h_{4,m} and QMR*(3,3,3) Blocks for All m ≥ 5

Pure `Init`-only Lean 4 (`v4.36.0`) formalization of:
- Explicit piecewise-linear extended Langford sequences `L^h_{4,m}` for ALL `m ≥ 5`
- Exact bijection proof via explicit inverse `langfordInv`
- Zero-sum triples `T[0..m]`, `QMR*(3,3,3)` blocks `makeM1/M2/M3`, strip blocks `makePBase/makeQBase`,
  and layer-pair splittings `makeLayerP/makeLayerQ` for `L0` and `Lm1`.
-/

namespace AbeASMS

inductive LangfordTag where
  | hole
  | fst (d : Nat)
  | snd (d : Nat)
  deriving DecidableEq

def langfordA3 (k d : Nat) : Nat :=
  if d = 4 * k - 1 then 2 * k
  else if d = 4 * k then 2 * k - 2
  else if d = 4 * k + 1 then 3 * k - 1
  else if d = 4 * k + 2 then 2 * k - 1
  else if d = 2 * k then 4 * k
  else if d % 2 = 1 then
    if 2 * k + 1 ≤ d then (4 * k - 1 - d) / 2 else (12 * k - 1 - d) / 2
  else
    if d ≤ 2 * k - 2 then (4 * k - 2 - d) / 2 else (12 * k - d) / 2

def langfordInv3 (k p : Nat) : LangfordTag :=
  if p ≤ k - 1 then .fst (4 * k - 1 - 2 * p)
  else if p ≤ 2 * k - 3 then .fst (4 * k - 2 - 2 * p)
  else if p = 2 * k - 2 then .fst (4 * k)
  else if p = 2 * k - 1 then .fst (4 * k + 2)
  else if p = 2 * k then .fst (4 * k - 1)
  else if p ≤ 3 * k - 2 then .snd (2 * p - 4 * k + 2)
  else if p = 3 * k - 1 then .fst (4 * k + 1)
  else if p ≤ 4 * k - 2 then .snd (2 * p - 4 * k + 1)
  else if p = 4 * k - 1 then .hole
  else if p = 4 * k then .fst (2 * k)
  else if p ≤ 5 * k - 1 then .fst (12 * k - 2 * p)
  else if p ≤ 6 * k - 3 then .fst (12 * k - 1 - 2 * p)
  else if p = 6 * k - 2 then .snd (4 * k)
  else if p = 6 * k - 1 then .snd (4 * k - 1)
  else if p = 6 * k then .snd (2 * k)
  else if p = 6 * k + 1 then .snd (4 * k + 2)
  else if p ≤ 7 * k - 1 then .snd (2 * p - 12 * k + 1)
  else if p = 7 * k then .snd (4 * k + 1)
  else .snd (2 * p - 12 * k)

def langfordA0 (k d : Nat) : Nat :=
  if d = 4 * k - 1 then 1
  else if d = 4 * k then 2 * k + 1
  else if d = 4 * k + 1 then 2 * k - 1
  else if d = 4 * k + 2 then 3 * k
  else if d = 4 * k + 3 then 2 * k
  else if d = 2 * k then 4 * k + 2
  else if d % 2 = 1 then
    if 2 * k + 1 ≤ d then (4 * k + 1 - d) / 2 else (12 * k + 3 - d) / 2
  else
    if d ≤ 2 * k - 2 then (4 * k - d) / 2 else (12 * k + 4 - d) / 2

def langfordInv0 (k p : Nat) : LangfordTag :=
  if p = 1 then .fst (4 * k - 1)
  else if p ≤ k then .fst (4 * k + 1 - 2 * p)
  else if p ≤ 2 * k - 2 then .fst (4 * k - 2 * p)
  else if p = 2 * k - 1 then .fst (4 * k + 1)
  else if p = 2 * k then .fst (4 * k + 3)
  else if p = 2 * k + 1 then .fst (4 * k)
  else if p ≤ 3 * k - 1 then .snd (2 * p - 4 * k)
  else if p = 3 * k then .fst (4 * k + 2)
  else if p ≤ 4 * k - 1 then .snd (2 * p - 4 * k - 1)
  else if p = 4 * k then .snd (4 * k - 1)
  else if p = 4 * k + 1 then .hole
  else if p = 4 * k + 2 then .fst (2 * k)
  else if p ≤ 5 * k + 1 then .fst (12 * k + 4 - 2 * p)
  else if p ≤ 6 * k - 1 then .fst (12 * k + 3 - 2 * p)
  else if p = 6 * k then .snd (4 * k + 1)
  else if p = 6 * k + 1 then .snd (4 * k)
  else if p = 6 * k + 2 then .snd (2 * k)
  else if p = 6 * k + 3 then .snd (4 * k + 3)
  else if p ≤ 7 * k + 1 then .snd (2 * p - 12 * k - 3)
  else if p = 7 * k + 2 then .snd (4 * k + 2)
  else .snd (2 * p - 12 * k - 4)

def langfordA1 (k d : Nat) : Nat :=
  if d = 4 * k - 1 then 2 * k
  else if d = 4 * k then 4 * k + 1
  else if d = 4 * k + 1 then 2 * k - 1
  else if d = 4 * k + 2 then 3 * k - 1
  else if d = 4 * k + 3 then 2 * k - 2
  else if d = 4 * k + 4 then 4 * k - 1
  else if d = 2 * k then 6 * k + 2
  else if d % 2 = 1 then
    if 2 * k + 1 ≤ d then (4 * k - 1 - d) / 2 else (12 * k + 1 - d) / 2
  else
    if d ≤ 2 * k - 2 then (4 * k - 2 - d) / 2 else (12 * k + 2 - d) / 2

def langfordInv1 (k p : Nat) : LangfordTag :=
  if p ≤ k - 1 then .fst (4 * k - 1 - 2 * p)
  else if p ≤ 2 * k - 3 then .fst (4 * k - 2 - 2 * p)
  else if p = 2 * k - 2 then .fst (4 * k + 3)
  else if p = 2 * k - 1 then .fst (4 * k + 1)
  else if p = 2 * k then .fst (4 * k - 1)
  else if p ≤ 3 * k - 2 then .snd (2 * p - 4 * k + 2)
  else if p = 3 * k - 1 then .fst (4 * k + 2)
  else if p ≤ 4 * k - 2 then .snd (2 * p - 4 * k + 1)
  else if p = 4 * k - 1 then .fst (4 * k + 4)
  else if p = 4 * k then .hole
  else if p = 4 * k + 1 then .fst (4 * k)
  else if p ≤ 5 * k then .fst (12 * k + 2 - 2 * p)
  else if p ≤ 6 * k - 2 then .fst (12 * k + 1 - 2 * p)
  else if p = 6 * k - 1 then .snd (4 * k - 1)
  else if p = 6 * k then .snd (4 * k + 1)
  else if p = 6 * k + 1 then .snd (4 * k + 3)
  else if p = 6 * k + 2 then .fst (2 * k)
  else if p ≤ 7 * k then .snd (2 * p - 12 * k - 1)
  else if p = 7 * k + 1 then .snd (4 * k + 2)
  else if p ≤ 8 * k then .snd (2 * p - 12 * k - 2)
  else if p = 8 * k + 1 then .snd (4 * k)
  else if p = 8 * k + 2 then .snd (2 * k)
  else .snd (4 * k + 4)

def langfordA2 (k d : Nat) : Nat :=
  if d = 4 * k + 1 then 2 * k
  else if d = 4 * k + 2 then 2 * k + 1
  else if d = 4 * k + 3 then 3 * k
  else if d = 4 * k + 4 then 4 * k + 1
  else if d = 4 * k + 5 then 2 * k - 1
  else if d = 2 * k then 4 * k + 2
  else if d % 2 = 1 then
    if 2 * k + 1 ≤ d then (4 * k + 1 - d) / 2 else (12 * k + 5 - d) / 2
  else
    if d ≤ 2 * k - 2 then (4 * k - d) / 2 else (12 * k + 6 - d) / 2

def langfordInv2 (k p : Nat) : LangfordTag :=
  if p ≤ k then .fst (4 * k + 1 - 2 * p)
  else if p ≤ 2 * k - 2 then .fst (4 * k - 2 * p)
  else if p = 2 * k - 1 then .fst (4 * k + 5)
  else if p = 2 * k then .fst (4 * k + 1)
  else if p = 2 * k + 1 then .fst (4 * k + 2)
  else if p ≤ 3 * k - 1 then .snd (2 * p - 4 * k)
  else if p = 3 * k then .fst (4 * k + 3)
  else if p ≤ 4 * k then .snd (2 * p - 4 * k - 1)
  else if p = 4 * k + 1 then .fst (4 * k + 4)
  else if p = 4 * k + 2 then .fst (2 * k)
  else if p ≤ 5 * k + 2 then .fst (12 * k + 6 - 2 * p)
  else if p ≤ 6 * k then .fst (12 * k + 5 - 2 * p)
  else if p = 6 * k + 1 then .snd (4 * k + 1)
  else if p = 6 * k + 2 then .snd (2 * k)
  else if p = 6 * k + 3 then .snd (4 * k + 2)
  else if p = 6 * k + 4 then .snd (4 * k + 5)
  else if p ≤ 7 * k + 2 then .snd (2 * p - 12 * k - 5)
  else if p = 7 * k + 3 then .snd (4 * k + 3)
  else if p ≤ 8 * k + 3 then .snd (2 * p - 12 * k - 6)
  else if p = 8 * k + 4 then .hole
  else .snd (4 * k + 4)

def tagMatches (hole : Nat) (fA : Nat → Nat) (dMax p : Nat) : LangfordTag → Prop
  | .hole => p = hole
  | .fst d => 4 ≤ d ∧ d ≤ dMax ∧ p = fA d
  | .snd d => 4 ≤ d ∧ d ≤ dMax ∧ p = fA d + d

theorem ite_L {α : Type} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by simp [h]

theorem ite_R {α : Type} {c : Prop} [Decidable c] {a b : α} (h : ¬c) :
    (if c then a else b) = b := by simp [h]

theorem ite_elim {α : Type} {c : Prop} [Decidable c] {a b : α} {P : α → Prop}
    (ht : c → P a) (hf : ¬c → P b) : P (if c then a else b) := by
  by_cases h : c
  · rw [ite_L h]; exact ht h
  · rw [ite_R h]; exact hf h

-- Family 3 (m = 4k - 1, k >= 3)
theorem langfordA3_bounds {k d : Nat} (hk : 3 ≤ k) (hd1 : 4 ≤ d) (hd2 : d ≤ 4 * k + 2) :
    1 ≤ langfordA3 k d ∧ langfordA3 k d + d ≤ 8 * k - 1 := by
  unfold langfordA3; repeat (split <;> try omega)

theorem langfordInv3_hole {k : Nat} (hk : 3 ≤ k) : langfordInv3 k (4 * k - 1) = .hole := by
  unfold langfordInv3
  repeat (first | (rw [ite_L]; rotate_left; omega) | (rw [ite_R]; rotate_left; omega))

theorem langfordInv3_fst {k d : Nat} (hk : 3 ≤ k) (hd1 : 4 ≤ d) (hd2 : d ≤ 4 * k + 2) :
    langfordInv3 k (langfordA3 k d) = .fst d := by
  unfold langfordA3
  repeat' (apply ite_elim (P := fun x => langfordInv3 k x = .fst d) <;> intro _)
  all_goals (unfold langfordInv3; repeat (first | (rw [ite_L]; rotate_left; omega) | (rw [ite_R]; rotate_left; omega)); try (congr 1; omega))

theorem langfordInv3_snd {k d : Nat} (hk : 3 ≤ k) (hd1 : 4 ≤ d) (hd2 : d ≤ 4 * k + 2) :
    langfordInv3 k (langfordA3 k d + d) = .snd d := by
  unfold langfordA3
  repeat' (apply ite_elim (P := fun x => langfordInv3 k (x + d) = .snd d) <;> intro _)
  all_goals (unfold langfordInv3; repeat (first | (rw [ite_L]; rotate_left; omega) | (rw [ite_R]; rotate_left; omega)); try (congr 1; omega))

theorem langfordInv3_spec {k p : Nat} (hk : 3 ≤ k) (hp1 : 1 ≤ p) (hp2 : p ≤ 8 * k - 1) :
    tagMatches (4 * k - 1) (langfordA3 k) (4 * k + 2) p (langfordInv3 k p) := by
  unfold langfordInv3
  repeat' (apply ite_elim (P := tagMatches (4 * k - 1) (langfordA3 k) (4 * k + 2) p) <;> intro _)
  all_goals (dsimp only [tagMatches]; first | omega | (refine ⟨by omega, by omega, ?_⟩; unfold langfordA3; repeat (first | (rw [ite_L]; rotate_left; omega) | (rw [ite_R]; rotate_left; omega)); try omega))

-- Family 0 (m = 4k, k >= 3)
theorem langfordA0_bounds {k d : Nat} (hk : 3 ≤ k) (hd1 : 4 ≤ d) (hd2 : d ≤ 4 * k + 3) :
    1 ≤ langfordA0 k d ∧ langfordA0 k d + d ≤ 8 * k + 1 := by
  unfold langfordA0; repeat (split <;> try omega)

theorem langfordInv0_hole {k : Nat} (hk : 3 ≤ k) : langfordInv0 k (4 * k + 1) = .hole := by
  unfold langfordInv0
  repeat (first | (rw [ite_L]; rotate_left; omega) | (rw [ite_R]; rotate_left; omega))

theorem langfordInv0_fst {k d : Nat} (hk : 3 ≤ k) (hd1 : 4 ≤ d) (hd2 : d ≤ 4 * k + 3) :
    langfordInv0 k (langfordA0 k d) = .fst d := by
  unfold langfordA0
  repeat' (apply ite_elim (P := fun x => langfordInv0 k x = .fst d) <;> intro _)
  all_goals (unfold langfordInv0; repeat (first | (rw [ite_L]; rotate_left; omega) | (rw [ite_R]; rotate_left; omega)); try (congr 1; omega))

theorem langfordInv0_snd {k d : Nat} (hk : 3 ≤ k) (hd1 : 4 ≤ d) (hd2 : d ≤ 4 * k + 3) :
    langfordInv0 k (langfordA0 k d + d) = .snd d := by
  unfold langfordA0
  repeat' (apply ite_elim (P := fun x => langfordInv0 k (x + d) = .snd d) <;> intro _)
  all_goals (unfold langfordInv0; repeat (first | (rw [ite_L]; rotate_left; omega) | (rw [ite_R]; rotate_left; omega)); try (congr 1; omega))

theorem langfordInv0_spec {k p : Nat} (hk : 3 ≤ k) (hp1 : 1 ≤ p) (hp2 : p ≤ 8 * k + 1) :
    tagMatches (4 * k + 1) (langfordA0 k) (4 * k + 3) p (langfordInv0 k p) := by
  unfold langfordInv0
  repeat' (apply ite_elim (P := tagMatches (4 * k + 1) (langfordA0 k) (4 * k + 3) p) <;> intro _)
  all_goals (dsimp only [tagMatches]; first | omega | (refine ⟨by omega, by omega, ?_⟩; unfold langfordA0; repeat (first | (rw [ite_L]; rotate_left; omega) | (rw [ite_R]; rotate_left; omega)); try omega))

-- Family 1 (m = 4k + 1, k >= 3)
theorem langfordA1_bounds {k d : Nat} (hk : 3 ≤ k) (hd1 : 4 ≤ d) (hd2 : d ≤ 4 * k + 4) :
    1 ≤ langfordA1 k d ∧ langfordA1 k d + d ≤ 8 * k + 3 := by
  unfold langfordA1; repeat (split <;> try omega)

theorem langfordInv1_hole {k : Nat} (hk : 3 ≤ k) : langfordInv1 k (4 * k) = .hole := by
  unfold langfordInv1
  repeat (first | (rw [ite_L]; rotate_left; omega) | (rw [ite_R]; rotate_left; omega))

theorem langfordInv1_fst {k d : Nat} (hk : 3 ≤ k) (hd1 : 4 ≤ d) (hd2 : d ≤ 4 * k + 4) :
    langfordInv1 k (langfordA1 k d) = .fst d := by
  unfold langfordA1
  repeat' (apply ite_elim (P := fun x => langfordInv1 k x = .fst d) <;> intro _)
  all_goals (unfold langfordInv1; repeat (first | (rw [ite_L]; rotate_left; omega) | (rw [ite_R]; rotate_left; omega)); try (congr 1; omega))

theorem langfordInv1_snd {k d : Nat} (hk : 3 ≤ k) (hd1 : 4 ≤ d) (hd2 : d ≤ 4 * k + 4) :
    langfordInv1 k (langfordA1 k d + d) = .snd d := by
  unfold langfordA1
  repeat' (apply ite_elim (P := fun x => langfordInv1 k (x + d) = .snd d) <;> intro _)
  all_goals (unfold langfordInv1; repeat (first | (rw [ite_L]; rotate_left; omega) | (rw [ite_R]; rotate_left; omega)); try (congr 1; omega))

theorem langfordInv1_spec {k p : Nat} (hk : 3 ≤ k) (hp1 : 1 ≤ p) (hp2 : p ≤ 8 * k + 3) :
    tagMatches (4 * k) (langfordA1 k) (4 * k + 4) p (langfordInv1 k p) := by
  unfold langfordInv1
  repeat' (apply ite_elim (P := tagMatches (4 * k) (langfordA1 k) (4 * k + 4) p) <;> intro _)
  all_goals (dsimp only [tagMatches]; first | omega | (refine ⟨by omega, by omega, ?_⟩; unfold langfordA1; repeat (first | (rw [ite_L]; rotate_left; omega) | (rw [ite_R]; rotate_left; omega)); try omega))

-- Family 2 (m = 4k + 2, k >= 3)
theorem langfordA2_bounds {k d : Nat} (hk : 3 ≤ k) (hd1 : 4 ≤ d) (hd2 : d ≤ 4 * k + 5) :
    1 ≤ langfordA2 k d ∧ langfordA2 k d + d ≤ 8 * k + 5 := by
  unfold langfordA2; repeat (split <;> try omega)

theorem langfordInv2_hole {k : Nat} (hk : 3 ≤ k) : langfordInv2 k (8 * k + 4) = .hole := by
  unfold langfordInv2
  repeat (first | (rw [ite_L]; rotate_left; omega) | (rw [ite_R]; rotate_left; omega))

theorem langfordInv2_fst {k d : Nat} (hk : 3 ≤ k) (hd1 : 4 ≤ d) (hd2 : d ≤ 4 * k + 5) :
    langfordInv2 k (langfordA2 k d) = .fst d := by
  unfold langfordA2
  repeat' (apply ite_elim (P := fun x => langfordInv2 k x = .fst d) <;> intro _)
  all_goals (unfold langfordInv2; repeat (first | (rw [ite_L]; rotate_left; omega) | (rw [ite_R]; rotate_left; omega)); try (congr 1; omega))

theorem langfordInv2_snd {k d : Nat} (hk : 3 ≤ k) (hd1 : 4 ≤ d) (hd2 : d ≤ 4 * k + 5) :
    langfordInv2 k (langfordA2 k d + d) = .snd d := by
  unfold langfordA2
  repeat' (apply ite_elim (P := fun x => langfordInv2 k (x + d) = .snd d) <;> intro _)
  all_goals (unfold langfordInv2; repeat (first | (rw [ite_L]; rotate_left; omega) | (rw [ite_R]; rotate_left; omega)); try (congr 1; omega))

theorem langfordInv2_spec {k p : Nat} (hk : 3 ≤ k) (hp1 : 1 ≤ p) (hp2 : p ≤ 8 * k + 5) :
    tagMatches (8 * k + 4) (langfordA2 k) (4 * k + 5) p (langfordInv2 k p) := by
  unfold langfordInv2
  repeat' (apply ite_elim (P := tagMatches (8 * k + 4) (langfordA2 k) (4 * k + 5) p) <;> intro _)
  all_goals (dsimp only [tagMatches]; first | omega | (refine ⟨by omega, by omega, ?_⟩; unfold langfordA2; repeat (first | (rw [ite_L]; rotate_left; omega) | (rw [ite_R]; rotate_left; omega)); try omega))

end AbeASMS

/- ===== Module: ASMS_Blocks.lean ===== -/
/-!
# Unified Extended Langford Sequences (m ≥ 5) and QMR*(3,3,3) Block Algebra

Pure `Init`-only Lean 4 (`v4.36.0`) formalization of:
- Unified `langfordHole`, `langfordA`, `langfordInv` for all `m ≥ 5` (combining `m ∈ {5..10}` with `m ≥ 11`)
- Zero-sum triples `tripleAt m i` (`0 ≤ i ≤ m`)
- `3 × 3` magic blocks `makeM1, makeM2, makeM3`, `6 × 3` / `3 × 6` strips `makePBase, makeQBase`,
  and `2 × 3` / `3 × 2` layer pairs `makeLayerP, makeLayerQ`
- Exact bijection of `T[0]` (`M1,M2,M3`) and `T[1..m]` (`±M1,±M2,±M3`) onto `[-4, 4] ∪ ±[32, 40 + 27*m]`.
-/

namespace AbeASMS

def langfordHole (m : Nat) : Nat :=
  match m with
  | 5 => 6 | 6 => 8 | 7 => 15 | 8 => 17 | 9 => 8 | 10 => 20
  | _ =>
    match m % 4 with
    | 3 => 4 * ((m + 1) / 4) - 1
    | 0 => 4 * (m / 4) + 1
    | 1 => 4 * ((m - 1) / 4)
    | _ => 8 * ((m - 2) / 4) + 4

def langfordA (m d : Nat) : Nat :=
  match m with
  | 5 => match d with | 4 => 4 | 5 => 2 | 6 => 5 | 7 => 3 | 8 => 1 | _ => 0
  | 6 => match d with | 4 => 2 | 5 => 4 | 6 => 7 | 7 => 5 | 8 => 3 | 9 => 1 | _ => 0
  | 7 => match d with | 4 => 6 | 5 => 4 | 6 => 2 | 7 => 7 | 8 => 5 | 9 => 3 | 10 => 1 | _ => 0
  | 8 => match d with | 4 => 4 | 5 => 6 | 6 => 10 | 7 => 2 | 8 => 7 | 9 => 5 | 10 => 3 | 11 => 1 | _ => 0
  | 9 => match d with | 4 => 2 | 5 => 4 | 6 => 11 | 7 => 12 | 8 => 10 | 9 => 7 | 10 => 5 | 11 => 3 | 12 => 1 | _ => 0
  | 10 => match d with | 4 => 4 | 5 => 6 | 6 => 12 | 7 => 2 | 8 => 13 | 9 => 10 | 10 => 7 | 11 => 5 | 12 => 3 | 13 => 1 | _ => 0
  | _ =>
    match m % 4 with
    | 3 => langfordA3 ((m + 1) / 4) d
    | 0 => langfordA0 (m / 4) d
    | 1 => langfordA1 ((m - 1) / 4) d
    | _ => langfordA2 ((m - 2) / 4) d

def langfordInv (m p : Nat) : LangfordTag :=
  match m with
  | 5 => match p with
    | 1 => .fst 8 | 2 => .fst 5 | 3 => .fst 7 | 4 => .fst 4 | 5 => .fst 6 | 6 => .hole
    | 7 => .snd 5 | 8 => .snd 4 | 9 => .snd 8 | 10 => .snd 7 | 11 => .snd 6 | _ => .hole
  | 6 => match p with
    | 1 => .fst 9 | 2 => .fst 4 | 3 => .fst 8 | 4 => .fst 5 | 5 => .fst 7 | 6 => .snd 4
    | 7 => .fst 6 | 8 => .hole  | 9 => .snd 5 | 10 => .snd 9 | 11 => .snd 8 | 12 => .snd 7
    | 13 => .snd 6 | _ => .hole
  | 7 => match p with
    | 1 => .fst 10 | 2 => .fst 6 | 3 => .fst 9 | 4 => .fst 5 | 5 => .fst 8 | 6 => .fst 4
    | 7 => .fst 7  | 8 => .snd 6 | 9 => .snd 5 | 10 => .snd 4 | 11 => .snd 10 | 12 => .snd 9
    | 13 => .snd 8 | 14 => .snd 7 | 15 => .hole | _ => .hole
  | 8 => match p with
    | 1 => .fst 11 | 2 => .fst 7 | 3 => .fst 10 | 4 => .fst 4 | 5 => .fst 9 | 6 => .fst 5
    | 7 => .fst 8  | 8 => .snd 4 | 9 => .snd 7  | 10 => .fst 6 | 11 => .snd 5 | 12 => .snd 11
    | 13 => .snd 10 | 14 => .snd 9 | 15 => .snd 8 | 16 => .snd 6 | 17 => .hole | _ => .hole
  | 9 => match p with
    | 1 => .fst 12 | 2 => .fst 4 | 3 => .fst 11 | 4 => .fst 5 | 5 => .fst 10 | 6 => .snd 4
    | 7 => .fst 9  | 8 => .hole  | 9 => .snd 5  | 10 => .fst 8 | 11 => .fst 6 | 12 => .fst 7
    | 13 => .snd 12 | 14 => .snd 11 | 15 => .snd 10 | 16 => .snd 9 | 17 => .snd 6 | 18 => .snd 8
    | 19 => .snd 7 | _ => .hole
  | 10 => match p with
    | 1 => .fst 13 | 2 => .fst 7 | 3 => .fst 12 | 4 => .fst 4 | 5 => .fst 11 | 6 => .fst 5
    | 7 => .fst 10 | 8 => .snd 4 | 9 => .snd 7  | 10 => .fst 9 | 11 => .snd 5 | 12 => .fst 6
    | 13 => .fst 8 | 14 => .snd 13 | 15 => .snd 12 | 16 => .snd 11 | 17 => .snd 10
    | 18 => .snd 6 | 19 => .snd 9 | 20 => .hole | 21 => .snd 8 | _ => .hole
  | _ =>
    match m % 4 with
    | 3 => langfordInv3 ((m + 1) / 4) p
    | 0 => langfordInv0 (m / 4) p
    | 1 => langfordInv1 ((m - 1) / 4) p
    | _ => langfordInv2 ((m - 2) / 4) p

theorem langfordHole_bounds {m : Nat} (hm : 5 ≤ m) :
    1 ≤ langfordHole m ∧ langfordHole m ≤ 2 * m + 1 := by
  match m with
  | 0 | 1 | 2 | 3 | 4 => omega
  | 5 | 6 | 7 | 8 | 9 | 10 => decide
  | m' + 11 =>
    unfold langfordHole
    have h4 : (m' + 11) % 4 = 0 ∨ (m' + 11) % 4 = 1 ∨ (m' + 11) % 4 = 2 ∨ (m' + 11) % 4 = 3 := by omega
    rcases h4 with h | h | h | h <;> simp only [h] <;> omega

theorem langfordA_bounds {m d : Nat} (hm : 5 ≤ m) (hd1 : 4 ≤ d) (hd2 : d ≤ m + 3) :
    1 ≤ langfordA m d ∧ langfordA m d + d ≤ 2 * m + 1 := by
  match m with
  | 0 | 1 | 2 | 3 | 4 => omega
  | 5 => have : d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 := by omega
         rcases this with rfl | rfl | rfl | rfl | rfl <;> decide
  | 6 => have : d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
         rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  | 7 => have : d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 10 := by omega
         rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  | 8 => have : d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 10 ∨ d = 11 := by omega
         rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  | 9 => have : d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 10 ∨ d = 11 ∨ d = 12 := by omega
         rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  | 10 => have : d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 10 ∨ d = 11 ∨ d = 12 ∨ d = 13 := by omega
          rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  | m' + 11 =>
    unfold langfordA
    have h4 : (m' + 11) % 4 = 0 ∨ (m' + 11) % 4 = 1 ∨ (m' + 11) % 4 = 2 ∨ (m' + 11) % 4 = 3 := by omega
    rcases h4 with h | h | h | h <;> simp only [h]
    · have hb := langfordA0_bounds (k := (m' + 11) / 4) (by omega) hd1 (by omega); omega
    · have hb := langfordA1_bounds (k := (m' + 11 - 1) / 4) (by omega) hd1 (by omega); omega
    · have hb := langfordA2_bounds (k := (m' + 11 - 2) / 4) (by omega) hd1 (by omega); omega
    · have hb := langfordA3_bounds (k := (m' + 11 + 1) / 4) (by omega) hd1 (by omega); omega

theorem langfordInv_hole {m : Nat} (hm : 5 ≤ m) : langfordInv m (langfordHole m) = .hole := by
  match m with
  | 0 | 1 | 2 | 3 | 4 => omega
  | 5 | 6 | 7 | 8 | 9 | 10 => decide
  | m' + 11 =>
    unfold langfordInv langfordHole
    have h4 : (m' + 11) % 4 = 0 ∨ (m' + 11) % 4 = 1 ∨ (m' + 11) % 4 = 2 ∨ (m' + 11) % 4 = 3 := by omega
    rcases h4 with h | h | h | h <;> simp only [h]
    · exact langfordInv0_hole (by omega)
    · exact langfordInv1_hole (by omega)
    · exact langfordInv2_hole (by omega)
    · exact langfordInv3_hole (by omega)

theorem langfordInv_fst {m d : Nat} (hm : 5 ≤ m) (hd1 : 4 ≤ d) (hd2 : d ≤ m + 3) :
    langfordInv m (langfordA m d) = .fst d := by
  match m with
  | 0 | 1 | 2 | 3 | 4 => omega
  | 5 => have : d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 := by omega
         rcases this with rfl | rfl | rfl | rfl | rfl <;> decide
  | 6 => have : d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
         rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  | 7 => have : d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 10 := by omega
         rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  | 8 => have : d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 10 ∨ d = 11 := by omega
         rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  | 9 => have : d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 10 ∨ d = 11 ∨ d = 12 := by omega
         rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  | 10 => have : d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 10 ∨ d = 11 ∨ d = 12 ∨ d = 13 := by omega
          rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  | m' + 11 =>
    unfold langfordInv langfordA
    have h4 : (m' + 11) % 4 = 0 ∨ (m' + 11) % 4 = 1 ∨ (m' + 11) % 4 = 2 ∨ (m' + 11) % 4 = 3 := by omega
    rcases h4 with h | h | h | h <;> simp only [h]
    · exact langfordInv0_fst (by omega) hd1 (by omega)
    · exact langfordInv1_fst (by omega) hd1 (by omega)
    · exact langfordInv2_fst (by omega) hd1 (by omega)
    · exact langfordInv3_fst (by omega) hd1 (by omega)

theorem langfordInv_snd {m d : Nat} (hm : 5 ≤ m) (hd1 : 4 ≤ d) (hd2 : d ≤ m + 3) :
    langfordInv m (langfordA m d + d) = .snd d := by
  match m with
  | 0 | 1 | 2 | 3 | 4 => omega
  | 5 => have : d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 := by omega
         rcases this with rfl | rfl | rfl | rfl | rfl <;> decide
  | 6 => have : d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
         rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  | 7 => have : d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 10 := by omega
         rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  | 8 => have : d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 10 ∨ d = 11 := by omega
         rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  | 9 => have : d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 10 ∨ d = 11 ∨ d = 12 := by omega
         rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  | 10 => have : d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 10 ∨ d = 11 ∨ d = 12 ∨ d = 13 := by omega
          rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  | m' + 11 =>
    unfold langfordInv langfordA
    have h4 : (m' + 11) % 4 = 0 ∨ (m' + 11) % 4 = 1 ∨ (m' + 11) % 4 = 2 ∨ (m' + 11) % 4 = 3 := by omega
    rcases h4 with h | h | h | h <;> simp only [h]
    · exact langfordInv0_snd (by omega) hd1 (by omega)
    · exact langfordInv1_snd (by omega) hd1 (by omega)
    · exact langfordInv2_snd (by omega) hd1 (by omega)
    · exact langfordInv3_snd (by omega) hd1 (by omega)

theorem langfordInv_spec {m p : Nat} (hm : 5 ≤ m) (hp1 : 1 ≤ p) (hp2 : p ≤ 2 * m + 1) :
    tagMatches (langfordHole m) (langfordA m) (m + 3) p (langfordInv m p) := by
  match m with
  | 0 | 1 | 2 | 3 | 4 => omega
  | 5 =>
    have : p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 ∨ p = 8 ∨ p = 9 ∨ p = 10 ∨ p = 11 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [tagMatches, langfordInv, langfordHole, langfordA]
  | 6 =>
    have : p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 ∨ p = 8 ∨ p = 9 ∨ p = 10 ∨ p = 11 ∨ p = 12 ∨ p = 13 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [tagMatches, langfordInv, langfordHole, langfordA]
  | 7 =>
    have : p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 ∨ p = 8 ∨ p = 9 ∨ p = 10 ∨ p = 11 ∨ p = 12 ∨ p = 13 ∨ p = 14 ∨ p = 15 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [tagMatches, langfordInv, langfordHole, langfordA]
  | 8 =>
    have : p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 ∨ p = 8 ∨ p = 9 ∨ p = 10 ∨ p = 11 ∨ p = 12 ∨ p = 13 ∨ p = 14 ∨ p = 15 ∨ p = 16 ∨ p = 17 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [tagMatches, langfordInv, langfordHole, langfordA]
  | 9 =>
    have : p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 ∨ p = 8 ∨ p = 9 ∨ p = 10 ∨ p = 11 ∨ p = 12 ∨ p = 13 ∨ p = 14 ∨ p = 15 ∨ p = 16 ∨ p = 17 ∨ p = 18 ∨ p = 19 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [tagMatches, langfordInv, langfordHole, langfordA]
  | 10 =>
    have : p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 ∨ p = 8 ∨ p = 9 ∨ p = 10 ∨ p = 11 ∨ p = 12 ∨ p = 13 ∨ p = 14 ∨ p = 15 ∨ p = 16 ∨ p = 17 ∨ p = 18 ∨ p = 19 ∨ p = 20 ∨ p = 21 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [tagMatches, langfordInv, langfordHole, langfordA]
  | m' + 11 =>
    unfold langfordInv langfordHole langfordA
    have h4 : (m' + 11) % 4 = 0 ∨ (m' + 11) % 4 = 1 ∨ (m' + 11) % 4 = 2 ∨ (m' + 11) % 4 = 3 := by omega
    rcases h4 with h | h | h | h <;> simp only [h]
    · have hs := langfordInv0_spec (k := (m' + 11) / 4) (by omega) hp1 (by omega)
      have heq : 4 * ((m' + 11) / 4) + 3 = m' + 11 + 3 := by omega
      rwa [heq] at hs
    · have hs := langfordInv1_spec (k := (m' + 11 - 1) / 4) (by omega) hp1 (by omega)
      have heq : 4 * ((m' + 11 - 1) / 4) + 4 = m' + 11 + 3 := by omega
      rwa [heq] at hs
    · have hs := langfordInv2_spec (k := (m' + 11 - 2) / 4) (by omega) hp1 (by omega)
      have heq : 4 * ((m' + 11 - 2) / 4) + 5 = m' + 11 + 3 := by omega
      rwa [heq] at hs
    · have hs := langfordInv3_spec (k := (m' + 11 + 1) / 4) (by omega) hp1 (by omega)
      have heq : 4 * ((m' + 11 + 1) / 4) + 2 = m' + 11 + 3 := by omega
      rwa [heq] at hs

/-! ### Triples `T[0..m]` and `QMR*(3,3,3)` blocks `makeM1/M2/M3`, `makePBase/QBase`, `makeLayerP/Q` -/

def tripleAt (m i : Nat) : Int × Int × Int :=
  if i = 0 then
    let h : Int := (langfordHole m + m + 3 : Nat)
    (h, -h, 0)
  else
    let d := i + 3
    let a := langfordA m d
    ((d : Int), ((a + m + 3 : Nat) : Int), -((a + d + m + 3 : Nat) : Int))

theorem tripleAt_sum_zero (m i : Nat) :
    (tripleAt m i).1 + (tripleAt m i).2.1 + (tripleAt m i).2.2 = 0 := by
  unfold tripleAt
  split <;> dsimp only <;> omega

def makeM1 (tr : Int × Int × Int) : Fin 3 → Fin 3 → Int :=
  fun i j =>
    match i.val, j.val with
    | 0, 0 => 9 * tr.1 + 1   | 0, 1 => 9 * tr.2.2 - 4 | 0, 2 => 9 * tr.2.1 + 3
    | 1, 0 => 9 * tr.2.2 - 3 | 1, 1 => 9 * tr.2.1 + 4 | 1, 2 => 9 * tr.1 - 1
    | _, 0 => 9 * tr.2.1 + 2 | _, 1 => 9 * tr.1       | _, _ => 9 * tr.2.2 - 2

def makeM2 (tr : Int × Int × Int) : Fin 3 → Fin 3 → Int :=
  fun i j =>
    match i.val, j.val with
    | 0, 0 => 9 * tr.2.1 - 3 | 0, 1 => 9 * tr.1 + 4   | 0, 2 => 9 * tr.2.2 - 1
    | 1, 0 => 9 * tr.1 + 2   | 1, 1 => 9 * tr.2.2     | 1, 2 => 9 * tr.2.1 - 2
    | _, 0 => 9 * tr.2.2 + 1 | _, 1 => 9 * tr.2.1 - 4 | _, _ => 9 * tr.1 + 3

def makeM3 (tr : Int × Int × Int) : Fin 3 → Fin 3 → Int :=
  fun i j =>
    match i.val, j.val with
    | 0, 0 => 9 * tr.2.2 + 2 | 0, 1 => 9 * tr.2.1     | 0, 2 => 9 * tr.1 - 2
    | 1, 0 => 9 * tr.2.1 + 1 | 1, 1 => 9 * tr.1 - 4   | 1, 2 => 9 * tr.2.2 + 3
    | _, 0 => 9 * tr.1 - 3   | _, 1 => 9 * tr.2.2 + 4 | _, _ => 9 * tr.2.1 - 1

theorem makeM1_rows (tr : Int × Int × Int) (h : tr.1 + tr.2.1 + tr.2.2 = 0) (i : Fin 3) :
    finSum 3 (fun j => makeM1 tr i j) = 0 := by
  rcases i with ⟨i, hi⟩; match i with | 0 | 1 | 2 => simp [finSum, makeM1]; omega

theorem makeM1_cols (tr : Int × Int × Int) (h : tr.1 + tr.2.1 + tr.2.2 = 0) (j : Fin 3) :
    finSum 3 (fun i => makeM1 tr i j) = 0 := by
  rcases j with ⟨j, hj⟩; match j with | 0 | 1 | 2 => simp [finSum, makeM1]; omega

theorem makeM2_rows (tr : Int × Int × Int) (h : tr.1 + tr.2.1 + tr.2.2 = 0) (i : Fin 3) :
    finSum 3 (fun j => makeM2 tr i j) = 0 := by
  rcases i with ⟨i, hi⟩; match i with | 0 | 1 | 2 => simp [finSum, makeM2]; omega

theorem makeM2_cols (tr : Int × Int × Int) (h : tr.1 + tr.2.1 + tr.2.2 = 0) (j : Fin 3) :
    finSum 3 (fun i => makeM2 tr i j) = 0 := by
  rcases j with ⟨j, hj⟩; match j with | 0 | 1 | 2 => simp [finSum, makeM2]; omega

theorem makeM2_main_diag (tr : Int × Int × Int) (h : tr.1 + tr.2.1 + tr.2.2 = 0) :
    finSum 3 (fun i => makeM2 tr i i) = 0 := by
  simp [finSum, makeM2]; omega

theorem makeM2_T0_gms (m : Nat) : IsGMSWith 3 (makeM2 (tripleAt m 0)) 0 := by
  have hsum := tripleAt_sum_zero m 0
  refine ⟨makeM2_rows _ hsum, makeM2_cols _ hsum, makeM2_main_diag _ hsum, ?_⟩
  simp [finSum, makeM2, tripleAt]

theorem makeM3_rows (tr : Int × Int × Int) (h : tr.1 + tr.2.1 + tr.2.2 = 0) (i : Fin 3) :
    finSum 3 (fun j => makeM3 tr i j) = 0 := by
  rcases i with ⟨i, hi⟩; match i with | 0 | 1 | 2 => simp [finSum, makeM3]; omega

theorem makeM3_cols (tr : Int × Int × Int) (h : tr.1 + tr.2.1 + tr.2.2 = 0) (j : Fin 3) :
    finSum 3 (fun i => makeM3 tr i j) = 0 := by
  rcases j with ⟨j, hj⟩; match j with | 0 | 1 | 2 => simp [finSum, makeM3]; omega

theorem makeM_antidiag_sum (tr : Int × Int × Int) (h : tr.1 + tr.2.1 + tr.2.2 = 0) :
    finSum 3 (fun i => makeM1 tr i ⟨2 - i.val, by omega⟩) +
    finSum 3 (fun i => makeM2 tr i ⟨2 - i.val, by omega⟩) +
    finSum 3 (fun i => makeM3 tr i ⟨2 - i.val, by omega⟩) = 0 := by
  simp [finSum, makeM1, makeM2, makeM3]; omega

-- The 4 off-diagonal back-diagonal cancellation identities for (M1, M2, M3):
theorem makeM_bd0 (tr : Int × Int × Int) (h : tr.1 + tr.2.1 + tr.2.2 = 0) :
    makeM1 tr ⟨0, by omega⟩ ⟨0, by omega⟩ + makeM2 tr ⟨0, by omega⟩ ⟨0, by omega⟩ + makeM3 tr ⟨0, by omega⟩ ⟨0, by omega⟩ = 0 := by
  rcases tr with ⟨x, y, z⟩; simp [makeM1, makeM2, makeM3] at *; omega

theorem makeM_bd1 (tr : Int × Int × Int) (h : tr.1 + tr.2.1 + tr.2.2 = 0) :
    (makeM1 tr ⟨0, by omega⟩ ⟨1, by omega⟩ + makeM1 tr ⟨1, by omega⟩ ⟨0, by omega⟩) +
    (makeM2 tr ⟨0, by omega⟩ ⟨1, by omega⟩ + makeM2 tr ⟨1, by omega⟩ ⟨0, by omega⟩) +
    (makeM3 tr ⟨0, by omega⟩ ⟨1, by omega⟩ + makeM3 tr ⟨1, by omega⟩ ⟨0, by omega⟩) = 0 := by
  rcases tr with ⟨x, y, z⟩; simp [makeM1, makeM2, makeM3] at *; omega

theorem makeM_bd3 (tr : Int × Int × Int) (h : tr.1 + tr.2.1 + tr.2.2 = 0) :
    (makeM1 tr ⟨1, by omega⟩ ⟨2, by omega⟩ + makeM1 tr ⟨2, by omega⟩ ⟨1, by omega⟩) +
    (makeM2 tr ⟨1, by omega⟩ ⟨2, by omega⟩ + makeM2 tr ⟨2, by omega⟩ ⟨1, by omega⟩) +
    (makeM3 tr ⟨1, by omega⟩ ⟨2, by omega⟩ + makeM3 tr ⟨2, by omega⟩ ⟨1, by omega⟩) = 0 := by
  rcases tr with ⟨x, y, z⟩; simp [makeM1, makeM2, makeM3] at *; omega

theorem makeM_bd4 (tr : Int × Int × Int) (h : tr.1 + tr.2.1 + tr.2.2 = 0) :
    makeM1 tr ⟨2, by omega⟩ ⟨2, by omega⟩ + makeM2 tr ⟨2, by omega⟩ ⟨2, by omega⟩ + makeM3 tr ⟨2, by omega⟩ ⟨2, by omega⟩ = 0 := by
  rcases tr with ⟨x, y, z⟩; simp [makeM1, makeM2, makeM3] at *; omega

-- Strip blocks P (6x3) and Q (3x6) from ±M2 and ±M3:
def makePBase (tr : Int × Int × Int) : Fin 6 → Fin 3 → Int :=
  let (x, y, z) := tr
  fun i j =>
    match i.val, j.val with
    | 0, 0 => 1 - 9 * z  | 0, 1 => 3 - 9 * y  | 0, 2 => -9 * x - 4
    | 1, 0 => 9 * z - 1  | 1, 1 => 9 * y - 3  | 1, 2 => 9 * x + 4
    | 2, 0 => 2 - 9 * y  | 2, 1 => -9 * x - 2 | 2, 2 => -9 * z
    | 3, 0 => 9 * y - 2  | 3, 1 => 9 * x + 2  | 3, 2 => 9 * z
    | 4, 0 => -9 * x - 3 | 4, 1 => -9 * z - 1 | 4, 2 => 4 - 9 * y
    | _, 0 => 9 * x + 3  | _, 1 => 9 * z + 1  | _, _ => 9 * y - 4

def makeQBase (tr : Int × Int × Int) : Fin 3 → Fin 6 → Int :=
  let (x, y, z) := tr
  fun i j =>
    match i.val, j.val with
    | 0, 0 => 9 * z + 2 | 0, 1 => -9 * z - 2 | 0, 2 => 9 * y + 1 | 0, 3 => -9 * y - 1 | 0, 4 => 9 * x - 3 | 0, 5 => 3 - 9 * x
    | 1, 0 => 9 * y     | 1, 1 => -9 * y     | 1, 2 => 9 * x - 4 | 1, 3 => 4 - 9 * x  | 1, 4 => 9 * z + 4 | 1, 5 => -9 * z - 4
    | _, 0 => 9 * x - 2 | _, 1 => 2 - 9 * x  | _, 2 => 9 * z + 3 | _, 3 => -9 * z - 3 | _, 4 => 9 * y - 1 | _, _ => 1 - 9 * y

-- Column permutation for extra layer-pairs (L in {0,1,2}, isLm1 : Bool):
def layerPerm (L : Nat) (isLm1 : Bool) (c : Nat) : Nat :=
  if !isLm1 then
    match L, c with
    | 0, 0 => 2 | 0, 1 => 0 | 0, _ => 1
    | 1, 0 => 1 | 1, 1 => 0 | 1, _ => 2
    | _, 0 => 0 | _, 1 => 1 | _, _ => 2
  else
    match L, c with
    | 0, 0 => 0 | 0, 1 => 2 | 0, _ => 1
    | 1, 0 => 0 | 1, 1 => 1 | 1, _ => 2
    | _, 0 => 1 | _, 1 => 0 | _, _ => 2

def makeLayerP (tr : Int × Int × Int) (L : Nat) (isLm1 : Bool) (r c : Nat) : Int :=
  let pc := layerPerm L isLm1 c
  makePBase tr ⟨2 * (L % 3) + (r % 2), by omega⟩ ⟨pc % 3, by omega⟩

def makeLayerQ (tr : Int × Int × Int) (L : Nat) (isLm1 : Bool) (r c : Nat) : Int :=
  let pr := layerPerm L isLm1 r
  makeQBase tr ⟨pr % 3, by omega⟩ ⟨2 * (L % 3) + (c % 2), by omega⟩

theorem makePBase_row_sum (tr : Int × Int × Int) (h : tr.1 + tr.2.1 + tr.2.2 = 0) (i : Fin 6) :
    finSum 3 (fun j => makePBase tr i j) = 0 := by
  rcases tr with ⟨x, y, z⟩; dsimp only at h
  rcases i with ⟨i, hi⟩
  match i with | 0 | 1 | 2 | 3 | 4 | 5 => simp [finSum, makePBase]; omega

theorem makeQBase_col_sum (tr : Int × Int × Int) (h : tr.1 + tr.2.1 + tr.2.2 = 0) (j : Fin 6) :
    finSum 3 (fun i => makeQBase tr i j) = 0 := by
  rcases tr with ⟨x, y, z⟩; dsimp only at h
  rcases j with ⟨j, hj⟩
  match j with | 0 | 1 | 2 | 3 | 4 | 5 => simp [finSum, makeQBase]; omega

theorem makePBase_antisym (tr : Int × Int × Int) (L : Fin 3) (j : Fin 3) :
    makePBase tr ⟨2 * L.val + 1, by omega⟩ j = -makePBase tr ⟨2 * L.val, by omega⟩ j := by
  rcases tr with ⟨x, y, z⟩
  rcases L with ⟨L, hL⟩; rcases j with ⟨j, hj⟩
  match L, j with
  | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 => simp [makePBase]; omega

theorem makeQBase_antisym (tr : Int × Int × Int) (i : Fin 3) (L : Fin 3) :
    makeQBase tr i ⟨2 * L.val + 1, by omega⟩ = -makeQBase tr i ⟨2 * L.val, by omega⟩ := by
  rcases tr with ⟨x, y, z⟩
  rcases i with ⟨i, hi⟩; rcases L with ⟨L, hL⟩
  match i, L with
  | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 => simp [makeQBase]; omega

theorem makePBase_QBase_sum (tr : Int × Int × Int) (L : Fin 3) (j : Fin 3) :
    makePBase tr ⟨2 * L.val, by omega⟩ j + makeQBase tr j ⟨2 * L.val, by omega⟩ =
      if (L.val = 0 ∧ j.val = 2) ∨ (L.val = 1 ∧ j.val = 1) ∨ (L.val = 2 ∧ j.val = 0) then -6 else 3 := by
  rcases tr with ⟨x, y, z⟩
  rcases L with ⟨L, hL⟩; rcases j with ⟨j, hj⟩
  match L, j with
  | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 => simp [makePBase, makeQBase]; try omega

theorem makeLayerPQ_sum (tr : Int × Int × Int) (L : Nat) (hL : L < 3) (isLm1 : Bool) (j : Nat) (hj : j < 3) :
    makeLayerP tr L isLm1 0 j + makeLayerQ tr L isLm1 j 0 =
      if (!isLm1 && j = 0) || (isLm1 && j = 1) then -6 else 3 := by
  rcases tr with ⟨x, y, z⟩
  cases isLm1 <;> match L, j with
  | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 =>
    simp [makeLayerP, makeLayerQ, layerPerm, makePBase, makeQBase]; try omega

theorem makeLayerP_row_sum (tr : Int × Int × Int) (h : tr.1 + tr.2.1 + tr.2.2 = 0)
    (L : Nat) (hL : L < 3) (isLm1 : Bool) (r : Nat) (hr : r < 2) :
    makeLayerP tr L isLm1 r 0 + makeLayerP tr L isLm1 r 1 + makeLayerP tr L isLm1 r 2 = 0 := by
  rcases tr with ⟨x, y, z⟩; dsimp only at h
  cases isLm1 <;> match L, r with
  | 0, 0 | 0, 1 | 1, 0 | 1, 1 | 2, 0 | 2, 1 =>
    simp [makeLayerP, layerPerm, makePBase]; try omega

theorem makeLayerQ_col_sum (tr : Int × Int × Int) (h : tr.1 + tr.2.1 + tr.2.2 = 0)
    (L : Nat) (hL : L < 3) (isLm1 : Bool) (c : Nat) (hc : c < 2) :
    makeLayerQ tr L isLm1 0 c + makeLayerQ tr L isLm1 1 c + makeLayerQ tr L isLm1 2 c = 0 := by
  rcases tr with ⟨x, y, z⟩; dsimp only at h
  cases isLm1 <;> match L, c with
  | 0, 0 | 0, 1 | 1, 0 | 1, 1 | 2, 0 | 2, 1 =>
    simp [makeLayerQ, layerPerm, makeQBase]; try omega

/-! ### Exact QMR*(3,3,3) Bijection onto `[-4, 4] ∪ ±[32, 40 + 27*m]` -/

def makeM (blk : Fin 3) (tr : Int × Int × Int) : Fin 3 → Fin 3 → Int :=
  match blk.val with
  | 0 => makeM1 tr
  | 1 => makeM2 tr
  | _ => makeM3 tr

/-- Which component (0=x, 1=y, 2=z) and remainder `r ∈ [-4, 4]` appear at `(blk, i, j)`. -/
def cellCompRem (blk i j : Fin 3) : Nat × Int :=
  match blk.val, i.val, j.val with
  | 0, 0, 0 => (0, 1)  | 0, 0, 1 => (2, -4) | 0, 0, 2 => (1, 3)
  | 0, 1, 0 => (2, -3) | 0, 1, 1 => (1, 4)  | 0, 1, 2 => (0, -1)
  | 0, _, 0 => (1, 2)  | 0, _, 1 => (0, 0)  | 0, _, _ => (2, -2)
  | 1, 0, 0 => (1, -3) | 1, 0, 1 => (0, 4)  | 1, 0, 2 => (2, -1)
  | 1, 1, 0 => (0, 2)  | 1, 1, 1 => (2, 0)  | 1, 1, 2 => (1, -2)
  | 1, _, 0 => (2, 1)  | 1, _, 1 => (1, -4) | 1, _, _ => (0, 3)
  | _, 0, 0 => (2, 2)  | _, 0, 1 => (1, 0)  | _, 0, 2 => (0, -2)
  | _, 1, 0 => (1, 1)  | _, 1, 1 => (0, -4) | _, 1, 2 => (2, 3)
  | _, _, 0 => (0, -3) | _, _, 1 => (2, 4)  | _, _, _ => (1, -1)

/-- Inverse of `cellCompRem`: maps `(comp ∈ {0,1,2}, rem ∈ [-4, 4])` to `(blk, i, j)`. -/
def compRemToCell (comp : Nat) (rem : Int) : Fin 3 × Fin 3 × Fin 3 :=
  match comp, rem with
  | 0, 1  => (⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩)
  | 0, -1 => (⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩)
  | 0, 0  => (⟨0, by omega⟩, ⟨2, by omega⟩, ⟨1, by omega⟩)
  | 0, 4  => (⟨1, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩)
  | 0, 2  => (⟨1, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩)
  | 0, 3  => (⟨1, by omega⟩, ⟨2, by omega⟩, ⟨2, by omega⟩)
  | 0, -2 => (⟨2, by omega⟩, ⟨0, by omega⟩, ⟨2, by omega⟩)
  | 0, -4 => (⟨2, by omega⟩, ⟨1, by omega⟩, ⟨1, by omega⟩)
  | 0, _  => (⟨2, by omega⟩, ⟨2, by omega⟩, ⟨0, by omega⟩) -- -3
  | 1, 3  => (⟨0, by omega⟩, ⟨0, by omega⟩, ⟨2, by omega⟩)
  | 1, 4  => (⟨0, by omega⟩, ⟨1, by omega⟩, ⟨1, by omega⟩)
  | 1, 2  => (⟨0, by omega⟩, ⟨2, by omega⟩, ⟨0, by omega⟩)
  | 1, -3 => (⟨1, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩)
  | 1, -2 => (⟨1, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩)
  | 1, -4 => (⟨1, by omega⟩, ⟨2, by omega⟩, ⟨1, by omega⟩)
  | 1, 0  => (⟨2, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩)
  | 1, 1  => (⟨2, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩)
  | 1, _  => (⟨2, by omega⟩, ⟨2, by omega⟩, ⟨2, by omega⟩) -- -1
  | _, -4 => (⟨0, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩)
  | _, -3 => (⟨0, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩)
  | _, -2 => (⟨0, by omega⟩, ⟨2, by omega⟩, ⟨2, by omega⟩)
  | _, -1 => (⟨1, by omega⟩, ⟨0, by omega⟩, ⟨2, by omega⟩)
  | _, 0  => (⟨1, by omega⟩, ⟨1, by omega⟩, ⟨1, by omega⟩)
  | _, 1  => (⟨1, by omega⟩, ⟨2, by omega⟩, ⟨0, by omega⟩)
  | _, 2  => (⟨2, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩)
  | _, 3  => (⟨2, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩)
  | _, _  => (⟨2, by omega⟩, ⟨2, by omega⟩, ⟨1, by omega⟩) -- 4

def tripleComp (tr : Int × Int × Int) (comp : Nat) : Int :=
  match comp with | 0 => tr.1 | 1 => tr.2.1 | _ => tr.2.2

theorem makeM_eq_compRem (blk i j : Fin 3) (tr : Int × Int × Int) :
    makeM blk tr i j = 9 * tripleComp tr (cellCompRem blk i j).1 + (cellCompRem blk i j).2 := by
  rcases blk with ⟨b, hb⟩; rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
  match b, i, j with
  | 0, 0, 0 | 0, 0, 1 | 0, 0, 2 | 0, 1, 0 | 0, 1, 1 | 0, 1, 2 | 0, 2, 0 | 0, 2, 1 | 0, 2, 2
  | 1, 0, 0 | 1, 0, 1 | 1, 0, 2 | 1, 1, 0 | 1, 1, 1 | 1, 1, 2 | 1, 2, 0 | 1, 2, 1 | 1, 2, 2
  | 2, 0, 0 | 2, 0, 1 | 2, 0, 2 | 2, 1, 0 | 2, 1, 1 | 2, 1, 2 | 2, 2, 0 | 2, 2, 1 | 2, 2, 2 =>
    simp [makeM, makeM1, makeM2, makeM3, cellCompRem, tripleComp]; try omega

theorem cellCompRem_bounds (blk i j : Fin 3) :
    (cellCompRem blk i j).1 < 3 ∧ -4 ≤ (cellCompRem blk i j).2 ∧ (cellCompRem blk i j).2 ≤ 4 := by
  rcases blk with ⟨b, hb⟩; rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
  match b, i, j with
  | 0, 0, 0 | 0, 0, 1 | 0, 0, 2 | 0, 1, 0 | 0, 1, 1 | 0, 1, 2 | 0, 2, 0 | 0, 2, 1 | 0, 2, 2
  | 1, 0, 0 | 1, 0, 1 | 1, 0, 2 | 1, 1, 0 | 1, 1, 1 | 1, 1, 2 | 1, 2, 0 | 1, 2, 1 | 1, 2, 2
  | 2, 0, 0 | 2, 0, 1 | 2, 0, 2 | 2, 1, 0 | 2, 1, 1 | 2, 1, 2 | 2, 2, 0 | 2, 2, 1 | 2, 2, 2 =>
    simp [cellCompRem]

theorem compRemToCell_left (blk i j : Fin 3) :
    compRemToCell (cellCompRem blk i j).1 (cellCompRem blk i j).2 = (blk, i, j) := by
  rcases blk with ⟨b, hb⟩; rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
  match b, i, j with
  | 0, 0, 0 | 0, 0, 1 | 0, 0, 2 | 0, 1, 0 | 0, 1, 1 | 0, 1, 2 | 0, 2, 0 | 0, 2, 1 | 0, 2, 2
  | 1, 0, 0 | 1, 0, 1 | 1, 0, 2 | 1, 1, 0 | 1, 1, 1 | 1, 1, 2 | 1, 2, 0 | 1, 2, 1 | 1, 2, 2
  | 2, 0, 0 | 2, 0, 1 | 2, 0, 2 | 2, 1, 0 | 2, 1, 1 | 2, 1, 2 | 2, 2, 0 | 2, 2, 1 | 2, 2, 2 =>
    simp [cellCompRem, compRemToCell]

theorem compRemToCell_right (comp : Nat) (hc : comp < 3) (rem : Int) (hr1 : -4 ≤ rem) (hr2 : rem ≤ 4) :
    let c := compRemToCell comp rem
    cellCompRem c.1 c.2.1 c.2.2 = (comp, rem) := by
  have hc' : comp = 0 ∨ comp = 1 ∨ comp = 2 := by omega
  have hr' : rem = -4 ∨ rem = -3 ∨ rem = -2 ∨ rem = -1 ∨ rem = 0 ∨ rem = 1 ∨ rem = 2 ∨ rem = 3 ∨ rem = 4 := by omega
  rcases hc' with rfl | rfl | rfl <;>
    rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- A Langford slot `(idx, neg, blk, i, j)` is valid if `idx ≤ m` and `idx = 0 → neg = false`. -/
def IsValidLSlot (m idx : Nat) (neg : Bool) : Prop :=
  idx ≤ m ∧ (idx = 0 → neg = false)

def lSlotVal (m idx : Nat) (neg : Bool) (blk i j : Fin 3) : Int :=
  let v := makeM blk (tripleAt m idx) i j
  if neg then -v else v

/-- Integer in the Langford range `[-4, 4] ∪ ±[32, 40 + 27*m]`. -/
def InLangfordRange (m : Nat) (v : Int) : Prop :=
  (-4 ≤ v ∧ v ≤ 4) ∨ (32 ≤ v ∧ v ≤ 40 + 27 * (m : Int)) ∨ (-(40 + 27 * (m : Int)) ≤ v ∧ v ≤ -32)

/-- Explicit inverse mapping any `v` in `InLangfordRange m` to its unique Langford slot. -/
def valToLSlot (m : Nat) (v : Int) : Nat × Bool × Fin 3 × Fin 3 × Fin 3 :=
  let q : Int := (v + 4) / 9
  let r : Int := v - 9 * q
  if q = 0 then
    let c := compRemToCell 2 r
    (0, false, c.1, c.2.1, c.2.2)
  else
    let s : Nat := q.natAbs
    let sgn : Bool := decide (q < 0)
    if s ≤ m + 3 then
      let c := compRemToCell 0 (if sgn then -r else r)
      (s - 3, sgn, c.1, c.2.1, c.2.2)
    else
      match langfordInv m (s - (m + 3)) with
      | .hole =>
        let c := compRemToCell (if sgn then 1 else 0) r
        (0, false, c.1, c.2.1, c.2.2)
      | .fst d =>
        let c := compRemToCell 1 (if sgn then -r else r)
        (d - 3, sgn, c.1, c.2.1, c.2.2)
      | .snd d =>
        let c := compRemToCell 2 (if sgn then r else -r)
        (d - 3, !sgn, c.1, c.2.1, c.2.2)

theorem div9_unique (q r : Int) (hr1 : -4 ≤ r) (hr2 : r ≤ 4) :
    (9 * q + r + 4) / 9 = q := by omega

theorem lSlotVal_inRange {m idx : Nat} {neg : Bool} (hm : 5 ≤ m) (hv : IsValidLSlot m idx neg)
    (blk i j : Fin 3) : InLangfordRange m (lSlotVal m idx neg blk i j) := by
  rcases hv with ⟨hidx, h0⟩
  have hcr := cellCompRem_bounds blk i j
  have hval := makeM_eq_compRem blk i j (tripleAt m idx)
  unfold lSlotVal InLangfordRange
  rw [hval]
  by_cases hi0 : idx = 0
  · subst hi0
    have hnf := h0 rfl; subst hnf
    have hhb := langfordHole_bounds hm
    have hc3 : (cellCompRem blk i j).1 = 0 ∨ (cellCompRem blk i j).1 = 1 ∨ (cellCompRem blk i j).1 = 2 := by omega
    rcases hc3 with hc | hc | hc <;> simp [tripleAt, tripleComp, hc] <;> omega
  · have hd1 : 4 ≤ idx + 3 := by omega
    have hd2 : idx + 3 ≤ m + 3 := by omega
    have hab := langfordA_bounds hm hd1 hd2
    have hc3 : (cellCompRem blk i j).1 = 0 ∨ (cellCompRem blk i j).1 = 1 ∨ (cellCompRem blk i j).1 = 2 := by omega
    cases neg <;> rcases hc3 with hc | hc | hc <;> simp [tripleAt, hi0, tripleComp, hc] <;> omega

theorem valToLSlot_left {m idx : Nat} {neg : Bool} (hm : 5 ≤ m) (hv : IsValidLSlot m idx neg)
    (blk i j : Fin 3) :
    valToLSlot m (lSlotVal m idx neg blk i j) = (idx, neg, blk, i, j) := by
  rcases hv with ⟨hidx, h0⟩
  have hcr := cellCompRem_bounds blk i j
  have hleft := compRemToCell_left blk i j
  have hval := makeM_eq_compRem blk i j (tripleAt m idx)
  unfold lSlotVal valToLSlot
  rw [hval]
  by_cases hi0 : idx = 0
  · subst hi0
    have hnf := h0 rfl; subst hnf
    have hhb := langfordHole_bounds hm
    have hih := langfordInv_hole hm
    have hc3 : (cellCompRem blk i j).1 = 0 ∨ (cellCompRem blk i j).1 = 1 ∨ (cellCompRem blk i j).1 = 2 := by omega
    rcases hc3 with hc | hc | hc
    · have hq : (9 * tripleComp (tripleAt m 0) 0 + (cellCompRem blk i j).2 + 4) / 9 = ((langfordHole m + m + 3 : Nat) : Int) := by
        simp [tripleAt, tripleComp]; omega
      have hr : 9 * tripleComp (tripleAt m 0) 0 + (cellCompRem blk i j).2 - 9 * ((langfordHole m + m + 3 : Nat) : Int) = (cellCompRem blk i j).2 := by
        simp [tripleAt, tripleComp]; omega
      simp only [hc, Bool.false_eq_true, ite_false, hq, hr]
      have hne : ((langfordHole m + m + 3 : Nat) : Int) ≠ 0 := by omega
      have habs : ((langfordHole m + m + 3 : Nat) : Int).natAbs = langfordHole m + m + 3 := by omega
      have hnotle : ¬(langfordHole m + m + 3 ≤ m + 3) := by omega
      have hsub : langfordHole m + m + 3 - (m + 3) = langfordHole m := by omega
      have hnotlt : ¬(((langfordHole m + m + 3 : Nat) : Int) < 0) := by omega
      rw [ite_R hne]; rw [habs, ite_R hnotle, hsub, hih]
      dsimp only; simp only [decide_eq_false hnotlt, Bool.false_eq_true, ite_false]
      rw [← hc, hleft]
    · have hq : (9 * tripleComp (tripleAt m 0) 1 + (cellCompRem blk i j).2 + 4) / 9 = -((langfordHole m + m + 3 : Nat) : Int) := by
        simp [tripleAt, tripleComp]; omega
      have hr : 9 * tripleComp (tripleAt m 0) 1 + (cellCompRem blk i j).2 - 9 * (-((langfordHole m + m + 3 : Nat) : Int)) = (cellCompRem blk i j).2 := by
        simp [tripleAt, tripleComp]; omega
      simp only [hc, Bool.false_eq_true, ite_false, hq, hr]
      have hne : -((langfordHole m + m + 3 : Nat) : Int) ≠ 0 := by omega
      have habs : (-((langfordHole m + m + 3 : Nat) : Int)).natAbs = langfordHole m + m + 3 := by omega
      have hnotle : ¬(langfordHole m + m + 3 ≤ m + 3) := by omega
      have hsub : langfordHole m + m + 3 - (m + 3) = langfordHole m := by omega
      have hlt : -((langfordHole m + m + 3 : Nat) : Int) < 0 := by omega
      rw [ite_R hne]; rw [habs, ite_R hnotle, hsub, hih]
      dsimp only; simp only [decide_eq_true hlt, ite_true]
      rw [← hc, hleft]
    · have hq : (9 * tripleComp (tripleAt m 0) 2 + (cellCompRem blk i j).2 + 4) / 9 = 0 := by
        simp [tripleAt, tripleComp]; omega
      have hr : 9 * tripleComp (tripleAt m 0) 2 + (cellCompRem blk i j).2 - 9 * 0 = (cellCompRem blk i j).2 := by
        simp [tripleAt, tripleComp]
      simp only [hc, Bool.false_eq_true, ite_false, hq, hr, ite_true]
      rw [← hc, hleft]
  · have hd1 : 4 ≤ idx + 3 := by omega
    have hd2 : idx + 3 ≤ m + 3 := by omega
    have hab := langfordA_bounds hm hd1 hd2
    have hifst := langfordInv_fst hm hd1 hd2
    have hisnd := langfordInv_snd hm hd1 hd2
    have hc3 : (cellCompRem blk i j).1 = 0 ∨ (cellCompRem blk i j).1 = 1 ∨ (cellCompRem blk i j).1 = 2 := by omega
    cases neg
    · rcases hc3 with hc | hc | hc
      · have hq : (9 * tripleComp (tripleAt m idx) 0 + (cellCompRem blk i j).2 + 4) / 9 = ((idx + 3 : Nat) : Int) := by
          simp [tripleAt, hi0, tripleComp]; omega
        have hr : 9 * tripleComp (tripleAt m idx) 0 + (cellCompRem blk i j).2 - 9 * ((idx + 3 : Nat) : Int) = (cellCompRem blk i j).2 := by
          simp [tripleAt, hi0, tripleComp]; omega
        simp only [hc, Bool.false_eq_true, ite_false, hq, hr]
        have hne : ((idx + 3 : Nat) : Int) ≠ 0 := by omega
        have habs : ((idx + 3 : Nat) : Int).natAbs = idx + 3 := by omega
        have hle : idx + 3 ≤ m + 3 := by omega
        have hnotlt : ¬(((idx + 3 : Nat) : Int) < 0) := by omega
        rw [ite_R hne]; rw [habs, ite_L hle]
        simp only [decide_eq_false hnotlt, Bool.false_eq_true, ite_false]
        have hsub : idx + 3 - 3 = idx := by omega
        rw [← hc, hleft, hsub]
      · have hq : (9 * tripleComp (tripleAt m idx) 1 + (cellCompRem blk i j).2 + 4) / 9 = ((langfordA m (idx + 3) + m + 3 : Nat) : Int) := by
          simp [tripleAt, hi0, tripleComp]; omega
        have hr : 9 * tripleComp (tripleAt m idx) 1 + (cellCompRem blk i j).2 - 9 * ((langfordA m (idx + 3) + m + 3 : Nat) : Int) = (cellCompRem blk i j).2 := by
          simp [tripleAt, hi0, tripleComp]; omega
        simp only [hc, Bool.false_eq_true, ite_false, hq, hr]
        have hne : ((langfordA m (idx + 3) + m + 3 : Nat) : Int) ≠ 0 := by omega
        have habs : ((langfordA m (idx + 3) + m + 3 : Nat) : Int).natAbs = langfordA m (idx + 3) + m + 3 := by omega
        have hnotle : ¬(langfordA m (idx + 3) + m + 3 ≤ m + 3) := by omega
        have hsub1 : langfordA m (idx + 3) + m + 3 - (m + 3) = langfordA m (idx + 3) := by omega
        have hnotlt : ¬(((langfordA m (idx + 3) + m + 3 : Nat) : Int) < 0) := by omega
        rw [ite_R hne]; rw [habs, ite_R hnotle, hsub1, hifst]
        dsimp only; simp only [decide_eq_false hnotlt, Bool.false_eq_true, ite_false]
        have hsub : idx + 3 - 3 = idx := by omega
        rw [← hc, hleft, hsub]
      · have hq : (9 * tripleComp (tripleAt m idx) 2 + (cellCompRem blk i j).2 + 4) / 9 = -((langfordA m (idx + 3) + (idx + 3) + m + 3 : Nat) : Int) := by
          simp [tripleAt, hi0, tripleComp]; omega
        have hr : 9 * tripleComp (tripleAt m idx) 2 + (cellCompRem blk i j).2 - 9 * (-((langfordA m (idx + 3) + (idx + 3) + m + 3 : Nat) : Int)) = (cellCompRem blk i j).2 := by
          simp [tripleAt, hi0, tripleComp]; omega
        simp only [hc, Bool.false_eq_true, ite_false, hq, hr]
        have hne : -((langfordA m (idx + 3) + (idx + 3) + m + 3 : Nat) : Int) ≠ 0 := by omega
        have habs : (-((langfordA m (idx + 3) + (idx + 3) + m + 3 : Nat) : Int)).natAbs = langfordA m (idx + 3) + (idx + 3) + m + 3 := by omega
        have hnotle : ¬(langfordA m (idx + 3) + (idx + 3) + m + 3 ≤ m + 3) := by omega
        have hsub1 : langfordA m (idx + 3) + (idx + 3) + m + 3 - (m + 3) = langfordA m (idx + 3) + (idx + 3) := by omega
        have hlt : -((langfordA m (idx + 3) + (idx + 3) + m + 3 : Nat) : Int) < 0 := by omega
        rw [ite_R hne]; rw [habs, ite_R hnotle, hsub1, hisnd]
        dsimp only; simp only [decide_eq_true hlt, ite_true, Bool.not_true]
        have hsub : idx + 3 - 3 = idx := by omega
        rw [← hc, hleft, hsub]
    · rcases hc3 with hc | hc | hc
      · have hq : (-(9 * tripleComp (tripleAt m idx) 0 + (cellCompRem blk i j).2) + 4) / 9 = -((idx + 3 : Nat) : Int) := by
          simp [tripleAt, hi0, tripleComp]; omega
        have hr : -(9 * tripleComp (tripleAt m idx) 0 + (cellCompRem blk i j).2) - 9 * (-((idx + 3 : Nat) : Int)) = -(cellCompRem blk i j).2 := by
          simp [tripleAt, hi0, tripleComp]; omega
        simp only [hc, ite_true, hq, hr]
        have hne : -((idx + 3 : Nat) : Int) ≠ 0 := by omega
        have habs : (-((idx + 3 : Nat) : Int)).natAbs = idx + 3 := by omega
        have hle : idx + 3 ≤ m + 3 := by omega
        have hlt : -((idx + 3 : Nat) : Int) < 0 := by omega
        rw [ite_R hne]; rw [habs, ite_L hle]
        simp only [decide_eq_true hlt, ite_true, Int.neg_neg]
        have hsub : idx + 3 - 3 = idx := by omega
        rw [← hc, hleft, hsub]
      · have hq : (-(9 * tripleComp (tripleAt m idx) 1 + (cellCompRem blk i j).2) + 4) / 9 = -((langfordA m (idx + 3) + m + 3 : Nat) : Int) := by
          simp [tripleAt, hi0, tripleComp]; omega
        have hr : -(9 * tripleComp (tripleAt m idx) 1 + (cellCompRem blk i j).2) - 9 * (-((langfordA m (idx + 3) + m + 3 : Nat) : Int)) = -(cellCompRem blk i j).2 := by
          simp [tripleAt, hi0, tripleComp]; omega
        simp only [hc, ite_true, hq, hr]
        have hne : -((langfordA m (idx + 3) + m + 3 : Nat) : Int) ≠ 0 := by omega
        have habs : (-((langfordA m (idx + 3) + m + 3 : Nat) : Int)).natAbs = langfordA m (idx + 3) + m + 3 := by omega
        have hnotle : ¬(langfordA m (idx + 3) + m + 3 ≤ m + 3) := by omega
        have hsub1 : langfordA m (idx + 3) + m + 3 - (m + 3) = langfordA m (idx + 3) := by omega
        have hlt : -((langfordA m (idx + 3) + m + 3 : Nat) : Int) < 0 := by omega
        rw [ite_R hne]; rw [habs, ite_R hnotle, hsub1, hifst]
        dsimp only; simp only [decide_eq_true hlt, ite_true, Int.neg_neg]
        have hsub : idx + 3 - 3 = idx := by omega
        rw [← hc, hleft, hsub]
      · have hq : (-(9 * tripleComp (tripleAt m idx) 2 + (cellCompRem blk i j).2) + 4) / 9 = ((langfordA m (idx + 3) + (idx + 3) + m + 3 : Nat) : Int) := by
          simp [tripleAt, hi0, tripleComp]; omega
        have hr : -(9 * tripleComp (tripleAt m idx) 2 + (cellCompRem blk i j).2) - 9 * ((langfordA m (idx + 3) + (idx + 3) + m + 3 : Nat) : Int) = -(cellCompRem blk i j).2 := by
          simp [tripleAt, hi0, tripleComp]; omega
        simp only [hc, ite_true, hq, hr]
        have hne : ((langfordA m (idx + 3) + (idx + 3) + m + 3 : Nat) : Int) ≠ 0 := by omega
        have habs : ((langfordA m (idx + 3) + (idx + 3) + m + 3 : Nat) : Int).natAbs = langfordA m (idx + 3) + (idx + 3) + m + 3 := by omega
        have hnotle : ¬(langfordA m (idx + 3) + (idx + 3) + m + 3 ≤ m + 3) := by omega
        have hsub1 : langfordA m (idx + 3) + (idx + 3) + m + 3 - (m + 3) = langfordA m (idx + 3) + (idx + 3) := by omega
        have hnotlt : ¬(((langfordA m (idx + 3) + (idx + 3) + m + 3 : Nat) : Int) < 0) := by omega
        rw [ite_R hne]; rw [habs, ite_R hnotle, hsub1, hisnd]
        dsimp only; simp only [decide_eq_false hnotlt, Bool.false_eq_true, ite_false, Int.neg_neg, Bool.not_false]
        have hsub : idx + 3 - 3 = idx := by omega
        rw [← hc, hleft, hsub]

theorem valToLSlot_right {m : Nat} {v : Int} (hm : 5 ≤ m) (hv : InLangfordRange m v) :
    let res := valToLSlot m v
    IsValidLSlot m res.1 res.2.1 ∧
    lSlotVal m res.1 res.2.1 res.2.2.1 res.2.2.2.1 res.2.2.2.2 = v := by
  unfold valToLSlot
  generalize hq_def : (v + 4) / 9 = q
  generalize hr_def : v - 9 * q = r
  have hr_bounds : -4 ≤ r ∧ r ≤ 4 := by
    have : 9 * ((v + 4) / 9) ≤ v + 4 ∧ v + 4 < 9 * ((v + 4) / 9) + 9 := by omega
    omega
  have hq_range : q = 0 ∨ (4 ≤ q.natAbs ∧ q.natAbs ≤ 3 * m + 4) := by
    rcases hv with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  by_cases hq0 : q = 0
  · simp only [hq0, ite_true]
    have hcr := compRemToCell_right 2 (by omega) r hr_bounds.1 hr_bounds.2
    refine ⟨⟨by omega, fun _ => rfl⟩, ?_⟩
    unfold lSlotVal; rw [makeM_eq_compRem, ← hq0, hr_def, hcr]; simp [tripleAt, tripleComp]; omega
  · rw [ite_R hq0]
    have hs_bounds : 4 ≤ q.natAbs ∧ q.natAbs ≤ 3 * m + 4 := by
      rcases hq_range with h | h
      · exact absurd h hq0
      · exact h
    by_cases hsle : q.natAbs ≤ m + 3
    · rw [ite_L hsle]; dsimp only
      have hd_ne : q.natAbs - 3 ≠ 0 := by omega
      have hcr := compRemToCell_right 0 (by omega) (if decide (q < 0) then -r else r)
        (by split <;> omega) (by split <;> omega)
      refine ⟨⟨by omega, fun h => absurd h hd_ne⟩, ?_⟩
      unfold lSlotVal; rw [makeM_eq_compRem, hr_def, hcr]
      by_cases hlt : q < 0
      · simp only [decide_eq_true hlt, ite_true, tripleAt, ite_R hd_ne, tripleComp]; omega
      · simp only [decide_eq_false hlt, Bool.false_eq_true, ite_false, tripleAt, ite_R hd_ne, tripleComp]; omega
    · rw [ite_R hsle]; dsimp only
      have hp1 : 1 ≤ q.natAbs - (m + 3) := by omega
      have hp2 : q.natAbs - (m + 3) ≤ 2 * m + 1 := by omega
      have hspec := langfordInv_spec hm hp1 hp2
      cases hinv : langfordInv m (q.natAbs - (m + 3)) with
      | hole =>
        rw [hinv] at hspec; dsimp only [tagMatches] at hspec ⊢
        have hcr := compRemToCell_right (if decide (q < 0) then 1 else 0) (by split <;> omega) r hr_bounds.1 hr_bounds.2
        refine ⟨⟨by omega, fun _ => rfl⟩, ?_⟩
        unfold lSlotVal; rw [makeM_eq_compRem, hr_def, hcr]
        by_cases hlt : q < 0
        · simp only [decide_eq_true hlt, ite_true, Bool.false_eq_true, ite_false, tripleAt, tripleComp]; omega
        · simp only [decide_eq_false hlt, Bool.false_eq_true, ite_false, ite_true, tripleAt, tripleComp]; omega
      | fst d =>
        rw [hinv] at hspec; dsimp only [tagMatches] at hspec ⊢
        have hd_ne : d - 3 ≠ 0 := by omega
        have hcr := compRemToCell_right 1 (by omega) (if decide (q < 0) then -r else r)
          (by split <;> omega) (by split <;> omega)
        refine ⟨⟨by omega, fun h => absurd h hd_ne⟩, ?_⟩
        unfold lSlotVal; rw [makeM_eq_compRem, hr_def, hcr]
        have hd3 : d - 3 + 3 = d := by omega
        by_cases hlt : q < 0
        · simp only [decide_eq_true hlt, ite_true, tripleAt, ite_R hd_ne, tripleComp, hd3]; omega
        · simp only [decide_eq_false hlt, Bool.false_eq_true, ite_false, tripleAt, ite_R hd_ne, tripleComp, hd3]; omega
      | snd d =>
        rw [hinv] at hspec; dsimp only [tagMatches] at hspec ⊢
        have hd_ne : d - 3 ≠ 0 := by omega
        have hcr := compRemToCell_right 2 (by omega) (if decide (q < 0) then r else -r)
          (by split <;> omega) (by split <;> omega)
        refine ⟨⟨by omega, fun h => absurd h hd_ne⟩, ?_⟩
        unfold lSlotVal; rw [makeM_eq_compRem, hr_def, hcr]
        have hd3 : d - 3 + 3 = d := by omega
        by_cases hlt : q < 0
        · simp only [decide_eq_true hlt, Bool.not_true, Bool.false_eq_true, ite_true, ite_false, tripleAt, ite_R hd_ne, tripleComp, hd3]; omega
        · simp only [decide_eq_false hlt, Bool.not_false, Bool.false_eq_true, ite_false, ite_true, tripleAt, ite_R hd_ne, tripleComp, hd3]; omega

end AbeASMS

/- ===== Module: ASMS_Cores.lean ===== -/
/-!
# The 20 Finite Symbolic CoreSpecs for All Odd n ≥ 21

Pure `Init`-only Lean 4 (`v4.36.0`) formalization and kernel verification of all 20 finite
affine `CoreSpec`s `(h0, r_eff, e)` covering every odd order `n ≥ 21`:
- `h0 = 6`: `(6, 0, 0), (6, 0, 1)`
- `h0 = 8`: `(8, r, e)` for `r, e ∈ {0, 1, 2}`
- `h0 = 10`: `(10, r, e)` for `r, e ∈ {0, 1, 2}`
-/

namespace AbeASMS

abbrev Aff := Int × Int

def affEval (x : Aff) (lam : Int) : Int := x.1 * lam + x.2
def affAdd (x y : Aff) : Aff := (x.1 + y.1, x.2 + y.2)
def affNeg (x : Aff) : Aff := (-x.1, -x.2)

theorem affEval_add (x y : Aff) (lam : Int) :
    affEval (affAdd x y) lam = affEval x lam + affEval y lam := by
  simp only [affEval, affAdd]; rw [Int.add_mul]; omega

theorem affEval_neg (x : Aff) (lam : Int) :
    affEval (affNeg x) lam = -affEval x lam := by
  simp only [affEval, affNeg]; rw [Int.neg_mul]; omega

theorem affEval_zero (lam : Int) : affEval (0, 0) lam = 0 := by
  simp [affEval]

def affSum : Nat → (Nat → Aff) → Aff
  | 0, _ => (0, 0)
  | k + 1, f => affAdd (affSum k f) (f k)

theorem affEval_affSum (k : Nat) (f : Nat → Aff) (lam : Int) :
    affEval (affSum k f) lam = finSum k (fun i => affEval (f i.val) lam) := by
  induction k with
  | zero => simp [affSum, finSum, affEval]
  | succ k ih =>
    simp only [affSum, finSum, affEval_add, ih]

/-- Short-circuiting power-of-2 range check (fast in kernel `decide`). -/
def allRangeSC : Nat → Nat → Nat → (Nat → Bool) → Bool
  | 0, lo, lim, p => if lo < lim then p lo else true
  | d + 1, lo, lim, p =>
    if lo < lim then
      allRangeSC d lo lim p && allRangeSC d (lo + 2 ^ d) lim p
    else true

theorem allRangeSC_iff (d lo lim : Nat) (p : Nat → Bool) :
    allRangeSC d lo lim p = true ↔ ∀ i, lo ≤ i → i < lo + 2 ^ d → i < lim → p i = true := by
  induction d generalizing lo with
  | zero =>
    simp only [allRangeSC, Nat.pow_zero]
    constructor
    · intro h i h1 h2 h3
      have : i = lo := by omega
      subst this; simp [h3] at h; exact h
    · intro h
      by_cases hlt : lo < lim
      · simp [hlt]; exact h lo (by omega) (by omega) hlt
      · simp [hlt]
  | succ d ih =>
    simp only [allRangeSC]
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ]; omega
    by_cases hlt : lo < lim
    · simp only [hlt, ite_true, Bool.and_eq_true, ih]
      constructor
      · intro ⟨hl, hr⟩ i h1 h2 h3
        by_cases hm : i < lo + 2 ^ d
        · exact hl i h1 hm h3
        · exact hr i (by omega) (by omega) h3
      · intro h
        exact ⟨fun i h1 h2 h3 => h i h1 (by omega) h3,
               fun i h1 h2 h3 => h i (by omega) (by omega) h3⟩
    · simp only [hlt, ite_false]
      constructor
      · intro _ i h1 _ h3; omega
      · intro _; trivial

def allR (m : Nat) (p : Nat → Bool) : Bool := allRangeSC 9 0 m p

theorem allR_iff (m : Nat) (hm : m ≤ 512) (p : Nat → Bool) :
    allR m p = true ↔ ∀ i, i < m → p i = true := by
  simp only [allR, allRangeSC_iff]
  constructor
  · intro h i hi; exact h i (Nat.zero_le _) (by omega) hi
  · intro h i _ _ hi; exact h i hi

structure CoreSpec where
  h0 : Nat
  r_eff : Nat
  e : Nat
  L_max : Nat
  core : BTree Aff          -- (h0+6)*(h0+6), row-major; [h0+3..h0+5]^2 holds -A_{0,0} for bijection indexing
  extraB : BTree Aff        -- e * 9 entries (block b, row i, col j at b*9 + i*3 + j)
  extraP : BTree Aff        -- r_eff * 6 entries (strip s, row i, col j at s*6 + i*3 + j)
  extraQ : BTree Aff        -- r_eff * 6 entries (strip s, row i, col j at s*6 + i*2 + j)
  invSlot : BTree Nat       -- inverse mapping target idx ∈ [0, 54 + 2*L_max - 1] -> slot idx

def CoreSpec.csz (sp : CoreSpec) : Nat := sp.h0 + 6
def CoreSpec.coreAt (sp : CoreSpec) (i j : Nat) : Aff := sp.core.get (i * sp.csz + j)
def CoreSpec.extraBAt (sp : CoreSpec) (b i j : Nat) : Aff := sp.extraB.get (b * 9 + i * 3 + j)
def CoreSpec.extraPAt (sp : CoreSpec) (s i j : Nat) : Aff := sp.extraP.get (s * 6 + i * 3 + j)
def CoreSpec.extraQAt (sp : CoreSpec) (s i j : Nat) : Aff := sp.extraQ.get (s * 6 + i * 2 + j)

/-- Total number of symbolic entries in `sp`: `csz*csz + 18*e + 12*r_eff = 54 + 2*L_max`. -/
def CoreSpec.totalSlots (sp : CoreSpec) : Nat := 54 + 2 * sp.L_max

/-- Read the affine entry at flat slot `p < sp.totalSlots`:
  - `p < csz*csz`: `sp.core.get p` (where `[h0+3..h0+5]^2` holds `-A_{0,0}`)
  - `csz*csz ≤ p < csz*csz + 9*e`: `extraB`
  - `csz*csz + 9*e ≤ p < csz*csz + 18*e`: `-extraB`
  - `csz*csz + 18*e ≤ p < csz*csz + 18*e + 6*r_eff`: `extraP`
  - `csz*csz + 18*e + 6*r_eff ≤ p`: `extraQ`
-/
def CoreSpec.slotAff (sp : CoreSpec) (p : Nat) : Aff :=
  let c2 := sp.csz * sp.csz
  if p < c2 then sp.core.get p
  else if p < c2 + 9 * sp.e then sp.extraB.get (p - c2)
  else if p < c2 + 18 * sp.e then affNeg (sp.extraB.get (p - c2 - 9 * sp.e))
  else if p < c2 + 18 * sp.e + 6 * sp.r_eff then sp.extraP.get (p - c2 - 18 * sp.e)
  else sp.extraQ.get (p - c2 - 18 * sp.e - 6 * sp.r_eff)

/-- Target affine entry for index `idx ∈ [0, 54 + 2*L_max - 1]`:
  - `0 ≤ idx < 27`: `(0, (idx + 5 : Int))`
  - `27 ≤ idx < 54`: `(0, -((idx - 27 + 5 : Nat) : Int))`
  - `54 ≤ idx < 54 + L_max`: `(1, -((idx - 54 : Nat) : Int))`
  - `54 + L_max ≤ idx < 54 + 2*L_max`: `(-1, ((idx - 54 - L_max : Nat) : Int))`
-/
def targetAff (L_max idx : Nat) : Aff :=
  if idx < 27 then (0, ((idx + 5 : Nat) : Int))
  else if idx < 54 then (0, -((idx - 27 + 5 : Nat) : Int))
  else if idx < 54 + L_max then (1, -((idx - 54 : Nat) : Int))
  else (-1, ((idx - 54 - L_max : Nat) : Int))

/-- Inverse of `targetAff`: maps a valid core affine entry to its target index in `[0, 54 + 2*L_max - 1]`. -/
def affToTargetIdx (L_max : Nat) (x : Aff) : Nat :=
  if x.1 == 0 then
    if 5 ≤ x.2 then Int.toNat (x.2 - 5)
    else 27 + Int.toNat (-x.2 - 5)
  else if x.1 == 1 then
    54 + Int.toNat (-x.2)
  else
    54 + L_max + Int.toNat x.2

def checkAffQMR (sp : CoreSpec) (r0 c0 k : Nat) : Bool :=
  allR k (fun i => affSum k (fun j => sp.coreAt (r0 + i) (c0 + j)) == (0, 0)) &&
  allR k (fun j => affSum k (fun i => sp.coreAt (r0 + i) (c0 + j)) == (0, 0))

def checkAffGMS (sp : CoreSpec) (r0 c0 k : Nat) : Bool :=
  checkAffQMR sp r0 c0 k &&
  (affSum k (fun i => sp.coreAt (r0 + i) (c0 + i)) == (0, 0)) &&
  (affSum k (fun i => sp.coreAt (r0 + i) (c0 + (k - 1 - i))) == (0, 0))

def checkCoreSpec (sp : CoreSpec) : Bool :=
  let h0 := sp.h0
  let csz := sp.csz
  let bo := h0 - 6
  let tot := sp.totalSlots
  decide (h0 = 6 ∨ h0 = 8 ∨ h0 = 10) &&
  decide (tot ≤ 512) &&
  decide (csz * csz + 18 * sp.e + 12 * sp.r_eff = tot) &&
  -- 1. [h0+3..h0+5]^2 in sp.core holds -A_{0,0}
  allR 3 (fun i => allR 3 (fun j => sp.coreAt (h0 + 3 + i) (h0 + 3 + j) == affNeg (sp.coreAt (h0 + i) (h0 + j)))) &&
  -- 2. Symbolic GMS(4), GMS(5), GMS(7), A_{0,0} (GMS(3)), A_{0,1} and A_{1,0} (QMR(3,3) with A_{1,0} = -A_{0,1})
  checkAffGMS sp bo (bo + 7) 4 &&
  checkAffGMS sp (h0 - 2) (h0 - 2) 5 &&
  checkAffGMS sp (h0 - 4) (h0 - 4) 7 &&
  checkAffQMR sp h0 h0 3 &&
  (affSum 3 (fun i => sp.coreAt (h0 + i) (h0 + i)) == (0, 0)) &&
  checkAffQMR sp h0 (h0 + 3) 3 &&
  checkAffQMR sp (h0 + 3) h0 3 &&
  allR 3 (fun i => allR 3 (fun j => sp.coreAt (h0 + 3 + i) (h0 + j) == affNeg (sp.coreAt (h0 + i) (h0 + 3 + j)))) &&
  -- 3. 2-wide anti-symmetry for all L < h0 / 2
  allR (h0 / 2) (fun L =>
    let r := 2 * L
    (sp.coreAt (r + 1) (r + 1) == affNeg (sp.coreAt r r)) &&
    (sp.coreAt (r + 1) r == affNeg (sp.coreAt r (r + 1))) &&
    allR (csz - (r + 2)) (fun dj => sp.coreAt (r + 1) (r + 2 + dj) == affNeg (sp.coreAt r (r + 2 + dj))) &&
    allR (csz - (r + 2)) (fun di => sp.coreAt (r + 2 + di) (r + 1) == affNeg (sp.coreAt (r + 2 + di) r))) &&
  -- 4. Row/col sums on [r0..csz-1] for every even r0 = 2*L < h0
  allR (h0 / 2) (fun L =>
    let r0 := 2 * L
    allR (h0 - r0) (fun di => affSum (csz - r0) (fun dj => sp.coreAt (r0 + di) (r0 + dj)) == (0, 0)) &&
    allR (h0 - r0) (fun dj => affSum (csz - r0) (fun di => sp.coreAt (r0 + di) (r0 + dj)) == (0, 0))) &&
  -- 5. Partial back-diagonal sums of core (excluding [h0+3..h0+5]^2) for S = 2*h0 + 1, 2*h0 + 3, 2*h0 + 4, and 2*h0 + 5..2*h0 + 10
  allR 10 (fun dS =>
    let S := 2 * h0 + 1 + dS
    if dS == 1 then true -- S = 2*h0 + 2 never occurs
    else
      let expected : Aff := if dS == 3 then (0, -3) else (0, 0)
      affSum csz (fun i =>
        if i ≤ S && S - i < csz && !(h0 + 3 ≤ i && h0 + 3 ≤ S - i) then sp.coreAt i (S - i) else (0, 0)) == expected) &&
  -- 6. extraB blocks are symbolic QMR(3,3) of row/col sum (0, 0)
  allR sp.e (fun b =>
    allR 3 (fun i => affSum 3 (fun j => sp.extraBAt b i j) == (0, 0)) &&
    allR 3 (fun j => affSum 3 (fun i => sp.extraBAt b i j) == (0, 0))) &&
  -- 7. extraP and extraQ strips: anti-symmetry, row/col sum 0, and exact P[0][j]+Q[j][0] signature
  allR sp.r_eff (fun s =>
    allR 3 (fun j => sp.extraPAt s 1 j == affNeg (sp.extraPAt s 0 j)) &&
    allR 3 (fun i => sp.extraQAt s i 1 == affNeg (sp.extraQAt s i 0)) &&
    (affSum 3 (fun j => sp.extraPAt s 0 j) == (0, 0)) &&
    (affSum 3 (fun i => sp.extraQAt s i 0) == (0, 0)) &&
    allR 3 (fun j =>
      let exp : Aff := if (h0 == 8 && j == 0) || (h0 == 10 && j == 1) then (0, -6) else (0, 3)
      affAdd (sp.extraPAt s 0 j) (sp.extraQAt s j 0) == exp)) &&
  -- 8. Symbolic bijection: invSlot is two-sided inverse between [0, tot-1] and targetAff
  allR tot (fun idx =>
    let p := sp.invSlot.get idx
    decide (p < tot) && (sp.slotAff p == targetAff sp.L_max idx)) &&
  allR tot (fun p =>
    let x := sp.slotAff p
    let idx := affToTargetIdx sp.L_max x
    decide (idx < tot) && (targetAff sp.L_max idx == x) && (sp.invSlot.get idx == p))


def coreSpec_6_0_0 : CoreSpec where
  h0 := 6
  r_eff := 0
  e := 0
  L_max := 45
  core := .node (.node (.node (.node (.node (.node (.node (.node (.leaf ((0, 17))) (.leaf ((0, 19)))) (.node (.leaf ((1, -8))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -27))) (.leaf ((0, 0)))) (.node (.leaf ((-1, 35))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((1, -24))) (.leaf ((0, 0)))) (.node (.leaf ((-1, 44))) (.leaf ((0, 0))))) (.node (.node (.leaf ((0, -23))) (.leaf ((0, 0)))) (.node (.leaf ((-1, 40))) (.leaf ((0, 0))))))) (.node (.node (.node (.node (.leaf ((-1, 6))) (.leaf ((0, -7)))) (.node (.leaf ((1, 0))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -13))) (.leaf ((0, 0)))) (.node (.leaf ((0, -16))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((0, -22))) (.leaf ((0, 0)))) (.node (.leaf ((-1, 30))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 34))) (.leaf ((0, 0)))) (.node (.leaf ((-1, 19))) (.leaf ((0, 0)))))))) (.node (.node (.node (.node (.node (.leaf ((-1, 24))) (.leaf ((0, -24)))) (.node (.leaf ((1, -34))) (.leaf ((0, 0))))) (.node (.node (.leaf ((0, 30))) (.leaf ((0, 0)))) (.node (.leaf ((1, -14))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((1, -6))) (.leaf ((0, 0)))) (.node (.leaf ((1, -32))) (.leaf ((0, 0))))) (.node (.node (.leaf ((0, -11))) (.leaf ((0, 0)))) (.node (.leaf ((0, -31))) (.leaf ((0, 0))))))) (.node (.node (.node (.node (.leaf ((-1, 17))) (.leaf ((0, 12)))) (.node (.leaf ((-1, 3))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 27))) (.leaf ((0, 0)))) (.node (.leaf ((1, -43))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((-1, 13))) (.leaf ((0, 0)))) (.node (.leaf ((1, -28))) (.leaf ((0, 0))))) (.node (.node (.leaf ((0, 26))) (.leaf ((0, 0)))) (.node (.leaf ((1, -33))) (.leaf ((0, 0))))))))) (.node (.node (.node (.node (.node (.node (.leaf ((0, -25))) (.leaf ((0, -21)))) (.node (.leaf ((-1, 16))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -21))) (.leaf ((0, 0)))) (.node (.leaf ((-1, 25))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((1, -12))) (.leaf ((0, 0)))) (.node (.leaf ((0, -13))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -5))) (.leaf ((0, 0)))) (.node (.leaf ((0, 18))) (.leaf ((0, 0))))))) (.node (.node (.node (.node (.leaf ((-1, 42))) (.leaf ((0, -27)))) (.node (.leaf ((-1, 36))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -1))) (.leaf ((0, 0)))) (.node (.leaf ((0, -15))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((0, 14))) (.leaf ((0, 0)))) (.node (.leaf ((-1, 7))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 10))) (.leaf ((0, 0)))) (.node (.leaf ((-1, 23))) (.leaf ((0, 0)))))))) (.node (.node (.node (.node (.node (.leaf ((-1, 12))) (.leaf ((0, 8)))) (.node (.leaf ((1, -10))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 9))) (.leaf ((0, 0)))) (.node (.leaf ((1, -2))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((1, -42))) (.leaf ((0, 0)))) (.node (.leaf ((1, -41))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -16))) (.leaf ((0, 0)))) (.node (.leaf ((-1, 39))) (.leaf ((0, 0))))))) (.node (.node (.node (.node (.leaf ((0, 25))) (.leaf ((1, -18)))) (.node (.leaf ((0, -5))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 21))) (.leaf ((0, 0)))) (.node (.leaf ((1, -31))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((-1, 1))) (.leaf ((0, 0)))) (.node (.leaf ((0, 28))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -38))) (.leaf ((0, 0)))) (.node (.leaf ((0, 9))) (.leaf ((0, 0)))))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf ((1, -17))) (.leaf ((1, -7)))) (.node (.leaf ((0, 11))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 11))) (.leaf ((0, 0)))) (.node (.leaf ((1, -35))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((-1, 20))) (.leaf ((0, 0)))) (.node (.leaf ((0, -18))) (.leaf ((0, 0))))) (.node (.node (.leaf ((0, 23))) (.leaf ((0, 0)))) (.node (.leaf ((1, -40))) (.leaf ((0, 0))))))) (.node (.node (.node (.node (.leaf ((1, -22))) (.leaf ((0, 7)))) (.node (.leaf ((-1, 0))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 29))) (.leaf ((0, 0)))) (.node (.leaf ((0, 27))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((0, 22))) (.leaf ((0, 0)))) (.node (.leaf ((1, -30))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -4))) (.leaf ((0, 0)))) (.node (.leaf ((1, -19))) (.leaf ((0, 0)))))))) (.node (.node (.node (.node (.node (.leaf ((1, -20))) (.leaf ((0, 24)))) (.node (.leaf ((-1, 4))) (.leaf ((0, 0))))) (.node (.node (.leaf ((0, -30))) (.leaf ((0, 0)))) (.node (.leaf ((-1, 14))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((-1, 22))) (.leaf ((0, 0)))) (.node (.leaf ((-1, 32))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 8))) (.leaf ((0, 0)))) (.node (.leaf ((0, 5))) (.leaf ((0, 0))))))) (.node (.node (.node (.node (.leaf ((0, -17))) (.leaf ((-1, 2)))) (.node (.leaf ((1, -3))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -11))) (.leaf ((0, 0)))) (.node (.leaf ((-1, 43))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((1, -29))) (.leaf ((0, 0)))) (.node (.leaf ((0, -9))) (.leaf ((0, 0))))) (.node (.node (.leaf ((0, -26))) (.leaf ((0, 0)))) (.node (.leaf ((-1, 33))) (.leaf ((0, 0))))))))) (.node (.node (.node (.node (.node (.node (.leaf ((0, 29))) (.leaf ((-1, 28)))) (.node (.leaf ((-1, 15))) (.leaf ((0, 0))))) (.node (.node (.leaf ((0, 10))) (.leaf ((0, 0)))) (.node (.leaf ((1, -25))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((-1, 26))) (.leaf ((0, 0)))) (.node (.leaf ((0, 31))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 5))) (.leaf ((0, 0)))) (.node (.leaf ((0, 13))) (.leaf ((0, 0))))))) (.node (.node (.node (.node (.leaf ((0, -20))) (.leaf ((0, 15)))) (.node (.leaf ((1, -36))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -37))) (.leaf ((0, 0)))) (.node (.leaf ((0, -12))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((1, -9))) (.leaf ((0, 0)))) (.node (.leaf ((0, 21))) (.leaf ((0, 0))))) (.node (.node (.leaf ((0, -6))) (.leaf ((0, 0)))) (.node (.leaf ((1, -23))) (.leaf ((0, 0)))))))) (.node (.node (.node (.node (.node (.leaf ((1, -26))) (.leaf ((0, -8)))) (.node (.leaf ((0, 6))) (.leaf ((0, 0))))) (.node (.node (.leaf ((0, -14))) (.leaf ((0, 0)))) (.node (.leaf ((-1, 18))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((0, 20))) (.leaf ((0, 0)))) (.node (.leaf ((-1, 41))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -15))) (.leaf ((0, 0)))) (.node (.leaf ((1, -44))) (.leaf ((0, 0))))))) (.node (.node (.node (.node (.leaf ((0, -29))) (.leaf ((0, 16)))) (.node (.leaf ((1, -39))) (.leaf ((0, 0))))) (.node (.node (.leaf ((0, -10))) (.leaf ((0, 0)))) (.node (.leaf ((-1, 31))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((-1, 37))) (.leaf ((0, 0)))) (.node (.leaf ((0, -19))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 38))) (.leaf ((0, 0)))) (.node (.leaf ((0, -28))) (.leaf ((0, 0))))))))))
  extraB := .leaf ((0, 0))
  extraP := .leaf ((0, 0))
  extraQ := .leaf ((0, 0))
  invSlot := .node (.node (.node (.node (.node (.node (.node (.node (.leaf (117)) (.leaf (41))) (.node (.leaf (70)) (.leaf (0)))) (.node (.node (.leaf (47)) (.leaf (0))) (.node (.leaf (22)) (.leaf (0))))) (.node (.node (.node (.leaf (91)) (.leaf (0))) (.node (.leaf (7)) (.leaf (0)))) (.node (.node (.leaf (61)) (.leaf (0))) (.node (.leaf (28)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (115)) (.leaf (31))) (.node (.leaf (142)) (.leaf (0)))) (.node (.node (.leaf (81)) (.leaf (0))) (.node (.leaf (51)) (.leaf (0))))) (.node (.node (.node (.leaf (3)) (.leaf (0))) (.node (.leaf (68)) (.leaf (0)))) (.node (.node (.leaf (102)) (.leaf (0))) (.node (.leaf (46)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (126)) (.leaf (125))) (.node (.leaf (100)) (.leaf (0)))) (.node (.node (.leaf (39)) (.leaf (0))) (.node (.leaf (30)) (.leaf (0))))) (.node (.node (.node (.leaf (14)) (.leaf (0))) (.node (.leaf (89)) (.leaf (0)))) (.node (.node (.leaf (37)) (.leaf (0))) (.node (.leaf (12)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (0)) (.leaf (87))) (.node (.leaf (9)) (.leaf (0)))) (.node (.node (.leaf (24)) (.leaf (0))) (.node (.leaf (38)) (.leaf (0))))) (.node (.node (.node (.leaf (59)) (.leaf (0))) (.node (.leaf (62)) (.leaf (0)))) (.node (.node (.leaf (20)) (.leaf (0))) (.node (.leaf (98)) (.leaf (0)))))))) (.node (.node (.node (.node (.node (.node (.leaf (137)) (.leaf (111))) (.node (.leaf (18)) (.leaf (0)))) (.node (.node (.leaf (107)) (.leaf (0))) (.node (.leaf (119)) (.leaf (0))))) (.node (.node (.node (.leaf (49)) (.leaf (0))) (.node (.leaf (92)) (.leaf (0)))) (.node (.node (.leaf (127)) (.leaf (0))) (.node (.leaf (67)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (139)) (.leaf (118))) (.node (.leaf (5)) (.leaf (0)))) (.node (.node (.leaf (11)) (.leaf (0))) (.node (.leaf (90)) (.leaf (0))))) (.node (.node (.node (.leaf (83)) (.leaf (0))) (.node (.leaf (75)) (.leaf (0)))) (.node (.node (.leaf (57)) (.leaf (0))) (.node (.leaf (122)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (65)) (.leaf (96))) (.node (.leaf (54)) (.leaf (0)))) (.node (.node (.leaf (104)) (.leaf (0))) (.node (.leaf (76)) (.leaf (0))))) (.node (.node (.node (.leaf (105)) (.leaf (0))) (.node (.leaf (84)) (.leaf (0)))) (.node (.node (.leaf (72)) (.leaf (0))) (.node (.leaf (120)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (128)) (.leaf (109))) (.node (.leaf (16)) (.leaf (0)))) (.node (.node (.leaf (132)) (.leaf (0))) (.node (.leaf (33)) (.leaf (0))))) (.node (.node (.node (.leaf (135)) (.leaf (0))) (.node (.leaf (113)) (.leaf (0)))) (.node (.node (.leaf (64)) (.leaf (0))) (.node (.leaf (44)) (.leaf (0))))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf (71)) (.leaf (88))) (.node (.leaf (45)) (.leaf (0)))) (.node (.node (.leaf (52)) (.leaf (0))) (.node (.leaf (108)) (.leaf (0))))) (.node (.node (.node (.leaf (25)) (.leaf (0))) (.node (.leaf (32)) (.leaf (0)))) (.node (.node (.leaf (138)) (.leaf (0))) (.node (.leaf (101)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (26)) (.leaf (63))) (.node (.leaf (121)) (.leaf (0)))) (.node (.node (.leaf (95)) (.leaf (0))) (.node (.leaf (8)) (.leaf (0))))) (.node (.node (.node (.leaf (36)) (.leaf (0))) (.node (.leaf (97)) (.leaf (0)))) (.node (.node (.leaf (77)) (.leaf (0))) (.node (.leaf (21)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (35)) (.leaf (56))) (.node (.leaf (55)) (.leaf (0)))) (.node (.node (.leaf (106)) (.leaf (0))) (.node (.leaf (141)) (.leaf (0))))) (.node (.node (.node (.leaf (60)) (.leaf (0))) (.node (.leaf (110)) (.leaf (0)))) (.node (.node (.leaf (116)) (.leaf (0))) (.node (.leaf (103)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (114)) (.leaf (10))) (.node (.leaf (123)) (.leaf (0)))) (.node (.node (.leaf (48)) (.leaf (0))) (.node (.leaf (58)) (.leaf (0))))) (.node (.node (.node (.leaf (136)) (.leaf (0))) (.node (.leaf (79)) (.leaf (0)))) (.node (.node (.leaf (129)) (.leaf (0))) (.node (.leaf (19)) (.leaf (0)))))))) (.node (.node (.node (.node (.node (.node (.leaf (134)) (.leaf (85))) (.node (.leaf (40)) (.leaf (0)))) (.node (.node (.leaf (82)) (.leaf (0))) (.node (.leaf (73)) (.leaf (0))))) (.node (.node (.node (.leaf (133)) (.leaf (0))) (.node (.leaf (29)) (.leaf (0)))) (.node (.node (.leaf (15)) (.leaf (0))) (.node (.leaf (66)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (143)) (.leaf (112))) (.node (.leaf (34)) (.leaf (0)))) (.node (.node (.leaf (130)) (.leaf (0))) (.node (.leaf (53)) (.leaf (0))))) (.node (.node (.node (.leaf (78)) (.leaf (0))) (.node (.leaf (43)) (.leaf (0)))) (.node (.node (.leaf (50)) (.leaf (0))) (.node (.leaf (4)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (140)) (.leaf (74))) (.node (.leaf (1)) (.leaf (0)))) (.node (.node (.leaf (13)) (.leaf (0))) (.node (.leaf (69)) (.leaf (0))))) (.node (.node (.node (.leaf (94)) (.leaf (0))) (.node (.leaf (124)) (.leaf (0)))) (.node (.node (.leaf (42)) (.leaf (0))) (.node (.leaf (17)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (23)) (.leaf (80))) (.node (.leaf (99)) (.leaf (0)))) (.node (.node (.leaf (2)) (.leaf (0))) (.node (.leaf (6)) (.leaf (0))))) (.node (.node (.node (.leaf (93)) (.leaf (0))) (.node (.leaf (86)) (.leaf (0)))) (.node (.node (.leaf (27)) (.leaf (0))) (.node (.leaf (131)) (.leaf (0)))))))))
theorem coreSpec_6_0_0_ok : checkCoreSpec coreSpec_6_0_0 = true := by decide

def coreSpec_6_0_1 : CoreSpec where
  h0 := 6
  r_eff := 0
  e := 1
  L_max := 54
  core := .node (.node (.node (.node (.node (.node (.node (.node (.leaf ((1, -51))) (.leaf ((0, 19)))) (.node (.leaf ((1, -8))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -27))) (.leaf ((0, 0)))) (.node (.leaf ((1, -43))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((0, 20))) (.leaf ((0, 0)))) (.node (.leaf ((-1, 44))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 53))) (.leaf ((0, 0)))) (.node (.leaf ((-1, 40))) (.leaf ((0, 0))))))) (.node (.node (.node (.node (.leaf ((-1, 6))) (.leaf ((0, -7)))) (.node (.leaf ((-1, 52))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -13))) (.leaf ((0, 0)))) (.node (.leaf ((0, -16))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((-1, 46))) (.leaf ((0, 0)))) (.node (.leaf ((-1, 30))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 34))) (.leaf ((0, 0)))) (.node (.leaf ((-1, 35))) (.leaf ((0, 0)))))))) (.node (.node (.node (.node (.node (.leaf ((0, -20))) (.leaf ((-1, 0)))) (.node (.leaf ((1, -34))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -47))) (.leaf ((0, 0)))) (.node (.leaf ((1, -14))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((1, -6))) (.leaf ((0, 0)))) (.node (.leaf ((1, -17))) (.leaf ((0, 0))))) (.node (.node (.leaf ((0, -11))) (.leaf ((0, 0)))) (.node (.leaf ((0, -31))) (.leaf ((0, 0))))))) (.node (.node (.node (.node (.leaf ((1, -48))) (.leaf ((0, 12)))) (.node (.leaf ((-1, 3))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 27))) (.leaf ((0, 0)))) (.node (.leaf ((-1, 32))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((-1, 13))) (.leaf ((0, 0)))) (.node (.leaf ((1, -28))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -12))) (.leaf ((0, 0)))) (.node (.leaf ((1, -33))) (.leaf ((0, 0))))))))) (.node (.node (.node (.node (.node (.node (.leaf ((0, -22))) (.leaf ((0, -21)))) (.node (.leaf ((-1, 16))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -21))) (.leaf ((0, 0)))) (.node (.leaf ((-1, 25))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((0, -23))) (.leaf ((0, 0)))) (.node (.leaf ((0, -13))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -5))) (.leaf ((0, 0)))) (.node (.leaf ((0, 18))) (.leaf ((0, 0))))))) (.node (.node (.node (.node (.leaf ((-1, 42))) (.leaf ((0, -27)))) (.node (.leaf ((-1, 36))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -1))) (.leaf ((0, 0)))) (.node (.leaf ((0, -15))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((0, 14))) (.leaf ((0, 0)))) (.node (.leaf ((-1, 7))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 10))) (.leaf ((0, 0)))) (.node (.leaf ((-1, 23))) (.leaf ((0, 0)))))))) (.node (.node (.node (.node (.node (.leaf ((0, 23))) (.leaf ((0, 8)))) (.node (.leaf ((1, -10))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 9))) (.leaf ((0, 0)))) (.node (.leaf ((1, -2))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((1, -42))) (.leaf ((0, 0)))) (.node (.leaf ((1, -41))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -16))) (.leaf ((0, 0)))) (.node (.leaf ((-1, 39))) (.leaf ((0, 0))))))) (.node (.node (.node (.node (.leaf ((0, 22))) (.leaf ((1, -18)))) (.node (.leaf ((0, -5))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 21))) (.leaf ((0, 0)))) (.node (.leaf ((1, -31))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((-1, 1))) (.leaf ((0, 0)))) (.node (.leaf ((0, 28))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -38))) (.leaf ((0, 0)))) (.node (.leaf ((0, 9))) (.leaf ((0, 0)))))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf ((-1, 48))) (.leaf ((1, -7)))) (.node (.leaf ((0, 11))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 11))) (.leaf ((0, 0)))) (.node (.leaf ((-1, 43))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((0, -17))) (.leaf ((0, 0)))) (.node (.leaf ((0, -18))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -53))) (.leaf ((0, 0)))) (.node (.leaf ((1, -40))) (.leaf ((0, 0))))))) (.node (.node (.node (.node (.leaf ((1, -22))) (.leaf ((0, 7)))) (.node (.leaf ((1, -52))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 29))) (.leaf ((0, 0)))) (.node (.leaf ((0, 27))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((1, -46))) (.leaf ((0, 0)))) (.node (.leaf ((1, -30))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -4))) (.leaf ((0, 0)))) (.node (.leaf ((1, -35))) (.leaf ((0, 0)))))))) (.node (.node (.node (.node (.node (.leaf ((0, 17))) (.leaf ((1, 0)))) (.node (.leaf ((-1, 4))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 47))) (.leaf ((0, 0)))) (.node (.leaf ((-1, 14))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((-1, 22))) (.leaf ((0, 0)))) (.node (.leaf ((-1, 17))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 8))) (.leaf ((0, 0)))) (.node (.leaf ((0, 5))) (.leaf ((0, 0))))))) (.node (.node (.node (.node (.leaf ((-1, 51))) (.leaf ((-1, 2)))) (.node (.leaf ((1, -3))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -11))) (.leaf ((0, 0)))) (.node (.leaf ((1, -32))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((1, -29))) (.leaf ((0, 0)))) (.node (.leaf ((0, -9))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 12))) (.leaf ((0, 0)))) (.node (.leaf ((-1, 33))) (.leaf ((0, 0))))))))) (.node (.node (.node (.node (.node (.node (.leaf ((0, 29))) (.leaf ((-1, 28)))) (.node (.leaf ((-1, 15))) (.leaf ((0, 0))))) (.node (.node (.leaf ((0, 10))) (.leaf ((0, 0)))) (.node (.leaf ((1, -25))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((-1, 26))) (.leaf ((0, 0)))) (.node (.leaf ((0, 31))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 5))) (.leaf ((0, 0)))) (.node (.leaf ((0, 13))) (.leaf ((0, 0))))))) (.node (.node (.node (.node (.leaf ((0, -24))) (.leaf ((0, 15)))) (.node (.leaf ((1, -36))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -37))) (.leaf ((0, 0)))) (.node (.leaf ((0, -12))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((1, -9))) (.leaf ((0, 0)))) (.node (.leaf ((0, 21))) (.leaf ((0, 0))))) (.node (.node (.leaf ((0, -6))) (.leaf ((0, 0)))) (.node (.leaf ((1, -23))) (.leaf ((0, 0)))))))) (.node (.node (.node (.node (.node (.leaf ((1, -26))) (.leaf ((0, -8)))) (.node (.leaf ((0, 6))) (.leaf ((0, 0))))) (.node (.node (.leaf ((0, -14))) (.leaf ((0, 0)))) (.node (.leaf ((-1, 18))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((0, 24))) (.leaf ((0, 0)))) (.node (.leaf ((-1, 41))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -15))) (.leaf ((0, 0)))) (.node (.leaf ((1, -44))) (.leaf ((0, 0))))))) (.node (.node (.node (.node (.leaf ((0, -29))) (.leaf ((0, 16)))) (.node (.leaf ((1, -39))) (.leaf ((0, 0))))) (.node (.node (.leaf ((0, -10))) (.leaf ((0, 0)))) (.node (.leaf ((-1, 31))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((-1, 37))) (.leaf ((0, 0)))) (.node (.leaf ((0, -19))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 38))) (.leaf ((0, 0)))) (.node (.leaf ((0, -28))) (.leaf ((0, 0))))))))))
  extraB := .node (.node (.node (.node (.leaf ((0, 26))) (.leaf ((0, 30)))) (.node (.leaf ((0, 25))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 19))) (.leaf ((0, 0)))) (.node (.leaf ((1, -50))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((1, -45))) (.leaf ((0, 0)))) (.node (.leaf ((1, -49))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 24))) (.leaf ((0, 0)))) (.node (.leaf ((-1, 20))) (.leaf ((0, 0))))))
  extraP := .leaf ((0, 0))
  extraQ := .leaf ((0, 0))
  invSlot := .node (.node (.node (.node (.node (.node (.node (.node (.leaf (117)) (.leaf (151))) (.node (.leaf (70)) (.leaf (0)))) (.node (.node (.leaf (47)) (.leaf (72))) (.node (.leaf (22)) (.leaf (0))))) (.node (.node (.node (.leaf (91)) (.leaf (74))) (.node (.leaf (7)) (.leaf (0)))) (.node (.node (.leaf (153)) (.leaf (0))) (.node (.leaf (69)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (115)) (.leaf (131))) (.node (.leaf (142)) (.leaf (0)))) (.node (.node (.leaf (81)) (.leaf (0))) (.node (.leaf (150)) (.leaf (0))))) (.node (.node (.node (.leaf (3)) (.leaf (80))) (.node (.leaf (68)) (.leaf (0)))) (.node (.node (.leaf (102)) (.leaf (0))) (.node (.leaf (61)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (126)) (.leaf (147))) (.node (.leaf (100)) (.leaf (0)))) (.node (.node (.leaf (39)) (.leaf (0))) (.node (.leaf (25)) (.leaf (0))))) (.node (.node (.node (.leaf (148)) (.leaf (112))) (.node (.leaf (89)) (.leaf (0)))) (.node (.node (.leaf (161)) (.leaf (0))) (.node (.leaf (53)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (5)) (.leaf (108))) (.node (.leaf (9)) (.leaf (0)))) (.node (.node (.leaf (2)) (.leaf (0))) (.node (.leaf (132)) (.leaf (0))))) (.node (.node (.node (.leaf (59)) (.leaf (1))) (.node (.leaf (62)) (.leaf (0)))) (.node (.node (.leaf (20)) (.leaf (0))) (.node (.leaf (66)) (.leaf (0)))))))) (.node (.node (.node (.node (.node (.node (.leaf (137)) (.leaf (21))) (.node (.leaf (60)) (.leaf (0)))) (.node (.node (.leaf (107)) (.leaf (0))) (.node (.leaf (119)) (.leaf (0))))) (.node (.node (.node (.leaf (6)) (.leaf (63))) (.node (.leaf (92)) (.leaf (0)))) (.node (.node (.leaf (127)) (.leaf (0))) (.node (.leaf (8)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (139)) (.leaf (88))) (.node (.leaf (160)) (.leaf (0)))) (.node (.node (.leaf (4)) (.leaf (0))) (.node (.leaf (73)) (.leaf (0))))) (.node (.node (.node (.leaf (83)) (.leaf (24))) (.node (.leaf (75)) (.leaf (0)))) (.node (.node (.leaf (57)) (.leaf (0))) (.node (.leaf (101)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (65)) (.leaf (19))) (.node (.leaf (54)) (.leaf (0)))) (.node (.node (.leaf (104)) (.leaf (0))) (.node (.leaf (12)) (.leaf (0))))) (.node (.node (.node (.leaf (105)) (.leaf (10))) (.node (.leaf (109)) (.leaf (0)))) (.node (.node (.leaf (133)) (.leaf (0))) (.node (.leaf (58)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (128)) (.leaf (56))) (.node (.leaf (156)) (.leaf (0)))) (.node (.node (.leaf (11)) (.leaf (0))) (.node (.leaf (141)) (.leaf (0))))) (.node (.node (.node (.leaf (135)) (.leaf (159))) (.node (.leaf (113)) (.leaf (0)))) (.node (.node (.leaf (64)) (.leaf (0))) (.node (.leaf (103)) (.leaf (0))))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf (71)) (.leaf (46))) (.node (.leaf (45)) (.leaf (0)))) (.node (.node (.leaf (52)) (.leaf (48))) (.node (.leaf (96)) (.leaf (0))))) (.node (.node (.node (.leaf (14)) (.leaf (31))) (.node (.leaf (32)) (.leaf (0)))) (.node (.node (.leaf (138)) (.leaf (0))) (.node (.leaf (51)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (26)) (.leaf (41))) (.node (.leaf (155)) (.leaf (0)))) (.node (.node (.leaf (95)) (.leaf (0))) (.node (.leaf (0)) (.leaf (0))))) (.node (.node (.node (.leaf (152)) (.leaf (154))) (.node (.leaf (121)) (.leaf (0)))) (.node (.node (.leaf (77)) (.leaf (0))) (.node (.leaf (28)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (35)) (.leaf (98))) (.node (.leaf (55)) (.leaf (0)))) (.node (.node (.leaf (106)) (.leaf (0))) (.node (.leaf (36)) (.leaf (0))))) (.node (.node (.node (.leaf (144)) (.leaf (87))) (.node (.leaf (110)) (.leaf (0)))) (.node (.node (.leaf (116)) (.leaf (0))) (.node (.leaf (38)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (114)) (.leaf (125))) (.node (.leaf (123)) (.leaf (0)))) (.node (.node (.leaf (18)) (.leaf (0))) (.node (.leaf (30)) (.leaf (0))))) (.node (.node (.node (.leaf (136)) (.leaf (158))) (.node (.leaf (79)) (.leaf (0)))) (.node (.node (.leaf (129)) (.leaf (0))) (.node (.leaf (85)) (.leaf (0)))))))) (.node (.node (.node (.node (.node (.node (.leaf (134)) (.leaf (122))) (.node (.leaf (40)) (.leaf (0)))) (.node (.node (.leaf (82)) (.leaf (0))) (.node (.leaf (145)) (.leaf (0))))) (.node (.node (.node (.leaf (23)) (.leaf (118))) (.node (.leaf (29)) (.leaf (0)))) (.node (.node (.leaf (15)) (.leaf (0))) (.node (.leaf (90)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (143)) (.leaf (111))) (.node (.leaf (34)) (.leaf (0)))) (.node (.node (.leaf (130)) (.leaf (0))) (.node (.leaf (49)) (.leaf (0))))) (.node (.node (.node (.leaf (78)) (.leaf (37))) (.node (.leaf (43)) (.leaf (0)))) (.node (.node (.leaf (50)) (.leaf (0))) (.node (.leaf (67)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (140)) (.leaf (44))) (.node (.leaf (84)) (.leaf (0)))) (.node (.node (.leaf (17)) (.leaf (0))) (.node (.leaf (149)) (.leaf (0))))) (.node (.node (.node (.leaf (94)) (.leaf (97))) (.node (.leaf (124)) (.leaf (0)))) (.node (.node (.leaf (42)) (.leaf (0))) (.node (.leaf (33)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (16)) (.leaf (120))) (.node (.leaf (99)) (.leaf (0)))) (.node (.node (.leaf (157)) (.leaf (0))) (.node (.leaf (76)) (.leaf (0))))) (.node (.node (.node (.leaf (93)) (.leaf (13))) (.node (.leaf (86)) (.leaf (0)))) (.node (.node (.leaf (27)) (.leaf (0))) (.node (.leaf (146)) (.leaf (0)))))))))
theorem coreSpec_6_0_1_ok : checkCoreSpec coreSpec_6_0_1 = true := by decide

def coreSpec_8_0_0 : CoreSpec where
  h0 := 8
  r_eff := 0
  e := 0
  L_max := 71
  core := .node (.node (.node (.node (.node (.node (.node (.node (.leaf ((0, 31))) (.leaf ((1, -63)))) (.node (.leaf ((-1, 1))) (.leaf ((0, -19))))) (.node (.node (.leaf ((0, 22))) (.leaf ((-1, 40)))) (.node (.leaf ((-1, 10))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((1, -20))) (.leaf ((-1, 25)))) (.node (.leaf ((-1, 27))) (.leaf ((0, 0))))) (.node (.node (.leaf ((0, 26))) (.leaf ((1, -45)))) (.node (.leaf ((1, -70))) (.leaf ((0, 0))))))) (.node (.node (.node (.node (.leaf ((0, 20))) (.leaf ((1, -28)))) (.node (.leaf ((-1, 53))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 42))) (.leaf ((-1, 57)))) (.node (.leaf ((1, -8))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((0, -29))) (.leaf ((-1, 49)))) (.node (.leaf ((1, -5))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -59))) (.leaf ((-1, 55)))) (.node (.leaf ((0, -5))) (.leaf ((0, 0)))))))) (.node (.node (.node (.node (.node (.leaf ((-1, 52))) (.leaf ((-1, 30)))) (.node (.leaf ((1, -21))) (.leaf ((0, 0))))) (.node (.node (.leaf ((0, 15))) (.leaf ((1, -35)))) (.node (.leaf ((1, -61))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((1, -47))) (.leaf ((1, -2)))) (.node (.leaf ((1, -51))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -6))) (.leaf ((0, -21)))) (.node (.leaf ((-1, 36))) (.leaf ((0, 0))))))) (.node (.node (.node (.node (.leaf ((0, -27))) (.leaf ((-1, 67)))) (.node (.leaf ((1, -13))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -12))) (.leaf ((-1, 23)))) (.node (.leaf ((1, -34))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((-1, 19))) (.leaf ((1, -66)))) (.node (.leaf ((1, -16))) (.leaf ((0, 0))))) (.node (.node (.leaf ((0, 14))) (.leaf ((0, -7)))) (.node (.leaf ((1, -58))) (.leaf ((0, 0))))))))) (.node (.node (.node (.node (.node (.node (.leaf ((-1, 20))) (.leaf ((1, -41)))) (.node (.leaf ((1, -27))) (.leaf ((1, -18))))) (.node (.node (.leaf ((0, -26))) (.leaf ((0, -23)))) (.node (.leaf ((1, -65))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((1, -52))) (.leaf ((1, -14)))) (.node (.leaf ((-1, 21))) (.leaf ((0, 0))))) (.node (.node (.leaf ((0, -15))) (.leaf ((-1, 54)))) (.node (.leaf ((-1, 17))) (.leaf ((0, 0))))))) (.node (.node (.node (.node (.leaf ((0, 29))) (.leaf ((0, 9)))) (.node (.leaf ((-1, 9))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 50))) (.leaf ((1, -69)))) (.node (.leaf ((-1, 16))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((0, 27))) (.leaf ((-1, 56)))) (.node (.leaf ((0, -11))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 48))) (.leaf ((0, 8)))) (.node (.leaf ((-1, 44))) (.leaf ((0, 0)))))))) (.node (.node (.node (.node (.node (.leaf ((-1, 47))) (.leaf ((-1, 7)))) (.node (.leaf ((1, -64))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 6))) (.leaf ((-1, 39)))) (.node (.leaf ((1, -38))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((0, -20))) (.leaf ((0, -16)))) (.node (.leaf ((-1, 60))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -42))) (.leaf ((0, -17)))) (.node (.leaf ((-1, 3))) (.leaf ((0, 0))))))) (.node (.node (.node (.node (.leaf ((-1, 46))) (.leaf ((-1, 62)))) (.node (.leaf ((1, -1))) (.leaf ((0, 0))))) (.node (.node (.leaf ((0, -22))) (.leaf ((1, -33)))) (.node (.leaf ((1, -10))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((1, -24))) (.leaf ((1, -31)))) (.node (.leaf ((-1, 34))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 13))) (.leaf ((-1, 68)))) (.node (.leaf ((1, 0))) (.leaf ((0, 0)))))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf ((1, -46))) (.leaf ((-1, 63)))) (.node (.leaf ((-1, 37))) (.leaf ((-1, 2))))) (.node (.node (.leaf ((0, 12))) (.leaf ((1, -40)))) (.node (.leaf ((0, -6))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((-1, 43))) (.leaf ((1, -25)))) (.node (.leaf ((1, -11))) (.leaf ((0, 0))))) (.node (.node (.leaf ((0, -13))) (.leaf ((0, -9)))) (.node (.leaf ((-1, 70))) (.leaf ((0, 0))))))) (.node (.node (.node (.node (.leaf ((0, -18))) (.leaf ((-1, 45)))) (.node (.leaf ((1, -53))) (.leaf ((0, 0))))) (.node (.node (.leaf ((0, -24))) (.leaf ((1, -57)))) (.node (.leaf ((0, 11))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((0, 28))) (.leaf ((0, 19)))) (.node (.leaf ((-1, 5))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 59))) (.leaf ((1, -55)))) (.node (.leaf ((1, -39))) (.leaf ((0, 0)))))))) (.node (.node (.node (.node (.node (.leaf ((1, -32))) (.leaf ((1, -30)))) (.node (.leaf ((0, 10))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -26))) (.leaf ((0, 5)))) (.node (.leaf ((-1, 61))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((0, -25))) (.leaf ((-1, 18)))) (.node (.leaf ((-1, 51))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 22))) (.leaf ((-1, 28)))) (.node (.leaf ((1, -36))) (.leaf ((0, 0))))))) (.node (.node (.node (.node (.leaf ((0, -30))) (.leaf ((1, -67)))) (.node (.leaf ((-1, 29))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 24))) (.leaf ((1, -23)))) (.node (.leaf ((-1, 4))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((1, -19))) (.leaf ((-1, 66)))) (.node (.leaf ((1, -15))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -9))) (.leaf ((0, 7)))) (.node (.leaf ((-1, 35))) (.leaf ((0, 0))))))))) (.node (.node (.node (.node (.node (.node (.leaf ((1, -43))) (.leaf ((-1, 41)))) (.node (.leaf ((-1, 11))) (.leaf ((0, 16))))) (.node (.node (.leaf ((0, 13))) (.leaf ((-1, 58)))) (.node (.leaf ((-1, 65))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((-1, 32))) (.leaf ((-1, 14)))) (.node (.leaf ((0, -10))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 26))) (.leaf ((1, -7)))) (.node (.leaf ((1, -17))) (.leaf ((0, 0))))))) (.node (.node (.node (.node (.leaf ((0, -28))) (.leaf ((1, -54)))) (.node (.leaf ((0, -14))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -50))) (.leaf ((-1, 69)))) (.node (.leaf ((-1, 15))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((0, 30))) (.leaf ((1, -56)))) (.node (.leaf ((-1, 8))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -48))) (.leaf ((0, -8)))) (.node (.leaf ((0, 23))) (.leaf ((0, 0)))))))) (.node (.node (.node (.node (.node (.leaf ((0, 25))) (.leaf ((0, 21)))) (.node (.leaf ((-1, 64))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -22))) (.leaf ((1, -44)))) (.node (.leaf ((-1, 38))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((0, 18))) (.leaf ((1, -68)))) (.node (.leaf ((1, -60))) (.leaf ((0, 0))))) (.node (.node (.leaf ((0, 24))) (.leaf ((0, 17)))) (.node (.leaf ((1, -3))) (.leaf ((0, 0))))))) (.node (.node (.node (.node (.leaf ((0, -31))) (.leaf ((1, -62)))) (.node (.leaf ((1, -37))) (.leaf ((0, 0))))) (.node (.node (.leaf ((0, -12))) (.leaf ((-1, 33)))) (.node (.leaf ((0, 6))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((-1, 12))) (.leaf ((-1, 31)))) (.node (.leaf ((1, -4))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -29))) (.leaf ((1, -49)))) (.node (.leaf ((-1, 0))) (.leaf ((0, 0))))))))))
  extraB := .leaf ((0, 0))
  extraP := .leaf ((0, 0))
  extraQ := .leaf ((0, 0))
  invSlot := .node (.node (.node (.node (.node (.node (.node (.node (.leaf (165)) (.leaf (118))) (.node (.leaf (110)) (.leaf (140)))) (.node (.node (.leaf (83)) (.leaf (125))) (.node (.leaf (54)) (.leaf (0))))) (.node (.node (.node (.leaf (135)) (.leaf (28))) (.node (.leaf (37)) (.leaf (0)))) (.node (.node (.leaf (34)) (.leaf (85))) (.node (.leaf (124)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (35)) (.leaf (67))) (.node (.leaf (194)) (.leaf (0)))) (.node (.node (.leaf (9)) (.leaf (17))) (.node (.leaf (43)) (.leaf (0))))) (.node (.node (.node (.leaf (10)) (.leaf (80))) (.node (.leaf (108)) (.leaf (0)))) (.node (.node (.leaf (148)) (.leaf (57))) (.node (.leaf (156)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (138)) (.leaf (134))) (.node (.leaf (146)) (.leaf (0)))) (.node (.node (.leaf (75)) (.leaf (166))) (.node (.leaf (1)) (.leaf (0))))) (.node (.node (.node (.leaf (7)) (.leaf (172))) (.node (.leaf (133)) (.leaf (0)))) (.node (.node (.leaf (13)) (.leaf (184))) (.node (.leaf (143)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (183)) (.leaf (107))) (.node (.leaf (39)) (.leaf (0)))) (.node (.node (.leaf (46)) (.leaf (6))) (.node (.leaf (139)) (.leaf (0))))) (.node (.node (.node (.leaf (97)) (.leaf (159))) (.node (.leaf (102)) (.leaf (0)))) (.node (.node (.leaf (52)) (.leaf (129))) (.node (.leaf (112)) (.leaf (0)))))))) (.node (.node (.node (.node (.node (.node (.leaf (189)) (.leaf (89))) (.node (.leaf (44)) (.leaf (171)))) (.node (.node (.leaf (47)) (.leaf (65))) (.node (.leaf (167)) (.leaf (0))))) (.node (.node (.node (.leaf (123)) (.leaf (82))) (.node (.leaf (136)) (.leaf (0)))) (.node (.node (.leaf (11)) (.leaf (72))) (.node (.leaf (87)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (36)) (.leaf (62))) (.node (.leaf (16)) (.leaf (0)))) (.node (.node (.leaf (22)) (.leaf (137))) (.node (.leaf (18)) (.leaf (0))))) (.node (.node (.node (.leaf (0)) (.leaf (77))) (.node (.leaf (117)) (.leaf (0)))) (.node (.node (.leaf (95)) (.leaf (101))) (.node (.leaf (151)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (105)) (.leaf (74))) (.node (.leaf (92)) (.leaf (0)))) (.node (.node (.leaf (150)) (.leaf (131))) (.node (.leaf (59)) (.leaf (0))))) (.node (.node (.node (.leaf (26)) (.leaf (144))) (.node (.leaf (5)) (.leaf (0)))) (.node (.node (.leaf (126)) (.leaf (168))) (.node (.leaf (70)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (153)) (.leaf (114))) (.node (.leaf (30)) (.leaf (0)))) (.node (.node (.leaf (41)) (.leaf (152))) (.node (.leaf (155)) (.leaf (0))))) (.node (.node (.node (.leaf (187)) (.leaf (175))) (.node (.leaf (161)) (.leaf (0)))) (.node (.node (.leaf (104)) (.leaf (99))) (.node (.leaf (64)) (.leaf (0))))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf (111)) (.leaf (109))) (.node (.leaf (81)) (.leaf (190)))) (.node (.node (.leaf (90)) (.leaf (116))) (.node (.leaf (3)) (.leaf (0))))) (.node (.node (.node (.leaf (32)) (.leaf (2))) (.node (.leaf (66)) (.leaf (0)))) (.node (.node (.leaf (12)) (.leaf (4))) (.node (.leaf (56)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (60)) (.leaf (31))) (.node (.leaf (29)) (.leaf (0)))) (.node (.node (.leaf (192)) (.leaf (122))) (.node (.leaf (84)) (.leaf (0))))) (.node (.node (.node (.leaf (27)) (.leaf (181))) (.node (.leaf (164)) (.leaf (0)))) (.node (.node (.leaf (119)) (.leaf (86))) (.node (.leaf (141)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (69)) (.leaf (91))) (.node (.leaf (93)) (.leaf (0)))) (.node (.node (.leaf (50)) (.leaf (160))) (.node (.leaf (20)) (.leaf (0))))) (.node (.node (.node (.leaf (48)) (.leaf (45))) (.node (.leaf (158)) (.leaf (0)))) (.node (.node (.leaf (15)) (.leaf (154))) (.node (.leaf (128)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (23)) (.leaf (106))) (.node (.leaf (173)) (.leaf (0)))) (.node (.node (.leaf (162)) (.leaf (58))) (.node (.leaf (185)) (.leaf (0))))) (.node (.node (.node (.leaf (188)) (.leaf (19))) (.node (.leaf (121)) (.leaf (0)))) (.node (.node (.leaf (179)) (.leaf (71))) (.node (.leaf (127)) (.leaf (0)))))))) (.node (.node (.node (.node (.node (.node (.leaf (186)) (.leaf (38))) (.node (.leaf (76)) (.leaf (113)))) (.node (.node (.leaf (49)) (.leaf (103))) (.node (.leaf (176)) (.leaf (0))))) (.node (.node (.node (.leaf (55)) (.leaf (53))) (.node (.leaf (63)) (.leaf (0)))) (.node (.node (.leaf (24)) (.leaf (178))) (.node (.leaf (100)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (195)) (.leaf (147))) (.node (.leaf (68)) (.leaf (0)))) (.node (.node (.leaf (180)) (.leaf (14))) (.node (.leaf (73)) (.leaf (0))))) (.node (.node (.node (.leaf (120)) (.leaf (132))) (.node (.leaf (79)) (.leaf (0)))) (.node (.node (.leaf (88)) (.leaf (142))) (.node (.leaf (170)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (33)) (.leaf (96))) (.node (.leaf (115)) (.leaf (0)))) (.node (.node (.leaf (182)) (.leaf (40))) (.node (.leaf (191)) (.leaf (0))))) (.node (.node (.node (.leaf (25)) (.leaf (51))) (.node (.leaf (174)) (.leaf (0)))) (.node (.node (.leaf (78)) (.leaf (163))) (.node (.leaf (98)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (8)) (.leaf (149))) (.node (.leaf (145)) (.leaf (0)))) (.node (.node (.leaf (21)) (.leaf (42))) (.node (.leaf (169)) (.leaf (0))))) (.node (.node (.node (.leaf (177)) (.leaf (94))) (.node (.leaf (130)) (.leaf (0)))) (.node (.node (.leaf (61)) (.leaf (157))) (.node (.leaf (193)) (.leaf (0)))))))))
theorem coreSpec_8_0_0_ok : checkCoreSpec coreSpec_8_0_0 = true := by decide

def coreSpec_8_0_1 : CoreSpec where
  h0 := 8
  r_eff := 0
  e := 1
  L_max := 80
  core := .node (.node (.node (.node (.node (.node (.node (.node (.leaf ((1, -72))) (.leaf ((-1, 48)))) (.node (.leaf ((-1, 1))) (.leaf ((0, -28))))) (.node (.node (.leaf ((1, -49))) (.leaf ((-1, 40)))) (.node (.leaf ((-1, 10))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((-1, 67))) (.leaf ((-1, 25)))) (.node (.leaf ((-1, 27))) (.leaf ((0, 0))))) (.node (.node (.leaf ((0, -17))) (.leaf ((1, -61)))) (.node (.leaf ((1, -35))) (.leaf ((0, 0))))))) (.node (.node (.node (.node (.leaf ((0, -19))) (.leaf ((1, -28)))) (.node (.leaf ((-1, 75))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 42))) (.leaf ((-1, 56)))) (.node (.leaf ((1, -8))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((0, 13))) (.leaf ((-1, 45)))) (.node (.leaf ((1, -5))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -71))) (.leaf ((-1, 55)))) (.node (.leaf ((0, -5))) (.leaf ((0, 0)))))))) (.node (.node (.node (.node (.node (.leaf ((-1, 76))) (.leaf ((-1, 30)))) (.node (.leaf ((1, -21))) (.leaf ((0, 0))))) (.node (.node (.leaf ((0, 30))) (.leaf ((1, -51)))) (.node (.leaf ((1, -60))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((0, -25))) (.leaf ((1, -2)))) (.node (.leaf ((1, 0))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -6))) (.leaf ((0, -21)))) (.node (.leaf ((-1, 36))) (.leaf ((0, 0))))))) (.node (.node (.node (.node (.leaf ((0, -29))) (.leaf ((-1, 32)))) (.node (.leaf ((1, -13))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -50))) (.leaf ((-1, 23)))) (.node (.leaf ((1, -34))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((-1, 17))) (.leaf ((-1, 43)))) (.node (.leaf ((1, -16))) (.leaf ((0, 0))))) (.node (.node (.leaf ((0, 14))) (.leaf ((0, -7)))) (.node (.leaf ((1, -63))) (.leaf ((0, 0))))))))) (.node (.node (.node (.node (.node (.node (.leaf ((1, -67))) (.leaf ((1, -41)))) (.node (.leaf ((1, -27))) (.leaf ((1, -18))))) (.node (.node (.leaf ((0, 17))) (.leaf ((0, -12)))) (.node (.leaf ((-1, 58))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((1, -76))) (.leaf ((1, -14)))) (.node (.leaf ((-1, 21))) (.leaf ((0, 0))))) (.node (.node (.leaf ((0, -30))) (.leaf ((-1, 79)))) (.node (.leaf ((-1, 59))) (.leaf ((0, 0))))))) (.node (.node (.node (.node (.leaf ((0, -13))) (.leaf ((0, 18)))) (.node (.leaf ((-1, 9))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -24))) (.leaf ((-1, 53)))) (.node (.leaf ((-1, 16))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((0, 29))) (.leaf ((-1, 62)))) (.node (.leaf ((0, -11))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -20))) (.leaf ((0, 8)))) (.node (.leaf ((-1, 44))) (.leaf ((0, 0)))))))) (.node (.node (.node (.node (.node (.leaf ((0, 25))) (.leaf ((-1, 7)))) (.node (.leaf ((1, -64))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 6))) (.leaf ((-1, 39)))) (.node (.leaf ((1, -38))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((0, 19))) (.leaf ((0, -16)))) (.node (.leaf ((1, -68))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -42))) (.leaf ((-1, 19)))) (.node (.leaf ((-1, 3))) (.leaf ((0, 0))))))) (.node (.node (.node (.node (.leaf ((1, -52))) (.leaf ((1, -69)))) (.node (.leaf ((1, -1))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 49))) (.leaf ((1, -33)))) (.node (.leaf ((1, -10))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((1, -66))) (.leaf ((1, -31)))) (.node (.leaf ((-1, 34))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 13))) (.leaf ((-1, 73)))) (.node (.leaf ((-1, 74))) (.leaf ((0, 0)))))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf ((-1, 52))) (.leaf ((1, -48)))) (.node (.leaf ((-1, 37))) (.leaf ((-1, 2))))) (.node (.node (.leaf ((-1, 65))) (.leaf ((1, -40)))) (.node (.leaf ((0, -6))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((1, -57))) (.leaf ((1, -25)))) (.node (.leaf ((1, -11))) (.leaf ((0, 0))))) (.node (.node (.leaf ((0, 20))) (.leaf ((0, -18)))) (.node (.leaf ((-1, 35))) (.leaf ((0, 0))))))) (.node (.node (.node (.node (.leaf ((0, 22))) (.leaf ((-1, 61)))) (.node (.leaf ((1, -75))) (.leaf ((0, 0))))) (.node (.node (.leaf ((0, -27))) (.leaf ((1, -56)))) (.node (.leaf ((0, 11))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((0, -15))) (.leaf ((0, 28)))) (.node (.leaf ((-1, 5))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 71))) (.leaf ((1, -55)))) (.node (.leaf ((1, -39))) (.leaf ((0, 0)))))))) (.node (.node (.node (.node (.node (.leaf ((1, -12))) (.leaf ((1, -30)))) (.node (.leaf ((0, 10))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -26))) (.leaf ((0, 5)))) (.node (.leaf ((-1, 60))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((0, 9))) (.leaf ((-1, 18)))) (.node (.leaf ((-1, 0))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 22))) (.leaf ((-1, 28)))) (.node (.leaf ((1, -36))) (.leaf ((0, 0))))))) (.node (.node (.node (.node (.leaf ((0, -26))) (.leaf ((1, -32)))) (.node (.leaf ((-1, 29))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 66))) (.leaf ((1, -23)))) (.node (.leaf ((-1, 4))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((1, -17))) (.leaf ((1, -43)))) (.node (.leaf ((1, -15))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -9))) (.leaf ((0, 7)))) (.node (.leaf ((-1, 51))) (.leaf ((0, 0))))))))) (.node (.node (.node (.node (.node (.node (.leaf ((-1, 57))) (.leaf ((-1, 41)))) (.node (.leaf ((-1, 11))) (.leaf ((0, 16))))) (.node (.node (.leaf ((0, -20))) (.leaf ((-1, 63)))) (.node (.leaf ((1, -58))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((-1, 12))) (.leaf ((-1, 14)))) (.node (.leaf ((0, -10))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 26))) (.leaf ((1, -7)))) (.node (.leaf ((1, -59))) (.leaf ((0, 0))))))) (.node (.node (.node (.node (.leaf ((0, 15))) (.leaf ((1, -79)))) (.node (.leaf ((0, -14))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 24))) (.leaf ((1, -53)))) (.node (.leaf ((-1, 15))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((0, 26))) (.leaf ((1, -62)))) (.node (.leaf ((-1, 8))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 20))) (.leaf ((0, -8)))) (.node (.leaf ((0, 12))) (.leaf ((0, 0)))))))) (.node (.node (.node (.node (.node (.leaf ((0, -9))) (.leaf ((0, 21)))) (.node (.leaf ((-1, 64))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -22))) (.leaf ((1, -44)))) (.node (.leaf ((-1, 38))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((0, -22))) (.leaf ((1, -73)))) (.node (.leaf ((-1, 68))) (.leaf ((0, 0))))) (.node (.node (.leaf ((0, 27))) (.leaf ((1, -19)))) (.node (.leaf ((1, -3))) (.leaf ((0, 0))))))) (.node (.node (.node (.node (.leaf ((-1, 72))) (.leaf ((-1, 69)))) (.node (.leaf ((1, -37))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -65))) (.leaf ((-1, 33)))) (.node (.leaf ((0, 6))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((-1, 50))) (.leaf ((-1, 31)))) (.node (.leaf ((1, -4))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -29))) (.leaf ((1, -45)))) (.node (.leaf ((1, -74))) (.leaf ((0, 0))))))))))
  extraB := .node (.node (.node (.node (.leaf ((0, 24))) (.leaf ((0, 23)))) (.node (.leaf ((0, 31))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 54))) (.leaf ((0, 0)))) (.node (.leaf ((1, -70))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((1, -78))) (.leaf ((0, 0)))) (.node (.leaf ((1, -77))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 46))) (.leaf ((0, 0)))) (.node (.leaf ((-1, 47))) (.leaf ((0, 0))))))
  extraP := .leaf ((0, 0))
  extraQ := .leaf ((0, 0))
  invSlot := .node (.node (.node (.node (.node (.node (.node (.node (.leaf (165)) (.leaf (127))) (.node (.leaf (110)) (.leaf (98)))) (.node (.node (.leaf (83)) (.leaf (51))) (.node (.leaf (54)) (.leaf (0))))) (.node (.node (.node (.leaf (135)) (.leaf (96))) (.node (.leaf (37)) (.leaf (126)))) (.node (.node (.leaf (13)) (.leaf (40))) (.node (.leaf (99)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (24)) (.leaf (193))) (.node (.leaf (194)) (.leaf (45)))) (.node (.node (.leaf (177)) (.leaf (94))) (.node (.leaf (44)) (.leaf (0))))) (.node (.node (.node (.leaf (26)) (.leaf (149))) (.node (.leaf (108)) (.leaf (0)))) (.node (.node (.leaf (148)) (.leaf (31))) (.node (.leaf (30)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (21)) (.leaf (197))) (.node (.leaf (146)) (.leaf (154)))) (.node (.node (.leaf (75)) (.leaf (132))) (.node (.leaf (208)) (.leaf (0))))) (.node (.node (.node (.leaf (6)) (.leaf (147))) (.node (.leaf (133)) (.leaf (206)))) (.node (.node (.leaf (50)) (.leaf (199))) (.node (.leaf (155)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (34)) (.leaf (38))) (.node (.leaf (39)) (.leaf (211)))) (.node (.node (.leaf (23)) (.leaf (103))) (.node (.leaf (207)) (.leaf (0))))) (.node (.node (.node (.leaf (97)) (.leaf (53))) (.node (.leaf (102)) (.leaf (0)))) (.node (.node (.leaf (52)) (.leaf (198))) (.node (.leaf (202)) (.leaf (0)))))))) (.node (.node (.node (.node (.node (.node (.leaf (189)) (.leaf (18))) (.node (.leaf (5)) (.leaf (101)))) (.node (.node (.leaf (162)) (.leaf (181))) (.node (.leaf (167)) (.leaf (0))))) (.node (.node (.node (.leaf (204)) (.leaf (19))) (.node (.leaf (136)) (.leaf (4)))) (.node (.node (.leaf (192)) (.leaf (122))) (.node (.leaf (100)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (11)) (.leaf (109))) (.node (.leaf (58)) (.leaf (87)))) (.node (.node (.leaf (35)) (.leaf (116))) (.node (.leaf (14)) (.leaf (0))))) (.node (.node (.node (.leaf (200)) (.leaf (59))) (.node (.leaf (117)) (.leaf (0)))) (.node (.node (.leaf (95)) (.leaf (1))) (.node (.leaf (86)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (105)) (.leaf (85))) (.node (.leaf (92)) (.leaf (71)))) (.node (.node (.leaf (150)) (.leaf (140))) (.node (.leaf (129)) (.leaf (0))))) (.node (.node (.node (.leaf (55)) (.leaf (106))) (.node (.leaf (141)) (.leaf (0)))) (.node (.node (.leaf (84)) (.leaf (128))) (.node (.leaf (70)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (22)) (.leaf (91))) (.node (.leaf (42)) (.leaf (15)))) (.node (.node (.leaf (205)) (.leaf (160))) (.node (.leaf (169)) (.leaf (0))))) (.node (.node (.node (.leaf (187)) (.leaf (43))) (.node (.leaf (161)) (.leaf (0)))) (.node (.node (.leaf (104)) (.leaf (168))) (.node (.leaf (0)) (.leaf (0))))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf (111)) (.leaf (73))) (.node (.leaf (81)) (.leaf (114)))) (.node (.node (.leaf (90)) (.leaf (80))) (.node (.leaf (157)) (.leaf (0))))) (.node (.node (.node (.leaf (9)) (.leaf (67))) (.node (.leaf (66)) (.leaf (72)))) (.node (.node (.leaf (41)) (.leaf (156))) (.node (.leaf (115)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (60)) (.leaf (118))) (.node (.leaf (183)) (.leaf (16)))) (.node (.node (.leaf (8)) (.leaf (113))) (.node (.leaf (164)) (.leaf (0))))) (.node (.node (.node (.leaf (36)) (.leaf (182))) (.node (.leaf (112)) (.leaf (0)))) (.node (.node (.leaf (119)) (.leaf (125))) (.node (.leaf (2)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (69)) (.leaf (139))) (.node (.leaf (93)) (.leaf (163)))) (.node (.node (.leaf (25)) (.leaf (159))) (.node (.leaf (212)) (.leaf (0))))) (.node (.node (.node (.leaf (27)) (.leaf (107))) (.node (.leaf (158)) (.leaf (178)))) (.node (.node (.leaf (209)) (.leaf (203))) (.node (.leaf (124)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (138)) (.leaf (134))) (.node (.leaf (173)) (.leaf (57)))) (.node (.node (.leaf (213)) (.leaf (166))) (.node (.leaf (185)) (.leaf (0))))) (.node (.node (.node (.leaf (188)) (.leaf (172))) (.node (.leaf (121)) (.leaf (0)))) (.node (.node (.leaf (179)) (.leaf (184))) (.node (.leaf (56)) (.leaf (0)))))))) (.node (.node (.node (.node (.node (.node (.leaf (186)) (.leaf (201))) (.node (.leaf (76)) (.leaf (137)))) (.node (.node (.leaf (10)) (.leaf (77))) (.node (.leaf (191)) (.leaf (0))))) (.node (.node (.node (.leaf (196)) (.leaf (62))) (.node (.leaf (63)) (.leaf (210)))) (.node (.node (.leaf (12)) (.leaf (152))) (.node (.leaf (176)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (195)) (.leaf (89))) (.node (.leaf (68)) (.leaf (143)))) (.node (.node (.leaf (180)) (.leaf (65))) (.node (.leaf (171)) (.leaf (0))))) (.node (.node (.node (.leaf (120)) (.leaf (82))) (.node (.leaf (79)) (.leaf (0)))) (.node (.node (.leaf (88)) (.leaf (170))) (.node (.leaf (142)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (123)) (.leaf (64))) (.node (.leaf (29)) (.leaf (33)))) (.node (.node (.leaf (48)) (.leaf (175))) (.node (.leaf (32)) (.leaf (0))))) (.node (.node (.node (.leaf (153)) (.leaf (28))) (.node (.leaf (174)) (.leaf (0)))) (.node (.node (.leaf (78)) (.leaf (46))) (.node (.leaf (47)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (49)) (.leaf (74))) (.node (.leaf (145)) (.leaf (190)))) (.node (.node (.leaf (20)) (.leaf (131))) (.node (.leaf (17)) (.leaf (0))))) (.node (.node (.node (.leaf (7)) (.leaf (144))) (.node (.leaf (130)) (.leaf (0)))) (.node (.node (.leaf (61)) (.leaf (3))) (.node (.leaf (151)) (.leaf (0)))))))))
theorem coreSpec_8_0_1_ok : checkCoreSpec coreSpec_8_0_1 = true := by decide

def coreSpec_8_0_2 : CoreSpec where
  h0 := 8
  r_eff := 0
  e := 2
  L_max := 89
  core := .node (.node (.node (.node (.node (.node (.node (.node (.leaf ((0, 29))) (.leaf ((-1, 53)))) (.node (.leaf ((-1, 1))) (.leaf ((0, -13))))) (.node (.node (.leaf ((0, -25))) (.leaf ((-1, 40)))) (.node (.leaf ((-1, 10))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((-1, 24))) (.leaf ((-1, 25)))) (.node (.leaf ((-1, 27))) (.leaf ((0, 0))))) (.node (.node (.leaf ((0, 24))) (.leaf ((1, -46)))) (.node (.leaf ((1, 0))) (.leaf ((0, 0))))))) (.node (.node (.node (.node (.leaf ((-1, 79))) (.leaf ((1, -28)))) (.node (.leaf ((1, -64))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 42))) (.leaf ((1, -83)))) (.node (.leaf ((1, -8))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((-1, 56))) (.leaf ((-1, 61)))) (.node (.leaf ((1, -5))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -87))) (.leaf ((1, -12)))) (.node (.leaf ((0, -5))) (.leaf ((0, 0)))))))) (.node (.node (.node (.node (.node (.leaf ((-1, 86))) (.leaf ((-1, 30)))) (.node (.leaf ((1, -21))) (.leaf ((0, 0))))) (.node (.node (.leaf ((0, -22))) (.leaf ((1, -52)))) (.node (.leaf ((-1, 66))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((-1, 63))) (.leaf ((1, -2)))) (.node (.leaf ((-1, 72))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -6))) (.leaf ((0, -21)))) (.node (.leaf ((-1, 36))) (.leaf ((0, 0))))))) (.node (.node (.node (.node (.leaf ((-1, 35))) (.leaf ((-1, 17)))) (.node (.leaf ((1, -13))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -84))) (.leaf ((-1, 23)))) (.node (.leaf ((1, -34))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((1, -57))) (.leaf ((-1, 47)))) (.node (.leaf ((1, -16))) (.leaf ((0, 0))))) (.node (.node (.leaf ((0, 14))) (.leaf ((0, -7)))) (.node (.leaf ((1, -80))) (.leaf ((0, 0))))))))) (.node (.node (.node (.node (.node (.node (.leaf ((1, -24))) (.leaf ((1, -41)))) (.node (.leaf ((1, -27))) (.leaf ((1, -18))))) (.node (.node (.leaf ((0, -24))) (.leaf ((0, -28)))) (.node (.leaf ((-1, 50))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((1, -86))) (.leaf ((1, -14)))) (.node (.leaf ((-1, 21))) (.leaf ((0, 0))))) (.node (.node (.leaf ((0, 22))) (.leaf ((-1, 65)))) (.node (.leaf ((1, -20))) (.leaf ((0, 0))))))) (.node (.node (.node (.node (.leaf ((1, -56))) (.leaf ((0, 19)))) (.node (.leaf ((-1, 9))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 49))) (.leaf ((-1, 85)))) (.node (.leaf ((-1, 16))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((1, -35))) (.leaf ((1, -62)))) (.node (.leaf ((0, -11))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -78))) (.leaf ((0, 8)))) (.node (.leaf ((-1, 44))) (.leaf ((0, 0)))))))) (.node (.node (.node (.node (.node (.leaf ((1, -63))) (.leaf ((-1, 7)))) (.node (.leaf ((-1, 75))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 6))) (.leaf ((-1, 39)))) (.node (.leaf ((1, -38))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((1, -79))) (.leaf ((0, -16)))) (.node (.leaf ((-1, 48))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -42))) (.leaf ((0, -20)))) (.node (.leaf ((-1, 3))) (.leaf ((0, 0))))))) (.node (.node (.node (.node (.leaf ((-1, 88))) (.leaf ((-1, 32)))) (.node (.leaf ((1, -1))) (.leaf ((0, 0))))) (.node (.node (.leaf ((0, 25))) (.leaf ((1, -33)))) (.node (.leaf ((1, -10))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((1, -73))) (.leaf ((1, -31)))) (.node (.leaf ((-1, 34))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 13))) (.leaf ((-1, 74)))) (.node (.leaf ((1, -71))) (.leaf ((0, 0)))))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf ((1, -88))) (.leaf ((1, -53)))) (.node (.leaf ((-1, 37))) (.leaf ((-1, 2))))) (.node (.node (.leaf ((0, 18))) (.leaf ((1, -40)))) (.node (.leaf ((0, -6))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((-1, 58))) (.leaf ((1, -25)))) (.node (.leaf ((1, -11))) (.leaf ((0, 0))))) (.node (.node (.leaf ((0, -30))) (.leaf ((0, -19)))) (.node (.leaf ((-1, 0))) (.leaf ((0, 0))))))) (.node (.node (.node (.node (.leaf ((-1, 60))) (.leaf ((-1, 46)))) (.node (.leaf ((-1, 64))) (.leaf ((0, 0))))) (.node (.node (.leaf ((0, 12))) (.leaf ((-1, 83)))) (.node (.leaf ((0, 11))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((1, -67))) (.leaf ((0, 13)))) (.node (.leaf ((-1, 5))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 87))) (.leaf ((-1, 12)))) (.node (.leaf ((1, -39))) (.leaf ((0, 0)))))))) (.node (.node (.node (.node (.node (.leaf ((-1, 19))) (.leaf ((1, -30)))) (.node (.leaf ((0, 10))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -26))) (.leaf ((0, 5)))) (.node (.leaf ((1, -66))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((-1, 77))) (.leaf ((-1, 18)))) (.node (.leaf ((1, -72))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 22))) (.leaf ((-1, 28)))) (.node (.leaf ((1, -36))) (.leaf ((0, 0))))))) (.node (.node (.node (.node (.leaf ((0, -9))) (.leaf ((1, -17)))) (.node (.leaf ((-1, 29))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 73))) (.leaf ((1, -23)))) (.node (.leaf ((-1, 4))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((-1, 57))) (.leaf ((1, -47)))) (.node (.leaf ((1, -15))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -9))) (.leaf ((0, 7)))) (.node (.leaf ((-1, 52))) (.leaf ((0, 0))))))))) (.node (.node (.node (.node (.node (.node (.leaf ((1, -58))) (.leaf ((-1, 41)))) (.node (.leaf ((-1, 11))) (.leaf ((0, 16))))) (.node (.node (.leaf ((0, 30))) (.leaf ((-1, 80)))) (.node (.leaf ((1, -50))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((1, -19))) (.leaf ((-1, 14)))) (.node (.leaf ((0, -10))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 26))) (.leaf ((1, -7)))) (.node (.leaf ((-1, 20))) (.leaf ((0, 0))))))) (.node (.node (.node (.node (.leaf ((-1, 67))) (.leaf ((1, -65)))) (.node (.leaf ((0, -14))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -49))) (.leaf ((1, -85)))) (.node (.leaf ((-1, 15))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((0, 9))) (.leaf ((-1, 62)))) (.node (.leaf ((-1, 8))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 78))) (.leaf ((0, -8)))) (.node (.leaf ((0, 28))) (.leaf ((0, 0)))))))) (.node (.node (.node (.node (.node (.leaf ((1, -77))) (.leaf ((0, 21)))) (.node (.leaf ((1, -75))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -22))) (.leaf ((1, -44)))) (.node (.leaf ((-1, 38))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((1, -60))) (.leaf ((1, -74)))) (.node (.leaf ((1, -48))) (.leaf ((0, 0))))) (.node (.node (.leaf ((0, -12))) (.leaf ((0, 20)))) (.node (.leaf ((1, -3))) (.leaf ((0, 0))))))) (.node (.node (.node (.node (.leaf ((0, -29))) (.leaf ((1, -32)))) (.node (.leaf ((1, -37))) (.leaf ((0, 0))))) (.node (.node (.leaf ((0, -18))) (.leaf ((-1, 33)))) (.node (.leaf ((0, 6))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((-1, 84))) (.leaf ((-1, 31)))) (.node (.leaf ((1, -4))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -29))) (.leaf ((1, -61)))) (.node (.leaf ((-1, 71))) (.leaf ((0, 0))))))))))
  extraB := .node (.node (.node (.node (.node (.leaf ((0, 31))) (.leaf ((-1, 43)))) (.node (.leaf ((0, 17))) (.leaf ((0, 0))))) (.node (.node (.leaf ((0, 23))) (.leaf ((0, 0)))) (.node (.leaf ((-1, 54))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((-1, 51))) (.leaf ((0, 0)))) (.node (.leaf ((1, -70))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -76))) (.leaf ((0, 0)))) (.node (.leaf ((1, -81))) (.leaf ((0, 0))))))) (.node (.node (.node (.node (.leaf ((1, -82))) (.leaf ((0, 26)))) (.node (.leaf ((0, 15))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -68))) (.leaf ((0, 0)))) (.node (.leaf ((0, 27))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((-1, 45))) (.leaf ((0, 0)))) (.node (.leaf ((-1, 55))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 59))) (.leaf ((0, 0)))) (.node (.leaf ((1, -69))) (.leaf ((0, 0)))))))
  extraP := .leaf ((0, 0))
  extraQ := .leaf ((0, 0))
  invSlot := .node (.node (.node (.node (.node (.node (.node (.node (.leaf (165)) (.leaf (151))) (.node (.leaf (110)) (.leaf (42)))) (.node (.node (.leaf (83)) (.leaf (140))) (.node (.leaf (54)) (.leaf (228))))) (.node (.node (.node (.leaf (135)) (.leaf (64))) (.node (.leaf (37)) (.leaf (178)))) (.node (.node (.leaf (231)) (.leaf (175))) (.node (.leaf (3)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (153)) (.leaf (197))) (.node (.leaf (194)) (.leaf (29)))) (.node (.node (.leaf (47)) (.leaf (144))) (.node (.leaf (99)) (.leaf (0))))) (.node (.node (.node (.leaf (0)) (.leaf (74))) (.node (.leaf (108)) (.leaf (45)))) (.node (.node (.leaf (148)) (.leaf (131))) (.node (.leaf (101)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (27)) (.leaf (58))) (.node (.leaf (146)) (.leaf (128)))) (.node (.node (.leaf (75)) (.leaf (82))) (.node (.leaf (176)) (.leaf (170))))) (.node (.node (.node (.leaf (46)) (.leaf (89))) (.node (.leaf (133)) (.leaf (229)))) (.node (.node (.leaf (49)) (.leaf (65))) (.node (.leaf (154)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (204)) (.leaf (18))) (.node (.leaf (39)) (.leaf (152)))) (.node (.node (.leaf (36)) (.leaf (77))) (.node (.leaf (226)) (.leaf (0))))) (.node (.node (.node (.leaf (97)) (.leaf (62))) (.node (.leaf (102)) (.leaf (21)))) (.node (.node (.leaf (52)) (.leaf (199))) (.node (.leaf (206)) (.leaf (0)))))))) (.node (.node (.node (.node (.node (.node (.leaf (189)) (.leaf (202))) (.node (.leaf (184)) (.leaf (198)))) (.node (.node (.leaf (55)) (.leaf (5))) (.node (.leaf (167)) (.leaf (169))))) (.node (.node (.node (.leaf (200)) (.leaf (118))) (.node (.leaf (136)) (.leaf (11)))) (.node (.node (.leaf (162)) (.leaf (12))) (.node (.leaf (23)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (205)) (.leaf (44))) (.node (.leaf (114)) (.leaf (203)))) (.node (.node (.leaf (182)) (.leaf (80))) (.node (.leaf (164)) (.leaf (0))))) (.node (.node (.node (.leaf (196)) (.leaf (67))) (.node (.leaf (117)) (.leaf (70)))) (.node (.node (.leaf (95)) (.leaf (212))) (.node (.leaf (201)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (105)) (.leaf (124))) (.node (.leaf (92)) (.leaf (207)))) (.node (.node (.leaf (150)) (.leaf (172))) (.node (.leaf (87)) (.leaf (57))))) (.node (.node (.node (.leaf (209)) (.leaf (134))) (.node (.leaf (143)) (.leaf (127)))) (.node (.node (.leaf (112)) (.leaf (166))) (.node (.leaf (72)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (138)) (.leaf (1))) (.node (.leaf (2)) (.leaf (20)))) (.node (.node (.leaf (34)) (.leaf (159))) (.node (.leaf (10)) (.leaf (0))))) (.node (.node (.node (.leaf (187)) (.leaf (107))) (.node (.leaf (161)) (.leaf (8)))) (.node (.node (.leaf (104)) (.leaf (156))) (.node (.leaf (85)) (.leaf (0))))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf (111)) (.leaf (71))) (.node (.leaf (81)) (.leaf (98)))) (.node (.node (.leaf (90)) (.leaf (149))) (.node (.leaf (230)) (.leaf (215))))) (.node (.node (.node (.leaf (50)) (.leaf (193))) (.node (.leaf (66)) (.leaf (100)))) (.node (.node (.leaf (227)) (.leaf (94))) (.node (.leaf (221)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (60)) (.leaf (168))) (.node (.leaf (19)) (.leaf (17)))) (.node (.node (.leaf (177)) (.leaf (51))) (.node (.leaf (216)) (.leaf (0))))) (.node (.node (.node (.leaf (35)) (.leaf (96))) (.node (.leaf (26)) (.leaf (190)))) (.node (.node (.leaf (119)) (.leaf (40))) (.node (.leaf (25)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (69)) (.leaf (22))) (.node (.leaf (93)) (.leaf (208)))) (.node (.node (.leaf (223)) (.leaf (53))) (.node (.leaf (157)) (.leaf (4))))) (.node (.node (.node (.leaf (213)) (.leaf (38))) (.node (.leaf (158)) (.leaf (224)))) (.node (.node (.leaf (214)) (.leaf (103))) (.node (.leaf (6)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (33)) (.leaf (56))) (.node (.leaf (173)) (.leaf (155)))) (.node (.node (.leaf (218)) (.leaf (132))) (.node (.leaf (225)) (.leaf (0))))) (.node (.node (.node (.leaf (188)) (.leaf (147))) (.node (.leaf (121)) (.leaf (59)))) (.node (.node (.leaf (179)) (.leaf (137))) (.node (.leaf (126)) (.leaf (0)))))))) (.node (.node (.node (.node (.node (.node (.leaf (186)) (.leaf (7))) (.node (.leaf (76)) (.leaf (125)))) (.node (.node (.leaf (192)) (.leaf (115))) (.node (.leaf (217)) (.leaf (31))))) (.node (.node (.node (.leaf (48)) (.leaf (109))) (.node (.leaf (63)) (.leaf (219)))) (.node (.node (.leaf (15)) (.leaf (116))) (.node (.leaf (191)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (195)) (.leaf (171))) (.node (.leaf (68)) (.leaf (9)))) (.node (.node (.leaf (180)) (.leaf (181))) (.node (.leaf (129)) (.leaf (0))))) (.node (.node (.node (.leaf (120)) (.leaf (185))) (.node (.leaf (79)) (.leaf (220)))) (.node (.node (.leaf (88)) (.leaf (122))) (.node (.leaf (211)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (41)) (.leaf (210))) (.node (.leaf (141)) (.leaf (24)))) (.node (.node (.leaf (222)) (.leaf (16))) (.node (.leaf (43)) (.leaf (14))))) (.node (.node (.node (.leaf (123)) (.leaf (91))) (.node (.leaf (174)) (.leaf (84)))) (.node (.node (.leaf (78)) (.leaf (160))) (.node (.leaf (139)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (183)) (.leaf (113))) (.node (.leaf (145)) (.leaf (73)))) (.node (.node (.leaf (32)) (.leaf (142))) (.node (.leaf (28)) (.leaf (0))))) (.node (.node (.node (.leaf (13)) (.leaf (106))) (.node (.leaf (130)) (.leaf (163)))) (.node (.node (.leaf (61)) (.leaf (86))) (.node (.leaf (30)) (.leaf (0)))))))))
theorem coreSpec_8_0_2_ok : checkCoreSpec coreSpec_8_0_2 = true := by decide

def coreSpec_8_1_0 : CoreSpec where
  h0 := 8
  r_eff := 1
  e := 0
  L_max := 77
  core := .node (.node (.node (.node (.node (.node (.node (.node (.leaf ((1, -70))) (.leaf ((1, -19)))) (.node (.leaf ((-1, 1))) (.leaf ((0, -9))))) (.node (.node (.leaf ((-1, 60))) (.leaf ((-1, 40)))) (.node (.leaf ((-1, 10))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((-1, 55))) (.leaf ((-1, 25)))) (.node (.leaf ((-1, 27))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 74))) (.leaf ((1, -47)))) (.node (.leaf ((-1, 53))) (.leaf ((0, 0))))))) (.node (.node (.node (.node (.leaf ((0, 24))) (.leaf ((1, -28)))) (.node (.leaf ((1, -61))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 42))) (.leaf ((-1, 50)))) (.node (.leaf ((1, -8))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((0, 13))) (.leaf ((-1, 57)))) (.node (.leaf ((1, -5))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -68))) (.leaf ((0, -27)))) (.node (.leaf ((0, -5))) (.leaf ((0, 0)))))))) (.node (.node (.node (.node (.node (.leaf ((-1, 73))) (.leaf ((-1, 30)))) (.node (.leaf ((1, -21))) (.leaf ((0, 0))))) (.node (.node (.leaf ((0, -17))) (.leaf ((1, -56)))) (.node (.leaf ((1, -62))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((0, -28))) (.leaf ((1, -2)))) (.node (.leaf ((1, -17))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -6))) (.leaf ((0, -21)))) (.node (.leaf ((-1, 36))) (.leaf ((0, 0))))))) (.node (.node (.node (.node (.leaf ((0, -30))) (.leaf ((1, -43)))) (.node (.leaf ((1, -13))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 59))) (.leaf ((-1, 23)))) (.node (.leaf ((1, -34))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((-1, 0))) (.leaf ((-1, 72)))) (.node (.leaf ((1, -16))) (.leaf ((0, 0))))) (.node (.node (.leaf ((0, 14))) (.leaf ((0, -7)))) (.node (.leaf ((1, -75))) (.leaf ((0, 0))))))))) (.node (.node (.node (.node (.node (.node (.leaf ((1, -55))) (.leaf ((1, -41)))) (.node (.leaf ((1, -27))) (.leaf ((1, -18))))) (.node (.node (.leaf ((1, -74))) (.leaf ((0, -19)))) (.node (.leaf ((-1, 54))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((1, -73))) (.leaf ((1, -14)))) (.node (.leaf ((-1, 21))) (.leaf ((0, 0))))) (.node (.node (.leaf ((0, 17))) (.leaf ((-1, 65)))) (.node (.leaf ((1, -67))) (.leaf ((0, 0))))))) (.node (.node (.node (.node (.leaf ((0, -13))) (.leaf ((0, 18)))) (.node (.leaf ((-1, 9))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -12))) (.leaf ((-1, 69)))) (.node (.leaf ((-1, 16))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((0, 30))) (.leaf ((-1, 48)))) (.node (.leaf ((0, -11))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 45))) (.leaf ((0, 8)))) (.node (.leaf ((-1, 44))) (.leaf ((0, 0)))))))) (.node (.node (.node (.node (.node (.leaf ((0, 28))) (.leaf ((-1, 7)))) (.node (.leaf ((1, -49))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 6))) (.leaf ((-1, 39)))) (.node (.leaf ((1, -38))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((0, -24))) (.leaf ((0, -16)))) (.node (.leaf ((-1, 20))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -42))) (.leaf ((-1, 71)))) (.node (.leaf ((-1, 3))) (.leaf ((0, 0))))))) (.node (.node (.node (.node (.leaf ((1, -63))) (.leaf ((1, -51)))) (.node (.leaf ((1, -1))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -60))) (.leaf ((1, -33)))) (.node (.leaf ((1, -10))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((0, 22))) (.leaf ((1, -31)))) (.node (.leaf ((-1, 34))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 13))) (.leaf ((-1, 66)))) (.node (.leaf ((-1, 46))) (.leaf ((0, 0)))))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf ((-1, 63))) (.leaf ((-1, 19)))) (.node (.leaf ((-1, 37))) (.leaf ((-1, 2))))) (.node (.node (.leaf ((-1, 76))) (.leaf ((1, -40)))) (.node (.leaf ((0, -6))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((1, -52))) (.leaf ((1, -25)))) (.node (.leaf ((1, -11))) (.leaf ((0, 0))))) (.node (.node (.leaf ((0, 31))) (.leaf ((0, -18)))) (.node (.leaf ((1, -53))) (.leaf ((0, 0))))))) (.node (.node (.node (.node (.leaf ((0, -20))) (.leaf ((-1, 47)))) (.node (.leaf ((-1, 61))) (.leaf ((0, 0))))) (.node (.node (.leaf ((0, 23))) (.leaf ((1, -50)))) (.node (.leaf ((0, 11))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((0, 25))) (.leaf ((0, 9)))) (.node (.leaf ((-1, 5))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 68))) (.leaf ((0, 27)))) (.node (.leaf ((1, -39))) (.leaf ((0, 0)))))))) (.node (.node (.node (.node (.node (.leaf ((1, -24))) (.leaf ((1, -30)))) (.node (.leaf ((0, 10))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -26))) (.leaf ((0, 5)))) (.node (.leaf ((-1, 62))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((0, -12))) (.leaf ((-1, 18)))) (.node (.leaf ((-1, 17))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 22))) (.leaf ((-1, 28)))) (.node (.leaf ((1, -36))) (.leaf ((0, 0))))))) (.node (.node (.node (.node (.leaf ((0, -15))) (.leaf ((-1, 43)))) (.node (.leaf ((-1, 29))) (.leaf ((0, 0))))) (.node (.node (.leaf ((0, -22))) (.leaf ((1, -23)))) (.node (.leaf ((-1, 4))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((1, 0))) (.leaf ((1, -72)))) (.node (.leaf ((1, -15))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -9))) (.leaf ((0, 7)))) (.node (.leaf ((-1, 56))) (.leaf ((0, 0))))))))) (.node (.node (.node (.node (.node (.node (.leaf ((-1, 52))) (.leaf ((-1, 41)))) (.node (.leaf ((-1, 11))) (.leaf ((0, 16))))) (.node (.node (.leaf ((0, -31))) (.leaf ((-1, 75)))) (.node (.leaf ((1, -54))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((-1, 24))) (.leaf ((-1, 14)))) (.node (.leaf ((0, -10))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 26))) (.leaf ((1, -7)))) (.node (.leaf ((-1, 67))) (.leaf ((0, 0))))))) (.node (.node (.node (.node (.leaf ((0, -25))) (.leaf ((1, -65)))) (.node (.leaf ((0, -14))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 12))) (.leaf ((1, -69)))) (.node (.leaf ((-1, 15))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((0, 15))) (.leaf ((1, -48)))) (.node (.leaf ((-1, 8))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -45))) (.leaf ((0, -8)))) (.node (.leaf ((0, 19))) (.leaf ((0, 0)))))))) (.node (.node (.node (.node (.node (.leaf ((0, 12))) (.leaf ((0, 21)))) (.node (.leaf ((-1, 49))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -22))) (.leaf ((1, -44)))) (.node (.leaf ((-1, 38))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((0, 20))) (.leaf ((1, -66)))) (.node (.leaf ((1, -20))) (.leaf ((0, 0))))) (.node (.node (.leaf ((0, -23))) (.leaf ((1, -71)))) (.node (.leaf ((1, -3))) (.leaf ((0, 0))))))) (.node (.node (.node (.node (.leaf ((-1, 70))) (.leaf ((-1, 51)))) (.node (.leaf ((1, -37))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -76))) (.leaf ((-1, 33)))) (.node (.leaf ((0, 6))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((1, -59))) (.leaf ((-1, 31)))) (.node (.leaf ((1, -4))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -29))) (.leaf ((1, -57)))) (.node (.leaf ((1, -46))) (.leaf ((0, 0))))))))))
  extraB := .leaf ((0, 0))
  extraP := .node (.node (.node (.leaf ((1, -64))) (.leaf ((1, -35)))) (.node (.leaf ((0, 29))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 35))) (.leaf ((0, -29)))) (.node (.leaf ((-1, 64))) (.leaf ((0, 0)))))
  extraQ := .node (.node (.node (.leaf ((-1, 58))) (.leaf ((0, -26)))) (.node (.leaf ((1, -32))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -58))) (.leaf ((0, 26)))) (.node (.leaf ((-1, 32))) (.leaf ((0, 0)))))
  invSlot := .node (.node (.node (.node (.node (.node (.node (.node (.leaf (165)) (.leaf (34))) (.node (.leaf (110)) (.leaf (73)))) (.node (.node (.leaf (83)) (.leaf (77))) (.node (.leaf (54)) (.leaf (0))))) (.node (.node (.node (.leaf (135)) (.leaf (62))) (.node (.leaf (37)) (.leaf (0)))) (.node (.node (.leaf (206)) (.leaf (58))) (.node (.leaf (203)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (24)) (.leaf (89))) (.node (.leaf (194)) (.leaf (170)))) (.node (.node (.leaf (177)) (.leaf (65))) (.node (.leaf (169)) (.leaf (0))))) (.node (.node (.node (.leaf (198)) (.leaf (82))) (.node (.leaf (108)) (.leaf (0)))) (.node (.node (.leaf (148)) (.leaf (112))) (.node (.leaf (151)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (153)) (.leaf (64))) (.node (.leaf (146)) (.leaf (178)))) (.node (.node (.leaf (75)) (.leaf (175))) (.node (.leaf (127)) (.leaf (0))))) (.node (.node (.node (.leaf (25)) (.leaf (85))) (.node (.leaf (133)) (.leaf (0)))) (.node (.node (.leaf (12)) (.leaf (71))) (.node (.leaf (100)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (50)) (.leaf (74))) (.node (.leaf (39)) (.leaf (4)))) (.node (.node (.leaf (45)) (.leaf (131))) (.node (.leaf (99)) (.leaf (0))))) (.node (.node (.node (.leaf (97)) (.leaf (144))) (.node (.leaf (102)) (.leaf (0)))) (.node (.node (.leaf (52)) (.leaf (152))) (.node (.leaf (0)) (.leaf (0)))))))) (.node (.node (.node (.node (.node (.node (.leaf (189)) (.leaf (47))) (.node (.leaf (42)) (.leaf (1)))) (.node (.node (.leaf (21)) (.leaf (159))) (.node (.leaf (167)) (.leaf (0))))) (.node (.node (.node (.leaf (41)) (.leaf (107))) (.node (.leaf (136)) (.leaf (0)))) (.node (.node (.leaf (20)) (.leaf (137))) (.node (.leaf (46)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (27)) (.leaf (134))) (.node (.leaf (87)) (.leaf (182)))) (.node (.node (.leaf (9)) (.leaf (166))) (.node (.leaf (17)) (.leaf (0))))) (.node (.node (.node (.leaf (49)) (.leaf (172))) (.node (.leaf (117)) (.leaf (0)))) (.node (.node (.leaf (95)) (.leaf (16))) (.node (.leaf (56)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (105)) (.leaf (118))) (.node (.leaf (92)) (.leaf (115)))) (.node (.node (.leaf (150)) (.leaf (197))) (.node (.leaf (155)) (.leaf (0))))) (.node (.node (.node (.leaf (185)) (.leaf (129))) (.node (.leaf (204)) (.leaf (0)))) (.node (.node (.leaf (29)) (.leaf (143))) (.node (.leaf (196)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (123)) (.leaf (67))) (.node (.leaf (5)) (.leaf (163)))) (.node (.node (.leaf (22)) (.leaf (141))) (.node (.leaf (164)) (.leaf (0))))) (.node (.node (.node (.leaf (187)) (.leaf (80))) (.node (.leaf (161)) (.leaf (0)))) (.node (.node (.leaf (104)) (.leaf (44))) (.node (.leaf (157)) (.leaf (0))))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf (111)) (.leaf (124))) (.node (.leaf (81)) (.leaf (101)))) (.node (.node (.leaf (90)) (.leaf (132))) (.node (.leaf (140)) (.leaf (0))))) (.node (.node (.node (.leaf (30)) (.leaf (147))) (.node (.leaf (66)) (.leaf (0)))) (.node (.node (.leaf (184)) (.leaf (126))) (.node (.leaf (31)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (60)) (.leaf (38))) (.node (.leaf (128)) (.leaf (15)))) (.node (.node (.leaf (162)) (.leaf (103))) (.node (.leaf (142)) (.leaf (0))))) (.node (.node (.node (.leaf (26)) (.leaf (53))) (.node (.leaf (200)) (.leaf (0)))) (.node (.node (.leaf (119)) (.leaf (98))) (.node (.leaf (114)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (69)) (.leaf (193))) (.node (.leaf (93)) (.leaf (190)))) (.node (.node (.leaf (13)) (.leaf (94))) (.node (.leaf (176)) (.leaf (0))))) (.node (.node (.node (.leaf (207)) (.leaf (149))) (.node (.leaf (158)) (.leaf (0)))) (.node (.node (.leaf (35)) (.leaf (168))) (.node (.leaf (14)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (138)) (.leaf (96))) (.node (.leaf (173)) (.leaf (48)))) (.node (.node (.leaf (55)) (.leaf (40))) (.node (.leaf (2)) (.leaf (0))))) (.node (.node (.node (.leaf (188)) (.leaf (51))) (.node (.leaf (121)) (.leaf (0)))) (.node (.node (.leaf (179)) (.leaf (202))) (.node (.leaf (183)) (.leaf (0)))))))) (.node (.node (.node (.node (.node (.node (.leaf (186)) (.leaf (28))) (.node (.leaf (76)) (.leaf (199)))) (.node (.node (.leaf (10)) (.leaf (205))) (.node (.leaf (59)) (.leaf (0))))) (.node (.node (.node (.leaf (8)) (.leaf (106))) (.node (.leaf (63)) (.leaf (0)))) (.node (.node (.leaf (201)) (.leaf (154))) (.node (.leaf (72)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (195)) (.leaf (91))) (.node (.leaf (68)) (.leaf (156)))) (.node (.node (.leaf (180)) (.leaf (160))) (.node (.leaf (113)) (.leaf (0))))) (.node (.node (.node (.leaf (120)) (.leaf (19))) (.node (.leaf (79)) (.leaf (0)))) (.node (.node (.leaf (88)) (.leaf (125))) (.node (.leaf (171)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (7)) (.leaf (109))) (.node (.leaf (84)) (.leaf (57)))) (.node (.node (.leaf (36)) (.leaf (116))) (.node (.leaf (70)) (.leaf (0))))) (.node (.node (.node (.leaf (6)) (.leaf (86))) (.node (.leaf (174)) (.leaf (0)))) (.node (.node (.leaf (78)) (.leaf (3))) (.node (.leaf (139)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (23)) (.leaf (43))) (.node (.leaf (145)) (.leaf (33)))) (.node (.node (.leaf (11)) (.leaf (122))) (.node (.leaf (191)) (.leaf (0))))) (.node (.node (.node (.leaf (192)) (.leaf (181))) (.node (.leaf (130)) (.leaf (0)))) (.node (.node (.leaf (61)) (.leaf (32))) (.node (.leaf (18)) (.leaf (0)))))))))
theorem coreSpec_8_1_0_ok : checkCoreSpec coreSpec_8_1_0 = true := by decide

def coreSpec_8_1_1 : CoreSpec where
  h0 := 8
  r_eff := 1
  e := 1
  L_max := 86
  core := .node (.node (.node (.node (.node (.node (.node (.node (.leaf ((1, -79))) (.leaf ((-1, 65)))) (.node (.leaf ((-1, 1))) (.leaf ((0, -19))))) (.node (.node (.leaf ((-1, 81))) (.leaf ((-1, 40)))) (.node (.leaf ((-1, 10))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((1, -83))) (.leaf ((-1, 25)))) (.node (.leaf ((-1, 27))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 56))) (.leaf ((1, -49)))) (.node (.leaf ((-1, 24))) (.leaf ((0, 0))))))) (.node (.node (.node (.node (.leaf ((0, -18))) (.leaf ((1, -28)))) (.node (.leaf ((1, -45))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 42))) (.leaf ((0, 30)))) (.node (.leaf ((1, -8))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((0, -24))) (.leaf ((-1, 57)))) (.node (.leaf ((1, -5))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 78))) (.leaf ((-1, 46)))) (.node (.leaf ((0, -5))) (.leaf ((0, 0)))))))) (.node (.node (.node (.node (.node (.leaf ((1, -62))) (.leaf ((-1, 30)))) (.node (.leaf ((1, -21))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -84))) (.leaf ((1, -53)))) (.node (.leaf ((1, -68))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((0, -17))) (.leaf ((1, -2)))) (.node (.leaf ((1, -19))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -6))) (.leaf ((0, -21)))) (.node (.leaf ((-1, 36))) (.leaf ((0, 0))))))) (.node (.node (.node (.node (.leaf ((0, -29))) (.leaf ((1, -71)))) (.node (.leaf ((1, -13))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -73))) (.leaf ((-1, 23)))) (.node (.leaf ((1, -34))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((-1, 67))) (.leaf ((-1, 70)))) (.node (.leaf ((1, -16))) (.leaf ((0, 0))))) (.node (.node (.leaf ((0, 14))) (.leaf ((0, -7)))) (.node (.leaf ((1, -80))) (.leaf ((0, 0))))))))) (.node (.node (.node (.node (.node (.node (.leaf ((-1, 83))) (.leaf ((1, -41)))) (.node (.leaf ((1, -27))) (.leaf ((1, -18))))) (.node (.node (.leaf ((1, -56))) (.leaf ((0, -27)))) (.node (.leaf ((-1, 48))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((-1, 62))) (.leaf ((1, -14)))) (.node (.leaf ((-1, 21))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 84))) (.leaf ((-1, 72)))) (.node (.leaf ((-1, 82))) (.leaf ((0, 0))))))) (.node (.node (.node (.node (.leaf ((0, 24))) (.leaf ((0, 23)))) (.node (.leaf ((-1, 9))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -35))) (.leaf ((-1, 51)))) (.node (.leaf ((-1, 16))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((0, 29))) (.leaf ((-1, 17)))) (.node (.leaf ((0, -11))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 55))) (.leaf ((0, 8)))) (.node (.leaf ((-1, 44))) (.leaf ((0, 0)))))))) (.node (.node (.node (.node (.node (.leaf ((0, 17))) (.leaf ((-1, 7)))) (.node (.leaf ((1, -64))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 6))) (.leaf ((-1, 39)))) (.node (.leaf ((1, -38))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((0, 18))) (.leaf ((0, -16)))) (.node (.leaf ((1, -59))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -42))) (.leaf ((0, -12)))) (.node (.leaf ((-1, 3))) (.leaf ((0, 0))))))) (.node (.node (.node (.node (.leaf ((1, -61))) (.leaf ((1, -58)))) (.node (.leaf ((1, -1))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -81))) (.leaf ((1, -33)))) (.node (.leaf ((1, -10))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((1, -66))) (.leaf ((1, -31)))) (.node (.leaf ((-1, 34))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 13))) (.leaf ((-1, 76)))) (.node (.leaf ((-1, 77))) (.leaf ((0, 0)))))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf ((-1, 61))) (.leaf ((1, -65)))) (.node (.leaf ((-1, 37))) (.leaf ((-1, 2))))) (.node (.node (.leaf ((1, -20))) (.leaf ((1, -40)))) (.node (.leaf ((0, -6))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((-1, 0))) (.leaf ((1, -25)))) (.node (.leaf ((1, -11))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -60))) (.leaf ((0, -23)))) (.node (.leaf ((1, -24))) (.leaf ((0, 0))))))) (.node (.node (.node (.node (.leaf ((0, -13))) (.leaf ((-1, 49)))) (.node (.leaf ((-1, 45))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 12))) (.leaf ((0, -30)))) (.node (.leaf ((0, 11))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((0, 28))) (.leaf ((0, 19)))) (.node (.leaf ((-1, 5))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -78))) (.leaf ((1, -46)))) (.node (.leaf ((1, -39))) (.leaf ((0, 0)))))))) (.node (.node (.node (.node (.node (.leaf ((-1, 85))) (.leaf ((1, -30)))) (.node (.leaf ((0, 10))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -26))) (.leaf ((0, 5)))) (.node (.leaf ((-1, 68))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((0, 26))) (.leaf ((-1, 18)))) (.node (.leaf ((-1, 19))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 22))) (.leaf ((-1, 28)))) (.node (.leaf ((1, -36))) (.leaf ((0, 0))))))) (.node (.node (.node (.node (.leaf ((0, -15))) (.leaf ((-1, 71)))) (.node (.leaf ((-1, 29))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 66))) (.leaf ((1, -23)))) (.node (.leaf ((-1, 4))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((1, -67))) (.leaf ((1, -70)))) (.node (.leaf ((1, -15))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -9))) (.leaf ((0, 7)))) (.node (.leaf ((-1, 53))) (.leaf ((0, 0))))))))) (.node (.node (.node (.node (.node (.node (.leaf ((1, 0))) (.leaf ((-1, 41)))) (.node (.leaf ((-1, 11))) (.leaf ((0, 16))))) (.node (.node (.leaf ((-1, 60))) (.leaf ((-1, 80)))) (.node (.leaf ((1, -48))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((1, -85))) (.leaf ((-1, 14)))) (.node (.leaf ((0, -10))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 26))) (.leaf ((1, -7)))) (.node (.leaf ((1, -82))) (.leaf ((0, 0))))))) (.node (.node (.node (.node (.leaf ((0, -28))) (.leaf ((1, -72)))) (.node (.leaf ((0, -14))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 35))) (.leaf ((1, -51)))) (.node (.leaf ((-1, 15))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((0, 15))) (.leaf ((1, -17)))) (.node (.leaf ((-1, 8))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -55))) (.leaf ((0, -8)))) (.node (.leaf ((0, 27))) (.leaf ((0, 0)))))))) (.node (.node (.node (.node (.node (.leaf ((0, -26))) (.leaf ((0, 21)))) (.node (.leaf ((-1, 64))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -22))) (.leaf ((1, -44)))) (.node (.leaf ((-1, 38))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((0, 13))) (.leaf ((1, -76)))) (.node (.leaf ((-1, 59))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -12))) (.leaf ((0, 12)))) (.node (.leaf ((1, -3))) (.leaf ((0, 0))))))) (.node (.node (.node (.node (.leaf ((-1, 79))) (.leaf ((-1, 58)))) (.node (.leaf ((1, -37))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 20))) (.leaf ((-1, 33)))) (.node (.leaf ((0, 6))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((-1, 73))) (.leaf ((-1, 31)))) (.node (.leaf ((1, -4))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -29))) (.leaf ((1, -57)))) (.node (.leaf ((1, -77))) (.leaf ((0, 0))))))))))
  extraB := .node (.node (.node (.node (.leaf ((0, 9))) (.leaf ((0, 20)))) (.node (.leaf ((0, 31))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 54))) (.leaf ((0, 0)))) (.node (.leaf ((1, -52))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((1, -63))) (.leaf ((0, 0)))) (.node (.leaf ((1, -74))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 43))) (.leaf ((0, 0)))) (.node (.leaf ((-1, 32))) (.leaf ((0, 0))))))
  extraP := .node (.node (.node (.leaf ((1, -75))) (.leaf ((1, -50)))) (.node (.leaf ((0, 25))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 50))) (.leaf ((0, -25)))) (.node (.leaf ((-1, 75))) (.leaf ((0, 0)))))
  extraQ := .node (.node (.node (.leaf ((-1, 69))) (.leaf ((0, -22)))) (.node (.leaf ((1, -47))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -69))) (.leaf ((0, 22)))) (.node (.leaf ((-1, 47))) (.leaf ((0, 0)))))
  invSlot := .node (.node (.node (.node (.node (.node (.node (.node (.leaf (165)) (.leaf (201))) (.node (.leaf (110)) (.leaf (211)))) (.node (.node (.leaf (83)) (.leaf (47))) (.node (.leaf (54)) (.leaf (50))))) (.node (.node (.node (.leaf (135)) (.leaf (109))) (.node (.leaf (37)) (.leaf (101)))) (.node (.node (.leaf (7)) (.leaf (116))) (.node (.leaf (142)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (23)) (.leaf (115))) (.node (.leaf (194)) (.leaf (35)))) (.node (.node (.leaf (8)) (.leaf (181))) (.node (.leaf (218)) (.leaf (0))))) (.node (.node (.node (.leaf (26)) (.leaf (41))) (.node (.leaf (108)) (.leaf (190)))) (.node (.node (.leaf (148)) (.leaf (122))) (.node (.leaf (30)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (196)) (.leaf (57))) (.node (.leaf (146)) (.leaf (48)))) (.node (.node (.leaf (75)) (.leaf (112))) (.node (.leaf (185)) (.leaf (0))))) (.node (.node (.node (.leaf (216)) (.leaf (91))) (.node (.leaf (133)) (.leaf (178)))) (.node (.node (.leaf (169)) (.leaf (160))) (.node (.leaf (4)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (6)) (.leaf (17))) (.node (.leaf (39)) (.leaf (71)))) (.node (.node (.leaf (224)) (.leaf (203))) (.node (.leaf (207)) (.leaf (0))))) (.node (.node (.node (.leaf (97)) (.leaf (106))) (.node (.leaf (102)) (.leaf (163)))) (.node (.node (.leaf (52)) (.leaf (98))) (.node (.leaf (157)) (.leaf (0)))))))) (.node (.node (.node (.node (.node (.node (.leaf (189)) (.leaf (151))) (.node (.leaf (55)) (.leaf (198)))) (.node (.node (.leaf (182)) (.leaf (53))) (.node (.leaf (167)) (.leaf (0))))) (.node (.node (.node (.leaf (138)) (.leaf (38))) (.node (.leaf (136)) (.leaf (156)))) (.node (.node (.leaf (11)) (.leaf (103))) (.node (.leaf (49)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (27)) (.leaf (36))) (.node (.leaf (33)) (.leaf (18)))) (.node (.node (.leaf (213)) (.leaf (132))) (.node (.leaf (202)) (.leaf (0))))) (.node (.node (.node (.leaf (200)) (.leaf (147))) (.node (.leaf (117)) (.leaf (56)))) (.node (.node (.leaf (95)) (.leaf (184))) (.node (.leaf (100)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (105)) (.leaf (124))) (.node (.leaf (92)) (.leaf (143)))) (.node (.node (.leaf (150)) (.leaf (51))) (.node (.leaf (99)) (.leaf (0))))) (.node (.node (.node (.leaf (123)) (.leaf (96))) (.node (.leaf (212)) (.leaf (210)))) (.node (.node (.leaf (3)) (.leaf (40))) (.node (.leaf (70)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (153)) (.leaf (193))) (.node (.leaf (113)) (.leaf (45)))) (.node (.node (.leaf (24)) (.leaf (94))) (.node (.leaf (34)) (.leaf (0))))) (.node (.node (.node (.leaf (187)) (.leaf (149))) (.node (.leaf (161)) (.leaf (114)))) (.node (.node (.leaf (104)) (.leaf (215))) (.node (.leaf (139)) (.leaf (0))))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf (111)) (.leaf (214))) (.node (.leaf (81)) (.leaf (125)))) (.node (.node (.leaf (90)) (.leaf (82))) (.node (.leaf (208)) (.leaf (5))))) (.node (.node (.node (.leaf (225)) (.leaf (89))) (.node (.leaf (66)) (.leaf (220)))) (.node (.node (.leaf (162)) (.leaf (65))) (.node (.leaf (86)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (60)) (.leaf (16))) (.node (.leaf (84)) (.leaf (1)))) (.node (.node (.leaf (192)) (.leaf (77))) (.node (.leaf (171)) (.leaf (0))))) (.node (.node (.node (.leaf (168)) (.leaf (62))) (.node (.leaf (42)) (.leaf (126)))) (.node (.node (.leaf (119)) (.leaf (73))) (.node (.leaf (29)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (69)) (.leaf (0))) (.node (.leaf (93)) (.leaf (152)))) (.node (.node (.leaf (13)) (.leaf (144))) (.node (.leaf (222)) (.leaf (0))))) (.node (.node (.node (.leaf (21)) (.leaf (74))) (.node (.leaf (158)) (.leaf (31)))) (.node (.node (.leaf (209)) (.leaf (131))) (.node (.leaf (197)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (22)) (.leaf (64))) (.node (.leaf (173)) (.leaf (128)))) (.node (.node (.leaf (177)) (.leaf (175))) (.node (.leaf (59)) (.leaf (0))))) (.node (.node (.node (.leaf (188)) (.leaf (154))) (.node (.leaf (121)) (.leaf (32)))) (.node (.node (.leaf (179)) (.leaf (137))) (.node (.leaf (140)) (.leaf (0)))))))) (.node (.node (.node (.node (.node (.node (.leaf (186)) (.leaf (127))) (.node (.leaf (76)) (.leaf (58)))) (.node (.node (.leaf (9)) (.leaf (172))) (.node (.leaf (72)) (.leaf (0))))) (.node (.node (.node (.leaf (10)) (.leaf (134))) (.node (.leaf (63)) (.leaf (141)))) (.node (.node (.leaf (12)) (.leaf (166))) (.node (.leaf (14)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (195)) (.leaf (19))) (.node (.leaf (68)) (.leaf (206)))) (.node (.node (.leaf (180)) (.leaf (159))) (.node (.leaf (164)) (.leaf (0))))) (.node (.node (.node (.leaf (120)) (.leaf (107))) (.node (.leaf (79)) (.leaf (15)))) (.node (.node (.leaf (88)) (.leaf (223))) (.node (.leaf (221)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (183)) (.leaf (46))) (.node (.leaf (155)) (.leaf (87)))) (.node (.node (.leaf (20)) (.leaf (80))) (.node (.leaf (176)) (.leaf (0))))) (.node (.node (.node (.leaf (25)) (.leaf (67))) (.node (.leaf (174)) (.leaf (217)))) (.node (.node (.leaf (78)) (.leaf (199))) (.node (.leaf (129)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (204)) (.leaf (118))) (.node (.leaf (145)) (.leaf (28)))) (.node (.node (.leaf (219)) (.leaf (43))) (.node (.leaf (191)) (.leaf (0))))) (.node (.node (.node (.leaf (205)) (.leaf (85))) (.node (.leaf (130)) (.leaf (2)))) (.node (.node (.leaf (61)) (.leaf (170))) (.node (.leaf (44)) (.leaf (0)))))))))
theorem coreSpec_8_1_1_ok : checkCoreSpec coreSpec_8_1_1 = true := by decide

def coreSpec_8_1_2 : CoreSpec where
  h0 := 8
  r_eff := 1
  e := 2
  L_max := 95
  core := .node (.node (.node (.node (.node (.node (.node (.node (.leaf ((1, 0))) (.leaf ((1, -67)))) (.node (.leaf ((-1, 1))) (.leaf ((0, -26))))) (.node (.node (.leaf ((-1, 59))) (.leaf ((-1, 40)))) (.node (.leaf ((-1, 10))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((-1, 19))) (.leaf ((-1, 25)))) (.node (.leaf ((-1, 27))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 68))) (.leaf ((1, -57)))) (.node (.leaf ((-1, 94))) (.leaf ((0, 0))))))) (.node (.node (.node (.node (.leaf ((1, -76))) (.leaf ((1, -28)))) (.node (.leaf ((1, -80))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 42))) (.leaf ((0, -23)))) (.node (.leaf ((1, -8))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((-1, 91))) (.leaf ((-1, 46)))) (.node (.leaf ((1, -5))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -88))) (.leaf ((0, -20)))) (.node (.leaf ((0, -5))) (.leaf ((0, 0)))))))) (.node (.node (.node (.node (.node (.leaf ((1, -93))) (.leaf ((-1, 30)))) (.node (.leaf ((1, -21))) (.leaf ((0, 0))))) (.node (.node (.leaf ((0, 17))) (.leaf ((1, -58)))) (.node (.leaf ((1, -92))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((1, -35))) (.leaf ((1, -2)))) (.node (.leaf ((1, -79))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -6))) (.leaf ((0, -21)))) (.node (.leaf ((-1, 36))) (.leaf ((0, 0))))))) (.node (.node (.node (.node (.leaf ((-1, 60))) (.leaf ((1, -24)))) (.node (.leaf ((1, -13))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 50))) (.leaf ((-1, 23)))) (.node (.leaf ((1, -34))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((-1, 32))) (.leaf ((-1, 63)))) (.node (.leaf ((1, -16))) (.leaf ((0, 0))))) (.node (.node (.leaf ((0, 14))) (.leaf ((0, -7)))) (.node (.leaf ((1, -73))) (.leaf ((0, 0))))))))) (.node (.node (.node (.node (.node (.node (.leaf ((1, -19))) (.leaf ((1, -41)))) (.node (.leaf ((1, -27))) (.leaf ((1, -18))))) (.node (.node (.leaf ((1, -68))) (.leaf ((0, -15)))) (.node (.leaf ((-1, 45))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((-1, 93))) (.leaf ((1, -14)))) (.node (.leaf ((-1, 21))) (.leaf ((0, 0))))) (.node (.node (.leaf ((0, -17))) (.leaf ((-1, 84)))) (.node (.leaf ((1, -48))) (.leaf ((0, 0))))))) (.node (.node (.node (.node (.leaf ((1, -91))) (.leaf ((0, 27)))) (.node (.leaf ((-1, 9))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 53))) (.leaf ((-1, 61)))) (.node (.leaf ((-1, 16))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((1, -60))) (.leaf ((-1, 49)))) (.node (.leaf ((0, -11))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 62))) (.leaf ((0, 8)))) (.node (.leaf ((-1, 44))) (.leaf ((0, 0)))))))) (.node (.node (.node (.node (.node (.leaf ((-1, 35))) (.leaf ((-1, 7)))) (.node (.leaf ((1, -51))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 6))) (.leaf ((-1, 39)))) (.node (.leaf ((1, -38))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((-1, 76))) (.leaf ((0, -16)))) (.node (.leaf ((-1, 54))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -42))) (.leaf ((0, -24)))) (.node (.leaf ((-1, 3))) (.leaf ((0, 0))))))) (.node (.node (.node (.node (.leaf ((1, -66))) (.leaf ((1, -12)))) (.node (.leaf ((1, -1))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -59))) (.leaf ((1, -33)))) (.node (.leaf ((1, -10))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((0, 29))) (.leaf ((1, -31)))) (.node (.leaf ((-1, 34))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 13))) (.leaf ((-1, 72)))) (.node (.leaf ((-1, 82))) (.leaf ((0, 0)))))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf ((-1, 66))) (.leaf ((-1, 67)))) (.node (.leaf ((-1, 37))) (.leaf ((-1, 2))))) (.node (.node (.leaf ((-1, 20))) (.leaf ((1, -40)))) (.node (.leaf ((0, -6))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((1, -17))) (.leaf ((1, -25)))) (.node (.leaf ((1, -11))) (.leaf ((0, 0))))) (.node (.node (.leaf ((0, -18))) (.leaf ((0, -27)))) (.node (.leaf ((1, -94))) (.leaf ((0, 0))))))) (.node (.node (.node (.node (.leaf ((-1, 85))) (.leaf ((-1, 57)))) (.node (.leaf ((-1, 80))) (.leaf ((0, 0))))) (.node (.node (.leaf ((0, -25))) (.leaf ((0, 23)))) (.node (.leaf ((0, 11))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((1, -70))) (.leaf ((0, 26)))) (.node (.leaf ((-1, 5))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 88))) (.leaf ((0, 20)))) (.node (.leaf ((1, -39))) (.leaf ((0, 0)))))))) (.node (.node (.node (.node (.node (.leaf ((1, -78))) (.leaf ((1, -30)))) (.node (.leaf ((0, 10))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -26))) (.leaf ((0, 5)))) (.node (.leaf ((-1, 92))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((-1, 65))) (.leaf ((-1, 18)))) (.node (.leaf ((-1, 79))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 22))) (.leaf ((-1, 28)))) (.node (.leaf ((1, -36))) (.leaf ((0, 0))))))) (.node (.node (.node (.node (.leaf ((-1, 89))) (.leaf ((-1, 24)))) (.node (.leaf ((-1, 29))) (.leaf ((0, 0))))) (.node (.node (.leaf ((0, -29))) (.leaf ((1, -23)))) (.node (.leaf ((-1, 4))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((1, -32))) (.leaf ((1, -63)))) (.node (.leaf ((1, -15))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -9))) (.leaf ((0, 7)))) (.node (.leaf ((-1, 58))) (.leaf ((0, 0))))))))) (.node (.node (.node (.node (.node (.node (.leaf ((-1, 17))) (.leaf ((-1, 41)))) (.node (.leaf ((-1, 11))) (.leaf ((0, 16))))) (.node (.node (.leaf ((0, 18))) (.leaf ((-1, 73)))) (.node (.leaf ((1, -45))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((-1, 78))) (.leaf ((-1, 14)))) (.node (.leaf ((0, -10))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 26))) (.leaf ((1, -7)))) (.node (.leaf ((-1, 48))) (.leaf ((0, 0))))))) (.node (.node (.node (.node (.leaf ((-1, 70))) (.leaf ((1, -84)))) (.node (.leaf ((0, -14))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -53))) (.leaf ((1, -61)))) (.node (.leaf ((-1, 15))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((1, -89))) (.leaf ((1, -49)))) (.node (.leaf ((-1, 8))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -62))) (.leaf ((0, -8)))) (.node (.leaf ((0, 15))) (.leaf ((0, 0)))))))) (.node (.node (.node (.node (.node (.leaf ((1, -65))) (.leaf ((0, 21)))) (.node (.leaf ((-1, 51))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -22))) (.leaf ((1, -44)))) (.node (.leaf ((-1, 38))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((1, -85))) (.leaf ((1, -72)))) (.node (.leaf ((1, -54))) (.leaf ((0, 0))))) (.node (.node (.leaf ((0, 25))) (.leaf ((0, 24)))) (.node (.leaf ((1, -3))) (.leaf ((0, 0))))))) (.node (.node (.node (.node (.leaf ((-1, 0))) (.leaf ((-1, 12)))) (.node (.leaf ((1, -37))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -20))) (.leaf ((-1, 33)))) (.node (.leaf ((0, 6))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((1, -50))) (.leaf ((-1, 31)))) (.node (.leaf ((1, -4))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -29))) (.leaf ((1, -46)))) (.node (.leaf ((1, -82))) (.leaf ((0, 0))))))))))
  extraB := .node (.node (.node (.node (.node (.leaf ((0, 19))) (.leaf ((-1, 64)))) (.node (.leaf ((0, 28))) (.leaf ((0, 0))))) (.node (.node (.leaf ((0, 31))) (.leaf ((0, 0)))) (.node (.leaf ((-1, 47))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((-1, 55))) (.leaf ((0, 0)))) (.node (.leaf ((1, -86))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -71))) (.leaf ((0, 0)))) (.node (.leaf ((1, -69))) (.leaf ((0, 0))))))) (.node (.node (.node (.node (.leaf ((1, -74))) (.leaf ((0, 13)))) (.node (.leaf ((0, 30))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -83))) (.leaf ((0, 0)))) (.node (.leaf ((0, 22))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((-1, 52))) (.leaf ((0, 0)))) (.node (.leaf ((-1, 56))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 43))) (.leaf ((0, 0)))) (.node (.leaf ((1, -77))) (.leaf ((0, 0)))))))
  extraP := .node (.node (.node (.leaf ((1, -81))) (.leaf ((1, -90)))) (.node (.leaf ((0, -9))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 90))) (.leaf ((0, 9)))) (.node (.leaf ((-1, 81))) (.leaf ((0, 0)))))
  extraQ := .node (.node (.node (.leaf ((-1, 75))) (.leaf ((0, 12)))) (.node (.leaf ((1, -87))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -75))) (.leaf ((0, -12)))) (.node (.leaf ((-1, 87))) (.leaf ((0, 0)))))
  invSlot := .node (.node (.node (.node (.node (.node (.node (.node (.leaf (165)) (.leaf (197))) (.node (.leaf (110)) (.leaf (203)))) (.node (.node (.leaf (83)) (.leaf (67))) (.node (.leaf (54)) (.leaf (238))))) (.node (.node (.node (.leaf (135)) (.leaf (236))) (.node (.leaf (37)) (.leaf (32)))) (.node (.node (.leaf (192)) (.leaf (80))) (.node (.leaf (164)) (.leaf (24)))))) (.node (.node (.node (.node (.leaf (213)) (.leaf (127))) (.node (.leaf (194)) (.leaf (71)))) (.node (.node (.leaf (49)) (.leaf (16))) (.node (.leaf (31)) (.leaf (219))))) (.node (.node (.node (.leaf (30)) (.leaf (118))) (.node (.leaf (108)) (.leaf (129)))) (.node (.node (.leaf (148)) (.leaf (6))) (.node (.leaf (14)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (237)) (.leaf (5))) (.node (.leaf (146)) (.leaf (208)))) (.node (.node (.leaf (75)) (.leaf (107))) (.node (.leaf (191)) (.leaf (85))))) (.node (.node (.node (.leaf (55)) (.leaf (113))) (.node (.leaf (133)) (.leaf (156)))) (.node (.node (.leaf (223)) (.leaf (159))) (.node (.leaf (59)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (36)) (.leaf (206))) (.node (.leaf (39)) (.leaf (198)))) (.node (.node (.leaf (227)) (.leaf (172))) (.node (.leaf (87)) (.leaf (241))))) (.node (.node (.node (.leaf (97)) (.leaf (134))) (.node (.leaf (102)) (.leaf (220)))) (.node (.node (.leaf (52)) (.leaf (166))) (.node (.leaf (25)) (.leaf (0)))))))) (.node (.node (.node (.node (.node (.node (.leaf (189)) (.leaf (8))) (.node (.leaf (142)) (.leaf (98)))) (.node (.node (.leaf (243)) (.leaf (62))) (.node (.leaf (167)) (.leaf (229))))) (.node (.node (.node (.leaf (169)) (.leaf (100))) (.node (.leaf (136)) (.leaf (170)))) (.node (.node (.leaf (222)) (.leaf (77))) (.node (.leaf (26)) (.leaf (18)))))) (.node (.node (.node (.node (.leaf (123)) (.leaf (139))) (.node (.leaf (47)) (.leaf (42)))) (.node (.node (.leaf (184)) (.leaf (82))) (.node (.leaf (217)) (.leaf (9))))) (.node (.node (.node (.leaf (200)) (.leaf (89))) (.node (.leaf (117)) (.leaf (228)))) (.node (.node (.leaf (95)) (.leaf (65))) (.node (.leaf (34)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (105)) (.leaf (72))) (.node (.leaf (92)) (.leaf (154)))) (.node (.node (.leaf (150)) (.leaf (3))) (.node (.leaf (114)) (.leaf (235))))) (.node (.node (.node (.leaf (138)) (.leaf (64))) (.node (.leaf (29)) (.leaf (21)))) (.node (.node (.leaf (0)) (.leaf (175))) (.node (.leaf (230)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (196)) (.leaf (56))) (.node (.leaf (140)) (.leaf (137)))) (.node (.node (.leaf (182)) (.leaf (144))) (.node (.leaf (225)) (.leaf (13))))) (.node (.node (.node (.leaf (187)) (.leaf (74))) (.node (.leaf (161)) (.leaf (163)))) (.node (.node (.leaf (104)) (.leaf (131))) (.node (.leaf (151)) (.leaf (0))))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf (111)) (.leaf (239))) (.node (.leaf (81)) (.leaf (122)))) (.node (.node (.leaf (90)) (.leaf (143))) (.node (.leaf (221)) (.leaf (22))))) (.node (.node (.node (.leaf (209)) (.leaf (10))) (.node (.leaf (66)) (.leaf (12)))) (.node (.node (.leaf (177)) (.leaf (181))) (.node (.leaf (46)) (.leaf (101)))))) (.node (.node (.node (.node (.leaf (60)) (.leaf (201))) (.node (.leaf (2)) (.leaf (199)))) (.node (.node (.leaf (214)) (.leaf (33))) (.node (.leaf (70)) (.leaf (178))))) (.node (.node (.node (.leaf (205)) (.leaf (109))) (.node (.leaf (20)) (.leaf (48)))) (.node (.node (.leaf (119)) (.leaf (116))) (.node (.leaf (128)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (69)) (.leaf (84))) (.node (.leaf (93)) (.leaf (115)))) (.node (.node (.leaf (162)) (.leaf (106))) (.node (.leaf (226)) (.leaf (73))))) (.node (.node (.node (.leaf (153)) (.leaf (15))) (.node (.leaf (158)) (.leaf (212)))) (.node (.node (.leaf (218)) (.leaf (28))) (.node (.leaf (157)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (35)) (.leaf (240))) (.node (.leaf (173)) (.leaf (207)))) (.node (.node (.leaf (168)) (.leaf (141))) (.node (.leaf (216)) (.leaf (57))))) (.node (.node (.node (.leaf (188)) (.leaf (91))) (.node (.leaf (121)) (.leaf (190)))) (.node (.node (.leaf (179)) (.leaf (160))) (.node (.leaf (202)) (.leaf (0)))))))) (.node (.node (.node (.node (.node (.node (.leaf (186)) (.leaf (211))) (.node (.leaf (76)) (.leaf (152)))) (.node (.node (.leaf (231)) (.leaf (147))) (.node (.leaf (99)) (.leaf (19))))) (.node (.node (.node (.leaf (183)) (.leaf (4))) (.node (.leaf (63)) (.leaf (58)))) (.node (.node (.leaf (45)) (.leaf (132))) (.node (.leaf (171)) (.leaf (112)))))) (.node (.node (.node (.node (.leaf (195)) (.leaf (23))) (.node (.leaf (68)) (.leaf (86)))) (.node (.node (.leaf (180)) (.leaf (53))) (.node (.leaf (43)) (.leaf (224))))) (.node (.node (.node (.leaf (120)) (.leaf (38))) (.node (.leaf (79)) (.leaf (11)))) (.node (.node (.leaf (88)) (.leaf (103))) (.node (.leaf (210)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (242)) (.leaf (232))) (.node (.leaf (17)) (.leaf (44)))) (.node (.node (.leaf (50)) (.leaf (149))) (.node (.leaf (155)) (.leaf (126))))) (.node (.node (.node (.leaf (204)) (.leaf (193))) (.node (.leaf (174)) (.leaf (1)))) (.node (.node (.leaf (78)) (.leaf (94))) (.node (.leaf (7)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (185)) (.leaf (27))) (.node (.leaf (145)) (.leaf (125)))) (.node (.node (.leaf (41)) (.leaf (51))) (.node (.leaf (176)) (.leaf (233))))) (.node (.node (.node (.leaf (234)) (.leaf (96))) (.node (.leaf (130)) (.leaf (215)))) (.node (.node (.leaf (61)) (.leaf (40))) (.node (.leaf (124)) (.leaf (0)))))))))
theorem coreSpec_8_1_2_ok : checkCoreSpec coreSpec_8_1_2 = true := by decide

def coreSpec_8_2_0 : CoreSpec where
  h0 := 8
  r_eff := 2
  e := 0
  L_max := 83
  core := .node (.node (.node (.node (.node (.node (.node (.node (.leaf ((0, 12))) (.leaf ((-1, 80)))) (.node (.leaf ((-1, 1))) (.leaf ((0, -30))))) (.node (.node (.leaf ((-1, 67))) (.leaf ((-1, 40)))) (.node (.leaf ((-1, 10))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((1, -54))) (.leaf ((-1, 25)))) (.node (.leaf ((-1, 27))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 73))) (.leaf ((1, -62)))) (.node (.leaf ((1, -79))) (.leaf ((0, 0))))))) (.node (.node (.node (.node (.leaf ((-1, 59))) (.leaf ((1, -28)))) (.node (.leaf ((1, -24))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 42))) (.leaf ((0, -22)))) (.node (.leaf ((1, -8))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((0, 17))) (.leaf ((-1, 45)))) (.node (.leaf ((1, -5))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -74))) (.leaf ((-1, 63)))) (.node (.leaf ((0, -5))) (.leaf ((0, 0)))))))) (.node (.node (.node (.node (.node (.leaf ((-1, 56))) (.leaf ((-1, 30)))) (.node (.leaf ((1, -21))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 35))) (.leaf ((1, -51)))) (.node (.leaf ((-1, 50))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((-1, 71))) (.leaf ((1, -2)))) (.node (.leaf ((-1, 46))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -6))) (.leaf ((0, -21)))) (.node (.leaf ((-1, 36))) (.leaf ((0, 0))))))) (.node (.node (.node (.node (.leaf ((0, -15))) (.leaf ((0, 31)))) (.node (.leaf ((1, -13))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -57))) (.leaf ((-1, 23)))) (.node (.leaf ((1, -34))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((-1, 32))) (.leaf ((-1, 53)))) (.node (.leaf ((1, -16))) (.leaf ((0, 0))))) (.node (.node (.leaf ((0, 14))) (.leaf ((0, -7)))) (.node (.leaf ((1, -64))) (.leaf ((0, 0))))))))) (.node (.node (.node (.node (.node (.node (.leaf ((-1, 54))) (.leaf ((1, -41)))) (.node (.leaf ((1, -27))) (.leaf ((1, -18))))) (.node (.node (.leaf ((1, -73))) (.leaf ((0, -13)))) (.node (.leaf ((1, -47))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((1, -56))) (.leaf ((1, -14)))) (.node (.leaf ((-1, 21))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -35))) (.leaf ((-1, 81)))) (.node (.leaf ((1, -70))) (.leaf ((0, 0))))))) (.node (.node (.node (.node (.leaf ((0, -17))) (.leaf ((0, 19)))) (.node (.leaf ((-1, 9))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, 0))) (.leaf ((-1, 48)))) (.node (.leaf ((-1, 16))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((0, 15))) (.leaf ((0, 23)))) (.node (.leaf ((0, -11))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -78))) (.leaf ((0, 8)))) (.node (.leaf ((-1, 44))) (.leaf ((0, 0)))))))) (.node (.node (.node (.node (.node (.leaf ((1, -71))) (.leaf ((-1, 7)))) (.node (.leaf ((-1, 65))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 6))) (.leaf ((-1, 39)))) (.node (.leaf ((1, -38))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((1, -59))) (.leaf ((0, -16)))) (.node (.leaf ((-1, 72))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -42))) (.leaf ((0, -25)))) (.node (.leaf ((-1, 3))) (.leaf ((0, 0))))))) (.node (.node (.node (.node (.leaf ((-1, 58))) (.leaf ((1, -69)))) (.node (.leaf ((1, -1))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -67))) (.leaf ((1, -33)))) (.node (.leaf ((1, -10))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((1, -68))) (.leaf ((1, -31)))) (.node (.leaf ((-1, 34))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 13))) (.leaf ((-1, 75)))) (.node (.leaf ((0, -20))) (.leaf ((0, 0)))))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf ((1, -58))) (.leaf ((1, -80)))) (.node (.leaf ((-1, 37))) (.leaf ((-1, 2))))) (.node (.node (.leaf ((-1, 61))) (.leaf ((1, -40)))) (.node (.leaf ((0, -6))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((-1, 66))) (.leaf ((1, -25)))) (.node (.leaf ((1, -11))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 60))) (.leaf ((0, -19)))) (.node (.leaf ((-1, 79))) (.leaf ((0, 0))))))) (.node (.node (.node (.node (.leaf ((0, 18))) (.leaf ((-1, 62)))) (.node (.leaf ((-1, 24))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -19))) (.leaf ((0, 22)))) (.node (.leaf ((0, 11))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((0, 28))) (.leaf ((0, 30)))) (.node (.leaf ((-1, 5))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 74))) (.leaf ((1, -63)))) (.node (.leaf ((1, -39))) (.leaf ((0, 0)))))))) (.node (.node (.node (.node (.node (.leaf ((1, -12))) (.leaf ((1, -30)))) (.node (.leaf ((0, 10))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -26))) (.leaf ((0, 5)))) (.node (.leaf ((1, -50))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((1, -77))) (.leaf ((-1, 18)))) (.node (.leaf ((1, -46))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 22))) (.leaf ((-1, 28)))) (.node (.leaf ((1, -36))) (.leaf ((0, 0))))))) (.node (.node (.node (.node (.leaf ((0, -9))) (.leaf ((0, -31)))) (.node (.leaf ((-1, 29))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 68))) (.leaf ((1, -23)))) (.node (.leaf ((-1, 4))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((1, -32))) (.leaf ((1, -53)))) (.node (.leaf ((1, -15))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -9))) (.leaf ((0, 7)))) (.node (.leaf ((-1, 51))) (.leaf ((0, 0))))))))) (.node (.node (.node (.node (.node (.node (.leaf ((1, -66))) (.leaf ((-1, 41)))) (.node (.leaf ((-1, 11))) (.leaf ((0, 16))))) (.node (.node (.leaf ((1, -60))) (.leaf ((-1, 64)))) (.node (.leaf ((-1, 47))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((-1, 12))) (.leaf ((-1, 14)))) (.node (.leaf ((0, -10))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 26))) (.leaf ((1, -7)))) (.node (.leaf ((-1, 70))) (.leaf ((0, 0))))))) (.node (.node (.node (.node (.leaf ((0, -28))) (.leaf ((1, -81)))) (.node (.leaf ((0, -14))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 0))) (.leaf ((1, -48)))) (.node (.leaf ((-1, 15))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((0, 9))) (.leaf ((0, -23)))) (.node (.leaf ((-1, 8))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 78))) (.leaf ((0, -8)))) (.node (.leaf ((0, 13))) (.leaf ((0, 0)))))))) (.node (.node (.node (.node (.node (.leaf ((-1, 77))) (.leaf ((0, 21)))) (.node (.leaf ((1, -65))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -22))) (.leaf ((1, -44)))) (.node (.leaf ((-1, 38))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((0, -18))) (.leaf ((1, -75)))) (.node (.leaf ((1, -72))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 19))) (.leaf ((0, 25)))) (.node (.leaf ((1, -3))) (.leaf ((0, 0))))))) (.node (.node (.node (.node (.leaf ((0, -12))) (.leaf ((-1, 69)))) (.node (.leaf ((1, -37))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -61))) (.leaf ((-1, 33)))) (.node (.leaf ((0, 6))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((-1, 57))) (.leaf ((-1, 31)))) (.node (.leaf ((1, -4))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -29))) (.leaf ((1, -45)))) (.node (.leaf ((0, 20))) (.leaf ((0, 0))))))))))
  extraB := .leaf ((0, 0))
  extraP := .node (.node (.node (.node (.leaf ((1, -82))) (.leaf ((0, 29)))) (.node (.leaf ((1, -55))) (.leaf ((0, 0))))) (.node (.node (.leaf ((0, 27))) (.leaf ((1, -20)))) (.node (.leaf ((1, -49))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((-1, 55))) (.leaf ((-1, 49)))) (.node (.leaf ((0, -27))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 82))) (.leaf ((0, -29)))) (.node (.leaf ((-1, 20))) (.leaf ((0, 0))))))
  extraQ := .node (.node (.node (.node (.leaf ((-1, 76))) (.leaf ((1, -17)))) (.node (.leaf ((0, -24))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -52))) (.leaf ((0, -26)))) (.node (.leaf ((-1, 43))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((1, -76))) (.leaf ((-1, 17)))) (.node (.leaf ((0, 24))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 52))) (.leaf ((0, 26)))) (.node (.leaf ((1, -43))) (.leaf ((0, 0))))))
  invSlot := .node (.node (.node (.node (.node (.node (.node (.node (.leaf (165)) (.leaf (56))) (.node (.leaf (110)) (.leaf (197)))) (.node (.node (.leaf (83)) (.leaf (172))) (.node (.leaf (54)) (.leaf (0))))) (.node (.node (.node (.leaf (135)) (.leaf (134))) (.node (.leaf (37)) (.leaf (20)))) (.node (.node (.leaf (218)) (.leaf (166))) (.node (.leaf (1)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (123)) (.leaf (196))) (.node (.leaf (194)) (.leaf (184)))) (.node (.node (.leaf (23)) (.leaf (159))) (.node (.leaf (101)) (.leaf (0))))) (.node (.node (.node (.leaf (204)) (.leaf (107))) (.node (.leaf (108)) (.leaf (113)))) (.node (.node (.leaf (148)) (.leaf (99))) (.node (.leaf (3)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (27)) (.leaf (58))) (.node (.leaf (146)) (.leaf (8)))) (.node (.node (.leaf (75)) (.leaf (80))) (.node (.leaf (85)) (.leaf (0))))) (.node (.node (.node (.leaf (183)) (.leaf (67))) (.node (.leaf (133)) (.leaf (190)))) (.node (.node (.leaf (192)) (.leaf (214))) (.node (.leaf (176)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (24)) (.leaf (118))) (.node (.leaf (39)) (.leaf (32)))) (.node (.node (.leaf (168)) (.leaf (36))) (.node (.leaf (16)) (.leaf (0))))) (.node (.node (.node (.leaf (97)) (.leaf (55))) (.node (.leaf (102)) (.leaf (0)))) (.node (.node (.leaf (52)) (.leaf (125))) (.node (.leaf (114)) (.leaf (0)))))))) (.node (.node (.node (.node (.node (.node (.leaf (189)) (.leaf (209))) (.node (.leaf (5)) (.leaf (31)))) (.node (.node (.leaf (15)) (.leaf (144))) (.node (.leaf (167)) (.leaf (0))))) (.node (.node (.node (.leaf (154)) (.leaf (74))) (.node (.leaf (136)) (.leaf (48)))) (.node (.node (.leaf (11)) (.leaf (131))) (.node (.leaf (35)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (26)) (.leaf (64))) (.node (.leaf (206)) (.leaf (70)))) (.node (.node (.leaf (126)) (.leaf (175))) (.node (.leaf (210)) (.leaf (0))))) (.node (.node (.node (.leaf (140)) (.leaf (217))) (.node (.leaf (117)) (.leaf (178)))) (.node (.node (.leaf (95)) (.leaf (205))) (.node (.leaf (30)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (105)) (.leaf (129))) (.node (.leaf (92)) (.leaf (33)))) (.node (.node (.leaf (150)) (.leaf (77))) (.node (.leaf (171)) (.leaf (0))))) (.node (.node (.node (.leaf (198)) (.leaf (62))) (.node (.leaf (29)) (.leaf (7)))) (.node (.node (.leaf (42)) (.leaf (152))) (.node (.leaf (124)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (138)) (.leaf (89))) (.node (.leaf (72)) (.leaf (143)))) (.node (.node (.leaf (212)) (.leaf (65))) (.node (.leaf (18)) (.leaf (0))))) (.node (.node (.node (.leaf (187)) (.leaf (82))) (.node (.leaf (161)) (.leaf (0)))) (.node (.node (.leaf (104)) (.leaf (156))) (.node (.leaf (87)) (.leaf (0))))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf (111)) (.leaf (151))) (.node (.leaf (81)) (.leaf (4)))) (.node (.node (.leaf (90)) (.leaf (73))) (.node (.leaf (215)) (.leaf (0))))) (.node (.node (.node (.leaf (169)) (.leaf (91))) (.node (.leaf (66)) (.leaf (86)))) (.node (.node (.leaf (201)) (.leaf (160))) (.node (.leaf (22)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (60)) (.leaf (43))) (.node (.leaf (41)) (.leaf (163)))) (.node (.node (.leaf (177)) (.leaf (28))) (.node (.leaf (164)) (.leaf (0))))) (.node (.node (.node (.leaf (153)) (.leaf (106))) (.node (.leaf (50)) (.leaf (128)))) (.node (.node (.leaf (119)) (.leaf (170))) (.node (.leaf (46)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (69)) (.leaf (112))) (.node (.leaf (93)) (.leaf (49)))) (.node (.node (.leaf (12)) (.leaf (181))) (.node (.leaf (98)) (.leaf (0))))) (.node (.node (.node (.leaf (219)) (.leaf (19))) (.node (.leaf (158)) (.leaf (208)))) (.node (.node (.leaf (141)) (.leaf (122))) (.node (.leaf (185)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (9)) (.leaf (109))) (.node (.leaf (173)) (.leaf (45)))) (.node (.node (.leaf (155)) (.leaf (116))) (.node (.leaf (200)) (.leaf (0))))) (.node (.node (.node (.leaf (188)) (.leaf (203))) (.node (.leaf (121)) (.leaf (0)))) (.node (.node (.leaf (179)) (.leaf (211))) (.node (.leaf (6)) (.leaf (0)))))))) (.node (.node (.node (.node (.node (.node (.leaf (186)) (.leaf (21))) (.node (.leaf (76)) (.leaf (14)))) (.node (.node (.leaf (162)) (.leaf (51))) (.node (.leaf (191)) (.leaf (0))))) (.node (.node (.node (.leaf (213)) (.leaf (96))) (.node (.leaf (63)) (.leaf (57)))) (.node (.node (.leaf (207)) (.leaf (40))) (.node (.leaf (47)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (195)) (.leaf (193))) (.node (.leaf (68)) (.leaf (17)))) (.node (.node (.leaf (180)) (.leaf (94))) (.node (.leaf (157)) (.leaf (0))))) (.node (.node (.node (.leaf (120)) (.leaf (149))) (.node (.leaf (79)) (.leaf (199)))) (.node (.node (.leaf (88)) (.leaf (100))) (.node (.leaf (142)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (0)) (.leaf (139))) (.node (.leaf (216)) (.leaf (137)))) (.node (.node (.leaf (10)) (.leaf (132))) (.node (.leaf (202)) (.leaf (0))))) (.node (.node (.node (.leaf (25)) (.leaf (147))) (.node (.leaf (174)) (.leaf (59)))) (.node (.node (.leaf (78)) (.leaf (84))) (.node (.leaf (71)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (127)) (.leaf (38))) (.node (.leaf (145)) (.leaf (115)))) (.node (.node (.leaf (182)) (.leaf (103))) (.node (.leaf (44)) (.leaf (0))))) (.node (.node (.node (.leaf (13)) (.leaf (53))) (.node (.leaf (130)) (.leaf (0)))) (.node (.node (.leaf (61)) (.leaf (2))) (.node (.leaf (34)) (.leaf (0)))))))))
theorem coreSpec_8_2_0_ok : checkCoreSpec coreSpec_8_2_0 = true := by decide

def coreSpec_8_2_1 : CoreSpec where
  h0 := 8
  r_eff := 2
  e := 1
  L_max := 92
  core := .node (.node (.node (.node (.node (.node (.node (.node (.leaf ((1, -79))) (.leaf ((-1, 61)))) (.node (.leaf ((-1, 1))) (.leaf ((0, -19))))) (.node (.node (.leaf ((0, 18))) (.leaf ((-1, 40)))) (.node (.leaf ((-1, 10))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((1, -82))) (.leaf ((-1, 25)))) (.node (.leaf ((-1, 27))) (.leaf ((0, 0))))) (.node (.node (.leaf ((0, 23))) (.leaf ((1, -50)))) (.node (.leaf ((1, -46))) (.leaf ((0, 0))))))) (.node (.node (.node (.node (.leaf ((1, -73))) (.leaf ((1, -28)))) (.node (.leaf ((-1, 24))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 42))) (.leaf ((0, -9)))) (.node (.leaf ((1, -8))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((-1, 12))) (.leaf ((-1, 53)))) (.node (.leaf ((1, -5))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 84))) (.leaf ((1, -64)))) (.node (.leaf ((0, -5))) (.leaf ((0, 0)))))))) (.node (.node (.node (.node (.node (.leaf ((1, -47))) (.leaf ((-1, 30)))) (.node (.leaf ((1, -21))) (.leaf ((0, 0))))) (.node (.node (.leaf ((0, 15))) (.leaf ((1, -59)))) (.node (.leaf ((1, -60))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((-1, 77))) (.leaf ((1, -2)))) (.node (.leaf ((-1, 19))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -6))) (.leaf ((0, -21)))) (.node (.leaf ((-1, 36))) (.leaf ((0, 0))))))) (.node (.node (.node (.node (.leaf ((-1, 65))) (.leaf ((-1, 91)))) (.node (.leaf ((1, -13))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -68))) (.leaf ((-1, 23)))) (.node (.leaf ((1, -34))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((1, -58))) (.leaf ((-1, 89)))) (.node (.leaf ((1, -16))) (.leaf ((0, 0))))) (.node (.node (.leaf ((0, 14))) (.leaf ((0, -7)))) (.node (.leaf ((1, -81))) (.leaf ((0, 0))))))))) (.node (.node (.node (.node (.node (.node (.leaf ((-1, 82))) (.leaf ((1, -41)))) (.node (.leaf ((1, -27))) (.leaf ((1, -18))))) (.node (.node (.leaf ((0, -23))) (.leaf ((0, -22)))) (.node (.leaf ((1, -52))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((-1, 47))) (.leaf ((1, -14)))) (.node (.leaf ((-1, 21))) (.leaf ((0, 0))))) (.node (.node (.leaf ((0, -15))) (.leaf ((-1, 78)))) (.node (.leaf ((1, -85))) (.leaf ((0, 0))))))) (.node (.node (.node (.node (.leaf ((1, -12))) (.leaf ((0, 28)))) (.node (.leaf ((-1, 9))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 66))) (.leaf ((-1, 71)))) (.node (.leaf ((-1, 16))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((1, -65))) (.leaf ((-1, 75)))) (.node (.leaf ((0, -11))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 69))) (.leaf ((0, 8)))) (.node (.leaf ((-1, 44))) (.leaf ((0, 0)))))))) (.node (.node (.node (.node (.node (.leaf ((1, -77))) (.leaf ((-1, 7)))) (.node (.leaf ((1, -90))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 6))) (.leaf ((-1, 39)))) (.node (.leaf ((1, -38))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((-1, 73))) (.leaf ((0, -16)))) (.node (.leaf ((-1, 67))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -42))) (.leaf ((0, -24)))) (.node (.leaf ((-1, 3))) (.leaf ((0, 0))))))) (.node (.node (.node (.node (.leaf ((1, -20))) (.leaf ((1, -17)))) (.node (.leaf ((1, -1))) (.leaf ((0, 0))))) (.node (.node (.leaf ((0, -18))) (.leaf ((1, -33)))) (.node (.leaf ((1, -10))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((1, -87))) (.leaf ((1, -31)))) (.node (.leaf ((-1, 34))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 13))) (.leaf ((-1, 72)))) (.node (.leaf ((-1, 43))) (.leaf ((0, 0)))))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf ((-1, 20))) (.leaf ((1, -61)))) (.node (.leaf ((-1, 37))) (.leaf ((-1, 2))))) (.node (.node (.leaf ((0, 12))) (.leaf ((1, -40)))) (.node (.leaf ((0, -6))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((1, -86))) (.leaf ((1, -25)))) (.node (.leaf ((1, -11))) (.leaf ((0, 0))))) (.node (.node (.leaf ((0, -27))) (.leaf ((0, -28)))) (.node (.leaf ((-1, 46))) (.leaf ((0, 0))))))) (.node (.node (.node (.node (.leaf ((-1, 62))) (.leaf ((-1, 50)))) (.node (.leaf ((1, -24))) (.leaf ((0, 0))))) (.node (.node (.leaf ((0, -30))) (.leaf ((0, 9)))) (.node (.leaf ((0, 11))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((1, -83))) (.leaf ((0, 19)))) (.node (.leaf ((-1, 5))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -84))) (.leaf ((-1, 64)))) (.node (.leaf ((1, -39))) (.leaf ((0, 0)))))))) (.node (.node (.node (.node (.node (.leaf ((1, -56))) (.leaf ((1, -30)))) (.node (.leaf ((0, 10))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -26))) (.leaf ((0, 5)))) (.node (.leaf ((-1, 60))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((-1, 54))) (.leaf ((-1, 18)))) (.node (.leaf ((1, -19))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 22))) (.leaf ((-1, 28)))) (.node (.leaf ((1, -36))) (.leaf ((0, 0))))))) (.node (.node (.node (.node (.leaf ((-1, 0))) (.leaf ((1, -91)))) (.node (.leaf ((-1, 29))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 87))) (.leaf ((1, -23)))) (.node (.leaf ((-1, 4))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((-1, 58))) (.leaf ((1, -89)))) (.node (.leaf ((1, -15))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -9))) (.leaf ((0, 7)))) (.node (.leaf ((-1, 59))) (.leaf ((0, 0))))))))) (.node (.node (.node (.node (.node (.node (.leaf ((-1, 86))) (.leaf ((-1, 41)))) (.node (.leaf ((-1, 11))) (.leaf ((0, 16))))) (.node (.node (.leaf ((0, 27))) (.leaf ((-1, 81)))) (.node (.leaf ((-1, 52))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((-1, 56))) (.leaf ((-1, 14)))) (.node (.leaf ((0, -10))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 26))) (.leaf ((1, -7)))) (.node (.leaf ((-1, 85))) (.leaf ((0, 0))))))) (.node (.node (.node (.node (.leaf ((-1, 83))) (.leaf ((1, -78)))) (.node (.leaf ((0, -14))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -66))) (.leaf ((1, -71)))) (.node (.leaf ((-1, 15))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((1, 0))) (.leaf ((1, -75)))) (.node (.leaf ((-1, 8))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -69))) (.leaf ((0, -8)))) (.node (.leaf ((0, 22))) (.leaf ((0, 0)))))))) (.node (.node (.node (.node (.node (.leaf ((1, -54))) (.leaf ((0, 21)))) (.node (.leaf ((-1, 90))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -22))) (.leaf ((1, -44)))) (.node (.leaf ((-1, 38))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((1, -62))) (.leaf ((1, -72)))) (.node (.leaf ((1, -67))) (.leaf ((0, 0))))) (.node (.node (.leaf ((0, 30))) (.leaf ((0, 24)))) (.node (.leaf ((1, -3))) (.leaf ((0, 0))))))) (.node (.node (.node (.node (.leaf ((-1, 79))) (.leaf ((-1, 17)))) (.node (.leaf ((1, -37))) (.leaf ((0, 0))))) (.node (.node (.leaf ((0, -12))) (.leaf ((-1, 33)))) (.node (.leaf ((0, 6))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((-1, 68))) (.leaf ((-1, 31)))) (.node (.leaf ((1, -4))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -29))) (.leaf ((1, -53)))) (.node (.leaf ((1, -43))) (.leaf ((0, 0))))))))))
  extraB := .node (.node (.node (.node (.leaf ((0, 25))) (.leaf ((0, 31)))) (.node (.leaf ((0, 13))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 45))) (.leaf ((0, 0)))) (.node (.leaf ((1, -88))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((1, -70))) (.leaf ((0, 0)))) (.node (.leaf ((1, -76))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 63))) (.leaf ((0, 0)))) (.node (.leaf ((-1, 57))) (.leaf ((0, 0))))))
  extraP := .node (.node (.node (.node (.leaf ((1, -55))) (.leaf ((0, 29)))) (.node (.leaf ((1, -35))) (.leaf ((0, 0))))) (.node (.node (.leaf ((0, 20))) (.leaf ((1, -51)))) (.node (.leaf ((1, -80))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((-1, 35))) (.leaf ((-1, 80)))) (.node (.leaf ((0, -20))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 55))) (.leaf ((0, -29)))) (.node (.leaf ((-1, 51))) (.leaf ((0, 0))))))
  extraQ := .node (.node (.node (.node (.leaf ((-1, 49))) (.leaf ((1, -48)))) (.node (.leaf ((0, -17))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -32))) (.leaf ((0, -26)))) (.node (.leaf ((-1, 74))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((1, -49))) (.leaf ((-1, 48)))) (.node (.leaf ((0, 17))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 32))) (.leaf ((0, 26)))) (.node (.leaf ((1, -74))) (.leaf ((0, 0))))))
  invSlot := .node (.node (.node (.node (.node (.node (.node (.node (.leaf (165)) (.leaf (233))) (.node (.leaf (110)) (.leaf (113)))) (.node (.node (.leaf (83)) (.leaf (147))) (.node (.leaf (54)) (.leaf (178))))) (.node (.node (.node (.leaf (135)) (.leaf (70))) (.node (.leaf (37)) (.leaf (9)))) (.node (.node (.leaf (236)) (.leaf (132))) (.node (.leaf (28)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (200)) (.leaf (16))) (.node (.leaf (194)) (.leaf (21)))) (.node (.node (.leaf (46)) (.leaf (53))) (.node (.leaf (176)) (.leaf (3))))) (.node (.node (.node (.leaf (222)) (.leaf (38))) (.node (.leaf (108)) (.leaf (206)))) (.node (.node (.leaf (148)) (.leaf (103))) (.node (.leaf (43)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (169)) (.leaf (139))) (.node (.leaf (146)) (.leaf (137)))) (.node (.node (.leaf (75)) (.leaf (149))) (.node (.leaf (112)) (.leaf (2))))) (.node (.node (.node (.leaf (196)) (.leaf (193))) (.node (.leaf (133)) (.leaf (42)))) (.node (.node (.leaf (41)) (.leaf (94))) (.node (.leaf (23)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (231)) (.leaf (17))) (.node (.leaf (39)) (.leaf (29)))) (.node (.node (.leaf (162)) (.leaf (51))) (.node (.leaf (7)) (.leaf (71))))) (.node (.node (.node (.leaf (97)) (.leaf (96))) (.node (.leaf (102)) (.leaf (232)))) (.node (.node (.leaf (52)) (.leaf (40))) (.node (.leaf (197)) (.leaf (0)))))))) (.node (.node (.node (.node (.node (.node (.leaf (189)) (.leaf (201))) (.node (.leaf (10)) (.leaf (235)))) (.node (.node (.leaf (47)) (.leaf (106))) (.node (.leaf (167)) (.leaf (223))))) (.node (.node (.node (.leaf (48)) (.leaf (13))) (.node (.leaf (136)) (.leaf (185)))) (.node (.node (.leaf (177)) (.leaf (229))) (.node (.leaf (100)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (36)) (.leaf (57))) (.node (.leaf (14)) (.leaf (19)))) (.node (.node (.leaf (219)) (.leaf (72))) (.node (.leaf (98)) (.leaf (211))))) (.node (.node (.node (.leaf (204)) (.leaf (91))) (.node (.leaf (117)) (.leaf (190)))) (.node (.node (.leaf (95)) (.leaf (160))) (.node (.leaf (44)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (105)) (.leaf (220))) (.node (.leaf (92)) (.leaf (99)))) (.node (.node (.leaf (150)) (.leaf (1))) (.node (.leaf (234)) (.leaf (56))))) (.node (.node (.node (.leaf (35)) (.leaf (109))) (.node (.leaf (228)) (.leaf (31)))) (.node (.node (.leaf (27)) (.leaf (116))) (.node (.leaf (184)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (153)) (.leaf (202))) (.node (.leaf (73)) (.leaf (101)))) (.node (.node (.leaf (182)) (.leaf (181))) (.node (.leaf (5)) (.leaf (0))))) (.node (.node (.node (.leaf (187)) (.leaf (24))) (.node (.leaf (161)) (.leaf (210)))) (.node (.node (.leaf (104)) (.leaf (122))) (.node (.leaf (151)) (.leaf (0))))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf (111)) (.leaf (155))) (.node (.leaf (81)) (.leaf (18)))) (.node (.node (.leaf (90)) (.leaf (107))) (.node (.leaf (127)) (.leaf (15))))) (.node (.node (.node (.leaf (123)) (.leaf (141))) (.node (.leaf (66)) (.leaf (199)))) (.node (.node (.leaf (49)) (.leaf (159))) (.node (.leaf (164)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (60)) (.leaf (25))) (.node (.leaf (85)) (.leaf (217)))) (.node (.node (.leaf (192)) (.leaf (172))) (.node (.leaf (224)) (.leaf (45))))) (.node (.node (.node (.leaf (55)) (.leaf (134))) (.node (.leaf (218)) (.leaf (170)))) (.node (.node (.leaf (119)) (.leaf (166))) (.node (.leaf (87)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (69)) (.leaf (0))) (.node (.leaf (93)) (.leaf (221)))) (.node (.node (.leaf (50)) (.leaf (84))) (.node (.leaf (4)) (.leaf (11))))) (.node (.node (.node (.leaf (237)) (.leaf (118))) (.node (.leaf (158)) (.leaf (86)))) (.node (.node (.leaf (213)) (.leaf (215))) (.node (.leaf (208)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (32)) (.leaf (30))) (.node (.leaf (173)) (.leaf (125)))) (.node (.node (.leaf (34)) (.leaf (80))) (.node (.leaf (214)) (.leaf (140))))) (.node (.node (.node (.leaf (188)) (.leaf (67))) (.node (.leaf (121)) (.leaf (154)))) (.node (.node (.leaf (179)) (.leaf (126))) (.node (.leaf (171)) (.leaf (0)))))))) (.node (.node (.node (.node (.node (.node (.leaf (186)) (.leaf (6))) (.node (.leaf (76)) (.leaf (226)))) (.node (.node (.leaf (209)) (.leaf (143))) (.node (.leaf (207)) (.leaf (163))))) (.node (.node (.node (.leaf (183)) (.leaf (64))) (.node (.leaf (63)) (.leaf (12)))) (.node (.node (.leaf (225)) (.leaf (175))) (.node (.leaf (129)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (195)) (.leaf (114))) (.node (.leaf (68)) (.leaf (203)))) (.node (.node (.leaf (180)) (.leaf (144))) (.node (.leaf (191)) (.leaf (156))))) (.node (.node (.node (.leaf (120)) (.leaf (74))) (.node (.leaf (79)) (.leaf (22)))) (.node (.node (.leaf (88)) (.leaf (131))) (.node (.leaf (59)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (33)) (.leaf (124))) (.node (.leaf (142)) (.leaf (152)))) (.node (.node (.leaf (230)) (.leaf (82))) (.node (.leaf (227)) (.leaf (115))))) (.node (.node (.node (.leaf (138)) (.leaf (89))) (.node (.leaf (174)) (.leaf (58)))) (.node (.node (.leaf (78)) (.leaf (65))) (.node (.leaf (26)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (216)) (.leaf (157))) (.node (.leaf (145)) (.leaf (128)))) (.node (.node (.leaf (205)) (.leaf (77))) (.node (.leaf (212)) (.leaf (0))))) (.node (.node (.node (.leaf (168)) (.leaf (62))) (.node (.leaf (130)) (.leaf (20)))) (.node (.node (.leaf (61)) (.leaf (198))) (.node (.leaf (8)) (.leaf (0)))))))))
theorem coreSpec_8_2_1_ok : checkCoreSpec coreSpec_8_2_1 = true := by decide

def coreSpec_8_2_2 : CoreSpec where
  h0 := 8
  r_eff := 2
  e := 2
  L_max := 101
  core := .node (.node (.node (.node (.node (.node (.node (.node (.leaf ((0, 29))) (.leaf ((-1, 92)))) (.node (.leaf ((-1, 1))) (.leaf ((0, -19))))) (.node (.node (.leaf ((-1, 51))) (.leaf ((-1, 40)))) (.node (.leaf ((-1, 10))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((-1, 60))) (.leaf ((-1, 25)))) (.node (.leaf ((-1, 27))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 17))) (.leaf ((1, -54)))) (.node (.leaf ((1, -35))) (.leaf ((0, 0))))))) (.node (.node (.node (.node (.leaf ((-1, 77))) (.leaf ((1, -28)))) (.node (.leaf ((-1, 72))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 42))) (.leaf ((-1, 32)))) (.node (.leaf ((1, -8))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((-1, 99))) (.leaf ((-1, 59)))) (.node (.leaf ((1, -5))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 24))) (.leaf ((-1, 43)))) (.node (.leaf ((0, -5))) (.leaf ((0, 0)))))))) (.node (.node (.node (.node (.node (.leaf ((-1, 58))) (.leaf ((-1, 30)))) (.node (.leaf ((1, -21))) (.leaf ((0, 0))))) (.node (.node (.leaf ((0, 13))) (.leaf ((1, -65)))) (.node (.leaf ((1, -88))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((-1, 93))) (.leaf ((1, -2)))) (.node (.leaf ((-1, 62))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -6))) (.leaf ((0, -21)))) (.node (.leaf ((-1, 36))) (.leaf ((0, 0))))))) (.node (.node (.node (.node (.leaf ((-1, 98))) (.leaf ((1, -52)))) (.node (.leaf ((1, -13))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -95))) (.leaf ((-1, 23)))) (.node (.leaf ((1, -34))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((1, -76))) (.leaf ((1, -85)))) (.node (.leaf ((1, -16))) (.leaf ((0, 0))))) (.node (.node (.leaf ((0, 14))) (.leaf ((0, -7)))) (.node (.leaf ((1, -89))) (.leaf ((0, 0))))))))) (.node (.node (.node (.node (.node (.node (.leaf ((1, -60))) (.leaf ((1, -41)))) (.node (.leaf ((1, -27))) (.leaf ((1, -18))))) (.node (.node (.leaf ((1, -17))) (.leaf ((0, -24)))) (.node (.leaf ((1, -12))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((1, -58))) (.leaf ((1, -14)))) (.node (.leaf ((-1, 21))) (.leaf ((0, 0))))) (.node (.node (.leaf ((0, -13))) (.leaf ((-1, 84)))) (.node (.leaf ((1, -64))) (.leaf ((0, 0))))))) (.node (.node (.node (.node (.leaf ((1, -99))) (.leaf ((0, 30)))) (.node (.leaf ((-1, 9))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 80))) (.leaf ((-1, 90)))) (.node (.leaf ((-1, 16))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((1, -98))) (.leaf ((1, -91)))) (.node (.leaf ((0, -11))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 96))) (.leaf ((0, 8)))) (.node (.leaf ((-1, 44))) (.leaf ((0, 0)))))))) (.node (.node (.node (.node (.node (.leaf ((1, -93))) (.leaf ((-1, 7)))) (.node (.leaf ((1, -47))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 6))) (.leaf ((-1, 39)))) (.node (.leaf ((1, -38))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((1, -77))) (.leaf ((0, -16)))) (.node (.leaf ((1, -94))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -42))) (.leaf ((0, -15)))) (.node (.leaf ((-1, 3))) (.leaf ((0, 0))))))) (.node (.node (.node (.node (.leaf ((-1, 19))) (.leaf ((-1, 100)))) (.node (.leaf ((1, -1))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -51))) (.leaf ((1, -33)))) (.node (.leaf ((1, -10))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((1, -67))) (.leaf ((1, -31)))) (.node (.leaf ((-1, 34))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 13))) (.leaf ((-1, 78)))) (.node (.leaf ((-1, 82))) (.leaf ((0, 0)))))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf ((1, -19))) (.leaf ((1, -92)))) (.node (.leaf ((-1, 37))) (.leaf ((-1, 2))))) (.node (.node (.leaf ((1, -87))) (.leaf ((1, -40)))) (.node (.leaf ((0, -6))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((1, -57))) (.leaf ((1, -25)))) (.node (.leaf ((1, -11))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, 0))) (.leaf ((0, -30)))) (.node (.leaf ((-1, 35))) (.leaf ((0, 0))))))) (.node (.node (.node (.node (.leaf ((1, -56))) (.leaf ((-1, 54)))) (.node (.leaf ((1, -72))) (.leaf ((0, 0))))) (.node (.node (.leaf ((0, 12))) (.leaf ((1, -32)))) (.node (.leaf ((0, 11))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((1, -20))) (.leaf ((0, 19)))) (.node (.leaf ((-1, 5))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -24))) (.leaf ((1, -43)))) (.node (.leaf ((1, -39))) (.leaf ((0, 0)))))))) (.node (.node (.node (.node (.node (.leaf ((-1, 61))) (.leaf ((1, -30)))) (.node (.leaf ((0, 10))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -26))) (.leaf ((0, 5)))) (.node (.leaf ((-1, 88))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((-1, 50))) (.leaf ((-1, 18)))) (.node (.leaf ((1, -62))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 22))) (.leaf ((-1, 28)))) (.node (.leaf ((1, -36))) (.leaf ((0, 0))))))) (.node (.node (.node (.node (.leaf ((0, -23))) (.leaf ((-1, 52)))) (.node (.leaf ((-1, 29))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 67))) (.leaf ((1, -23)))) (.node (.leaf ((-1, 4))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((-1, 76))) (.leaf ((-1, 85)))) (.node (.leaf ((1, -15))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -9))) (.leaf ((0, 7)))) (.node (.leaf ((-1, 65))) (.leaf ((0, 0))))))))) (.node (.node (.node (.node (.node (.node (.leaf ((-1, 57))) (.leaf ((-1, 41)))) (.node (.leaf ((-1, 11))) (.leaf ((0, 16))))) (.node (.node (.leaf ((-1, 0))) (.leaf ((-1, 89)))) (.node (.leaf ((-1, 12))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((1, -61))) (.leaf ((-1, 14)))) (.node (.leaf ((0, -10))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 26))) (.leaf ((1, -7)))) (.node (.leaf ((-1, 64))) (.leaf ((0, 0))))))) (.node (.node (.node (.node (.leaf ((-1, 20))) (.leaf ((1, -84)))) (.node (.leaf ((0, -14))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -80))) (.leaf ((1, -90)))) (.node (.leaf ((-1, 15))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((0, 23))) (.leaf ((-1, 91)))) (.node (.leaf ((-1, 8))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -96))) (.leaf ((0, -8)))) (.node (.leaf ((0, 24))) (.leaf ((0, 0)))))))) (.node (.node (.node (.node (.node (.leaf ((1, -50))) (.leaf ((0, 21)))) (.node (.leaf ((-1, 47))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -22))) (.leaf ((1, -44)))) (.node (.leaf ((-1, 38))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((-1, 56))) (.leaf ((1, -78)))) (.node (.leaf ((-1, 94))) (.leaf ((0, 0))))) (.node (.node (.leaf ((0, -12))) (.leaf ((0, 15)))) (.node (.leaf ((1, -3))) (.leaf ((0, 0))))))) (.node (.node (.node (.node (.leaf ((0, -29))) (.leaf ((1, -100)))) (.node (.leaf ((1, -37))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 87))) (.leaf ((-1, 33)))) (.node (.leaf ((0, 6))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((-1, 95))) (.leaf ((-1, 31)))) (.node (.leaf ((1, -4))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -29))) (.leaf ((1, -59)))) (.node (.leaf ((1, -82))) (.leaf ((0, 0))))))))))
  extraB := .node (.node (.node (.node (.node (.leaf ((0, 27))) (.leaf ((-1, 53)))) (.node (.leaf ((0, 31))) (.leaf ((0, 0))))) (.node (.node (.leaf ((0, 9))) (.leaf ((0, 0)))) (.node (.leaf ((-1, 45))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((-1, 48))) (.leaf ((0, 0)))) (.node (.leaf ((1, -81))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -97))) (.leaf ((0, 0)))) (.node (.leaf ((1, -73))) (.leaf ((0, 0))))))) (.node (.node (.node (.node (.leaf ((1, -75))) (.leaf ((0, 18)))) (.node (.leaf ((0, 26))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -79))) (.leaf ((0, 0)))) (.node (.leaf ((0, 28))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((-1, 70))) (.leaf ((0, 0)))) (.node (.leaf ((-1, 55))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 66))) (.leaf ((0, 0)))) (.node (.leaf ((1, -71))) (.leaf ((0, 0)))))))
  extraP := .node (.node (.node (.node (.leaf ((1, -69))) (.leaf ((0, 25)))) (.node (.leaf ((1, -86))) (.leaf ((0, 0))))) (.node (.node (.leaf ((0, -17))) (.leaf ((1, -49)))) (.node (.leaf ((1, -74))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((-1, 86))) (.leaf ((-1, 74)))) (.node (.leaf ((0, 17))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 69))) (.leaf ((0, -25)))) (.node (.leaf ((-1, 49))) (.leaf ((0, 0))))))
  extraQ := .node (.node (.node (.node (.leaf ((-1, 63))) (.leaf ((1, -46)))) (.node (.leaf ((0, 20))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -83))) (.leaf ((0, -22)))) (.node (.leaf ((-1, 68))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((1, -63))) (.leaf ((-1, 46)))) (.node (.leaf ((0, -20))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 83))) (.leaf ((0, 22)))) (.node (.leaf ((1, -68))) (.leaf ((0, 0))))))
  invSlot := .node (.node (.node (.node (.node (.node (.node (.node (.leaf (165)) (.leaf (238))) (.node (.leaf (110)) (.leaf (65)))) (.node (.node (.leaf (83)) (.leaf (89))) (.node (.leaf (54)) (.leaf (235))))) (.node (.node (.node (.leaf (135)) (.leaf (171))) (.node (.leaf (37)) (.leaf (212)))) (.node (.node (.leaf (223)) (.leaf (82))) (.node (.leaf (18)) (.leaf (157)))))) (.node (.node (.node (.node (.leaf (36)) (.leaf (127))) (.node (.leaf (194)) (.leaf (208)))) (.node (.node (.leaf (231)) (.leaf (62))) (.node (.leaf (7)) (.leaf (8))))) (.node (.node (.node (.leaf (0)) (.leaf (26))) (.node (.leaf (108)) (.leaf (5)))) (.node (.node (.leaf (148)) (.leaf (77))) (.node (.leaf (221)) (.leaf (20))))))) (.node (.node (.node (.node (.node (.leaf (200)) (.leaf (151))) (.node (.leaf (146)) (.leaf (131)))) (.node (.node (.leaf (75)) (.leaf (74))) (.node (.leaf (252)) (.leaf (228))))) (.node (.node (.node (.leaf (240)) (.leaf (86))) (.node (.leaf (133)) (.leaf (3)))) (.node (.node (.leaf (177)) (.leaf (144))) (.node (.leaf (85)) (.leaf (163)))))) (.node (.node (.node (.node (.leaf (237)) (.leaf (236))) (.node (.leaf (39)) (.leaf (239)))) (.node (.node (.leaf (254)) (.leaf (48))) (.node (.leaf (176)) (.leaf (224))))) (.node (.node (.node (.leaf (97)) (.leaf (64))) (.node (.leaf (102)) (.leaf (125)))) (.node (.node (.leaf (52)) (.leaf (175))) (.node (.leaf (217)) (.leaf (220)))))))) (.node (.node (.node (.node (.node (.node (.leaf (189)) (.leaf (28))) (.node (.leaf (98)) (.leaf (166)))) (.node (.node (.leaf (55)) (.leaf (134))) (.node (.leaf (167)) (.leaf (229))))) (.node (.node (.node (.leaf (27)) (.leaf (129))) (.node (.leaf (136)) (.leaf (207)))) (.node (.node (.leaf (227)) (.leaf (172))) (.node (.leaf (2)) (.leaf (47)))))) (.node (.node (.node (.node (.leaf (183)) (.leaf (139))) (.node (.leaf (25)) (.leaf (71)))) (.node (.node (.leaf (249)) (.leaf (107))) (.node (.leaf (140)) (.leaf (219))))) (.node (.node (.node (.leaf (204)) (.leaf (143))) (.node (.leaf (117)) (.leaf (244)))) (.node (.node (.leaf (95)) (.leaf (159))) (.node (.leaf (251)) (.leaf (31))))))) (.node (.node (.node (.node (.node (.leaf (105)) (.leaf (43))) (.node (.leaf (92)) (.leaf (184)))) (.node (.node (.leaf (150)) (.leaf (67))) (.node (.leaf (216)) (.leaf (215))))) (.node (.node (.node (.leaf (196)) (.leaf (59))) (.node (.leaf (169)) (.leaf (152)))) (.node (.node (.leaf (49)) (.leaf (80))) (.node (.leaf (114)) (.leaf (155)))))) (.node (.node (.node (.node (.leaf (153)) (.leaf (100))) (.node (.leaf (57)) (.leaf (32)))) (.node (.node (.leaf (162)) (.leaf (14))) (.node (.leaf (9)) (.leaf (247))))) (.node (.node (.node (.leaf (187)) (.leaf (118))) (.node (.leaf (161)) (.leaf (45)))) (.node (.node (.leaf (104)) (.leaf (113))) (.node (.leaf (73)) (.leaf (24))))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf (111)) (.leaf (197))) (.node (.leaf (81)) (.leaf (103)))) (.node (.node (.leaf (90)) (.leaf (38))) (.node (.leaf (185)) (.leaf (199))))) (.node (.node (.node (.leaf (255)) (.leaf (154))) (.node (.leaf (66)) (.leaf (137)))) (.node (.node (.leaf (214)) (.leaf (53))) (.node (.leaf (191)) (.leaf (233)))))) (.node (.node (.node (.node (.leaf (60)) (.leaf (246))) (.node (.leaf (1)) (.leaf (253)))) (.node (.node (.leaf (192)) (.leaf (147))) (.node (.leaf (46)) (.leaf (190))))) (.node (.node (.node (.leaf (138)) (.leaf (10))) (.node (.leaf (112)) (.leaf (84)))) (.node (.node (.leaf (119)) (.leaf (132))) (.node (.leaf (30)) (.leaf (87))))))) (.node (.node (.node (.node (.node (.leaf (69)) (.leaf (201))) (.node (.leaf (93)) (.leaf (40)))) (.node (.node (.leaf (182)) (.leaf (96))) (.node (.leaf (70)) (.leaf (241))))) (.node (.node (.node (.leaf (205)) (.leaf (44))) (.node (.leaf (158)) (.leaf (4)))) (.node (.node (.leaf (222)) (.leaf (51))) (.node (.leaf (245)) (.leaf (170)))))) (.node (.node (.node (.node (.leaf (213)) (.leaf (33))) (.node (.leaf (173)) (.leaf (21)))) (.node (.node (.leaf (13)) (.leaf (149))) (.node (.leaf (225)) (.leaf (126))))) (.node (.node (.node (.leaf (188)) (.leaf (193))) (.node (.leaf (121)) (.leaf (203)))) (.node (.node (.leaf (179)) (.leaf (94))) (.node (.leaf (211)) (.leaf (12)))))))) (.node (.node (.node (.node (.node (.node (.leaf (186)) (.leaf (22))) (.node (.leaf (76)) (.leaf (160)))) (.node (.node (.leaf (50)) (.leaf (91))) (.node (.leaf (226)) (.leaf (72))))) (.node (.node (.node (.leaf (123)) (.leaf (6))) (.node (.leaf (63)) (.leaf (23)))) (.node (.node (.leaf (15)) (.leaf (56))) (.node (.leaf (19)) (.leaf (101)))))) (.node (.node (.node (.node (.leaf (195)) (.leaf (156))) (.node (.leaf (68)) (.leaf (198)))) (.node (.node (.leaf (180)) (.leaf (106))) (.node (.leaf (230)) (.leaf (42))))) (.node (.node (.node (.leaf (120)) (.leaf (35))) (.node (.leaf (79)) (.leaf (115)))) (.node (.node (.leaf (88)) (.leaf (168))) (.node (.leaf (232)) (.leaf (58))))))) (.node (.node (.node (.node (.node (.leaf (41)) (.leaf (206))) (.node (.leaf (34)) (.leaf (122)))) (.node (.node (.leaf (234)) (.leaf (99))) (.node (.leaf (242)) (.leaf (29))))) (.node (.node (.node (.leaf (209)) (.leaf (202))) (.node (.leaf (174)) (.leaf (16)))) (.node (.node (.leaf (78)) (.leaf (181))) (.node (.leaf (164)) (.leaf (128)))))) (.node (.node (.node (.node (.leaf (248)) (.leaf (124))) (.node (.leaf (145)) (.leaf (141)))) (.node (.node (.leaf (243)) (.leaf (11))) (.node (.leaf (17)) (.leaf (178))))) (.node (.node (.node (.leaf (218)) (.leaf (109))) (.node (.leaf (130)) (.leaf (250)))) (.node (.node (.leaf (61)) (.leaf (116))) (.node (.leaf (210)) (.leaf (142)))))))))
theorem coreSpec_8_2_2_ok : checkCoreSpec coreSpec_8_2_2 = true := by decide

def coreSpec_10_0_0 : CoreSpec where
  h0 := 10
  r_eff := 0
  e := 0
  L_max := 101
  core := .node (.node (.node (.node (.node (.node (.node (.node (.leaf ((1, -90))) (.leaf ((-1, 93)))) (.node (.leaf ((1, -100))) (.leaf ((-1, 24))))) (.node (.node (.leaf ((1, -78))) (.leaf ((1, -86)))) (.node (.leaf ((1, -17))) (.leaf ((-1, 73)))))) (.node (.node (.node (.leaf ((1, -60))) (.leaf ((-1, 0)))) (.node (.leaf ((-1, 98))) (.leaf ((-1, 94))))) (.node (.node (.leaf ((1, -82))) (.leaf ((-1, 97)))) (.node (.leaf ((1, -32))) (.leaf ((-1, 66))))))) (.node (.node (.node (.node (.leaf ((1, -80))) (.leaf ((0, -11)))) (.node (.leaf ((-1, 57))) (.leaf ((1, -14))))) (.node (.node (.leaf ((-1, 43))) (.leaf ((-1, 3)))) (.node (.leaf ((-1, 13))) (.leaf ((1, -33)))))) (.node (.node (.node (.leaf ((-1, 80))) (.leaf ((1, -8)))) (.node (.leaf ((1, -57))) (.leaf ((-1, 40))))) (.node (.node (.leaf ((1, -43))) (.leaf ((-1, 30)))) (.node (.leaf ((1, -13))) (.leaf ((0, -7)))))))) (.node (.node (.node (.node (.node (.leaf ((-1, 74))) (.leaf ((-1, 71)))) (.node (.leaf ((1, -54))) (.leaf ((1, -19))))) (.node (.node (.leaf ((-1, 89))) (.leaf ((1, -76)))) (.node (.leaf ((-1, 46))) (.leaf ((0, -15)))))) (.node (.node (.node (.leaf ((1, -74))) (.leaf ((-1, 81)))) (.node (.leaf ((1, -79))) (.leaf ((-1, 50))))) (.node (.node (.leaf ((1, -89))) (.leaf ((-1, 85)))) (.node (.leaf ((1, -65))) (.leaf ((0, -25))))))) (.node (.node (.node (.node (.leaf ((-1, 62))) (.leaf ((-1, 34)))) (.node (.leaf ((-1, 6))) (.leaf ((0, -16))))) (.node (.node (.leaf ((-1, 61))) (.leaf ((-1, 44)))) (.node (.leaf ((1, -27))) (.leaf ((-1, 64)))))) (.node (.node (.node (.leaf ((1, -62))) (.leaf ((1, -34)))) (.node (.leaf ((1, -6))) (.leaf ((1, -55))))) (.node (.node (.leaf ((1, -61))) (.leaf ((1, -28)))) (.node (.leaf ((-1, 27))) (.leaf ((0, -9))))))))) (.node (.node (.node (.node (.node (.node (.leaf ((1, -68))) (.leaf ((0, 31)))) (.node (.leaf ((1, -49))) (.leaf ((0, -17))))) (.node (.node (.leaf ((0, 26))) (.leaf ((0, 20)))) (.node (.leaf ((-1, 63))) (.leaf ((0, -29)))))) (.node (.node (.node (.leaf ((-1, 68))) (.leaf ((0, -18)))) (.node (.leaf ((1, -88))) (.leaf ((0, -27))))) (.node (.node (.leaf ((-1, 75))) (.leaf ((0, 24)))) (.node (.leaf ((0, 12))) (.leaf ((0, -23))))))) (.node (.node (.node (.node (.leaf ((-1, 87))) (.leaf ((1, -16)))) (.node (.leaf ((1, -35))) (.leaf ((1, -2))))) (.node (.node (.leaf ((1, -52))) (.leaf ((0, -5)))) (.node (.leaf ((-1, 1))) (.leaf ((1, -45)))))) (.node (.node (.node (.leaf ((1, -87))) (.leaf ((-1, 16)))) (.node (.leaf ((-1, 35))) (.leaf ((0, -22))))) (.node (.node (.leaf ((-1, 52))) (.leaf ((-1, 7)))) (.node (.leaf ((1, -1))) (.leaf ((-1, 67)))))))) (.node (.node (.node (.node (.node (.leaf ((-1, 96))) (.leaf ((1, -5)))) (.node (.leaf ((-1, 84))) (.leaf ((-1, 25))))) (.node (.node (.leaf ((1, -51))) (.leaf ((-1, 36)))) (.node (.leaf ((0, 14))) (.leaf ((-1, 23)))))) (.node (.node (.node (.leaf ((1, -96))) (.leaf ((1, -38)))) (.node (.leaf ((1, -84))) (.leaf ((1, -31))))) (.node (.node (.leaf ((-1, 51))) (.leaf ((1, -41)))) (.node (.leaf ((-1, 9))) (.leaf ((0, 8))))))) (.node (.node (.node (.node (.leaf ((-1, 56))) (.leaf ((-1, 10)))) (.node (.leaf ((-1, 42))) (.leaf ((-1, 58))))) (.node (.node (.leaf ((0, -28))) (.leaf ((1, -77)))) (.node (.leaf ((1, -21))) (.leaf ((0, -21)))))) (.node (.node (.node (.leaf ((1, -56))) (.leaf ((1, -10)))) (.node (.leaf ((1, -42))) (.leaf ((-1, 39))))) (.node (.node (.leaf ((0, 28))) (.leaf ((0, 19)))) (.node (.leaf ((-1, 21))) (.leaf ((1, -18)))))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf ((-1, 60))) (.leaf ((1, -93)))) (.node (.leaf ((-1, 100))) (.leaf ((1, -24))))) (.node (.node (.leaf ((-1, 78))) (.leaf ((-1, 86)))) (.node (.leaf ((-1, 17))) (.leaf ((1, -73)))))) (.node (.node (.node (.leaf ((-1, 90))) (.leaf ((1, 0)))) (.node (.leaf ((1, -98))) (.leaf ((1, -94))))) (.node (.node (.leaf ((-1, 82))) (.leaf ((1, -97)))) (.node (.leaf ((-1, 32))) (.leaf ((1, -66))))))) (.node (.node (.node (.node (.leaf ((1, -59))) (.leaf ((-1, 8)))) (.node (.leaf ((-1, 12))) (.leaf ((-1, 14))))) (.node (.node (.leaf ((-1, 72))) (.leaf ((1, -3)))) (.node (.leaf ((1, -29))) (.leaf ((-1, 33)))))) (.node (.node (.node (.leaf ((-1, 59))) (.leaf ((0, 11)))) (.node (.leaf ((1, -12))) (.leaf ((1, -40))))) (.node (.node (.leaf ((1, -72))) (.leaf ((1, -30)))) (.node (.leaf ((-1, 29))) (.leaf ((0, 7)))))))) (.node (.node (.node (.node (.node (.leaf ((1, -47))) (.leaf ((1, -71)))) (.node (.leaf ((-1, 79))) (.leaf ((-1, 19))))) (.node (.node (.leaf ((1, -92))) (.leaf ((-1, 76)))) (.node (.leaf ((1, -46))) (.leaf ((0, 15)))))) (.node (.node (.node (.leaf ((-1, 47))) (.leaf ((1, -81)))) (.node (.leaf ((-1, 54))) (.leaf ((1, -50))))) (.node (.node (.leaf ((-1, 92))) (.leaf ((1, -85)))) (.node (.leaf ((-1, 65))) (.leaf ((0, 25))))))) (.node (.node (.node (.node (.leaf ((-1, 99))) (.leaf ((1, -4)))) (.node (.leaf ((1, -22))) (.leaf ((1, -67))))) (.node (.node (.leaf ((0, -13))) (.leaf ((0, 22)))) (.node (.leaf ((-1, 11))) (.leaf ((1, -7)))))) (.node (.node (.node (.leaf ((1, -99))) (.leaf ((-1, 4)))) (.node (.leaf ((-1, 22))) (.leaf ((0, 5))))) (.node (.node (.leaf ((0, 13))) (.leaf ((-1, 45)))) (.node (.leaf ((1, -11))) (.leaf ((-1, 2))))))))) (.node (.node (.node (.node (.node (.node (.leaf ((1, -69))) (.leaf ((0, -31)))) (.node (.leaf ((-1, 49))) (.leaf ((0, 17))))) (.node (.node (.leaf ((1, -75))) (.leaf ((0, -20)))) (.node (.leaf ((1, -63))) (.leaf ((0, 29)))))) (.node (.node (.node (.leaf ((-1, 69))) (.leaf ((0, 18)))) (.node (.leaf ((-1, 88))) (.leaf ((0, 27))))) (.node (.node (.leaf ((0, -26))) (.leaf ((0, -24)))) (.node (.leaf ((0, -12))) (.leaf ((0, 23))))))) (.node (.node (.node (.node (.leaf ((1, -91))) (.leaf ((1, -15)))) (.node (.leaf ((1, -26))) (.leaf ((-1, 18))))) (.node (.node (.leaf ((-1, 70))) (.leaf ((1, -39)))) (.node (.leaf ((-1, 37))) (.leaf ((0, -19)))))) (.node (.node (.node (.leaf ((-1, 91))) (.leaf ((-1, 15)))) (.node (.leaf ((-1, 26))) (.leaf ((-1, 77))))) (.node (.node (.leaf ((1, -70))) (.leaf ((0, 21)))) (.node (.leaf ((1, -37))) (.leaf ((1, -58)))))))) (.node (.node (.node (.node (.node (.leaf ((1, -83))) (.leaf ((-1, 5)))) (.node (.leaf ((1, -95))) (.leaf ((1, -25))))) (.node (.node (.leaf ((1, -20))) (.leaf ((1, -36)))) (.node (.leaf ((1, -9))) (.leaf ((1, -23)))))) (.node (.node (.node (.leaf ((-1, 83))) (.leaf ((-1, 38)))) (.node (.leaf ((-1, 95))) (.leaf ((-1, 31))))) (.node (.node (.leaf ((-1, 20))) (.leaf ((-1, 41)))) (.node (.leaf ((0, -14))) (.leaf ((0, -8))))))) (.node (.node (.node (.node (.leaf ((-1, 53))) (.leaf ((0, -6)))) (.node (.leaf ((1, -48))) (.leaf ((0, 9))))) (.node (.node (.leaf ((0, -30))) (.leaf ((-1, 55)))) (.node (.leaf ((0, 10))) (.leaf ((-1, 28)))))) (.node (.node (.node (.leaf ((1, -53))) (.leaf ((0, 6)))) (.node (.leaf ((-1, 48))) (.leaf ((1, -44))))) (.node (.node (.leaf ((0, 30))) (.leaf ((1, -64)))) (.node (.leaf ((0, -10))) (.leaf ((0, 16))))))))))
  extraB := .leaf ((0, 0))
  extraP := .leaf ((0, 0))
  extraQ := .leaf ((0, 0))
  invSlot := .node (.node (.node (.node (.node (.node (.node (.node (.leaf (221)) (.leaf (20))) (.node (.leaf (158)) (.leaf (107)))) (.node (.node (.leaf (127)) (.leaf (135))) (.node (.leaf (94)) (.leaf (19))))) (.node (.node (.node (.leaf (187)) (.leaf (0))) (.node (.leaf (75)) (.leaf (15)))) (.node (.node (.leaf (51)) (.leaf (126))) (.node (.leaf (251)) (.leaf (180)))))) (.node (.node (.node (.node (.leaf (61)) (.leaf (48))) (.node (.leaf (254)) (.leaf (189)))) (.node (.node (.leaf (146)) (.leaf (104))) (.node (.leaf (213)) (.leaf (219))))) (.node (.node (.node (.leaf (227)) (.leaf (81))) (.node (.leaf (156)) (.leaf (44)))) (.node (.node (.leaf (202)) (.leaf (121))) (.node (.leaf (241)) (.leaf (128))))))) (.node (.node (.node (.node (.node (.leaf (207)) (.leaf (32))) (.node (.leaf (200)) (.leaf (183)))) (.node (.node (.leaf (119)) (.leaf (118))) (.node (.leaf (101)) (.leaf (224))))) (.node (.node (.node (.leaf (245)) (.leaf (209))) (.node (.leaf (185)) (.leaf (72)))) (.node (.node (.leaf (47)) (.leaf (198))) (.node (.leaf (28)) (.leaf (36)))))) (.node (.node (.node (.node (.leaf (195)) (.leaf (160))) (.node (.leaf (77)) (.leaf (67)))) (.node (.node (.leaf (218)) (.leaf (97))) (.node (.leaf (68)) (.leaf (148))))) (.node (.node (.node (.leaf (143)) (.leaf (106))) (.node (.leaf (150)) (.leaf (117)))) (.node (.node (.leaf (92)) (.leaf (233))) (.node (.leaf (59)) (.leaf (176)))))))) (.node (.node (.node (.node (.node (.node (.leaf (249)) (.leaf (164))) (.node (.leaf (89)) (.leaf (222)))) (.node (.node (.leaf (115)) (.leaf (186))) (.node (.leaf (223)) (.leaf (132))))) (.node (.node (.node (.leaf (243)) (.leaf (37))) (.node (.leaf (188)) (.leaf (175)))) (.node (.node (.leaf (46)) (.leaf (230))) (.node (.leaf (16)) (.leaf (10)))))) (.node (.node (.node (.node (.leaf (229)) (.leaf (86))) (.node (.leaf (39)) (.leaf (21)))) (.node (.node (.leaf (163)) (.leaf (155))) (.node (.leaf (42)) (.leaf (69))))) (.node (.node (.node (.leaf (130)) (.leaf (64))) (.node (.leaf (167)) (.leaf (98)))) (.node (.node (.leaf (141)) (.leaf (215))) (.node (.leaf (2)) (.leaf (87))))))) (.node (.node (.node (.node (.node (.leaf (153)) (.leaf (8))) (.node (.leaf (138)) (.leaf (40)))) (.node (.node (.leaf (204)) (.leaf (109))) (.node (.leaf (79)) (.leaf (50))))) (.node (.node (.node (.leaf (211)) (.leaf (22))) (.node (.leaf (112)) (.leaf (25)))) (.node (.node (.leaf (145)) (.leaf (124))) (.node (.leaf (191)) (.leaf (27)))))) (.node (.node (.node (.node (.leaf (190)) (.leaf (82))) (.node (.leaf (193)) (.leaf (54)))) (.node (.node (.leaf (179)) (.leaf (197))) (.node (.leaf (30)) (.leaf (23))))) (.node (.node (.node (.leaf (247)) (.leaf (168))) (.node (.leaf (217)) (.leaf (250)))) (.node (.node (.leaf (152)) (.leaf (90))) (.node (.leaf (57)) (.leaf (13))))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf (159)) (.leaf (35))) (.node (.leaf (125)) (.leaf (151)))) (.node (.node (.leaf (136)) (.leaf (76))) (.node (.leaf (56)) (.leaf (43))))) (.node (.node (.node (.leaf (173)) (.leaf (11))) (.node (.leaf (108)) (.leaf (85)))) (.node (.node (.leaf (210)) (.leaf (93))) (.node (.leaf (9)) (.leaf (161)))))) (.node (.node (.node (.node (.leaf (102)) (.leaf (7))) (.node (.leaf (196)) (.leaf (100)))) (.node (.node (.leaf (235)) (.leaf (201))) (.node (.leaf (38)) (.leaf (33))))) (.node (.node (.node (.leaf (63)) (.leaf (29))) (.node (.leaf (74)) (.leaf (12)))) (.node (.node (.leaf (169)) (.leaf (184))) (.node (.leaf (205)) (.leaf (208))))))) (.node (.node (.node (.node (.node (.leaf (111)) (.leaf (84))) (.node (.leaf (139)) (.leaf (78)))) (.node (.node (.leaf (228)) (.leaf (142))) (.node (.leaf (5)) (.leaf (4))))) (.node (.node (.node (.leaf (34)) (.leaf (71))) (.node (.leaf (214)) (.leaf (206)))) (.node (.node (.leaf (131)) (.leaf (91))) (.node (.leaf (99)) (.leaf (17)))))) (.node (.node (.node (.node (.leaf (147)) (.leaf (26))) (.node (.leaf (231)) (.leaf (212)))) (.node (.node (.leaf (242)) (.leaf (203))) (.node (.leaf (220)) (.leaf (49))))) (.node (.node (.node (.leaf (248)) (.leaf (253))) (.node (.leaf (171)) (.leaf (240)))) (.node (.node (.leaf (237)) (.leaf (140))) (.node (.leaf (133)) (.leaf (80)))))))) (.node (.node (.node (.node (.node (.node (.leaf (246)) (.leaf (174))) (.node (.leaf (120)) (.leaf (216)))) (.node (.node (.leaf (45)) (.leaf (137))) (.node (.leaf (234)) (.leaf (41))))) (.node (.node (.node (.leaf (178)) (.leaf (129))) (.node (.leaf (105)) (.leaf (14)))) (.node (.node (.leaf (226)) (.leaf (192))) (.node (.leaf (60)) (.leaf (83)))))) (.node (.node (.node (.node (.leaf (255)) (.leaf (181))) (.node (.leaf (110)) (.leaf (95)))) (.node (.node (.leaf (238)) (.leaf (154))) (.node (.leaf (31)) (.leaf (24))))) (.node (.node (.node (.leaf (170)) (.leaf (144))) (.node (.leaf (123)) (.leaf (236)))) (.node (.node (.leaf (134)) (.leaf (113))) (.node (.leaf (3)) (.leaf (6))))))) (.node (.node (.node (.node (.node (.leaf (114)) (.leaf (149))) (.node (.leaf (96)) (.leaf (172)))) (.node (.node (.leaf (194)) (.leaf (73))) (.node (.leaf (66)) (.leaf (165))))) (.node (.node (.node (.leaf (62)) (.leaf (177))) (.node (.leaf (232)) (.leaf (1)))) (.node (.node (.leaf (122)) (.leaf (239))) (.node (.leaf (116)) (.leaf (53)))))) (.node (.node (.node (.node (.leaf (162)) (.leaf (52))) (.node (.leaf (199)) (.leaf (58)))) (.node (.node (.leaf (244)) (.leaf (55))) (.node (.leaf (88)) (.leaf (70))))) (.node (.node (.node (.leaf (252)) (.leaf (157))) (.node (.leaf (182)) (.leaf (18)))) (.node (.node (.leaf (103)) (.leaf (166))) (.node (.leaf (225)) (.leaf (65)))))))))
theorem coreSpec_10_0_0_ok : checkCoreSpec coreSpec_10_0_0 = true := by decide

def coreSpec_10_0_1 : CoreSpec where
  h0 := 10
  r_eff := 0
  e := 1
  L_max := 110
  core := .node (.node (.node (.node (.node (.node (.node (.node (.leaf ((1, -20))) (.leaf ((-1, 45)))) (.node (.leaf ((1, -97))) (.leaf ((1, -59))))) (.node (.node (.leaf ((-1, 70))) (.leaf ((1, -76)))) (.node (.leaf ((1, -24))) (.leaf ((-1, 88)))))) (.node (.node (.node (.leaf ((1, -93))) (.leaf ((-1, 99)))) (.node (.leaf ((1, 0))) (.leaf ((-1, 56))))) (.node (.node (.leaf ((-1, 19))) (.leaf ((-1, 32)))) (.node (.leaf ((1, -52))) (.leaf ((-1, 12))))))) (.node (.node (.node (.node (.leaf ((1, -74))) (.leaf ((0, -11)))) (.node (.leaf ((-1, 60))) (.leaf ((1, -14))))) (.node (.node (.leaf ((-1, 82))) (.leaf ((-1, 3)))) (.node (.leaf ((-1, 13))) (.leaf ((1, -33)))))) (.node (.node (.node (.leaf ((-1, 74))) (.leaf ((1, -8)))) (.node (.leaf ((1, -60))) (.leaf ((-1, 40))))) (.node (.node (.leaf ((1, -82))) (.leaf ((-1, 30)))) (.node (.leaf ((1, -13))) (.leaf ((0, -7)))))))) (.node (.node (.node (.node (.node (.leaf ((1, -85))) (.leaf ((1, -102)))) (.node (.leaf ((1, -61))) (.leaf ((-1, 89))))) (.node (.node (.leaf ((-1, 103))) (.leaf ((1, -81)))) (.node (.leaf ((-1, 69))) (.leaf ((-1, 101)))))) (.node (.node (.node (.leaf ((-1, 85))) (.leaf ((1, -87)))) (.node (.leaf ((1, -98))) (.leaf ((-1, 50))))) (.node (.node (.leaf ((1, -103))) (.leaf ((1, -17)))) (.node (.leaf ((-1, 86))) (.leaf ((-1, 51))))))) (.node (.node (.node (.node (.leaf ((-1, 77))) (.leaf ((-1, 34)))) (.node (.leaf ((-1, 6))) (.leaf ((0, -16))))) (.node (.node (.leaf ((1, -73))) (.leaf ((-1, 44)))) (.node (.leaf ((1, -27))) (.leaf ((-1, 109)))))) (.node (.node (.node (.leaf ((1, -77))) (.leaf ((1, -34)))) (.node (.leaf ((1, -6))) (.leaf ((1, -91))))) (.node (.node (.leaf ((-1, 73))) (.leaf ((1, -28)))) (.node (.leaf ((-1, 27))) (.leaf ((0, -18))))))))) (.node (.node (.node (.node (.node (.node (.leaf ((1, -94))) (.leaf ((0, -22)))) (.node (.leaf ((-1, 105))) (.leaf ((0, -29))))) (.node (.node (.leaf ((1, -100))) (.leaf ((0, -31)))) (.node (.leaf ((-1, 104))) (.leaf ((0, -9)))))) (.node (.node (.node (.leaf ((-1, 94))) (.leaf ((0, 24)))) (.node (.leaf ((1, -43))) (.leaf ((0, -23))))) (.node (.node (.leaf ((1, -35))) (.leaf ((0, -20)))) (.node (.leaf ((-1, 92))) (.leaf ((0, -13))))))) (.node (.node (.node (.node (.leaf ((-1, 66))) (.leaf ((1, -16)))) (.node (.leaf ((-1, 68))) (.leaf ((1, -2))))) (.node (.node (.leaf ((1, -63))) (.leaf ((0, -5)))) (.node (.leaf ((-1, 1))) (.leaf ((1, -79)))))) (.node (.node (.node (.leaf ((1, -66))) (.leaf ((-1, 16)))) (.node (.leaf ((1, -68))) (.leaf ((0, -17))))) (.node (.node (.leaf ((-1, 63))) (.leaf ((-1, 7)))) (.node (.leaf ((1, -1))) (.leaf ((-1, 96)))))))) (.node (.node (.node (.node (.node (.leaf ((-1, 71))) (.leaf ((1, -5)))) (.node (.leaf ((1, -95))) (.leaf ((-1, 25))))) (.node (.node (.leaf ((-1, 90))) (.leaf ((-1, 36)))) (.node (.leaf ((0, 14))) (.leaf ((-1, 23)))))) (.node (.node (.node (.leaf ((1, -71))) (.leaf ((1, -38)))) (.node (.leaf ((-1, 95))) (.leaf ((1, -31))))) (.node (.node (.leaf ((1, -90))) (.leaf ((1, -41)))) (.node (.leaf ((-1, 9))) (.leaf ((0, 8))))))) (.node (.node (.node (.node (.leaf ((0, -25))) (.leaf ((-1, 10)))) (.node (.leaf ((-1, 42))) (.leaf ((-1, 78))))) (.node (.node (.leaf ((0, -26))) (.leaf ((1, -108)))) (.node (.leaf ((1, -21))) (.leaf ((0, -21)))))) (.node (.node (.node (.leaf ((0, 25))) (.leaf ((1, -10)))) (.node (.leaf ((1, -42))) (.leaf ((-1, 39))))) (.node (.node (.leaf ((0, 26))) (.leaf ((0, 30)))) (.node (.leaf ((-1, 21))) (.leaf ((1, -18)))))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf ((-1, 93))) (.leaf ((1, -45)))) (.node (.leaf ((-1, 97))) (.leaf ((-1, 59))))) (.node (.node (.leaf ((1, -70))) (.leaf ((-1, 76)))) (.node (.leaf ((-1, 24))) (.leaf ((1, -88)))))) (.node (.node (.node (.leaf ((-1, 20))) (.leaf ((1, -99)))) (.node (.leaf ((-1, 0))) (.leaf ((1, -56))))) (.node (.node (.leaf ((1, -19))) (.leaf ((1, -32)))) (.node (.leaf ((-1, 52))) (.leaf ((1, -12))))))) (.node (.node (.node (.node (.leaf ((1, -107))) (.leaf ((-1, 8)))) (.node (.leaf ((1, -64))) (.leaf ((-1, 14))))) (.node (.node (.leaf ((1, -67))) (.leaf ((1, -3)))) (.node (.leaf ((1, -29))) (.leaf ((-1, 33)))))) (.node (.node (.node (.leaf ((-1, 107))) (.leaf ((0, 11)))) (.node (.leaf ((-1, 64))) (.leaf ((1, -40))))) (.node (.node (.leaf ((-1, 67))) (.leaf ((1, -30)))) (.node (.leaf ((-1, 29))) (.leaf ((0, 7)))))))) (.node (.node (.node (.node (.node (.leaf ((1, -46))) (.leaf ((-1, 102)))) (.node (.leaf ((-1, 98))) (.leaf ((1, -89))))) (.node (.node (.leaf ((-1, 75))) (.leaf ((-1, 81)))) (.node (.leaf ((1, -69))) (.leaf ((1, -101)))))) (.node (.node (.node (.leaf ((-1, 46))) (.leaf ((-1, 87)))) (.node (.leaf ((-1, 61))) (.leaf ((1, -50))))) (.node (.node (.leaf ((1, -75))) (.leaf ((-1, 17)))) (.node (.leaf ((1, -86))) (.leaf ((1, -51))))))) (.node (.node (.node (.node (.leaf ((-1, 58))) (.leaf ((1, -4)))) (.node (.leaf ((1, -22))) (.leaf ((1, -96))))) (.node (.node (.leaf ((1, -62))) (.leaf ((0, 17)))) (.node (.leaf ((-1, 11))) (.leaf ((1, -7)))))) (.node (.node (.node (.leaf ((1, -58))) (.leaf ((-1, 4)))) (.node (.leaf ((-1, 22))) (.leaf ((0, 5))))) (.node (.node (.leaf ((-1, 62))) (.leaf ((-1, 79)))) (.node (.leaf ((1, -11))) (.leaf ((-1, 2))))))))) (.node (.node (.node (.node (.node (.node (.leaf ((-1, 106))) (.leaf ((0, 22)))) (.node (.leaf ((1, -105))) (.leaf ((0, 29))))) (.node (.node (.leaf ((-1, 35))) (.leaf ((0, 31)))) (.node (.leaf ((1, -104))) (.leaf ((0, 9)))))) (.node (.node (.node (.leaf ((1, -106))) (.leaf ((0, -24)))) (.node (.leaf ((-1, 43))) (.leaf ((0, 23))))) (.node (.node (.leaf ((-1, 100))) (.leaf ((0, 20)))) (.node (.leaf ((1, -92))) (.leaf ((0, 13))))))) (.node (.node (.node (.node (.leaf ((-1, 47))) (.leaf ((1, -15)))) (.node (.leaf ((1, -26))) (.leaf ((-1, 18))))) (.node (.node (.leaf ((1, -49))) (.leaf ((1, -39)))) (.node (.leaf ((-1, 37))) (.leaf ((0, -30)))))) (.node (.node (.node (.leaf ((1, -47))) (.leaf ((-1, 15)))) (.node (.leaf ((-1, 26))) (.leaf ((-1, 108))))) (.node (.node (.leaf ((-1, 49))) (.leaf ((0, 21)))) (.node (.leaf ((1, -37))) (.leaf ((1, -78)))))))) (.node (.node (.node (.node (.node (.leaf ((1, -55))) (.leaf ((-1, 5)))) (.node (.leaf ((1, -54))) (.leaf ((1, -25))))) (.node (.node (.leaf ((-1, 83))) (.leaf ((1, -36)))) (.node (.leaf ((1, -9))) (.leaf ((1, -23)))))) (.node (.node (.node (.leaf ((-1, 55))) (.leaf ((-1, 38)))) (.node (.leaf ((-1, 54))) (.leaf ((-1, 31))))) (.node (.node (.leaf ((1, -83))) (.leaf ((-1, 41)))) (.node (.leaf ((0, -14))) (.leaf ((0, -8))))))) (.node (.node (.node (.node (.leaf ((0, -12))) (.leaf ((0, -6)))) (.node (.leaf ((-1, 48))) (.leaf ((0, 18))))) (.node (.node (.leaf ((0, -28))) (.leaf ((-1, 91)))) (.node (.leaf ((0, 10))) (.leaf ((-1, 28)))))) (.node (.node (.node (.leaf ((0, 12))) (.leaf ((0, 6)))) (.node (.leaf ((1, -48))) (.leaf ((1, -44))))) (.node (.node (.leaf ((0, 28))) (.leaf ((1, -109)))) (.node (.leaf ((0, -10))) (.leaf ((0, 16))))))))))
  extraB := .node (.node (.node (.node (.leaf ((0, 15))) (.leaf ((0, 27)))) (.node (.leaf ((0, 19))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 57))) (.leaf ((0, 0)))) (.node (.leaf ((1, -80))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((1, -72))) (.leaf ((0, 0)))) (.node (.leaf ((1, -84))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 65))) (.leaf ((0, 0)))) (.node (.leaf ((-1, 53))) (.leaf ((0, 0))))))
  extraP := .leaf ((0, 0))
  extraQ := .leaf ((0, 0))
  invSlot := .node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (221)) (.leaf (114))) (.node (.leaf (8)) (.leaf (0)))) (.node (.node (.leaf (158)) (.leaf (0))) (.node (.leaf (239)) (.leaf (0))))) (.node (.node (.node (.leaf (127)) (.leaf (0))) (.node (.leaf (19)) (.leaf (0)))) (.node (.node (.leaf (94)) (.leaf (0))) (.node (.leaf (72)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (187)) (.leaf (219))) (.node (.leaf (54)) (.leaf (0)))) (.node (.node (.leaf (75)) (.leaf (0))) (.node (.leaf (172)) (.leaf (0))))) (.node (.node (.node (.leaf (46)) (.leaf (0))) (.node (.leaf (240)) (.leaf (0)))) (.node (.node (.leaf (29)) (.leaf (0))) (.node (.leaf (161)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (243)) (.leaf (51))) (.node (.leaf (56)) (.leaf (0)))) (.node (.node (.leaf (254)) (.leaf (0))) (.node (.leaf (166)) (.leaf (0))))) (.node (.node (.node (.leaf (252)) (.leaf (0))) (.node (.leaf (157)) (.leaf (0)))) (.node (.node (.leaf (213)) (.leaf (0))) (.node (.leaf (74)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (195)) (.leaf (0))) (.node (.leaf (84)) (.leaf (0)))) (.node (.node (.leaf (156)) (.leaf (0))) (.node (.leaf (113)) (.leaf (0))))) (.node (.node (.node (.leaf (202)) (.leaf (0))) (.node (.leaf (17)) (.leaf (0)))) (.node (.node (.leaf (26)) (.leaf (0))) (.node (.leaf (270)) (.leaf (0)))))))) (.node (.node (.node (.node (.node (.node (.leaf (227)) (.leaf (250))) (.node (.leaf (251)) (.leaf (0)))) (.node (.node (.leaf (200)) (.leaf (0))) (.node (.leaf (176)) (.leaf (0))))) (.node (.node (.node (.leaf (119)) (.leaf (0))) (.node (.leaf (81)) (.leaf (0)))) (.node (.node (.leaf (5)) (.leaf (0))) (.node (.leaf (89)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (30)) (.leaf (0))) (.node (.leaf (2)) (.leaf (0)))) (.node (.node (.leaf (185)) (.leaf (0))) (.node (.leaf (79)) (.leaf (0))))) (.node (.node (.node (.leaf (235)) (.leaf (0))) (.node (.leaf (154)) (.leaf (0)))) (.node (.node (.leaf (45)) (.leaf (0))) (.node (.leaf (271)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (173)) (.leaf (98))) (.node (.leaf (117)) (.leaf (0)))) (.node (.node (.leaf (77)) (.leaf (0))) (.node (.leaf (216)) (.leaf (0))))) (.node (.node (.node (.leaf (130)) (.leaf (0))) (.node (.leaf (137)) (.leaf (0)))) (.node (.node (.leaf (71)) (.leaf (0))) (.node (.leaf (266)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (143)) (.leaf (0))) (.node (.leaf (132)) (.leaf (0)))) (.node (.node (.leaf (150)) (.leaf (0))) (.node (.leaf (208)) (.leaf (0))))) (.node (.node (.node (.leaf (92)) (.leaf (0))) (.node (.leaf (97)) (.leaf (0)))) (.node (.node (.leaf (33)) (.leaf (0))) (.node (.leaf (224)) (.leaf (0))))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf (249)) (.leaf (18))) (.node (.leaf (160)) (.leaf (0)))) (.node (.node (.leaf (241)) (.leaf (0))) (.node (.leaf (184)) (.leaf (0))))) (.node (.node (.node (.leaf (15)) (.leaf (0))) (.node (.leaf (174)) (.leaf (0)))) (.node (.node (.leaf (223)) (.leaf (0))) (.node (.leaf (61)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (211)) (.leaf (0))) (.node (.leaf (115)) (.leaf (0)))) (.node (.node (.leaf (188)) (.leaf (0))) (.node (.leaf (21)) (.leaf (0))))) (.node (.node (.node (.leaf (47)) (.leaf (0))) (.node (.leaf (201)) (.leaf (0)))) (.node (.node (.leaf (88)) (.leaf (0))) (.node (.leaf (206)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (256)) (.leaf (133))) (.node (.leaf (261)) (.leaf (0)))) (.node (.node (.leaf (0)) (.leaf (0))) (.node (.leaf (151)) (.leaf (0))))) (.node (.node (.node (.leaf (178)) (.leaf (0))) (.node (.leaf (76)) (.leaf (0)))) (.node (.node (.leaf (112)) (.leaf (0))) (.node (.leaf (32)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (163)) (.leaf (0))) (.node (.leaf (34)) (.leaf (0)))) (.node (.node (.leaf (167)) (.leaf (0))) (.node (.leaf (87)) (.leaf (0))))) (.node (.node (.node (.leaf (141)) (.leaf (0))) (.node (.leaf (93)) (.leaf (0)))) (.node (.node (.leaf (90)) (.leaf (0))) (.node (.leaf (116)) (.leaf (0)))))))) (.node (.node (.node (.node (.node (.node (.leaf (153)) (.leaf (69))) (.node (.leaf (262)) (.leaf (0)))) (.node (.node (.leaf (138)) (.leaf (0))) (.node (.leaf (140)) (.leaf (0))))) (.node (.node (.node (.leaf (204)) (.leaf (0))) (.node (.leaf (253)) (.leaf (0)))) (.node (.node (.leaf (95)) (.leaf (0))) (.node (.leaf (10)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (264)) (.leaf (0))) (.node (.leaf (205)) (.leaf (0)))) (.node (.node (.leaf (177)) (.leaf (0))) (.node (.leaf (212)) (.leaf (0))))) (.node (.node (.node (.leaf (80)) (.leaf (0))) (.node (.leaf (203)) (.leaf (0)))) (.node (.node (.leaf (73)) (.leaf (0))) (.node (.leaf (40)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (260)) (.leaf (3))) (.node (.leaf (225)) (.leaf (0)))) (.node (.node (.leaf (96)) (.leaf (0))) (.node (.leaf (78)) (.leaf (0))))) (.node (.node (.node (.leaf (147)) (.leaf (0))) (.node (.leaf (142)) (.leaf (0)))) (.node (.node (.leaf (209)) (.leaf (0))) (.node (.leaf (24)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (247)) (.leaf (0))) (.node (.leaf (99)) (.leaf (0)))) (.node (.node (.leaf (217)) (.leaf (0))) (.node (.leaf (13)) (.leaf (0))))) (.node (.node (.node (.leaf (152)) (.leaf (0))) (.node (.leaf (91)) (.leaf (0)))) (.node (.node (.leaf (257)) (.leaf (0))) (.node (.leaf (38)) (.leaf (0)))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (159)) (.leaf (1))) (.node (.leaf (53)) (.leaf (0)))) (.node (.node (.leaf (125)) (.leaf (0))) (.node (.leaf (121)) (.leaf (0))))) (.node (.node (.node (.leaf (136)) (.leaf (0))) (.node (.leaf (9)) (.leaf (0)))) (.node (.node (.leaf (82)) (.leaf (0))) (.node (.leaf (85)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (131)) (.leaf (236))) (.node (.leaf (220)) (.leaf (0)))) (.node (.node (.leaf (108)) (.leaf (0))) (.node (.leaf (128)) (.leaf (0))))) (.node (.node (.node (.leaf (273)) (.leaf (0))) (.node (.leaf (104)) (.leaf (0)))) (.node (.node (.leaf (192)) (.leaf (0))) (.node (.leaf (12)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (102)) (.leaf (228))) (.node (.leaf (55)) (.leaf (0)))) (.node (.node (.leaf (49)) (.leaf (0))) (.node (.leaf (107)) (.leaf (0))))) (.node (.node (.node (.leaf (269)) (.leaf (0))) (.node (.leaf (135)) (.leaf (0)))) (.node (.node (.leaf (245)) (.leaf (0))) (.node (.leaf (100)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (190)) (.leaf (0))) (.node (.leaf (145)) (.leaf (0)))) (.node (.node (.leaf (50)) (.leaf (0))) (.node (.leaf (263)) (.leaf (0))))) (.node (.node (.node (.leaf (169)) (.leaf (0))) (.node (.leaf (126)) (.leaf (0)))) (.node (.node (.leaf (41)) (.leaf (0))) (.node (.leaf (20)) (.leaf (0)))))))) (.node (.node (.node (.node (.node (.node (.leaf (111)) (.leaf (65))) (.node (.leaf (234)) (.leaf (0)))) (.node (.node (.leaf (139)) (.leaf (0))) (.node (.leaf (233)) (.leaf (0))))) (.node (.node (.node (.leaf (265)) (.leaf (0))) (.node (.leaf (106)) (.leaf (0)))) (.node (.node (.leaf (27)) (.leaf (0))) (.node (.leaf (259)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (62)) (.leaf (0))) (.node (.leaf (70)) (.leaf (0)))) (.node (.node (.leaf (214)) (.leaf (0))) (.node (.leaf (59)) (.leaf (0))))) (.node (.node (.node (.leaf (162)) (.leaf (0))) (.node (.leaf (181)) (.leaf (0)))) (.node (.node (.leaf (42)) (.leaf (0))) (.node (.leaf (165)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (207)) (.leaf (66))) (.node (.leaf (148)) (.leaf (0)))) (.node (.node (.leaf (231)) (.leaf (0))) (.node (.leaf (183)) (.leaf (0))))) (.node (.node (.node (.leaf (210)) (.leaf (0))) (.node (.leaf (118)) (.leaf (0)))) (.node (.node (.leaf (7)) (.leaf (0))) (.node (.leaf (60)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (248)) (.leaf (0))) (.node (.leaf (52)) (.leaf (0)))) (.node (.node (.leaf (171)) (.leaf (0))) (.node (.leaf (258)) (.leaf (0))))) (.node (.node (.node (.leaf (237)) (.leaf (0))) (.node (.leaf (198)) (.leaf (0)))) (.node (.node (.leaf (22)) (.leaf (0))) (.node (.leaf (196)) (.leaf (0))))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf (246)) (.leaf (86))) (.node (.leaf (28)) (.leaf (0)))) (.node (.node (.leaf (120)) (.leaf (0))) (.node (.leaf (215)) (.leaf (0))))) (.node (.node (.node (.leaf (242)) (.leaf (0))) (.node (.leaf (191)) (.leaf (0)))) (.node (.node (.leaf (129)) (.leaf (0))) (.node (.leaf (58)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (146)) (.leaf (0))) (.node (.leaf (16)) (.leaf (0)))) (.node (.node (.leaf (105)) (.leaf (0))) (.node (.leaf (11)) (.leaf (0))))) (.node (.node (.node (.leaf (194)) (.leaf (0))) (.node (.leaf (155)) (.leaf (0)))) (.node (.node (.leaf (68)) (.leaf (0))) (.node (.leaf (189)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (255)) (.leaf (36))) (.node (.leaf (4)) (.leaf (0)))) (.node (.node (.leaf (110)) (.leaf (0))) (.node (.leaf (222)) (.leaf (0))))) (.node (.node (.node (.leaf (238)) (.leaf (0))) (.node (.leaf (186)) (.leaf (0)))) (.node (.node (.leaf (272)) (.leaf (0))) (.node (.leaf (6)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (170)) (.leaf (0))) (.node (.leaf (229)) (.leaf (0)))) (.node (.node (.leaf (123)) (.leaf (0))) (.node (.leaf (23)) (.leaf (0))))) (.node (.node (.node (.leaf (134)) (.leaf (0))) (.node (.leaf (230)) (.leaf (0)))) (.node (.node (.leaf (101)) (.leaf (0))) (.node (.leaf (149)) (.leaf (0)))))))) (.node (.node (.node (.node (.node (.node (.leaf (31)) (.leaf (144))) (.node (.leaf (164)) (.leaf (0)))) (.node (.node (.leaf (180)) (.leaf (0))) (.node (.leaf (35)) (.leaf (0))))) (.node (.node (.node (.leaf (218)) (.leaf (0))) (.node (.leaf (168)) (.leaf (0)))) (.node (.node (.leaf (43)) (.leaf (0))) (.node (.leaf (57)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (63)) (.leaf (0))) (.node (.leaf (64)) (.leaf (0)))) (.node (.node (.leaf (232)) (.leaf (0))) (.node (.leaf (244)) (.leaf (0))))) (.node (.node (.node (.leaf (122)) (.leaf (0))) (.node (.leaf (48)) (.leaf (0)))) (.node (.node (.leaf (268)) (.leaf (0))) (.node (.leaf (39)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (179)) (.leaf (25))) (.node (.leaf (197)) (.leaf (0)))) (.node (.node (.leaf (199)) (.leaf (0))) (.node (.leaf (83)) (.leaf (0))))) (.node (.node (.node (.leaf (14)) (.leaf (0))) (.node (.leaf (109)) (.leaf (0)))) (.node (.node (.leaf (267)) (.leaf (0))) (.node (.leaf (37)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (226)) (.leaf (0))) (.node (.leaf (67)) (.leaf (0)))) (.node (.node (.leaf (182)) (.leaf (0))) (.node (.leaf (193)) (.leaf (0))))) (.node (.node (.node (.leaf (103)) (.leaf (0))) (.node (.leaf (124)) (.leaf (0)))) (.node (.node (.leaf (44)) (.leaf (0))) (.node (.leaf (175)) (.leaf (0))))))))))
theorem coreSpec_10_0_1_ok : checkCoreSpec coreSpec_10_0_1 = true := by decide

def coreSpec_10_0_2 : CoreSpec where
  h0 := 10
  r_eff := 0
  e := 2
  L_max := 119
  core := .node (.node (.node (.node (.node (.node (.node (.node (.leaf ((0, 22))) (.leaf ((-1, 106)))) (.node (.leaf ((1, -73))) (.leaf ((-1, 51))))) (.node (.node (.leaf ((-1, 116))) (.leaf ((1, -69)))) (.node (.leaf ((1, -94))) (.leaf ((-1, 111)))))) (.node (.node (.node (.leaf ((-1, 46))) (.leaf ((1, -47)))) (.node (.leaf ((1, -113))) (.leaf ((-1, 17))))) (.node (.node (.leaf ((1, -89))) (.leaf ((1, -48)))) (.node (.leaf ((-1, 82))) (.leaf ((0, -18))))))) (.node (.node (.node (.node (.leaf ((1, -97))) (.leaf ((0, -11)))) (.node (.leaf ((1, -53))) (.leaf ((1, -14))))) (.node (.node (.leaf ((-1, 112))) (.leaf ((-1, 3)))) (.node (.leaf ((-1, 13))) (.leaf ((1, -33)))))) (.node (.node (.node (.leaf ((-1, 97))) (.leaf ((1, -8)))) (.node (.leaf ((-1, 53))) (.leaf ((-1, 40))))) (.node (.node (.leaf ((1, -112))) (.leaf ((-1, 30)))) (.node (.leaf ((1, -13))) (.leaf ((0, -7)))))))) (.node (.node (.node (.node (.node (.leaf ((1, -49))) (.leaf ((1, -64)))) (.node (.leaf ((1, -35))) (.leaf ((-1, 105))))) (.node (.node (.leaf ((-1, 56))) (.leaf ((1, -102)))) (.node (.leaf ((-1, 57))) (.leaf ((0, -13)))))) (.node (.node (.node (.leaf ((-1, 49))) (.leaf ((-1, 50)))) (.node (.leaf ((1, -12))) (.leaf ((-1, 117))))) (.node (.node (.leaf ((1, -56))) (.leaf ((-1, 19)))) (.node (.leaf ((1, -93))) (.leaf ((0, -29))))))) (.node (.node (.node (.node (.leaf ((-1, 24))) (.leaf ((-1, 34)))) (.node (.leaf ((-1, 6))) (.leaf ((0, -16))))) (.node (.node (.leaf ((1, -70))) (.leaf ((-1, 44)))) (.node (.leaf ((1, -27))) (.leaf ((-1, 96)))))) (.node (.node (.node (.leaf ((1, -24))) (.leaf ((1, -34)))) (.node (.leaf ((1, -6))) (.leaf ((1, -66))))) (.node (.node (.leaf ((-1, 70))) (.leaf ((1, -28)))) (.node (.leaf ((-1, 27))) (.leaf ((0, -30))))))))) (.node (.node (.node (.node (.node (.node (.leaf ((-1, 77))) (.leaf ((-1, 84)))) (.node (.leaf ((-1, 55))) (.leaf ((-1, 100))))) (.node (.node (.leaf ((1, -104))) (.leaf ((-1, 103)))) (.node (.leaf ((-1, 92))) (.leaf ((0, -27)))))) (.node (.node (.node (.leaf ((1, -77))) (.leaf ((1, -109)))) (.node (.leaf ((1, -63))) (.leaf ((1, -43))))) (.node (.node (.leaf ((1, -88))) (.leaf ((1, -74)))) (.node (.leaf ((-1, 98))) (.leaf ((0, -24))))))) (.node (.node (.node (.node (.leaf ((-1, 61))) (.leaf ((1, -16)))) (.node (.leaf ((0, -25))) (.leaf ((1, -2))))) (.node (.node (.leaf ((1, -59))) (.leaf ((0, -5)))) (.node (.leaf ((-1, 1))) (.leaf ((1, -76)))))) (.node (.node (.node (.leaf ((1, -61))) (.leaf ((-1, 16)))) (.node (.leaf ((0, 25))) (.leaf ((0, -19))))) (.node (.node (.leaf ((-1, 59))) (.leaf ((-1, 7)))) (.node (.leaf ((1, -1))) (.leaf ((-1, 95)))))))) (.node (.node (.node (.node (.node (.leaf ((-1, 107))) (.leaf ((1, -5)))) (.node (.leaf ((1, -62))) (.leaf ((-1, 25))))) (.node (.node (.leaf ((1, -32))) (.leaf ((-1, 36)))) (.node (.leaf ((0, 14))) (.leaf ((-1, 23)))))) (.node (.node (.node (.leaf ((1, -107))) (.leaf ((1, -38)))) (.node (.leaf ((-1, 62))) (.leaf ((1, -31))))) (.node (.node (.leaf ((-1, 32))) (.leaf ((1, -41)))) (.node (.leaf ((-1, 9))) (.leaf ((0, 8))))))) (.node (.node (.node (.node (.leaf ((-1, 45))) (.leaf ((-1, 10)))) (.node (.leaf ((-1, 42))) (.leaf ((-1, 65))))) (.node (.node (.leaf ((-1, 0))) (.leaf ((1, -85)))) (.node (.leaf ((1, -21))) (.leaf ((0, -21)))))) (.node (.node (.node (.leaf ((1, -45))) (.leaf ((1, -10)))) (.node (.leaf ((1, -42))) (.leaf ((-1, 39))))) (.node (.node (.leaf ((1, 0))) (.leaf ((0, 20)))) (.node (.leaf ((-1, 21))) (.leaf ((1, -18)))))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf ((1, -46))) (.leaf ((1, -106)))) (.node (.leaf ((-1, 73))) (.leaf ((1, -51))))) (.node (.node (.leaf ((1, -116))) (.leaf ((-1, 69)))) (.node (.leaf ((-1, 94))) (.leaf ((1, -111)))))) (.node (.node (.node (.leaf ((0, -22))) (.leaf ((-1, 47)))) (.node (.leaf ((-1, 113))) (.leaf ((1, -17))))) (.node (.node (.leaf ((-1, 89))) (.leaf ((-1, 48)))) (.node (.leaf ((1, -82))) (.leaf ((0, 18))))))) (.node (.node (.node (.node (.leaf ((1, -60))) (.leaf ((-1, 8)))) (.node (.leaf ((-1, 108))) (.leaf ((-1, 14))))) (.node (.node (.leaf ((-1, 114))) (.leaf ((1, -3)))) (.node (.leaf ((1, -29))) (.leaf ((-1, 33)))))) (.node (.node (.node (.leaf ((-1, 60))) (.leaf ((0, 11)))) (.node (.leaf ((1, -108))) (.leaf ((1, -40))))) (.node (.node (.leaf ((1, -114))) (.leaf ((1, -30)))) (.node (.leaf ((-1, 29))) (.leaf ((0, 7)))))))) (.node (.node (.node (.node (.node (.leaf ((-1, 75))) (.leaf ((-1, 64)))) (.node (.leaf ((-1, 12))) (.leaf ((1, -105))))) (.node (.node (.leaf ((-1, 90))) (.leaf ((-1, 102)))) (.node (.leaf ((1, -57))) (.leaf ((0, 13)))))) (.node (.node (.node (.leaf ((1, -75))) (.leaf ((1, -50)))) (.node (.leaf ((-1, 35))) (.leaf ((1, -117))))) (.node (.node (.leaf ((1, -90))) (.leaf ((1, -19)))) (.node (.leaf ((-1, 93))) (.leaf ((0, 29))))))) (.node (.node (.node (.node (.leaf ((-1, 83))) (.leaf ((1, -4)))) (.node (.leaf ((1, -22))) (.leaf ((1, -95))))) (.node (.node (.leaf ((1, -101))) (.leaf ((0, 19)))) (.node (.leaf ((-1, 11))) (.leaf ((1, -7)))))) (.node (.node (.node (.leaf ((1, -83))) (.leaf ((-1, 4)))) (.node (.leaf ((-1, 22))) (.leaf ((0, 5))))) (.node (.node (.leaf ((-1, 101))) (.leaf ((-1, 76)))) (.node (.leaf ((1, -11))) (.leaf ((-1, 2))))))))) (.node (.node (.node (.node (.node (.node (.leaf ((1, -115))) (.leaf ((1, -84)))) (.node (.leaf ((1, -55))) (.leaf ((1, -100))))) (.node (.node (.leaf ((-1, 88))) (.leaf ((1, -103)))) (.node (.leaf ((1, -92))) (.leaf ((0, 27)))))) (.node (.node (.node (.leaf ((-1, 115))) (.leaf ((-1, 109)))) (.node (.leaf ((-1, 63))) (.leaf ((-1, 43))))) (.node (.node (.leaf ((-1, 104))) (.leaf ((-1, 74)))) (.node (.leaf ((1, -98))) (.leaf ((0, 24))))))) (.node (.node (.node (.node (.leaf ((1, -20))) (.leaf ((1, -15)))) (.node (.leaf ((1, -26))) (.leaf ((-1, 18))))) (.node (.node (.leaf ((1, -54))) (.leaf ((1, -39)))) (.node (.leaf ((-1, 37))) (.leaf ((0, -20)))))) (.node (.node (.node (.leaf ((-1, 20))) (.leaf ((-1, 15)))) (.node (.leaf ((-1, 26))) (.leaf ((-1, 85))))) (.node (.node (.leaf ((-1, 54))) (.leaf ((0, 21)))) (.node (.leaf ((1, -37))) (.leaf ((1, -65)))))))) (.node (.node (.node (.node (.node (.leaf ((1, -81))) (.leaf ((-1, 5)))) (.node (.leaf ((-1, 72))) (.leaf ((1, -25))))) (.node (.node (.leaf ((1, -118))) (.leaf ((1, -36)))) (.node (.leaf ((1, -9))) (.leaf ((1, -23)))))) (.node (.node (.node (.leaf ((-1, 81))) (.leaf ((-1, 38)))) (.node (.leaf ((1, -72))) (.leaf ((-1, 31))))) (.node (.node (.leaf ((-1, 118))) (.leaf ((-1, 41)))) (.node (.leaf ((0, -14))) (.leaf ((0, -8))))))) (.node (.node (.node (.node (.leaf ((0, -26))) (.leaf ((0, -6)))) (.node (.leaf ((0, -17))) (.leaf ((0, 30))))) (.node (.node (.leaf ((-1, 78))) (.leaf ((-1, 66)))) (.node (.leaf ((0, 10))) (.leaf ((-1, 28)))))) (.node (.node (.node (.leaf ((0, 26))) (.leaf ((0, 6)))) (.node (.leaf ((0, 17))) (.leaf ((1, -44))))) (.node (.node (.leaf ((1, -78))) (.leaf ((1, -96)))) (.node (.leaf ((0, -10))) (.leaf ((0, 16))))))))))
  extraB := .node (.node (.node (.node (.node (.leaf ((0, 23))) (.leaf ((-1, 58)))) (.node (.leaf ((0, 12))) (.leaf ((0, 0))))) (.node (.node (.leaf ((0, 31))) (.leaf ((0, 0)))) (.node (.leaf ((-1, 52))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((-1, 87))) (.leaf ((0, 0)))) (.node (.leaf ((1, -86))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -91))) (.leaf ((0, 0)))) (.node (.leaf ((1, -80))) (.leaf ((0, 0))))))) (.node (.node (.node (.node (.leaf ((1, -110))) (.leaf ((0, 9)))) (.node (.leaf ((0, 15))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -99))) (.leaf ((0, 0)))) (.node (.leaf ((0, 28))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((-1, 68))) (.leaf ((0, 0)))) (.node (.leaf ((-1, 71))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 79))) (.leaf ((0, 0)))) (.node (.leaf ((1, -67))) (.leaf ((0, 0)))))))
  extraP := .leaf ((0, 0))
  extraQ := .leaf ((0, 0))
  invSlot := .node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (221)) (.leaf (13))) (.node (.leaf (178)) (.leaf (0)))) (.node (.node (.leaf (158)) (.leaf (0))) (.node (.leaf (180)) (.leaf (0))))) (.node (.node (.node (.leaf (127)) (.leaf (19))) (.node (.leaf (129)) (.leaf (0)))) (.node (.node (.leaf (94)) (.leaf (0))) (.node (.leaf (192)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (187)) (.leaf (279))) (.node (.leaf (53)) (.leaf (0)))) (.node (.node (.leaf (75)) (.leaf (0))) (.node (.leaf (85)) (.leaf (0))))) (.node (.node (.node (.leaf (15)) (.leaf (0))) (.node (.leaf (168)) (.leaf (0)))) (.node (.node (.leaf (290)) (.leaf (0))) (.node (.leaf (289)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (229)) (.leaf (280))) (.node (.leaf (113)) (.leaf (0)))) (.node (.node (.leaf (254)) (.leaf (0))) (.node (.leaf (124)) (.leaf (0))))) (.node (.node (.node (.leaf (240)) (.leaf (0))) (.node (.leaf (57)) (.leaf (0)))) (.node (.node (.leaf (149)) (.leaf (0))) (.node (.leaf (58)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (245)) (.leaf (6))) (.node (.leaf (115)) (.leaf (0)))) (.node (.node (.leaf (156)) (.leaf (0))) (.node (.leaf (211)) (.leaf (0))))) (.node (.node (.node (.leaf (202)) (.leaf (0))) (.node (.leaf (109)) (.leaf (0)))) (.node (.node (.leaf (220)) (.leaf (0))) (.node (.leaf (5)) (.leaf (0)))))))) (.node (.node (.node (.node (.node (.node (.leaf (273)) (.leaf (258))) (.node (.leaf (63)) (.leaf (0)))) (.node (.node (.leaf (200)) (.leaf (0))) (.node (.leaf (230)) (.leaf (0))))) (.node (.node (.node (.leaf (119)) (.leaf (0))) (.node (.leaf (257)) (.leaf (0)))) (.node (.node (.leaf (1)) (.leaf (0))) (.node (.leaf (66)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (90)) (.leaf (162))) (.node (.leaf (96)) (.leaf (0)))) (.node (.node (.leaf (185)) (.leaf (0))) (.node (.leaf (222)) (.leaf (0))))) (.node (.node (.node (.leaf (252)) (.leaf (0))) (.node (.leaf (186)) (.leaf (0)))) (.node (.node (.leaf (70)) (.leaf (0))) (.node (.leaf (267)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (95)) (.leaf (250))) (.node (.leaf (266)) (.leaf (0)))) (.node (.node (.leaf (77)) (.leaf (0))) (.node (.leaf (215)) (.leaf (0))))) (.node (.node (.node (.leaf (17)) (.leaf (0))) (.node (.leaf (39)) (.leaf (0)))) (.node (.node (.leaf (43)) (.leaf (0))) (.node (.leaf (83)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (143)) (.leaf (224))) (.node (.leaf (164)) (.leaf (0)))) (.node (.node (.leaf (150)) (.leaf (0))) (.node (.leaf (145)) (.leaf (0))))) (.node (.node (.node (.leaf (92)) (.leaf (0))) (.node (.leaf (155)) (.leaf (0)))) (.node (.node (.leaf (44)) (.leaf (0))) (.node (.leaf (263)) (.leaf (0))))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf (249)) (.leaf (219))) (.node (.leaf (234)) (.leaf (0)))) (.node (.node (.leaf (84)) (.leaf (0))) (.node (.leaf (126)) (.leaf (0))))) (.node (.node (.node (.leaf (282)) (.leaf (212))) (.node (.leaf (89)) (.leaf (0)))) (.node (.node (.leaf (223)) (.leaf (0))) (.node (.leaf (88)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (256)) (.leaf (61))) (.node (.leaf (99)) (.leaf (0)))) (.node (.node (.leaf (188)) (.leaf (0))) (.node (.leaf (107)) (.leaf (0))))) (.node (.node (.node (.leaf (287)) (.leaf (0))) (.node (.leaf (135)) (.leaf (0)))) (.node (.node (.leaf (9)) (.leaf (0))) (.node (.leaf (161)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (265)) (.leaf (117))) (.node (.leaf (131)) (.leaf (0)))) (.node (.node (.leaf (11)) (.leaf (0))) (.node (.leaf (121)) (.leaf (0))))) (.node (.node (.node (.leaf (235)) (.leaf (0))) (.node (.leaf (33)) (.leaf (0)))) (.node (.node (.leaf (286)) (.leaf (0))) (.node (.leaf (10)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (260)) (.leaf (147))) (.node (.leaf (195)) (.leaf (0)))) (.node (.node (.leaf (167)) (.leaf (0))) (.node (.leaf (14)) (.leaf (0))))) (.node (.node (.node (.leaf (141)) (.leaf (0))) (.node (.leaf (104)) (.leaf (0)))) (.node (.node (.leaf (277)) (.leaf (0))) (.node (.leaf (2)) (.leaf (0)))))))) (.node (.node (.node (.node (.node (.node (.leaf (153)) (.leaf (49))) (.node (.leaf (270)) (.leaf (0)))) (.node (.node (.leaf (138)) (.leaf (0))) (.node (.leaf (198)) (.leaf (0))))) (.node (.node (.node (.leaf (204)) (.leaf (0))) (.node (.leaf (56)) (.leaf (0)))) (.node (.node (.leaf (176)) (.leaf (0))) (.node (.leaf (100)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (227)) (.leaf (196))) (.node (.leaf (191)) (.leaf (0)))) (.node (.node (.leaf (38)) (.leaf (0))) (.node (.leaf (183)) (.leaf (0))))) (.node (.node (.node (.leaf (62)) (.leaf (0))) (.node (.leaf (118)) (.leaf (0)))) (.node (.node (.leaf (132)) (.leaf (0))) (.node (.leaf (65)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (173)) (.leaf (24))) (.node (.leaf (50)) (.leaf (0)))) (.node (.node (.leaf (28)) (.leaf (0))) (.node (.leaf (233)) (.leaf (0))))) (.node (.node (.node (.leaf (242)) (.leaf (0))) (.node (.leaf (106)) (.leaf (0)))) (.node (.node (.leaf (52)) (.leaf (0))) (.node (.leaf (206)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (247)) (.leaf (81))) (.node (.leaf (34)) (.leaf (0)))) (.node (.node (.leaf (217)) (.leaf (0))) (.node (.leaf (20)) (.leaf (0))))) (.node (.node (.node (.leaf (152)) (.leaf (0))) (.node (.leaf (208)) (.leaf (0)))) (.node (.node (.leaf (87)) (.leaf (0))) (.node (.leaf (23)) (.leaf (0)))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (159)) (.leaf (130))) (.node (.leaf (21)) (.leaf (0)))) (.node (.node (.leaf (125)) (.leaf (0))) (.node (.leaf (27)) (.leaf (0))))) (.node (.node (.node (.leaf (136)) (.leaf (32))) (.node (.leaf (22)) (.leaf (0)))) (.node (.node (.leaf (210)) (.leaf (0))) (.node (.leaf (268)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (0)) (.leaf (194))) (.node (.leaf (262)) (.leaf (0)))) (.node (.node (.leaf (108)) (.leaf (0))) (.node (.leaf (166)) (.leaf (0))))) (.node (.node (.node (.leaf (226)) (.leaf (0))) (.node (.leaf (157)) (.leaf (0)))) (.node (.node (.leaf (42)) (.leaf (0))) (.node (.leaf (259)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (102)) (.leaf (98))) (.node (.leaf (29)) (.leaf (0)))) (.node (.node (.leaf (181)) (.leaf (0))) (.node (.leaf (239)) (.leaf (0))))) (.node (.node (.node (.leaf (218)) (.leaf (0))) (.node (.leaf (3)) (.leaf (0)))) (.node (.node (.leaf (193)) (.leaf (0))) (.node (.leaf (25)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (207)) (.leaf (73))) (.node (.leaf (261)) (.leaf (0)))) (.node (.node (.leaf (68)) (.leaf (0))) (.node (.leaf (172)) (.leaf (0))))) (.node (.node (.node (.leaf (169)) (.leaf (0))) (.node (.leaf (69)) (.leaf (0)))) (.node (.node (.leaf (271)) (.leaf (0))) (.node (.leaf (189)) (.leaf (0)))))))) (.node (.node (.node (.node (.node (.node (.leaf (111)) (.leaf (35))) (.node (.leaf (281)) (.leaf (0)))) (.node (.node (.leaf (139)) (.leaf (0))) (.node (.leaf (12)) (.leaf (0))))) (.node (.node (.node (.leaf (283)) (.leaf (0))) (.node (.leaf (225)) (.leaf (0)))) (.node (.node (.leaf (144)) (.leaf (0))) (.node (.leaf (36)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (31)) (.leaf (51))) (.node (.leaf (205)) (.leaf (0)))) (.node (.node (.leaf (214)) (.leaf (0))) (.node (.leaf (216)) (.leaf (0))))) (.node (.node (.node (.leaf (278)) (.leaf (0))) (.node (.leaf (137)) (.leaf (0)))) (.node (.node (.leaf (82)) (.leaf (0))) (.node (.leaf (71)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (241)) (.leaf (236))) (.node (.leaf (276)) (.leaf (0)))) (.node (.node (.leaf (231)) (.leaf (0))) (.node (.leaf (54)) (.leaf (0))))) (.node (.node (.node (.leaf (274)) (.leaf (0))) (.node (.leaf (46)) (.leaf (0)))) (.node (.node (.leaf (67)) (.leaf (0))) (.node (.leaf (133)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (248)) (.leaf (40))) (.node (.leaf (163)) (.leaf (0)))) (.node (.node (.leaf (171)) (.leaf (0))) (.node (.leaf (177)) (.leaf (0))))) (.node (.node (.node (.leaf (237)) (.leaf (0))) (.node (.leaf (154)) (.leaf (0)))) (.node (.node (.leaf (285)) (.leaf (0))) (.node (.leaf (288)) (.leaf (0))))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf (246)) (.leaf (284))) (.node (.leaf (18)) (.leaf (0)))) (.node (.node (.leaf (120)) (.leaf (0))) (.node (.leaf (93)) (.leaf (0))))) (.node (.node (.node (.leaf (228)) (.leaf (55))) (.node (.leaf (146)) (.leaf (0)))) (.node (.node (.leaf (30)) (.leaf (0))) (.node (.leaf (59)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (243)) (.leaf (165))) (.node (.leaf (116)) (.leaf (0)))) (.node (.node (.leaf (105)) (.leaf (0))) (.node (.leaf (151)) (.leaf (0))))) (.node (.node (.node (.leaf (244)) (.leaf (0))) (.node (.leaf (76)) (.leaf (0)))) (.node (.node (.leaf (26)) (.leaf (0))) (.node (.leaf (60)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (255)) (.leaf (97))) (.node (.leaf (174)) (.leaf (0)))) (.node (.node (.leaf (110)) (.leaf (0))) (.node (.leaf (184)) (.leaf (0))))) (.node (.node (.node (.leaf (238)) (.leaf (0))) (.node (.leaf (213)) (.leaf (0)))) (.node (.node (.leaf (72)) (.leaf (0))) (.node (.leaf (86)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (170)) (.leaf (275))) (.node (.leaf (45)) (.leaf (0)))) (.node (.node (.leaf (123)) (.leaf (0))) (.node (.leaf (16)) (.leaf (0))))) (.node (.node (.node (.leaf (134)) (.leaf (0))) (.node (.leaf (201)) (.leaf (0)))) (.node (.node (.leaf (160)) (.leaf (0))) (.node (.leaf (47)) (.leaf (0)))))))) (.node (.node (.node (.node (.node (.node (.leaf (264)) (.leaf (37))) (.node (.leaf (7)) (.leaf (0)))) (.node (.node (.leaf (209)) (.leaf (0))) (.node (.leaf (91)) (.leaf (0))))) (.node (.node (.node (.leaf (79)) (.leaf (0))) (.node (.leaf (80)) (.leaf (0)))) (.node (.node (.leaf (4)) (.leaf (0))) (.node (.leaf (272)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (269)) (.leaf (128))) (.node (.leaf (8)) (.leaf (0)))) (.node (.node (.leaf (232)) (.leaf (0))) (.node (.leaf (78)) (.leaf (0))))) (.node (.node (.node (.leaf (122)) (.leaf (0))) (.node (.leaf (142)) (.leaf (0)))) (.node (.node (.leaf (251)) (.leaf (0))) (.node (.leaf (179)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (190)) (.leaf (114))) (.node (.leaf (48)) (.leaf (0)))) (.node (.node (.leaf (199)) (.leaf (0))) (.node (.leaf (140)) (.leaf (0))))) (.node (.node (.node (.leaf (74)) (.leaf (0))) (.node (.leaf (253)) (.leaf (0)))) (.node (.node (.leaf (101)) (.leaf (0))) (.node (.leaf (175)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (291)) (.leaf (41))) (.node (.leaf (197)) (.leaf (0)))) (.node (.node (.leaf (182)) (.leaf (0))) (.node (.leaf (148)) (.leaf (0))))) (.node (.node (.node (.leaf (103)) (.leaf (0))) (.node (.leaf (203)) (.leaf (0)))) (.node (.node (.leaf (64)) (.leaf (0))) (.node (.leaf (112)) (.leaf (0))))))))))
theorem coreSpec_10_0_2_ok : checkCoreSpec coreSpec_10_0_2 = true := by decide

def coreSpec_10_1_0 : CoreSpec where
  h0 := 10
  r_eff := 1
  e := 0
  L_max := 107
  core := .node (.node (.node (.node (.node (.node (.node (.node (.leaf ((1, -91))) (.leaf ((1, -81)))) (.node (.leaf ((1, -54))) (.leaf ((-1, 24))))) (.node (.node (.leaf ((-1, 74))) (.leaf ((1, -50)))) (.node (.leaf ((-1, 52))) (.leaf ((0, -30)))))) (.node (.node (.node (.leaf ((1, -45))) (.leaf ((1, -49)))) (.node (.leaf ((1, -70))) (.leaf ((-1, 79))))) (.node (.node (.leaf ((-1, 103))) (.leaf ((-1, 66)))) (.node (.leaf ((-1, 97))) (.leaf ((0, -25))))))) (.node (.node (.node (.node (.leaf ((-1, 64))) (.leaf ((0, -11)))) (.node (.leaf ((-1, 58))) (.leaf ((1, -14))))) (.node (.node (.leaf ((1, -89))) (.leaf ((-1, 3)))) (.node (.leaf ((-1, 13))) (.leaf ((1, -33)))))) (.node (.node (.node (.leaf ((1, -64))) (.leaf ((1, -8)))) (.node (.leaf ((1, -58))) (.leaf ((-1, 40))))) (.node (.node (.leaf ((-1, 89))) (.leaf ((-1, 30)))) (.node (.leaf ((1, -13))) (.leaf ((0, -7)))))))) (.node (.node (.node (.node (.node (.leaf ((-1, 104))) (.leaf ((1, -71)))) (.node (.leaf ((0, 19))) (.leaf ((1, -20))))) (.node (.node (.leaf ((1, -102))) (.leaf ((1, -85)))) (.node (.leaf ((1, -83))) (.leaf ((-1, 19)))))) (.node (.node (.node (.leaf ((1, -104))) (.leaf ((-1, 47)))) (.node (.leaf ((-1, 92))) (.leaf ((-1, 55))))) (.node (.node (.leaf ((-1, 102))) (.leaf ((1, -88)))) (.node (.leaf ((-1, 100))) (.leaf ((0, 15))))))) (.node (.node (.node (.node (.leaf ((1, -61))) (.leaf ((-1, 34)))) (.node (.leaf ((-1, 6))) (.leaf ((0, -16))))) (.node (.node (.leaf ((-1, 59))) (.leaf ((-1, 44)))) (.node (.leaf ((1, -27))) (.leaf ((-1, 87)))))) (.node (.node (.node (.leaf ((-1, 61))) (.leaf ((1, -34)))) (.node (.leaf ((1, -6))) (.leaf ((1, -78))))) (.node (.node (.leaf ((1, -59))) (.leaf ((1, -28)))) (.node (.leaf ((-1, 27))) (.leaf ((0, -9))))))))) (.node (.node (.node (.node (.node (.node (.leaf ((1, -67))) (.leaf ((1, -95)))) (.node (.leaf ((-1, 93))) (.leaf ((0, 22))))) (.node (.node (.leaf ((1, 0))) (.leaf ((0, -23)))) (.node (.leaf ((1, -35))) (.leaf ((0, -24)))))) (.node (.node (.node (.leaf ((-1, 67))) (.leaf ((-1, 99)))) (.node (.leaf ((-1, 98))) (.leaf ((0, -18))))) (.node (.node (.leaf ((1, -94))) (.leaf ((0, -13)))) (.node (.leaf ((-1, 17))) (.leaf ((0, -27))))))) (.node (.node (.node (.node (.leaf ((-1, 82))) (.leaf ((1, -16)))) (.node (.leaf ((0, 29))) (.leaf ((1, -2))))) (.node (.node (.leaf ((-1, 90))) (.leaf ((0, -5)))) (.node (.leaf ((-1, 1))) (.leaf ((1, -56)))))) (.node (.node (.node (.leaf ((1, -82))) (.leaf ((-1, 16)))) (.node (.leaf ((0, -29))) (.leaf ((0, -28))))) (.node (.node (.leaf ((1, -90))) (.leaf ((-1, 7)))) (.node (.leaf ((1, -1))) (.leaf ((-1, 84)))))))) (.node (.node (.node (.node (.node (.leaf ((1, -32))) (.leaf ((1, -5)))) (.node (.leaf ((-1, 72))) (.leaf ((-1, 25))))) (.node (.node (.leaf ((1, -69))) (.leaf ((-1, 36)))) (.node (.leaf ((0, 14))) (.leaf ((-1, 23)))))) (.node (.node (.node (.leaf ((-1, 32))) (.leaf ((1, -38)))) (.node (.leaf ((1, -72))) (.leaf ((1, -31))))) (.node (.node (.leaf ((-1, 69))) (.leaf ((1, -41)))) (.node (.leaf ((-1, 9))) (.leaf ((0, 8))))))) (.node (.node (.node (.node (.leaf ((-1, 43))) (.leaf ((-1, 10)))) (.node (.leaf ((-1, 42))) (.leaf ((-1, 75))))) (.node (.node (.leaf ((-1, 96))) (.leaf ((1, -106)))) (.node (.leaf ((1, -21))) (.leaf ((0, -21)))))) (.node (.node (.node (.leaf ((1, -43))) (.leaf ((1, -10)))) (.node (.leaf ((1, -42))) (.leaf ((-1, 39))))) (.node (.node (.leaf ((1, -96))) (.leaf ((0, 31)))) (.node (.leaf ((-1, 21))) (.leaf ((1, -18)))))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf ((-1, 45))) (.leaf ((-1, 81)))) (.node (.leaf ((-1, 54))) (.leaf ((1, -24))))) (.node (.node (.leaf ((1, -74))) (.leaf ((-1, 50)))) (.node (.leaf ((1, -52))) (.leaf ((0, 30)))))) (.node (.node (.node (.leaf ((-1, 91))) (.leaf ((-1, 49)))) (.node (.leaf ((-1, 70))) (.leaf ((1, -79))))) (.node (.node (.leaf ((1, -103))) (.leaf ((1, -66)))) (.node (.leaf ((1, -97))) (.leaf ((0, 25))))))) (.node (.node (.node (.node (.leaf ((1, -86))) (.leaf ((-1, 8)))) (.node (.leaf ((0, -12))) (.leaf ((-1, 14))))) (.node (.node (.leaf ((-1, 46))) (.leaf ((1, -3)))) (.node (.leaf ((1, -29))) (.leaf ((-1, 33)))))) (.node (.node (.node (.leaf ((-1, 86))) (.leaf ((0, 11)))) (.node (.leaf ((0, 12))) (.leaf ((1, -40))))) (.node (.node (.leaf ((1, -46))) (.leaf ((1, -30)))) (.node (.leaf ((-1, 29))) (.leaf ((0, 7)))))))) (.node (.node (.node (.node (.node (.leaf ((1, -105))) (.leaf ((-1, 71)))) (.node (.leaf ((1, -92))) (.leaf ((-1, 20))))) (.node (.node (.leaf ((1, -73))) (.leaf ((-1, 85)))) (.node (.leaf ((-1, 83))) (.leaf ((1, -19)))))) (.node (.node (.node (.leaf ((-1, 105))) (.leaf ((1, -47)))) (.node (.leaf ((0, -19))) (.leaf ((1, -55))))) (.node (.node (.leaf ((-1, 73))) (.leaf ((-1, 88)))) (.node (.leaf ((1, -100))) (.leaf ((0, -15))))))) (.node (.node (.node (.node (.leaf ((-1, 76))) (.leaf ((1, -4)))) (.node (.leaf ((1, -22))) (.leaf ((1, -84))))) (.node (.node (.leaf ((1, -62))) (.leaf ((0, 28)))) (.node (.leaf ((-1, 11))) (.leaf ((1, -7)))))) (.node (.node (.node (.leaf ((1, -76))) (.leaf ((-1, 4)))) (.node (.leaf ((-1, 22))) (.leaf ((0, 5))))) (.node (.node (.leaf ((-1, 62))) (.leaf ((-1, 56)))) (.node (.leaf ((1, -11))) (.leaf ((-1, 2))))))))) (.node (.node (.node (.node (.node (.node (.leaf ((1, -68))) (.leaf ((-1, 95)))) (.node (.leaf ((1, -93))) (.leaf ((0, -22))))) (.node (.node (.leaf ((-1, 94))) (.leaf ((0, 23)))) (.node (.leaf ((-1, 35))) (.leaf ((0, 24)))))) (.node (.node (.node (.leaf ((-1, 68))) (.leaf ((1, -99)))) (.node (.leaf ((1, -98))) (.leaf ((0, 18))))) (.node (.node (.leaf ((-1, 0))) (.leaf ((0, 13)))) (.node (.leaf ((1, -17))) (.leaf ((0, 27))))))) (.node (.node (.node (.node (.leaf ((-1, 60))) (.leaf ((1, -15)))) (.node (.leaf ((1, -26))) (.leaf ((-1, 18))))) (.node (.node (.leaf ((-1, 12))) (.leaf ((1, -39)))) (.node (.leaf ((-1, 37))) (.leaf ((0, -31)))))) (.node (.node (.node (.leaf ((1, -60))) (.leaf ((-1, 15)))) (.node (.leaf ((-1, 26))) (.leaf ((-1, 106))))) (.node (.node (.leaf ((1, -12))) (.leaf ((0, 21)))) (.node (.leaf ((1, -37))) (.leaf ((1, -75)))))))) (.node (.node (.node (.node (.node (.leaf ((1, -65))) (.leaf ((-1, 5)))) (.node (.leaf ((1, -48))) (.leaf ((1, -25))))) (.node (.node (.leaf ((1, -53))) (.leaf ((1, -36)))) (.node (.leaf ((1, -9))) (.leaf ((1, -23)))))) (.node (.node (.node (.leaf ((-1, 65))) (.leaf ((-1, 38)))) (.node (.leaf ((-1, 48))) (.leaf ((-1, 31))))) (.node (.node (.leaf ((-1, 53))) (.leaf ((-1, 41)))) (.node (.leaf ((0, -14))) (.leaf ((0, -8))))))) (.node (.node (.node (.node (.leaf ((-1, 101))) (.leaf ((0, -6)))) (.node (.leaf ((0, -26))) (.leaf ((0, 9))))) (.node (.node (.leaf ((-1, 51))) (.leaf ((-1, 78)))) (.node (.leaf ((0, 10))) (.leaf ((-1, 28)))))) (.node (.node (.node (.leaf ((1, -101))) (.leaf ((0, 6)))) (.node (.leaf ((0, 26))) (.leaf ((1, -44))))) (.node (.node (.leaf ((1, -51))) (.leaf ((1, -87)))) (.node (.leaf ((0, -10))) (.leaf ((0, 16))))))))))
  extraB := .leaf ((0, 0))
  extraP := .node (.node (.node (.leaf ((-1, 80))) (.leaf ((-1, 63)))) (.node (.leaf ((0, -17))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -63))) (.leaf ((0, 17)))) (.node (.leaf ((1, -80))) (.leaf ((0, 0)))))
  extraQ := .node (.node (.node (.leaf ((1, -77))) (.leaf ((0, 20)))) (.node (.leaf ((-1, 57))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 77))) (.leaf ((0, -20)))) (.node (.leaf ((1, -57))) (.leaf ((0, 0)))))
  invSlot := .node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (221)) (.leaf (131))) (.node (.leaf (33)) (.leaf (0)))) (.node (.node (.leaf (158)) (.leaf (0))) (.node (.leaf (215)) (.leaf (0))))) (.node (.node (.node (.leaf (127)) (.leaf (0))) (.node (.leaf (174)) (.leaf (0)))) (.node (.node (.leaf (94)) (.leaf (0))) (.node (.leaf (260)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (187)) (.leaf (0))) (.node (.leaf (58)) (.leaf (0)))) (.node (.node (.leaf (75)) (.leaf (0))) (.node (.leaf (148)) (.leaf (0))))) (.node (.node (.node (.leaf (79)) (.leaf (0))) (.node (.leaf (155)) (.leaf (0)))) (.node (.node (.leaf (88)) (.leaf (0))) (.node (.leaf (208)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (179)) (.leaf (48))) (.node (.leaf (26)) (.leaf (0)))) (.node (.node (.leaf (254)) (.leaf (0))) (.node (.leaf (222)) (.leaf (0))))) (.node (.node (.node (.leaf (210)) (.leaf (0))) (.node (.leaf (186)) (.leaf (0)))) (.node (.node (.leaf (160)) (.leaf (0))) (.node (.leaf (133)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (74)) (.leaf (0))) (.node (.leaf (83)) (.leaf (0)))) (.node (.node (.leaf (156)) (.leaf (0))) (.node (.leaf (212)) (.leaf (0))))) (.node (.node (.node (.leaf (202)) (.leaf (0))) (.node (.leaf (230)) (.leaf (0)))) (.node (.node (.leaf (177)) (.leaf (0))) (.node (.leaf (236)) (.leaf (0)))))))) (.node (.node (.node (.node (.node (.node (.leaf (207)) (.leaf (146))) (.node (.leaf (220)) (.leaf (0)))) (.node (.node (.leaf (200)) (.leaf (0))) (.node (.leaf (99)) (.leaf (0))))) (.node (.node (.node (.leaf (119)) (.leaf (0))) (.node (.leaf (168)) (.leaf (0)))) (.node (.node (.leaf (57)) (.leaf (0))) (.node (.leaf (18)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (241)) (.leaf (0))) (.node (.leaf (50)) (.leaf (0)))) (.node (.node (.leaf (185)) (.leaf (0))) (.node (.leaf (47)) (.leaf (0))))) (.node (.node (.node (.leaf (224)) (.leaf (0))) (.node (.leaf (228)) (.leaf (0)))) (.node (.node (.leaf (45)) (.leaf (0))) (.node (.leaf (101)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (261)) (.leaf (0))) (.node (.leaf (9)) (.leaf (0)))) (.node (.node (.leaf (77)) (.leaf (0))) (.node (.leaf (14)) (.leaf (0))))) (.node (.node (.node (.leaf (195)) (.leaf (0))) (.node (.leaf (109)) (.leaf (0)))) (.node (.node (.leaf (64)) (.leaf (0))) (.node (.leaf (206)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (143)) (.leaf (0))) (.node (.leaf (36)) (.leaf (0)))) (.node (.node (.leaf (150)) (.leaf (0))) (.node (.leaf (44)) (.leaf (0))))) (.node (.node (.node (.leaf (92)) (.leaf (0))) (.node (.leaf (124)) (.leaf (0)))) (.node (.node (.leaf (80)) (.leaf (0))) (.node (.leaf (17)) (.leaf (0))))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf (249)) (.leaf (112))) (.node (.leaf (29)) (.leaf (0)))) (.node (.node (.leaf (59)) (.leaf (0))) (.node (.leaf (233)) (.leaf (0))))) (.node (.node (.node (.leaf (73)) (.leaf (0))) (.node (.leaf (106)) (.leaf (0)))) (.node (.node (.leaf (223)) (.leaf (0))) (.node (.leaf (23)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (163)) (.leaf (0))) (.node (.leaf (69)) (.leaf (0)))) (.node (.node (.leaf (188)) (.leaf (0))) (.node (.leaf (145)) (.leaf (0))))) (.node (.node (.node (.leaf (218)) (.leaf (0))) (.node (.leaf (114)) (.leaf (0)))) (.node (.node (.leaf (27)) (.leaf (0))) (.node (.leaf (129)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (244)) (.leaf (21))) (.node (.leaf (205)) (.leaf (0)))) (.node (.node (.leaf (196)) (.leaf (0))) (.node (.leaf (183)) (.leaf (0))))) (.node (.node (.node (.leaf (267)) (.leaf (0))) (.node (.leaf (118)) (.leaf (0)))) (.node (.node (.leaf (97)) (.leaf (0))) (.node (.leaf (53)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (190)) (.leaf (0))) (.node (.leaf (117)) (.leaf (0)))) (.node (.node (.leaf (167)) (.leaf (0))) (.node (.leaf (264)) (.leaf (0))))) (.node (.node (.node (.leaf (141)) (.leaf (0))) (.node (.leaf (198)) (.leaf (0)))) (.node (.node (.leaf (3)) (.leaf (0))) (.node (.leaf (56)) (.leaf (0)))))))) (.node (.node (.node (.node (.node (.node (.leaf (153)) (.leaf (15))) (.node (.leaf (259)) (.leaf (0)))) (.node (.node (.leaf (138)) (.leaf (0))) (.node (.leaf (107)) (.leaf (0))))) (.node (.node (.node (.leaf (204)) (.leaf (0))) (.node (.leaf (135)) (.leaf (0)))) (.node (.node (.leaf (71)) (.leaf (0))) (.node (.leaf (54)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (243)) (.leaf (0))) (.node (.leaf (62)) (.leaf (0)))) (.node (.node (.leaf (6)) (.leaf (0))) (.node (.leaf (55)) (.leaf (0))))) (.node (.node (.node (.leaf (34)) (.leaf (0))) (.node (.leaf (126)) (.leaf (0)))) (.node (.node (.leaf (24)) (.leaf (0))) (.node (.leaf (165)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (68)) (.leaf (0))) (.node (.leaf (180)) (.leaf (0)))) (.node (.node (.leaf (193)) (.leaf (0))) (.node (.leaf (1)) (.leaf (0))))) (.node (.node (.node (.leaf (226)) (.leaf (0))) (.node (.leaf (104)) (.leaf (0)))) (.node (.node (.leaf (234)) (.leaf (0))) (.node (.leaf (263)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (247)) (.leaf (0))) (.node (.leaf (20)) (.leaf (0)))) (.node (.node (.leaf (217)) (.leaf (0))) (.node (.leaf (28)) (.leaf (0))))) (.node (.node (.node (.leaf (152)) (.leaf (0))) (.node (.leaf (121)) (.leaf (0)))) (.node (.node (.leaf (86)) (.leaf (0))) (.node (.leaf (66)) (.leaf (0)))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (159)) (.leaf (46))) (.node (.leaf (251)) (.leaf (0)))) (.node (.node (.leaf (125)) (.leaf (0))) (.node (.leaf (22)) (.leaf (0))))) (.node (.node (.node (.leaf (136)) (.leaf (0))) (.node (.leaf (51)) (.leaf (0)))) (.node (.node (.leaf (30)) (.leaf (0))) (.node (.leaf (8)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (194)) (.leaf (0))) (.node (.leaf (0)) (.leaf (0)))) (.node (.node (.leaf (108)) (.leaf (0))) (.node (.leaf (87)) (.leaf (0))))) (.node (.node (.node (.leaf (242)) (.leaf (0))) (.node (.leaf (154)) (.leaf (0)))) (.node (.node (.leaf (60)) (.leaf (0))) (.node (.leaf (256)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (102)) (.leaf (4))) (.node (.leaf (100)) (.leaf (0)))) (.node (.node (.leaf (229)) (.leaf (0))) (.node (.leaf (216)) (.leaf (0))))) (.node (.node (.node (.leaf (85)) (.leaf (0))) (.node (.leaf (137)) (.leaf (0)))) (.node (.node (.leaf (63)) (.leaf (0))) (.node (.leaf (70)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (225)) (.leaf (0))) (.node (.leaf (147)) (.leaf (0)))) (.node (.node (.leaf (98)) (.leaf (0))) (.node (.leaf (189)) (.leaf (0))))) (.node (.node (.node (.leaf (169)) (.leaf (0))) (.node (.leaf (192)) (.leaf (0)))) (.node (.node (.leaf (2)) (.leaf (0))) (.node (.leaf (181)) (.leaf (0)))))))) (.node (.node (.node (.node (.node (.node (.leaf (111)) (.leaf (116))) (.node (.leaf (209)) (.leaf (0)))) (.node (.node (.leaf (139)) (.leaf (0))) (.node (.leaf (166)) (.leaf (0))))) (.node (.node (.node (.leaf (245)) (.leaf (0))) (.node (.leaf (157)) (.leaf (0)))) (.node (.node (.leaf (149)) (.leaf (0))) (.node (.leaf (19)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (95)) (.leaf (0))) (.node (.leaf (130)) (.leaf (0)))) (.node (.node (.leaf (214)) (.leaf (0))) (.node (.leaf (96)) (.leaf (0))))) (.node (.node (.node (.leaf (235)) (.leaf (0))) (.node (.leaf (197)) (.leaf (0)))) (.node (.node (.leaf (257)) (.leaf (0))) (.node (.leaf (250)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (211)) (.leaf (0))) (.node (.leaf (191)) (.leaf (0)))) (.node (.node (.leaf (231)) (.leaf (0))) (.node (.leaf (172)) (.leaf (0))))) (.node (.node (.node (.leaf (162)) (.leaf (0))) (.node (.leaf (43)) (.leaf (0)))) (.node (.node (.leaf (213)) (.leaf (0))) (.node (.leaf (13)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (248)) (.leaf (0))) (.node (.leaf (49)) (.leaf (0)))) (.node (.node (.leaf (171)) (.leaf (0))) (.node (.leaf (11)) (.leaf (0))))) (.node (.node (.node (.leaf (237)) (.leaf (0))) (.node (.leaf (239)) (.leaf (0)))) (.node (.node (.leaf (132)) (.leaf (0))) (.node (.leaf (84)) (.leaf (0))))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf (246)) (.leaf (82))) (.node (.leaf (262)) (.leaf (0)))) (.node (.node (.leaf (120)) (.leaf (0))) (.node (.leaf (140)) (.leaf (0))))) (.node (.node (.node (.leaf (178)) (.leaf (0))) (.node (.leaf (253)) (.leaf (0)))) (.node (.node (.leaf (16)) (.leaf (0))) (.node (.leaf (176)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (227)) (.leaf (0))) (.node (.leaf (67)) (.leaf (0)))) (.node (.node (.leaf (105)) (.leaf (0))) (.node (.leaf (161)) (.leaf (0))))) (.node (.node (.node (.leaf (90)) (.leaf (0))) (.node (.leaf (203)) (.leaf (0)))) (.node (.node (.leaf (12)) (.leaf (0))) (.node (.leaf (10)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (255)) (.leaf (219))) (.node (.leaf (164)) (.leaf (0)))) (.node (.node (.leaf (110)) (.leaf (0))) (.node (.leaf (78)) (.leaf (0))))) (.node (.node (.node (.leaf (238)) (.leaf (0))) (.node (.leaf (142)) (.leaf (0)))) (.node (.node (.leaf (39)) (.leaf (0))) (.node (.leaf (32)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (170)) (.leaf (0))) (.node (.leaf (31)) (.leaf (0)))) (.node (.node (.leaf (123)) (.leaf (0))) (.node (.leaf (72)) (.leaf (0))))) (.node (.node (.node (.leaf (134)) (.leaf (0))) (.node (.leaf (91)) (.leaf (0)))) (.node (.node (.leaf (38)) (.leaf (0))) (.node (.leaf (42)) (.leaf (0)))))))) (.node (.node (.node (.node (.node (.node (.leaf (89)) (.leaf (52))) (.node (.leaf (128)) (.leaf (0)))) (.node (.node (.leaf (115)) (.leaf (0))) (.node (.leaf (151)) (.leaf (0))))) (.node (.node (.node (.leaf (258)) (.leaf (0))) (.node (.leaf (76)) (.leaf (0)))) (.node (.node (.leaf (144)) (.leaf (0))) (.node (.leaf (81)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (173)) (.leaf (0))) (.node (.leaf (113)) (.leaf (0)))) (.node (.node (.leaf (232)) (.leaf (0))) (.node (.leaf (65)) (.leaf (0))))) (.node (.node (.node (.leaf (122)) (.leaf (0))) (.node (.leaf (93)) (.leaf (0)))) (.node (.node (.leaf (7)) (.leaf (0))) (.node (.leaf (25)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (266)) (.leaf (0))) (.node (.leaf (40)) (.leaf (0)))) (.node (.node (.leaf (199)) (.leaf (0))) (.node (.leaf (41)) (.leaf (0))))) (.node (.node (.node (.leaf (240)) (.leaf (0))) (.node (.leaf (201)) (.leaf (0)))) (.node (.node (.leaf (265)) (.leaf (0))) (.node (.leaf (175)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (252)) (.leaf (0))) (.node (.leaf (5)) (.leaf (0)))) (.node (.node (.leaf (182)) (.leaf (0))) (.node (.leaf (61)) (.leaf (0))))) (.node (.node (.node (.leaf (103)) (.leaf (0))) (.node (.leaf (184)) (.leaf (0)))) (.node (.node (.leaf (37)) (.leaf (0))) (.node (.leaf (35)) (.leaf (0))))))))))
theorem coreSpec_10_1_0_ok : checkCoreSpec coreSpec_10_1_0 = true := by decide

def coreSpec_10_1_1 : CoreSpec where
  h0 := 10
  r_eff := 1
  e := 1
  L_max := 116
  core := .node (.node (.node (.node (.node (.node (.node (.node (.leaf ((1, -83))) (.leaf ((1, -57)))) (.node (.leaf ((-1, 91))) (.leaf ((0, -17))))) (.node (.node (.leaf ((-1, 67))) (.leaf ((-1, 76)))) (.node (.leaf ((1, -59))) (.leaf ((0, -9)))))) (.node (.node (.node (.leaf ((1, -113))) (.leaf ((-1, 102)))) (.node (.leaf ((-1, 89))) (.leaf ((0, -24))))) (.node (.node (.leaf ((1, -65))) (.leaf ((1, -63)))) (.node (.leaf ((-1, 85))) (.leaf ((0, -20))))))) (.node (.node (.node (.node (.leaf ((1, -109))) (.leaf ((0, -11)))) (.node (.leaf ((0, 23))) (.leaf ((1, -14))))) (.node (.node (.leaf ((-1, 105))) (.leaf ((-1, 3)))) (.node (.leaf ((-1, 13))) (.leaf ((1, -33)))))) (.node (.node (.node (.leaf ((-1, 109))) (.leaf ((1, -8)))) (.node (.leaf ((0, -23))) (.leaf ((-1, 40))))) (.node (.node (.leaf ((1, -105))) (.leaf ((-1, 30)))) (.node (.leaf ((1, -13))) (.leaf ((0, -7)))))))) (.node (.node (.node (.node (.node (.leaf ((1, -97))) (.leaf ((-1, 98)))) (.node (.leaf ((1, -108))) (.leaf ((-1, 75))))) (.node (.node (.leaf ((1, -79))) (.leaf ((1, -82)))) (.node (.leaf ((1, -72))) (.leaf ((-1, 55)))))) (.node (.node (.node (.leaf ((-1, 97))) (.leaf ((-1, 0)))) (.node (.leaf ((1, -12))) (.leaf ((-1, 77))))) (.node (.node (.leaf ((-1, 79))) (.leaf ((1, -87)))) (.node (.leaf ((1, -50))) (.leaf ((-1, 106))))))) (.node (.node (.node (.node (.leaf ((-1, 94))) (.leaf ((-1, 34)))) (.node (.leaf ((-1, 6))) (.leaf ((0, -16))))) (.node (.node (.leaf ((1, -95))) (.leaf ((-1, 44)))) (.node (.leaf ((1, -27))) (.leaf ((-1, 88)))))) (.node (.node (.node (.leaf ((1, -94))) (.leaf ((1, -34)))) (.node (.leaf ((1, -6))) (.leaf ((1, -66))))) (.node (.node (.leaf ((-1, 95))) (.leaf ((1, -28)))) (.node (.leaf ((-1, 27))) (.leaf ((0, -22))))))))) (.node (.node (.node (.node (.node (.node (.leaf ((-1, 64))) (.leaf ((1, -35)))) (.node (.leaf ((1, -107))) (.leaf ((-1, 100))))) (.node (.node (.leaf ((1, -114))) (.leaf ((-1, 80)))) (.node (.leaf ((1, -20))) (.leaf ((-1, 49)))))) (.node (.node (.node (.leaf ((1, -64))) (.leaf ((1, -32)))) (.node (.leaf ((-1, 24))) (.leaf ((-1, 53))))) (.node (.node (.leaf ((1, -58))) (.leaf ((-1, 52)))) (.node (.leaf ((1, -104))) (.leaf ((-1, 112))))))) (.node (.node (.node (.node (.leaf ((1, -60))) (.leaf ((1, -16)))) (.node (.leaf ((0, -13))) (.leaf ((1, -2))))) (.node (.node (.leaf ((1, -115))) (.leaf ((0, -5)))) (.node (.leaf ((-1, 1))) (.leaf ((1, -69)))))) (.node (.node (.node (.leaf ((-1, 60))) (.leaf ((-1, 16)))) (.node (.leaf ((0, 13))) (.leaf ((0, -15))))) (.node (.node (.leaf ((-1, 115))) (.leaf ((-1, 7)))) (.node (.leaf ((1, -1))) (.leaf ((-1, 84)))))))) (.node (.node (.node (.node (.node (.leaf ((-1, 51))) (.leaf ((1, -5)))) (.node (.leaf ((0, 18))) (.leaf ((-1, 25))))) (.node (.node (.leaf ((1, -19))) (.leaf ((-1, 36)))) (.node (.leaf ((0, 14))) (.leaf ((-1, 23)))))) (.node (.node (.node (.leaf ((1, -51))) (.leaf ((1, -38)))) (.node (.leaf ((0, -18))) (.leaf ((1, -31))))) (.node (.node (.leaf ((-1, 19))) (.leaf ((1, -41)))) (.node (.leaf ((-1, 9))) (.leaf ((0, 8))))))) (.node (.node (.node (.node (.leaf ((-1, 111))) (.leaf ((-1, 10)))) (.node (.leaf ((-1, 42))) (.leaf ((-1, 62))))) (.node (.node (.leaf ((-1, 45))) (.leaf ((1, -81)))) (.node (.leaf ((1, -21))) (.leaf ((0, -21)))))) (.node (.node (.node (.leaf ((1, -111))) (.leaf ((1, -10)))) (.node (.leaf ((1, -42))) (.leaf ((-1, 39))))) (.node (.node (.leaf ((1, -45))) (.leaf ((0, 19)))) (.node (.leaf ((-1, 21))) (.leaf ((1, -18)))))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf ((-1, 113))) (.leaf ((-1, 57)))) (.node (.leaf ((1, -91))) (.leaf ((0, 17))))) (.node (.node (.leaf ((1, -67))) (.leaf ((1, -76)))) (.node (.leaf ((-1, 59))) (.leaf ((0, 9)))))) (.node (.node (.node (.leaf ((-1, 83))) (.leaf ((1, -102)))) (.node (.leaf ((1, -89))) (.leaf ((0, 24))))) (.node (.node (.leaf ((-1, 65))) (.leaf ((-1, 63)))) (.node (.leaf ((1, -85))) (.leaf ((0, 20))))))) (.node (.node (.node (.node (.leaf ((1, -70))) (.leaf ((-1, 8)))) (.node (.leaf ((0, 12))) (.leaf ((-1, 14))))) (.node (.node (.leaf ((1, -46))) (.leaf ((1, -3)))) (.node (.leaf ((1, -29))) (.leaf ((-1, 33)))))) (.node (.node (.node (.leaf ((-1, 70))) (.leaf ((0, 11)))) (.node (.leaf ((0, -12))) (.leaf ((1, -40))))) (.node (.node (.leaf ((-1, 46))) (.leaf ((1, -30)))) (.node (.leaf ((-1, 29))) (.leaf ((0, 7)))))))) (.node (.node (.node (.node (.node (.leaf ((1, -54))) (.leaf ((1, -98)))) (.node (.leaf ((-1, 12))) (.leaf ((1, -75))))) (.node (.node (.leaf ((-1, 96))) (.leaf ((-1, 82)))) (.node (.leaf ((-1, 72))) (.leaf ((1, -55)))))) (.node (.node (.node (.leaf ((-1, 54))) (.leaf ((1, 0)))) (.node (.leaf ((-1, 108))) (.leaf ((1, -77))))) (.node (.node (.leaf ((1, -96))) (.leaf ((-1, 87)))) (.node (.leaf ((-1, 50))) (.leaf ((1, -106))))))) (.node (.node (.node (.node (.leaf ((-1, 90))) (.leaf ((1, -4)))) (.node (.leaf ((1, -22))) (.leaf ((1, -84))))) (.node (.node (.leaf ((1, -103))) (.leaf ((0, 15)))) (.node (.leaf ((-1, 11))) (.leaf ((1, -7)))))) (.node (.node (.node (.leaf ((1, -90))) (.leaf ((-1, 4)))) (.node (.leaf ((-1, 22))) (.leaf ((0, 5))))) (.node (.node (.leaf ((-1, 103))) (.leaf ((-1, 69)))) (.node (.leaf ((1, -11))) (.leaf ((-1, 2))))))))) (.node (.node (.node (.node (.node (.node (.leaf ((1, -61))) (.leaf ((-1, 35)))) (.node (.leaf ((-1, 107))) (.leaf ((1, -100))))) (.node (.node (.leaf ((-1, 58))) (.leaf ((1, -80)))) (.node (.leaf ((-1, 20))) (.leaf ((1, -49)))))) (.node (.node (.node (.leaf ((-1, 61))) (.leaf ((-1, 32)))) (.node (.leaf ((1, -24))) (.leaf ((1, -53))))) (.node (.node (.leaf ((-1, 114))) (.leaf ((1, -52)))) (.node (.leaf ((-1, 104))) (.leaf ((1, -112))))))) (.node (.node (.node (.node (.leaf ((1, -92))) (.leaf ((1, -15)))) (.node (.leaf ((1, -26))) (.leaf ((-1, 18))))) (.node (.node (.leaf ((-1, 101))) (.leaf ((1, -39)))) (.node (.leaf ((-1, 37))) (.leaf ((0, -19)))))) (.node (.node (.node (.leaf ((-1, 92))) (.leaf ((-1, 15)))) (.node (.leaf ((-1, 26))) (.leaf ((-1, 81))))) (.node (.node (.leaf ((1, -101))) (.leaf ((0, 21)))) (.node (.leaf ((1, -37))) (.leaf ((1, -62)))))))) (.node (.node (.node (.node (.node (.leaf ((-1, 86))) (.leaf ((-1, 5)))) (.node (.leaf ((0, 27))) (.leaf ((1, -25))))) (.node (.node (.leaf ((-1, 110))) (.leaf ((1, -36)))) (.node (.leaf ((1, -9))) (.leaf ((1, -23)))))) (.node (.node (.node (.leaf ((1, -86))) (.leaf ((-1, 38)))) (.node (.leaf ((0, -27))) (.leaf ((-1, 31))))) (.node (.node (.leaf ((1, -110))) (.leaf ((-1, 41)))) (.node (.leaf ((0, -14))) (.leaf ((0, -8))))))) (.node (.node (.node (.node (.leaf ((-1, 17))) (.leaf ((0, -6)))) (.node (.leaf ((0, 29))) (.leaf ((0, 22))))) (.node (.node (.leaf ((-1, 56))) (.leaf ((-1, 66)))) (.node (.leaf ((0, 10))) (.leaf ((-1, 28)))))) (.node (.node (.node (.leaf ((1, -17))) (.leaf ((0, 6)))) (.node (.leaf ((0, -29))) (.leaf ((1, -44))))) (.node (.node (.leaf ((1, -56))) (.leaf ((1, -88)))) (.node (.leaf ((0, -10))) (.leaf ((0, 16))))))))))
  extraB := .node (.node (.node (.node (.leaf ((0, 31))) (.leaf ((0, 26)))) (.node (.leaf ((0, 30))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 47))) (.leaf ((0, 0)))) (.node (.leaf ((1, -74))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((1, -78))) (.leaf ((0, 0)))) (.node (.leaf ((1, -73))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 43))) (.leaf ((0, 0)))) (.node (.leaf ((-1, 48))) (.leaf ((0, 0))))))
  extraP := .node (.node (.node (.leaf ((-1, 71))) (.leaf ((-1, 99)))) (.node (.leaf ((0, 28))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -99))) (.leaf ((0, -28)))) (.node (.leaf ((1, -71))) (.leaf ((0, 0)))))
  extraQ := .node (.node (.node (.leaf ((1, -68))) (.leaf ((0, -25)))) (.node (.leaf ((-1, 93))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 68))) (.leaf ((0, 25)))) (.node (.leaf ((1, -93))) (.leaf ((0, 0)))))
  invSlot := .node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (221)) (.leaf (7))) (.node (.leaf (262)) (.leaf (0)))) (.node (.node (.leaf (158)) (.leaf (0))) (.node (.leaf (93)) (.leaf (0))))) (.node (.node (.node (.leaf (127)) (.leaf (0))) (.node (.leaf (245)) (.leaf (0)))) (.node (.node (.leaf (94)) (.leaf (0))) (.node (.leaf (21)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (187)) (.leaf (144))) (.node (.leaf (29)) (.leaf (0)))) (.node (.node (.leaf (75)) (.leaf (0))) (.node (.leaf (151)) (.leaf (0))))) (.node (.node (.node (.leaf (273)) (.leaf (0))) (.node (.leaf (76)) (.leaf (0)))) (.node (.node (.leaf (50)) (.leaf (0))) (.node (.leaf (25)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (90)) (.leaf (12))) (.node (.leaf (164)) (.leaf (0)))) (.node (.node (.leaf (254)) (.leaf (0))) (.node (.leaf (184)) (.leaf (0))))) (.node (.node (.node (.leaf (86)) (.leaf (0))) (.node (.leaf (34)) (.leaf (0)))) (.node (.node (.leaf (116)) (.leaf (0))) (.node (.leaf (206)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (79)) (.leaf (39))) (.node (.leaf (133)) (.leaf (0)))) (.node (.node (.leaf (156)) (.leaf (0))) (.node (.leaf (57)) (.leaf (0))))) (.node (.node (.node (.leaf (202)) (.leaf (0))) (.node (.leaf (201)) (.leaf (0)))) (.node (.node (.leaf (220)) (.leaf (0))) (.node (.leaf (266)) (.leaf (0)))))))) (.node (.node (.node (.node (.node (.node (.leaf (225)) (.leaf (13))) (.node (.leaf (257)) (.leaf (0)))) (.node (.node (.leaf (200)) (.leaf (0))) (.node (.leaf (91)) (.leaf (0))))) (.node (.node (.node (.leaf (119)) (.leaf (0))) (.node (.leaf (55)) (.leaf (0)))) (.node (.node (.leaf (41)) (.leaf (0))) (.node (.leaf (35)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (285)) (.leaf (244))) (.node (.leaf (28)) (.leaf (0)))) (.node (.node (.leaf (185)) (.leaf (0))) (.node (.leaf (78)) (.leaf (0))))) (.node (.node (.node (.leaf (269)) (.leaf (0))) (.node (.leaf (142)) (.leaf (0)))) (.node (.node (.leaf (251)) (.leaf (0))) (.node (.leaf (271)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (193)) (.leaf (132))) (.node (.leaf (23)) (.leaf (0)))) (.node (.node (.leaf (77)) (.leaf (0))) (.node (.leaf (140)) (.leaf (0))))) (.node (.node (.node (.leaf (252)) (.leaf (0))) (.node (.leaf (253)) (.leaf (0)))) (.node (.node (.leaf (5)) (.leaf (0))) (.node (.leaf (175)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (143)) (.leaf (51))) (.node (.leaf (145)) (.leaf (0)))) (.node (.node (.leaf (150)) (.leaf (0))) (.node (.leaf (117)) (.leaf (0))))) (.node (.node (.node (.leaf (92)) (.leaf (0))) (.node (.leaf (203)) (.leaf (0)))) (.node (.node (.leaf (9)) (.leaf (0))) (.node (.leaf (165)) (.leaf (0))))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf (249)) (.leaf (236))) (.node (.leaf (161)) (.leaf (0)))) (.node (.node (.leaf (84)) (.leaf (0))) (.node (.leaf (82)) (.leaf (0))))) (.node (.node (.node (.leaf (89)) (.leaf (0))) (.node (.leaf (68)) (.leaf (0)))) (.node (.node (.leaf (223)) (.leaf (0))) (.node (.leaf (47)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (72)) (.leaf (115))) (.node (.leaf (11)) (.leaf (0)))) (.node (.node (.leaf (188)) (.leaf (0))) (.node (.leaf (216)) (.leaf (0))))) (.node (.node (.node (.leaf (279)) (.leaf (0))) (.node (.leaf (137)) (.leaf (0)))) (.node (.node (.leaf (10)) (.leaf (0))) (.node (.leaf (101)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (173)) (.leaf (37))) (.node (.leaf (205)) (.leaf (0)))) (.node (.node (.leaf (98)) (.leaf (0))) (.node (.leaf (147)) (.leaf (0))))) (.node (.node (.node (.leaf (240)) (.leaf (0))) (.node (.leaf (148)) (.leaf (0)))) (.node (.node (.leaf (179)) (.leaf (0))) (.node (.leaf (2)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (256)) (.leaf (242))) (.node (.leaf (195)) (.leaf (0)))) (.node (.node (.leaf (167)) (.leaf (0))) (.node (.leaf (263)) (.leaf (0))))) (.node (.node (.node (.leaf (141)) (.leaf (0))) (.node (.leaf (154)) (.leaf (0)))) (.node (.node (.leaf (280)) (.leaf (0))) (.node (.leaf (162)) (.leaf (0)))))))) (.node (.node (.node (.node (.node (.node (.leaf (153)) (.leaf (27))) (.node (.leaf (163)) (.leaf (0)))) (.node (.node (.leaf (138)) (.leaf (0))) (.node (.leaf (239)) (.leaf (0))))) (.node (.node (.node (.leaf (204)) (.leaf (0))) (.node (.leaf (243)) (.leaf (0)))) (.node (.node (.leaf (272)) (.leaf (0))) (.node (.leaf (26)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (71)) (.leaf (85))) (.node (.leaf (53)) (.leaf (0)))) (.node (.node (.leaf (146)) (.leaf (0))) (.node (.leaf (172)) (.leaf (0))))) (.node (.node (.node (.leaf (149)) (.leaf (0))) (.node (.leaf (69)) (.leaf (0)))) (.node (.node (.leaf (18)) (.leaf (0))) (.node (.leaf (160)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (190)) (.leaf (194))) (.node (.leaf (191)) (.leaf (0)))) (.node (.node (.leaf (83)) (.leaf (0))) (.node (.leaf (166)) (.leaf (0))))) (.node (.node (.node (.leaf (208)) (.leaf (0))) (.node (.leaf (157)) (.leaf (0)))) (.node (.node (.leaf (63)) (.leaf (0))) (.node (.leaf (281)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (247)) (.leaf (0))) (.node (.leaf (114)) (.leaf (0)))) (.node (.node (.leaf (217)) (.leaf (0))) (.node (.leaf (178)) (.leaf (0))))) (.node (.node (.node (.leaf (152)) (.leaf (0))) (.node (.leaf (99)) (.leaf (0)))) (.node (.node (.leaf (100)) (.leaf (0))) (.node (.leaf (250)) (.leaf (0)))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (159)) (.leaf (181))) (.node (.leaf (197)) (.leaf (0)))) (.node (.node (.leaf (125)) (.leaf (0))) (.node (.leaf (230)) (.leaf (0))))) (.node (.node (.node (.leaf (136)) (.leaf (0))) (.node (.leaf (66)) (.leaf (0)))) (.node (.node (.leaf (268)) (.leaf (0))) (.node (.leaf (228)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (207)) (.leaf (61))) (.node (.leaf (65)) (.leaf (0)))) (.node (.node (.leaf (108)) (.leaf (0))) (.node (.leaf (222)) (.leaf (0))))) (.node (.node (.node (.leaf (87)) (.leaf (0))) (.node (.leaf (186)) (.leaf (0)))) (.node (.node (.leaf (96)) (.leaf (0))) (.node (.leaf (274)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (102)) (.leaf (60))) (.node (.leaf (0)) (.leaf (0)))) (.node (.node (.leaf (38)) (.leaf (0))) (.node (.leaf (215)) (.leaf (0))))) (.node (.node (.node (.leaf (235)) (.leaf (0))) (.node (.leaf (42)) (.leaf (0)))) (.node (.node (.leaf (22)) (.leaf (0))) (.node (.leaf (177)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (260)) (.leaf (14))) (.node (.leaf (275)) (.leaf (0)))) (.node (.node (.leaf (130)) (.leaf (0))) (.node (.leaf (258)) (.leaf (0))))) (.node (.node (.node (.leaf (169)) (.leaf (0))) (.node (.leaf (155)) (.leaf (0)))) (.node (.node (.leaf (33)) (.leaf (0))) (.node (.leaf (52)) (.leaf (0)))))))) (.node (.node (.node (.node (.node (.node (.leaf (111)) (.leaf (64))) (.node (.leaf (36)) (.leaf (0)))) (.node (.node (.leaf (139)) (.leaf (0))) (.node (.leaf (124)) (.leaf (0))))) (.node (.node (.node (.leaf (218)) (.leaf (0))) (.node (.leaf (30)) (.leaf (0)))) (.node (.node (.leaf (267)) (.leaf (0))) (.node (.leaf (97)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (264)) (.leaf (67))) (.node (.leaf (44)) (.leaf (0)))) (.node (.node (.leaf (214)) (.leaf (0))) (.node (.leaf (259)) (.leaf (0))))) (.node (.node (.node (.leaf (265)) (.leaf (0))) (.node (.leaf (109)) (.leaf (0)))) (.node (.node (.leaf (176)) (.leaf (0))) (.node (.leaf (196)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (70)) (.leaf (278))) (.node (.leaf (180)) (.leaf (0)))) (.node (.node (.leaf (231)) (.leaf (0))) (.node (.leaf (131)) (.leaf (0))))) (.node (.node (.node (.leaf (88)) (.leaf (0))) (.node (.leaf (168)) (.leaf (0)))) (.node (.node (.leaf (229)) (.leaf (0))) (.node (.leaf (32)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (248)) (.leaf (58))) (.node (.leaf (45)) (.leaf (0)))) (.node (.node (.leaf (171)) (.leaf (0))) (.node (.leaf (6)) (.leaf (0))))) (.node (.node (.node (.leaf (237)) (.leaf (0))) (.node (.leaf (54)) (.leaf (0)))) (.node (.node (.leaf (277)) (.leaf (0))) (.node (.leaf (17)) (.leaf (0))))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf (246)) (.leaf (80))) (.node (.leaf (213)) (.leaf (0)))) (.node (.node (.leaf (120)) (.leaf (0))) (.node (.leaf (198)) (.leaf (0))))) (.node (.node (.node (.leaf (74)) (.leaf (0))) (.node (.leaf (8)) (.leaf (0)))) (.node (.node (.leaf (62)) (.leaf (0))) (.node (.leaf (129)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (209)) (.leaf (40))) (.node (.leaf (283)) (.leaf (0)))) (.node (.node (.leaf (105)) (.leaf (0))) (.node (.leaf (183)) (.leaf (0))))) (.node (.node (.node (.leaf (95)) (.leaf (0))) (.node (.leaf (118)) (.leaf (0)))) (.node (.node (.leaf (3)) (.leaf (0))) (.node (.leaf (270)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (255)) (.leaf (20))) (.node (.leaf (113)) (.leaf (0)))) (.node (.node (.leaf (110)) (.leaf (0))) (.node (.leaf (233)) (.leaf (0))))) (.node (.node (.node (.leaf (238)) (.leaf (0))) (.node (.leaf (106)) (.leaf (0)))) (.node (.node (.leaf (211)) (.leaf (0))) (.node (.leaf (49)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (170)) (.leaf (1))) (.node (.leaf (59)) (.leaf (0)))) (.node (.node (.leaf (123)) (.leaf (0))) (.node (.leaf (226)) (.leaf (0))))) (.node (.node (.node (.leaf (134)) (.leaf (0))) (.node (.leaf (15)) (.leaf (0)))) (.node (.node (.leaf (234)) (.leaf (0))) (.node (.leaf (219)) (.leaf (0)))))))) (.node (.node (.node (.node (.node (.node (.leaf (73)) (.leaf (282))) (.node (.leaf (174)) (.leaf (0)))) (.node (.node (.leaf (31)) (.leaf (0))) (.node (.leaf (121)) (.leaf (0))))) (.node (.node (.node (.leaf (192)) (.leaf (0))) (.node (.leaf (16)) (.leaf (0)))) (.node (.node (.leaf (227)) (.leaf (0))) (.node (.leaf (19)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (276)) (.leaf (24))) (.node (.leaf (4)) (.leaf (0)))) (.node (.node (.leaf (232)) (.leaf (0))) (.node (.leaf (46)) (.leaf (0))))) (.node (.node (.node (.leaf (122)) (.leaf (0))) (.node (.leaf (104)) (.leaf (0)))) (.node (.node (.leaf (48)) (.leaf (0))) (.node (.leaf (212)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (241)) (.leaf (43))) (.node (.leaf (81)) (.leaf (0)))) (.node (.node (.leaf (199)) (.leaf (0))) (.node (.leaf (107)) (.leaf (0))))) (.node (.node (.node (.leaf (284)) (.leaf (0))) (.node (.leaf (135)) (.leaf (0)))) (.node (.node (.leaf (128)) (.leaf (0))) (.node (.leaf (189)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (224)) (.leaf (0))) (.node (.leaf (56)) (.leaf (0)))) (.node (.node (.leaf (182)) (.leaf (0))) (.node (.leaf (210)) (.leaf (0))))) (.node (.node (.node (.leaf (103)) (.leaf (0))) (.node (.leaf (126)) (.leaf (0)))) (.node (.node (.leaf (261)) (.leaf (0))) (.node (.leaf (112)) (.leaf (0))))))))))
theorem coreSpec_10_1_1_ok : checkCoreSpec coreSpec_10_1_1 = true := by decide

def coreSpec_10_1_2 : CoreSpec where
  h0 := 10
  r_eff := 1
  e := 2
  L_max := 125
  core := .node (.node (.node (.node (.node (.node (.node (.node (.leaf ((0, 27))) (.leaf ((1, -96)))) (.node (.leaf ((1, -24))) (.leaf ((-1, 86))))) (.node (.node (.leaf ((-1, 17))) (.leaf ((-1, 114)))) (.node (.leaf ((1, -54))) (.leaf ((-1, 124)))))) (.node (.node (.node (.leaf ((-1, 61))) (.leaf ((-1, 79)))) (.node (.leaf ((1, -19))) (.leaf ((1, -81))))) (.node (.node (.leaf ((-1, 0))) (.leaf ((1, -99)))) (.node (.leaf ((1, -104))) (.leaf ((0, -31))))))) (.node (.node (.node (.node (.leaf ((1, -73))) (.leaf ((0, -11)))) (.node (.leaf ((-1, 63))) (.leaf ((1, -14))))) (.node (.node (.leaf ((1, -55))) (.leaf ((-1, 3)))) (.node (.leaf ((-1, 13))) (.leaf ((1, -33)))))) (.node (.node (.node (.leaf ((-1, 73))) (.leaf ((1, -8)))) (.node (.leaf ((1, -63))) (.leaf ((-1, 40))))) (.node (.node (.leaf ((-1, 55))) (.leaf ((-1, 30)))) (.node (.leaf ((1, -13))) (.leaf ((0, -7)))))))) (.node (.node (.node (.node (.node (.leaf ((1, -101))) (.leaf ((1, -117)))) (.node (.leaf ((1, -20))) (.leaf ((1, -112))))) (.node (.node (.leaf ((1, -111))) (.leaf ((-1, 89)))) (.node (.leaf ((-1, 72))) (.leaf ((0, -30)))))) (.node (.node (.node (.leaf ((-1, 101))) (.leaf ((-1, 87)))) (.node (.leaf ((1, -107))) (.leaf ((1, -67))))) (.node (.node (.leaf ((-1, 111))) (.leaf ((-1, 122)))) (.node (.leaf ((-1, 105))) (.leaf ((0, -22))))))) (.node (.node (.node (.node (.leaf ((-1, 48))) (.leaf ((-1, 34)))) (.node (.leaf ((-1, 6))) (.leaf ((0, -16))))) (.node (.node (.leaf ((1, -109))) (.leaf ((-1, 44)))) (.node (.leaf ((1, -27))) (.leaf ((-1, 106)))))) (.node (.node (.node (.leaf ((1, -48))) (.leaf ((1, -34)))) (.node (.leaf ((1, -6))) (.leaf ((1, -83))))) (.node (.node (.leaf ((-1, 109))) (.leaf ((1, -28)))) (.node (.leaf ((-1, 27))) (.leaf ((0, -23))))))))) (.node (.node (.node (.node (.node (.node (.leaf ((-1, 91))) (.leaf ((-1, 57)))) (.node (.leaf ((1, -118))) (.leaf ((1, -119))))) (.node (.node (.leaf ((1, -102))) (.leaf ((1, -53)))) (.node (.leaf ((1, -115))) (.leaf ((-1, 77)))))) (.node (.node (.node (.leaf ((1, -91))) (.leaf ((-1, 64)))) (.node (.leaf ((-1, 58))) (.leaf ((1, -32))))) (.node (.node (.leaf ((1, -35))) (.leaf ((-1, 97)))) (.node (.leaf ((-1, 121))) (.leaf ((-1, 100))))))) (.node (.node (.node (.node (.leaf ((1, -43))) (.leaf ((1, -16)))) (.node (.leaf ((-1, 49))) (.leaf ((1, -2))))) (.node (.node (.leaf ((-1, 116))) (.leaf ((0, -5)))) (.node (.leaf ((-1, 1))) (.leaf ((1, -93)))))) (.node (.node (.node (.leaf ((-1, 43))) (.leaf ((-1, 16)))) (.node (.leaf ((1, -49))) (.leaf ((0, -15))))) (.node (.node (.leaf ((1, -116))) (.leaf ((-1, 7)))) (.node (.leaf ((1, -1))) (.leaf ((-1, 108)))))))) (.node (.node (.node (.node (.node (.leaf ((1, -46))) (.leaf ((1, -5)))) (.node (.leaf ((1, -113))) (.leaf ((-1, 25))))) (.node (.node (.leaf ((-1, 120))) (.leaf ((-1, 36)))) (.node (.leaf ((0, 14))) (.leaf ((-1, 23)))))) (.node (.node (.node (.leaf ((-1, 46))) (.leaf ((1, -38)))) (.node (.leaf ((-1, 113))) (.leaf ((1, -31))))) (.node (.node (.leaf ((1, -120))) (.leaf ((1, -41)))) (.node (.leaf ((-1, 9))) (.leaf ((0, 8))))))) (.node (.node (.node (.node (.leaf ((0, -25))) (.leaf ((-1, 10)))) (.node (.leaf ((-1, 42))) (.leaf ((-1, 85))))) (.node (.node (.leaf ((-1, 103))) (.leaf ((1, -98)))) (.node (.leaf ((1, -21))) (.leaf ((0, -21)))))) (.node (.node (.node (.leaf ((0, 25))) (.leaf ((1, -10)))) (.node (.leaf ((1, -42))) (.leaf ((-1, 39))))) (.node (.node (.leaf ((1, -103))) (.leaf ((0, 13)))) (.node (.leaf ((-1, 21))) (.leaf ((1, -18)))))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf ((1, -61))) (.leaf ((-1, 96)))) (.node (.leaf ((-1, 24))) (.leaf ((1, -86))))) (.node (.node (.leaf ((1, -17))) (.leaf ((1, -114)))) (.node (.leaf ((-1, 54))) (.leaf ((1, -124)))))) (.node (.node (.node (.leaf ((0, -27))) (.leaf ((1, -79)))) (.node (.leaf ((-1, 19))) (.leaf ((-1, 81))))) (.node (.node (.leaf ((1, 0))) (.leaf ((-1, 99)))) (.node (.leaf ((-1, 104))) (.leaf ((0, 31))))))) (.node (.node (.node (.node (.leaf ((-1, 123))) (.leaf ((-1, 8)))) (.node (.leaf ((-1, 51))) (.leaf ((-1, 14))))) (.node (.node (.leaf ((1, -75))) (.leaf ((1, -3)))) (.node (.leaf ((1, -29))) (.leaf ((-1, 33)))))) (.node (.node (.node (.leaf ((1, -123))) (.leaf ((0, 11)))) (.node (.leaf ((1, -51))) (.leaf ((1, -40))))) (.node (.node (.leaf ((-1, 75))) (.leaf ((1, -30)))) (.node (.leaf ((-1, 29))) (.leaf ((0, 7)))))))) (.node (.node (.node (.node (.node (.leaf ((1, -65))) (.leaf ((-1, 117)))) (.node (.leaf ((-1, 107))) (.leaf ((-1, 112))))) (.node (.node (.leaf ((-1, 47))) (.leaf ((1, -89)))) (.node (.leaf ((1, -72))) (.leaf ((0, 30)))))) (.node (.node (.node (.leaf ((-1, 65))) (.leaf ((1, -87)))) (.node (.leaf ((-1, 20))) (.leaf ((-1, 67))))) (.node (.node (.leaf ((1, -47))) (.leaf ((1, -122)))) (.node (.leaf ((1, -105))) (.leaf ((0, 22))))))) (.node (.node (.node (.node (.leaf ((0, -29))) (.leaf ((1, -4)))) (.node (.leaf ((1, -22))) (.leaf ((1, -108))))) (.node (.node (.leaf ((-1, 110))) (.leaf ((0, 15)))) (.node (.leaf ((-1, 11))) (.leaf ((1, -7)))))) (.node (.node (.node (.leaf ((0, 29))) (.leaf ((-1, 4)))) (.node (.leaf ((-1, 22))) (.leaf ((0, 5))))) (.node (.node (.leaf ((1, -110))) (.leaf ((-1, 93)))) (.node (.leaf ((1, -11))) (.leaf ((-1, 2))))))))) (.node (.node (.node (.node (.node (.node (.leaf ((-1, 12))) (.leaf ((1, -57)))) (.node (.leaf ((-1, 118))) (.leaf ((-1, 119))))) (.node (.node (.leaf ((-1, 35))) (.leaf ((-1, 53)))) (.node (.leaf ((-1, 115))) (.leaf ((1, -77)))))) (.node (.node (.node (.leaf ((1, -12))) (.leaf ((1, -64)))) (.node (.leaf ((1, -58))) (.leaf ((-1, 32))))) (.node (.node (.leaf ((-1, 102))) (.leaf ((1, -97)))) (.node (.leaf ((1, -121))) (.leaf ((1, -100))))))) (.node (.node (.node (.node (.leaf ((-1, 82))) (.leaf ((1, -15)))) (.node (.leaf ((1, -26))) (.leaf ((-1, 18))))) (.node (.node (.leaf ((1, -95))) (.leaf ((1, -39)))) (.node (.leaf ((-1, 37))) (.leaf ((0, -13)))))) (.node (.node (.node (.leaf ((1, -82))) (.leaf ((-1, 15)))) (.node (.leaf ((-1, 26))) (.leaf ((-1, 98))))) (.node (.node (.leaf ((-1, 95))) (.leaf ((0, 21)))) (.node (.leaf ((1, -37))) (.leaf ((1, -85)))))))) (.node (.node (.node (.node (.node (.leaf ((-1, 80))) (.leaf ((-1, 5)))) (.node (.leaf ((1, -45))) (.leaf ((1, -25))))) (.node (.node (.leaf ((1, -74))) (.leaf ((1, -36)))) (.node (.leaf ((1, -9))) (.leaf ((1, -23)))))) (.node (.node (.node (.leaf ((1, -80))) (.leaf ((-1, 38)))) (.node (.leaf ((-1, 45))) (.leaf ((-1, 31))))) (.node (.node (.leaf ((-1, 74))) (.leaf ((-1, 41)))) (.node (.leaf ((0, -14))) (.leaf ((0, -8))))))) (.node (.node (.node (.node (.leaf ((0, -20))) (.leaf ((0, -6)))) (.node (.leaf ((1, -92))) (.leaf ((0, 23))))) (.node (.node (.leaf ((-1, 90))) (.leaf ((-1, 83)))) (.node (.leaf ((0, 10))) (.leaf ((-1, 28)))))) (.node (.node (.node (.leaf ((0, 20))) (.leaf ((0, 6)))) (.node (.leaf ((-1, 92))) (.leaf ((1, -44))))) (.node (.node (.leaf ((1, -90))) (.leaf ((1, -106)))) (.node (.leaf ((0, -10))) (.leaf ((0, 16))))))))))
  extraB := .node (.node (.node (.node (.node (.leaf ((0, 24))) (.leaf ((-1, 59)))) (.node (.leaf ((0, 28))) (.leaf ((0, 0))))) (.node (.node (.leaf ((0, 18))) (.leaf ((0, 0)))) (.node (.leaf ((-1, 52))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((-1, 60))) (.leaf ((0, 0)))) (.node (.leaf ((1, -76))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -94))) (.leaf ((0, 0)))) (.node (.leaf ((1, -69))) (.leaf ((0, 0))))))) (.node (.node (.node (.node (.leaf ((1, -84))) (.leaf ((0, 19)))) (.node (.leaf ((0, 26))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -88))) (.leaf ((0, 0)))) (.node (.leaf ((0, 17))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((-1, 70))) (.leaf ((0, 0)))) (.node (.leaf ((-1, 50))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 66))) (.leaf ((0, 0)))) (.node (.leaf ((1, -78))) (.leaf ((0, 0)))))))
  extraP := .node (.node (.node (.leaf ((-1, 71))) (.leaf ((-1, 62)))) (.node (.leaf ((0, -9))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -62))) (.leaf ((0, 9)))) (.node (.leaf ((1, -71))) (.leaf ((0, 0)))))
  extraQ := .node (.node (.node (.leaf ((1, -68))) (.leaf ((0, 12)))) (.node (.leaf ((-1, 56))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 68))) (.leaf ((0, -12)))) (.node (.leaf ((1, -56))) (.leaf ((0, 0)))))
  invSlot := .node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (221)) (.leaf (226))) (.node (.leaf (39)) (.leaf (0)))) (.node (.node (.leaf (158)) (.leaf (0))) (.node (.leaf (104)) (.leaf (0))))) (.node (.node (.node (.leaf (127)) (.leaf (60))) (.node (.leaf (191)) (.leaf (0)))) (.node (.node (.leaf (94)) (.leaf (0))) (.node (.leaf (87)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (187)) (.leaf (189))) (.node (.leaf (63)) (.leaf (0)))) (.node (.node (.leaf (75)) (.leaf (0))) (.node (.leaf (121)) (.leaf (0))))) (.node (.node (.node (.leaf (283)) (.leaf (0))) (.node (.leaf (181)) (.leaf (0)))) (.node (.node (.leaf (83)) (.leaf (0))) (.node (.leaf (16)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (190)) (.leaf (206))) (.node (.leaf (27)) (.leaf (0)))) (.node (.node (.leaf (254)) (.leaf (0))) (.node (.leaf (126)) (.leaf (0))))) (.node (.node (.node (.leaf (278)) (.leaf (133))) (.node (.leaf (161)) (.leaf (0)))) (.node (.node (.leaf (285)) (.leaf (0))) (.node (.leaf (163)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (29)) (.leaf (20))) (.node (.leaf (174)) (.leaf (0)))) (.node (.node (.leaf (156)) (.leaf (0))) (.node (.leaf (107)) (.leaf (0))))) (.node (.node (.node (.leaf (202)) (.leaf (0))) (.node (.leaf (135)) (.leaf (0)))) (.node (.node (.leaf (281)) (.leaf (0))) (.node (.leaf (288)) (.leaf (0)))))))) (.node (.node (.node (.node (.node (.node (.leaf (297)) (.leaf (209))) (.node (.leaf (271)) (.leaf (0)))) (.node (.node (.leaf (200)) (.leaf (0))) (.node (.leaf (32)) (.leaf (0))))) (.node (.node (.node (.leaf (119)) (.leaf (86))) (.node (.leaf (61)) (.leaf (0)))) (.node (.node (.leaf (6)) (.leaf (0))) (.node (.leaf (74)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (30)) (.leaf (178))) (.node (.leaf (262)) (.leaf (0)))) (.node (.node (.leaf (185)) (.leaf (0))) (.node (.leaf (233)) (.leaf (0))))) (.node (.node (.node (.leaf (228)) (.leaf (0))) (.node (.leaf (106)) (.leaf (0)))) (.node (.node (.leaf (293)) (.leaf (0))) (.node (.leaf (21)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (269)) (.leaf (164))) (.node (.leaf (193)) (.leaf (0)))) (.node (.node (.leaf (77)) (.leaf (0))) (.node (.leaf (198)) (.leaf (0))))) (.node (.node (.node (.leaf (244)) (.leaf (114))) (.node (.leaf (66)) (.leaf (0)))) (.node (.node (.leaf (96)) (.leaf (0))) (.node (.leaf (130)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (143)) (.leaf (116))) (.node (.leaf (34)) (.leaf (0)))) (.node (.node (.leaf (150)) (.leaf (0))) (.node (.leaf (183)) (.leaf (0))))) (.node (.node (.node (.leaf (92)) (.leaf (0))) (.node (.leaf (118)) (.leaf (0)))) (.node (.node (.leaf (277)) (.leaf (0))) (.node (.leaf (24)) (.leaf (0))))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf (249)) (.leaf (144))) (.node (.leaf (266)) (.leaf (0)))) (.node (.node (.leaf (19)) (.leaf (0))) (.node (.leaf (155)) (.leaf (0))))) (.node (.node (.node (.leaf (303)) (.leaf (52))) (.node (.leaf (205)) (.leaf (0)))) (.node (.node (.leaf (223)) (.leaf (0))) (.node (.leaf (37)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (207)) (.leaf (59))) (.node (.leaf (79)) (.leaf (0)))) (.node (.node (.leaf (188)) (.leaf (0))) (.node (.leaf (215)) (.leaf (0))))) (.node (.node (.node (.leaf (282)) (.leaf (0))) (.node (.leaf (225)) (.leaf (0)))) (.node (.node (.leaf (276)) (.leaf (0))) (.node (.leaf (72)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (173)) (.leaf (148))) (.node (.leaf (257)) (.leaf (0)))) (.node (.node (.leaf (68)) (.leaf (0))) (.node (.leaf (230)) (.leaf (0))))) (.node (.node (.node (.leaf (15)) (.leaf (195))) (.node (.leaf (58)) (.leaf (0)))) (.node (.node (.leaf (286)) (.leaf (0))) (.node (.leaf (56)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (241)) (.leaf (46))) (.node (.leaf (243)) (.leaf (0)))) (.node (.node (.leaf (167)) (.leaf (0))) (.node (.leaf (222)) (.leaf (0))))) (.node (.node (.node (.leaf (141)) (.leaf (0))) (.node (.leaf (186)) (.leaf (0)))) (.node (.node (.leaf (298)) (.leaf (0))) (.node (.leaf (292)) (.leaf (0)))))))) (.node (.node (.node (.node (.node (.node (.leaf (153)) (.leaf (175))) (.node (.leaf (23)) (.leaf (0)))) (.node (.node (.leaf (138)) (.leaf (0))) (.node (.leaf (81)) (.leaf (0))))) (.node (.node (.node (.leaf (204)) (.leaf (99))) (.node (.leaf (196)) (.leaf (0)))) (.node (.node (.leaf (28)) (.leaf (0))) (.node (.leaf (73)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (0)) (.leaf (177))) (.node (.leaf (128)) (.leaf (0)))) (.node (.node (.leaf (210)) (.leaf (0))) (.node (.leaf (35)) (.leaf (0))))) (.node (.node (.node (.leaf (49)) (.leaf (0))) (.node (.leaf (168)) (.leaf (0)))) (.node (.node (.leaf (147)) (.leaf (0))) (.node (.leaf (213)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (273)) (.leaf (2))) (.node (.leaf (261)) (.leaf (0)))) (.node (.node (.leaf (64)) (.leaf (0))) (.node (.leaf (124)) (.leaf (0))))) (.node (.node (.node (.leaf (274)) (.leaf (9))) (.node (.leaf (54)) (.leaf (0)))) (.node (.node (.leaf (301)) (.leaf (0))) (.node (.leaf (272)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (247)) (.leaf (69))) (.node (.leaf (112)) (.leaf (0)))) (.node (.node (.leaf (217)) (.leaf (0))) (.node (.leaf (26)) (.leaf (0))))) (.node (.node (.node (.leaf (152)) (.leaf (0))) (.node (.leaf (109)) (.leaf (0)))) (.node (.node (.leaf (101)) (.leaf (0))) (.node (.leaf (57)) (.leaf (0)))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (159)) (.leaf (289))) (.node (.leaf (41)) (.leaf (0)))) (.node (.node (.leaf (125)) (.leaf (0))) (.node (.leaf (201)) (.leaf (0))))) (.node (.node (.node (.leaf (136)) (.leaf (45))) (.node (.leaf (84)) (.leaf (0)))) (.node (.node (.leaf (10)) (.leaf (0))) (.node (.leaf (22)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (245)) (.leaf (280))) (.node (.leaf (18)) (.leaf (0)))) (.node (.node (.leaf (108)) (.leaf (0))) (.node (.leaf (184)) (.leaf (0))))) (.node (.node (.node (.leaf (17)) (.leaf (0))) (.node (.leaf (25)) (.leaf (0)))) (.node (.node (.leaf (290)) (.leaf (0))) (.node (.leaf (296)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (102)) (.leaf (192))) (.node (.leaf (220)) (.leaf (0)))) (.node (.node (.leaf (80)) (.leaf (0))) (.node (.leaf (93)) (.leaf (0))))) (.node (.node (.node (.leaf (291)) (.leaf (67))) (.node (.leaf (98)) (.leaf (0)))) (.node (.node (.leaf (89)) (.leaf (0))) (.node (.leaf (97)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (229)) (.leaf (51))) (.node (.leaf (176)) (.leaf (0)))) (.node (.node (.leaf (50)) (.leaf (0))) (.node (.leaf (151)) (.leaf (0))))) (.node (.node (.node (.leaf (169)) (.leaf (0))) (.node (.leaf (76)) (.leaf (0)))) (.node (.node (.leaf (212)) (.leaf (0))) (.node (.leaf (259)) (.leaf (0)))))))) (.node (.node (.node (.node (.node (.node (.leaf (111)) (.leaf (11))) (.node (.leaf (145)) (.leaf (0)))) (.node (.node (.leaf (139)) (.leaf (0))) (.node (.leaf (203)) (.leaf (0))))) (.node (.node (.node (.leaf (218)) (.leaf (160))) (.node (.leaf (36)) (.leaf (0)))) (.node (.node (.leaf (53)) (.leaf (0))) (.node (.leaf (267)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (265)) (.leaf (219))) (.node (.leaf (43)) (.leaf (0)))) (.node (.node (.leaf (214)) (.leaf (0))) (.node (.leaf (140)) (.leaf (0))))) (.node (.node (.node (.leaf (240)) (.leaf (0))) (.node (.leaf (253)) (.leaf (0)))) (.node (.node (.leaf (88)) (.leaf (0))) (.node (.leaf (263)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (260)) (.leaf (47))) (.node (.leaf (149)) (.leaf (0)))) (.node (.node (.leaf (231)) (.leaf (0))) (.node (.leaf (91)) (.leaf (0))))) (.node (.node (.node (.leaf (252)) (.leaf (180))) (.node (.leaf (194)) (.leaf (0)))) (.node (.node (.leaf (40)) (.leaf (0))) (.node (.leaf (82)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (248)) (.leaf (236))) (.node (.leaf (62)) (.leaf (0)))) (.node (.node (.leaf (171)) (.leaf (0))) (.node (.leaf (78)) (.leaf (0))))) (.node (.node (.node (.leaf (237)) (.leaf (0))) (.node (.leaf (142)) (.leaf (0)))) (.node (.node (.leaf (295)) (.leaf (0))) (.node (.leaf (55)) (.leaf (0))))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf (246)) (.leaf (7))) (.node (.leaf (227)) (.leaf (0)))) (.node (.node (.leaf (120)) (.leaf (0))) (.node (.leaf (154)) (.leaf (0))))) (.node (.node (.node (.leaf (235)) (.leaf (197))) (.node (.leaf (44)) (.leaf (0)))) (.node (.node (.leaf (71)) (.leaf (0))) (.node (.leaf (12)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (256)) (.leaf (129))) (.node (.leaf (234)) (.leaf (0)))) (.node (.node (.leaf (105)) (.leaf (0))) (.node (.leaf (211)) (.leaf (0))))) (.node (.node (.node (.leaf (13)) (.leaf (0))) (.node (.leaf (48)) (.leaf (0)))) (.node (.node (.leaf (1)) (.leaf (0))) (.node (.leaf (146)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (255)) (.leaf (279))) (.node (.leaf (251)) (.leaf (0)))) (.node (.node (.leaf (110)) (.leaf (0))) (.node (.leaf (65)) (.leaf (0))))) (.node (.node (.node (.leaf (238)) (.leaf (38))) (.node (.leaf (132)) (.leaf (0)))) (.node (.node (.leaf (162)) (.leaf (0))) (.node (.leaf (300)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (170)) (.leaf (113))) (.node (.leaf (4)) (.leaf (0)))) (.node (.node (.leaf (123)) (.leaf (0))) (.node (.leaf (216)) (.leaf (0))))) (.node (.node (.node (.leaf (134)) (.leaf (0))) (.node (.leaf (137)) (.leaf (0)))) (.node (.node (.leaf (270)) (.leaf (0))) (.node (.leaf (100)) (.leaf (0)))))))) (.node (.node (.node (.node (.node (.node (.leaf (302)) (.leaf (275))) (.node (.leaf (208)) (.leaf (0)))) (.node (.node (.leaf (33)) (.leaf (0))) (.node (.leaf (85)) (.leaf (0))))) (.node (.node (.node (.leaf (287)) (.leaf (42))) (.node (.leaf (70)) (.leaf (0)))) (.node (.node (.leaf (90)) (.leaf (0))) (.node (.leaf (268)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (264)) (.leaf (242))) (.node (.leaf (179)) (.leaf (0)))) (.node (.node (.leaf (232)) (.leaf (0))) (.node (.leaf (166)) (.leaf (0))))) (.node (.node (.node (.leaf (122)) (.leaf (0))) (.node (.leaf (157)) (.leaf (0)))) (.node (.node (.leaf (5)) (.leaf (0))) (.node (.leaf (299)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (31)) (.leaf (95))) (.node (.leaf (165)) (.leaf (0)))) (.node (.node (.leaf (199)) (.leaf (0))) (.node (.leaf (239)) (.leaf (0))))) (.node (.node (.node (.leaf (14)) (.leaf (224))) (.node (.leaf (115)) (.leaf (0)))) (.node (.node (.leaf (131)) (.leaf (0))) (.node (.leaf (258)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (294)) (.leaf (250))) (.node (.leaf (117)) (.leaf (0)))) (.node (.node (.leaf (182)) (.leaf (0))) (.node (.leaf (172)) (.leaf (0))))) (.node (.node (.node (.leaf (103)) (.leaf (0))) (.node (.leaf (3)) (.leaf (0)))) (.node (.node (.leaf (8)) (.leaf (0))) (.node (.leaf (284)) (.leaf (0))))))))))
theorem coreSpec_10_1_2_ok : checkCoreSpec coreSpec_10_1_2 = true := by decide

def coreSpec_10_2_0 : CoreSpec where
  h0 := 10
  r_eff := 2
  e := 0
  L_max := 113
  core := .node (.node (.node (.node (.node (.node (.node (.node (.leaf ((1, -52))) (.leaf ((1, -59)))) (.node (.leaf ((1, -81))) (.leaf ((-1, 35))))) (.node (.node (.leaf ((-1, 106))) (.leaf ((-1, 90)))) (.node (.leaf ((1, -73))) (.leaf ((0, -20)))))) (.node (.node (.node (.leaf ((1, -64))) (.leaf ((-1, 84)))) (.node (.leaf ((1, -85))) (.leaf ((-1, 47))))) (.node (.node (.leaf ((1, -53))) (.leaf ((-1, 43)))) (.node (.leaf ((-1, 109))) (.leaf ((0, -27))))))) (.node (.node (.node (.node (.leaf ((1, -111))) (.leaf ((0, -11)))) (.node (.leaf ((1, -67))) (.leaf ((1, -14))))) (.node (.node (.leaf ((1, -91))) (.leaf ((-1, 3)))) (.node (.leaf ((-1, 13))) (.leaf ((1, -33)))))) (.node (.node (.node (.leaf ((-1, 111))) (.leaf ((1, -8)))) (.node (.leaf ((-1, 67))) (.leaf ((-1, 40))))) (.node (.node (.leaf ((-1, 91))) (.leaf ((-1, 30)))) (.node (.leaf ((1, -13))) (.leaf ((0, -7)))))))) (.node (.node (.node (.node (.node (.leaf ((1, -32))) (.leaf ((1, -107)))) (.node (.leaf ((0, 17))) (.leaf ((1, -97))))) (.node (.node (.leaf ((1, -72))) (.leaf ((-1, 99)))) (.node (.leaf ((-1, 12))) (.leaf ((1, -103)))))) (.node (.node (.node (.leaf ((-1, 32))) (.leaf ((1, -20)))) (.node (.leaf ((-1, 88))) (.leaf ((1, -48))))) (.node (.node (.leaf ((-1, 72))) (.leaf ((-1, 94)))) (.node (.leaf ((-1, 95))) (.leaf ((0, -30))))))) (.node (.node (.node (.node (.leaf ((1, -51))) (.leaf ((-1, 34)))) (.node (.leaf ((-1, 6))) (.leaf ((0, -16))))) (.node (.node (.leaf ((-1, 104))) (.leaf ((-1, 44)))) (.node (.leaf ((1, -27))) (.leaf ((-1, 102)))))) (.node (.node (.node (.leaf ((-1, 51))) (.leaf ((1, -34)))) (.node (.leaf ((1, -6))) (.leaf ((1, -77))))) (.node (.node (.leaf ((1, -104))) (.leaf ((1, -28)))) (.node (.leaf ((-1, 27))) (.leaf ((0, -25))))))))) (.node (.node (.node (.node (.node (.node (.leaf ((-1, 93))) (.leaf ((1, -66)))) (.node (.leaf ((-1, 57))) (.leaf ((0, 29))))) (.node (.node (.leaf ((1, -54))) (.leaf ((-1, 100)))) (.node (.leaf ((-1, 78))) (.leaf ((0, -19)))))) (.node (.node (.node (.leaf ((1, -93))) (.leaf ((-1, 56)))) (.node (.leaf ((1, -110))) (.leaf ((0, -22))))) (.node (.node (.leaf ((1, -19))) (.leaf ((1, -101)))) (.node (.leaf ((-1, 83))) (.leaf ((0, -12))))))) (.node (.node (.node (.node (.leaf ((-1, 62))) (.leaf ((1, -16)))) (.node (.leaf ((-1, 87))) (.leaf ((1, -2))))) (.node (.node (.leaf ((1, -61))) (.leaf ((0, -5)))) (.node (.leaf ((-1, 1))) (.leaf ((1, -74)))))) (.node (.node (.node (.leaf ((1, -62))) (.leaf ((-1, 16)))) (.node (.leaf ((1, -87))) (.leaf ((0, -31))))) (.node (.node (.leaf ((-1, 61))) (.leaf ((-1, 7)))) (.node (.leaf ((1, -1))) (.leaf ((-1, 105)))))))) (.node (.node (.node (.node (.node (.leaf ((-1, 60))) (.leaf ((1, -5)))) (.node (.leaf ((1, -75))) (.leaf ((-1, 25))))) (.node (.node (.leaf ((1, -79))) (.leaf ((-1, 36)))) (.node (.leaf ((0, 14))) (.leaf ((-1, 23)))))) (.node (.node (.node (.leaf ((1, -60))) (.leaf ((1, -38)))) (.node (.leaf ((-1, 75))) (.leaf ((1, -31))))) (.node (.node (.leaf ((-1, 79))) (.leaf ((1, -41)))) (.node (.leaf ((-1, 9))) (.leaf ((0, 8))))))) (.node (.node (.node (.node (.leaf ((-1, 82))) (.leaf ((-1, 10)))) (.node (.leaf ((-1, 42))) (.leaf ((-1, 80))))) (.node (.node (.leaf ((0, -13))) (.leaf ((1, -108)))) (.node (.leaf ((1, -21))) (.leaf ((0, -21)))))) (.node (.node (.node (.leaf ((1, -82))) (.leaf ((1, -10)))) (.node (.leaf ((1, -42))) (.leaf ((-1, 39))))) (.node (.node (.leaf ((0, 13))) (.leaf ((0, 28)))) (.node (.leaf ((-1, 21))) (.leaf ((1, -18)))))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf ((-1, 64))) (.leaf ((-1, 59)))) (.node (.leaf ((-1, 81))) (.leaf ((1, -35))))) (.node (.node (.leaf ((1, -106))) (.leaf ((1, -90)))) (.node (.leaf ((-1, 73))) (.leaf ((0, 20)))))) (.node (.node (.node (.leaf ((-1, 52))) (.leaf ((1, -84)))) (.node (.leaf ((-1, 85))) (.leaf ((1, -47))))) (.node (.node (.leaf ((-1, 53))) (.leaf ((1, -43)))) (.node (.leaf ((1, -109))) (.leaf ((0, 27))))))) (.node (.node (.node (.node (.leaf ((1, -96))) (.leaf ((-1, 8)))) (.node (.leaf ((-1, 49))) (.leaf ((-1, 14))))) (.node (.node (.leaf ((-1, 46))) (.leaf ((1, -3)))) (.node (.leaf ((1, -29))) (.leaf ((-1, 33)))))) (.node (.node (.node (.leaf ((-1, 96))) (.leaf ((0, 11)))) (.node (.leaf ((1, -49))) (.leaf ((1, -40))))) (.node (.node (.leaf ((1, -46))) (.leaf ((1, -30)))) (.node (.leaf ((-1, 29))) (.leaf ((0, 7)))))))) (.node (.node (.node (.node (.node (.leaf ((1, -50))) (.leaf ((-1, 107)))) (.node (.leaf ((1, -88))) (.leaf ((-1, 97))))) (.node (.node (.leaf ((-1, 112))) (.leaf ((1, -99)))) (.node (.leaf ((1, -12))) (.leaf ((-1, 103)))))) (.node (.node (.node (.leaf ((-1, 50))) (.leaf ((-1, 20)))) (.node (.leaf ((0, -17))) (.leaf ((-1, 48))))) (.node (.node (.leaf ((1, -112))) (.leaf ((1, -94)))) (.node (.leaf ((1, -95))) (.leaf ((0, 30))))))) (.node (.node (.node (.node (.leaf ((-1, 71))) (.leaf ((1, -4)))) (.node (.leaf ((1, -22))) (.leaf ((1, -105))))) (.node (.node (.leaf ((-1, 45))) (.leaf ((0, 31)))) (.node (.leaf ((-1, 11))) (.leaf ((1, -7)))))) (.node (.node (.node (.leaf ((1, -71))) (.leaf ((-1, 4)))) (.node (.leaf ((-1, 22))) (.leaf ((0, 5))))) (.node (.node (.leaf ((1, -45))) (.leaf ((-1, 74)))) (.node (.leaf ((1, -11))) (.leaf ((-1, 2))))))))) (.node (.node (.node (.node (.node (.node (.leaf ((1, -98))) (.leaf ((-1, 66)))) (.node (.leaf ((1, -57))) (.leaf ((0, -29))))) (.node (.node (.leaf ((-1, 19))) (.leaf ((1, -100)))) (.node (.leaf ((1, -78))) (.leaf ((0, 19)))))) (.node (.node (.node (.leaf ((-1, 98))) (.leaf ((1, -56)))) (.node (.leaf ((-1, 110))) (.leaf ((0, 22))))) (.node (.node (.leaf ((-1, 54))) (.leaf ((-1, 101)))) (.node (.leaf ((1, -83))) (.leaf ((0, 12))))))) (.node (.node (.node (.node (.leaf ((-1, 17))) (.leaf ((1, -15)))) (.node (.leaf ((1, -26))) (.leaf ((-1, 18))))) (.node (.node (.leaf ((-1, 68))) (.leaf ((1, -39)))) (.node (.leaf ((-1, 37))) (.leaf ((0, -28)))))) (.node (.node (.node (.leaf ((1, -17))) (.leaf ((-1, 15)))) (.node (.leaf ((-1, 26))) (.leaf ((-1, 108))))) (.node (.node (.leaf ((1, -68))) (.leaf ((0, 21)))) (.node (.leaf ((1, -37))) (.leaf ((1, -80)))))))) (.node (.node (.node (.node (.node (.leaf ((1, -24))) (.leaf ((-1, 5)))) (.node (.leaf ((-1, 86))) (.leaf ((1, -25))))) (.node (.node (.leaf ((1, 0))) (.leaf ((1, -36)))) (.node (.leaf ((1, -9))) (.leaf ((1, -23)))))) (.node (.node (.node (.leaf ((-1, 24))) (.leaf ((-1, 38)))) (.node (.leaf ((1, -86))) (.leaf ((-1, 31))))) (.node (.node (.leaf ((-1, 0))) (.leaf ((-1, 41)))) (.node (.leaf ((0, -14))) (.leaf ((0, -8))))))) (.node (.node (.node (.node (.leaf ((-1, 65))) (.leaf ((0, -6)))) (.node (.leaf ((0, -9))) (.leaf ((0, 25))))) (.node (.node (.leaf ((0, -24))) (.leaf ((-1, 77)))) (.node (.leaf ((0, 10))) (.leaf ((-1, 28)))))) (.node (.node (.node (.leaf ((1, -65))) (.leaf ((0, 6)))) (.node (.leaf ((0, 9))) (.leaf ((1, -44))))) (.node (.node (.leaf ((0, 24))) (.leaf ((1, -102)))) (.node (.leaf ((0, -10))) (.leaf ((0, 16))))))))))
  extraB := .leaf ((0, 0))
  extraP := .node (.node (.node (.node (.leaf ((-1, 92))) (.leaf ((0, 18)))) (.node (.leaf ((-1, 69))) (.leaf ((0, 0))))) (.node (.node (.leaf ((0, -23))) (.leaf ((-1, 76)))) (.node (.leaf ((-1, 58))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((1, -69))) (.leaf ((1, -58)))) (.node (.leaf ((0, 23))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -92))) (.leaf ((0, -18)))) (.node (.leaf ((1, -76))) (.leaf ((0, 0))))))
  extraQ := .node (.node (.node (.node (.leaf ((1, -89))) (.leaf ((-1, 70)))) (.node (.leaf ((0, 26))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 63))) (.leaf ((0, -15)))) (.node (.leaf ((1, -55))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((-1, 89))) (.leaf ((1, -70)))) (.node (.leaf ((0, -26))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -63))) (.leaf ((0, 15)))) (.node (.leaf ((-1, 55))) (.leaf ((0, 0))))))
  invSlot := .node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (221)) (.leaf (269))) (.node (.leaf (234)) (.leaf (0)))) (.node (.node (.leaf (158)) (.leaf (0))) (.node (.leaf (198)) (.leaf (0))))) (.node (.node (.node (.leaf (127)) (.leaf (0))) (.node (.leaf (33)) (.leaf (0)))) (.node (.node (.leaf (94)) (.leaf (0))) (.node (.leaf (66)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (187)) (.leaf (250))) (.node (.leaf (161)) (.leaf (0)))) (.node (.node (.leaf (75)) (.leaf (0))) (.node (.leaf (183)) (.leaf (0))))) (.node (.node (.node (.leaf (273)) (.leaf (0))) (.node (.leaf (118)) (.leaf (0)))) (.node (.node (.leaf (265)) (.leaf (0))) (.node (.leaf (97)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (62)) (.leaf (197))) (.node (.leaf (30)) (.leaf (0)))) (.node (.node (.leaf (254)) (.leaf (0))) (.node (.leaf (233)) (.leaf (0))))) (.node (.node (.node (.leaf (267)) (.leaf (0))) (.node (.leaf (106)) (.leaf (0)))) (.node (.node (.leaf (5)) (.leaf (0))) (.node (.leaf (15)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (194)) (.leaf (0))) (.node (.leaf (3)) (.leaf (0)))) (.node (.node (.leaf (156)) (.leaf (0))) (.node (.leaf (73)) (.leaf (0))))) (.node (.node (.node (.leaf (202)) (.leaf (0))) (.node (.leaf (11)) (.leaf (0)))) (.node (.node (.leaf (130)) (.leaf (0))) (.node (.leaf (65)) (.leaf (0)))))))) (.node (.node (.node (.node (.node (.node (.leaf (95)) (.leaf (2))) (.node (.leaf (99)) (.leaf (0)))) (.node (.node (.leaf (200)) (.leaf (0))) (.node (.leaf (121)) (.leaf (0))))) (.node (.node (.node (.leaf (119)) (.leaf (0))) (.node (.leaf (82)) (.leaf (0)))) (.node (.node (.leaf (57)) (.leaf (0))) (.node (.leaf (58)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (207)) (.leaf (112))) (.node (.leaf (181)) (.leaf (0)))) (.node (.node (.leaf (185)) (.leaf (0))) (.node (.leaf (45)) (.leaf (0))))) (.node (.node (.node (.leaf (244)) (.leaf (0))) (.node (.leaf (104)) (.leaf (0)))) (.node (.node (.leaf (26)) (.leaf (0))) (.node (.leaf (175)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (68)) (.leaf (179))) (.node (.leaf (87)) (.leaf (0)))) (.node (.node (.leaf (77)) (.leaf (0))) (.node (.leaf (107)) (.leaf (0))))) (.node (.node (.node (.leaf (210)) (.leaf (0))) (.node (.leaf (135)) (.leaf (0)))) (.node (.node (.leaf (34)) (.leaf (0))) (.node (.leaf (260)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (143)) (.leaf (0))) (.node (.leaf (191)) (.leaf (0)))) (.node (.node (.leaf (150)) (.leaf (0))) (.node (.leaf (49)) (.leaf (0))))) (.node (.node (.node (.leaf (92)) (.leaf (0))) (.node (.leaf (126)) (.leaf (0)))) (.node (.node (.leaf (277)) (.leaf (0))) (.node (.leaf (81)) (.leaf (0))))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf (249)) (.leaf (56))) (.node (.leaf (263)) (.leaf (0)))) (.node (.node (.leaf (101)) (.leaf (0))) (.node (.leaf (124)) (.leaf (0))))) (.node (.node (.node (.leaf (242)) (.leaf (0))) (.node (.leaf (174)) (.leaf (0)))) (.node (.node (.leaf (223)) (.leaf (0))) (.node (.leaf (129)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (261)) (.leaf (133))) (.node (.leaf (259)) (.leaf (0)))) (.node (.node (.leaf (188)) (.leaf (0))) (.node (.leaf (176)) (.leaf (0))))) (.node (.node (.node (.leaf (235)) (.leaf (0))) (.node (.leaf (109)) (.leaf (0)))) (.node (.node (.leaf (22)) (.leaf (0))) (.node (.leaf (86)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (279)) (.leaf (164))) (.node (.leaf (145)) (.leaf (0)))) (.node (.node (.leaf (148)) (.leaf (0))) (.node (.leaf (192)) (.leaf (0))))) (.node (.node (.node (.leaf (224)) (.leaf (0))) (.node (.leaf (168)) (.leaf (0)))) (.node (.node (.leaf (0)) (.leaf (0))) (.node (.leaf (88)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (173)) (.leaf (0))) (.node (.leaf (163)) (.leaf (0)))) (.node (.node (.leaf (167)) (.leaf (0))) (.node (.leaf (28)) (.leaf (0))))) (.node (.node (.node (.leaf (141)) (.leaf (0))) (.node (.leaf (35)) (.leaf (0)))) (.node (.node (.leaf (59)) (.leaf (0))) (.node (.leaf (114)) (.leaf (0)))))))) (.node (.node (.node (.node (.node (.node (.leaf (153)) (.leaf (116))) (.node (.leaf (251)) (.leaf (0)))) (.node (.node (.leaf (138)) (.leaf (0))) (.node (.leaf (215)) (.leaf (0))))) (.node (.node (.node (.leaf (204)) (.leaf (0))) (.node (.leaf (53)) (.leaf (0)))) (.node (.node (.leaf (212)) (.leaf (0))) (.node (.leaf (270)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (241)) (.leaf (24))) (.node (.leaf (9)) (.leaf (0)))) (.node (.node (.leaf (4)) (.leaf (0))) (.node (.leaf (208)) (.leaf (0))))) (.node (.node (.node (.leaf (39)) (.leaf (0))) (.node (.leaf (155)) (.leaf (0)))) (.node (.node (.leaf (16)) (.leaf (0))) (.node (.leaf (54)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (227)) (.leaf (229))) (.node (.leaf (69)) (.leaf (0)))) (.node (.node (.leaf (7)) (.leaf (0))) (.node (.leaf (222)) (.leaf (0))))) (.node (.node (.node (.leaf (47)) (.leaf (0))) (.node (.leaf (186)) (.leaf (0)))) (.node (.node (.leaf (147)) (.leaf (0))) (.node (.leaf (13)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (247)) (.leaf (0))) (.node (.leaf (60)) (.leaf (0)))) (.node (.node (.leaf (217)) (.leaf (0))) (.node (.leaf (275)) (.leaf (0))))) (.node (.node (.node (.leaf (152)) (.leaf (0))) (.node (.leaf (230)) (.leaf (0)))) (.node (.node (.leaf (36)) (.leaf (0))) (.node (.leaf (74)) (.leaf (0)))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (159)) (.leaf (160))) (.node (.leaf (70)) (.leaf (0)))) (.node (.node (.leaf (125)) (.leaf (0))) (.node (.leaf (91)) (.leaf (0))))) (.node (.node (.node (.leaf (136)) (.leaf (0))) (.node (.leaf (132)) (.leaf (0)))) (.node (.node (.leaf (177)) (.leaf (0))) (.node (.leaf (262)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (211)) (.leaf (32))) (.node (.leaf (40)) (.leaf (0)))) (.node (.node (.leaf (108)) (.leaf (0))) (.node (.leaf (78)) (.leaf (0))))) (.node (.node (.node (.leaf (240)) (.leaf (0))) (.node (.leaf (142)) (.leaf (0)))) (.node (.node (.leaf (128)) (.leaf (0))) (.node (.leaf (189)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (102)) (.leaf (19))) (.node (.leaf (115)) (.leaf (0)))) (.node (.node (.leaf (50)) (.leaf (0))) (.node (.leaf (140)) (.leaf (0))))) (.node (.node (.node (.leaf (226)) (.leaf (0))) (.node (.leaf (253)) (.leaf (0)))) (.node (.node (.leaf (12)) (.leaf (0))) (.node (.leaf (131)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (245)) (.leaf (0))) (.node (.leaf (165)) (.leaf (0)))) (.node (.node (.leaf (193)) (.leaf (0))) (.node (.leaf (21)) (.leaf (0))))) (.node (.node (.node (.leaf (169)) (.leaf (0))) (.node (.leaf (203)) (.leaf (0)))) (.node (.node (.leaf (72)) (.leaf (0))) (.node (.leaf (14)) (.leaf (0)))))))) (.node (.node (.node (.node (.node (.node (.leaf (111)) (.leaf (180))) (.node (.leaf (38)) (.leaf (0)))) (.node (.node (.leaf (139)) (.leaf (0))) (.node (.leaf (184)) (.leaf (0))))) (.node (.node (.node (.leaf (278)) (.leaf (0))) (.node (.leaf (8)) (.leaf (0)))) (.node (.node (.leaf (209)) (.leaf (0))) (.node (.leaf (10)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (272)) (.leaf (83))) (.node (.leaf (117)) (.leaf (0)))) (.node (.node (.leaf (214)) (.leaf (0))) (.node (.leaf (41)) (.leaf (0))))) (.node (.node (.node (.leaf (218)) (.leaf (0))) (.node (.leaf (201)) (.leaf (0)))) (.node (.node (.leaf (271)) (.leaf (0))) (.node (.leaf (98)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (264)) (.leaf (236))) (.node (.leaf (90)) (.leaf (0)))) (.node (.node (.leaf (231)) (.leaf (0))) (.node (.leaf (151)) (.leaf (0))))) (.node (.node (.node (.leaf (258)) (.leaf (0))) (.node (.leaf (76)) (.leaf (0)))) (.node (.node (.leaf (274)) (.leaf (0))) (.node (.leaf (276)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (248)) (.leaf (0))) (.node (.leaf (228)) (.leaf (0)))) (.node (.node (.leaf (171)) (.leaf (0))) (.node (.leaf (51)) (.leaf (0))))) (.node (.node (.node (.leaf (237)) (.leaf (0))) (.node (.leaf (93)) (.leaf (0)))) (.node (.node (.leaf (29)) (.leaf (0))) (.node (.leaf (71)) (.leaf (0))))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf (246)) (.leaf (256))) (.node (.leaf (220)) (.leaf (0)))) (.node (.node (.leaf (120)) (.leaf (0))) (.node (.leaf (239)) (.leaf (0))))) (.node (.node (.node (.leaf (46)) (.leaf (0))) (.node (.leaf (113)) (.leaf (0)))) (.node (.node (.leaf (61)) (.leaf (0))) (.node (.leaf (6)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (63)) (.leaf (219))) (.node (.leaf (18)) (.leaf (0)))) (.node (.node (.leaf (105)) (.leaf (0))) (.node (.leaf (172)) (.leaf (0))))) (.node (.node (.node (.leaf (195)) (.leaf (0))) (.node (.leaf (100)) (.leaf (0)))) (.node (.node (.leaf (42)) (.leaf (0))) (.node (.leaf (266)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (255)) (.leaf (162))) (.node (.leaf (80)) (.leaf (0)))) (.node (.node (.leaf (110)) (.leaf (0))) (.node (.leaf (166)) (.leaf (0))))) (.node (.node (.node (.leaf (238)) (.leaf (0))) (.node (.leaf (157)) (.leaf (0)))) (.node (.node (.leaf (48)) (.leaf (0))) (.node (.leaf (43)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (170)) (.leaf (0))) (.node (.leaf (178)) (.leaf (0)))) (.node (.node (.leaf (123)) (.leaf (0))) (.node (.leaf (17)) (.leaf (0))))) (.node (.node (.node (.leaf (134)) (.leaf (0))) (.node (.leaf (149)) (.leaf (0)))) (.node (.node (.leaf (257)) (.leaf (0))) (.node (.leaf (144)) (.leaf (0)))))))) (.node (.node (.node (.node (.node (.node (.leaf (243)) (.leaf (25))) (.node (.leaf (64)) (.leaf (0)))) (.node (.node (.leaf (27)) (.leaf (0))) (.node (.leaf (20)) (.leaf (0))))) (.node (.node (.node (.leaf (85)) (.leaf (0))) (.node (.leaf (55)) (.leaf (0)))) (.node (.node (.leaf (89)) (.leaf (0))) (.node (.leaf (1)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (190)) (.leaf (37))) (.node (.leaf (196)) (.leaf (0)))) (.node (.node (.leaf (232)) (.leaf (0))) (.node (.leaf (213)) (.leaf (0))))) (.node (.node (.node (.leaf (122)) (.leaf (0))) (.node (.leaf (154)) (.leaf (0)))) (.node (.node (.leaf (31)) (.leaf (0))) (.node (.leaf (206)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (225)) (.leaf (44))) (.node (.leaf (268)) (.leaf (0)))) (.node (.node (.leaf (199)) (.leaf (0))) (.node (.leaf (216)) (.leaf (0))))) (.node (.node (.node (.leaf (252)) (.leaf (0))) (.node (.leaf (137)) (.leaf (0)))) (.node (.node (.leaf (67)) (.leaf (0))) (.node (.leaf (52)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (79)) (.leaf (0))) (.node (.leaf (205)) (.leaf (0)))) (.node (.node (.leaf (182)) (.leaf (0))) (.node (.leaf (146)) (.leaf (0))))) (.node (.node (.node (.leaf (103)) (.leaf (0))) (.node (.leaf (23)) (.leaf (0)))) (.node (.node (.leaf (96)) (.leaf (0))) (.node (.leaf (84)) (.leaf (0))))))))))
theorem coreSpec_10_2_0_ok : checkCoreSpec coreSpec_10_2_0 = true := by decide

def coreSpec_10_2_1 : CoreSpec where
  h0 := 10
  r_eff := 2
  e := 1
  L_max := 122
  core := .node (.node (.node (.node (.node (.node (.node (.node (.leaf ((1, -72))) (.leaf ((1, -82)))) (.node (.leaf ((1, -49))) (.leaf ((-1, 50))))) (.node (.node (.leaf ((-1, 48))) (.leaf ((-1, 0)))) (.node (.leaf ((-1, 56))) (.leaf ((-1, 45)))))) (.node (.node (.node (.leaf ((1, -58))) (.leaf ((1, -65)))) (.node (.leaf ((1, -19))) (.leaf ((-1, 95))))) (.node (.node (.leaf ((1, -61))) (.leaf ((1, -115)))) (.node (.leaf ((-1, 111))) (.leaf ((-1, 116))))))) (.node (.node (.node (.node (.leaf ((1, -99))) (.leaf ((0, -11)))) (.node (.leaf ((0, 23))) (.leaf ((1, -14))))) (.node (.node (.leaf ((1, -106))) (.leaf ((-1, 3)))) (.node (.leaf ((-1, 13))) (.leaf ((1, -33)))))) (.node (.node (.node (.leaf ((-1, 99))) (.leaf ((1, -8)))) (.node (.leaf ((0, -23))) (.leaf ((-1, 40))))) (.node (.node (.leaf ((-1, 106))) (.leaf ((-1, 30)))) (.node (.leaf ((1, -13))) (.leaf ((0, -7)))))))) (.node (.node (.node (.node (.node (.leaf ((-1, 62))) (.leaf ((-1, 120)))) (.node (.leaf ((1, -66))) (.leaf ((1, -119))))) (.node (.node (.leaf ((-1, 98))) (.leaf ((1, -46)))) (.node (.leaf ((1, -102))) (.leaf ((0, -29)))))) (.node (.node (.node (.leaf ((1, -62))) (.leaf ((-1, 79)))) (.node (.leaf ((1, -32))) (.leaf ((-1, 78))))) (.node (.node (.leaf ((1, -98))) (.leaf ((-1, 70)))) (.node (.leaf ((-1, 17))) (.leaf ((0, 30))))))) (.node (.node (.node (.node (.leaf ((1, -74))) (.leaf ((-1, 34)))) (.node (.leaf ((-1, 6))) (.leaf ((0, -16))))) (.node (.node (.leaf ((1, -104))) (.leaf ((-1, 44)))) (.node (.leaf ((1, -27))) (.leaf ((-1, 85)))))) (.node (.node (.node (.leaf ((-1, 74))) (.leaf ((1, -34)))) (.node (.leaf ((1, -6))) (.leaf ((1, -63))))) (.node (.node (.leaf ((-1, 104))) (.leaf ((1, -28)))) (.node (.leaf ((-1, 27))) (.leaf ((0, -22))))))))) (.node (.node (.node (.node (.node (.node (.leaf ((-1, 103))) (.leaf ((-1, 20)))) (.node (.leaf ((1, -35))) (.leaf ((-1, 92))))) (.node (.node (.leaf ((1, -60))) (.leaf ((-1, 109)))) (.node (.leaf ((1, -69))) (.leaf ((0, -19)))))) (.node (.node (.node (.leaf ((1, -103))) (.leaf ((1, -47)))) (.node (.leaf ((-1, 51))) (.leaf ((-1, 75))))) (.node (.node (.leaf ((1, -55))) (.leaf ((1, -88)))) (.node (.leaf ((-1, 52))) (.leaf ((0, -26))))))) (.node (.node (.node (.node (.leaf ((1, -107))) (.leaf ((1, -16)))) (.node (.leaf ((0, 9))) (.leaf ((1, -2))))) (.node (.node (.leaf ((1, -54))) (.leaf ((0, -5)))) (.node (.leaf ((-1, 1))) (.leaf ((1, -73)))))) (.node (.node (.node (.leaf ((-1, 107))) (.leaf ((-1, 16)))) (.node (.leaf ((0, -9))) (.leaf ((0, -13))))) (.node (.node (.leaf ((-1, 54))) (.leaf ((-1, 7)))) (.node (.leaf ((1, -1))) (.leaf ((-1, 86)))))))) (.node (.node (.node (.node (.node (.leaf ((1, -80))) (.leaf ((1, -5)))) (.node (.leaf ((-1, 91))) (.leaf ((-1, 25))))) (.node (.node (.leaf ((-1, 68))) (.leaf ((-1, 36)))) (.node (.leaf ((0, 14))) (.leaf ((-1, 23)))))) (.node (.node (.node (.leaf ((-1, 80))) (.leaf ((1, -38)))) (.node (.leaf ((1, -91))) (.leaf ((1, -31))))) (.node (.node (.leaf ((1, -68))) (.leaf ((1, -41)))) (.node (.leaf ((-1, 9))) (.leaf ((0, 8))))))) (.node (.node (.node (.node (.leaf ((-1, 117))) (.leaf ((-1, 10)))) (.node (.leaf ((-1, 42))) (.leaf ((-1, 64))))) (.node (.node (.leaf ((-1, 105))) (.leaf ((1, -76)))) (.node (.leaf ((1, -21))) (.leaf ((0, -21)))))) (.node (.node (.node (.leaf ((1, -117))) (.leaf ((1, -10)))) (.node (.leaf ((1, -42))) (.leaf ((-1, 39))))) (.node (.node (.leaf ((1, -105))) (.leaf ((0, 12)))) (.node (.leaf ((-1, 21))) (.leaf ((1, -18)))))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf ((-1, 58))) (.leaf ((-1, 82)))) (.node (.leaf ((-1, 49))) (.leaf ((1, -50))))) (.node (.node (.leaf ((1, -48))) (.leaf ((1, 0)))) (.node (.leaf ((1, -56))) (.leaf ((1, -45)))))) (.node (.node (.node (.leaf ((-1, 72))) (.leaf ((-1, 65)))) (.node (.leaf ((-1, 19))) (.leaf ((1, -95))))) (.node (.node (.leaf ((-1, 61))) (.leaf ((-1, 115)))) (.node (.leaf ((1, -111))) (.leaf ((1, -116))))))) (.node (.node (.node (.node (.leaf ((-1, 87))) (.leaf ((-1, 8)))) (.node (.leaf ((0, 24))) (.leaf ((-1, 14))))) (.node (.node (.leaf ((-1, 108))) (.leaf ((1, -3)))) (.node (.leaf ((1, -29))) (.leaf ((-1, 33)))))) (.node (.node (.node (.leaf ((1, -87))) (.leaf ((0, 11)))) (.node (.leaf ((0, -24))) (.leaf ((1, -40))))) (.node (.node (.leaf ((1, -108))) (.leaf ((1, -30)))) (.node (.leaf ((-1, 29))) (.leaf ((0, 7)))))))) (.node (.node (.node (.node (.node (.leaf ((1, -77))) (.leaf ((1, -120)))) (.node (.leaf ((-1, 32))) (.leaf ((-1, 119))))) (.node (.node (.leaf ((1, -93))) (.leaf ((-1, 46)))) (.node (.leaf ((-1, 102))) (.leaf ((0, 29)))))) (.node (.node (.node (.leaf ((-1, 77))) (.leaf ((1, -79)))) (.node (.leaf ((-1, 66))) (.leaf ((1, -78))))) (.node (.node (.leaf ((-1, 93))) (.leaf ((1, -70)))) (.node (.leaf ((1, -17))) (.leaf ((0, -30))))))) (.node (.node (.node (.node (.leaf ((-1, 113))) (.leaf ((1, -4)))) (.node (.leaf ((1, -22))) (.leaf ((1, -86))))) (.node (.node (.leaf ((1, -43))) (.leaf ((0, 13)))) (.node (.leaf ((-1, 11))) (.leaf ((1, -7)))))) (.node (.node (.node (.leaf ((1, -113))) (.leaf ((-1, 4)))) (.node (.leaf ((-1, 22))) (.leaf ((0, 5))))) (.node (.node (.leaf ((-1, 43))) (.leaf ((-1, 73)))) (.node (.leaf ((1, -11))) (.leaf ((-1, 2))))))))) (.node (.node (.node (.node (.node (.node (.leaf ((1, -89))) (.leaf ((1, -20)))) (.node (.leaf ((-1, 35))) (.leaf ((1, -92))))) (.node (.node (.leaf ((-1, 55))) (.leaf ((1, -109)))) (.node (.leaf ((-1, 69))) (.leaf ((0, 19)))))) (.node (.node (.node (.leaf ((-1, 89))) (.leaf ((-1, 47)))) (.node (.leaf ((1, -51))) (.leaf ((1, -75))))) (.node (.node (.leaf ((-1, 60))) (.leaf ((-1, 88)))) (.node (.leaf ((1, -52))) (.leaf ((0, 26))))))) (.node (.node (.node (.node (.leaf ((1, -67))) (.leaf ((1, -15)))) (.node (.leaf ((1, -26))) (.leaf ((-1, 18))))) (.node (.node (.leaf ((-1, 71))) (.leaf ((1, -39)))) (.node (.leaf ((-1, 37))) (.leaf ((0, -12)))))) (.node (.node (.node (.leaf ((-1, 67))) (.leaf ((-1, 15)))) (.node (.leaf ((-1, 26))) (.leaf ((-1, 76))))) (.node (.node (.leaf ((1, -71))) (.leaf ((0, 21)))) (.node (.leaf ((1, -37))) (.leaf ((1, -64)))))))) (.node (.node (.node (.node (.node (.leaf ((-1, 24))) (.leaf ((-1, 5)))) (.node (.leaf ((1, -96))) (.leaf ((1, -25))))) (.node (.node (.leaf ((1, -57))) (.leaf ((1, -36)))) (.node (.leaf ((1, -9))) (.leaf ((1, -23)))))) (.node (.node (.node (.leaf ((1, -24))) (.leaf ((-1, 38)))) (.node (.leaf ((-1, 96))) (.leaf ((-1, 31))))) (.node (.node (.leaf ((-1, 57))) (.leaf ((-1, 41)))) (.node (.leaf ((0, -14))) (.leaf ((0, -8))))))) (.node (.node (.node (.node (.leaf ((-1, 101))) (.leaf ((0, -6)))) (.node (.leaf ((0, -17))) (.leaf ((0, 22))))) (.node (.node (.leaf ((-1, 12))) (.leaf ((-1, 63)))) (.node (.leaf ((0, 10))) (.leaf ((-1, 28)))))) (.node (.node (.node (.leaf ((1, -101))) (.leaf ((0, 6)))) (.node (.leaf ((0, 17))) (.leaf ((1, -44))))) (.node (.node (.leaf ((1, -12))) (.leaf ((1, -85)))) (.node (.leaf ((0, -10))) (.leaf ((0, 16))))))))))
  extraB := .node (.node (.node (.node (.leaf ((0, 31))) (.leaf ((0, 27)))) (.node (.leaf ((0, 20))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 83))) (.leaf ((0, 0)))) (.node (.leaf ((1, -121))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((1, -114))) (.leaf ((0, 0)))) (.node (.leaf ((1, -110))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 90))) (.leaf ((0, 0)))) (.node (.leaf ((-1, 94))) (.leaf ((0, 0))))))
  extraP := .node (.node (.node (.node (.leaf ((-1, 84))) (.leaf ((0, 18)))) (.node (.leaf ((-1, 59))) (.leaf ((0, 0))))) (.node (.node (.leaf ((0, -25))) (.leaf ((-1, 118)))) (.node (.leaf ((-1, 100))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((1, -59))) (.leaf ((1, -100)))) (.node (.leaf ((0, 25))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -84))) (.leaf ((0, -18)))) (.node (.leaf ((1, -118))) (.leaf ((0, 0))))))
  extraQ := .node (.node (.node (.node (.leaf ((1, -81))) (.leaf ((-1, 112)))) (.node (.leaf ((0, 28))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 53))) (.leaf ((0, -15)))) (.node (.leaf ((1, -97))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((-1, 81))) (.leaf ((1, -112)))) (.node (.leaf ((0, -28))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -53))) (.leaf ((0, 15)))) (.node (.leaf ((-1, 97))) (.leaf ((0, 0))))))
  invSlot := .node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (221)) (.leaf (22))) (.node (.leaf (12)) (.leaf (0)))) (.node (.node (.leaf (158)) (.leaf (0))) (.node (.leaf (154)) (.leaf (0))))) (.node (.node (.node (.leaf (127)) (.leaf (294))) (.node (.leaf (40)) (.leaf (0)))) (.node (.node (.leaf (94)) (.leaf (0))) (.node (.leaf (32)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (187)) (.leaf (87))) (.node (.leaf (268)) (.leaf (0)))) (.node (.node (.leaf (75)) (.leaf (0))) (.node (.leaf (69)) (.leaf (0))))) (.node (.node (.node (.leaf (242)) (.leaf (0))) (.node (.leaf (160)) (.leaf (0)))) (.node (.node (.leaf (16)) (.leaf (0))) (.node (.leaf (206)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (173)) (.leaf (179))) (.node (.leaf (128)) (.leaf (0)))) (.node (.node (.leaf (254)) (.leaf (0))) (.node (.leaf (7)) (.leaf (0))))) (.node (.node (.node (.leaf (285)) (.leaf (132))) (.node (.leaf (257)) (.leaf (0)))) (.node (.node (.leaf (193)) (.leaf (0))) (.node (.leaf (96)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (229)) (.leaf (60))) (.node (.leaf (52)) (.leaf (0)))) (.node (.node (.leaf (156)) (.leaf (0))) (.node (.leaf (216)) (.leaf (0))))) (.node (.node (.node (.leaf (202)) (.leaf (0))) (.node (.leaf (137)) (.leaf (0)))) (.node (.node (.leaf (68)) (.leaf (0))) (.node (.leaf (17)) (.leaf (0)))))))) (.node (.node (.node (.node (.node (.node (.leaf (74)) (.leaf (274))) (.node (.leaf (213)) (.leaf (0)))) (.node (.node (.leaf (200)) (.leaf (0))) (.node (.leaf (130)) (.leaf (0))))) (.node (.node (.node (.leaf (119)) (.leaf (240))) (.node (.leaf (261)) (.leaf (0)))) (.node (.node (.leaf (164)) (.leaf (0))) (.node (.leaf (114)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (279)) (.leaf (280))) (.node (.leaf (272)) (.leaf (0)))) (.node (.node (.leaf (185)) (.leaf (0))) (.node (.leaf (166)) (.leaf (0))))) (.node (.node (.node (.leaf (245)) (.leaf (0))) (.node (.leaf (157)) (.leaf (0)))) (.node (.node (.leaf (20)) (.leaf (0))) (.node (.leaf (38)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (95)) (.leaf (194))) (.node (.leaf (205)) (.leaf (0)))) (.node (.node (.leaf (77)) (.leaf (0))) (.node (.leaf (239)) (.leaf (0))))) (.node (.node (.node (.leaf (252)) (.leaf (0))) (.node (.leaf (281)) (.leaf (0)))) (.node (.node (.leaf (42)) (.leaf (0))) (.node (.leaf (51)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (143)) (.leaf (41))) (.node (.leaf (100)) (.leaf (0)))) (.node (.node (.leaf (150)) (.leaf (0))) (.node (.leaf (172)) (.leaf (0))))) (.node (.node (.node (.leaf (92)) (.leaf (0))) (.node (.leaf (47)) (.leaf (0)))) (.node (.node (.leaf (181)) (.leaf (0))) (.node (.leaf (219)) (.leaf (0))))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf (249)) (.leaf (129))) (.node (.leaf (174)) (.leaf (0)))) (.node (.node (.leaf (63)) (.leaf (0))) (.node (.leaf (203)) (.leaf (0))))) (.node (.node (.node (.leaf (235)) (.leaf (266))) (.node (.leaf (57)) (.leaf (0)))) (.node (.node (.leaf (223)) (.leaf (0))) (.node (.leaf (192)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (72)) (.leaf (36))) (.node (.leaf (195)) (.leaf (0)))) (.node (.node (.leaf (188)) (.leaf (0))) (.node (.leaf (140)) (.leaf (0))))) (.node (.node (.node (.leaf (291)) (.leaf (0))) (.node (.leaf (253)) (.leaf (0)))) (.node (.node (.leaf (34)) (.leaf (0))) (.node (.leaf (85)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (297)) (.leaf (259))) (.node (.leaf (277)) (.leaf (0)))) (.node (.node (.leaf (131)) (.leaf (0))) (.node (.leaf (91)) (.leaf (0))))) (.node (.node (.node (.leaf (269)) (.leaf (0))) (.node (.leaf (241)) (.leaf (0)))) (.node (.node (.leaf (115)) (.leaf (0))) (.node (.leaf (1)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (256)) (.leaf (56))) (.node (.leaf (283)) (.leaf (0)))) (.node (.node (.leaf (167)) (.leaf (0))) (.node (.leaf (78)) (.leaf (0))))) (.node (.node (.node (.leaf (141)) (.leaf (0))) (.node (.leaf (142)) (.leaf (0)))) (.node (.node (.leaf (54)) (.leaf (0))) (.node (.leaf (28)) (.leaf (0)))))))) (.node (.node (.node (.node (.node (.node (.leaf (153)) (.leaf (250))) (.node (.leaf (6)) (.leaf (0)))) (.node (.node (.leaf (138)) (.leaf (0))) (.node (.leaf (93)) (.leaf (0))))) (.node (.node (.node (.leaf (204)) (.leaf (284))) (.node (.leaf (295)) (.leaf (0)))) (.node (.node (.leaf (33)) (.leaf (0))) (.node (.leaf (58)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (264)) (.leaf (101))) (.node (.leaf (71)) (.leaf (0)))) (.node (.node (.leaf (84)) (.leaf (0))) (.node (.leaf (151)) (.leaf (0))))) (.node (.node (.node (.leaf (161)) (.leaf (0))) (.node (.leaf (76)) (.leaf (0)))) (.node (.node (.leaf (251)) (.leaf (0))) (.node (.leaf (180)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (227)) (.leaf (263))) (.node (.leaf (178)) (.leaf (0)))) (.node (.node (.leaf (23)) (.leaf (0))) (.node (.leaf (184)) (.leaf (0))))) (.node (.node (.node (.leaf (89)) (.leaf (0))) (.node (.leaf (133)) (.leaf (0)))) (.node (.node (.leaf (97)) (.leaf (0))) (.node (.leaf (4)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (247)) (.leaf (270))) (.node (.leaf (44)) (.leaf (0)))) (.node (.node (.leaf (217)) (.leaf (0))) (.node (.leaf (165)) (.leaf (0))))) (.node (.node (.node (.leaf (152)) (.leaf (0))) (.node (.leaf (201)) (.leaf (0)))) (.node (.node (.leaf (0)) (.leaf (0))) (.node (.leaf (212)) (.leaf (0)))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (159)) (.leaf (287))) (.node (.leaf (211)) (.leaf (0)))) (.node (.node (.leaf (125)) (.leaf (0))) (.node (.leaf (116)) (.leaf (0))))) (.node (.node (.node (.leaf (136)) (.leaf (13))) (.node (.leaf (10)) (.leaf (0)))) (.node (.node (.leaf (45)) (.leaf (0))) (.node (.leaf (65)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (207)) (.leaf (293))) (.node (.leaf (86)) (.leaf (0)))) (.node (.node (.leaf (108)) (.leaf (0))) (.node (.leaf (233)) (.leaf (0))))) (.node (.node (.node (.leaf (273)) (.leaf (0))) (.node (.leaf (106)) (.leaf (0)))) (.node (.node (.leaf (275)) (.leaf (0))) (.node (.leaf (145)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (102)) (.leaf (19))) (.node (.leaf (267)) (.leaf (0)))) (.node (.node (.leaf (80)) (.leaf (0))) (.node (.leaf (198)) (.leaf (0))))) (.node (.node (.node (.leaf (226)) (.leaf (271))) (.node (.leaf (176)) (.leaf (0)))) (.node (.node (.leaf (83)) (.leaf (0))) (.node (.leaf (55)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (244)) (.leaf (46))) (.node (.leaf (8)) (.leaf (0)))) (.node (.node (.leaf (66)) (.leaf (0))) (.node (.leaf (183)) (.leaf (0))))) (.node (.node (.node (.leaf (169)) (.leaf (0))) (.node (.leaf (118)) (.leaf (0)))) (.node (.node (.leaf (11)) (.leaf (0))) (.node (.leaf (189)) (.leaf (0)))))))) (.node (.node (.node (.node (.node (.node (.leaf (111)) (.leaf (236))) (.node (.leaf (149)) (.leaf (0)))) (.node (.node (.leaf (139)) (.leaf (0))) (.node (.leaf (126)) (.leaf (0))))) (.node (.node (.node (.leaf (296)) (.leaf (14))) (.node (.leaf (113)) (.leaf (0)))) (.node (.node (.leaf (146)) (.leaf (0))) (.node (.leaf (288)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (243)) (.leaf (15))) (.node (.leaf (209)) (.leaf (0)))) (.node (.node (.leaf (214)) (.leaf (0))) (.node (.leaf (107)) (.leaf (0))))) (.node (.node (.node (.leaf (265)) (.leaf (0))) (.node (.leaf (135)) (.leaf (0)))) (.node (.node (.leaf (220)) (.leaf (0))) (.node (.leaf (99)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (282)) (.leaf (53))) (.node (.leaf (25)) (.leaf (0)))) (.node (.node (.leaf (231)) (.leaf (0))) (.node (.leaf (121)) (.leaf (0))))) (.node (.node (.node (.leaf (88)) (.leaf (0))) (.node (.leaf (196)) (.leaf (0)))) (.node (.node (.leaf (50)) (.leaf (0))) (.node (.leaf (49)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (248)) (.leaf (162))) (.node (.leaf (18)) (.leaf (0)))) (.node (.node (.leaf (171)) (.leaf (0))) (.node (.leaf (224)) (.leaf (0))))) (.node (.node (.node (.leaf (237)) (.leaf (0))) (.node (.leaf (104)) (.leaf (0)))) (.node (.node (.leaf (59)) (.leaf (0))) (.node (.leaf (21)) (.leaf (0))))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf (246)) (.leaf (258))) (.node (.leaf (5)) (.leaf (0)))) (.node (.node (.leaf (120)) (.leaf (0))) (.node (.leaf (81)) (.leaf (0))))) (.node (.node (.node (.leaf (218)) (.leaf (177))) (.node (.leaf (163)) (.leaf (0)))) (.node (.node (.leaf (225)) (.leaf (0))) (.node (.leaf (82)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (73)) (.leaf (24))) (.node (.leaf (37)) (.leaf (0)))) (.node (.node (.leaf (105)) (.leaf (0))) (.node (.leaf (67)) (.leaf (0))))) (.node (.node (.node (.leaf (228)) (.leaf (0))) (.node (.leaf (168)) (.leaf (0)))) (.node (.node (.leaf (48)) (.leaf (0))) (.node (.leaf (27)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (255)) (.leaf (70))) (.node (.leaf (191)) (.leaf (0)))) (.node (.node (.leaf (110)) (.leaf (0))) (.node (.leaf (124)) (.leaf (0))))) (.node (.node (.node (.leaf (238)) (.leaf (0))) (.node (.leaf (30)) (.leaf (0)))) (.node (.node (.leaf (289)) (.leaf (0))) (.node (.leaf (278)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (170)) (.leaf (26))) (.node (.leaf (31)) (.leaf (0)))) (.node (.node (.leaf (123)) (.leaf (0))) (.node (.leaf (61)) (.leaf (0))))) (.node (.node (.node (.leaf (134)) (.leaf (0))) (.node (.leaf (109)) (.leaf (0)))) (.node (.node (.leaf (98)) (.leaf (0))) (.node (.leaf (210)) (.leaf (0)))))))) (.node (.node (.node (.node (.node (.node (.leaf (190)) (.leaf (9))) (.node (.leaf (286)) (.leaf (0)))) (.node (.node (.leaf (117)) (.leaf (0))) (.node (.leaf (230)) (.leaf (0))))) (.node (.node (.node (.leaf (79)) (.leaf (197))) (.node (.leaf (29)) (.leaf (0)))) (.node (.node (.leaf (64)) (.leaf (0))) (.node (.leaf (35)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (290)) (.leaf (2))) (.node (.leaf (292)) (.leaf (0)))) (.node (.node (.leaf (232)) (.leaf (0))) (.node (.leaf (222)) (.leaf (0))))) (.node (.node (.node (.leaf (122)) (.leaf (0))) (.node (.leaf (186)) (.leaf (0)))) (.node (.node (.leaf (144)) (.leaf (0))) (.node (.leaf (43)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (260)) (.leaf (208))) (.node (.leaf (3)) (.leaf (0)))) (.node (.node (.leaf (199)) (.leaf (0))) (.node (.leaf (215)) (.leaf (0))))) (.node (.node (.node (.leaf (276)) (.leaf (0))) (.node (.leaf (262)) (.leaf (0)))) (.node (.node (.leaf (39)) (.leaf (0))) (.node (.leaf (175)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (90)) (.leaf (112))) (.node (.leaf (62)) (.leaf (0)))) (.node (.node (.leaf (182)) (.leaf (0))) (.node (.leaf (147)) (.leaf (0))))) (.node (.node (.node (.leaf (103)) (.leaf (0))) (.node (.leaf (155)) (.leaf (0)))) (.node (.node (.leaf (234)) (.leaf (0))) (.node (.leaf (148)) (.leaf (0))))))))))
theorem coreSpec_10_2_1_ok : checkCoreSpec coreSpec_10_2_1 = true := by decide

def coreSpec_10_2_2 : CoreSpec where
  h0 := 10
  r_eff := 2
  e := 2
  L_max := 131
  core := .node (.node (.node (.node (.node (.node (.node (.node (.leaf ((1, -61))) (.leaf ((1, -70)))) (.node (.leaf ((1, -59))) (.leaf ((1, -49))))) (.node (.node (.leaf ((-1, 52))) (.leaf ((1, -45)))) (.node (.leaf ((1, -97))) (.leaf ((-1, 116)))))) (.node (.node (.node (.leaf ((1, -111))) (.leaf ((-1, 55)))) (.node (.leaf ((-1, 0))) (.leaf ((-1, 130))))) (.node (.node (.leaf ((-1, 24))) (.leaf ((-1, 86)))) (.node (.leaf ((1, -76))) (.leaf ((-1, 105))))))) (.node (.node (.node (.node (.leaf ((1, -123))) (.leaf ((0, -11)))) (.node (.leaf ((-1, 122))) (.leaf ((1, -14))))) (.node (.node (.leaf ((1, -63))) (.leaf ((-1, 3)))) (.node (.leaf ((-1, 13))) (.leaf ((1, -33)))))) (.node (.node (.node (.leaf ((-1, 123))) (.leaf ((1, -8)))) (.node (.leaf ((1, -122))) (.leaf ((-1, 40))))) (.node (.node (.leaf ((-1, 63))) (.leaf ((-1, 30)))) (.node (.leaf ((1, -13))) (.leaf ((0, -7)))))))) (.node (.node (.node (.node (.node (.leaf ((1, -79))) (.leaf ((-1, 62)))) (.node (.leaf ((1, -118))) (.leaf ((-1, 58))))) (.node (.node (.leaf ((1, -47))) (.leaf ((-1, 128)))) (.node (.leaf ((1, -43))) (.leaf ((0, 25)))))) (.node (.node (.node (.leaf ((-1, 79))) (.leaf ((1, -64)))) (.node (.leaf ((1, -46))) (.leaf ((1, -69))))) (.node (.node (.leaf ((-1, 47))) (.leaf ((-1, 81)))) (.node (.leaf ((-1, 17))) (.leaf ((0, -31))))))) (.node (.node (.node (.node (.leaf ((-1, 48))) (.leaf ((-1, 34)))) (.node (.leaf ((-1, 6))) (.leaf ((0, -16))))) (.node (.node (.leaf ((-1, 68))) (.leaf ((-1, 44)))) (.node (.leaf ((1, -27))) (.leaf ((-1, 101)))))) (.node (.node (.node (.leaf ((1, -48))) (.leaf ((1, -34)))) (.node (.leaf ((1, -6))) (.leaf ((1, -72))))) (.node (.node (.leaf ((1, -68))) (.leaf ((1, -28)))) (.node (.leaf ((-1, 27))) (.leaf ((0, -29))))))))) (.node (.node (.node (.node (.node (.node (.leaf ((1, -124))) (.leaf ((1, -90)))) (.node (.leaf ((1, -12))) (.leaf ((-1, 74))))) (.node (.node (.leaf ((0, 20))) (.leaf ((-1, 85)))) (.node (.leaf ((-1, 84))) (.leaf ((-1, 80)))))) (.node (.node (.node (.leaf ((-1, 124))) (.leaf ((1, -75)))) (.node (.leaf ((1, -57))) (.leaf ((-1, 65))))) (.node (.node (.leaf ((-1, 35))) (.leaf ((1, -50)))) (.node (.leaf ((1, -129))) (.leaf ((0, -30))))))) (.node (.node (.node (.node (.leaf ((-1, 110))) (.leaf ((1, -16)))) (.node (.leaf ((-1, 113))) (.leaf ((1, -2))))) (.node (.node (.leaf ((1, -112))) (.leaf ((0, -5)))) (.node (.leaf ((-1, 1))) (.leaf ((1, -73)))))) (.node (.node (.node (.leaf ((1, -110))) (.leaf ((-1, 16)))) (.node (.leaf ((1, -113))) (.leaf ((0, -27))))) (.node (.node (.leaf ((-1, 112))) (.leaf ((-1, 7)))) (.node (.leaf ((1, -1))) (.leaf ((-1, 100)))))))) (.node (.node (.node (.node (.node (.leaf ((1, -109))) (.leaf ((1, -5)))) (.node (.leaf ((1, -115))) (.leaf ((-1, 25))))) (.node (.node (.leaf ((-1, 54))) (.leaf ((-1, 36)))) (.node (.leaf ((0, 14))) (.leaf ((-1, 23)))))) (.node (.node (.node (.leaf ((-1, 109))) (.leaf ((1, -38)))) (.node (.leaf ((-1, 115))) (.leaf ((1, -31))))) (.node (.node (.leaf ((1, -54))) (.leaf ((1, -41)))) (.node (.leaf ((-1, 9))) (.leaf ((0, 8))))))) (.node (.node (.node (.node (.leaf ((-1, 120))) (.leaf ((-1, 10)))) (.node (.leaf ((-1, 42))) (.leaf ((-1, 71))))) (.node (.node (.leaf ((-1, 127))) (.leaf ((1, -99)))) (.node (.leaf ((1, -21))) (.leaf ((0, -21)))))) (.node (.node (.node (.leaf ((1, -120))) (.leaf ((1, -10)))) (.node (.leaf ((1, -42))) (.leaf ((-1, 39))))) (.node (.node (.leaf ((1, -127))) (.leaf ((0, 28)))) (.node (.leaf ((-1, 21))) (.leaf ((1, -18)))))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf ((-1, 111))) (.leaf ((-1, 70)))) (.node (.leaf ((-1, 59))) (.leaf ((-1, 49))))) (.node (.node (.leaf ((1, -52))) (.leaf ((-1, 45)))) (.node (.leaf ((-1, 97))) (.leaf ((1, -116)))))) (.node (.node (.node (.leaf ((-1, 61))) (.leaf ((1, -55)))) (.node (.leaf ((1, 0))) (.leaf ((1, -130))))) (.node (.node (.leaf ((1, -24))) (.leaf ((1, -86)))) (.node (.leaf ((-1, 76))) (.leaf ((1, -105))))))) (.node (.node (.node (.node (.leaf ((1, -51))) (.leaf ((-1, 8)))) (.node (.leaf ((1, -66))) (.leaf ((-1, 14))))) (.node (.node (.leaf ((-1, 56))) (.leaf ((1, -3)))) (.node (.leaf ((1, -29))) (.leaf ((-1, 33)))))) (.node (.node (.node (.leaf ((-1, 51))) (.leaf ((0, 11)))) (.node (.leaf ((-1, 66))) (.leaf ((1, -40))))) (.node (.node (.leaf ((1, -56))) (.leaf ((1, -30)))) (.node (.leaf ((-1, 29))) (.leaf ((0, 7)))))))) (.node (.node (.node (.node (.node (.leaf ((-1, 60))) (.leaf ((1, -62)))) (.node (.leaf ((-1, 46))) (.leaf ((1, -58))))) (.node (.node (.leaf ((-1, 20))) (.leaf ((1, -128)))) (.node (.leaf ((-1, 43))) (.leaf ((0, -25)))))) (.node (.node (.node (.leaf ((1, -60))) (.leaf ((-1, 64)))) (.node (.leaf ((-1, 118))) (.leaf ((-1, 69))))) (.node (.node (.leaf ((1, -20))) (.leaf ((1, -81)))) (.node (.leaf ((1, -17))) (.leaf ((0, 31))))))) (.node (.node (.node (.node (.leaf ((-1, 53))) (.leaf ((1, -4)))) (.node (.leaf ((1, -22))) (.leaf ((1, -100))))) (.node (.node (.leaf ((1, -98))) (.leaf ((0, 27)))) (.node (.leaf ((-1, 11))) (.leaf ((1, -7)))))) (.node (.node (.node (.leaf ((1, -53))) (.leaf ((-1, 4)))) (.node (.leaf ((-1, 22))) (.leaf ((0, 5))))) (.node (.node (.leaf ((-1, 98))) (.leaf ((-1, 73)))) (.node (.leaf ((1, -11))) (.leaf ((-1, 2))))))))) (.node (.node (.node (.node (.node (.node (.leaf ((1, -87))) (.leaf ((-1, 90)))) (.node (.leaf ((-1, 12))) (.leaf ((1, -74))))) (.node (.node (.leaf ((1, -35))) (.leaf ((1, -85)))) (.node (.leaf ((1, -84))) (.leaf ((1, -80)))))) (.node (.node (.node (.leaf ((-1, 87))) (.leaf ((-1, 75)))) (.node (.leaf ((-1, 57))) (.leaf ((1, -65))))) (.node (.node (.leaf ((0, -20))) (.leaf ((-1, 50)))) (.node (.leaf ((-1, 129))) (.leaf ((0, 30))))))) (.node (.node (.node (.node (.leaf ((-1, 119))) (.leaf ((1, -15)))) (.node (.leaf ((1, -26))) (.leaf ((-1, 18))))) (.node (.node (.leaf ((1, -67))) (.leaf ((1, -39)))) (.node (.leaf ((-1, 37))) (.leaf ((0, -28)))))) (.node (.node (.node (.leaf ((1, -119))) (.leaf ((-1, 15)))) (.node (.leaf ((-1, 26))) (.leaf ((-1, 99))))) (.node (.node (.leaf ((-1, 67))) (.leaf ((0, 21)))) (.node (.leaf ((1, -37))) (.leaf ((1, -71)))))))) (.node (.node (.node (.node (.node (.leaf ((1, -19))) (.leaf ((-1, 5)))) (.node (.leaf ((-1, 107))) (.leaf ((1, -25))))) (.node (.node (.leaf ((-1, 96))) (.leaf ((1, -36)))) (.node (.leaf ((1, -9))) (.leaf ((1, -23)))))) (.node (.node (.node (.leaf ((-1, 19))) (.leaf ((-1, 38)))) (.node (.leaf ((1, -107))) (.leaf ((-1, 31))))) (.node (.node (.leaf ((1, -96))) (.leaf ((-1, 41)))) (.node (.leaf ((0, -14))) (.leaf ((0, -8))))))) (.node (.node (.node (.node (.leaf ((-1, 32))) (.leaf ((0, -6)))) (.node (.leaf ((1, -89))) (.leaf ((0, 29))))) (.node (.node (.leaf ((0, -19))) (.leaf ((-1, 72)))) (.node (.leaf ((0, 10))) (.leaf ((-1, 28)))))) (.node (.node (.node (.leaf ((1, -32))) (.leaf ((0, 6)))) (.node (.leaf ((-1, 89))) (.leaf ((1, -44))))) (.node (.node (.leaf ((0, 19))) (.leaf ((1, -101)))) (.node (.leaf ((0, -10))) (.leaf ((0, 16))))))))))
  extraB := .node (.node (.node (.node (.node (.leaf ((0, 13))) (.leaf ((-1, 108)))) (.node (.leaf ((0, 9))) (.leaf ((0, 0))))) (.node (.node (.leaf ((0, 24))) (.leaf ((0, 0)))) (.node (.leaf ((-1, 104))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((-1, 93))) (.leaf ((0, 0)))) (.node (.leaf ((1, -125))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -91))) (.leaf ((0, 0)))) (.node (.leaf ((1, -121))) (.leaf ((0, 0))))))) (.node (.node (.node (.node (.leaf ((1, -106))) (.leaf ((0, 18)))) (.node (.leaf ((0, 22))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -102))) (.leaf ((0, 0)))) (.node (.leaf ((0, 17))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((-1, 78))) (.leaf ((0, 0)))) (.node (.leaf ((-1, 103))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 82))) (.leaf ((0, 0)))) (.node (.leaf ((1, -126))) (.leaf ((0, 0)))))))
  extraP := .node (.node (.node (.node (.leaf ((-1, 95))) (.leaf ((0, -23)))) (.node (.leaf ((-1, 83))) (.leaf ((0, 0))))) (.node (.node (.leaf ((0, -12))) (.leaf ((-1, 94)))) (.node (.leaf ((-1, 117))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((1, -83))) (.leaf ((1, -117)))) (.node (.leaf ((0, 12))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -95))) (.leaf ((0, 23)))) (.node (.leaf ((1, -94))) (.leaf ((0, 0))))))
  extraQ := .node (.node (.node (.node (.leaf ((1, -92))) (.leaf ((-1, 88)))) (.node (.leaf ((0, 15))) (.leaf ((0, 0))))) (.node (.node (.leaf ((-1, 77))) (.leaf ((0, 26)))) (.node (.leaf ((1, -114))) (.leaf ((0, 0)))))) (.node (.node (.node (.leaf ((-1, 92))) (.leaf ((1, -88)))) (.node (.leaf ((0, -15))) (.leaf ((0, 0))))) (.node (.node (.leaf ((1, -77))) (.leaf ((0, -26)))) (.node (.leaf ((-1, 114))) (.leaf ((0, 0))))))
  invSlot := .node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (221)) (.leaf (206))) (.node (.leaf (195)) (.leaf (0)))) (.node (.node (.leaf (158)) (.leaf (0))) (.node (.leaf (186)) (.leaf (0))))) (.node (.node (.node (.leaf (127)) (.leaf (267))) (.node (.leaf (257)) (.leaf (0)))) (.node (.node (.leaf (94)) (.leaf (0))) (.node (.leaf (222)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (187)) (.leaf (19))) (.node (.leaf (130)) (.leaf (0)))) (.node (.node (.leaf (75)) (.leaf (0))) (.node (.leaf (230)) (.leaf (0))))) (.node (.node (.node (.leaf (315)) (.leaf (11))) (.node (.leaf (88)) (.leaf (0)))) (.node (.node (.leaf (197)) (.leaf (0))) (.node (.leaf (144)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (256)) (.leaf (20))) (.node (.leaf (281)) (.leaf (0)))) (.node (.node (.leaf (254)) (.leaf (0))) (.node (.leaf (155)) (.leaf (0))))) (.node (.node (.node (.leaf (291)) (.leaf (1))) (.node (.leaf (310)) (.leaf (0)))) (.node (.node (.leaf (178)) (.leaf (0))) (.node (.leaf (52)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (207)) (.leaf (292))) (.node (.leaf (45)) (.leaf (0)))) (.node (.node (.leaf (156)) (.leaf (0))) (.node (.leaf (215)) (.leaf (0))))) (.node (.node (.node (.leaf (202)) (.leaf (46))) (.node (.leaf (209)) (.leaf (0)))) (.node (.node (.leaf (73)) (.leaf (0))) (.node (.leaf (56)) (.leaf (0)))))))) (.node (.node (.node (.node (.node (.node (.leaf (264)) (.leaf (147))) (.node (.leaf (277)) (.leaf (0)))) (.node (.node (.leaf (200)) (.leaf (0))) (.node (.leaf (109)) (.leaf (0))))) (.node (.node (.node (.leaf (119)) (.leaf (71))) (.node (.leaf (26)) (.leaf (0)))) (.node (.node (.leaf (84)) (.leaf (0))) (.node (.leaf (101)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (228)) (.leaf (280))) (.node (.leaf (299)) (.leaf (0)))) (.node (.node (.leaf (185)) (.leaf (0))) (.node (.leaf (124)) (.leaf (0))))) (.node (.node (.node (.leaf (242)) (.leaf (24))) (.node (.leaf (271)) (.leaf (0)))) (.node (.node (.leaf (133)) (.leaf (0))) (.node (.leaf (65)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (269)) (.leaf (296))) (.node (.leaf (177)) (.leaf (0)))) (.node (.node (.leaf (77)) (.leaf (0))) (.node (.leaf (23)) (.leaf (0))))) (.node (.node (.node (.leaf (283)) (.leaf (86))) (.node (.leaf (68)) (.leaf (0)))) (.node (.node (.leaf (54)) (.leaf (0))) (.node (.leaf (25)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (143)) (.leaf (219))) (.node (.leaf (261)) (.leaf (0)))) (.node (.node (.leaf (150)) (.leaf (0))) (.node (.leaf (50)) (.leaf (0))))) (.node (.node (.node (.leaf (92)) (.leaf (0))) (.node (.leaf (168)) (.leaf (0)))) (.node (.node (.leaf (128)) (.leaf (0))) (.node (.leaf (59)) (.leaf (0))))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf (249)) (.leaf (189))) (.node (.leaf (112)) (.leaf (0)))) (.node (.node (.leaf (66)) (.leaf (0))) (.node (.leaf (118)) (.leaf (0))))) (.node (.node (.node (.leaf (294)) (.leaf (240))) (.node (.leaf (290)) (.leaf (0)))) (.node (.node (.leaf (223)) (.leaf (0))) (.node (.leaf (183)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (303)) (.leaf (95))) (.node (.leaf (304)) (.leaf (0)))) (.node (.node (.leaf (188)) (.leaf (0))) (.node (.leaf (198)) (.leaf (0))))) (.node (.node (.node (.leaf (235)) (.leaf (288))) (.node (.leaf (2)) (.leaf (0)))) (.node (.node (.leaf (21)) (.leaf (0))) (.node (.leaf (83)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (308)) (.leaf (180))) (.node (.leaf (99)) (.leaf (0)))) (.node (.node (.leaf (53)) (.leaf (0))) (.node (.leaf (116)) (.leaf (0))))) (.node (.node (.node (.leaf (51)) (.leaf (74))) (.node (.leaf (225)) (.leaf (0)))) (.node (.node (.leaf (33)) (.leaf (0))) (.node (.leaf (193)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (245)) (.leaf (97))) (.node (.leaf (205)) (.leaf (0)))) (.node (.node (.leaf (167)) (.leaf (0))) (.node (.leaf (233)) (.leaf (0))))) (.node (.node (.node (.leaf (141)) (.leaf (115))) (.node (.leaf (106)) (.leaf (0)))) (.node (.node (.leaf (60)) (.leaf (0))) (.node (.leaf (210)) (.leaf (0)))))))) (.node (.node (.node (.node (.node (.node (.leaf (153)) (.leaf (306))) (.node (.leaf (227)) (.leaf (0)))) (.node (.node (.leaf (138)) (.leaf (0))) (.node (.leaf (104)) (.leaf (0))))) (.node (.node (.node (.leaf (204)) (.leaf (22))) (.node (.leaf (42)) (.leaf (0)))) (.node (.node (.leaf (28)) (.leaf (0))) (.node (.leaf (161)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (173)) (.leaf (258))) (.node (.leaf (55)) (.leaf (0)))) (.node (.node (.leaf (31)) (.leaf (0))) (.node (.leaf (121)) (.leaf (0))))) (.node (.node (.node (.leaf (81)) (.leaf (284))) (.node (.leaf (165)) (.leaf (0)))) (.node (.node (.leaf (148)) (.leaf (0))) (.node (.leaf (17)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (63)) (.leaf (162))) (.node (.leaf (313)) (.leaf (0)))) (.node (.node (.leaf (49)) (.leaf (0))) (.node (.leaf (126)) (.leaf (0))))) (.node (.node (.node (.leaf (278)) (.leaf (298))) (.node (.leaf (30)) (.leaf (0)))) (.node (.node (.leaf (57)) (.leaf (0))) (.node (.leaf (13)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (247)) (.leaf (236))) (.node (.leaf (286)) (.leaf (0)))) (.node (.node (.leaf (217)) (.leaf (0))) (.node (.leaf (107)) (.leaf (0))))) (.node (.node (.node (.leaf (152)) (.leaf (0))) (.node (.leaf (135)) (.leaf (0)))) (.node (.node (.leaf (220)) (.leaf (0))) (.node (.leaf (213)) (.leaf (0)))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (159)) (.leaf (175))) (.node (.leaf (146)) (.leaf (0)))) (.node (.node (.leaf (125)) (.leaf (0))) (.node (.leaf (137)) (.leaf (0))))) (.node (.node (.node (.leaf (136)) (.leaf (268))) (.node (.leaf (87)) (.leaf (0)))) (.node (.node (.leaf (100)) (.leaf (0))) (.node (.leaf (216)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (265)) (.leaf (312))) (.node (.leaf (262)) (.leaf (0)))) (.node (.node (.leaf (108)) (.leaf (0))) (.node (.leaf (48)) (.leaf (0))))) (.node (.node (.node (.leaf (218)) (.leaf (14))) (.node (.leaf (8)) (.leaf (0)))) (.node (.node (.leaf (64)) (.leaf (0))) (.node (.leaf (41)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (102)) (.leaf (226))) (.node (.leaf (293)) (.leaf (0)))) (.node (.node (.leaf (7)) (.leaf (0))) (.node (.leaf (154)) (.leaf (0))))) (.node (.node (.node (.leaf (47)) (.leaf (58))) (.node (.leaf (70)) (.leaf (0)))) (.node (.node (.leaf (9)) (.leaf (0))) (.node (.leaf (12)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (243)) (.leaf (39))) (.node (.leaf (174)) (.leaf (0)))) (.node (.node (.leaf (35)) (.leaf (0))) (.node (.leaf (15)) (.leaf (0))))) (.node (.node (.node (.leaf (169)) (.leaf (164))) (.node (.leaf (80)) (.leaf (0)))) (.node (.node (.leaf (43)) (.leaf (0))) (.node (.leaf (149)) (.leaf (0)))))))) (.node (.node (.node (.node (.node (.node (.leaf (111)) (.leaf (113))) (.node (.leaf (4)) (.leaf (0)))) (.node (.node (.leaf (139)) (.leaf (0))) (.node (.leaf (67)) (.leaf (0))))) (.node (.node (.node (.leaf (309)) (.leaf (272))) (.node (.leaf (16)) (.leaf (0)))) (.node (.node (.leaf (36)) (.leaf (0))) (.node (.leaf (172)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (314)) (.leaf (305))) (.node (.leaf (295)) (.leaf (0)))) (.node (.node (.leaf (214)) (.leaf (0))) (.node (.leaf (239)) (.leaf (0))))) (.node (.node (.node (.leaf (244)) (.leaf (18))) (.node (.leaf (62)) (.leaf (0)))) (.node (.node (.leaf (40)) (.leaf (0))) (.node (.leaf (5)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (273)) (.leaf (98))) (.node (.leaf (3)) (.leaf (0)))) (.node (.node (.leaf (231)) (.leaf (0))) (.node (.leaf (37)) (.leaf (0))))) (.node (.node (.node (.leaf (300)) (.leaf (224))) (.node (.leaf (27)) (.leaf (0)))) (.node (.node (.leaf (145)) (.leaf (0))) (.node (.leaf (32)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (248)) (.leaf (250))) (.node (.leaf (285)) (.leaf (0)))) (.node (.node (.leaf (171)) (.leaf (0))) (.node (.leaf (166)) (.leaf (0))))) (.node (.node (.node (.leaf (237)) (.leaf (0))) (.node (.leaf (157)) (.leaf (0)))) (.node (.node (.leaf (251)) (.leaf (0))) (.node (.leaf (44)) (.leaf (0))))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf (246)) (.leaf (194))) (.node (.leaf (307)) (.leaf (0)))) (.node (.node (.leaf (120)) (.leaf (0))) (.node (.leaf (142)) (.leaf (0))))) (.node (.node (.node (.leaf (274)) (.leaf (275))) (.node (.leaf (6)) (.leaf (0)))) (.node (.node (.leaf (160)) (.leaf (0))) (.node (.leaf (78)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (260)) (.leaf (131))) (.node (.leaf (276)) (.leaf (0)))) (.node (.node (.leaf (105)) (.leaf (0))) (.node (.leaf (91)) (.leaf (0))))) (.node (.node (.node (.leaf (252)) (.leaf (72))) (.node (.leaf (266)) (.leaf (0)))) (.node (.node (.leaf (0)) (.leaf (0))) (.node (.leaf (196)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (255)) (.leaf (263))) (.node (.leaf (163)) (.leaf (0)))) (.node (.node (.leaf (110)) (.leaf (0))) (.node (.leaf (203)) (.leaf (0))))) (.node (.node (.node (.leaf (238)) (.leaf (311))) (.node (.leaf (301)) (.leaf (0)))) (.node (.node (.leaf (29)) (.leaf (0))) (.node (.leaf (179)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (170)) (.leaf (61))) (.node (.leaf (191)) (.leaf (0)))) (.node (.node (.leaf (123)) (.leaf (0))) (.node (.leaf (140)) (.leaf (0))))) (.node (.node (.node (.leaf (134)) (.leaf (208))) (.node (.leaf (253)) (.leaf (0)))) (.node (.node (.leaf (212)) (.leaf (0))) (.node (.leaf (89)) (.leaf (0)))))))) (.node (.node (.node (.node (.node (.node (.leaf (297)) (.leaf (259))) (.node (.leaf (181)) (.leaf (0)))) (.node (.node (.leaf (117)) (.leaf (0))) (.node (.leaf (201)) (.leaf (0))))) (.node (.node (.node (.leaf (287)) (.leaf (10))) (.node (.leaf (90)) (.leaf (0)))) (.node (.node (.leaf (192)) (.leaf (0))) (.node (.leaf (69)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (190)) (.leaf (302))) (.node (.leaf (96)) (.leaf (0)))) (.node (.node (.leaf (232)) (.leaf (0))) (.node (.leaf (184)) (.leaf (0))))) (.node (.node (.node (.leaf (122)) (.leaf (289))) (.node (.leaf (114)) (.leaf (0)))) (.node (.node (.leaf (211)) (.leaf (0))) (.node (.leaf (132)) (.leaf (0))))))) (.node (.node (.node (.node (.node (.leaf (34)) (.leaf (176))) (.node (.leaf (79)) (.leaf (0)))) (.node (.node (.leaf (199)) (.leaf (0))) (.node (.leaf (93)) (.leaf (0))))) (.node (.node (.node (.leaf (229)) (.leaf (85))) (.node (.leaf (270)) (.leaf (0)))) (.node (.node (.leaf (82)) (.leaf (0))) (.node (.leaf (38)) (.leaf (0)))))) (.node (.node (.node (.node (.leaf (282)) (.leaf (279))) (.node (.leaf (241)) (.leaf (0)))) (.node (.node (.leaf (182)) (.leaf (0))) (.node (.leaf (151)) (.leaf (0))))) (.node (.node (.node (.leaf (103)) (.leaf (0))) (.node (.leaf (76)) (.leaf (0)))) (.node (.node (.leaf (234)) (.leaf (0))) (.node (.leaf (129)) (.leaf (0))))))))))
theorem coreSpec_10_2_2_ok : checkCoreSpec coreSpec_10_2_2 = true := by decide

def getCoreSpec (h0 r_eff e : Nat) : CoreSpec :=
  match h0, r_eff, e with
  | 6, 0, 0 => coreSpec_6_0_0
  | 6, 0, 1 => coreSpec_6_0_1
  | 8, 0, 0 => coreSpec_8_0_0
  | 8, 0, 1 => coreSpec_8_0_1
  | 8, 0, 2 => coreSpec_8_0_2
  | 8, 1, 0 => coreSpec_8_1_0
  | 8, 1, 1 => coreSpec_8_1_1
  | 8, 1, 2 => coreSpec_8_1_2
  | 8, 2, 0 => coreSpec_8_2_0
  | 8, 2, 1 => coreSpec_8_2_1
  | 8, 2, 2 => coreSpec_8_2_2
  | 10, 0, 0 => coreSpec_10_0_0
  | 10, 0, 1 => coreSpec_10_0_1
  | 10, 0, 2 => coreSpec_10_0_2
  | 10, 1, 0 => coreSpec_10_1_0
  | 10, 1, 1 => coreSpec_10_1_1
  | 10, 1, 2 => coreSpec_10_1_2
  | 10, 2, 0 => coreSpec_10_2_0
  | 10, 2, 1 => coreSpec_10_2_1
  | 10, 2, 2 => coreSpec_10_2_2
  | _, _, _ => coreSpec_6_0_0

theorem getCoreSpec_ok (h0 r_eff e : Nat)
    (hvalid : (h0 = 6 ∧ r_eff = 0 ∧ (e = 0 ∨ e = 1)) ∨ ((h0 = 8 ∨ h0 = 10) ∧ r_eff < 3 ∧ e < 3)) :
    checkCoreSpec (getCoreSpec h0 r_eff e) = true ∧
    (getCoreSpec h0 r_eff e).h0 = h0 ∧ (getCoreSpec h0 r_eff e).r_eff = r_eff ∧ (getCoreSpec h0 r_eff e).e = e := by
  rcases hvalid with ⟨rfl, rfl, rfl | rfl⟩ | ⟨rfl | rfl, hr, he⟩
  · exact ⟨coreSpec_6_0_0_ok, rfl, rfl, rfl⟩
  · exact ⟨coreSpec_6_0_1_ok, rfl, rfl, rfl⟩
  · have hr' : r_eff = 0 ∨ r_eff = 1 ∨ r_eff = 2 := by omega
    have he' : e = 0 ∨ e = 1 ∨ e = 2 := by omega
    rcases hr' with rfl | rfl | rfl <;> rcases he' with rfl | rfl | rfl
    · exact ⟨coreSpec_8_0_0_ok, rfl, rfl, rfl⟩
    · exact ⟨coreSpec_8_0_1_ok, rfl, rfl, rfl⟩
    · exact ⟨coreSpec_8_0_2_ok, rfl, rfl, rfl⟩
    · exact ⟨coreSpec_8_1_0_ok, rfl, rfl, rfl⟩
    · exact ⟨coreSpec_8_1_1_ok, rfl, rfl, rfl⟩
    · exact ⟨coreSpec_8_1_2_ok, rfl, rfl, rfl⟩
    · exact ⟨coreSpec_8_2_0_ok, rfl, rfl, rfl⟩
    · exact ⟨coreSpec_8_2_1_ok, rfl, rfl, rfl⟩
    · exact ⟨coreSpec_8_2_2_ok, rfl, rfl, rfl⟩
  · have hr' : r_eff = 0 ∨ r_eff = 1 ∨ r_eff = 2 := by omega
    have he' : e = 0 ∨ e = 1 ∨ e = 2 := by omega
    rcases hr' with rfl | rfl | rfl <;> rcases he' with rfl | rfl | rfl
    · exact ⟨coreSpec_10_0_0_ok, rfl, rfl, rfl⟩
    · exact ⟨coreSpec_10_0_1_ok, rfl, rfl, rfl⟩
    · exact ⟨coreSpec_10_0_2_ok, rfl, rfl, rfl⟩
    · exact ⟨coreSpec_10_1_0_ok, rfl, rfl, rfl⟩
    · exact ⟨coreSpec_10_1_1_ok, rfl, rfl, rfl⟩
    · exact ⟨coreSpec_10_1_2_ok, rfl, rfl, rfl⟩
    · exact ⟨coreSpec_10_2_0_ok, rfl, rfl, rfl⟩
    · exact ⟨coreSpec_10_2_1_ok, rfl, rfl, rfl⟩
    · exact ⟨coreSpec_10_2_2_ok, rfl, rfl, rfl⟩

end AbeASMS

/- ===== Module: ASMS_CoreProps.lean ===== -/
/-!
# Soundness Lemmas Unpacking `checkCoreSpec sp = true`

Pure `Init`-only Lean 4 (`v4.36.0`) lemmas unpacking the kernel-verified `checkCoreSpec`
predicate for all 20 finite `CoreSpec`s into algebraic properties over any `lam : Int`.
-/

namespace AbeASMS

structure CoreProps (sp : CoreSpec) : Prop where
  h0_cases : sp.h0 = 6 ∨ sp.h0 = 8 ∨ sp.h0 = 10
  tot_le : sp.totalSlots ≤ 512
  tot_eq : sp.csz * sp.csz + 18 * sp.e + 12 * sp.r_eff = sp.totalSlots
  neg_A00 : ∀ i j, i < 3 → j < 3 →
    sp.coreAt (sp.h0 + 3 + i) (sp.h0 + 3 + j) = affNeg (sp.coreAt (sp.h0 + i) (sp.h0 + j))
  gms4 : ∀ lam, IsGMSWith 4 (fun i j => affEval (sp.coreAt (sp.h0 - 6 + i.val) (sp.h0 - 6 + 7 + j.val)) lam) 0
  gms5 : ∀ lam, IsGMSWith 5 (fun i j => affEval (sp.coreAt (sp.h0 - 2 + i.val) (sp.h0 - 2 + j.val)) lam) 0
  gms7 : ∀ lam, IsGMSWith 7 (fun i j => affEval (sp.coreAt (sp.h0 - 4 + i.val) (sp.h0 - 4 + j.val)) lam) 0
  A00_rows : ∀ lam (i : Fin 3), finSum 3 (fun j => affEval (sp.coreAt (sp.h0 + i.val) (sp.h0 + j.val)) lam) = 0
  A00_cols : ∀ lam (j : Fin 3), finSum 3 (fun i => affEval (sp.coreAt (sp.h0 + i.val) (sp.h0 + j.val)) lam) = 0
  A00_md : ∀ lam, finSum 3 (fun i => affEval (sp.coreAt (sp.h0 + i.val) (sp.h0 + i.val)) lam) = 0
  A01_rows : ∀ lam (i : Fin 3), finSum 3 (fun j => affEval (sp.coreAt (sp.h0 + i.val) (sp.h0 + 3 + j.val)) lam) = 0
  A01_cols : ∀ lam (j : Fin 3), finSum 3 (fun i => affEval (sp.coreAt (sp.h0 + i.val) (sp.h0 + 3 + j.val)) lam) = 0
  A10_eq : ∀ i j, i < 3 → j < 3 →
    sp.coreAt (sp.h0 + 3 + i) (sp.h0 + j) = affNeg (sp.coreAt (sp.h0 + i) (sp.h0 + 3 + j))
  corner_diag : ∀ L, L < sp.h0 / 2 → sp.coreAt (2 * L + 1) (2 * L + 1) = affNeg (sp.coreAt (2 * L) (2 * L))
  corner_anti : ∀ L, L < sp.h0 / 2 → sp.coreAt (2 * L + 1) (2 * L) = affNeg (sp.coreAt (2 * L) (2 * L + 1))
  row_antisym : ∀ L j, L < sp.h0 / 2 → 2 * L + 2 ≤ j → j < sp.csz →
    sp.coreAt (2 * L + 1) j = affNeg (sp.coreAt (2 * L) j)
  col_antisym : ∀ L i, L < sp.h0 / 2 → 2 * L + 2 ≤ i → i < sp.csz →
    sp.coreAt i (2 * L + 1) = affNeg (sp.coreAt i (2 * L))
  row_sum : ∀ L i lam, L < sp.h0 / 2 → 2 * L ≤ i → i < sp.h0 →
    finSum (sp.csz - 2 * L) (fun dj => affEval (sp.coreAt i (2 * L + dj.val)) lam) = 0
  col_sum : ∀ L j lam, L < sp.h0 / 2 → 2 * L ≤ j → j < sp.h0 →
    finSum (sp.csz - 2 * L) (fun di => affEval (sp.coreAt (2 * L + di.val) j) lam) = 0
  bd_sum : ∀ dS lam, dS < 10 → dS ≠ 1 →
    let S := 2 * sp.h0 + 1 + dS
    finSum sp.csz (fun i =>
      if i.val ≤ S ∧ S - i.val < sp.csz ∧ ¬(sp.h0 + 3 ≤ i.val ∧ sp.h0 + 3 ≤ S - i.val) then
        affEval (sp.coreAt i.val (S - i.val)) lam
      else 0) = if dS = 3 then -3 else 0
  extraB_rows : ∀ b lam (i : Fin 3), b < sp.e →
    finSum 3 (fun j => affEval (sp.extraBAt b i.val j.val) lam) = 0
  extraB_cols : ∀ b lam (j : Fin 3), b < sp.e →
    finSum 3 (fun i => affEval (sp.extraBAt b i.val j.val) lam) = 0
  extraP_antisym : ∀ s j, s < sp.r_eff → j < 3 →
    sp.extraPAt s 1 j = affNeg (sp.extraPAt s 0 j)
  extraQ_antisym : ∀ s i, s < sp.r_eff → i < 3 →
    sp.extraQAt s i 1 = affNeg (sp.extraQAt s i 0)
  extraP_row_sum : ∀ s lam, s < sp.r_eff →
    finSum 3 (fun j => affEval (sp.extraPAt s 0 j.val) lam) = 0
  extraQ_col_sum : ∀ s lam, s < sp.r_eff →
    finSum 3 (fun i => affEval (sp.extraQAt s i.val 0) lam) = 0
  extraPQ_sum : ∀ s j lam, s < sp.r_eff → j < 3 →
    affEval (sp.extraPAt s 0 j) lam + affEval (sp.extraQAt s j 0) lam =
      if (sp.h0 = 8 ∧ j = 0) ∨ (sp.h0 = 10 ∧ j = 1) then -6 else 3
  inv_right : ∀ idx, idx < sp.totalSlots →
    sp.invSlot.get idx < sp.totalSlots ∧ sp.slotAff (sp.invSlot.get idx) = targetAff sp.L_max idx
  inv_left : ∀ p, p < sp.totalSlots →
    let idx := affToTargetIdx sp.L_max (sp.slotAff p)
    idx < sp.totalSlots ∧ targetAff sp.L_max idx = sp.slotAff p ∧ sp.invSlot.get idx = p

private theorem finSum_affEval_zero (k : Nat) (f : Nat → Aff) (lam : Int) (h : affSum k f = (0, 0)) :
    finSum k (fun i => affEval (f i.val) lam) = 0 := by
  rw [← affEval_affSum, h]; exact affEval_zero lam

private theorem checkAffQMR_sound (sp : CoreSpec) (r0 c0 k : Nat) (hk : k ≤ 512)
    (h : checkAffQMR sp r0 c0 k = true) :
    (∀ lam (i : Fin k), finSum k (fun j => affEval (sp.coreAt (r0 + i.val) (c0 + j.val)) lam) = 0) ∧
    (∀ lam (j : Fin k), finSum k (fun i => affEval (sp.coreAt (r0 + i.val) (c0 + j.val)) lam) = 0) := by
  simp only [checkAffQMR, Bool.and_eq_true, allR_iff k hk, beq_iff_eq] at h
  refine ⟨fun lam i => finSum_affEval_zero k (fun j => sp.coreAt (r0 + i.val) (c0 + j)) lam (h.1 i.val i.isLt),
          fun lam j => finSum_affEval_zero k (fun i => sp.coreAt (r0 + i) (c0 + j.val)) lam (h.2 j.val j.isLt)⟩

private theorem checkAffGMS_sound (sp : CoreSpec) (r0 c0 k : Nat) (hk : k ≤ 512)
    (h : checkAffGMS sp r0 c0 k = true) :
    ∀ lam, IsGMSWith k (fun i j => affEval (sp.coreAt (r0 + i.val) (c0 + j.val)) lam) 0 := by
  simp only [checkAffGMS, Bool.and_eq_true, beq_iff_eq] at h
  have ⟨hr, hc⟩ := checkAffQMR_sound sp r0 c0 k hk h.1.1
  intro lam
  refine ⟨hr lam, hc lam,
    finSum_affEval_zero k (fun i => sp.coreAt (r0 + i) (c0 + i)) lam h.1.2,
    finSum_affEval_zero k (fun i => sp.coreAt (r0 + i) (c0 + (k - 1 - i))) lam h.2⟩

theorem checkCoreSpec_sound (sp : CoreSpec) (h : checkCoreSpec sp = true) : CoreProps sp := by
  simp only [checkCoreSpec, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hh0, htot_le⟩, htot_eq⟩, hnegA00⟩, hgms4⟩, hgms5⟩, hgms7⟩,
    hA00qmr⟩, hA00md⟩, hA01qmr⟩, _hA10qmr⟩, hA10eq⟩, hanti⟩, hrc⟩, hbd⟩, hexB⟩, hexS⟩, hinvR⟩, hinvL⟩
  have hcsz_le : sp.csz ≤ 512 := by unfold CoreSpec.csz; omega
  have hA00 := checkAffQMR_sound sp sp.h0 sp.h0 3 (by omega) hA00qmr
  have hA01 := checkAffQMR_sound sp sp.h0 (sp.h0 + 3) 3 (by omega) hA01qmr
  have he_le : sp.e ≤ 512 := by omega
  have hr_le : sp.r_eff ≤ 512 := by omega
  refine {
    h0_cases := hh0
    tot_le := htot_le
    tot_eq := htot_eq
    neg_A00 := fun i j hi hj => by
      rw [allR_iff 3 (by omega)] at hnegA00
      have h1 := hnegA00 i hi
      rw [allR_iff 3 (by omega)] at h1
      exact beq_iff_eq.mp (h1 j hj)
    gms4 := checkAffGMS_sound sp (sp.h0 - 6) (sp.h0 - 6 + 7) 4 (by omega) hgms4
    gms5 := checkAffGMS_sound sp (sp.h0 - 2) (sp.h0 - 2) 5 (by omega) hgms5
    gms7 := checkAffGMS_sound sp (sp.h0 - 4) (sp.h0 - 4) 7 (by omega) hgms7
    A00_rows := hA00.1
    A00_cols := hA00.2
    A00_md := fun lam => finSum_affEval_zero 3 (fun i => sp.coreAt (sp.h0 + i) (sp.h0 + i)) lam (beq_iff_eq.mp hA00md)
    A01_rows := hA01.1
    A01_cols := hA01.2
    A10_eq := fun i j hi hj => by
      rw [allR_iff 3 (by omega)] at hA10eq
      have h1 := hA10eq i hi
      rw [allR_iff 3 (by omega)] at h1
      exact beq_iff_eq.mp (h1 j hj)
    corner_diag := fun L hL => by
      rw [allR_iff (sp.h0 / 2) (by omega)] at hanti
      have h1 := hanti L hL
      simp only [Bool.and_eq_true, beq_iff_eq] at h1
      exact h1.1.1.1
    corner_anti := fun L hL => by
      rw [allR_iff (sp.h0 / 2) (by omega)] at hanti
      have h1 := hanti L hL
      simp only [Bool.and_eq_true, beq_iff_eq] at h1
      exact h1.1.1.2
    row_antisym := fun L j hL hj1 hj2 => by
      rw [allR_iff (sp.h0 / 2) (by omega)] at hanti
      have h1 := hanti L hL
      simp only [Bool.and_eq_true] at h1
      have h2 := h1.1.2
      rw [allR_iff (sp.csz - (2 * L + 2)) (by omega)] at h2
      have h3 := beq_iff_eq.mp (h2 (j - (2 * L + 2)) (by omega))
      have hjeq : 2 * L + 2 + (j - (2 * L + 2)) = j := by omega
      rwa [hjeq] at h3
    col_antisym := fun L i hL hi1 hi2 => by
      rw [allR_iff (sp.h0 / 2) (by omega)] at hanti
      have h1 := hanti L hL
      simp only [Bool.and_eq_true] at h1
      have h2 := h1.2
      rw [allR_iff (sp.csz - (2 * L + 2)) (by omega)] at h2
      have h3 := beq_iff_eq.mp (h2 (i - (2 * L + 2)) (by omega))
      have hieq : 2 * L + 2 + (i - (2 * L + 2)) = i := by omega
      rwa [hieq] at h3
    row_sum := fun L i lam hL hi1 hi2 => by
      rw [allR_iff (sp.h0 / 2) (by omega)] at hrc
      have h1 := hrc L hL
      simp only [Bool.and_eq_true] at h1
      have h2 := h1.1
      rw [allR_iff (sp.h0 - 2 * L) (by omega)] at h2
      have h3 := beq_iff_eq.mp (h2 (i - 2 * L) (by omega))
      have hieq : 2 * L + (i - 2 * L) = i := by omega
      rw [hieq] at h3
      exact finSum_affEval_zero (sp.csz - 2 * L) (fun dj => sp.coreAt i (2 * L + dj)) lam h3
    col_sum := fun L j lam hL hj1 hj2 => by
      rw [allR_iff (sp.h0 / 2) (by omega)] at hrc
      have h1 := hrc L hL
      simp only [Bool.and_eq_true] at h1
      have h2 := h1.2
      rw [allR_iff (sp.h0 - 2 * L) (by omega)] at h2
      have h3 := beq_iff_eq.mp (h2 (j - 2 * L) (by omega))
      have hjeq : 2 * L + (j - 2 * L) = j := by omega
      rw [hjeq] at h3
      exact finSum_affEval_zero (sp.csz - 2 * L) (fun di => sp.coreAt (2 * L + di) j) lam h3
    bd_sum := fun dS lam hdS hne1 => by
      rw [allR_iff 10 (by omega)] at hbd
      have h1 := hbd dS hdS
      have hne1b : (dS == 1) = false := by simp [hne1]
      simp only [hne1b, Bool.false_eq_true, ite_false, beq_iff_eq] at h1
      have heval := congrArg (fun x => affEval x lam) h1
      rw [affEval_affSum] at heval
      have hlhs : finSum sp.csz (fun i =>
          if i.val ≤ 2 * sp.h0 + 1 + dS ∧ 2 * sp.h0 + 1 + dS - i.val < sp.csz ∧ ¬(sp.h0 + 3 ≤ i.val ∧ sp.h0 + 3 ≤ 2 * sp.h0 + 1 + dS - i.val) then
            affEval (sp.coreAt i.val (2 * sp.h0 + 1 + dS - i.val)) lam
          else 0) =
        finSum sp.csz (fun i =>
          affEval (if (i.val ≤ 2 * sp.h0 + 1 + dS ∧ 2 * sp.h0 + 1 + dS - i.val < sp.csz) ∧ (!(decide (sp.h0 + 3 ≤ i.val) && decide (sp.h0 + 3 ≤ 2 * sp.h0 + 1 + dS - i.val))) = true then
            sp.coreAt i.val (2 * sp.h0 + 1 + dS - i.val)
          else (0, 0)) lam) := by
        apply finSum_congr; intro i
        by_cases h1' : i.val ≤ 2 * sp.h0 + 1 + dS ∧ 2 * sp.h0 + 1 + dS - i.val < sp.csz ∧ ¬(sp.h0 + 3 ≤ i.val ∧ sp.h0 + 3 ≤ 2 * sp.h0 + 1 + dS - i.val)
        · have h2' : (i.val ≤ 2 * sp.h0 + 1 + dS ∧ 2 * sp.h0 + 1 + dS - i.val < sp.csz) ∧ (!(decide (sp.h0 + 3 ≤ i.val) && decide (sp.h0 + 3 ≤ 2 * sp.h0 + 1 + dS - i.val))) = true := by
            refine ⟨⟨h1'.1, h1'.2.1⟩, ?_⟩
            by_cases ha : sp.h0 + 3 ≤ i.val
            · have hb : ¬(sp.h0 + 3 ≤ 2 * sp.h0 + 1 + dS - i.val) := fun hb => h1'.2.2 ⟨ha, hb⟩
              simp [ha, hb]
            · simp [ha]
          rw [ite_eq_left_of_eq_true _ _ (eq_true h1'), ite_eq_left_of_eq_true _ _ (eq_true h2')]
        · have h2' : ¬((i.val ≤ 2 * sp.h0 + 1 + dS ∧ 2 * sp.h0 + 1 + dS - i.val < sp.csz) ∧ (!(decide (sp.h0 + 3 ≤ i.val) && decide (sp.h0 + 3 ≤ 2 * sp.h0 + 1 + dS - i.val))) = true) := by
            intro ⟨⟨ha, hb⟩, hc⟩
            apply h1'; refine ⟨ha, hb, fun ⟨hx, hy⟩ => ?_⟩
            simp [hx, hy] at hc
          rw [ite_eq_right_of_eq_false _ _ (eq_false h1'), ite_eq_right_of_eq_false _ _ (eq_false h2'), affEval_zero]
      dsimp only
      rw [hlhs, heval]
      by_cases h3 : dS = 3 <;> simp [h3, affEval]
    extraB_rows := fun b lam i hb => by
      rw [allR_iff sp.e he_le] at hexB
      have h1 := (Bool.and_eq_true _ _).mp (hexB b hb)
      have h2 := h1.1
      rw [allR_iff 3 (by omega)] at h2
      exact finSum_affEval_zero 3 (fun j => sp.extraBAt b i.val j) lam (beq_iff_eq.mp (h2 i.val i.isLt))
    extraB_cols := fun b lam j hb => by
      rw [allR_iff sp.e he_le] at hexB
      have h1 := (Bool.and_eq_true _ _).mp (hexB b hb)
      have h2 := h1.2
      rw [allR_iff 3 (by omega)] at h2
      exact finSum_affEval_zero 3 (fun i => sp.extraBAt b i j.val) lam (beq_iff_eq.mp (h2 j.val j.isLt))
    extraP_antisym := fun s j hs hj => by
      rw [allR_iff sp.r_eff hr_le] at hexS
      have h1 := hexS s hs; simp only [Bool.and_eq_true] at h1
      have h2 := h1.1.1.1.1; rw [allR_iff 3 (by omega)] at h2
      exact beq_iff_eq.mp (h2 j hj)
    extraQ_antisym := fun s i hs hi => by
      rw [allR_iff sp.r_eff hr_le] at hexS
      have h1 := hexS s hs; simp only [Bool.and_eq_true] at h1
      have h2 := h1.1.1.1.2; rw [allR_iff 3 (by omega)] at h2
      exact beq_iff_eq.mp (h2 i hi)
    extraP_row_sum := fun s lam hs => by
      rw [allR_iff sp.r_eff hr_le] at hexS
      have h1 := hexS s hs; simp only [Bool.and_eq_true, beq_iff_eq] at h1
      exact finSum_affEval_zero 3 (fun j => sp.extraPAt s 0 j) lam h1.1.1.2
    extraQ_col_sum := fun s lam hs => by
      rw [allR_iff sp.r_eff hr_le] at hexS
      have h1 := hexS s hs; simp only [Bool.and_eq_true, beq_iff_eq] at h1
      exact finSum_affEval_zero 3 (fun i => sp.extraQAt s i 0) lam h1.1.2
    extraPQ_sum := fun s j lam hs hj => by
      rw [allR_iff sp.r_eff hr_le] at hexS
      have h1 := hexS s hs; simp only [Bool.and_eq_true] at h1
      have h2 := h1.2; rw [allR_iff 3 (by omega)] at h2
      have h3 := beq_iff_eq.mp (h2 j hj)
      have h4 := congrArg (fun x => affEval x lam) h3
      rw [affEval_add] at h4
      rw [h4]
      by_cases hc : (sp.h0 = 8 ∧ j = 0) ∨ (sp.h0 = 10 ∧ j = 1)
      · rcases hc with ⟨h8, hj0⟩ | ⟨h10, hj1⟩
        · simp [h8, hj0, affEval]
        · simp [h10, hj1, affEval]
      · have hcb : ((sp.h0 == 8 && j == 0) || (sp.h0 == 10 && j == 1)) = false := by
          simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
          constructor
          · by_cases h8 : sp.h0 = 8
            · right; intro hj0; exact hc (Or.inl ⟨h8, hj0⟩)
            · left; exact h8
          · by_cases h10 : sp.h0 = 10
            · right; intro hj1; exact hc (Or.inr ⟨h10, hj1⟩)
            · left; exact h10
        simp [hc, hcb, affEval]
    inv_right := fun idx hidx => by
      rw [allR_iff sp.totalSlots htot_le] at hinvR
      have h1 := hinvR idx hidx
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
      exact h1
    inv_left := fun p hp => by
      rw [allR_iff sp.totalSlots htot_le] at hinvL
      have h1 := hinvL p hp
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
      exact ⟨h1.1.1, h1.1.2, h1.2⟩
  }

end AbeASMS

/- ===== Module: ASMS_General.lean ===== -/
/-!
# General Construction and Proof of `IsCenteredASMS n` for All Odd `n ≥ 21`

Pure `Init`-only Lean 4 (`v4.36.0`) formalization of the unified construction of centered
`ASMS(n)` for every odd `n ≥ 21` (covering all 9 odd residue classes mod 18), combining:
- The 20 kernel-verified symbolic `CoreSpec`s (`ASMS_Cores` / `ASMS_CoreProps`),
- The explicit extended Langford sequences `L^h_{4,m}` and `QMR*(3,3,3)` bijection (`ASMS_Blocks`),
- Closed-form triangular indexing of the `v43` block pairs,
- Complete bijection proof onto `[-λ, λ]` and uniform subsquare proof for all `3 ≤ k ≤ n - 2` and `k = n`.
-/

namespace AbeASMS

/-! ### 1. Parameters and Arithmetic Identities for Odd `n ≥ 21` -/

def genH0 (n : Nat) : Nat :=
  if n % 6 = 3 then 6 else if n % 6 = 5 then 8 else 10

def genExtraLayers (n : Nat) : Nat := (genH0 n - 6) / 2
def genBaseOff (n : Nat) : Nat := genH0 n - 6
def genCsz (n : Nat) : Nat := genH0 n + 6
def genT (n : Nat) : Nat := (n - genH0 n - 6) / 3
def genWGrid (n : Nat) : Nat := genT n + 2
def genQExtra (n : Nat) : Nat := (genExtraLayers n * genT n) / 3
def genREff (n : Nat) : Nat := (genExtraLayers n * genT n) % 3
def genV43Pairs (n : Nat) : Nat := genT n * (genT n + 1) / 2
def genRemV43 (n : Nat) : Nat := genV43Pairs n - (genT n + genQExtra n)
def genE (n : Nat) : Nat := genRemV43 n % 3
def genFullV43 (n : Nat) : Nat := genRemV43 n / 3
def genM (n : Nat) : Nat := (genT n - 1) / 2 + genT n + genQExtra n + genFullV43 n
def genLam (n : Nat) : Int := ((n * n - 1) / 2 : Nat)
def genSpec (n : Nat) : CoreSpec := getCoreSpec (genH0 n) (genREff n) (genE n)

theorem genH0_cases {n : Nat} (hodd : n % 2 = 1) :
    (n % 6 = 3 ∧ genH0 n = 6 ∧ genExtraLayers n = 0 ∧ genBaseOff n = 0) ∨
    (n % 6 = 5 ∧ genH0 n = 8 ∧ genExtraLayers n = 1 ∧ genBaseOff n = 2) ∨
    (n % 6 = 1 ∧ genH0 n = 10 ∧ genExtraLayers n = 2 ∧ genBaseOff n = 4) := by
  have : n % 6 = 1 ∨ n % 6 = 3 ∨ n % 6 = 5 := by omega
  rcases this with h | h | h
  · right; right; simp [genH0, genExtraLayers, genBaseOff, h]
  · left; simp [genH0, genExtraLayers, genBaseOff, h]
  · right; left; simp [genH0, genExtraLayers, genBaseOff, h]

theorem gen_n_eq {n : Nat} (hn : 21 ≤ n) (hodd : n % 2 = 1) :
    n = genH0 n + 3 * genWGrid n ∧ genT n % 2 = 1 ∧ 3 ≤ genT n ∧ 5 ≤ genWGrid n := by
  have hc := genH0_cases hodd
  unfold genWGrid genT
  rcases hc with ⟨hm, hh, _, _⟩ | ⟨hm, hh, _, _⟩ | ⟨hm, hh, _, _⟩ <;> (rw [hh]; omega)

theorem genV43Pairs_ge {n : Nat} (hn : 21 ≤ n) (hodd : n % 2 = 1) :
    genT n + genQExtra n ≤ genV43Pairs n := by
  have ⟨_, _, ht3, _⟩ := gen_n_eq hn hodd
  have hc := genH0_cases hodd
  unfold genV43Pairs genQExtra
  have h1 : genT n * (genT n + 1) ≥ 4 * genT n := by
    have : genT n + 1 ≥ 4 := by omega
    calc genT n * (genT n + 1) ≥ genT n * 4 := Nat.mul_le_mul_left _ this
      _ = 4 * genT n := Nat.mul_comm _ _
  rcases hc with ⟨_, _, he, _⟩ | ⟨_, _, he, _⟩ | ⟨_, _, he, _⟩ <;> (rw [he]; omega)

theorem genM_ge5 {n : Nat} (hn : 21 ≤ n) (hodd : n % 2 = 1) : 5 ≤ genM n := by
  have ⟨_, _, ht3, _⟩ := gen_n_eq hn hodd
  have hc := genH0_cases hodd
  unfold genM genFullV43 genRemV43 genV43Pairs genQExtra
  by_cases ht5 : 5 ≤ genT n
  · omega
  · have ht_eq : genT n = 3 := by
      have ⟨_, htodd, _, _⟩ := gen_n_eq hn hodd; omega
    rcases hc with ⟨_, _, he, _⟩ | ⟨_, _, he, _⟩ | ⟨_, _, he, _⟩ <;> (rw [he, ht_eq]; omega)

private theorem mod3_tri (t : Nat) : (t * (t - 1) / 2) % 3 = 0 ∨ (t * (t - 1) / 2) % 3 = 1 := by
  have h6 : t % 6 = 0 ∨ t % 6 = 1 ∨ t % 6 = 2 ∨ t % 6 = 3 ∨ t % 6 = 4 ∨ t % 6 = 5 := by omega
  have ht : t = 6 * (t / 6) + t % 6 := by omega
  generalize hq : t / 6 = q at ht
  have hmul6 : ∀ a : Nat, a * (6 * a) = 6 * (a * a) := fun a => Nat.mul_left_comm a 6 a
  have hmul6' : ∀ a : Nat, 6 * a * (6 * a) = 36 * (a * a) := fun a => by
    rw [Nat.mul_assoc, Nat.mul_left_comm a 6, ← Nat.mul_assoc, ← Nat.mul_assoc]
  rcases h6 with hr | hr | hr | hr | hr | hr
  · have hmul : t * (t - 1) = 2 * (3 * (q * (6 * q - 1))) := by
      rw [ht, hr]
      cases q with
      | zero => rfl
      | succ q' =>
        have h1 : 6 * (q' + 1) + 0 = 6 * q' + 6 := by omega
        have h2 : 6 * q' + 6 - 1 = 6 * q' + 5 := by omega
        have h3 : 6 * (q' + 1) - 1 = 6 * q' + 5 := by omega
        rw [h1, h2, h3]
        simp only [Nat.mul_add, Nat.add_mul, hmul6, hmul6']; omega
    omega
  · have hmul : t * (t - 1) = 2 * (3 * (q * (6 * q + 1))) := by
      rw [ht, hr]
      have h1 : 6 * q + 1 - 1 = 6 * q := by omega
      rw [h1]; simp only [Nat.mul_add, Nat.add_mul, hmul6, hmul6']; omega
    omega
  · have hmul : t * (t - 1) = 2 * (3 * (6 * (q * q) + 3 * q) + 1) := by
      rw [ht, hr]
      have h1 : 6 * q + 2 - 1 = 6 * q + 1 := by omega
      rw [h1]; simp only [Nat.mul_add, Nat.add_mul, hmul6']; omega
    omega
  · have hmul : t * (t - 1) = 2 * (3 * (6 * (q * q) + 5 * q + 1)) := by
      rw [ht, hr]
      have h1 : 6 * q + 3 - 1 = 6 * q + 2 := by omega
      rw [h1]; simp only [Nat.mul_add, Nat.add_mul, hmul6']; omega
    omega
  · have hmul : t * (t - 1) = 2 * (3 * (6 * (q * q) + 7 * q + 2)) := by
      rw [ht, hr]
      have h1 : 6 * q + 4 - 1 = 6 * q + 3 := by omega
      rw [h1]; simp only [Nat.mul_add, Nat.add_mul, hmul6']; omega
    omega
  · have hmul : t * (t - 1) = 2 * (3 * (6 * (q * q) + 9 * q + 3) + 1) := by
      rw [ht, hr]
      have h1 : 6 * q + 5 - 1 = 6 * q + 4 := by omega
      rw [h1]; simp only [Nat.mul_add, Nat.add_mul, hmul6']; omega
    omega

theorem genSpec_ok {n : Nat} (hn : 21 ≤ n) (hodd : n % 2 = 1) :
    checkCoreSpec (genSpec n) = true ∧
    (genSpec n).h0 = genH0 n ∧ (genSpec n).r_eff = genREff n ∧ (genSpec n).e = genE n := by
  apply getCoreSpec_ok
  have hc := genH0_cases hodd
  have ⟨_, _, ht3, _⟩ := gen_n_eq hn hodd
  rcases hc with ⟨_, hh, he, _⟩ | ⟨_, hh, he, _⟩ | ⟨_, hh, he, _⟩
  · left
    refine ⟨hh, ?_, ?_⟩
    · unfold genREff; rw [he]; simp
    · unfold genE genRemV43 genV43Pairs genQExtra
      rw [he]
      have hsub : genT n * (genT n + 1) / 2 - (genT n + 0 * genT n / 3) = genT n * (genT n - 1) / 2 := by
        have h1 : genT n * (genT n + 1) = genT n * (genT n - 1) + 2 * genT n := by
          cases ht : genT n with | zero => omega | succ k => simp [Nat.mul_add, Nat.add_mul]; omega
        omega
      rw [hsub]
      exact mod3_tri (genT n)
  · right; exact ⟨Or.inl hh, by unfold genREff; omega, by unfold genE; omega⟩
  · right; exact ⟨Or.inr hh, by unfold genREff; omega, by unfold genE; omega⟩

theorem genSpec_props {n : Nat} (hn : 21 ≤ n) (hodd : n % 2 = 1) :
    CoreProps (genSpec n) :=
  checkCoreSpec_sound (genSpec n) (genSpec_ok hn hodd).1

theorem gen_boundary_eq {n : Nat} (hn : 21 ≤ n) (hodd : n % 2 = 1) :
    40 + 27 * (genM n : Int) = genLam n - ((genSpec n).L_max : Int) := by
  have ⟨hn_eq, htodd, ht3, _⟩ := gen_n_eq hn hodd
  have ⟨_, hh0_eq, hreff_eq, he_eq⟩ := genSpec_ok hn hodd
  have hp := genSpec_props hn hodd
  have htot := hp.tot_eq; clear hp
  unfold CoreSpec.totalSlots CoreSpec.csz at htot
  rw [hh0_eq, hreff_eq, he_eq] at htot
  have hge := genV43Pairs_ge hn hodd
  have hc := genH0_cases hodd
  have hextra_eq : 2 * genExtraLayers n = genH0 n - 6 := by
    rcases hc with ⟨_, hh, he, _⟩ | ⟨_, hh, he, _⟩ | ⟨_, hh, he, _⟩ <;> omega
  have hq : 3 * genQExtra n + genREff n = genExtraLayers n * genT n := by
    unfold genQExtra genREff; omega
  have hrem : 3 * genFullV43 n + genE n = genRemV43 n := by
    unfold genFullV43 genE; omega
  have hrem2 : genRemV43 n + genT n + genQExtra n = genV43Pairs n := by
    unfold genRemV43; omega
  have hv43 : 2 * genV43Pairs n = genT n * (genT n + 1) := by
    unfold genV43Pairs
    have h2 : (genT n * (genT n + 1)) % 2 = 0 := by
      have : (genT n + 1) % 2 = 0 := by omega
      have hdiv : genT n + 1 = 2 * ((genT n + 1) / 2) := by omega
      rw [hdiv]; rw [← Nat.mul_assoc, Nat.mul_comm (genT n) 2, Nat.mul_assoc]; omega
    omega
  have hn2 : n * n = (genH0 n + 6) * (genH0 n + 6) + 6 * genH0 n * genT n + 9 * genT n * genT n + 36 * genT n := by
    have h1 : n = (genH0 n + 6) + 3 * genT n := by unfold genWGrid at hn_eq; omega
    calc n * n = ((genH0 n + 6) + 3 * genT n) * ((genH0 n + 6) + 3 * genT n) :=
          congrArg (fun x => x * x) h1
      _ = (genH0 n + 6) * (genH0 n + 6) + (genH0 n + 6) * (3 * genT n) + (3 * genT n) * (genH0 n + 6) + (3 * genT n) * (3 * genT n) := by
          simp only [Nat.mul_add, Nat.add_mul]; omega
      _ = (genH0 n + 6) * (genH0 n + 6) + 6 * genH0 n * genT n + 9 * genT n * genT n + 36 * genT n := by
          have ha : (genH0 n + 6) * (3 * genT n) = 3 * (genH0 n * genT n) + 18 * genT n := by
            rw [Nat.add_mul, ← Nat.mul_assoc, Nat.mul_comm (genH0 n) 3, Nat.mul_assoc]; omega
          have hb : (3 * genT n) * (genH0 n + 6) = 3 * (genH0 n * genT n) + 18 * genT n := by
            rw [Nat.mul_add, Nat.mul_assoc, Nat.mul_comm (genT n) (genH0 n)]; omega
          have hc1 : (3 * genT n) * (3 * genT n) = 9 * genT n * genT n := by
            rw [Nat.mul_assoc, Nat.mul_left_comm (genT n) 3, ← Nat.mul_assoc, ← Nat.mul_assoc]
          have hd : 6 * genH0 n * genT n = 6 * (genH0 n * genT n) := by rw [Nat.mul_assoc]
          omega
  have hlam : 2 * ((n * n - 1) / 2) + 1 = n * n := by
    have hodd2 : (n * n) % 2 = 1 := by
      have hdiv : n = 2 * (n / 2) + 1 := by omega
      generalize hq2 : n / 2 = q2 at hdiv
      rw [hdiv]
      have hmul2 : 2 * q2 * (2 * q2) = 2 * (q2 * (2 * q2)) := Nat.mul_assoc 2 q2 (2 * q2)
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul, hmul2]; omega
    omega
  have h2et : 12 * (genExtraLayers n * genT n) = 6 * genH0 n * genT n - 36 * genT n := by
    have h1 : 12 * (genExtraLayers n * genT n) = 6 * ((2 * genExtraLayers n) * genT n) := by
      calc 12 * (genExtraLayers n * genT n) = (6 * 2) * (genExtraLayers n * genT n) := rfl
        _ = 6 * ((2 * genExtraLayers n) * genT n) := by simp only [Nat.mul_assoc]
    rw [h1, hextra_eq]
    rcases hc with ⟨_, hh, _, _⟩ | ⟨_, hh, _, _⟩ | ⟨_, hh, _, _⟩ <;> (rw [hh]; simp only [Nat.mul_assoc]; omega)
  have h54m : 54 * genM n + 27 + (54 + 2 * (genSpec n).L_max) = n * n := by
    rw [← htot, hn2]
    unfold genM
    have hodd_t : 54 * ((genT n - 1) / 2) + 27 = 27 * genT n := by omega
    have h18rem : 54 * genFullV43 n + 18 * genE n = 18 * genRemV43 n := by omega
    have h9t2 : 18 * genV43Pairs n = 9 * genT n * genT n + 9 * genT n := by
      have : 18 * genV43Pairs n = 9 * (2 * genV43Pairs n) := by omega
      rw [this, hv43, Nat.mul_add (genT n), Nat.mul_one, Nat.mul_add 9, ← Nat.mul_assoc]
    have h6ge : 36 * genT n ≤ 6 * genH0 n * genT n := by
      rcases hc with ⟨_, hh, _, _⟩ | ⟨_, hh, _, _⟩ | ⟨_, hh, _, _⟩ <;> (rw [hh]; omega)
    omega
  unfold genLam
  omega

/-! ### 2. Closed-Form `v43` Pairing Bijection -/

def IsV43Pair (w s u : Nat) : Prop :=
  s < u ∧ u < w ∧ u ≠ s + 2 ∧ ¬(s = 0 ∧ u = 1)

def v43Idx (t s u : Nat) : Nat :=
  if u = s + 1 then s - 1
  else t + (u - 3) * (u - 2) / 2 + s

def triRow (rem d : Nat) : Nat :=
  if rem < d + 1 then d
  else triRow (rem - (d + 1)) (d + 1)
termination_by rem

theorem triRow_spec (rem d : Nat) :
    d ≤ triRow rem d ∧ triRow rem d * (triRow rem d + 1) / 2 ≤ d * (d + 1) / 2 + rem ∧
    d * (d + 1) / 2 + rem < (triRow rem d + 1) * (triRow rem d + 2) / 2 := by
  unfold triRow
  split
  · next h =>
    have h1 : (d + 1) * (d + 2) / 2 = d * (d + 1) / 2 + (d + 1) := by
      have : (d + 1) * (d + 2) = d * (d + 1) + 2 * (d + 1) := by simp [Nat.mul_add, Nat.add_mul]; omega
      omega
    omega
  · next h =>
    have ih := triRow_spec (rem - (d + 1)) (d + 1)
    have h1 : (d + 1) * (d + 2) / 2 = d * (d + 1) / 2 + (d + 1) := by
      have : (d + 1) * (d + 2) = d * (d + 1) + 2 * (d + 1) := by simp [Nat.mul_add, Nat.add_mul]; omega
      omega
    have hsum : d * (d + 1) / 2 + rem = (d + 1) * (d + 2) / 2 + (rem - (d + 1)) := by omega
    rw [hsum]
    exact ⟨by omega, ih.2.1, ih.2.2⟩
termination_by rem

theorem triRow_unique (rem d k : Nat)
    (h1 : k * (k + 1) / 2 ≤ rem) (h2 : rem < (k + 1) * (k + 2) / 2)
    (hd : d = 0) : triRow rem d = k := by
  subst hd
  have hs := triRow_spec rem 0
  generalize hr : triRow rem 0 = r at hs ⊢
  have hmono : ∀ a b, a < b → (a + 1) * (a + 2) / 2 ≤ b * (b + 1) / 2 := by
    intro a b hab
    have hle : a + 1 ≤ b := by omega
    have hle2 : a + 2 ≤ b + 1 := by omega
    have hm : (a + 1) * (a + 2) ≤ b * (b + 1) := Nat.mul_le_mul hle hle2
    omega
  by_cases hlt : r < k
  · have := hmono r k hlt; omega
  · by_cases hgt : k < r
    · have := hmono k r hgt; omega
    · omega

def v43Inv (t idx : Nat) : Nat × Nat :=
  if idx < t then (idx + 1, idx + 2)
  else
    let rem := idx - t
    let d := triRow rem 0
    (rem - d * (d + 1) / 2, d + 3)

theorem v43Idx_lt {t s u : Nat} (hp : IsV43Pair (t + 2) s u) :
    v43Idx t s u < t * (t + 1) / 2 := by
  rcases hp with ⟨hsu, huw, hne2, hne01⟩
  unfold v43Idx
  split
  · next h =>
    have hs1 : 1 ≤ s := by omega
    have hst : s ≤ t := by omega
    have hle : t ≤ t * (t + 1) / 2 := by
      cases t with
      | zero => omega
      | succ k =>
        have hmul : 2 * (k + 1) ≤ (k + 1) * (k + 2) := by
          calc 2 * (k + 1) = (k + 1) * 2 := Nat.mul_comm _ _
            _ ≤ (k + 1) * (k + 2) := Nat.mul_le_mul_left _ (by omega)
        exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_comm]; exact hmul)
    omega
  · next h =>
    have hu3 : 3 ≤ u := by omega
    have hsle : s ≤ u - 3 := by omega
    have h1 : (u - 3) * (u - 2) / 2 + (u - 2) = (u - 2) * (u - 1) / 2 := by
      have : (u - 2) * (u - 1) = (u - 3) * (u - 2) + 2 * (u - 2) := by
        cases hu : u - 3 with
        | zero =>
          have : u = 3 := by omega
          subst this; rfl
        | succ k =>
          have : u - 2 = k + 2 := by omega
          have : u - 1 = k + 3 := by omega
          rw [‹u - 2 = k + 2›, ‹u - 1 = k + 3›]; simp [Nat.mul_add, Nat.add_mul]; omega
      omega
    have h2 : (u - 2) * (u - 1) ≤ (t - 1) * t :=
      Nat.mul_le_mul (by omega) (by omega)
    have h3 : t + (t - 1) * t / 2 = t * (t + 1) / 2 := by
      have : t * (t + 1) = (t - 1) * t + 2 * t := by
        cases t with | zero => rfl | succ k => simp [Nat.mul_add, Nat.add_mul]; omega
      omega
    omega

theorem v43Inv_valid {t idx : Nat} (hidx : idx < t * (t + 1) / 2) :
    IsV43Pair (t + 2) (v43Inv t idx).1 (v43Inv t idx).2 := by
  unfold v43Inv
  split
  · next h =>
    refine ⟨by omega, by omega, by omega, by omega⟩
  · next h =>
    have hs := triRow_spec (idx - t) 0
    dsimp only
    generalize hd_eq : triRow (idx - t) 0 = d at hs ⊢
    have hstep : (d + 1) * (d + 2) / 2 = d * (d + 1) / 2 + (d + 1) := by
      have : (d + 1) * (d + 2) = d * (d + 1) + 2 * (d + 1) := by simp [Nat.mul_add, Nat.add_mul]; omega
      omega
    have hdt : d + 1 < t := by
      by_cases hlt : d + 1 < t
      · exact hlt
      · have hle : t - 1 ≤ d := by omega
        have hle2 : t ≤ d + 1 := by omega
        have hm : (t - 1) * t ≤ d * (d + 1) := Nat.mul_le_mul hle hle2
        have h3 : t + (t - 1) * t / 2 = t * (t + 1) / 2 := by
          have : t * (t + 1) = (t - 1) * t + 2 * t := by
            cases t with | zero => rfl | succ k => simp [Nat.mul_add, Nat.add_mul]; omega
          omega
        omega
    refine ⟨by omega, by omega, by omega, by omega⟩

theorem v43Inv_left {t s u : Nat} (hp : IsV43Pair (t + 2) s u) :
    v43Inv t (v43Idx t s u) = (s, u) := by
  rcases hp with ⟨hsu, huw, hne2, hne01⟩
  unfold v43Idx v43Inv
  split
  · next h =>
    have hlt : s - 1 < t := by omega
    simp [hlt]; omega
  · next h =>
    have hu3 : 3 ≤ u := by omega
    have hsle : s ≤ u - 3 := by omega
    have hnotlt : ¬(t + (u - 3) * (u - 2) / 2 + s < t) := by omega
    simp only [hnotlt, ite_false]
    have hsub : t + (u - 3) * (u - 2) / 2 + s - t = (u - 3) * (u - 2) / 2 + s := by omega
    rw [hsub]
    have hstep : (u - 3 + 1) * (u - 3 + 2) / 2 = (u - 3) * (u - 2) / 2 + (u - 2) := by
      have h1 : u - 3 + 1 = u - 2 := by omega
      have h2 : u - 3 + 2 = u - 1 := by omega
      rw [h1, h2]
      have : (u - 2) * (u - 1) = (u - 3) * (u - 2) + 2 * (u - 2) := by
        cases hu : u - 3 with
        | zero =>
          have : u = 3 := by omega
          subst this; rfl
        | succ k =>
          have : u - 2 = k + 2 := by omega
          have : u - 1 = k + 3 := by omega
          rw [‹u - 2 = k + 2›, ‹u - 1 = k + 3›]; simp [Nat.mul_add, Nat.add_mul]; omega
      omega
    have htr : triRow ((u - 3) * (u - 2) / 2 + s) 0 = u - 3 := by
      apply triRow_unique _ _ (u - 3)
      · have h1 : u - 3 + 1 = u - 2 := by omega
        rw [h1]; omega
      · omega
      · rfl
    rw [htr]
    have h2 : u - 3 + 1 = u - 2 := by omega
    rw [h2]; simp; omega

theorem v43Inv_right {t idx : Nat} (_hidx : idx < t * (t + 1) / 2) :
    v43Idx t (v43Inv t idx).1 (v43Inv t idx).2 = idx := by
  unfold v43Inv v43Idx
  split
  · next h => dsimp only; rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega : idx + 2 = idx + 1 + 1))]; omega
  · next h =>
    have hs := triRow_spec (idx - t) 0
    dsimp only
    have hstep : ∀ d : Nat, (d + 1) * (d + 2) / 2 = d * (d + 1) / 2 + (d + 1) := fun d => by
      have : (d + 1) * (d + 2) = d * (d + 1) + 2 * (d + 1) := by simp [Nat.mul_add, Nat.add_mul]; omega
      omega
    have hst := hstep (triRow (idx - t) 0)
    have hne : ¬(triRow (idx - t) 0 + 3 = idx - t - triRow (idx - t) 0 * (triRow (idx - t) 0 + 1) / 2 + 1) := by omega
    rw [ite_eq_right_of_eq_false _ _ (eq_false hne)]
    have h1 : triRow (idx - t) 0 + 3 - 3 = triRow (idx - t) 0 := by omega
    have h2 : triRow (idx - t) 0 + 3 - 2 = triRow (idx - t) 0 + 1 := by omega
    rw [h1, h2]; omega

attribute [irreducible] v43Inv

/-! ### 3. Strip-Block Bijection with `±M2` and `±M3` -/

def layerPermInv (L : Nat) (isLm1 : Bool) (c : Nat) : Nat :=
  if !isLm1 then
    match L, c with
    | 0, 0 => 1 | 0, 1 => 2 | 0, _ => 0
    | 1, 0 => 1 | 1, 1 => 0 | 1, _ => 2
    | _, 0 => 0 | _, 1 => 1 | _, _ => 2
  else
    match L, c with
    | 0, 0 => 0 | 0, 1 => 2 | 0, _ => 1
    | 1, 0 => 0 | 1, 1 => 1 | 1, _ => 2
    | _, 0 => 1 | _, 1 => 0 | _, _ => 2

theorem layerPerm_lt (L : Nat) (isLm1 : Bool) (c : Nat) : layerPerm L isLm1 c < 3 := by
  cases isLm1 <;> match L, c with
  | 0, 0 | 0, 1 | 0, _ + 2 | 1, 0 | 1, 1 | 1, _ + 2 | _ + 2, 0 | _ + 2, 1 | _ + 2, _ + 2 => simp [layerPerm]

theorem layerPermInv_lt (L : Nat) (isLm1 : Bool) (c : Nat) : layerPermInv L isLm1 c < 3 := by
  cases isLm1 <;> match L, c with
  | 0, 0 | 0, 1 | 0, _ + 2 | 1, 0 | 1, 1 | 1, _ + 2 | _ + 2, 0 | _ + 2, 1 | _ + 2, _ + 2 => simp [layerPermInv]

theorem layerPermInv_left (L : Nat) (hL : L < 3) (isLm1 : Bool) (c : Nat) (_hc : c < 3) :
    layerPermInv L isLm1 (layerPerm L isLm1 c) = c := by
  cases isLm1 <;> match L, c with
  | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 => decide

theorem layerPermInv_right (L : Nat) (hL : L < 3) (isLm1 : Bool) (c : Nat) (_hc : c < 3) :
    layerPerm L isLm1 (layerPermInv L isLm1 c) = c := by
  cases isLm1 <;> match L, c with
  | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 => decide

theorem makePBase_eq_lSlotVal (m idx : Nat) (r : Fin 3) (b : Bool) (c : Fin 3) :
    makePBase (tripleAt m idx) ⟨2 * r.val + (if b then 1 else 0), by have := r.isLt; cases b <;> simp <;> omega⟩ c =
      lSlotVal m idx (!b) ⟨1, by omega⟩ r ⟨(c.val + 2) % 3, by omega⟩ := by
  rcases r with ⟨r, hr⟩; rcases c with ⟨c, hc⟩
  unfold lSlotVal
  generalize tripleAt m idx = tr
  rcases tr with ⟨x, y, z⟩
  cases b <;> match r, c with
  | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 =>
    simp [makePBase, makeM, makeM2]; try omega

theorem makeQBase_eq_lSlotVal (m idx : Nat) (c : Fin 3) (r : Fin 3) (b : Bool) :
    makeQBase (tripleAt m idx) c ⟨2 * r.val + (if b then 1 else 0), by have := r.isLt; cases b <;> simp <;> omega⟩ =
      lSlotVal m idx b ⟨2, by omega⟩ r c := by
  rcases r with ⟨r, hr⟩; rcases c with ⟨c, hc⟩
  unfold lSlotVal
  generalize tripleAt m idx = tr
  rcases tr with ⟨x, y, z⟩
  cases b <;> match r, c with
  | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 =>
    simp [makeQBase, makeM, makeM3]; try omega

theorem makeLayerP_antisym (tr : Int × Int × Int) (L : Nat) (hL : L < 3) (isLm1 : Bool) (c : Nat) (_hc : c < 3) :
    makeLayerP tr L isLm1 1 c = -makeLayerP tr L isLm1 0 c := by
  simp only [makeLayerP, Nat.mod_eq_of_lt hL]
  exact makePBase_antisym tr ⟨L, hL⟩ ⟨layerPerm L isLm1 c % 3, by omega⟩

theorem makeLayerQ_antisym (tr : Int × Int × Int) (L : Nat) (hL : L < 3) (isLm1 : Bool) (r : Nat) (_hr : r < 3) :
    makeLayerQ tr L isLm1 r 1 = -makeLayerQ tr L isLm1 r 0 := by
  simp only [makeLayerQ, Nat.mod_eq_of_lt hL]
  exact makeQBase_antisym tr ⟨layerPerm L isLm1 r % 3, by omega⟩ ⟨L, hL⟩

/-! ### 4. Tagged Cell Representation and `buildASMS` Definition -/

inductive CellTag where
  | coreSlot (p : Nat)
  | lSlot (idx : Nat) (neg : Bool) (blk : Fin 3) (r c : Fin 3)
  deriving DecidableEq

def ValidTag (n : Nat) : CellTag → Prop
  | .coreSlot p => p < (genSpec n).totalSlots
  | .lSlot idx neg _ _ _ => IsValidLSlot (genM n) idx neg

def tagVal (n : Nat) : CellTag → Int
  | .coreSlot p => affEval ((genSpec n).slotAff p) (genLam n)
  | .lSlot idx neg blk r c => lSlotVal (genM n) idx neg blk r c

def fin3Of (x : Nat) : Fin 3 := ⟨x % 3, Nat.mod_lt x (by decide)⟩

/-- Map a matrix cell `(i, j)` (`i < n, j < n`) to its unique `CellTag`. -/
def cellToTag (n i j : Nat) : CellTag :=
  let h0 := genH0 n
  let csz := genCsz n
  let bo := genBaseOff n
  let t := genT n
  let w := genWGrid n
  let qE := genQExtra n
  let e := genE n
  let c2 := csz * csz
  if i < csz ∧ j < csz ∧ ¬(h0 + 3 ≤ i ∧ h0 + 3 ≤ j) then
    .coreSlot (i * csz + j)
  else if h0 ≤ i ∧ h0 ≤ j then
    let s := (i - h0) / 3
    let u := (j - h0) / 3
    let ri := fin3Of (i - h0)
    let rj := fin3Of (j - h0)
    if s = w - 1 ∧ u = w - 1 then
      .coreSlot ((h0 + 3 + ri.val) * csz + (h0 + 3 + rj.val))
    else if s = w - 3 ∧ u = w - 1 then
      .lSlot 0 false ⟨0, by omega⟩ ri rj
    else if s = w - 2 ∧ u = w - 2 then
      .lSlot 0 false ⟨1, by omega⟩ ri rj
    else if s = w - 1 ∧ u = w - 3 then
      .lSlot 0 false ⟨2, by omega⟩ ri rj
    else if s = u then
      .lSlot (1 + (s - 1) / 2) (decide ((s - 1) % 2 = 1)) ⟨1, by omega⟩ ri rj
    else if u = s + 2 then
      .lSlot (1 + s / 2) (decide (s % 2 = 1)) ⟨0, by omega⟩ ri rj
    else if s = u + 2 then
      .lSlot (1 + u / 2) (decide (u % 2 = 1)) ⟨2, by omega⟩ ri rj
    else
      let lo := min s u
      let hi := max s u
      let neg := decide (u < s)
      let v := v43Idx t lo hi
      if v < t then
        .lSlot (1 + (t - 1) / 2 + v) neg ⟨0, by omega⟩ ri rj
      else if v < t + qE then
        .lSlot (1 + (t - 1) / 2 + t + (v - t)) neg ⟨0, by omega⟩ ri rj
      else if v < t + qE + e then
        let b := v - t - qE
        if neg then .coreSlot (c2 + 9 * e + b * 9 + ri.val * 3 + rj.val)
        else .coreSlot (c2 + b * 9 + ri.val * 3 + rj.val)
      else
        let fv := v - (t + qE + e)
        .lSlot (1 + (t - 1) / 2 + t + qE + fv / 3) neg (fin3Of fv) ri rj
  else if i < h0 ∧ csz ≤ j then
    let k := (j - csz) / 3
    let c := (j - csz) % 3
    if bo ≤ i then
      let r := fin3Of ((i - bo) / 2)
      let b := decide ((i - bo) % 2 = 1)
      .lSlot (1 + (t - 1) / 2 + k) (!b) ⟨1, by omega⟩ r (fin3Of (c + 2))
    else
      let isLm1 := decide (bo = 4 ∧ i < 2)
      let slot := if isLm1 then t + k else k
      if slot < 3 * qE then
        let L := slot % 3
        let pc := layerPerm L isLm1 c
        let b := decide (i % 2 = 1)
        .lSlot (1 + (t - 1) / 2 + t + slot / 3) (!b) ⟨1, by omega⟩ (fin3Of slot) (fin3Of (pc + 2))
      else
        let s := slot - 3 * qE
        .coreSlot (c2 + 18 * e + s * 6 + (i % 2) * 3 + c)
  else
    let k := (i - csz) / 3
    let r := (i - csz) % 3
    if bo ≤ j then
      let rr := fin3Of ((j - bo) / 2)
      let b := decide ((j - bo) % 2 = 1)
      .lSlot (1 + (t - 1) / 2 + k) b ⟨2, by omega⟩ rr (fin3Of r)
    else
      let isLm1 := decide (bo = 4 ∧ j < 2)
      let slot := if isLm1 then t + k else k
      if slot < 3 * qE then
        let L := slot % 3
        let pr := layerPerm L isLm1 r
        let b := decide (j % 2 = 1)
        .lSlot (1 + (t - 1) / 2 + t + slot / 3) b ⟨2, by omega⟩ (fin3Of slot) (fin3Of pr)
      else
        let s := slot - 3 * qE
        .coreSlot (c2 + 18 * e + 6 * genREff n + s * 6 + r * 2 + (j % 2))

/-- Inverse of `cellToTag`: maps any valid `CellTag` back to its unique matrix cell `(i, j)`. -/
def tagToCell (n : Nat) : CellTag → Nat × Nat
  | .coreSlot p =>
    let h0 := genH0 n
    let csz := genCsz n
    let bo := genBaseOff n
    let t := genT n
    let w := genWGrid n
    let qE := genQExtra n
    let rE := genREff n
    let e := genE n
    let c2 := csz * csz
    if p < c2 then
      let i := p / csz
      let j := p % csz
      if h0 + 3 ≤ i ∧ h0 + 3 ≤ j then
        (h0 + 3 * (w - 1) + (i - (h0 + 3)), h0 + 3 * (w - 1) + (j - (h0 + 3)))
      else (i, j)
    else if p < c2 + 9 * e then
      let q := p - c2
      let b := q / 9
      let ri := (q % 9) / 3
      let rj := (q % 9) % 3
      let pr := v43Inv t (t + qE + b)
      (h0 + 3 * pr.1 + ri, h0 + 3 * pr.2 + rj)
    else if p < c2 + 18 * e then
      let q := p - c2 - 9 * e
      let b := q / 9
      let ri := (q % 9) / 3
      let rj := (q % 9) % 3
      let pr := v43Inv t (t + qE + b)
      (h0 + 3 * pr.2 + ri, h0 + 3 * pr.1 + rj)
    else if p < c2 + 18 * e + 6 * rE then
      let q := p - c2 - 18 * e
      let s := q / 6
      let row := (q % 6) / 3
      let c := (q % 6) % 3
      let slot := 3 * qE + s
      let isLm1 := decide (bo = 4 ∧ t ≤ slot)
      let k := if isLm1 then slot - t else slot
      let rowOff := if isLm1 then 0 else bo - 2
      (rowOff + row, csz + 3 * k + c)
    else
      let q := p - c2 - 18 * e - 6 * rE
      let s := q / 6
      let r := (q % 6) / 2
      let col := (q % 6) % 2
      let slot := 3 * qE + s
      let isLm1 := decide (bo = 4 ∧ t ≤ slot)
      let k := if isLm1 then slot - t else slot
      let colOff := if isLm1 then 0 else bo - 2
      (csz + 3 * k + r, colOff + col)
  | .lSlot idx neg blk ri rj =>
    let h0 := genH0 n
    let csz := genCsz n
    let bo := genBaseOff n
    let t := genT n
    let w := genWGrid n
    let qE := genQExtra n
    let e := genE n
    let dCnt := (t - 1) / 2
    if idx = 0 then
      if blk.val = 0 then (h0 + 3 * (w - 3) + ri.val, h0 + 3 * (w - 1) + rj.val)
      else if blk.val = 1 then (h0 + 3 * (w - 2) + ri.val, h0 + 3 * (w - 2) + rj.val)
      else (h0 + 3 * (w - 1) + ri.val, h0 + 3 * (w - 3) + rj.val)
    else if idx ≤ dCnt then
      let p := idx - 1
      let off := if neg then 1 else 0
      if blk.val = 0 then (h0 + 3 * (2 * p + off) + ri.val, h0 + 3 * (2 * p + off + 2) + rj.val)
      else if blk.val = 1 then (h0 + 3 * (2 * p + 1 + off) + ri.val, h0 + 3 * (2 * p + 1 + off) + rj.val)
      else (h0 + 3 * (2 * p + 2 + off) + ri.val, h0 + 3 * (2 * p + off) + rj.val)
    else if idx ≤ dCnt + t then
      let k := idx - (dCnt + 1)
      if blk.val = 0 then
        let pr := v43Inv t k
        if neg then (h0 + 3 * pr.2 + ri.val, h0 + 3 * pr.1 + rj.val)
        else (h0 + 3 * pr.1 + ri.val, h0 + 3 * pr.2 + rj.val)
      else if blk.val = 1 then
        let b := if !neg then 1 else 0
        (bo + 2 * ri.val + b, csz + 3 * k + (rj.val + 1) % 3)
      else
        let b := if neg then 1 else 0
        (csz + 3 * k + rj.val, bo + 2 * ri.val + b)
    else if idx ≤ dCnt + t + qE then
      let grp := idx - (dCnt + t + 1)
      if blk.val = 0 then
        let pr := v43Inv t (t + grp)
        if neg then (h0 + 3 * pr.2 + ri.val, h0 + 3 * pr.1 + rj.val)
        else (h0 + 3 * pr.1 + ri.val, h0 + 3 * pr.2 + rj.val)
      else if blk.val = 1 then
        let slot := 3 * grp + ri.val
        let isLm1 := decide (bo = 4 ∧ t ≤ slot)
        let k := if isLm1 then slot - t else slot
        let rowOff := if isLm1 then 0 else bo - 2
        let c := layerPermInv ri.val isLm1 ((rj.val + 1) % 3)
        let b := if !neg then 1 else 0
        (rowOff + b, csz + 3 * k + c)
      else
        let slot := 3 * grp + ri.val
        let isLm1 := decide (bo = 4 ∧ t ≤ slot)
        let k := if isLm1 then slot - t else slot
        let colOff := if isLm1 then 0 else bo - 2
        let r := layerPermInv ri.val isLm1 rj.val
        let b := if neg then 1 else 0
        (csz + 3 * k + r, colOff + b)
    else
      let fv := (idx - (dCnt + t + qE + 1)) * 3 + blk.val
      let pr := v43Inv t (t + qE + e + fv)
      if neg then (h0 + 3 * pr.2 + ri.val, h0 + 3 * pr.1 + rj.val)
      else (h0 + 3 * pr.1 + ri.val, h0 + 3 * pr.2 + rj.val)

def buildASMSRaw (n i j : Nat) : Int := tagVal n (cellToTag n i j)

def buildASMS (n : Nat) : Fin n → Fin n → Int :=
  fun i j => buildASMSRaw n i.val j.val

/-! ### 5. Value-to-Tag Inverse and Bijection onto `[-λ, λ]` -/

def valToTag (n : Nat) (v : Int) : CellTag :=
  let sp := genSpec n
  let lam := genLam n
  let L := sp.L_max
  if 5 ≤ v ∧ v ≤ 31 then
    .coreSlot (sp.invSlot.get (Int.toNat (v - 5)))
  else if -31 ≤ v ∧ v ≤ -5 then
    .coreSlot (sp.invSlot.get (27 + Int.toNat (-v - 5)))
  else if lam - (L : Int) < v then
    .coreSlot (sp.invSlot.get (54 + Int.toNat (lam - v)))
  else if v < -(lam - (L : Int)) then
    .coreSlot (sp.invSlot.get (54 + L + Int.toNat (v + lam)))
  else
    let res := valToLSlot (genM n) v
    .lSlot res.1 res.2.1 res.2.2.1 res.2.2.2.1 res.2.2.2.2

theorem targetAff_eval_range (L idx : Nat) (lam : Int) (hL : (L : Int) + 32 ≤ lam)
    (hidx : idx < 54 + 2 * L) :
    let v := affEval (targetAff L idx) lam;
    -lam ≤ v ∧ v ≤ lam ∧
    ((idx < 27 ∧ 5 ≤ v ∧ v ≤ 31 ∧ Int.toNat (v - 5) = idx) ∨
     (27 ≤ idx ∧ idx < 54 ∧ -31 ≤ v ∧ v ≤ -5 ∧ 27 + Int.toNat (-v - 5) = idx) ∨
     (54 ≤ idx ∧ idx < 54 + L ∧ lam - (L : Int) < v ∧ 54 + Int.toNat (lam - v) = idx) ∨
     (54 + L ≤ idx ∧ v < -(lam - (L : Int)) ∧ 54 + L + Int.toNat (v + lam) = idx)) := by
  dsimp only
  unfold targetAff affEval
  by_cases h1 : idx < 27
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]
    refine ⟨by omega, by omega, Or.inl ⟨h1, by omega, by omega, by omega⟩⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]
    by_cases h2 : idx < 54
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h2)]
      refine ⟨by omega, by omega, Or.inr (Or.inl ⟨by omega, h2, by omega, by omega, by omega⟩)⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h2)]
      by_cases h3 : idx < 54 + L
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h3)]
        refine ⟨by omega, by omega, Or.inr (Or.inr (Or.inl ⟨by omega, h3, by omega, by omega⟩))⟩
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h3)]
        refine ⟨by omega, by omega, Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩))⟩

theorem tagVal_inRange {n : Nat} (hn : 21 ≤ n) (hodd : n % 2 = 1) {tag : CellTag} (hv : ValidTag n tag) :
    -genLam n ≤ tagVal n tag ∧ tagVal n tag ≤ genLam n := by
  have hm := genM_ge5 hn hodd
  have hbnd := gen_boundary_eq hn hodd
  have hp := genSpec_props hn hodd
  cases tag with
  | coreSlot p =>
    dsimp only [ValidTag, tagVal] at hv ⊢
    have hL : ((genSpec n).L_max : Int) + 32 ≤ genLam n := by omega
    have hinv := hp.inv_left p hv
    rw [← hinv.2.1]
    have hr := targetAff_eval_range (genSpec n).L_max _ (genLam n) hL hinv.1
    exact ⟨hr.1, hr.2.1⟩
  | lSlot idx neg blk r c =>
    dsimp only [ValidTag, tagVal] at hv ⊢
    have hr := lSlotVal_inRange hm hv blk r c
    unfold InLangfordRange at hr
    omega

theorem valToTag_left {n : Nat} (hn : 21 ≤ n) (hodd : n % 2 = 1) {tag : CellTag} (hv : ValidTag n tag) :
    valToTag n (tagVal n tag) = tag := by
  have hm := genM_ge5 hn hodd
  have hbnd := gen_boundary_eq hn hodd
  have hp := genSpec_props hn hodd
  have hL : ((genSpec n).L_max : Int) + 32 ≤ genLam n := by omega
  cases tag with
  | coreSlot p =>
    dsimp only [ValidTag, tagVal] at hv ⊢
    have hinv := hp.inv_left p hv
    let idx := affToTargetIdx (genSpec n).L_max ((genSpec n).slotAff p)
    rw [← hinv.2.1]
    have hr := targetAff_eval_range (genSpec n).L_max idx (genLam n) hL hinv.1
    dsimp only at hr
    unfold valToTag
    rcases hr.2.2 with ⟨_, h5, h31, heq⟩ | ⟨_, _, hm31, hm5, heq⟩ | ⟨_, _, hgt, heq⟩ | ⟨_, hlt, heq⟩
    · have hc1 : 5 ≤ affEval (targetAff (genSpec n).L_max idx) (genLam n) ∧
                 affEval (targetAff (genSpec n).L_max idx) (genLam n) ≤ 31 := ⟨h5, h31⟩
      rw [ite_eq_left_of_eq_true _ _ (eq_true hc1), heq, hinv.2.2]
    · have hc1 : ¬(5 ≤ affEval (targetAff (genSpec n).L_max idx) (genLam n) ∧
                   affEval (targetAff (genSpec n).L_max idx) (genLam n) ≤ 31) := by omega
      have hc2 : -31 ≤ affEval (targetAff (genSpec n).L_max idx) (genLam n) ∧
                 affEval (targetAff (genSpec n).L_max idx) (genLam n) ≤ -5 := ⟨hm31, hm5⟩
      rw [ite_eq_right_of_eq_false _ _ (eq_false hc1), ite_eq_left_of_eq_true _ _ (eq_true hc2), heq, hinv.2.2]
    · have hc1 : ¬(5 ≤ affEval (targetAff (genSpec n).L_max idx) (genLam n) ∧
                   affEval (targetAff (genSpec n).L_max idx) (genLam n) ≤ 31) := by omega
      have hc2 : ¬(-31 ≤ affEval (targetAff (genSpec n).L_max idx) (genLam n) ∧
                   affEval (targetAff (genSpec n).L_max idx) (genLam n) ≤ -5) := by omega
      rw [ite_eq_right_of_eq_false _ _ (eq_false hc1), ite_eq_right_of_eq_false _ _ (eq_false hc2),
          ite_eq_left_of_eq_true _ _ (eq_true hgt), heq, hinv.2.2]
    · have hc1 : ¬(5 ≤ affEval (targetAff (genSpec n).L_max idx) (genLam n) ∧
                   affEval (targetAff (genSpec n).L_max idx) (genLam n) ≤ 31) := by omega
      have hc2 : ¬(-31 ≤ affEval (targetAff (genSpec n).L_max idx) (genLam n) ∧
                   affEval (targetAff (genSpec n).L_max idx) (genLam n) ≤ -5) := by omega
      have hc3 : ¬(genLam n - ((genSpec n).L_max : Int) < affEval (targetAff (genSpec n).L_max idx) (genLam n)) := by omega
      rw [ite_eq_right_of_eq_false _ _ (eq_false hc1), ite_eq_right_of_eq_false _ _ (eq_false hc2),
          ite_eq_right_of_eq_false _ _ (eq_false hc3), ite_eq_left_of_eq_true _ _ (eq_true hlt), heq, hinv.2.2]
  | lSlot idx neg blk r c =>
    dsimp only [ValidTag, tagVal] at hv ⊢
    have hr := lSlotVal_inRange hm hv blk r c
    unfold InLangfordRange at hr
    unfold valToTag
    have hc1 : ¬(5 ≤ lSlotVal (genM n) idx neg blk r c ∧ lSlotVal (genM n) idx neg blk r c ≤ 31) := by omega
    have hc2 : ¬(-31 ≤ lSlotVal (genM n) idx neg blk r c ∧ lSlotVal (genM n) idx neg blk r c ≤ -5) := by omega
    have hc3 : ¬(genLam n - ((genSpec n).L_max : Int) < lSlotVal (genM n) idx neg blk r c) := by omega
    have hc4 : ¬(lSlotVal (genM n) idx neg blk r c < -(genLam n - ((genSpec n).L_max : Int))) := by omega
    rw [ite_eq_right_of_eq_false _ _ (eq_false hc1), ite_eq_right_of_eq_false _ _ (eq_false hc2),
        ite_eq_right_of_eq_false _ _ (eq_false hc3), ite_eq_right_of_eq_false _ _ (eq_false hc4)]
    rw [valToLSlot_left hm hv blk r c]

theorem valToTag_right {n : Nat} (hn : 21 ≤ n) (hodd : n % 2 = 1) {v : Int}
    (hv1 : -genLam n ≤ v) (hv2 : v ≤ genLam n) :
    ValidTag n (valToTag n v) ∧ tagVal n (valToTag n v) = v := by
  have hm := genM_ge5 hn hodd
  have hbnd := gen_boundary_eq hn hodd
  have hp := genSpec_props hn hodd
  unfold valToTag
  by_cases hc1 : 5 ≤ v ∧ v ≤ 31
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hc1)]
    have hidx : Int.toNat (v - 5) < (genSpec n).totalSlots := by unfold CoreSpec.totalSlots; omega
    have hinv := hp.inv_right _ hidx
    refine ⟨hinv.1, ?_⟩
    dsimp only [tagVal]; rw [hinv.2]; unfold targetAff affEval
    have h27 : Int.toNat (v - 5) < 27 := by omega
    simp only [h27, ite_true]; omega
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hc1)]
    by_cases hc2 : -31 ≤ v ∧ v ≤ -5
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hc2)]
      have hidx : 27 + Int.toNat (-v - 5) < (genSpec n).totalSlots := by unfold CoreSpec.totalSlots; omega
      have hinv := hp.inv_right _ hidx
      refine ⟨hinv.1, ?_⟩
      dsimp only [tagVal]; rw [hinv.2]; unfold targetAff affEval
      have h27 : ¬(27 + Int.toNat (-v - 5) < 27) := by omega
      have h54 : 27 + Int.toNat (-v - 5) < 54 := by omega
      simp only [h27, h54, ite_false, ite_true]; omega
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hc2)]
      by_cases hc3 : genLam n - ((genSpec n).L_max : Int) < v
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hc3)]
        have hidx : 54 + Int.toNat (genLam n - v) < (genSpec n).totalSlots := by unfold CoreSpec.totalSlots; omega
        have hinv := hp.inv_right _ hidx
        refine ⟨hinv.1, ?_⟩
        dsimp only [tagVal]; rw [hinv.2]; unfold targetAff affEval
        have h27 : ¬(54 + Int.toNat (genLam n - v) < 27) := by omega
        have h54 : ¬(54 + Int.toNat (genLam n - v) < 54) := by omega
        have hL : 54 + Int.toNat (genLam n - v) < 54 + (genSpec n).L_max := by omega
        simp only [h27, h54, hL, ite_false, ite_true]; omega
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hc3)]
        by_cases hc4 : v < -(genLam n - ((genSpec n).L_max : Int))
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hc4)]
          have hidx : 54 + (genSpec n).L_max + Int.toNat (v + genLam n) < (genSpec n).totalSlots := by
            unfold CoreSpec.totalSlots; omega
          have hinv := hp.inv_right _ hidx
          refine ⟨hinv.1, ?_⟩
          dsimp only [tagVal]; rw [hinv.2]; unfold targetAff affEval
          have h27 : ¬(54 + (genSpec n).L_max + Int.toNat (v + genLam n) < 27) := by omega
          have h54 : ¬(54 + (genSpec n).L_max + Int.toNat (v + genLam n) < 54) := by omega
          have hL : ¬(54 + (genSpec n).L_max + Int.toNat (v + genLam n) < 54 + (genSpec n).L_max) := by omega
          simp only [h27, h54, hL, ite_false]; omega
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hc4)]
          dsimp only [ValidTag, tagVal]
          have hlr : InLangfordRange (genM n) v := by unfold InLangfordRange; omega
          exact valToLSlot_right hm hlr

/-! ### 6. Cell-to-Tag Bijection (`cellToTag` / `tagToCell`) -/

private theorem if_split {α : Sort _} {c : Prop} [Decidable c] {t e : α} {P : α → Prop}
    (h1 : c → P t) (h2 : ¬c → P e) : P (if c then t else e) := by
  by_cases h : c
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]; exact h1 h
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]; exact h2 h

private def TagLeft (n i j : Nat) (tag : CellTag) : Prop :=
  tagToCell n tag = (i, j)

private def TagRight (n : Nat) (tag : CellTag) (ij : Nat × Nat) : Prop :=
  ij.1 < n ∧ ij.2 < n ∧ cellToTag n ij.1 ij.2 = tag

theorem cellToTag_valid {n i j : Nat} (hn : 21 ≤ n) (hodd : n % 2 = 1) (hi : i < n) (hj : j < n) :
    ValidTag n (cellToTag n i j) := by
  have ⟨hn_eq, htodd, ht3, hw5⟩ := gen_n_eq hn hodd
  have ⟨_, hh0_eq, hreff_eq, he_eq⟩ := genSpec_ok hn hodd
  have hp := genSpec_props hn hodd
  have htot := hp.tot_eq; clear hp
  unfold CoreSpec.csz at htot; rw [hh0_eq, hreff_eq, he_eq] at htot
  have hc := genH0_cases hodd
  have hge := genV43Pairs_ge hn hodd
  have hcsz : genCsz n = genH0 n + 6 := rfl
  change genCsz n * genCsz n + 18 * genE n + 12 * genREff n = (genSpec n).totalSlots at htot
  have hq : 3 * genQExtra n + genREff n = genExtraLayers n * genT n := by unfold genQExtra genREff; omega
  have hrem : 3 * genFullV43 n + genE n = genRemV43 n := by unfold genFullV43 genE; omega
  have hrem2 : genRemV43 n + genT n + genQExtra n = genV43Pairs n := by unfold genRemV43; omega
  unfold cellToTag
  dsimp only [fin3Of]
  apply if_split
  · intro h
    dsimp only [ValidTag]
    have hlt : i * genCsz n + j < genCsz n * genCsz n := by
      calc i * genCsz n + j < i * genCsz n + genCsz n := by omega
        _ = (i + 1) * genCsz n := by rw [Nat.add_mul _ 1, Nat.one_mul]
        _ ≤ genCsz n * genCsz n := Nat.mul_le_mul_right _ (by omega)
    omega
  · intro h1
    apply if_split
    · intro h2
      let s := (i - genH0 n) / 3
      let u := (j - genH0 n) / 3
      have hs_lt : s < genWGrid n := by omega
      have hu_lt : u < genWGrid n := by omega
      apply if_split
      · intro h
        dsimp only [ValidTag]
        have hlt : (genH0 n + 3 + (i - genH0 n) % 3) * genCsz n + (genH0 n + 3 + (j - genH0 n) % 3) < genCsz n * genCsz n := by
          calc _ < (genH0 n + 3 + (i - genH0 n) % 3) * genCsz n + genCsz n := by omega
            _ = (genH0 n + 3 + (i - genH0 n) % 3 + 1) * genCsz n := by rw [Nat.add_mul _ 1, Nat.one_mul]
            _ ≤ genCsz n * genCsz n := Nat.mul_le_mul_right _ (by omega)
        omega
      · intro _
        apply if_split
        · intro _; exact ⟨Nat.zero_le _, fun _ => rfl⟩
        · intro _; apply if_split
          · intro _; exact ⟨Nat.zero_le _, fun _ => rfl⟩
          · intro _; apply if_split
            · intro _; exact ⟨Nat.zero_le _, fun _ => rfl⟩
            · intro _; apply if_split
              · intro hsu
                dsimp only [ValidTag, IsValidLSlot]; unfold genM genWGrid at *; omega
              · intro _; apply if_split
                · intro hsu
                  dsimp only [ValidTag, IsValidLSlot]; unfold genM genWGrid at *; omega
                · intro _; apply if_split
                  · intro hsu
                    dsimp only [ValidTag, IsValidLSlot]; unfold genM genWGrid at *; omega
                  · intro hne3
                    have hp_v43 : IsV43Pair (genT n + 2) (min s u) (max s u) := by
                      unfold genWGrid at hs_lt hu_lt
                      refine ⟨by omega, by omega, by omega, ?_⟩
                      intro ⟨hlo0, hhi1⟩
                      apply h1
                      have : (s = 0 ∧ u = 1) ∨ (s = 1 ∧ u = 0) := by omega
                      rcases this with ⟨hs0, hu1⟩ | ⟨hs1, hu0⟩ <;> omega
                    have hvlt := v43Idx_lt hp_v43
                    change v43Idx (genT n) (min s u) (max s u) < genV43Pairs n at hvlt; dsimp only [s, u] at hvlt
                    apply if_split
                    · intro _; dsimp only [ValidTag, IsValidLSlot]; unfold genM; omega
                    · intro _; apply if_split
                      · intro _; dsimp only [ValidTag, IsValidLSlot]; unfold genM; omega
                      · intro _; apply if_split
                        · intro hlt_e
                          apply if_split <;> (intro _; dsimp only [ValidTag]; omega)
                        · intro _; dsimp only [ValidTag, IsValidLSlot]; unfold genM; omega
    · intro h2
      apply if_split
      · intro h3
        have hk : (j - genCsz n) / 3 < genT n := by unfold genWGrid at hn_eq; omega
        apply if_split
        · intro _; dsimp only [ValidTag, IsValidLSlot]; unfold genM; omega
        · intro _; apply if_split
          · intro _; dsimp only [ValidTag, IsValidLSlot]; unfold genM; omega
          · intro hge_q
            dsimp only [ValidTag]
            have hslot_lt : (if decide (genBaseOff n = 4 ∧ i < 2) then genT n + (j - genCsz n) / 3 else (j - genCsz n) / 3) < 3 * genQExtra n + genREff n := by
              rw [hq]
              rcases hc with ⟨_, hh, he, hb⟩ | ⟨_, hh, he, hb⟩ | ⟨_, hh, he, hb⟩
              · omega
              · rw [hb, he]; simp; omega
              · rw [hb, he]; split <;> omega
            omega
      · intro h3
        have hi_ge : genCsz n ≤ i := by omega
        have hj_lt : j < genH0 n := by omega
        have hk : (i - genCsz n) / 3 < genT n := by unfold genWGrid at hn_eq; omega
        apply if_split
        · intro _; dsimp only [ValidTag, IsValidLSlot]; unfold genM; omega
        · intro _; apply if_split
          · intro _; dsimp only [ValidTag, IsValidLSlot]; unfold genM; omega
          · intro hge_q
            dsimp only [ValidTag]
            have hslot_lt : (if decide (genBaseOff n = 4 ∧ j < 2) then genT n + (i - genCsz n) / 3 else (i - genCsz n) / 3) < 3 * genQExtra n + genREff n := by
              rw [hq]
              rcases hc with ⟨_, hh, he, hb⟩ | ⟨_, hh, he, hb⟩ | ⟨_, hh, he, hb⟩
              · omega
              · rw [hb, he]; simp; omega
              · rw [hb, he]; split <;> omega
            omega

set_option linter.unusedSimpArgs false in
theorem tagToCell_left {n i j : Nat} (hn : 21 ≤ n) (hodd : n % 2 = 1) (hi : i < n) (hj : j < n) :
    tagToCell n (cellToTag n i j) = (i, j) := by
  have ⟨hn_eq, htodd, ht3, hw5⟩ := gen_n_eq hn hodd
  have hc := genH0_cases hodd
  have hge := genV43Pairs_ge hn hodd
  have hcsz : genCsz n = genH0 n + 6 := rfl
  have hq : 3 * genQExtra n + genREff n = genExtraLayers n * genT n := by unfold genQExtra genREff; omega
  have hrem : 3 * genFullV43 n + genE n = genRemV43 n := by unfold genFullV43 genE; omega
  have hrem2 : genRemV43 n + genT n + genQExtra n = genV43Pairs n := by unfold genRemV43; omega
  change TagLeft n i j (cellToTag n i j)
  unfold cellToTag
  dsimp only [fin3Of]
  apply if_split
  · intro h
    dsimp only [TagLeft]; unfold tagToCell; simp only [show (1 : Nat) ≠ 0 from by decide, show (2 : Nat) ≠ 0 from by decide, show (2 : Nat) ≠ 1 from by decide, ite_true, ite_false]
    have hlt : i * genCsz n + j < genCsz n * genCsz n := by
      calc i * genCsz n + j < i * genCsz n + genCsz n := by omega
        _ = (i + 1) * genCsz n := by rw [Nat.add_mul _ 1, Nat.one_mul]
        _ ≤ genCsz n * genCsz n := Nat.mul_le_mul_right _ (by omega)
    have hdiv : (i * genCsz n + j) / genCsz n = i := by
      rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt h.2.1]; omega
    have hmod : (i * genCsz n + j) % genCsz n = j := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt h.2.1]
    rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
    rw [hdiv, hmod, ite_eq_right_of_eq_false _ _ (eq_false h.2.2)]
  · intro h1
    apply if_split
    · intro h2
      let s := (i - genH0 n) / 3
      let u := (j - genH0 n) / 3
      have hs_lt : s < genWGrid n := by omega
      have hu_lt : u < genWGrid n := by omega
      have hi_eq : genH0 n + 3 * s + (i - genH0 n) % 3 = i := by omega
      have hj_eq : genH0 n + 3 * u + (j - genH0 n) % 3 = j := by omega
      apply if_split
      · intro h
        dsimp only [TagLeft]; unfold tagToCell; simp only [show (1 : Nat) ≠ 0 from by decide, show (2 : Nat) ≠ 0 from by decide, show (2 : Nat) ≠ 1 from by decide, ite_true, ite_false]
        let ri := (i - genH0 n) % 3
        let rj := (j - genH0 n) % 3
        have hlt : (genH0 n + 3 + ri) * genCsz n + (genH0 n + 3 + rj) < genCsz n * genCsz n := by
          calc _ < (genH0 n + 3 + ri) * genCsz n + genCsz n := by omega
            _ = (genH0 n + 3 + ri + 1) * genCsz n := by rw [Nat.add_mul _ 1, Nat.one_mul]
            _ ≤ genCsz n * genCsz n := Nat.mul_le_mul_right _ (by omega)
        have hdiv : ((genH0 n + 3 + ri) * genCsz n + (genH0 n + 3 + rj)) / genCsz n = genH0 n + 3 + ri := by
          rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega)]; omega
        have hmod : ((genH0 n + 3 + ri) * genCsz n + (genH0 n + 3 + rj)) % genCsz n = genH0 n + 3 + rj := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
        rw [hdiv, hmod]
        have hge3 : genH0 n + 3 ≤ genH0 n + 3 + ri ∧ genH0 n + 3 ≤ genH0 n + 3 + rj := by omega
        rw [ite_eq_left_of_eq_true _ _ (eq_true hge3)]
        apply Prod.ext <;> dsimp only <;> omega
      · intro hneW
        apply if_split
        · intro h; dsimp only [TagLeft]; unfold tagToCell; simp only [show (1 : Nat) ≠ 0 from by decide, show (2 : Nat) ≠ 0 from by decide, show (2 : Nat) ≠ 1 from by decide, ite_true, ite_false]; apply Prod.ext <;> dsimp only <;> omega
        · intro hne0a
          apply if_split
          · intro h; dsimp only [TagLeft]; unfold tagToCell; simp only [show (1 : Nat) ≠ 0 from by decide, show (2 : Nat) ≠ 0 from by decide, show (2 : Nat) ≠ 1 from by decide, ite_true, ite_false]; apply Prod.ext <;> dsimp only <;> omega
          · intro hne0b
            apply if_split
            · intro h; dsimp only [TagLeft]; unfold tagToCell; simp only [show (1 : Nat) ≠ 0 from by decide, show (2 : Nat) ≠ 0 from by decide, show (2 : Nat) ≠ 1 from by decide, ite_true, ite_false]; apply Prod.ext <;> dsimp only <;> omega
            · intro hne0c
              apply if_split
              · intro hsu
                have hs1 : 1 ≤ s := by
                  by_cases hs1 : 1 ≤ s; exact hs1; exfalso; apply h1; omega
                have hs_le : s ≤ genWGrid n - 3 := by omega
                dsimp only [TagLeft]; unfold tagToCell; simp only [show (1 : Nat) ≠ 0 from by decide, show (2 : Nat) ≠ 0 from by decide, show (2 : Nat) ≠ 1 from by decide, ite_true, ite_false]
                have hc1 : ¬(1 + (s - 1) / 2 = 0) := by omega
                have hc2 : 1 + (s - 1) / 2 ≤ (genT n - 1) / 2 := by unfold genWGrid at *; omega
                rw [ite_eq_right_of_eq_false _ _ (eq_false hc1), ite_eq_left_of_eq_true _ _ (eq_true hc2)]
                by_cases hpar : ((i - genH0 n) / 3 - 1) % 2 = 1 <;> (simp only [hpar, decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false]; apply Prod.ext <;> dsimp only <;> omega)
              · intro hne1
                apply if_split
                · intro hsu
                  have hs_le : s ≤ genWGrid n - 4 := by omega
                  dsimp only [TagLeft]; unfold tagToCell; simp only [show (1 : Nat) ≠ 0 from by decide, show (2 : Nat) ≠ 0 from by decide, show (2 : Nat) ≠ 1 from by decide, ite_true, ite_false]
                  have hc1 : ¬(1 + s / 2 = 0) := by omega
                  have hc2 : 1 + s / 2 ≤ (genT n - 1) / 2 := by unfold genWGrid at *; omega
                  rw [ite_eq_right_of_eq_false _ _ (eq_false hc1), ite_eq_left_of_eq_true _ _ (eq_true hc2)]
                  by_cases hpar : (i - genH0 n) / 3 % 2 = 1 <;> (simp only [hpar, decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false]; apply Prod.ext <;> dsimp only <;> omega)
                · intro hne2
                  apply if_split
                  · intro hsu
                    have hu_le : u ≤ genWGrid n - 4 := by omega
                    dsimp only [TagLeft]; unfold tagToCell; simp only [show (1 : Nat) ≠ 0 from by decide, show (2 : Nat) ≠ 0 from by decide, show (2 : Nat) ≠ 1 from by decide, ite_true, ite_false]
                    have hc1 : ¬(1 + u / 2 = 0) := by omega
                    have hc2 : 1 + u / 2 ≤ (genT n - 1) / 2 := by unfold genWGrid at *; omega
                    rw [ite_eq_right_of_eq_false _ _ (eq_false hc1), ite_eq_left_of_eq_true _ _ (eq_true hc2)]
                    by_cases hpar : (j - genH0 n) / 3 % 2 = 1 <;> (simp only [hpar, decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false]; apply Prod.ext <;> dsimp only <;> omega)
                  · intro hne3
                    have hp_v43 : IsV43Pair (genT n + 2) (min s u) (max s u) := by
                      unfold genWGrid at hs_lt hu_lt
                      refine ⟨by omega, by omega, by omega, ?_⟩
                      intro ⟨hlo0, hhi1⟩; apply h1
                      have : (s = 0 ∧ u = 1) ∨ (s = 1 ∧ u = 0) := by omega
                      rcases this with ⟨hs0, hu1⟩ | ⟨hs1, hu0⟩ <;> omega
                    have hinv := v43Inv_left hp_v43; dsimp only [s, u] at hinv
                    have hvlt := v43Idx_lt hp_v43; dsimp only [s, u] at hvlt
                    change v43Idx (genT n) (min s u) (max s u) < genV43Pairs n at hvlt; dsimp only [s, u] at hvlt
                    let v := v43Idx (genT n) (min ((i - genH0 n) / 3) ((j - genH0 n) / 3)) (max ((i - genH0 n) / 3) ((j - genH0 n) / 3))
                    apply if_split
                    · intro hvt
                      dsimp only [TagLeft]; unfold tagToCell; simp only [show (1 : Nat) ≠ 0 from by decide, show (2 : Nat) ≠ 0 from by decide, show (2 : Nat) ≠ 1 from by decide, ite_true, ite_false]
                      have hc1 : ¬(1 + (genT n - 1) / 2 + v = 0) := by omega
                      have hc2 : ¬(1 + (genT n - 1) / 2 + v ≤ (genT n - 1) / 2) := by omega
                      have hc3 : 1 + (genT n - 1) / 2 + v ≤ (genT n - 1) / 2 + genT n := by omega
                      rw [ite_eq_right_of_eq_false _ _ (eq_false hc1),
                          ite_eq_right_of_eq_false _ _ (eq_false hc2),
                          ite_eq_left_of_eq_true _ _ (eq_true hc3)]
                      have hsub : 1 + (genT n - 1) / 2 + v - ((genT n - 1) / 2 + 1) = v := by omega
                      dsimp only [v] at hsub ⊢; rw [hsub, hinv]
                      by_cases hlt : (j - genH0 n) / 3 < (i - genH0 n) / 3 <;> (simp only [hlt, decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false]; apply Prod.ext <;> dsimp only <;> omega)
                    · intro hvt
                      apply if_split
                      · intro hvq
                        dsimp only [TagLeft]; unfold tagToCell; simp only [show (1 : Nat) ≠ 0 from by decide, show (2 : Nat) ≠ 0 from by decide, show (2 : Nat) ≠ 1 from by decide, ite_true, ite_false]
                        have hc1 : ¬(1 + (genT n - 1) / 2 + genT n + (v - genT n) = 0) := by omega
                        have hc2 : ¬(1 + (genT n - 1) / 2 + genT n + (v - genT n) ≤ (genT n - 1) / 2) := by omega
                        have hc3 : ¬(1 + (genT n - 1) / 2 + genT n + (v - genT n) ≤ (genT n - 1) / 2 + genT n) := by omega
                        have hc4 : 1 + (genT n - 1) / 2 + genT n + (v - genT n) ≤ (genT n - 1) / 2 + genT n + genQExtra n := by omega
                        rw [ite_eq_right_of_eq_false _ _ (eq_false hc1),
                            ite_eq_right_of_eq_false _ _ (eq_false hc2),
                            ite_eq_right_of_eq_false _ _ (eq_false hc3),
                            ite_eq_left_of_eq_true _ _ (eq_true hc4)]
                        have hsub : genT n + (1 + (genT n - 1) / 2 + genT n + (v - genT n) - ((genT n - 1) / 2 + genT n + 1)) = v := by omega
                        dsimp only [v] at hsub ⊢; rw [hsub, hinv]
                        by_cases hlt : (j - genH0 n) / 3 < (i - genH0 n) / 3 <;> (simp only [hlt, decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false]; apply Prod.ext <;> dsimp only <;> omega)
                      · intro hvq
                        apply if_split
                        · intro hve
                          by_cases hlt : (j - genH0 n) / 3 < (i - genH0 n) / 3
                          · simp only [decide_eq_true hlt, ite_true]
                            dsimp only [TagLeft]; unfold tagToCell; simp only [show (1 : Nat) ≠ 0 from by decide, show (2 : Nat) ≠ 0 from by decide, show (2 : Nat) ≠ 1 from by decide, ite_true, ite_false]
                            let b := v - genT n - genQExtra n
                            let ri := (i - genH0 n) % 3
                            let rj := (j - genH0 n) % 3
                            let p := genCsz n * genCsz n + 9 * genE n + b * 9 + ri * 3 + rj
                            have h1' : ¬(p < genCsz n * genCsz n) := by omega
                            have h2' : ¬(p < genCsz n * genCsz n + 9 * genE n) := by omega
                            have h3' : p < genCsz n * genCsz n + 18 * genE n := by omega
                            rw [ite_eq_right_of_eq_false _ _ (eq_false h1'),
                                ite_eq_right_of_eq_false _ _ (eq_false h2'),
                                ite_eq_left_of_eq_true _ _ (eq_true h3')]
                            have hq_eq : p - genCsz n * genCsz n - 9 * genE n = b * 9 + (ri * 3 + rj) := by omega
                            have hb_eq : (b * 9 + (ri * 3 + rj)) / 9 = b := by omega
                            have hri_eq : (b * 9 + (ri * 3 + rj)) % 9 / 3 = ri := by omega
                            have hrj_eq : (b * 9 + (ri * 3 + rj)) % 9 % 3 = rj := by omega
                            have hv_eq : genT n + genQExtra n + b = v := by omega
                            dsimp only [p, b, ri, rj, v] at hq_eq hb_eq hri_eq hrj_eq hv_eq ⊢; rw [hq_eq, hb_eq, hri_eq, hrj_eq, hv_eq, hinv]
                            apply Prod.ext <;> dsimp only <;> omega
                          · simp only [decide_eq_false hlt, Bool.false_eq_true, ite_false]
                            dsimp only [TagLeft]; unfold tagToCell; simp only [show (1 : Nat) ≠ 0 from by decide, show (2 : Nat) ≠ 0 from by decide, show (2 : Nat) ≠ 1 from by decide, ite_true, ite_false]
                            let b := v - genT n - genQExtra n
                            let ri := (i - genH0 n) % 3
                            let rj := (j - genH0 n) % 3
                            let p := genCsz n * genCsz n + b * 9 + ri * 3 + rj
                            have h1' : ¬(p < genCsz n * genCsz n) := by omega
                            have h2' : p < genCsz n * genCsz n + 9 * genE n := by omega
                            rw [ite_eq_right_of_eq_false _ _ (eq_false h1'),
                                ite_eq_left_of_eq_true _ _ (eq_true h2')]
                            have hq_eq : p - genCsz n * genCsz n = b * 9 + (ri * 3 + rj) := by omega
                            have hb_eq : (b * 9 + (ri * 3 + rj)) / 9 = b := by omega
                            have hri_eq : (b * 9 + (ri * 3 + rj)) % 9 / 3 = ri := by omega
                            have hrj_eq : (b * 9 + (ri * 3 + rj)) % 9 % 3 = rj := by omega
                            have hv_eq : genT n + genQExtra n + b = v := by omega
                            dsimp only [p, b, ri, rj, v] at hq_eq hb_eq hri_eq hrj_eq hv_eq ⊢; rw [hq_eq, hb_eq, hri_eq, hrj_eq, hv_eq, hinv]
                            apply Prod.ext <;> dsimp only <;> omega
                        · intro hve
                          dsimp only [TagLeft]; unfold tagToCell; simp only [show (1 : Nat) ≠ 0 from by decide, show (2 : Nat) ≠ 0 from by decide, show (2 : Nat) ≠ 1 from by decide, ite_true, ite_false]
                          let fv := v - (genT n + genQExtra n + genE n)
                          have hc1 : ¬(1 + (genT n - 1) / 2 + genT n + genQExtra n + fv / 3 = 0) := by omega
                          have hc2 : ¬(1 + (genT n - 1) / 2 + genT n + genQExtra n + fv / 3 ≤ (genT n - 1) / 2) := by omega
                          have hc3 : ¬(1 + (genT n - 1) / 2 + genT n + genQExtra n + fv / 3 ≤ (genT n - 1) / 2 + genT n) := by omega
                          have hc4 : ¬(1 + (genT n - 1) / 2 + genT n + genQExtra n + fv / 3 ≤ (genT n - 1) / 2 + genT n + genQExtra n) := by omega
                          rw [ite_eq_right_of_eq_false _ _ (eq_false hc1),
                              ite_eq_right_of_eq_false _ _ (eq_false hc2),
                              ite_eq_right_of_eq_false _ _ (eq_false hc3),
                              ite_eq_right_of_eq_false _ _ (eq_false hc4)]
                          have hfv : genT n + genQExtra n + genE n + ((1 + (genT n - 1) / 2 + genT n + genQExtra n + fv / 3 - ((genT n - 1) / 2 + genT n + genQExtra n + 1)) * 3 + fv % 3) = v := by omega
                          dsimp only [fv, v] at hfv ⊢; rw [hfv, hinv]
                          by_cases hlt : (j - genH0 n) / 3 < (i - genH0 n) / 3 <;> (simp only [hlt, decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false]; apply Prod.ext <;> dsimp only <;> omega)
    · intro h2
      apply if_split
      · intro h3
        have hk : (j - genCsz n) / 3 < genT n := by unfold genWGrid at hn_eq; omega
        apply if_split
        · intro hbo
          dsimp only [TagLeft]; unfold tagToCell; simp only [show (1 : Nat) ≠ 0 from by decide, show (2 : Nat) ≠ 0 from by decide, show (2 : Nat) ≠ 1 from by decide, ite_true, ite_false]
          have hc1 : ¬(1 + (genT n - 1) / 2 + (j - genCsz n) / 3 = 0) := by omega
          have hc2 : ¬(1 + (genT n - 1) / 2 + (j - genCsz n) / 3 ≤ (genT n - 1) / 2) := by omega
          have hc3 : 1 + (genT n - 1) / 2 + (j - genCsz n) / 3 ≤ (genT n - 1) / 2 + genT n := by omega
          rw [ite_eq_right_of_eq_false _ _ (eq_false hc1),
              ite_eq_right_of_eq_false _ _ (eq_false hc2),
              ite_eq_left_of_eq_true _ _ (eq_true hc3)]
          have hbo_lt : (i - genBaseOff n) / 2 < 3 := by unfold genBaseOff at *; omega
          by_cases hpar : (i - genBaseOff n) % 2 = 1 <;> (simp [hpar]; omega)
        · intro hbo
          let k := (j - genCsz n) / 3
          let c := (j - genCsz n) % 3
          let isLm1 := decide (genBaseOff n = 4 ∧ i < 2)
          let slot := if isLm1 then genT n + k else k
          have hrowOff : (if decide (genBaseOff n = 4 ∧ genT n ≤ slot) then 0 else genBaseOff n - 2) + i % 2 = i := by
            rcases hc with ⟨_, hh, _, hb⟩ | ⟨_, hh, _, hb⟩ | ⟨_, hh, _, hb⟩
            · omega
            · simp [isLm1, slot, hb]; omega
            · by_cases hi2 : i < 2
              · have his : isLm1 = true := by simp [isLm1, hb, hi2]
                have hsl : slot = genT n + k := by simp [slot, his]
                have hdec : decide (genBaseOff n = 4 ∧ genT n ≤ slot) = true := by simp [hb, hsl]
                rw [hdec]; simp; omega
              · have his : isLm1 = false := by simp [isLm1, hb, hi2]
                have hsl : slot = k := by simp [slot, his]
                have hdec : decide (genBaseOff n = 4 ∧ genT n ≤ slot) = false := by simp [hb, hsl]; omega
                rw [hdec]; simp [hb]; omega
          have hk_back : (if decide (genBaseOff n = 4 ∧ genT n ≤ slot) then slot - genT n else slot) = k := by
            rcases hc with ⟨_, hh, _, hb⟩ | ⟨_, hh, _, hb⟩ | ⟨_, hh, _, hb⟩
            · omega
            · simp [isLm1, slot, hb]
            · by_cases hi2 : i < 2
              · have his : isLm1 = true := by simp [isLm1, hb, hi2]
                have hsl : slot = genT n + k := by simp [slot, his]
                have hdec : decide (genBaseOff n = 4 ∧ genT n ≤ slot) = true := by simp [hb, hsl]
                rw [hdec, hsl]; simp
              · have his : isLm1 = false := by simp [isLm1, hb, hi2]
                have hsl : slot = k := by simp [slot, his]
                have hdec : decide (genBaseOff n = 4 ∧ genT n ≤ slot) = false := by simp [hb, hsl]; omega
                rw [hdec, hsl]; simp
          have his_eq : decide (genBaseOff n = 4 ∧ genT n ≤ slot) = isLm1 := by
            rcases hc with ⟨_, hh, _, hb⟩ | ⟨_, hh, _, hb⟩ | ⟨_, hh, _, hb⟩
            · omega
            · simp [isLm1, slot, hb]
            · by_cases hi2 : i < 2
              · have his : isLm1 = true := by simp [isLm1, hb, hi2]
                have hsl : slot = genT n + k := by simp [slot, his]
                simp [hb, hsl, his]
              · have his : isLm1 = false := by simp [isLm1, hb, hi2]
                have hsl : slot = k := by simp [slot, his]
                simp [hb, hsl, his]; omega
          apply if_split
          · intro hsq
            change slot < 3 * genQExtra n at hsq
            dsimp only [TagLeft]; unfold tagToCell; simp only [show (1 : Nat) ≠ 0 from by decide, show (2 : Nat) ≠ 0 from by decide, show (2 : Nat) ≠ 1 from by decide, ite_true, ite_false]
            have hc1 : ¬(1 + (genT n - 1) / 2 + genT n + slot / 3 = 0) := by omega
            have hc2 : ¬(1 + (genT n - 1) / 2 + genT n + slot / 3 ≤ (genT n - 1) / 2) := by omega
            have hc3 : ¬(1 + (genT n - 1) / 2 + genT n + slot / 3 ≤ (genT n - 1) / 2 + genT n) := by omega
            have hc4 : 1 + (genT n - 1) / 2 + genT n + slot / 3 ≤ (genT n - 1) / 2 + genT n + genQExtra n := by omega
            rw [ite_eq_right_of_eq_false _ _ (eq_false hc1),
                ite_eq_right_of_eq_false _ _ (eq_false hc2),
                ite_eq_right_of_eq_false _ _ (eq_false hc3),
                ite_eq_left_of_eq_true _ _ (eq_true hc4)]
            have hsl_eq : 3 * (1 + (genT n - 1) / 2 + genT n + slot / 3 - ((genT n - 1) / 2 + genT n + 1)) + slot % 3 = slot := by omega
            have hmod3 : ((layerPerm (slot % 3) isLm1 c + 2) % 3 + 1) % 3 = layerPerm (slot % 3) isLm1 c := by
              have := layerPerm_lt (slot % 3) isLm1 c; omega
            have hnotnot : !(!decide (i % 2 = 1)) = decide (i % 2 = 1) := by cases decide (i % 2 = 1) <;> rfl
            have hlp : layerPermInv (slot % 3) (decide (genBaseOff n = 4 ∧ genT n ≤ slot)) (layerPerm (slot % 3) isLm1 c) = c := by rw [his_eq]; exact layerPermInv_left _ (by omega) _ _ (by omega)
            have hb_eq : (if decide (i % 2 = 1) = true then 1 else 0) = i % 2 := by
              by_cases hpar : i % 2 = 1 <;> simp [hpar] <;> omega
            dsimp only [slot, isLm1, k, c] at hsl_eq hmod3 hlp hrowOff hk_back ⊢; simp only [Bool.not_not]; rw [hsl_eq, hmod3, hlp, hb_eq, hrowOff, hk_back]
            apply Prod.ext <;> dsimp only <;> omega
          · intro hsq
            change ¬(slot < 3 * genQExtra n) at hsq
            dsimp only [TagLeft]; unfold tagToCell; simp only [show (1 : Nat) ≠ 0 from by decide, show (2 : Nat) ≠ 0 from by decide, show (2 : Nat) ≠ 1 from by decide, ite_true, ite_false]
            let s := slot - 3 * genQExtra n
            have hs_lt : s < genREff n := by
              have : slot < 3 * genQExtra n + genREff n := by
                rw [hq]
                rcases hc with ⟨_, hh, he, hb⟩ | ⟨_, hh, he, hb⟩ | ⟨_, hh, he, hb⟩
                · omega
                · simp [isLm1, slot, hb, he]; omega
                · simp only [isLm1, slot, hb, he]; split <;> omega
              omega
            let p := genCsz n * genCsz n + 18 * genE n + s * 6 + i % 2 * 3 + c
            have h1' : ¬(p < genCsz n * genCsz n) := by omega
            have h2' : ¬(p < genCsz n * genCsz n + 9 * genE n) := by omega
            have h3' : ¬(p < genCsz n * genCsz n + 18 * genE n) := by omega
            have h4' : p < genCsz n * genCsz n + 18 * genE n + 6 * genREff n := by omega
            rw [ite_eq_right_of_eq_false _ _ (eq_false h1'),
                ite_eq_right_of_eq_false _ _ (eq_false h2'),
                ite_eq_right_of_eq_false _ _ (eq_false h3'),
                ite_eq_left_of_eq_true _ _ (eq_true h4')]
            have hq_eq : p - genCsz n * genCsz n - 18 * genE n = s * 6 + (i % 2 * 3 + c) := by omega
            have hs_eq : (s * 6 + (i % 2 * 3 + c)) / 6 = s := by omega
            have hr_eq : (s * 6 + (i % 2 * 3 + c)) % 6 / 3 = i % 2 := by omega
            have hc_eq : (s * 6 + (i % 2 * 3 + c)) % 6 % 3 = c := by omega
            have hsl_eq : 3 * genQExtra n + s = slot := by omega
            rw [hq_eq, hs_eq, hr_eq, hc_eq, hsl_eq, hrowOff, hk_back]
            apply Prod.ext <;> dsimp only <;> omega
      · intro h3
        have hi_ge : genCsz n ≤ i := by omega
        have hj_lt : j < genH0 n := by omega
        have hk : (i - genCsz n) / 3 < genT n := by unfold genWGrid at hn_eq; omega
        apply if_split
        · intro hbo
          dsimp only [TagLeft]; unfold tagToCell; simp only [show (1 : Nat) ≠ 0 from by decide, show (2 : Nat) ≠ 0 from by decide, show (2 : Nat) ≠ 1 from by decide, ite_true, ite_false]
          have hc1 : ¬(1 + (genT n - 1) / 2 + (i - genCsz n) / 3 = 0) := by omega
          have hc2 : ¬(1 + (genT n - 1) / 2 + (i - genCsz n) / 3 ≤ (genT n - 1) / 2) := by omega
          have hc3 : 1 + (genT n - 1) / 2 + (i - genCsz n) / 3 ≤ (genT n - 1) / 2 + genT n := by omega
          rw [ite_eq_right_of_eq_false _ _ (eq_false hc1),
              ite_eq_right_of_eq_false _ _ (eq_false hc2),
              ite_eq_left_of_eq_true _ _ (eq_true hc3)]
          have hbo_lt : (j - genBaseOff n) / 2 < 3 := by unfold genBaseOff at *; omega
          by_cases hpar : (j - genBaseOff n) % 2 = 1 <;> (simp [hpar]; omega)
        · intro hbo
          let k := (i - genCsz n) / 3
          let r := (i - genCsz n) % 3
          let isLm1 := decide (genBaseOff n = 4 ∧ j < 2)
          let slot := if isLm1 then genT n + k else k
          have hcolOff : (if decide (genBaseOff n = 4 ∧ genT n ≤ slot) then 0 else genBaseOff n - 2) + j % 2 = j := by
            rcases hc with ⟨_, hh, _, hb⟩ | ⟨_, hh, _, hb⟩ | ⟨_, hh, _, hb⟩
            · omega
            · simp [isLm1, slot, hb]; omega
            · by_cases hj2 : j < 2
              · have his : isLm1 = true := by simp [isLm1, hb, hj2]
                have hsl : slot = genT n + k := by simp [slot, his]
                have hdec : decide (genBaseOff n = 4 ∧ genT n ≤ slot) = true := by simp [hb, hsl]
                rw [hdec]; simp; omega
              · have his : isLm1 = false := by simp [isLm1, hb, hj2]
                have hsl : slot = k := by simp [slot, his]
                have hdec : decide (genBaseOff n = 4 ∧ genT n ≤ slot) = false := by simp [hb, hsl]; omega
                rw [hdec]; simp [hb]; omega
          have hk_back : (if decide (genBaseOff n = 4 ∧ genT n ≤ slot) then slot - genT n else slot) = k := by
            rcases hc with ⟨_, hh, _, hb⟩ | ⟨_, hh, _, hb⟩ | ⟨_, hh, _, hb⟩
            · omega
            · simp [isLm1, slot, hb]
            · by_cases hj2 : j < 2
              · have his : isLm1 = true := by simp [isLm1, hb, hj2]
                have hsl : slot = genT n + k := by simp [slot, his]
                have hdec : decide (genBaseOff n = 4 ∧ genT n ≤ slot) = true := by simp [hb, hsl]
                rw [hdec, hsl]; simp
              · have his : isLm1 = false := by simp [isLm1, hb, hj2]
                have hsl : slot = k := by simp [slot, his]
                have hdec : decide (genBaseOff n = 4 ∧ genT n ≤ slot) = false := by simp [hb, hsl]; omega
                rw [hdec, hsl]; simp
          have his_eq : decide (genBaseOff n = 4 ∧ genT n ≤ slot) = isLm1 := by
            rcases hc with ⟨_, hh, _, hb⟩ | ⟨_, hh, _, hb⟩ | ⟨_, hh, _, hb⟩
            · omega
            · simp [isLm1, slot, hb]
            · by_cases hj2 : j < 2
              · have his : isLm1 = true := by simp [isLm1, hb, hj2]
                have hsl : slot = genT n + k := by simp [slot, his]
                simp [hb, hsl, his]
              · have his : isLm1 = false := by simp [isLm1, hb, hj2]
                have hsl : slot = k := by simp [slot, his]
                simp [hb, hsl, his]; omega
          apply if_split
          · intro hsq
            change slot < 3 * genQExtra n at hsq
            dsimp only [TagLeft]; unfold tagToCell; simp only [show (1 : Nat) ≠ 0 from by decide, show (2 : Nat) ≠ 0 from by decide, show (2 : Nat) ≠ 1 from by decide, ite_true, ite_false]
            have hc1 : ¬(1 + (genT n - 1) / 2 + genT n + slot / 3 = 0) := by omega
            have hc2 : ¬(1 + (genT n - 1) / 2 + genT n + slot / 3 ≤ (genT n - 1) / 2) := by omega
            have hc3 : ¬(1 + (genT n - 1) / 2 + genT n + slot / 3 ≤ (genT n - 1) / 2 + genT n) := by omega
            have hc4 : 1 + (genT n - 1) / 2 + genT n + slot / 3 ≤ (genT n - 1) / 2 + genT n + genQExtra n := by omega
            rw [ite_eq_right_of_eq_false _ _ (eq_false hc1),
                ite_eq_right_of_eq_false _ _ (eq_false hc2),
                ite_eq_right_of_eq_false _ _ (eq_false hc3),
                ite_eq_left_of_eq_true _ _ (eq_true hc4)]
            have hsl_eq : 3 * (1 + (genT n - 1) / 2 + genT n + slot / 3 - ((genT n - 1) / 2 + genT n + 1)) + slot % 3 = slot := by omega
            have hmod3 : layerPerm (slot % 3) isLm1 r % 3 = layerPerm (slot % 3) isLm1 r := Nat.mod_eq_of_lt (layerPerm_lt _ _ _)
            have hlp : layerPermInv (slot % 3) (decide (genBaseOff n = 4 ∧ genT n ≤ slot)) (layerPerm (slot % 3) isLm1 r) = r := by rw [his_eq]; exact layerPermInv_left _ (by omega) _ _ (by omega)
            have hb_eq : (if decide (j % 2 = 1) = true then 1 else 0) = j % 2 := by
              by_cases hpar : j % 2 = 1 <;> simp [hpar] <;> omega
            dsimp only [slot, isLm1, k, r] at hsl_eq hmod3 hlp hcolOff hk_back ⊢; rw [hsl_eq, hmod3, hlp, hb_eq, hcolOff, hk_back]
            apply Prod.ext <;> dsimp only <;> omega
          · intro hsq
            change ¬(slot < 3 * genQExtra n) at hsq
            dsimp only [TagLeft]; unfold tagToCell; simp only [show (1 : Nat) ≠ 0 from by decide, show (2 : Nat) ≠ 0 from by decide, show (2 : Nat) ≠ 1 from by decide, ite_true, ite_false]
            let s := slot - 3 * genQExtra n
            let p := genCsz n * genCsz n + 18 * genE n + 6 * genREff n + s * 6 + r * 2 + j % 2
            have h1' : ¬(p < genCsz n * genCsz n) := by omega
            have h2' : ¬(p < genCsz n * genCsz n + 9 * genE n) := by omega
            have h3' : ¬(p < genCsz n * genCsz n + 18 * genE n) := by omega
            have h4' : ¬(p < genCsz n * genCsz n + 18 * genE n + 6 * genREff n) := by omega
            rw [ite_eq_right_of_eq_false _ _ (eq_false h1'),
                ite_eq_right_of_eq_false _ _ (eq_false h2'),
                ite_eq_right_of_eq_false _ _ (eq_false h3'),
                ite_eq_right_of_eq_false _ _ (eq_false h4')]
            have hq_eq : p - genCsz n * genCsz n - 18 * genE n - 6 * genREff n = s * 6 + (r * 2 + j % 2) := by omega
            have hs_eq : (s * 6 + (r * 2 + j % 2)) / 6 = s := by omega
            have hr_eq : (s * 6 + (r * 2 + j % 2)) % 6 / 2 = r := by omega
            have hj_eq : (s * 6 + (r * 2 + j % 2)) % 6 % 2 = j % 2 := by omega
            have hsl_eq : 3 * genQExtra n + s = slot := by omega
            rw [hq_eq, hs_eq, hr_eq, hj_eq, hsl_eq, hcolOff, hk_back]
            apply Prod.ext <;> dsimp only <;> omega

private theorem arith_k (d idx : Nat) (h : ¬idx ≤ d) :
    1 + d + (idx - (d + 1)) = idx := by omega

private theorem arith_grp (d t idx : Nat) (h : ¬idx ≤ d + t) :
    1 + d + t + (t + (idx - (d + t + 1)) - t) = idx := by omega

private theorem arith_grp2 (d t idx : Nat) (h : ¬idx ≤ d + t) :
    1 + d + t + (idx - (d + t + 1)) = idx := by omega

private theorem arith_fv_idx (d t qE e idx b : Nat) (h : ¬idx ≤ d + t + qE) (hb : b < 3) :
    1 + d + t + qE + (t + qE + e + ((idx - (d + t + qE + 1)) * 3 + b) - (t + qE + e)) / 3 = idx := by omega

private theorem arith_fv_blk (t qE e a b : Nat) (hb : b < 3) :
    (t + qE + e + (a * 3 + b) - (t + qE + e)) % 3 = b := by omega

private theorem arith_didx (idx : Nat) (neg : Bool) (h : idx ≠ 0) :
    1 + (2 * (idx - 1) + if neg = true then 1 else 0) / 2 = idx := by
  cases neg <;> simp <;> omega

private theorem arith_didx1 (idx : Nat) (neg : Bool) (h : idx ≠ 0) :
    1 + (2 * (idx - 1) + 1 + (if neg = true then 1 else 0) - 1) / 2 = idx := by
  cases neg <;> simp <;> omega

private theorem arith_dneg (idx : Nat) (neg : Bool) :
    decide ((2 * (idx - 1) + if neg = true then 1 else 0) % 2 = 1) = neg := by
  cases neg <;> simp <;> omega

private theorem arith_dneg1 (idx : Nat) (neg : Bool) :
    decide ((2 * (idx - 1) + 1 + (if neg = true then 1 else 0) - 1) % 2 = 1) = neg := by
  cases neg <;> simp <;> omega

private theorem arith_e1 (c2 t qE p : Nat) (h : ¬p < c2) :
    c2 + (t + qE + (p - c2) / 9 - t - qE) * 9 + (p - c2) % 9 / 3 * 3 + (p - c2) % 9 % 3 = p := by omega

private theorem arith_e2 (c2 e t qE p : Nat) (h : ¬p < c2 + 9 * e) :
    c2 + 9 * e + (t + qE + (p - c2 - 9 * e) / 9 - t - qE) * 9 + (p - c2 - 9 * e) % 9 / 3 * 3 + (p - c2 - 9 * e) % 9 % 3 = p := by omega

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 1600000 in
theorem tagToCell_right {n : Nat} (hn : 21 ≤ n) (hodd : n % 2 = 1) {tag : CellTag} (hv : ValidTag n tag) :
    let ij := tagToCell n tag
    ij.1 < n ∧ ij.2 < n ∧ cellToTag n ij.1 ij.2 = tag := by
  have ⟨hn_eq, htodd, ht3, hw5⟩ := gen_n_eq hn hodd
  have ⟨_, hh0_eq, hreff_eq, he_eq⟩ := genSpec_ok hn hodd
  have hp := genSpec_props hn hodd
  have htot := hp.tot_eq; clear hp
  unfold CoreSpec.csz at htot; rw [hh0_eq, hreff_eq, he_eq] at htot
  have hc := genH0_cases hodd
  have hge := genV43Pairs_ge hn hodd
  have hcsz : genCsz n = genH0 n + 6 := rfl
  change genCsz n * genCsz n + 18 * genE n + 12 * genREff n = (genSpec n).totalSlots at htot
  have hq : 3 * genQExtra n + genREff n = genExtraLayers n * genT n := by unfold genQExtra genREff; omega
  have hrem : 3 * genFullV43 n + genE n = genRemV43 n := by unfold genFullV43 genE; omega
  have hrem2 : genRemV43 n + genT n + genQExtra n = genV43Pairs n := by unfold genRemV43; omega
  change TagRight n tag (tagToCell n tag)
  cases tag with
  | coreSlot p =>
    dsimp only [ValidTag] at hv
    unfold tagToCell; dsimp only
    apply if_split
    · intro hp1
      have hi : p / genCsz n < genCsz n := Nat.div_lt_of_lt_mul hp1
      have hj : p % genCsz n < genCsz n := Nat.mod_lt _ (by omega)
      apply if_split
      · intro hge3
        simp only [TagRight, show (1 : Nat) ≠ 0 from by decide, show (2 : Nat) ≠ 0 from by decide, show (2 : Nat) ≠ 1 from by decide, Bool.false_eq_true, ite_true, ite_false]; refine ⟨by omega, by omega, ?_⟩
        unfold cellToTag; dsimp only
        have hc1 : ¬(genH0 n + 3 * (genWGrid n - 1) + (p / genCsz n - (genH0 n + 3)) < genCsz n ∧
                     genH0 n + 3 * (genWGrid n - 1) + (p % genCsz n - (genH0 n + 3)) < genCsz n ∧
                     ¬(genH0 n + 3 ≤ genH0 n + 3 * (genWGrid n - 1) + (p / genCsz n - (genH0 n + 3)) ∧
                       genH0 n + 3 ≤ genH0 n + 3 * (genWGrid n - 1) + (p % genCsz n - (genH0 n + 3)))) := by omega
        have hc2 : genH0 n ≤ genH0 n + 3 * (genWGrid n - 1) + (p / genCsz n - (genH0 n + 3)) ∧
                   genH0 n ≤ genH0 n + 3 * (genWGrid n - 1) + (p % genCsz n - (genH0 n + 3)) := by omega
        rw [ite_eq_right_of_eq_false _ _ (eq_false hc1), ite_eq_left_of_eq_true _ _ (eq_true hc2)]
        have hs : (genH0 n + 3 * (genWGrid n - 1) + (p / genCsz n - (genH0 n + 3)) - genH0 n) / 3 = genWGrid n - 1 := by omega
        have hu : (genH0 n + 3 * (genWGrid n - 1) + (p % genCsz n - (genH0 n + 3)) - genH0 n) / 3 = genWGrid n - 1 := by omega
        have hri : (genH0 n + 3 * (genWGrid n - 1) + (p / genCsz n - (genH0 n + 3)) - genH0 n) % 3 = p / genCsz n - (genH0 n + 3) := by omega
        have hrj : (genH0 n + 3 * (genWGrid n - 1) + (p % genCsz n - (genH0 n + 3)) - genH0 n) % 3 = p % genCsz n - (genH0 n + 3) := by omega
        have hsu_eq : (genH0 n + 3 * (genWGrid n - 1) + (p / genCsz n - (genH0 n + 3)) - genH0 n) / 3 = genWGrid n - 1 ∧ (genH0 n + 3 * (genWGrid n - 1) + (p % genCsz n - (genH0 n + 3)) - genH0 n) / 3 = genWGrid n - 1 := ⟨hs, hu⟩
        rw [ite_eq_left_of_eq_true _ _ (eq_true hsu_eq)]
        congr 1
        dsimp only [fin3Of]; rw [hri, hrj]
        have h1a : genH0 n + 3 + (p / genCsz n - (genH0 n + 3)) = p / genCsz n := by omega
        have h2a : genH0 n + 3 + (p % genCsz n - (genH0 n + 3)) = p % genCsz n := by omega
        rw [h1a, h2a]; exact Nat.div_add_mod' p (genCsz n)
      · intro hge3
        simp only [TagRight, show (1 : Nat) ≠ 0 from by decide, show (2 : Nat) ≠ 0 from by decide, show (2 : Nat) ≠ 1 from by decide, Bool.false_eq_true, ite_true, ite_false]; refine ⟨by omega, by omega, ?_⟩
        unfold cellToTag; dsimp only
        have hc1 : p / genCsz n < genCsz n ∧ p % genCsz n < genCsz n ∧ ¬(genH0 n + 3 ≤ p / genCsz n ∧ genH0 n + 3 ≤ p % genCsz n) := ⟨hi, hj, hge3⟩
        rw [ite_eq_left_of_eq_true _ _ (eq_true hc1)]
        congr 1; exact Nat.div_add_mod' p (genCsz n)
    · intro hp1
      apply if_split
      · intro hp2
        let q := p - genCsz n * genCsz n
        let b := q / 9
        have hb : b < genE n := by omega
        have hvidx : genT n + genQExtra n + b < genT n * (genT n + 1) / 2 := by unfold genV43Pairs at *; omega
        have hpr := v43Inv_valid hvidx
        have hback := v43Inv_right hvidx
        let pr := v43Inv (genT n) (genT n + genQExtra n + (p - genCsz n * genCsz n) / 9)
        rcases hpr with ⟨hsu, huw, hne2, hne01⟩
        dsimp only [b, q] at hsu huw hne2 hne01 hback
        have hsu' : pr.1 < pr.2 := hsu
        have huw' : pr.2 < genT n + 2 := huw
        have hne2' : pr.2 ≠ pr.1 + 2 := hne2
        simp only [TagRight, show (1 : Nat) ≠ 0 from by decide, show (2 : Nat) ≠ 0 from by decide, show (2 : Nat) ≠ 1 from by decide, Bool.false_eq_true, ite_true, ite_false]; refine ⟨by unfold genWGrid at *; omega, by unfold genWGrid at *; omega, ?_⟩
        unfold cellToTag; dsimp only
        have h1 : ¬(genH0 n + 3 * pr.1 + q % 9 / 3 < genCsz n ∧ genH0 n + 3 * pr.2 + q % 9 % 3 < genCsz n ∧
                    ¬(genH0 n + 3 ≤ genH0 n + 3 * pr.1 + q % 9 / 3 ∧ genH0 n + 3 ≤ genH0 n + 3 * pr.2 + q % 9 % 3)) := by dsimp only [pr, b, q]; omega
        have h2 : genH0 n ≤ genH0 n + 3 * pr.1 + q % 9 / 3 ∧ genH0 n ≤ genH0 n + 3 * pr.2 + q % 9 % 3 := by omega
        rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_left_of_eq_true _ _ (eq_true h2)]
        have hs : (genH0 n + 3 * pr.1 + q % 9 / 3 - genH0 n) / 3 = pr.1 := by omega
        have hu : (genH0 n + 3 * pr.2 + q % 9 % 3 - genH0 n) / 3 = pr.2 := by omega
        have hri : (genH0 n + 3 * pr.1 + q % 9 / 3 - genH0 n) % 3 = q % 9 / 3 := by omega
        have hrj : (genH0 n + 3 * pr.2 + q % 9 % 3 - genH0 n) % 3 = q % 9 % 3 := by omega
        rw [hs, hu]
        have he1 : ¬(pr.1 = genWGrid n - 1 ∧ pr.2 = genWGrid n - 1) := by omega
        have he2 : ¬(pr.1 = genWGrid n - 3 ∧ pr.2 = genWGrid n - 1) := by omega
        have he3 : ¬(pr.1 = genWGrid n - 2 ∧ pr.2 = genWGrid n - 2) := by omega
        have he4 : ¬(pr.1 = genWGrid n - 1 ∧ pr.2 = genWGrid n - 3) := by omega
        have he5 : ¬(pr.1 = pr.2) := by omega
        have he6 : ¬(pr.2 = pr.1 + 2) := by omega
        have he7 : ¬(pr.1 = pr.2 + 2) := by omega
        rw [ite_eq_right_of_eq_false _ _ (eq_false he1), ite_eq_right_of_eq_false _ _ (eq_false he2),
            ite_eq_right_of_eq_false _ _ (eq_false he3), ite_eq_right_of_eq_false _ _ (eq_false he4),
            ite_eq_right_of_eq_false _ _ (eq_false he5), ite_eq_right_of_eq_false _ _ (eq_false he6),
            ite_eq_right_of_eq_false _ _ (eq_false he7)]
        have hmin : min pr.1 pr.2 = pr.1 := by omega
        have hmax : max pr.1 pr.2 = pr.2 := by omega
        rw [hmin, hmax, hback]
        have hn1 : ¬(genT n + genQExtra n + b < genT n) := by omega
        have hn2 : ¬(genT n + genQExtra n + b < genT n + genQExtra n) := by omega
        have hn3 : genT n + genQExtra n + b < genT n + genQExtra n + genE n := by omega
        have hneg : ¬(pr.2 < pr.1) := by omega
        rw [ite_eq_right_of_eq_false _ _ (eq_false hn1), ite_eq_right_of_eq_false _ _ (eq_false hn2),
            ite_eq_left_of_eq_true _ _ (eq_true hn3)]
        simp only [decide_eq_false hneg, Bool.false_eq_true, ite_false]
        dsimp only [pr, b, q] at hri hrj; congr 1; dsimp only [fin3Of]; rw [hri, hrj]; exact arith_e1 _ _ _ _ hp1
      · intro hp2
        apply if_split
        · intro hp3
          let q := p - genCsz n * genCsz n - 9 * genE n
          let b := q / 9
          have hb : b < genE n := by omega
          have hvidx : genT n + genQExtra n + b < genT n * (genT n + 1) / 2 := by unfold genV43Pairs at *; omega
          have hpr := v43Inv_valid hvidx
          have hback := v43Inv_right hvidx
          let pr := v43Inv (genT n) (genT n + genQExtra n + (p - genCsz n * genCsz n - 9 * genE n) / 9)
          rcases hpr with ⟨hsu, huw, hne2, hne01⟩
          dsimp only [b, q] at hsu huw hne2 hne01 hback
          have hsu' : pr.1 < pr.2 := hsu
          have huw' : pr.2 < genT n + 2 := huw
          have hne2' : pr.2 ≠ pr.1 + 2 := hne2
          simp only [TagRight, show (1 : Nat) ≠ 0 from by decide, show (2 : Nat) ≠ 0 from by decide, show (2 : Nat) ≠ 1 from by decide, Bool.false_eq_true, ite_true, ite_false]; refine ⟨by unfold genWGrid at *; omega, by unfold genWGrid at *; omega, ?_⟩
          unfold cellToTag; dsimp only
          have h1 : ¬(genH0 n + 3 * pr.2 + q % 9 / 3 < genCsz n ∧ genH0 n + 3 * pr.1 + q % 9 % 3 < genCsz n ∧
                      ¬(genH0 n + 3 ≤ genH0 n + 3 * pr.2 + q % 9 / 3 ∧ genH0 n + 3 ≤ genH0 n + 3 * pr.1 + q % 9 % 3)) := by dsimp only [pr, b, q]; omega
          have h2 : genH0 n ≤ genH0 n + 3 * pr.2 + q % 9 / 3 ∧ genH0 n ≤ genH0 n + 3 * pr.1 + q % 9 % 3 := by omega
          rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_left_of_eq_true _ _ (eq_true h2)]
          have hs : (genH0 n + 3 * pr.2 + q % 9 / 3 - genH0 n) / 3 = pr.2 := by omega
          have hu : (genH0 n + 3 * pr.1 + q % 9 % 3 - genH0 n) / 3 = pr.1 := by omega
          have hri : (genH0 n + 3 * pr.2 + q % 9 / 3 - genH0 n) % 3 = q % 9 / 3 := by omega
          have hrj : (genH0 n + 3 * pr.1 + q % 9 % 3 - genH0 n) % 3 = q % 9 % 3 := by omega
          rw [hs, hu]
          have he1 : ¬(pr.2 = genWGrid n - 1 ∧ pr.1 = genWGrid n - 1) := by omega
          have he2 : ¬(pr.2 = genWGrid n - 3 ∧ pr.1 = genWGrid n - 1) := by omega
          have he3 : ¬(pr.2 = genWGrid n - 2 ∧ pr.1 = genWGrid n - 2) := by omega
          have he4 : ¬(pr.2 = genWGrid n - 1 ∧ pr.1 = genWGrid n - 3) := by omega
          have he5 : ¬(pr.2 = pr.1) := by omega
          have he6 : ¬(pr.1 = pr.2 + 2) := by omega
          have he7 : ¬(pr.2 = pr.1 + 2) := by omega
          rw [ite_eq_right_of_eq_false _ _ (eq_false he1), ite_eq_right_of_eq_false _ _ (eq_false he2),
              ite_eq_right_of_eq_false _ _ (eq_false he3), ite_eq_right_of_eq_false _ _ (eq_false he4),
              ite_eq_right_of_eq_false _ _ (eq_false he5), ite_eq_right_of_eq_false _ _ (eq_false he6),
              ite_eq_right_of_eq_false _ _ (eq_false he7)]
          have hmin : min pr.2 pr.1 = pr.1 := by omega
          have hmax : max pr.2 pr.1 = pr.2 := by omega
          rw [hmin, hmax, hback]
          have hn1 : ¬(genT n + genQExtra n + b < genT n) := by omega
          have hn2 : ¬(genT n + genQExtra n + b < genT n + genQExtra n) := by omega
          have hn3 : genT n + genQExtra n + b < genT n + genQExtra n + genE n := by omega
          rw [ite_eq_right_of_eq_false _ _ (eq_false hn1), ite_eq_right_of_eq_false _ _ (eq_false hn2),
              ite_eq_left_of_eq_true _ _ (eq_true hn3)]
          simp only [decide_eq_true hsu', ite_true]
          dsimp only [pr, b, q] at hri hrj; congr 1; dsimp only [fin3Of]; rw [hri, hrj]; exact arith_e2 _ _ _ _ _ hp2
        · intro hp3
          apply if_split
          · intro hp4
            let q := p - genCsz n * genCsz n - 18 * genE n
            let s := q / 6
            have hs_lt : s < genREff n := by omega
            have hbo_pos : 2 ≤ genBaseOff n := by
              rcases hc with ⟨_, hh, he, hb⟩ | ⟨_, hh, he, hb⟩ | ⟨_, hh, he, hb⟩
              · have : genREff n = 0 := by unfold genREff; rw [he]; simp
                omega
              · omega
              · omega
            let slot := 3 * genQExtra n + s
            have hsl_lt : slot < genExtraLayers n * genT n := by omega
            let isLm1 := decide (genBaseOff n = 4 ∧ genT n ≤ slot)
            let k := if isLm1 then slot - genT n else slot
            let rowOff := if isLm1 then 0 else genBaseOff n - 2
            have hk_lt : k < genT n := by
              rcases hc with ⟨_, hh, he, hb⟩ | ⟨_, hh, he, hb⟩ | ⟨_, hh, he, hb⟩
              · omega
              · rw [he] at hsl_lt; simp [isLm1, k, hb]; omega
              · rw [he] at hsl_lt; simp [isLm1, k, hb]; split <;> omega
            have hrow_lt : rowOff + q % 6 / 3 < genBaseOff n := by
              rcases hc with ⟨_, hh, he, hb⟩ | ⟨_, hh, he, hb⟩ | ⟨_, hh, he, hb⟩
              · omega
              · simp [isLm1, rowOff, hb]; omega
              · simp [isLm1, rowOff, hb]; split <;> omega
            have hrow_lt' := hrow_lt; have hk_lt' := hk_lt; dsimp only [rowOff, k, isLm1, slot, s, q] at hrow_lt' hk_lt'
            simp only [TagRight, show (1 : Nat) ≠ 0 from by decide, show (2 : Nat) ≠ 0 from by decide, show (2 : Nat) ≠ 1 from by decide, Bool.false_eq_true, ite_true, ite_false]; refine ⟨by omega, by unfold genWGrid at *; omega, ?_⟩
            unfold cellToTag; dsimp only
            have hc1 : ¬(rowOff + q % 6 / 3 < genCsz n ∧ genCsz n + 3 * k + q % 6 % 3 < genCsz n ∧
                         ¬(genH0 n + 3 ≤ rowOff + q % 6 / 3 ∧ genH0 n + 3 ≤ genCsz n + 3 * k + q % 6 % 3)) := by omega
            have hc2 : ¬(genH0 n ≤ rowOff + q % 6 / 3 ∧ genH0 n ≤ genCsz n + 3 * k + q % 6 % 3) := by omega
            have hc3 : rowOff + q % 6 / 3 < genH0 n ∧ genCsz n ≤ genCsz n + 3 * k + q % 6 % 3 := by omega
            rw [ite_eq_right_of_eq_false _ _ (eq_false hc1), ite_eq_right_of_eq_false _ _ (eq_false hc2),
                ite_eq_left_of_eq_true _ _ (eq_true hc3)]
            have hnbo : ¬(genBaseOff n ≤ rowOff + q % 6 / 3) := by omega
            rw [ite_eq_right_of_eq_false _ _ (eq_false hnbo)]
            have hk_eq : (genCsz n + 3 * k + q % 6 % 3 - genCsz n) / 3 = k := by omega
            have hc_eq : (genCsz n + 3 * k + q % 6 % 3 - genCsz n) % 3 = q % 6 % 3 := by omega
            have his_back : decide (genBaseOff n = 4 ∧ rowOff + q % 6 / 3 < 2) = isLm1 := by
              rcases hc with ⟨_, hh, he, hb⟩ | ⟨_, hh, he, hb⟩ | ⟨_, hh, he, hb⟩
              · omega
              · simp [isLm1, hb]
              · by_cases htl : genT n ≤ slot
                · have h1 : isLm1 = true := by simp [isLm1, hb, htl]
                  have h2 : rowOff = 0 := by simp [rowOff, h1]
                  simp [hb, h1, h2]; omega
                · have h1 : isLm1 = false := by simp [isLm1, hb, htl]
                  have h2 : rowOff = 2 := by simp [rowOff, h1, hb]
                  simp [hb, h1, h2]
            have hsl_back : (if isLm1 = true then genT n + k else k) = slot := by
              cases h : isLm1 <;> simp [k, h]
              have : genT n ≤ slot := by
                have := of_decide_eq_true h; exact this.2
              omega
            rw [hk_eq, hc_eq, his_back, hsl_back]
            have hnsq : ¬(slot < 3 * genQExtra n) := by omega
            rw [ite_eq_right_of_eq_false _ _ (eq_false hnsq)]
            have hmod2 : (rowOff + q % 6 / 3) % 2 = q % 6 / 3 := by
              rcases hc with ⟨_, hh, he, hb⟩ | ⟨_, hh, he, hb⟩ | ⟨_, hh, he, hb⟩
              · omega
              · simp [isLm1, rowOff, hb]; omega
              · simp [isLm1, rowOff, hb]; split <;> omega
            rw [hmod2]; congr 1; try omega
          · intro hp4
            let q := p - genCsz n * genCsz n - 18 * genE n - 6 * genREff n
            let s := q / 6
            have hs_lt : s < genREff n := by omega
            have hbo_pos : 2 ≤ genBaseOff n := by
              rcases hc with ⟨_, hh, he, hb⟩ | ⟨_, hh, he, hb⟩ | ⟨_, hh, he, hb⟩
              · have : genREff n = 0 := by unfold genREff; rw [he]; simp
                omega
              · omega
              · omega
            let slot := 3 * genQExtra n + s
            have hsl_lt : slot < genExtraLayers n * genT n := by omega
            let isLm1 := decide (genBaseOff n = 4 ∧ genT n ≤ slot)
            let k := if isLm1 then slot - genT n else slot
            let colOff := if isLm1 then 0 else genBaseOff n - 2
            have hk_lt : k < genT n := by
              rcases hc with ⟨_, hh, he, hb⟩ | ⟨_, hh, he, hb⟩ | ⟨_, hh, he, hb⟩
              · omega
              · rw [he] at hsl_lt; simp [isLm1, k, hb]; omega
              · rw [he] at hsl_lt; simp [isLm1, k, hb]; split <;> omega
            have hcol_lt : colOff + q % 6 % 2 < genBaseOff n := by
              rcases hc with ⟨_, hh, he, hb⟩ | ⟨_, hh, he, hb⟩ | ⟨_, hh, he, hb⟩
              · omega
              · simp [isLm1, colOff, hb]; try omega
              · simp [isLm1, colOff, hb]; split <;> omega
            have hcol_lt' := hcol_lt; have hk_lt' := hk_lt; dsimp only [colOff, k, isLm1, slot, s, q] at hcol_lt' hk_lt'
            simp only [TagRight, show (1 : Nat) ≠ 0 from by decide, show (2 : Nat) ≠ 0 from by decide, show (2 : Nat) ≠ 1 from by decide, Bool.false_eq_true, ite_true, ite_false]; refine ⟨by unfold genWGrid at *; omega, by omega, ?_⟩
            unfold cellToTag; dsimp only
            have hc1 : ¬(genCsz n + 3 * k + q % 6 / 2 < genCsz n ∧ colOff + q % 6 % 2 < genCsz n ∧
                         ¬(genH0 n + 3 ≤ genCsz n + 3 * k + q % 6 / 2 ∧ genH0 n + 3 ≤ colOff + q % 6 % 2)) := by omega
            have hc2 : ¬(genH0 n ≤ genCsz n + 3 * k + q % 6 / 2 ∧ genH0 n ≤ colOff + q % 6 % 2) := by omega
            have hc3 : ¬(genCsz n + 3 * k + q % 6 / 2 < genH0 n ∧ genCsz n ≤ colOff + q % 6 % 2) := by omega
            rw [ite_eq_right_of_eq_false _ _ (eq_false hc1), ite_eq_right_of_eq_false _ _ (eq_false hc2),
                ite_eq_right_of_eq_false _ _ (eq_false hc3)]
            have hnbo : ¬(genBaseOff n ≤ colOff + q % 6 % 2) := by omega
            rw [ite_eq_right_of_eq_false _ _ (eq_false hnbo)]
            have hk_eq : (genCsz n + 3 * k + q % 6 / 2 - genCsz n) / 3 = k := by omega
            have hr_eq : (genCsz n + 3 * k + q % 6 / 2 - genCsz n) % 3 = q % 6 / 2 := by omega
            have his_back : decide (genBaseOff n = 4 ∧ colOff + q % 6 % 2 < 2) = isLm1 := by
              rcases hc with ⟨_, hh, he, hb⟩ | ⟨_, hh, he, hb⟩ | ⟨_, hh, he, hb⟩
              · omega
              · simp [isLm1, hb]
              · by_cases htl : genT n ≤ slot
                · have h1 : isLm1 = true := by simp [isLm1, hb, htl]
                  have h2 : colOff = 0 := by simp [colOff, h1]
                  simp [hb, h1, h2]; omega
                · have h1 : isLm1 = false := by simp [isLm1, hb, htl]
                  have h2 : colOff = 2 := by simp [colOff, h1, hb]
                  simp [hb, h1, h2]
            have hsl_back : (if isLm1 = true then genT n + k else k) = slot := by
              cases h : isLm1 <;> simp [k, h]
              have := of_decide_eq_true h; omega
            rw [hk_eq, hr_eq, his_back, hsl_back]
            have hnsq : ¬(slot < 3 * genQExtra n) := by omega
            rw [ite_eq_right_of_eq_false _ _ (eq_false hnsq)]
            have hmod2 : (colOff + q % 6 % 2) % 2 = q % 6 % 2 := by
              rcases hc with ⟨_, hh, he, hb⟩ | ⟨_, hh, he, hb⟩ | ⟨_, hh, he, hb⟩
              · omega
              · simp [isLm1, colOff, hb]; try omega
              · simp [isLm1, colOff, hb]; split <;> omega
            rw [hmod2]; congr 1; try omega
  | lSlot idx neg blk ri rj =>
    rcases hv with ⟨hidx_le, hidx0⟩
    unfold tagToCell; dsimp only
    apply if_split
    · intro hi0
      subst hi0
      have hnf := hidx0 rfl; subst hnf
      rcases blk with ⟨b, hb⟩
      have hb3 : b = 0 ∨ b = 1 ∨ b = 2 := by omega
      rcases hb3 with rfl | rfl | rfl
      ·
        simp only [TagRight, show (1 : Nat) ≠ 0 from by decide, show (2 : Nat) ≠ 0 from by decide, show (2 : Nat) ≠ 1 from by decide, Bool.false_eq_true, ite_true, ite_false]; refine ⟨by omega, by omega, ?_⟩
        unfold cellToTag; dsimp only
        have hc1 : ¬(genH0 n + 3 * (genWGrid n - 3) + ri.val < genCsz n ∧ genH0 n + 3 * (genWGrid n - 1) + rj.val < genCsz n ∧
                     ¬(genH0 n + 3 ≤ genH0 n + 3 * (genWGrid n - 3) + ri.val ∧ genH0 n + 3 ≤ genH0 n + 3 * (genWGrid n - 1) + rj.val)) := by omega
        have hc2 : genH0 n ≤ genH0 n + 3 * (genWGrid n - 3) + ri.val ∧ genH0 n ≤ genH0 n + 3 * (genWGrid n - 1) + rj.val := by omega
        rw [ite_eq_right_of_eq_false _ _ (eq_false hc1), ite_eq_left_of_eq_true _ _ (eq_true hc2)]
        have hs : (genH0 n + 3 * (genWGrid n - 3) + ri.val - genH0 n) / 3 = genWGrid n - 3 := by omega
        have hu : (genH0 n + 3 * (genWGrid n - 1) + rj.val - genH0 n) / 3 = genWGrid n - 1 := by omega
        have hri : (genH0 n + 3 * (genWGrid n - 3) + ri.val - genH0 n) % 3 = ri.val := by omega
        have hrj : (genH0 n + 3 * (genWGrid n - 1) + rj.val - genH0 n) % 3 = rj.val := by omega
        rw [hs, hu]
        have he1 : ¬(genWGrid n - 3 = genWGrid n - 1 ∧ genWGrid n - 1 = genWGrid n - 1) := by omega
        rw [ite_eq_right_of_eq_false _ _ (eq_false he1)]
        simp only [and_self, ite_true]
        congr 1 <;> apply Fin.ext <;> dsimp only [fin3Of] <;> first | exact hri | exact hrj
      ·
        simp only [TagRight, show (1 : Nat) ≠ 0 from by decide, show (2 : Nat) ≠ 0 from by decide, show (2 : Nat) ≠ 1 from by decide, Bool.false_eq_true, ite_true, ite_false]; refine ⟨by omega, by omega, ?_⟩
        unfold cellToTag; dsimp only
        have hc1 : ¬(genH0 n + 3 * (genWGrid n - 2) + ri.val < genCsz n ∧ genH0 n + 3 * (genWGrid n - 2) + rj.val < genCsz n ∧
                     ¬(genH0 n + 3 ≤ genH0 n + 3 * (genWGrid n - 2) + ri.val ∧ genH0 n + 3 ≤ genH0 n + 3 * (genWGrid n - 2) + rj.val)) := by omega
        have hc2 : genH0 n ≤ genH0 n + 3 * (genWGrid n - 2) + ri.val ∧ genH0 n ≤ genH0 n + 3 * (genWGrid n - 2) + rj.val := by omega
        rw [ite_eq_right_of_eq_false _ _ (eq_false hc1), ite_eq_left_of_eq_true _ _ (eq_true hc2)]
        have hs : (genH0 n + 3 * (genWGrid n - 2) + ri.val - genH0 n) / 3 = genWGrid n - 2 := by omega
        have hu : (genH0 n + 3 * (genWGrid n - 2) + rj.val - genH0 n) / 3 = genWGrid n - 2 := by omega
        have hri : (genH0 n + 3 * (genWGrid n - 2) + ri.val - genH0 n) % 3 = ri.val := by omega
        have hrj : (genH0 n + 3 * (genWGrid n - 2) + rj.val - genH0 n) % 3 = rj.val := by omega
        rw [hs, hu]
        have he1 : ¬(genWGrid n - 2 = genWGrid n - 1 ∧ genWGrid n - 2 = genWGrid n - 1) := by omega
        have he2 : ¬(genWGrid n - 2 = genWGrid n - 3 ∧ genWGrid n - 2 = genWGrid n - 1) := by omega
        rw [ite_eq_right_of_eq_false _ _ (eq_false he1), ite_eq_right_of_eq_false _ _ (eq_false he2)]
        simp only [and_self, ite_true]
        congr 1 <;> apply Fin.ext <;> dsimp only [fin3Of] <;> first | exact hri | exact hrj
      ·
        simp only [TagRight, show (1 : Nat) ≠ 0 from by decide, show (2 : Nat) ≠ 0 from by decide, show (2 : Nat) ≠ 1 from by decide, Bool.false_eq_true, ite_true, ite_false]; refine ⟨by omega, by omega, ?_⟩
        unfold cellToTag; dsimp only
        have hc1 : ¬(genH0 n + 3 * (genWGrid n - 1) + ri.val < genCsz n ∧ genH0 n + 3 * (genWGrid n - 3) + rj.val < genCsz n ∧
                     ¬(genH0 n + 3 ≤ genH0 n + 3 * (genWGrid n - 1) + ri.val ∧ genH0 n + 3 ≤ genH0 n + 3 * (genWGrid n - 3) + rj.val)) := by omega
        have hc2 : genH0 n ≤ genH0 n + 3 * (genWGrid n - 1) + ri.val ∧ genH0 n ≤ genH0 n + 3 * (genWGrid n - 3) + rj.val := by omega
        rw [ite_eq_right_of_eq_false _ _ (eq_false hc1), ite_eq_left_of_eq_true _ _ (eq_true hc2)]
        have hs : (genH0 n + 3 * (genWGrid n - 1) + ri.val - genH0 n) / 3 = genWGrid n - 1 := by omega
        have hu : (genH0 n + 3 * (genWGrid n - 3) + rj.val - genH0 n) / 3 = genWGrid n - 3 := by omega
        have hri : (genH0 n + 3 * (genWGrid n - 1) + ri.val - genH0 n) % 3 = ri.val := by omega
        have hrj : (genH0 n + 3 * (genWGrid n - 3) + rj.val - genH0 n) % 3 = rj.val := by omega
        rw [hs, hu]
        have he1 : ¬(genWGrid n - 1 = genWGrid n - 1 ∧ genWGrid n - 3 = genWGrid n - 1) := by omega
        have he2 : ¬(genWGrid n - 1 = genWGrid n - 3 ∧ genWGrid n - 3 = genWGrid n - 1) := by omega
        have he3 : ¬(genWGrid n - 1 = genWGrid n - 2 ∧ genWGrid n - 3 = genWGrid n - 2) := by omega
        rw [ite_eq_right_of_eq_false _ _ (eq_false he1), ite_eq_right_of_eq_false _ _ (eq_false he2),
            ite_eq_right_of_eq_false _ _ (eq_false he3)]
        simp only [and_self, ite_true]
        congr 1 <;> apply Fin.ext <;> dsimp only [fin3Of] <;> first | exact hri | exact hrj
    · intro hi0
      apply if_split
      · intro hdiag
        let p := idx - 1
        let off := if neg then 1 else 0
        have hoff : off < 2 := by cases neg <;> simp [off]
        have hp_lt : 2 * p + off ≤ genWGrid n - 4 := by unfold genWGrid; omega
        rcases blk with ⟨b, hb⟩
        have hb3 : b = 0 ∨ b = 1 ∨ b = 2 := by omega
        rcases hb3 with rfl | rfl | rfl
        ·
          simp only [TagRight, show (1 : Nat) ≠ 0 from by decide, show (2 : Nat) ≠ 0 from by decide, show (2 : Nat) ≠ 1 from by decide, Bool.false_eq_true, ite_true, ite_false]; refine ⟨by omega, by omega, ?_⟩
          unfold cellToTag; dsimp only
          have hc1 : ¬(genH0 n + 3 * (2 * p + off) + ri.val < genCsz n ∧ genH0 n + 3 * (2 * p + off + 2) + rj.val < genCsz n ∧
                       ¬(genH0 n + 3 ≤ genH0 n + 3 * (2 * p + off) + ri.val ∧ genH0 n + 3 ≤ genH0 n + 3 * (2 * p + off + 2) + rj.val)) := by omega
          have hc2 : genH0 n ≤ genH0 n + 3 * (2 * p + off) + ri.val ∧ genH0 n ≤ genH0 n + 3 * (2 * p + off + 2) + rj.val := by omega
          rw [ite_eq_right_of_eq_false _ _ (eq_false hc1), ite_eq_left_of_eq_true _ _ (eq_true hc2)]
          have hs : (genH0 n + 3 * (2 * p + off) + ri.val - genH0 n) / 3 = 2 * p + off := by omega
          have hu : (genH0 n + 3 * (2 * p + off + 2) + rj.val - genH0 n) / 3 = 2 * p + off + 2 := by omega
          have hri : (genH0 n + 3 * (2 * p + off) + ri.val - genH0 n) % 3 = ri.val := by omega
          have hrj : (genH0 n + 3 * (2 * p + off + 2) + rj.val - genH0 n) % 3 = rj.val := by omega
          rw [hs, hu]
          have he1 : ¬(2 * p + off = genWGrid n - 1 ∧ 2 * p + off + 2 = genWGrid n - 1) := by omega
          have he2 : ¬(2 * p + off = genWGrid n - 3 ∧ 2 * p + off + 2 = genWGrid n - 1) := by omega
          have he3 : ¬(2 * p + off = genWGrid n - 2 ∧ 2 * p + off + 2 = genWGrid n - 2) := by omega
          have he4 : ¬(2 * p + off = genWGrid n - 1 ∧ 2 * p + off + 2 = genWGrid n - 3) := by omega
          have he5 : ¬(2 * p + off = 2 * p + off + 2) := by omega
          rw [ite_eq_right_of_eq_false _ _ (eq_false he1), ite_eq_right_of_eq_false _ _ (eq_false he2),
              ite_eq_right_of_eq_false _ _ (eq_false he3), ite_eq_right_of_eq_false _ _ (eq_false he4),
              ite_eq_right_of_eq_false _ _ (eq_false he5)]
          simp only [ite_true]
          have hidx_eq : 1 + (2 * p + off) / 2 = idx := arith_didx idx neg hi0
          have hneg_eq : decide ((2 * p + off) % 2 = 1) = neg := arith_dneg idx neg
          dsimp only [off, p] at hidx_eq hneg_eq hri hrj; rw [hidx_eq, hneg_eq]
          congr 1 <;> apply Fin.ext <;> dsimp only [fin3Of] <;> first | exact hri | exact hrj
        ·
          simp only [TagRight, show (1 : Nat) ≠ 0 from by decide, show (2 : Nat) ≠ 0 from by decide, show (2 : Nat) ≠ 1 from by decide, Bool.false_eq_true, ite_true, ite_false]; refine ⟨by omega, by omega, ?_⟩
          unfold cellToTag; dsimp only
          have hc1 : ¬(genH0 n + 3 * (2 * p + 1 + off) + ri.val < genCsz n ∧ genH0 n + 3 * (2 * p + 1 + off) + rj.val < genCsz n ∧
                       ¬(genH0 n + 3 ≤ genH0 n + 3 * (2 * p + 1 + off) + ri.val ∧ genH0 n + 3 ≤ genH0 n + 3 * (2 * p + 1 + off) + rj.val)) := by omega
          have hc2 : genH0 n ≤ genH0 n + 3 * (2 * p + 1 + off) + ri.val ∧ genH0 n ≤ genH0 n + 3 * (2 * p + 1 + off) + rj.val := by omega
          rw [ite_eq_right_of_eq_false _ _ (eq_false hc1), ite_eq_left_of_eq_true _ _ (eq_true hc2)]
          have hs : (genH0 n + 3 * (2 * p + 1 + off) + ri.val - genH0 n) / 3 = 2 * p + 1 + off := by omega
          have hu : (genH0 n + 3 * (2 * p + 1 + off) + rj.val - genH0 n) / 3 = 2 * p + 1 + off := by omega
          have hri : (genH0 n + 3 * (2 * p + 1 + off) + ri.val - genH0 n) % 3 = ri.val := by omega
          have hrj : (genH0 n + 3 * (2 * p + 1 + off) + rj.val - genH0 n) % 3 = rj.val := by omega
          rw [hs, hu]
          have he1 : ¬(2 * p + 1 + off = genWGrid n - 1 ∧ 2 * p + 1 + off = genWGrid n - 1) := by omega
          have he2 : ¬(2 * p + 1 + off = genWGrid n - 3 ∧ 2 * p + 1 + off = genWGrid n - 1) := by omega
          have he3 : ¬(2 * p + 1 + off = genWGrid n - 2 ∧ 2 * p + 1 + off = genWGrid n - 2) := by omega
          have he4 : ¬(2 * p + 1 + off = genWGrid n - 1 ∧ 2 * p + 1 + off = genWGrid n - 3) := by omega
          rw [ite_eq_right_of_eq_false _ _ (eq_false he1), ite_eq_right_of_eq_false _ _ (eq_false he2),
              ite_eq_right_of_eq_false _ _ (eq_false he3), ite_eq_right_of_eq_false _ _ (eq_false he4)]
          simp only [ite_true]
          have hidx_eq : 1 + (2 * p + 1 + off - 1) / 2 = idx := arith_didx1 idx neg hi0
          have hneg_eq : decide ((2 * p + 1 + off - 1) % 2 = 1) = neg := arith_dneg1 idx neg
          dsimp only [off, p] at hidx_eq hneg_eq hri hrj; rw [hidx_eq, hneg_eq]
          congr 1 <;> apply Fin.ext <;> dsimp only [fin3Of] <;> first | exact hri | exact hrj
        ·
          simp only [TagRight, show (1 : Nat) ≠ 0 from by decide, show (2 : Nat) ≠ 0 from by decide, show (2 : Nat) ≠ 1 from by decide, Bool.false_eq_true, ite_true, ite_false]; refine ⟨by omega, by omega, ?_⟩
          unfold cellToTag; dsimp only
          have hc1 : ¬(genH0 n + 3 * (2 * p + 2 + off) + ri.val < genCsz n ∧ genH0 n + 3 * (2 * p + off) + rj.val < genCsz n ∧
                       ¬(genH0 n + 3 ≤ genH0 n + 3 * (2 * p + 2 + off) + ri.val ∧ genH0 n + 3 ≤ genH0 n + 3 * (2 * p + off) + rj.val)) := by omega
          have hc2 : genH0 n ≤ genH0 n + 3 * (2 * p + 2 + off) + ri.val ∧ genH0 n ≤ genH0 n + 3 * (2 * p + off) + rj.val := by omega
          rw [ite_eq_right_of_eq_false _ _ (eq_false hc1), ite_eq_left_of_eq_true _ _ (eq_true hc2)]
          have hs : (genH0 n + 3 * (2 * p + 2 + off) + ri.val - genH0 n) / 3 = 2 * p + 2 + off := by omega
          have hu : (genH0 n + 3 * (2 * p + off) + rj.val - genH0 n) / 3 = 2 * p + off := by omega
          have hri : (genH0 n + 3 * (2 * p + 2 + off) + ri.val - genH0 n) % 3 = ri.val := by omega
          have hrj : (genH0 n + 3 * (2 * p + off) + rj.val - genH0 n) % 3 = rj.val := by omega
          rw [hs, hu]
          have he1 : ¬(2 * p + 2 + off = genWGrid n - 1 ∧ 2 * p + off = genWGrid n - 1) := by omega
          have he2 : ¬(2 * p + 2 + off = genWGrid n - 3 ∧ 2 * p + off = genWGrid n - 1) := by omega
          have he3 : ¬(2 * p + 2 + off = genWGrid n - 2 ∧ 2 * p + off = genWGrid n - 2) := by omega
          have he4 : ¬(2 * p + 2 + off = genWGrid n - 1 ∧ 2 * p + off = genWGrid n - 3) := by omega
          have he5 : ¬(2 * p + 2 + off = 2 * p + off) := by omega
          have he6 : ¬(2 * p + off = 2 * p + 2 + off + 2) := by omega
          have he7 : 2 * p + 2 + off = 2 * p + off + 2 := by omega
          rw [ite_eq_right_of_eq_false _ _ (eq_false he1), ite_eq_right_of_eq_false _ _ (eq_false he2),
              ite_eq_right_of_eq_false _ _ (eq_false he3), ite_eq_right_of_eq_false _ _ (eq_false he4),
              ite_eq_right_of_eq_false _ _ (eq_false he5), ite_eq_right_of_eq_false _ _ (eq_false he6),
              ite_eq_left_of_eq_true _ _ (eq_true he7)]
          have hidx_eq : 1 + (2 * p + off) / 2 = idx := arith_didx idx neg hi0
          have hneg_eq : decide ((2 * p + off) % 2 = 1) = neg := arith_dneg idx neg
          dsimp only [off, p] at hidx_eq hneg_eq hri hrj; rw [hidx_eq, hneg_eq]
          congr 1 <;> apply Fin.ext <;> dsimp only [fin3Of] <;> first | exact hri | exact hrj
      · intro hdiag
        apply if_split
        · intro hbase
          let k := idx - ((genT n - 1) / 2 + 1)
          have hk_lt : k < genT n := by omega
          rcases blk with ⟨b, hb⟩
          have hb3 : b = 0 ∨ b = 1 ∨ b = 2 := by omega
          rcases hb3 with rfl | rfl | rfl
          ·
            have hvidx : k < genT n * (genT n + 1) / 2 := by unfold genV43Pairs at *; omega
            have hpr := v43Inv_valid hvidx
            have hback := v43Inv_right hvidx
            let pr := v43Inv (genT n) (idx - ((genT n - 1) / 2 + 1))
            rcases hpr with ⟨hsu, huw, hne2, hne01⟩
            dsimp only [k] at hsu huw hne2 hne01 hback
            have hsu' : pr.1 < pr.2 := hsu
            have huw' : pr.2 < genT n + 2 := huw
            have hne2' : pr.2 ≠ pr.1 + 2 := hne2
            cases neg
            · simp only [TagRight, show (1 : Nat) ≠ 0 from by decide, show (2 : Nat) ≠ 0 from by decide, show (2 : Nat) ≠ 1 from by decide, Bool.false_eq_true, ite_true, ite_false]; refine ⟨by unfold genWGrid at *; omega, by unfold genWGrid at *; omega, ?_⟩
              unfold cellToTag; dsimp only
              have h1 : ¬(genH0 n + 3 * pr.1 + ri.val < genCsz n ∧ genH0 n + 3 * pr.2 + rj.val < genCsz n ∧
                          ¬(genH0 n + 3 ≤ genH0 n + 3 * pr.1 + ri.val ∧ genH0 n + 3 ≤ genH0 n + 3 * pr.2 + rj.val)) := by dsimp only [pr]; omega
              have h2 : genH0 n ≤ genH0 n + 3 * pr.1 + ri.val ∧ genH0 n ≤ genH0 n + 3 * pr.2 + rj.val := by omega
              rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_left_of_eq_true _ _ (eq_true h2)]
              have hs : (genH0 n + 3 * pr.1 + ri.val - genH0 n) / 3 = pr.1 := by omega
              have hu : (genH0 n + 3 * pr.2 + rj.val - genH0 n) / 3 = pr.2 := by omega
              have hri : (genH0 n + 3 * pr.1 + ri.val - genH0 n) % 3 = ri.val := by omega
              have hrj : (genH0 n + 3 * pr.2 + rj.val - genH0 n) % 3 = rj.val := by omega
              rw [hs, hu]
              have he1 : ¬(pr.1 = genWGrid n - 1 ∧ pr.2 = genWGrid n - 1) := by omega
              have he2 : ¬(pr.1 = genWGrid n - 3 ∧ pr.2 = genWGrid n - 1) := by omega
              have he3 : ¬(pr.1 = genWGrid n - 2 ∧ pr.2 = genWGrid n - 2) := by omega
              have he4 : ¬(pr.1 = genWGrid n - 1 ∧ pr.2 = genWGrid n - 3) := by omega
              have he5 : ¬(pr.1 = pr.2) := by omega
              have he6 : ¬(pr.2 = pr.1 + 2) := by omega
              have he7 : ¬(pr.1 = pr.2 + 2) := by omega
              rw [ite_eq_right_of_eq_false _ _ (eq_false he1), ite_eq_right_of_eq_false _ _ (eq_false he2),
                  ite_eq_right_of_eq_false _ _ (eq_false he3), ite_eq_right_of_eq_false _ _ (eq_false he4),
                  ite_eq_right_of_eq_false _ _ (eq_false he5), ite_eq_right_of_eq_false _ _ (eq_false he6),
                  ite_eq_right_of_eq_false _ _ (eq_false he7)]
              have hmin : min pr.1 pr.2 = pr.1 := by omega
              have hmax : max pr.1 pr.2 = pr.2 := by omega
              rw [hmin, hmax, hback, ite_eq_left_of_eq_true _ _ (eq_true hk_lt)]
              have hneg : ¬(pr.2 < pr.1) := by omega
              simp only [decide_eq_false hneg]
              have hidx_eq : 1 + (genT n - 1) / 2 + k = idx := arith_k _ _ hdiag
              rw [hidx_eq]; congr 1 <;> apply Fin.ext <;> dsimp only [fin3Of] <;> first | exact hri | exact hrj
            · simp only [TagRight, show (1 : Nat) ≠ 0 from by decide, show (2 : Nat) ≠ 0 from by decide, show (2 : Nat) ≠ 1 from by decide, Bool.false_eq_true, ite_true, ite_false]; refine ⟨by unfold genWGrid at *; omega, by unfold genWGrid at *; omega, ?_⟩
              unfold cellToTag; dsimp only
              have h1 : ¬(genH0 n + 3 * pr.2 + ri.val < genCsz n ∧ genH0 n + 3 * pr.1 + rj.val < genCsz n ∧
                          ¬(genH0 n + 3 ≤ genH0 n + 3 * pr.2 + ri.val ∧ genH0 n + 3 ≤ genH0 n + 3 * pr.1 + rj.val)) := by dsimp only [pr]; omega
              have h2 : genH0 n ≤ genH0 n + 3 * pr.2 + ri.val ∧ genH0 n ≤ genH0 n + 3 * pr.1 + rj.val := by omega
              rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_left_of_eq_true _ _ (eq_true h2)]
              have hs : (genH0 n + 3 * pr.2 + ri.val - genH0 n) / 3 = pr.2 := by omega
              have hu : (genH0 n + 3 * pr.1 + rj.val - genH0 n) / 3 = pr.1 := by omega
              have hri : (genH0 n + 3 * pr.2 + ri.val - genH0 n) % 3 = ri.val := by omega
              have hrj : (genH0 n + 3 * pr.1 + rj.val - genH0 n) % 3 = rj.val := by omega
              rw [hs, hu]
              have he1 : ¬(pr.2 = genWGrid n - 1 ∧ pr.1 = genWGrid n - 1) := by omega
              have he2 : ¬(pr.2 = genWGrid n - 3 ∧ pr.1 = genWGrid n - 1) := by omega
              have he3 : ¬(pr.2 = genWGrid n - 2 ∧ pr.1 = genWGrid n - 2) := by omega
              have he4 : ¬(pr.2 = genWGrid n - 1 ∧ pr.1 = genWGrid n - 3) := by omega
              have he5 : ¬(pr.2 = pr.1) := by omega
              have he6 : ¬(pr.1 = pr.2 + 2) := by omega
              have he7 : ¬(pr.2 = pr.1 + 2) := by omega
              rw [ite_eq_right_of_eq_false _ _ (eq_false he1), ite_eq_right_of_eq_false _ _ (eq_false he2),
                  ite_eq_right_of_eq_false _ _ (eq_false he3), ite_eq_right_of_eq_false _ _ (eq_false he4),
                  ite_eq_right_of_eq_false _ _ (eq_false he5), ite_eq_right_of_eq_false _ _ (eq_false he6),
                  ite_eq_right_of_eq_false _ _ (eq_false he7)]
              have hmin : min pr.2 pr.1 = pr.1 := by omega
              have hmax : max pr.2 pr.1 = pr.2 := by omega
              rw [hmin, hmax, hback, ite_eq_left_of_eq_true _ _ (eq_true hk_lt)]
              simp only [decide_eq_true hsu']
              have hidx_eq : 1 + (genT n - 1) / 2 + k = idx := arith_k _ _ hdiag
              rw [hidx_eq]; congr 1 <;> apply Fin.ext <;> dsimp only [fin3Of] <;> first | exact hri | exact hrj
          ·
            let off := if !neg then 1 else 0
            have hoff : off < 2 := by cases neg <;> simp [off]
            have hi_lt : genBaseOff n + 2 * ri.val + off < genH0 n := by unfold genBaseOff; omega
            simp only [TagRight, show (1 : Nat) ≠ 0 from by decide, show (2 : Nat) ≠ 0 from by decide, show (2 : Nat) ≠ 1 from by decide, Bool.false_eq_true, ite_true, ite_false]; refine ⟨by omega, by unfold genWGrid at *; omega, ?_⟩
            unfold cellToTag; dsimp only
            have hc1 : ¬(genBaseOff n + 2 * ri.val + off < genCsz n ∧ genCsz n + 3 * k + (rj.val + 1) % 3 < genCsz n ∧
                         ¬(genH0 n + 3 ≤ genBaseOff n + 2 * ri.val + off ∧ genH0 n + 3 ≤ genCsz n + 3 * k + (rj.val + 1) % 3)) := by omega
            have hc2 : ¬(genH0 n ≤ genBaseOff n + 2 * ri.val + off ∧ genH0 n ≤ genCsz n + 3 * k + (rj.val + 1) % 3) := by omega
            have hc3 : genBaseOff n + 2 * ri.val + off < genH0 n ∧ genCsz n ≤ genCsz n + 3 * k + (rj.val + 1) % 3 := by omega
            have hc4 : genBaseOff n ≤ genBaseOff n + 2 * ri.val + off := by omega
            rw [ite_eq_right_of_eq_false _ _ (eq_false hc1), ite_eq_right_of_eq_false _ _ (eq_false hc2),
                ite_eq_left_of_eq_true _ _ (eq_true hc3), ite_eq_left_of_eq_true _ _ (eq_true hc4)]
            have hk_eq : (genCsz n + 3 * k + (rj.val + 1) % 3 - genCsz n) / 3 = k := by omega
            have hc_eq : (genCsz n + 3 * k + (rj.val + 1) % 3 - genCsz n) % 3 = (rj.val + 1) % 3 := by omega
            have hr_eq : (genBaseOff n + 2 * ri.val + off - genBaseOff n) / 2 = ri.val := by omega
            have hb_eq : (!decide ((genBaseOff n + 2 * ri.val + off - genBaseOff n) % 2 = 1)) = neg := by
              cases neg <;> simp [off] <;> omega
            have hidx_eq : 1 + (genT n - 1) / 2 + k = idx := arith_k _ _ hdiag
            dsimp only [off, k] at hk_eq hc_eq hr_eq hb_eq hidx_eq; rw [hk_eq, hc_eq, hidx_eq, hb_eq]
            congr 1 <;> apply Fin.ext <;> dsimp only [fin3Of] <;> (try rw [hr_eq]) <;> omega
          ·
            let off := if neg then 1 else 0
            have hoff : off < 2 := by cases neg <;> simp [off]
            have hj_lt : genBaseOff n + 2 * ri.val + off < genH0 n := by unfold genBaseOff; omega
            simp only [TagRight, show (1 : Nat) ≠ 0 from by decide, show (2 : Nat) ≠ 0 from by decide, show (2 : Nat) ≠ 1 from by decide, Bool.false_eq_true, ite_true, ite_false]; refine ⟨by unfold genWGrid at *; omega, by omega, ?_⟩
            unfold cellToTag; dsimp only
            have hc1 : ¬(genCsz n + 3 * k + rj.val < genCsz n ∧ genBaseOff n + 2 * ri.val + off < genCsz n ∧
                         ¬(genH0 n + 3 ≤ genCsz n + 3 * k + rj.val ∧ genH0 n + 3 ≤ genBaseOff n + 2 * ri.val + off)) := by omega
            have hc2 : ¬(genH0 n ≤ genCsz n + 3 * k + rj.val ∧ genH0 n ≤ genBaseOff n + 2 * ri.val + off) := by omega
            have hc3 : ¬(genCsz n + 3 * k + rj.val < genH0 n ∧ genCsz n ≤ genBaseOff n + 2 * ri.val + off) := by omega
            have hc4 : genBaseOff n ≤ genBaseOff n + 2 * ri.val + off := by omega
            rw [ite_eq_right_of_eq_false _ _ (eq_false hc1), ite_eq_right_of_eq_false _ _ (eq_false hc2),
                ite_eq_right_of_eq_false _ _ (eq_false hc3), ite_eq_left_of_eq_true _ _ (eq_true hc4)]
            have hk_eq : (genCsz n + 3 * k + rj.val - genCsz n) / 3 = k := by omega
            have hr_eq : (genCsz n + 3 * k + rj.val - genCsz n) % 3 = rj.val := by omega
            have hrr_eq : (genBaseOff n + 2 * ri.val + off - genBaseOff n) / 2 = ri.val := by omega
            have hb_eq : decide ((genBaseOff n + 2 * ri.val + off - genBaseOff n) % 2 = 1) = neg := by
              cases neg <;> simp [off] <;> omega
            have hidx_eq : 1 + (genT n - 1) / 2 + k = idx := arith_k _ _ hdiag
            dsimp only [off, k] at hk_eq hr_eq hrr_eq hb_eq hidx_eq; rw [hk_eq, hidx_eq, hb_eq]
            congr 1 <;> ext <;> simp [fin3Of, hrr_eq, hr_eq]
        · intro hbase
          apply if_split
          · intro hextra
            let grp := idx - ((genT n - 1) / 2 + genT n + 1)
            have hgrp_lt : grp < genQExtra n := by omega
            have hbo_pos : 2 ≤ genBaseOff n := by
              rcases hc with ⟨_, hh, he, hb⟩ | ⟨_, hh, he, hb⟩ | ⟨_, hh, he, hb⟩
              · have : genQExtra n = 0 := by unfold genQExtra; rw [he]; simp
                omega
              · omega
              · omega
            rcases blk with ⟨b, hb⟩
            have hb3 : b = 0 ∨ b = 1 ∨ b = 2 := by omega
            rcases hb3 with rfl | rfl | rfl
            ·
              have hvidx : genT n + grp < genT n * (genT n + 1) / 2 := by unfold genV43Pairs at *; omega
              have hpr := v43Inv_valid hvidx
              have hback := v43Inv_right hvidx
              let pr := v43Inv (genT n) (genT n + (idx - ((genT n - 1) / 2 + genT n + 1)))
              rcases hpr with ⟨hsu, huw, hne2, hne01⟩
              dsimp only [grp] at hsu huw hne2 hne01 hback
              have hsu' : pr.1 < pr.2 := hsu
              have huw' : pr.2 < genT n + 2 := huw
              have hne2' : pr.2 ≠ pr.1 + 2 := hne2
              cases neg
              · simp only [TagRight, show (1 : Nat) ≠ 0 from by decide, show (2 : Nat) ≠ 0 from by decide, show (2 : Nat) ≠ 1 from by decide, Bool.false_eq_true, ite_true, ite_false]; refine ⟨by unfold genWGrid at *; omega, by unfold genWGrid at *; omega, ?_⟩
                unfold cellToTag; dsimp only
                have h1 : ¬(genH0 n + 3 * pr.1 + ri.val < genCsz n ∧ genH0 n + 3 * pr.2 + rj.val < genCsz n ∧
                            ¬(genH0 n + 3 ≤ genH0 n + 3 * pr.1 + ri.val ∧ genH0 n + 3 ≤ genH0 n + 3 * pr.2 + rj.val)) := by dsimp only [pr, grp]; omega
                have h2 : genH0 n ≤ genH0 n + 3 * pr.1 + ri.val ∧ genH0 n ≤ genH0 n + 3 * pr.2 + rj.val := by omega
                rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_left_of_eq_true _ _ (eq_true h2)]
                have hs : (genH0 n + 3 * pr.1 + ri.val - genH0 n) / 3 = pr.1 := by omega
                have hu : (genH0 n + 3 * pr.2 + rj.val - genH0 n) / 3 = pr.2 := by omega
                have hri : (genH0 n + 3 * pr.1 + ri.val - genH0 n) % 3 = ri.val := by omega
                have hrj : (genH0 n + 3 * pr.2 + rj.val - genH0 n) % 3 = rj.val := by omega
                rw [hs, hu]
                have he1 : ¬(pr.1 = genWGrid n - 1 ∧ pr.2 = genWGrid n - 1) := by omega
                have he2 : ¬(pr.1 = genWGrid n - 3 ∧ pr.2 = genWGrid n - 1) := by omega
                have he3 : ¬(pr.1 = genWGrid n - 2 ∧ pr.2 = genWGrid n - 2) := by omega
                have he4 : ¬(pr.1 = genWGrid n - 1 ∧ pr.2 = genWGrid n - 3) := by omega
                have he5 : ¬(pr.1 = pr.2) := by omega
                have he6 : ¬(pr.2 = pr.1 + 2) := by omega
                have he7 : ¬(pr.1 = pr.2 + 2) := by omega
                rw [ite_eq_right_of_eq_false _ _ (eq_false he1), ite_eq_right_of_eq_false _ _ (eq_false he2),
                    ite_eq_right_of_eq_false _ _ (eq_false he3), ite_eq_right_of_eq_false _ _ (eq_false he4),
                    ite_eq_right_of_eq_false _ _ (eq_false he5), ite_eq_right_of_eq_false _ _ (eq_false he6),
                    ite_eq_right_of_eq_false _ _ (eq_false he7)]
                have hmin : min pr.1 pr.2 = pr.1 := by omega
                have hmax : max pr.1 pr.2 = pr.2 := by omega
                rw [hmin, hmax, hback]
                have hn1 : ¬(genT n + grp < genT n) := by omega
                have hn2 : genT n + grp < genT n + genQExtra n := by omega
                rw [ite_eq_right_of_eq_false _ _ (eq_false hn1), ite_eq_left_of_eq_true _ _ (eq_true hn2)]
                have hneg : ¬(pr.2 < pr.1) := by omega
                simp only [decide_eq_false hneg]
                have hidx_eq : 1 + (genT n - 1) / 2 + genT n + (genT n + grp - genT n) = idx := arith_grp _ _ _ hbase
                rw [hidx_eq]; congr 1 <;> apply Fin.ext <;> dsimp only [fin3Of] <;> first | exact hri | exact hrj
              · simp only [TagRight, show (1 : Nat) ≠ 0 from by decide, show (2 : Nat) ≠ 0 from by decide, show (2 : Nat) ≠ 1 from by decide, Bool.false_eq_true, ite_true, ite_false]; refine ⟨by unfold genWGrid at *; omega, by unfold genWGrid at *; omega, ?_⟩
                unfold cellToTag; dsimp only
                have h1 : ¬(genH0 n + 3 * pr.2 + ri.val < genCsz n ∧ genH0 n + 3 * pr.1 + rj.val < genCsz n ∧
                            ¬(genH0 n + 3 ≤ genH0 n + 3 * pr.2 + ri.val ∧ genH0 n + 3 ≤ genH0 n + 3 * pr.1 + rj.val)) := by dsimp only [pr, grp]; omega
                have h2 : genH0 n ≤ genH0 n + 3 * pr.2 + ri.val ∧ genH0 n ≤ genH0 n + 3 * pr.1 + rj.val := by omega
                rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_left_of_eq_true _ _ (eq_true h2)]
                have hs : (genH0 n + 3 * pr.2 + ri.val - genH0 n) / 3 = pr.2 := by omega
                have hu : (genH0 n + 3 * pr.1 + rj.val - genH0 n) / 3 = pr.1 := by omega
                have hri : (genH0 n + 3 * pr.2 + ri.val - genH0 n) % 3 = ri.val := by omega
                have hrj : (genH0 n + 3 * pr.1 + rj.val - genH0 n) % 3 = rj.val := by omega
                rw [hs, hu]
                have he1 : ¬(pr.2 = genWGrid n - 1 ∧ pr.1 = genWGrid n - 1) := by omega
                have he2 : ¬(pr.2 = genWGrid n - 3 ∧ pr.1 = genWGrid n - 1) := by omega
                have he3 : ¬(pr.2 = genWGrid n - 2 ∧ pr.1 = genWGrid n - 2) := by omega
                have he4 : ¬(pr.2 = genWGrid n - 1 ∧ pr.1 = genWGrid n - 3) := by omega
                have he5 : ¬(pr.2 = pr.1) := by omega
                have he6 : ¬(pr.1 = pr.2 + 2) := by omega
                have he7 : ¬(pr.2 = pr.1 + 2) := by omega
                rw [ite_eq_right_of_eq_false _ _ (eq_false he1), ite_eq_right_of_eq_false _ _ (eq_false he2),
                    ite_eq_right_of_eq_false _ _ (eq_false he3), ite_eq_right_of_eq_false _ _ (eq_false he4),
                    ite_eq_right_of_eq_false _ _ (eq_false he5), ite_eq_right_of_eq_false _ _ (eq_false he6),
                    ite_eq_right_of_eq_false _ _ (eq_false he7)]
                have hmin : min pr.2 pr.1 = pr.1 := by omega
                have hmax : max pr.2 pr.1 = pr.2 := by omega
                rw [hmin, hmax, hback]
                have hn1 : ¬(genT n + grp < genT n) := by omega
                have hn2 : genT n + grp < genT n + genQExtra n := by omega
                rw [ite_eq_right_of_eq_false _ _ (eq_false hn1), ite_eq_left_of_eq_true _ _ (eq_true hn2)]
                simp only [decide_eq_true hsu']
                have hidx_eq : 1 + (genT n - 1) / 2 + genT n + (genT n + grp - genT n) = idx := arith_grp _ _ _ hbase
                rw [hidx_eq]; congr 1 <;> apply Fin.ext <;> dsimp only [fin3Of] <;> first | exact hri | exact hrj
            ·
              let slot := 3 * grp + ri.val
              have hsl_lt : slot < 3 * genQExtra n := by omega
              have hsl_lt2 : slot < genExtraLayers n * genT n := by omega
              let isLm1 := decide (genBaseOff n = 4 ∧ genT n ≤ slot)
              let k := if isLm1 then slot - genT n else slot
              let rowOff := if isLm1 then 0 else genBaseOff n - 2
              let c := layerPermInv ri.val isLm1 ((rj.val + 1) % 3)
              let off := if !neg then 1 else 0
              have hoff : off < 2 := by cases neg <;> simp [off]
              have hc_lt : c < 3 := layerPermInv_lt _ _ _
              have hk_lt : k < genT n := by
                rcases hc with ⟨_, hh, he, hb⟩ | ⟨_, hh, he, hb⟩ | ⟨_, hh, he, hb⟩
                · omega
                · rw [he] at hsl_lt2; simp [isLm1, k, hb]; omega
                · rw [he] at hsl_lt2; simp [isLm1, k, hb]; split <;> omega
              have hrow_lt : rowOff + off < genBaseOff n := by
                rcases hc with ⟨_, hh, he, hb⟩ | ⟨_, hh, he, hb⟩ | ⟨_, hh, he, hb⟩
                · omega
                · simp [isLm1, rowOff, hb]; omega
                · simp [isLm1, rowOff, hb]; split <;> omega
              have hrow_lt' := hrow_lt; have hk_lt' := hk_lt; have hc_lt' := hc_lt
              dsimp only [rowOff, k, c, isLm1, slot, grp] at hrow_lt' hk_lt' hc_lt'
              simp only [TagRight, show (1 : Nat) ≠ 0 from by decide, show (2 : Nat) ≠ 0 from by decide, show (2 : Nat) ≠ 1 from by decide, Bool.false_eq_true, ite_true, ite_false]; refine ⟨by omega, by unfold genWGrid at *; omega, ?_⟩
              unfold cellToTag; dsimp only
              have hc1 : ¬(rowOff + off < genCsz n ∧ genCsz n + 3 * k + c < genCsz n ∧
                           ¬(genH0 n + 3 ≤ rowOff + off ∧ genH0 n + 3 ≤ genCsz n + 3 * k + c)) := by omega
              have hc2 : ¬(genH0 n ≤ rowOff + off ∧ genH0 n ≤ genCsz n + 3 * k + c) := by omega
              have hc3 : rowOff + off < genH0 n ∧ genCsz n ≤ genCsz n + 3 * k + c := by omega
              have hnbo : ¬(genBaseOff n ≤ rowOff + off) := by omega
              rw [ite_eq_right_of_eq_false _ _ (eq_false hc1), ite_eq_right_of_eq_false _ _ (eq_false hc2),
                  ite_eq_left_of_eq_true _ _ (eq_true hc3), ite_eq_right_of_eq_false _ _ (eq_false hnbo)]
              have hk_eq : (genCsz n + 3 * k + c - genCsz n) / 3 = k := by omega
              have hc_eq : (genCsz n + 3 * k + c - genCsz n) % 3 = c := by omega
              have his_back : decide (genBaseOff n = 4 ∧ rowOff + off < 2) = isLm1 := by
                rcases hc with ⟨_, hh, he, hb⟩ | ⟨_, hh, he, hb⟩ | ⟨_, hh, he, hb⟩
                · omega
                · simp [isLm1, hb]
                · by_cases htl : genT n ≤ slot
                  · have h1 : isLm1 = true := by simp [isLm1, hb, htl]
                    have h2 : rowOff = 0 := by simp [rowOff, h1]
                    simp [hb, h1, h2]; omega
                  · have h1 : isLm1 = false := by simp [isLm1, hb, htl]
                    have h2 : rowOff = 2 := by simp [rowOff, h1, hb]
                    simp [hb, h1, h2]
              have hsl_back : (if isLm1 = true then genT n + k else k) = slot := by
                cases h : isLm1 <;> simp [k, h]
                have := of_decide_eq_true h; omega
              rw [hk_eq, hc_eq, his_back, hsl_back, ite_eq_left_of_eq_true _ _ (eq_true hsl_lt)]
              have hL_eq : slot % 3 = ri.val := by omega
              have hdiv_eq : slot / 3 = grp := by omega
              have hidx_eq : 1 + (genT n - 1) / 2 + genT n + grp = idx := arith_grp2 _ _ _ hbase
              have hpar_eq : (!decide ((rowOff + off) % 2 = 1)) = neg := by
                have hro_even : rowOff % 2 = 0 := by
                  rcases hc with ⟨_, hh, he, hb⟩ | ⟨_, hh, he, hb⟩ | ⟨_, hh, he, hb⟩
                  · omega
                  · simp [isLm1, rowOff, hb]
                  · simp only [isLm1, rowOff, hb]; split <;> omega
                cases neg <;> simp [off] <;> omega
              dsimp only [off, slot, grp, isLm1, rowOff, c, k] at hL_eq hdiv_eq hidx_eq hpar_eq
              rw [hL_eq, hdiv_eq, hidx_eq, hpar_eq]; dsimp only [c]; rw [layerPermInv_right ri.val ri.isLt isLm1 ((rj.val + 1) % 3) (by omega)]
              congr 1 <;> apply Fin.ext <;> simp [fin3Of] <;> omega
            ·
              let slot := 3 * grp + ri.val
              have hsl_lt : slot < 3 * genQExtra n := by omega
              have hsl_lt2 : slot < genExtraLayers n * genT n := by omega
              let isLm1 := decide (genBaseOff n = 4 ∧ genT n ≤ slot)
              let k := if isLm1 then slot - genT n else slot
              let colOff := if isLm1 then 0 else genBaseOff n - 2
              let r := layerPermInv ri.val isLm1 rj.val
              let off := if neg then 1 else 0
              have hoff : off < 2 := by cases neg <;> simp [off]
              have hr_lt : r < 3 := layerPermInv_lt _ _ _
              have hk_lt : k < genT n := by
                rcases hc with ⟨_, hh, he, hb⟩ | ⟨_, hh, he, hb⟩ | ⟨_, hh, he, hb⟩
                · omega
                · rw [he] at hsl_lt2; simp [isLm1, k, hb]; omega
                · rw [he] at hsl_lt2; simp [isLm1, k, hb]; split <;> omega
              have hcol_lt : colOff + off < genBaseOff n := by
                rcases hc with ⟨_, hh, he, hb⟩ | ⟨_, hh, he, hb⟩ | ⟨_, hh, he, hb⟩
                · omega
                · simp [isLm1, colOff, hb]; try omega
                · simp [isLm1, colOff, hb]; split <;> omega
              have hcol_lt' := hcol_lt; have hk_lt' := hk_lt; have hr_lt' := hr_lt
              dsimp only [colOff, k, r, isLm1, slot, grp] at hcol_lt' hk_lt' hr_lt'
              simp only [TagRight, show (1 : Nat) ≠ 0 from by decide, show (2 : Nat) ≠ 0 from by decide, show (2 : Nat) ≠ 1 from by decide, Bool.false_eq_true, ite_true, ite_false]; refine ⟨by unfold genWGrid at *; omega, by omega, ?_⟩
              unfold cellToTag; dsimp only
              have hc1 : ¬(genCsz n + 3 * k + r < genCsz n ∧ colOff + off < genCsz n ∧
                           ¬(genH0 n + 3 ≤ genCsz n + 3 * k + r ∧ genH0 n + 3 ≤ colOff + off)) := by omega
              have hc2 : ¬(genH0 n ≤ genCsz n + 3 * k + r ∧ genH0 n ≤ colOff + off) := by omega
              have hc3 : ¬(genCsz n + 3 * k + r < genH0 n ∧ genCsz n ≤ colOff + off) := by omega
              have hnbo : ¬(genBaseOff n ≤ colOff + off) := by omega
              rw [ite_eq_right_of_eq_false _ _ (eq_false hc1), ite_eq_right_of_eq_false _ _ (eq_false hc2),
                  ite_eq_right_of_eq_false _ _ (eq_false hc3), ite_eq_right_of_eq_false _ _ (eq_false hnbo)]
              have hk_eq : (genCsz n + 3 * k + r - genCsz n) / 3 = k := by omega
              have hr_eq : (genCsz n + 3 * k + r - genCsz n) % 3 = r := by omega
              have his_back : decide (genBaseOff n = 4 ∧ colOff + off < 2) = isLm1 := by
                rcases hc with ⟨_, hh, he, hb⟩ | ⟨_, hh, he, hb⟩ | ⟨_, hh, he, hb⟩
                · omega
                · simp [isLm1, hb]
                · by_cases htl : genT n ≤ slot
                  · have h1 : isLm1 = true := by simp [isLm1, hb, htl]
                    have h2 : colOff = 0 := by simp [colOff, h1]
                    simp [hb, h1, h2]; omega
                  · have h1 : isLm1 = false := by simp [isLm1, hb, htl]
                    have h2 : colOff = 2 := by simp [colOff, h1, hb]
                    simp [hb, h1, h2]
              have hsl_back : (if isLm1 = true then genT n + k else k) = slot := by
                cases h : isLm1 <;> simp [k, h]
                have := of_decide_eq_true h; omega
              rw [hk_eq, hr_eq, his_back, hsl_back, ite_eq_left_of_eq_true _ _ (eq_true hsl_lt)]
              have hL_eq : slot % 3 = ri.val := by omega
              have hdiv_eq : slot / 3 = grp := by omega
              have hidx_eq : 1 + (genT n - 1) / 2 + genT n + grp = idx := arith_grp2 _ _ _ hbase
              have hpar_eq : decide ((colOff + off) % 2 = 1) = neg := by
                have hco_even : colOff % 2 = 0 := by
                  rcases hc with ⟨_, hh, he, hb⟩ | ⟨_, hh, he, hb⟩ | ⟨_, hh, he, hb⟩
                  · omega
                  · simp [isLm1, colOff, hb]
                  · simp only [isLm1, colOff, hb]; split <;> omega
                cases neg <;> simp [off] <;> omega
              dsimp only [off, slot, grp, isLm1, colOff, r, k] at hL_eq hdiv_eq hidx_eq hpar_eq
              rw [hL_eq, hdiv_eq, hidx_eq, hpar_eq]
              congr 1 <;> apply Fin.ext <;> dsimp only [fin3Of, r] <;> first | exact hL_eq | (rw [layerPermInv_right ri.val ri.isLt isLm1 rj.val rj.isLt]; omega)
          · intro hextra
            let fv := (idx - ((genT n - 1) / 2 + genT n + genQExtra n + 1)) * 3 + blk.val
            have hvidx : genT n + genQExtra n + genE n + fv < genT n * (genT n + 1) / 2 := by
              unfold genM genV43Pairs at *; omega
            have hpr := v43Inv_valid hvidx
            have hback := v43Inv_right hvidx
            let pr := v43Inv (genT n) (genT n + genQExtra n + genE n + ((idx - ((genT n - 1) / 2 + genT n + genQExtra n + 1)) * 3 + blk.val))
            rcases hpr with ⟨hsu, huw, hne2, hne01⟩
            dsimp only [fv] at hsu huw hne2 hne01 hback
            have hsu' : pr.1 < pr.2 := hsu
            have huw' : pr.2 < genT n + 2 := huw
            have hne2' : pr.2 ≠ pr.1 + 2 := hne2
            cases neg
            · simp only [TagRight, show (1 : Nat) ≠ 0 from by decide, show (2 : Nat) ≠ 0 from by decide, show (2 : Nat) ≠ 1 from by decide, Bool.false_eq_true, ite_true, ite_false]; refine ⟨by unfold genWGrid at *; omega, by unfold genWGrid at *; omega, ?_⟩
              unfold cellToTag; dsimp only
              have h1 : ¬(genH0 n + 3 * pr.1 + ri.val < genCsz n ∧ genH0 n + 3 * pr.2 + rj.val < genCsz n ∧
                          ¬(genH0 n + 3 ≤ genH0 n + 3 * pr.1 + ri.val ∧ genH0 n + 3 ≤ genH0 n + 3 * pr.2 + rj.val)) := by dsimp only [pr]; omega
              have h2 : genH0 n ≤ genH0 n + 3 * pr.1 + ri.val ∧ genH0 n ≤ genH0 n + 3 * pr.2 + rj.val := by omega
              rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_left_of_eq_true _ _ (eq_true h2)]
              have hs : (genH0 n + 3 * pr.1 + ri.val - genH0 n) / 3 = pr.1 := by omega
              have hu : (genH0 n + 3 * pr.2 + rj.val - genH0 n) / 3 = pr.2 := by omega
              have hri : (genH0 n + 3 * pr.1 + ri.val - genH0 n) % 3 = ri.val := by omega
              have hrj : (genH0 n + 3 * pr.2 + rj.val - genH0 n) % 3 = rj.val := by omega
              rw [hs, hu]
              have he1 : ¬(pr.1 = genWGrid n - 1 ∧ pr.2 = genWGrid n - 1) := by omega
              have he2 : ¬(pr.1 = genWGrid n - 3 ∧ pr.2 = genWGrid n - 1) := by omega
              have he3 : ¬(pr.1 = genWGrid n - 2 ∧ pr.2 = genWGrid n - 2) := by omega
              have he4 : ¬(pr.1 = genWGrid n - 1 ∧ pr.2 = genWGrid n - 3) := by omega
              have he5 : ¬(pr.1 = pr.2) := by omega
              have he6 : ¬(pr.2 = pr.1 + 2) := by omega
              have he7 : ¬(pr.1 = pr.2 + 2) := by omega
              rw [ite_eq_right_of_eq_false _ _ (eq_false he1), ite_eq_right_of_eq_false _ _ (eq_false he2),
                  ite_eq_right_of_eq_false _ _ (eq_false he3), ite_eq_right_of_eq_false _ _ (eq_false he4),
                  ite_eq_right_of_eq_false _ _ (eq_false he5), ite_eq_right_of_eq_false _ _ (eq_false he6),
                  ite_eq_right_of_eq_false _ _ (eq_false he7)]
              have hmin : min pr.1 pr.2 = pr.1 := by omega
              have hmax : max pr.1 pr.2 = pr.2 := by omega
              rw [hmin, hmax, hback]
              have hn1 : ¬(genT n + genQExtra n + genE n + fv < genT n) := by omega
              have hn2 : ¬(genT n + genQExtra n + genE n + fv < genT n + genQExtra n) := by omega
              have hn3 : ¬(genT n + genQExtra n + genE n + fv < genT n + genQExtra n + genE n) := by omega
              rw [ite_eq_right_of_eq_false _ _ (eq_false hn1), ite_eq_right_of_eq_false _ _ (eq_false hn2),
                  ite_eq_right_of_eq_false _ _ (eq_false hn3)]
              have hneg : ¬(pr.2 < pr.1) := by omega
              simp only [decide_eq_false hneg]
              have hidx_eq : 1 + (genT n - 1) / 2 + genT n + genQExtra n + (genT n + genQExtra n + genE n + fv - (genT n + genQExtra n + genE n)) / 3 = idx := arith_fv_idx _ _ _ _ _ blk.val hextra blk.isLt
              have hblk_eq : (genT n + genQExtra n + genE n + fv - (genT n + genQExtra n + genE n)) % 3 = blk.val := arith_fv_blk _ _ _ _ blk.val blk.isLt
              rw [hidx_eq]; congr 1 <;> apply Fin.ext <;> dsimp only [fin3Of] <;> first | exact hblk_eq | exact hri | exact hrj
            · simp only [TagRight, show (1 : Nat) ≠ 0 from by decide, show (2 : Nat) ≠ 0 from by decide, show (2 : Nat) ≠ 1 from by decide, Bool.false_eq_true, ite_true, ite_false]; refine ⟨by unfold genWGrid at *; omega, by unfold genWGrid at *; omega, ?_⟩
              unfold cellToTag; dsimp only
              have h1 : ¬(genH0 n + 3 * pr.2 + ri.val < genCsz n ∧ genH0 n + 3 * pr.1 + rj.val < genCsz n ∧
                          ¬(genH0 n + 3 ≤ genH0 n + 3 * pr.2 + ri.val ∧ genH0 n + 3 ≤ genH0 n + 3 * pr.1 + rj.val)) := by dsimp only [pr]; omega
              have h2 : genH0 n ≤ genH0 n + 3 * pr.2 + ri.val ∧ genH0 n ≤ genH0 n + 3 * pr.1 + rj.val := by omega
              rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_left_of_eq_true _ _ (eq_true h2)]
              have hs : (genH0 n + 3 * pr.2 + ri.val - genH0 n) / 3 = pr.2 := by omega
              have hu : (genH0 n + 3 * pr.1 + rj.val - genH0 n) / 3 = pr.1 := by omega
              have hri : (genH0 n + 3 * pr.2 + ri.val - genH0 n) % 3 = ri.val := by omega
              have hrj : (genH0 n + 3 * pr.1 + rj.val - genH0 n) % 3 = rj.val := by omega
              rw [hs, hu]
              have he1 : ¬(pr.2 = genWGrid n - 1 ∧ pr.1 = genWGrid n - 1) := by omega
              have he2 : ¬(pr.2 = genWGrid n - 3 ∧ pr.1 = genWGrid n - 1) := by omega
              have he3 : ¬(pr.2 = genWGrid n - 2 ∧ pr.1 = genWGrid n - 2) := by omega
              have he4 : ¬(pr.2 = genWGrid n - 1 ∧ pr.1 = genWGrid n - 3) := by omega
              have he5 : ¬(pr.2 = pr.1) := by omega
              have he6 : ¬(pr.1 = pr.2 + 2) := by omega
              have he7 : ¬(pr.2 = pr.1 + 2) := by omega
              rw [ite_eq_right_of_eq_false _ _ (eq_false he1), ite_eq_right_of_eq_false _ _ (eq_false he2),
                  ite_eq_right_of_eq_false _ _ (eq_false he3), ite_eq_right_of_eq_false _ _ (eq_false he4),
                  ite_eq_right_of_eq_false _ _ (eq_false he5), ite_eq_right_of_eq_false _ _ (eq_false he6),
                  ite_eq_right_of_eq_false _ _ (eq_false he7)]
              have hmin : min pr.2 pr.1 = pr.1 := by omega
              have hmax : max pr.2 pr.1 = pr.2 := by omega
              rw [hmin, hmax, hback]
              have hn1 : ¬(genT n + genQExtra n + genE n + fv < genT n) := by omega
              have hn2 : ¬(genT n + genQExtra n + genE n + fv < genT n + genQExtra n) := by omega
              have hn3 : ¬(genT n + genQExtra n + genE n + fv < genT n + genQExtra n + genE n) := by omega
              rw [ite_eq_right_of_eq_false _ _ (eq_false hn1), ite_eq_right_of_eq_false _ _ (eq_false hn2),
                  ite_eq_right_of_eq_false _ _ (eq_false hn3)]
              simp only [decide_eq_true hsu']
              have hidx_eq : 1 + (genT n - 1) / 2 + genT n + genQExtra n + (genT n + genQExtra n + genE n + fv - (genT n + genQExtra n + genE n)) / 3 = idx := arith_fv_idx _ _ _ _ _ blk.val hextra blk.isLt
              have hblk_eq : (genT n + genQExtra n + genE n + fv - (genT n + genQExtra n + genE n)) % 3 = blk.val := arith_fv_blk _ _ _ _ blk.val blk.isLt
              rw [hidx_eq]; congr 1 <;> apply Fin.ext <;> dsimp only [fin3Of] <;> first | exact hblk_eq | exact hri | exact hrj

theorem buildASMS_bijection {n : Nat} (hn : 21 ≤ n) (hodd : n % 2 = 1) :
    IsBijectionOntoRange n (buildASMS n) (-genLam n) (genLam n) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    exact tagVal_inRange hn hodd (cellToTag_valid hn hodd i.isLt j.isLt)
  · intro i₁ j₁ i₂ j₂ heq
    have hv1 := cellToTag_valid hn hodd i₁.isLt j₁.isLt
    have hv2 := cellToTag_valid hn hodd i₂.isLt j₂.isLt
    have htag : cellToTag n i₁.val j₁.val = cellToTag n i₂.val j₂.val := by
      rw [← valToTag_left hn hodd hv1, ← valToTag_left hn hodd hv2]
      exact congrArg (valToTag n) heq
    have hpair : (i₁.val, j₁.val) = (i₂.val, j₂.val) := by
      rw [← tagToCell_left hn hodd i₁.isLt j₁.isLt, ← tagToCell_left hn hodd i₂.isLt j₂.isLt, htag]
    exact ⟨Fin.ext (congrArg Prod.fst hpair), Fin.ext (congrArg Prod.snd hpair)⟩
  · intro v hv1 hv2
    have ⟨hvt, hval⟩ := valToTag_right hn hodd hv1 hv2
    have ⟨hi, hj, hct⟩ := tagToCell_right hn hodd hvt
    refine ⟨⟨(tagToCell n (valToTag n v)).1, hi⟩, ⟨(tagToCell n (valToTag n v)).2, hj⟩, ?_⟩
    unfold buildASMS buildASMSRaw
    rw [hct, hval]

end AbeASMS

/- ===== Module: ASMS_Subsquares.lean ===== -/
/-!
# Magic Subsquares and `IsCenteredASMS n` for All Odd `n ≥ 21`

Pure `Init`-only Lean 4 (`v4.36.0`) proof that `buildASMS n` is a centered `ASMS(n)` for every
odd integer `n ≥ 21`:
- All row sums, column sums, main diagonal, and back diagonal of `[r0 .. h0 + 3*u - 1]^2` sum to `0`
  for every valid `(r0, u)` block configuration.
- Together with `buildASMS_bijection`, `makeM2_T0_gms` (`k = 3`), and `CoreProps.gms4/gms5/gms7`
  (`k = 4, 5, 7`), this proves `exists_centered_asms_ge21`.
-/

namespace AbeASMS

/-! ### 1. General `finSum` Combinators -/

theorem finSum_zero_fn (k : Nat) (f : Fin k → Int) (h : ∀ i, f i = 0) :
    finSum k f = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i => f ⟨i.val, by omega⟩) (fun i => h _), h ⟨k, by omega⟩]
    omega

theorem finSum_cast {a b : Nat} (h : a = b) (f : Fin a → Int) (g : Fin b → Int)
    (hf : ∀ i : Fin a, f i = g ⟨i.val, by omega⟩) :
    finSum a f = finSum b g := by
  subst h; exact finSum_congr hf

theorem finSum_add_fn (k : Nat) (f g : Fin k → Int) :
    finSum k (fun i => f i + g i) = finSum k f + finSum k g := by
  induction k with
  | zero => simp [finSum]
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i => f ⟨i.val, by omega⟩) (fun i => g ⟨i.val, by omega⟩)]
    omega

theorem finSum_split (a b : Nat) (f : Fin (a + b) → Int) :
    finSum (a + b) f =
      finSum a (fun i => f ⟨i.val, by omega⟩) +
      finSum b (fun j => f ⟨a + j.val, by omega⟩) := by
  induction b with
  | zero => simp [finSum]
  | succ b ih =>
    change finSum ((a + b) + 1) (fun i => f ⟨i.val, by omega⟩) = _
    simp only [finSum]
    rw [ih (fun i => f ⟨i.val, by omega⟩)]
    dsimp only; omega

theorem finSum_pairs (k : Nat) (f : Fin (2 * k) → Int)
    (h : ∀ L : Fin k, f ⟨2 * L.val, by omega⟩ + f ⟨2 * L.val + 1, by omega⟩ = 0) :
    finSum (2 * k) f = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hstep : 2 * (k + 1) = 2 * k + 2 := by omega
    have hsplit : finSum (2 * k + 2) (fun i => f ⟨i.val, by omega⟩) =
        finSum (2 * k) (fun i => f ⟨i.val, by omega⟩) +
        (f ⟨2 * k, by omega⟩ + f ⟨2 * k + 1, by omega⟩) := by
      simp only [finSum]; omega
    have h1 : finSum (2 * (k + 1)) f = finSum (2 * k + 2) (fun i => f ⟨i.val, by omega⟩) :=
      finSum_cast hstep _ _ (fun _ => rfl)
    rw [h1, hsplit]
    rw [ih (fun i => f ⟨i.val, by omega⟩) (fun L => h ⟨L.val, by omega⟩)]
    have hlast := h ⟨k, by omega⟩; dsimp only at hlast; omega

theorem finSum_blocks3 (k : Nat) (f : Fin (3 * k) → Int)
    (h : ∀ b : Fin k, finSum 3 (fun r => f ⟨3 * b.val + r.val, by omega⟩) = 0) :
    finSum (3 * k) f = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hstep : 3 * (k + 1) = 3 * k + 3 := by omega
    have h1 : finSum (3 * (k + 1)) f = finSum (3 * k + 3) (fun i => f ⟨i.val, by omega⟩) :=
      finSum_cast hstep _ _ (fun _ => rfl)
    rw [h1, finSum_split (3 * k) 3]
    rw [ih (fun i => f ⟨i.val, by omega⟩) (fun b => h ⟨b.val, by omega⟩)]
    have hlast := h ⟨k, by omega⟩
    rw [hlast]; omega

theorem finSum_blocks3_val (k : Nat) (f : Nat → Int) :
    finSum (3 * k) (fun i => f i.val) =
      finSum k (fun b => finSum 3 (fun r => f (3 * b.val + r.val))) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hstep : 3 * (k + 1) = 3 * k + 3 := by omega
    have h1 : finSum (3 * (k + 1)) (fun i => f i.val) = finSum (3 * k + 3) (fun i => f i.val) :=
      finSum_cast hstep _ _ (fun _ => rfl)
    rw [h1, finSum_split (3 * k) 3]
    simp only [finSum] at ih ⊢
    rw [ih]

theorem finSum_rev (k : Nat) (f : Fin k → Int) :
    finSum k (fun i => f ⟨k - 1 - i.val, by omega⟩) = finSum k f := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hsplit : finSum (k + 1) (fun i => f ⟨k - i.val, by omega⟩) =
        f ⟨k, by omega⟩ + finSum k (fun i => f ⟨k - 1 - i.val, by omega⟩) := by
      have h0 : finSum (1 + k) (fun i => f ⟨k - i.val, by omega⟩) =
          finSum 1 (fun i => f ⟨k - i.val, by omega⟩) +
          finSum k (fun j => f ⟨k - (1 + j.val), by omega⟩) := finSum_split 1 k _
      have h1k : k + 1 = 1 + k := by omega
      have hrew : finSum (k + 1) (fun i => f ⟨k - i.val, by omega⟩) =
          finSum (1 + k) (fun i => f ⟨k - i.val, by omega⟩) :=
        finSum_cast h1k _ _ (fun _ => rfl)
      rw [hrew, h0]
      simp only [finSum, Nat.sub_zero, Int.zero_add]
      congr 1
      apply finSum_congr; intro j; congr 1; apply Fin.ext; dsimp only; try omega
    have hgoal : finSum (k + 1) (fun i => f ⟨k + 1 - 1 - i.val, by omega⟩) =
        finSum (k + 1) (fun i => f ⟨k - i.val, by omega⟩) := by
      apply finSum_congr; intro i; rfl
    rw [hgoal, hsplit, ih (fun i => f ⟨i.val, by omega⟩)]
    simp only [finSum]; omega

/-! ### 2. Regional Evaluation Lemmas for `buildASMSRaw` -/

theorem buildASMSRaw_core {n i j : Nat} (hn : 21 ≤ n) (hodd : n % 2 = 1)
    (hi : i < genCsz n) (hj : j < genCsz n) (hnot : ¬(genH0 n + 3 ≤ i ∧ genH0 n + 3 ≤ j)) :
    buildASMSRaw n i j = affEval ((genSpec n).coreAt i j) (genLam n) := by
  have ⟨_, hh0_eq, _, _⟩ := genSpec_ok hn hodd
  have hp := genSpec_props hn hodd
  unfold buildASMSRaw cellToTag
  dsimp only
  have hc : i < genCsz n ∧ j < genCsz n ∧ ¬(genH0 n + 3 ≤ i ∧ genH0 n + 3 ≤ j) := ⟨hi, hj, hnot⟩
  rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
  unfold tagVal CoreSpec.slotAff CoreSpec.coreAt CoreSpec.csz; dsimp only
  rw [hh0_eq]; change affEval (if i * (genH0 n + 6) + j < (genH0 n + 6) * (genH0 n + 6) then _ else _) _ = _
  have hcsz : genCsz n = genH0 n + 6 := rfl
  have hlt : i * (genH0 n + 6) + j < (genH0 n + 6) * (genH0 n + 6) := by
    calc i * (genH0 n + 6) + j < i * (genH0 n + 6) + (genH0 n + 6) := by omega
      _ = (i + 1) * (genH0 n + 6) := by rw [Nat.add_mul _ 1, Nat.one_mul]
      _ ≤ (genH0 n + 6) * (genH0 n + 6) := Nat.mul_le_mul_right _ (by omega)
  rw [ite_eq_left_of_eq_true _ _ (eq_true hlt), hcsz]

theorem buildASMSRaw_last {n ri rj : Nat} (hn : 21 ≤ n) (hodd : n % 2 = 1) (hri : ri < 3) (hrj : rj < 3) :
    buildASMSRaw n (genH0 n + 3 * (genWGrid n - 1) + ri) (genH0 n + 3 * (genWGrid n - 1) + rj) =
      -affEval ((genSpec n).coreAt (genH0 n + ri) (genH0 n + rj)) (genLam n) := by
  have ⟨hn_eq, _, ht3, hw5⟩ := gen_n_eq hn hodd
  have ⟨_, hh0_eq, _, _⟩ := genSpec_ok hn hodd
  have hp := genSpec_props hn hodd
  have hcsz : genCsz n = genH0 n + 6 := rfl
  unfold buildASMSRaw cellToTag; dsimp only
  have hc1 : ¬(genH0 n + 3 * (genWGrid n - 1) + ri < genCsz n ∧
               genH0 n + 3 * (genWGrid n - 1) + rj < genCsz n ∧
               ¬(genH0 n + 3 ≤ genH0 n + 3 * (genWGrid n - 1) + ri ∧
                 genH0 n + 3 ≤ genH0 n + 3 * (genWGrid n - 1) + rj)) := by omega
  have hc2 : genH0 n ≤ genH0 n + 3 * (genWGrid n - 1) + ri ∧
             genH0 n ≤ genH0 n + 3 * (genWGrid n - 1) + rj := by omega
  rw [ite_eq_right_of_eq_false _ _ (eq_false hc1), ite_eq_left_of_eq_true _ _ (eq_true hc2)]
  have hs : (genH0 n + 3 * (genWGrid n - 1) + ri - genH0 n) / 3 = genWGrid n - 1 := by omega
  have hu : (genH0 n + 3 * (genWGrid n - 1) + rj - genH0 n) / 3 = genWGrid n - 1 := by omega
  have hri' : (fin3Of (genH0 n + 3 * (genWGrid n - 1) + ri - genH0 n)).val = ri := by
    dsimp only [fin3Of]; omega
  have hrj' : (fin3Of (genH0 n + 3 * (genWGrid n - 1) + rj - genH0 n)).val = rj := by
    dsimp only [fin3Of]; omega
  have hsu : (genH0 n + 3 * (genWGrid n - 1) + ri - genH0 n) / 3 = genWGrid n - 1 ∧
             (genH0 n + 3 * (genWGrid n - 1) + rj - genH0 n) / 3 = genWGrid n - 1 := ⟨hs, hu⟩
  rw [ite_eq_left_of_eq_true _ _ (eq_true hsu), hri', hrj']
  unfold tagVal CoreSpec.slotAff; dsimp only
  have hlt : (genH0 n + 3 + ri) * genCsz n + (genH0 n + 3 + rj) < (genSpec n).csz * (genSpec n).csz := by
    unfold CoreSpec.csz; rw [hh0_eq]
    calc (genH0 n + 3 + ri) * (genH0 n + 6) + (genH0 n + 3 + rj)
        < (genH0 n + 3 + ri) * (genH0 n + 6) + (genH0 n + 6) := by omega
      _ = (genH0 n + 3 + ri + 1) * (genH0 n + 6) := by rw [Nat.add_mul _ 1, Nat.one_mul]
      _ ≤ (genH0 n + 6) * (genH0 n + 6) := Nat.mul_le_mul_right _ (by omega)
  rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
  have hneg := hp.neg_A00 ri rj hri hrj
  unfold CoreSpec.coreAt CoreSpec.csz at hneg ⊢
  rw [hh0_eq] at hneg ⊢
  have hcsz2 : genCsz n = genH0 n + 6 := rfl; rw [hcsz2]
  rw [hneg, affEval_neg]

theorem buildASMSRaw_T0_M2 {n : Nat} (hn : 21 ≤ n) (hodd : n % 2 = 1) (ri rj : Fin 3) :
    buildASMSRaw n (n - 6 + ri.val) (n - 6 + rj.val) = makeM2 (tripleAt (genM n) 0) ri rj := by
  have ⟨hn_eq, _, ht3, hw5⟩ := gen_n_eq hn hodd
  have hcsz : genCsz n = genH0 n + 6 := rfl
  unfold buildASMSRaw cellToTag; dsimp only
  have hc1 : ¬(n - 6 + ri.val < genCsz n ∧ n - 6 + rj.val < genCsz n ∧
               ¬(genH0 n + 3 ≤ n - 6 + ri.val ∧ genH0 n + 3 ≤ n - 6 + rj.val)) := by omega
  have hc2 : genH0 n ≤ n - 6 + ri.val ∧ genH0 n ≤ n - 6 + rj.val := by omega
  rw [ite_eq_right_of_eq_false _ _ (eq_false hc1), ite_eq_left_of_eq_true _ _ (eq_true hc2)]
  have hs : (n - 6 + ri.val - genH0 n) / 3 = genWGrid n - 2 := by omega
  have hu : (n - 6 + rj.val - genH0 n) / 3 = genWGrid n - 2 := by omega
  have he1 : ¬((n - 6 + ri.val - genH0 n) / 3 = genWGrid n - 1 ∧ (n - 6 + rj.val - genH0 n) / 3 = genWGrid n - 1) := by omega
  have he2 : ¬((n - 6 + ri.val - genH0 n) / 3 = genWGrid n - 3 ∧ (n - 6 + rj.val - genH0 n) / 3 = genWGrid n - 1) := by omega
  have he3 : (n - 6 + ri.val - genH0 n) / 3 = genWGrid n - 2 ∧ (n - 6 + rj.val - genH0 n) / 3 = genWGrid n - 2 := ⟨hs, hu⟩
  rw [ite_eq_right_of_eq_false _ _ (eq_false he1), ite_eq_right_of_eq_false _ _ (eq_false he2),
      ite_eq_left_of_eq_true _ _ (eq_true he3)]
  unfold tagVal lSlotVal makeM; simp only [Bool.false_eq_true, ite_false]
  have hri : fin3Of (n - 6 + ri.val - genH0 n) = ri := by apply Fin.ext; dsimp only [fin3Of]; omega
  have hrj : fin3Of (n - 6 + rj.val - genH0 n) = rj := by apply Fin.ext; dsimp only [fin3Of]; omega
  rw [hri, hrj]

/-- Every `3 × 3` grid block `(s, u)` (`s < w, u < w`) is a `QMR(3, 3)`: all row and col sums are 0. -/
theorem buildASMSRaw_grid_qmr {n s u : Nat} (hn : 21 ≤ n) (hodd : n % 2 = 1)
    (hs : s < genWGrid n) (hu : u < genWGrid n) :
    (∀ ri : Fin 3, finSum 3 (fun rj => buildASMSRaw n (genH0 n + 3 * s + ri.val) (genH0 n + 3 * u + rj.val)) = 0) ∧
    (∀ rj : Fin 3, finSum 3 (fun ri => buildASMSRaw n (genH0 n + 3 * s + ri.val) (genH0 n + 3 * u + rj.val)) = 0) := by
  have ⟨hn_eq, _, ht3, hw5⟩ := gen_n_eq hn hodd
  have ⟨_, hh0_eq, hreff_eq, he_eq⟩ := genSpec_ok hn hodd
  have hp := genSpec_props hn hodd
  have hcsz : genCsz n = genH0 n + 6 := rfl
  have hA00_r := hp.A00_rows (genLam n)
  have hA00_c := hp.A00_cols (genLam n)
  have hA01_r := hp.A01_rows (genLam n)
  have hA01_c := hp.A01_cols (genLam n)
  rw [hh0_eq] at hA00_r hA00_c hA01_r hA01_c
  -- Case 1: core blocks (0,0), (0,1), (1,0)
  by_cases hcore : s < 2 ∧ u < 2 ∧ ¬(s = 1 ∧ u = 1)
  · have heval : ∀ (ri rj : Fin 3),
        buildASMSRaw n (genH0 n + 3 * s + ri.val) (genH0 n + 3 * u + rj.val) =
          affEval ((genSpec n).coreAt (genH0 n + 3 * s + ri.val) (genH0 n + 3 * u + rj.val)) (genLam n) := by
      intro ri rj; exact buildASMSRaw_core hn hodd (by omega) (by omega) (by omega)
    have hsu : (s = 0 ∧ u = 0) ∨ (s = 0 ∧ u = 1) ∨ (s = 1 ∧ u = 0) := by omega
    rcases hsu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨fun ri => ?_, fun rj => ?_⟩
      · simp only [heval]; simp only [Nat.mul_zero, Nat.add_zero]; exact hA00_r ri
      · simp only [heval]; simp only [Nat.mul_zero, Nat.add_zero]; exact hA00_c rj
    · refine ⟨fun ri => ?_, fun rj => ?_⟩
      · simp only [heval]; simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one]; exact hA01_r ri
      · simp only [heval]; simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one]; exact hA01_c rj
    · have hA10 : ∀ (ri rj : Fin 3),
          affEval ((genSpec n).coreAt (genH0 n + 3 + ri.val) (genH0 n + rj.val)) (genLam n) =
            -affEval ((genSpec n).coreAt (genH0 n + ri.val) (genH0 n + 3 + rj.val)) (genLam n) := by
        intro ri rj
        have h1 := hp.A10_eq ri.val rj.val ri.isLt rj.isLt
        rw [hh0_eq] at h1; rw [h1, affEval_neg]
      refine ⟨fun ri => ?_, fun rj => ?_⟩
      · simp only [heval]; simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one, hA10]
        rw [finSum_neg, hA01_r ri]; omega
      · simp only [heval]; simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one, hA10]
        rw [finSum_neg, hA01_c rj]; omega
  -- Case 2: (w-1, w-1) = -A00
  · by_cases hlast : s = genWGrid n - 1 ∧ u = genWGrid n - 1
    · rcases hlast with ⟨rfl, rfl⟩
      refine ⟨fun ri => ?_, fun rj => ?_⟩
      · have h1 : (fun rj : Fin 3 => buildASMSRaw n (genH0 n + 3 * (genWGrid n - 1) + ri.val) (genH0 n + 3 * (genWGrid n - 1) + rj.val)) =
            fun rj : Fin 3 => -affEval ((genSpec n).coreAt (genH0 n + ri.val) (genH0 n + rj.val)) (genLam n) := by
          funext rj; exact buildASMSRaw_last hn hodd ri.isLt rj.isLt
        rw [h1, finSum_neg, hA00_r ri]; omega
      · have h1 : (fun ri : Fin 3 => buildASMSRaw n (genH0 n + 3 * (genWGrid n - 1) + ri.val) (genH0 n + 3 * (genWGrid n - 1) + rj.val)) =
            fun ri : Fin 3 => -affEval ((genSpec n).coreAt (genH0 n + ri.val) (genH0 n + rj.val)) (genLam n) := by
          funext ri; exact buildASMSRaw_last hn hodd ri.isLt rj.isLt
        rw [h1, finSum_neg, hA00_c rj]; omega
    -- Case 3: all other 3x3 grid blocks are either ±makeM blk (tripleAt m idx) or ±extraB
    · have hgrid : ∀ (ri rj : Fin 3),
          let i := genH0 n + 3 * s + ri.val
          let j := genH0 n + 3 * u + rj.val
          ¬(i < genCsz n ∧ j < genCsz n ∧ ¬(genH0 n + 3 ≤ i ∧ genH0 n + 3 ≤ j)) ∧
          (genH0 n ≤ i ∧ genH0 n ≤ j) ∧
          (i - genH0 n) / 3 = s ∧ (j - genH0 n) / 3 = u ∧
          fin3Of (i - genH0 n) = ri ∧ fin3Of (j - genH0 n) = rj := by
        intro ri rj
        refine ⟨by omega, by omega, by omega, by omega,
                by apply Fin.ext; dsimp only [fin3Of]; omega,
                by apply Fin.ext; dsimp only [fin3Of]; omega⟩
      -- Helper: any lSlotVal block has row/col sums 0!
      have hlslot_qmr : ∀ (idx : Nat) (neg : Bool) (blk : Fin 3),
          (∀ ri : Fin 3, finSum 3 (fun rj => lSlotVal (genM n) idx neg blk ri rj) = 0) ∧
          (∀ rj : Fin 3, finSum 3 (fun ri => lSlotVal (genM n) idx neg blk ri rj) = 0) := by
        intro idx neg blk
        have hsum := tripleAt_sum_zero (genM n) idx
        have hbase : (∀ ri, finSum 3 (fun rj => makeM blk (tripleAt (genM n) idx) ri rj) = 0) ∧
                     (∀ rj, finSum 3 (fun ri => makeM blk (tripleAt (genM n) idx) ri rj) = 0) := by
          rcases blk with ⟨b, hb⟩
          have hb3 : b = 0 ∨ b = 1 ∨ b = 2 := by omega
          rcases hb3 with rfl | rfl | rfl
          · exact ⟨makeM1_rows _ hsum, makeM1_cols _ hsum⟩
          · exact ⟨makeM2_rows _ hsum, makeM2_cols _ hsum⟩
          · exact ⟨makeM3_rows _ hsum, makeM3_cols _ hsum⟩
        cases neg
        · exact hbase
        · refine ⟨fun ri => ?_, fun rj => ?_⟩
          · simp only [lSlotVal, ite_true]; rw [finSum_neg, hbase.1 ri]; omega
          · simp only [lSlotVal, ite_true]; rw [finSum_neg, hbase.2 rj]; omega
      -- Dispatch on block coordinates (s, u):
      have heval_step : ∀ (ri rj : Fin 3),
          buildASMSRaw n (genH0 n + 3 * s + ri.val) (genH0 n + 3 * u + rj.val) =
          tagVal n (
            if s = genWGrid n - 3 ∧ u = genWGrid n - 1 then .lSlot 0 false ⟨0, by omega⟩ ri rj
            else if s = genWGrid n - 2 ∧ u = genWGrid n - 2 then .lSlot 0 false ⟨1, by omega⟩ ri rj
            else if s = genWGrid n - 1 ∧ u = genWGrid n - 3 then .lSlot 0 false ⟨2, by omega⟩ ri rj
            else if s = u then .lSlot (1 + (s - 1) / 2) (decide ((s - 1) % 2 = 1)) ⟨1, by omega⟩ ri rj
            else if u = s + 2 then .lSlot (1 + s / 2) (decide (s % 2 = 1)) ⟨0, by omega⟩ ri rj
            else if s = u + 2 then .lSlot (1 + u / 2) (decide (u % 2 = 1)) ⟨2, by omega⟩ ri rj
            else
              let lo := min s u
              let hi := max s u
              let neg := decide (u < s)
              let v := v43Idx (genT n) lo hi
              if v < genT n then .lSlot (1 + (genT n - 1) / 2 + v) neg ⟨0, by omega⟩ ri rj
              else if v < genT n + genQExtra n then .lSlot (1 + (genT n - 1) / 2 + genT n + (v - genT n)) neg ⟨0, by omega⟩ ri rj
              else if v < genT n + genQExtra n + genE n then
                let b := v - genT n - genQExtra n
                if neg then .coreSlot (genCsz n * genCsz n + 9 * genE n + b * 9 + ri.val * 3 + rj.val)
                else .coreSlot (genCsz n * genCsz n + b * 9 + ri.val * 3 + rj.val)
              else
                let fv := v - (genT n + genQExtra n + genE n)
                .lSlot (1 + (genT n - 1) / 2 + genT n + genQExtra n + fv / 3) neg (fin3Of fv) ri rj) := by
        intro ri rj
        have ⟨h1, h2, hs', hu', hri', hrj'⟩ := hgrid ri rj
        unfold buildASMSRaw cellToTag; dsimp only
        rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_left_of_eq_true _ _ (eq_true h2),
            hs', hu', hri', hrj', ite_eq_right_of_eq_false _ _ (eq_false hlast)]
      simp only [heval_step]
      by_cases h0a : s = genWGrid n - 3 ∧ u = genWGrid n - 1
      · simp only [h0a, ite_true]; exact hlslot_qmr _ _ _
      · simp only [h0a, ite_false]
        by_cases h0b : s = genWGrid n - 2 ∧ u = genWGrid n - 2
        · simp only [h0b, ite_true]; exact hlslot_qmr _ _ _
        · simp only [h0b, ite_false]
          by_cases h0c : s = genWGrid n - 1 ∧ u = genWGrid n - 3
          · simp only [h0c, ite_true]; exact hlslot_qmr _ _ _
          · simp only [h0c, ite_false]
            by_cases hd1 : s = u
            · simp only [hd1, ite_true]; exact hlslot_qmr _ _ _
            · simp only [hd1, ite_false]
              by_cases hd2 : u = s + 2
              · simp only [hd2, ite_true]; exact hlslot_qmr _ _ _
              · simp only [hd2, ite_false]
                by_cases hd3 : s = u + 2
                · simp only [hd3, ite_true]; exact hlslot_qmr _ _ _
                · simp only [hd3, ite_false]
                  generalize hv_def : v43Idx (genT n) (min s u) (max s u) = v
                  by_cases hv1 : v < genT n
                  · simp only [hv1, ite_true]; exact hlslot_qmr _ _ _
                  · simp only [hv1, ite_false]
                    by_cases hv2 : v < genT n + genQExtra n
                    · simp only [hv2, ite_true]; exact hlslot_qmr _ _ _
                    · simp only [hv2, ite_false]
                      by_cases hv3 : v < genT n + genQExtra n + genE n
                      · simp only [hv3, ite_true]
                        let b := v - genT n - genQExtra n
                        have hb_lt : b < (genSpec n).e := by rw [he_eq]; omega
                        have hbr := hp.extraB_rows b (genLam n)
                        have hbc := hp.extraB_cols b (genLam n)
                        have hcsz_eq : (genSpec n).csz = genCsz n := by unfold CoreSpec.csz genCsz; rw [hh0_eq]
                        have hcoreB : ∀ (ri rj : Fin 3),
                            tagVal n (.coreSlot (genCsz n * genCsz n + b * 9 + ri.val * 3 + rj.val)) =
                              affEval ((genSpec n).extraBAt b ri.val rj.val) (genLam n) := by
                          intro ri rj
                          unfold tagVal CoreSpec.slotAff CoreSpec.extraBAt; dsimp only
                          rw [hcsz_eq, he_eq]
                          have h1' : ¬(genCsz n * genCsz n + b * 9 + ri.val * 3 + rj.val < genCsz n * genCsz n) := by omega
                          have h2' : genCsz n * genCsz n + b * 9 + ri.val * 3 + rj.val < genCsz n * genCsz n + 9 * genE n := by omega
                          rw [ite_eq_right_of_eq_false _ _ (eq_false h1'), ite_eq_left_of_eq_true _ _ (eq_true h2')]
                          congr 3; omega
                        have hcoreB_neg : ∀ (ri rj : Fin 3),
                            tagVal n (.coreSlot (genCsz n * genCsz n + 9 * genE n + b * 9 + ri.val * 3 + rj.val)) =
                              -affEval ((genSpec n).extraBAt b ri.val rj.val) (genLam n) := by
                          intro ri rj
                          unfold tagVal CoreSpec.slotAff CoreSpec.extraBAt; dsimp only
                          rw [hcsz_eq, he_eq]
                          have h1' : ¬(genCsz n * genCsz n + 9 * genE n + b * 9 + ri.val * 3 + rj.val < genCsz n * genCsz n) := by omega
                          have h2' : ¬(genCsz n * genCsz n + 9 * genE n + b * 9 + ri.val * 3 + rj.val < genCsz n * genCsz n + 9 * genE n) := by omega
                          have h3' : genCsz n * genCsz n + 9 * genE n + b * 9 + ri.val * 3 + rj.val < genCsz n * genCsz n + 18 * genE n := by omega
                          rw [ite_eq_right_of_eq_false _ _ (eq_false h1'), ite_eq_right_of_eq_false _ _ (eq_false h2'),
                              ite_eq_left_of_eq_true _ _ (eq_true h3'), affEval_neg]
                          congr 3; omega
                        by_cases hneg : u < s
                        · simp only [decide_eq_true hneg, ite_true]
                          dsimp only [b] at hcoreB_neg
                          exact ⟨fun ri => by rw [finSum_congr (fun rj => hcoreB_neg ri rj), finSum_neg, hbr ri hb_lt]; omega,
                                 fun rj => by rw [finSum_congr (fun ri => hcoreB_neg ri rj), finSum_neg, hbc rj hb_lt]; omega⟩
                        · simp only [decide_eq_false hneg, Bool.false_eq_true, ite_false]
                          dsimp only [b] at hcoreB
                          exact ⟨fun ri => by rw [finSum_congr (fun rj => hcoreB ri rj)]; exact hbr ri hb_lt,
                                 fun rj => by rw [finSum_congr (fun ri => hcoreB ri rj)]; exact hbc rj hb_lt⟩
                      · simp only [hv3, ite_false]; exact hlslot_qmr _ _ _

/-- Every diagonal `3 × 3` grid block `(s, s)` (`s < w`) has main diagonal sum 0. -/
theorem buildASMSRaw_grid_md {n s : Nat} (hn : 21 ≤ n) (hodd : n % 2 = 1) (hs : s < genWGrid n) :
    finSum 3 (fun r => buildASMSRaw n (genH0 n + 3 * s + r.val) (genH0 n + 3 * s + r.val)) = 0 := by
  have ⟨hn_eq, _, ht3, hw5⟩ := gen_n_eq hn hodd
  have ⟨_, hh0_eq, _, _⟩ := genSpec_ok hn hodd
  have hp := genSpec_props hn hodd
  have hcsz : genCsz n = genH0 n + 6 := rfl
  have hmd := hp.A00_md (genLam n); rw [hh0_eq] at hmd
  by_cases hs0 : s = 0
  · subst hs0
    have h1 : (fun r : Fin 3 => buildASMSRaw n (genH0 n + 3 * 0 + r.val) (genH0 n + 3 * 0 + r.val)) =
        fun r : Fin 3 => affEval ((genSpec n).coreAt (genH0 n + r.val) (genH0 n + r.val)) (genLam n) := by
      funext r; simpa using buildASMSRaw_core hn hodd (by omega) (by omega) (by omega)
    rw [h1]; exact hmd
  · by_cases hsl : s = genWGrid n - 1
    · subst hsl
      have h1 : (fun r : Fin 3 => buildASMSRaw n (genH0 n + 3 * (genWGrid n - 1) + r.val) (genH0 n + 3 * (genWGrid n - 1) + r.val)) =
          fun r : Fin 3 => -affEval ((genSpec n).coreAt (genH0 n + r.val) (genH0 n + r.val)) (genLam n) := by
        funext r; exact buildASMSRaw_last hn hodd r.isLt r.isLt
      rw [h1, finSum_neg, hmd]; omega
    · by_cases hs2 : s = genWGrid n - 2
      · subst hs2
        have h1 : (fun r : Fin 3 => buildASMSRaw n (genH0 n + 3 * (genWGrid n - 2) + r.val) (genH0 n + 3 * (genWGrid n - 2) + r.val)) =
            fun r : Fin 3 => makeM2 (tripleAt (genM n) 0) r r := by
          funext r
          have heq : genH0 n + 3 * (genWGrid n - 2) + r.val = n - 6 + r.val := by omega
          rw [heq]; exact buildASMSRaw_T0_M2 hn hodd r r
        rw [h1]; exact makeM2_main_diag _ (tripleAt_sum_zero (genM n) 0)
      · have h1 : ∀ r : Fin 3,
            buildASMSRaw n (genH0 n + 3 * s + r.val) (genH0 n + 3 * s + r.val) =
              lSlotVal (genM n) (1 + (s - 1) / 2) (decide ((s - 1) % 2 = 1)) ⟨1, by omega⟩ r r := by
          intro r
          unfold buildASMSRaw cellToTag; dsimp only
          have hc1 : ¬(genH0 n + 3 * s + r.val < genCsz n ∧ genH0 n + 3 * s + r.val < genCsz n ∧
                       ¬(genH0 n + 3 ≤ genH0 n + 3 * s + r.val ∧ genH0 n + 3 ≤ genH0 n + 3 * s + r.val)) := by omega
          have hc2 : genH0 n ≤ genH0 n + 3 * s + r.val ∧ genH0 n ≤ genH0 n + 3 * s + r.val := by omega
          rw [ite_eq_right_of_eq_false _ _ (eq_false hc1), ite_eq_left_of_eq_true _ _ (eq_true hc2)]
          have hs' : (genH0 n + 3 * s + r.val - genH0 n) / 3 = s := by omega
          have hr' : fin3Of (genH0 n + 3 * s + r.val - genH0 n) = r := by apply Fin.ext; dsimp only [fin3Of]; omega
          rw [hs', hr']
          have he1 : ¬(s = genWGrid n - 1 ∧ s = genWGrid n - 1) := by omega
          have he2 : ¬(s = genWGrid n - 3 ∧ s = genWGrid n - 1) := by omega
          have he3 : ¬(s = genWGrid n - 2 ∧ s = genWGrid n - 2) := by omega
          have he4 : ¬(s = genWGrid n - 1 ∧ s = genWGrid n - 3) := by omega
          rw [ite_eq_right_of_eq_false _ _ (eq_false he1), ite_eq_right_of_eq_false _ _ (eq_false he2),
              ite_eq_right_of_eq_false _ _ (eq_false he3), ite_eq_right_of_eq_false _ _ (eq_false he4),
              ite_eq_left_of_eq_true _ _ (eq_true rfl)]
          rfl
        simp only [h1]
        have hmd2 := makeM2_main_diag _ (tripleAt_sum_zero (genM n) (1 + (s - 1) / 2))
        by_cases hpar : (s - 1) % 2 = 1
        · simp only [lSlotVal, decide_eq_true hpar, ite_true, makeM]
          rw [finSum_neg, hmd2]; omega
        · simp only [lSlotVal, decide_eq_false hpar, Bool.false_eq_true, ite_false, makeM]
          exact hmd2

/-! ### 3. Strip Lemmas (`P` and `Q` Row/Col Sums, Anti-Symmetry, and `P+Q` Signatures) -/

def stripSig (h0 L c : Nat) : Int :=
  if (h0 - 6 ≤ 2 * L ∧ (2 * L - (h0 - 6)) / 2 + c = 2) ∨
     (8 ≤ h0 ∧ 2 * L = h0 - 8 ∧ c = 0) ∨
     (h0 = 10 ∧ L = 0 ∧ c = 1)
  then -6 else 3

theorem buildASMSRaw_stripP_eval {n L b k c : Nat} (hn : 21 ≤ n) (hodd : n % 2 = 1)
    (hL : L < genH0 n / 2) (hb : b < 2) (hk : k < genT n) (hc : c < 3) :
    let i := 2 * L + b
    let j := genCsz n + 3 * k + c
    buildASMSRaw n i j =
      if genBaseOff n ≤ i then
        makePBase (tripleAt (genM n) (1 + (genT n - 1) / 2 + k)) ⟨i - genBaseOff n, by unfold genBaseOff; omega⟩ ⟨c, hc⟩
      else
        let isLm1 := decide (genBaseOff n = 4 ∧ i < 2)
        let slot := if isLm1 then genT n + k else k
        if slot < 3 * genQExtra n then
          makeLayerP (tripleAt (genM n) (1 + (genT n - 1) / 2 + genT n + slot / 3)) (slot % 3) isLm1 b c
        else
          affEval ((genSpec n).extraPAt (slot - 3 * genQExtra n) b c) (genLam n) := by
  have ⟨hn_eq, _, ht3, hw5⟩ := gen_n_eq hn hodd
  have ⟨_, hh0_eq, hreff_eq, he_eq⟩ := genSpec_ok hn hodd
  have hcas := genH0_cases hodd
  have hcsz : genCsz n = genH0 n + 6 := rfl
  have hq : 3 * genQExtra n + genREff n = genExtraLayers n * genT n := by unfold genQExtra genREff; omega
  dsimp only
  unfold buildASMSRaw cellToTag; dsimp only
  have hc1 : ¬(2 * L + b < genCsz n ∧ genCsz n + 3 * k + c < genCsz n ∧
               ¬(genH0 n + 3 ≤ 2 * L + b ∧ genH0 n + 3 ≤ genCsz n + 3 * k + c)) := by omega
  have hc2 : ¬(genH0 n ≤ 2 * L + b ∧ genH0 n ≤ genCsz n + 3 * k + c) := by omega
  have hc3 : 2 * L + b < genH0 n ∧ genCsz n ≤ genCsz n + 3 * k + c := by omega
  rw [ite_eq_right_of_eq_false _ _ (eq_false hc1), ite_eq_right_of_eq_false _ _ (eq_false hc2),
      ite_eq_left_of_eq_true _ _ (eq_true hc3)]
  have hk' : (genCsz n + 3 * k + c - genCsz n) / 3 = k := by omega
  have hc' : (genCsz n + 3 * k + c - genCsz n) % 3 = c := by omega
  rw [hk', hc']
  by_cases hbo : genBaseOff n ≤ 2 * L + b
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hbo), ite_eq_left_of_eq_true _ _ (eq_true hbo)]
    unfold tagVal; dsimp only
    have hpar : (2 * L + b - genBaseOff n) % 2 = b := by
      have : genBaseOff n % 2 = 0 := by
        rcases hcas with ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ <;> omega
      omega
    have hrow_eq : 2 * (fin3Of ((2 * L + b - genBaseOff n) / 2)).val + (if decide ((2 * L + b - genBaseOff n) % 2 = 1) then 1 else 0) = 2 * L + b - genBaseOff n := by
      dsimp only [fin3Of]
      have hlt3 : (2 * L + b - genBaseOff n) / 2 < 3 := by unfold genBaseOff at *; omega
      have hb2 : b = 0 ∨ b = 1 := by omega
      rw [hpar]; rcases hb2 with rfl | rfl <;> simp <;> (unfold genBaseOff at *; omega)
    have h1 := makePBase_eq_lSlotVal (genM n) (1 + (genT n - 1) / 2 + k)
      (fin3Of ((2 * L + b - genBaseOff n) / 2)) (decide ((2 * L + b - genBaseOff n) % 2 = 1)) ⟨c, hc⟩
    have hfc : (⟨(c + 2) % 3, by omega⟩ : Fin 3) = fin3Of (c + 2) := rfl
    dsimp only at h1; rw [hfc] at h1; rw [← h1]
    congr 1; apply Fin.ext; exact hrow_eq
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hbo), ite_eq_right_of_eq_false _ _ (eq_false hbo)]
    let isLm1 := decide (genBaseOff n = 4 ∧ 2 * L + b < 2)
    let slot := if isLm1 then genT n + k else k
    have hmod2 : (2 * L + b) % 2 = b := by omega
    by_cases hsq : slot < 3 * genQExtra n
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hsq), ite_eq_left_of_eq_true _ _ (eq_true hsq)]
      unfold tagVal makeLayerP; dsimp only
      have h1 := makePBase_eq_lSlotVal (genM n) (1 + (genT n - 1) / 2 + genT n + slot / 3)
        (fin3Of slot) (decide ((2 * L + b) % 2 = 1)) ⟨layerPerm (slot % 3) isLm1 c % 3, by omega⟩
      have hpc_lt : layerPerm (slot % 3) isLm1 c < 3 := layerPerm_lt _ _ _
      have hpc_mod : layerPerm (slot % 3) isLm1 c % 3 = layerPerm (slot % 3) isLm1 c := Nat.mod_eq_of_lt hpc_lt
      have hfin_eq : (⟨(layerPerm (slot % 3) isLm1 c % 3 + 2) % 3, by omega⟩ : Fin 3) = fin3Of (layerPerm (slot % 3) isLm1 c + 2) := by
        apply Fin.ext; dsimp only [fin3Of]; rw [hpc_mod]
      rw [hfin_eq] at h1
      rw [← h1]
      congr 1; apply Fin.ext; dsimp only [fin3Of]
      have hb2 : b = 0 ∨ b = 1 := by omega
      rcases hb2 with rfl | rfl <;> simp [hmod2, slot, isLm1]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hsq), ite_eq_right_of_eq_false _ _ (eq_false hsq)]
      unfold tagVal CoreSpec.slotAff CoreSpec.extraPAt; dsimp only
      have hcsz_eq : (genSpec n).csz = genCsz n := by unfold CoreSpec.csz genCsz; rw [hh0_eq]
      rw [hcsz_eq, he_eq, hreff_eq, hmod2]
      have hs_lt : slot - 3 * genQExtra n < genREff n := by
        have : slot < 3 * genQExtra n + genREff n := by
          rw [hq]
          rcases hcas with ⟨_, hh, he, hbo'⟩ | ⟨_, hh, he, hbo'⟩ | ⟨_, hh, he, hbo'⟩
          · omega
          · simp [isLm1, slot, hbo', he]; omega
          · simp [isLm1, slot, hbo', he]; split <;> omega
        omega
      have h1' : ¬(genCsz n * genCsz n + 18 * genE n + (slot - 3 * genQExtra n) * 6 + b * 3 + c < genCsz n * genCsz n) := by omega
      have h2' : ¬(genCsz n * genCsz n + 18 * genE n + (slot - 3 * genQExtra n) * 6 + b * 3 + c < genCsz n * genCsz n + 9 * genE n) := by omega
      have h3' : ¬(genCsz n * genCsz n + 18 * genE n + (slot - 3 * genQExtra n) * 6 + b * 3 + c < genCsz n * genCsz n + 18 * genE n) := by omega
      have h4' : genCsz n * genCsz n + 18 * genE n + (slot - 3 * genQExtra n) * 6 + b * 3 + c < genCsz n * genCsz n + 18 * genE n + 6 * genREff n := by omega
      rw [ite_eq_right_of_eq_false _ _ (eq_false h1'), ite_eq_right_of_eq_false _ _ (eq_false h2'),
          ite_eq_right_of_eq_false _ _ (eq_false h3'), ite_eq_left_of_eq_true _ _ (eq_true h4')]
      congr 2; omega

theorem buildASMSRaw_stripQ_eval {n L b k r : Nat} (hn : 21 ≤ n) (hodd : n % 2 = 1)
    (hL : L < genH0 n / 2) (hb : b < 2) (hk : k < genT n) (hr : r < 3) :
    let i := genCsz n + 3 * k + r
    let j := 2 * L + b
    buildASMSRaw n i j =
      if genBaseOff n ≤ j then
        makeQBase (tripleAt (genM n) (1 + (genT n - 1) / 2 + k)) ⟨r, hr⟩ ⟨j - genBaseOff n, by unfold genBaseOff; omega⟩
      else
        let isLm1 := decide (genBaseOff n = 4 ∧ j < 2)
        let slot := if isLm1 then genT n + k else k
        if slot < 3 * genQExtra n then
          makeLayerQ (tripleAt (genM n) (1 + (genT n - 1) / 2 + genT n + slot / 3)) (slot % 3) isLm1 r b
        else
          affEval ((genSpec n).extraQAt (slot - 3 * genQExtra n) r b) (genLam n) := by
  have ⟨hn_eq, _, ht3, hw5⟩ := gen_n_eq hn hodd
  have ⟨_, hh0_eq, hreff_eq, he_eq⟩ := genSpec_ok hn hodd
  have hcas := genH0_cases hodd
  have hcsz : genCsz n = genH0 n + 6 := rfl
  have hq : 3 * genQExtra n + genREff n = genExtraLayers n * genT n := by unfold genQExtra genREff; omega
  dsimp only
  unfold buildASMSRaw cellToTag; dsimp only
  have hc1 : ¬(genCsz n + 3 * k + r < genCsz n ∧ 2 * L + b < genCsz n ∧
               ¬(genH0 n + 3 ≤ genCsz n + 3 * k + r ∧ genH0 n + 3 ≤ 2 * L + b)) := by omega
  have hc2 : ¬(genH0 n ≤ genCsz n + 3 * k + r ∧ genH0 n ≤ 2 * L + b) := by omega
  have hc3 : ¬(genCsz n + 3 * k + r < genH0 n ∧ genCsz n ≤ 2 * L + b) := by omega
  rw [ite_eq_right_of_eq_false _ _ (eq_false hc1), ite_eq_right_of_eq_false _ _ (eq_false hc2),
      ite_eq_right_of_eq_false _ _ (eq_false hc3)]
  have hk' : (genCsz n + 3 * k + r - genCsz n) / 3 = k := by omega
  have hr' : (genCsz n + 3 * k + r - genCsz n) % 3 = r := by omega
  rw [hk', hr']
  by_cases hbo : genBaseOff n ≤ 2 * L + b
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hbo), ite_eq_left_of_eq_true _ _ (eq_true hbo)]
    unfold tagVal; dsimp only
    have hpar : (2 * L + b - genBaseOff n) % 2 = b := by
      have : genBaseOff n % 2 = 0 := by
        rcases hcas with ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ <;> omega
      omega
    have hcol_eq : 2 * (fin3Of ((2 * L + b - genBaseOff n) / 2)).val + (if decide ((2 * L + b - genBaseOff n) % 2 = 1) then 1 else 0) = 2 * L + b - genBaseOff n := by
      dsimp only [fin3Of]
      have hlt3 : (2 * L + b - genBaseOff n) / 2 < 3 := by unfold genBaseOff at *; omega
      have hb2 : b = 0 ∨ b = 1 := by omega
      rw [hpar]; rcases hb2 with rfl | rfl <;> simp <;> (unfold genBaseOff at *; omega)
    have h1 := makeQBase_eq_lSlotVal (genM n) (1 + (genT n - 1) / 2 + k) ⟨r, hr⟩
      (fin3Of ((2 * L + b - genBaseOff n) / 2)) (decide ((2 * L + b - genBaseOff n) % 2 = 1))
    have hfin_r : (⟨r, hr⟩ : Fin 3) = fin3Of r := by apply Fin.ext; dsimp only [fin3Of]; omega
    rw [hfin_r] at h1
    rw [← h1, ← hfin_r]; congr 1; apply Fin.ext; exact hcol_eq
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hbo), ite_eq_right_of_eq_false _ _ (eq_false hbo)]
    let isLm1 := decide (genBaseOff n = 4 ∧ 2 * L + b < 2)
    let slot := if isLm1 then genT n + k else k
    have hmod2 : (2 * L + b) % 2 = b := by omega
    by_cases hsq : slot < 3 * genQExtra n
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hsq), ite_eq_left_of_eq_true _ _ (eq_true hsq)]
      unfold tagVal makeLayerQ; dsimp only
      have h1 := makeQBase_eq_lSlotVal (genM n) (1 + (genT n - 1) / 2 + genT n + slot / 3)
        ⟨layerPerm (slot % 3) isLm1 r % 3, by omega⟩ (fin3Of slot) (decide ((2 * L + b) % 2 = 1))
      have hpr_lt : layerPerm (slot % 3) isLm1 r < 3 := layerPerm_lt _ _ _
      have hfin_eq : (⟨layerPerm (slot % 3) isLm1 r % 3, by omega⟩ : Fin 3) = fin3Of (layerPerm (slot % 3) isLm1 r) := by
        apply Fin.ext; dsimp only [fin3Of]
      rw [hfin_eq] at h1
      rw [← h1]
      congr 1
      apply Fin.ext; dsimp only [fin3Of]
      have hb2 : b = 0 ∨ b = 1 := by omega
      rcases hb2 with rfl | rfl <;> simp [hmod2, slot, isLm1]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hsq), ite_eq_right_of_eq_false _ _ (eq_false hsq)]
      unfold tagVal CoreSpec.slotAff CoreSpec.extraQAt; dsimp only
      have hcsz_eq : (genSpec n).csz = genCsz n := by unfold CoreSpec.csz genCsz; rw [hh0_eq]
      rw [hcsz_eq, he_eq, hreff_eq, hmod2]
      have h1' : ¬(genCsz n * genCsz n + 18 * genE n + 6 * genREff n + (slot - 3 * genQExtra n) * 6 + r * 2 + b < genCsz n * genCsz n) := by omega
      have h2' : ¬(genCsz n * genCsz n + 18 * genE n + 6 * genREff n + (slot - 3 * genQExtra n) * 6 + r * 2 + b < genCsz n * genCsz n + 9 * genE n) := by omega
      have h3' : ¬(genCsz n * genCsz n + 18 * genE n + 6 * genREff n + (slot - 3 * genQExtra n) * 6 + r * 2 + b < genCsz n * genCsz n + 18 * genE n) := by omega
      have h4' : ¬(genCsz n * genCsz n + 18 * genE n + 6 * genREff n + (slot - 3 * genQExtra n) * 6 + r * 2 + b < genCsz n * genCsz n + 18 * genE n + 6 * genREff n) := by omega
      rw [ite_eq_right_of_eq_false _ _ (eq_false h1'), ite_eq_right_of_eq_false _ _ (eq_false h2'),
          ite_eq_right_of_eq_false _ _ (eq_false h3'), ite_eq_right_of_eq_false _ _ (eq_false h4')]
      congr 2; omega

theorem buildASMSRaw_stripP_row_sum {n i k : Nat} (hn : 21 ≤ n) (hodd : n % 2 = 1)
    (hi : i < genH0 n) (hk : k < genT n) :
    finSum 3 (fun c => buildASMSRaw n i (genCsz n + 3 * k + c.val)) = 0 := by
  have ⟨_, hh0_eq, hreff_eq, _⟩ := genSpec_ok hn hodd
  have hp := genSpec_props hn hodd
  have hcas := genH0_cases hodd
  have hq : 3 * genQExtra n + genREff n = genExtraLayers n * genT n := by unfold genQExtra genREff; omega
  have hi_eq : i = 2 * (i / 2) + i % 2 := by omega
  have hL : i / 2 < genH0 n / 2 := by
    rcases hcas with ⟨_, hh, _, _⟩ | ⟨_, hh, _, _⟩ | ⟨_, hh, _, _⟩ <;> omega
  have heval : ∀ c : Fin 3, buildASMSRaw n i (genCsz n + 3 * k + c.val) =
      buildASMSRaw n (2 * (i / 2) + i % 2) (genCsz n + 3 * k + c.val) := fun c => by rw [← hi_eq]
  rw [finSum_congr (fun c => (heval c).trans (buildASMSRaw_stripP_eval hn hodd hL (by omega : i % 2 < 2) hk c.isLt))]; dsimp only
  by_cases hbo : genBaseOff n ≤ 2 * (i / 2) + i % 2
  · simp only [hbo, ite_true]
    exact makePBase_row_sum _ (tripleAt_sum_zero _ _) _
  · simp only [hbo, ite_false]
    let isLm1 := decide (genBaseOff n = 4 ∧ 2 * (i / 2) + i % 2 < 2)
    let slot := if isLm1 then genT n + k else k
    change finSum 3 (fun c => if slot < 3 * genQExtra n then makeLayerP (tripleAt (genM n) (1 + (genT n - 1) / 2 + genT n + slot / 3)) (slot % 3) isLm1 (i % 2) c.val else affEval ((genSpec n).extraPAt (slot - 3 * genQExtra n) (i % 2) c.val) (genLam n)) = 0
    by_cases hsq : slot < 3 * genQExtra n
    · simp only [hsq, ite_true]
      simp only [finSum]
      have h1 := makeLayerP_row_sum (tripleAt (genM n) (1 + (genT n - 1) / 2 + genT n + slot / 3))
        (tripleAt_sum_zero (genM n) _) (slot % 3) (by omega) isLm1 (i % 2) (by omega)
      omega
    · simp only [hsq, ite_false]
      have hs_lt : slot - 3 * genQExtra n < (genSpec n).r_eff := by
        rw [hreff_eq]
        have : slot < 3 * genQExtra n + genREff n := by
          rw [hq]
          rcases hcas with ⟨_, hh, he, hbo'⟩ | ⟨_, hh, he, hbo'⟩ | ⟨_, hh, he, hbo'⟩
          · omega
          · simp [isLm1, slot, hbo', he]; omega
          · simp [isLm1, slot, hbo', he]; split <;> omega
        omega
      have hpar : i % 2 = 0 ∨ i % 2 = 1 := by omega
      rcases hpar with hp0 | hp1
      · rw [show (fun c : Fin 3 => affEval ((genSpec n).extraPAt (slot - 3 * genQExtra n) (i % 2) c.val) (genLam n)) = (fun c : Fin 3 => affEval ((genSpec n).extraPAt (slot - 3 * genQExtra n) 0 c.val) (genLam n)) by funext c; rw [hp0]]; exact hp.extraP_row_sum _ (genLam n) hs_lt
      · rw [show (fun c : Fin 3 => affEval ((genSpec n).extraPAt (slot - 3 * genQExtra n) (i % 2) c.val) (genLam n)) = (fun c : Fin 3 => affEval ((genSpec n).extraPAt (slot - 3 * genQExtra n) 1 c.val) (genLam n)) by funext c; rw [hp1]]
        have hanti : ∀ c : Fin 3, affEval ((genSpec n).extraPAt (slot - 3 * genQExtra n) 1 c.val) (genLam n) =
            -affEval ((genSpec n).extraPAt (slot - 3 * genQExtra n) 0 c.val) (genLam n) := fun c => by
          rw [hp.extraP_antisym _ c.val hs_lt c.isLt, affEval_neg]
        simp only [hanti]; rw [finSum_neg, hp.extraP_row_sum _ (genLam n) hs_lt]; omega

theorem buildASMSRaw_stripQ_col_sum {n j k : Nat} (hn : 21 ≤ n) (hodd : n % 2 = 1)
    (hj : j < genH0 n) (hk : k < genT n) :
    finSum 3 (fun r => buildASMSRaw n (genCsz n + 3 * k + r.val) j) = 0 := by
  have ⟨_, hh0_eq, hreff_eq, _⟩ := genSpec_ok hn hodd
  have hp := genSpec_props hn hodd
  have hcas := genH0_cases hodd
  have hq : 3 * genQExtra n + genREff n = genExtraLayers n * genT n := by unfold genQExtra genREff; omega
  have hj_eq : j = 2 * (j / 2) + j % 2 := by omega
  have hL : j / 2 < genH0 n / 2 := by
    rcases hcas with ⟨_, hh, _, _⟩ | ⟨_, hh, _, _⟩ | ⟨_, hh, _, _⟩ <;> omega
  have heval : ∀ r : Fin 3, buildASMSRaw n (genCsz n + 3 * k + r.val) j =
      buildASMSRaw n (genCsz n + 3 * k + r.val) (2 * (j / 2) + j % 2) := fun r => by rw [← hj_eq]
  rw [finSum_congr (fun r => (heval r).trans (buildASMSRaw_stripQ_eval hn hodd hL (by omega : j % 2 < 2) hk r.isLt))]; dsimp only
  by_cases hbo : genBaseOff n ≤ 2 * (j / 2) + j % 2
  · simp only [hbo, ite_true]
    exact makeQBase_col_sum _ (tripleAt_sum_zero _ _) _
  · simp only [hbo, ite_false]
    let isLm1 := decide (genBaseOff n = 4 ∧ 2 * (j / 2) + j % 2 < 2)
    let slot := if isLm1 then genT n + k else k
    change finSum 3 (fun r => if slot < 3 * genQExtra n then makeLayerQ (tripleAt (genM n) (1 + (genT n - 1) / 2 + genT n + slot / 3)) (slot % 3) isLm1 r.val (j % 2) else affEval ((genSpec n).extraQAt (slot - 3 * genQExtra n) r.val (j % 2)) (genLam n)) = 0
    by_cases hsq : slot < 3 * genQExtra n
    · simp only [hsq, ite_true]
      simp only [finSum]
      have h1 := makeLayerQ_col_sum (tripleAt (genM n) (1 + (genT n - 1) / 2 + genT n + slot / 3))
        (tripleAt_sum_zero (genM n) _) (slot % 3) (by omega) isLm1 (j % 2) (by omega)
      omega
    · simp only [hsq, ite_false]
      have hs_lt : slot - 3 * genQExtra n < (genSpec n).r_eff := by
        rw [hreff_eq]
        have : slot < 3 * genQExtra n + genREff n := by
          rw [hq]
          rcases hcas with ⟨_, hh, he, hbo'⟩ | ⟨_, hh, he, hbo'⟩ | ⟨_, hh, he, hbo'⟩
          · omega
          · simp [isLm1, slot, hbo', he]; omega
          · simp [isLm1, slot, hbo', he]; split <;> omega
        omega
      have hpar : j % 2 = 0 ∨ j % 2 = 1 := by omega
      rcases hpar with hp0 | hp1
      · rw [show (fun r : Fin 3 => affEval ((genSpec n).extraQAt (slot - 3 * genQExtra n) r.val (j % 2)) (genLam n)) = (fun r : Fin 3 => affEval ((genSpec n).extraQAt (slot - 3 * genQExtra n) r.val 0) (genLam n)) by funext r; rw [hp0]]; exact hp.extraQ_col_sum _ (genLam n) hs_lt
      · rw [show (fun r : Fin 3 => affEval ((genSpec n).extraQAt (slot - 3 * genQExtra n) r.val (j % 2)) (genLam n)) = (fun r : Fin 3 => affEval ((genSpec n).extraQAt (slot - 3 * genQExtra n) r.val 1) (genLam n)) by funext r; rw [hp1]]
        have hanti : ∀ r : Fin 3, affEval ((genSpec n).extraQAt (slot - 3 * genQExtra n) r.val 1) (genLam n) =
            -affEval ((genSpec n).extraQAt (slot - 3 * genQExtra n) r.val 0) (genLam n) := fun r => by
          rw [hp.extraQ_antisym _ r.val hs_lt r.isLt, affEval_neg]
        simp only [hanti]; rw [finSum_neg, hp.extraQ_col_sum _ (genLam n) hs_lt]; omega

theorem buildASMSRaw_stripP_antisym {n L j : Nat} (hn : 21 ≤ n) (hodd : n % 2 = 1)
    (hL : L < genH0 n / 2) (hj1 : genCsz n ≤ j) (hj2 : j < n) :
    buildASMSRaw n (2 * L + 1) j = -buildASMSRaw n (2 * L) j := by
  have ⟨hn_eq, _, ht3, _⟩ := gen_n_eq hn hodd
  have ⟨_, hh0_eq, hreff_eq, _⟩ := genSpec_ok hn hodd
  have hp := genSpec_props hn hodd
  have hcas := genH0_cases hodd
  have hcsz : genCsz n = genH0 n + 6 := rfl
  have hq : 3 * genQExtra n + genREff n = genExtraLayers n * genT n := by unfold genQExtra genREff; omega
  let k := (j - genCsz n) / 3
  let c := (j - genCsz n) % 3
  have hj_eq : j = genCsz n + 3 * k + c := by omega
  have hk : k < genT n := by unfold genWGrid at hn_eq; omega
  have hc : c < 3 := by omega
  rw [hj_eq]
  have h0 := buildASMSRaw_stripP_eval hn hodd hL (by omega : 0 < 2) hk hc
  have h1 := buildASMSRaw_stripP_eval hn hodd hL (by omega : 1 < 2) hk hc
  dsimp only at h0 h1
  simp only [Nat.add_zero] at h0
  rw [h0, h1]
  have hbo_even : genBaseOff n % 2 = 0 := by
    rcases hcas with ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ <;> omega
  by_cases hbo : genBaseOff n ≤ 2 * L
  · have hbo1 : genBaseOff n ≤ 2 * L + 1 := by omega
    rw [ite_eq_left_of_eq_true _ _ (eq_true hbo), ite_eq_left_of_eq_true _ _ (eq_true hbo1)]
    have hbase : 2 * L - genBaseOff n = 2 * ((2 * L - genBaseOff n) / 2) := by omega
    have hbase1 : 2 * L + 1 - genBaseOff n = 2 * ((2 * L - genBaseOff n) / 2) + 1 := by omega
    have hlt3 : (2 * L - genBaseOff n) / 2 < 3 := by unfold genBaseOff at *; omega
    have hanti := makePBase_antisym (tripleAt (genM n) (1 + (genT n - 1) / 2 + k)) ⟨(2 * L - genBaseOff n) / 2, hlt3⟩ ⟨c, hc⟩
    have ha1 : (⟨2 * L + 1 - genBaseOff n, by unfold genBaseOff; omega⟩ : Fin 6) = ⟨2 * ((2 * L - genBaseOff n) / 2) + 1, by omega⟩ := by apply Fin.ext; dsimp only; omega
    have ha0 : (⟨2 * L - genBaseOff n, by unfold genBaseOff; omega⟩ : Fin 6) = ⟨2 * ((2 * L - genBaseOff n) / 2), by omega⟩ := by apply Fin.ext; dsimp only; omega
    rw [ha1, ha0]; exact hanti
  · have hbo1 : ¬(genBaseOff n ≤ 2 * L + 1) := by omega
    rw [ite_eq_right_of_eq_false _ _ (eq_false hbo), ite_eq_right_of_eq_false _ _ (eq_false hbo1)]
    have his_eq : decide (genBaseOff n = 4 ∧ 2 * L + 1 < 2) = decide (genBaseOff n = 4 ∧ 2 * L < 2) := by
      by_cases hL0 : L = 0
      · subst hL0; rfl
      · simp [show ¬(2 * L + 1 < 2) by omega, show ¬(2 * L < 2) by omega]
    rw [his_eq]
    let isLm1 := decide (genBaseOff n = 4 ∧ 2 * L < 2)
    let slot := if isLm1 then genT n + k else k
    by_cases hsq : slot < 3 * genQExtra n
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hsq), ite_eq_left_of_eq_true _ _ (eq_true hsq)]
      exact makeLayerP_antisym _ (slot % 3) (by omega) isLm1 c hc
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hsq), ite_eq_right_of_eq_false _ _ (eq_false hsq)]
      have hs_lt : slot - 3 * genQExtra n < (genSpec n).r_eff := by
        rw [hreff_eq]
        have : slot < 3 * genQExtra n + genREff n := by
          rw [hq]
          rcases hcas with ⟨_, hh, he, hbo'⟩ | ⟨_, hh, he, hbo'⟩ | ⟨_, hh, he, hbo'⟩
          · omega
          · simp [isLm1, slot, hbo', he]; omega
          · simp [isLm1, slot, hbo', he]; split <;> omega
        omega
      rw [hp.extraP_antisym _ c hs_lt hc, affEval_neg]

theorem buildASMSRaw_stripQ_antisym {n L i : Nat} (hn : 21 ≤ n) (hodd : n % 2 = 1)
    (hL : L < genH0 n / 2) (hi1 : genCsz n ≤ i) (hi2 : i < n) :
    buildASMSRaw n i (2 * L + 1) = -buildASMSRaw n i (2 * L) := by
  have ⟨hn_eq, _, ht3, _⟩ := gen_n_eq hn hodd
  have ⟨_, hh0_eq, hreff_eq, _⟩ := genSpec_ok hn hodd
  have hp := genSpec_props hn hodd
  have hcas := genH0_cases hodd
  have hcsz : genCsz n = genH0 n + 6 := rfl
  have hq : 3 * genQExtra n + genREff n = genExtraLayers n * genT n := by unfold genQExtra genREff; omega
  let k := (i - genCsz n) / 3
  let r := (i - genCsz n) % 3
  have hi_eq : i = genCsz n + 3 * k + r := by omega
  have hk : k < genT n := by unfold genWGrid at hn_eq; omega
  have hr : r < 3 := by omega
  rw [hi_eq]
  have h0 := buildASMSRaw_stripQ_eval hn hodd hL (by omega : 0 < 2) hk hr
  have h1 := buildASMSRaw_stripQ_eval hn hodd hL (by omega : 1 < 2) hk hr
  dsimp only at h0 h1
  simp only [Nat.add_zero] at h0
  rw [h0, h1]
  have hbo_even : genBaseOff n % 2 = 0 := by
    rcases hcas with ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ <;> omega
  by_cases hbo : genBaseOff n ≤ 2 * L
  · have hbo1 : genBaseOff n ≤ 2 * L + 1 := by omega
    rw [ite_eq_left_of_eq_true _ _ (eq_true hbo), ite_eq_left_of_eq_true _ _ (eq_true hbo1)]
    have hlt3 : (2 * L - genBaseOff n) / 2 < 3 := by unfold genBaseOff at *; omega
    have hanti := makeQBase_antisym (tripleAt (genM n) (1 + (genT n - 1) / 2 + k)) ⟨r, hr⟩ ⟨(2 * L - genBaseOff n) / 2, hlt3⟩
    have ha1 : (⟨2 * L + 1 - genBaseOff n, by unfold genBaseOff; omega⟩ : Fin 6) = ⟨2 * ((2 * L - genBaseOff n) / 2) + 1, by omega⟩ := by apply Fin.ext; dsimp only; omega
    have ha0 : (⟨2 * L - genBaseOff n, by unfold genBaseOff; omega⟩ : Fin 6) = ⟨2 * ((2 * L - genBaseOff n) / 2), by omega⟩ := by apply Fin.ext; dsimp only; omega
    rw [ha1, ha0]; exact hanti
  · have hbo1 : ¬(genBaseOff n ≤ 2 * L + 1) := by omega
    rw [ite_eq_right_of_eq_false _ _ (eq_false hbo), ite_eq_right_of_eq_false _ _ (eq_false hbo1)]
    have his_eq : decide (genBaseOff n = 4 ∧ 2 * L + 1 < 2) = decide (genBaseOff n = 4 ∧ 2 * L < 2) := by
      by_cases hL0 : L = 0
      · subst hL0; rfl
      · simp [show ¬(2 * L + 1 < 2) by omega, show ¬(2 * L < 2) by omega]
    rw [his_eq]
    let isLm1 := decide (genBaseOff n = 4 ∧ 2 * L < 2)
    let slot := if isLm1 then genT n + k else k
    by_cases hsq : slot < 3 * genQExtra n
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hsq), ite_eq_left_of_eq_true _ _ (eq_true hsq)]
      exact makeLayerQ_antisym _ (slot % 3) (by omega) isLm1 r hr
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hsq), ite_eq_right_of_eq_false _ _ (eq_false hsq)]
      have hs_lt : slot - 3 * genQExtra n < (genSpec n).r_eff := by
        rw [hreff_eq]
        have : slot < 3 * genQExtra n + genREff n := by
          rw [hq]
          rcases hcas with ⟨_, hh, he, hbo'⟩ | ⟨_, hh, he, hbo'⟩ | ⟨_, hh, he, hbo'⟩
          · omega
          · simp [isLm1, slot, hbo', he]; omega
          · simp [isLm1, slot, hbo', he]; split <;> omega
        omega
      rw [hp.extraQ_antisym _ r hs_lt hr, affEval_neg]

theorem buildASMSRaw_stripPQ_sum {n L j : Nat} (hn : 21 ≤ n) (hodd : n % 2 = 1)
    (hL : L < genH0 n / 2) (hj1 : genCsz n ≤ j) (hj2 : j < n) :
    buildASMSRaw n (2 * L) j + buildASMSRaw n j (2 * L) = stripSig (genH0 n) L ((j - genCsz n) % 3) := by
  have ⟨hn_eq, _, ht3, _⟩ := gen_n_eq hn hodd
  have ⟨_, hh0_eq, hreff_eq, _⟩ := genSpec_ok hn hodd
  have hp := genSpec_props hn hodd
  have hcas := genH0_cases hodd
  have hcsz : genCsz n = genH0 n + 6 := rfl
  have hq : 3 * genQExtra n + genREff n = genExtraLayers n * genT n := by unfold genQExtra genREff; omega
  let k := (j - genCsz n) / 3
  let c := (j - genCsz n) % 3
  have hj_eq : j = genCsz n + 3 * k + c := by omega
  have hk : k < genT n := by unfold genWGrid at hn_eq; omega
  have hc : c < 3 := by omega
  have hP := buildASMSRaw_stripP_eval hn hodd hL (by omega : 0 < 2) hk hc
  have hQ := buildASMSRaw_stripQ_eval hn hodd hL (by omega : 0 < 2) hk hc
  dsimp only at hP hQ
  simp only [Nat.add_zero] at hP hQ
  rw [← hj_eq] at hP hQ; rw [hP, hQ]
  unfold stripSig
  have hbo_even : genBaseOff n % 2 = 0 := by
    rcases hcas with ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ <;> omega
  by_cases hbo : genBaseOff n ≤ 2 * L
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hbo), ite_eq_left_of_eq_true _ _ (eq_true hbo)]
    have hlt3 : (2 * L - genBaseOff n) / 2 < 3 := by unfold genBaseOff at *; omega
    have hsum := makePBase_QBase_sum (tripleAt (genM n) (1 + (genT n - 1) / 2 + k))
      ⟨(2 * L - genBaseOff n) / 2, hlt3⟩ ⟨c, hc⟩
    have heq1 : makePBase (tripleAt (genM n) (1 + (genT n - 1) / 2 + k)) ⟨2 * L - genBaseOff n, by unfold genBaseOff; omega⟩ ⟨c, hc⟩ =
        makePBase (tripleAt (genM n) (1 + (genT n - 1) / 2 + k)) ⟨2 * ((2 * L - genBaseOff n) / 2), by omega⟩ ⟨c, hc⟩ := by
      congr 1; apply Fin.ext; dsimp only; omega
    have heq2 : makeQBase (tripleAt (genM n) (1 + (genT n - 1) / 2 + k)) ⟨c, hc⟩ ⟨2 * L - genBaseOff n, by unfold genBaseOff; omega⟩ =
        makeQBase (tripleAt (genM n) (1 + (genT n - 1) / 2 + k)) ⟨c, hc⟩ ⟨2 * ((2 * L - genBaseOff n) / 2), by omega⟩ := by
      congr 1; apply Fin.ext; dsimp only; omega
    rw [heq1, heq2, hsum]
    unfold genBaseOff at *
    have hc_iff : (((2 * L - (genH0 n - 6)) / 2 = 0 ∧ c = 2) ∨ ((2 * L - (genH0 n - 6)) / 2 = 1 ∧ c = 1) ∨ ((2 * L - (genH0 n - 6)) / 2 = 2 ∧ c = 0)) ↔
        ((genH0 n - 6 ≤ 2 * L ∧ (2 * L - (genH0 n - 6)) / 2 + c = 2) ∨ (8 ≤ genH0 n ∧ 2 * L = genH0 n - 8 ∧ c = 0) ∨ (genH0 n = 10 ∧ L = 0 ∧ c = 1)) := by
      constructor <;> intro h <;> omega
    by_cases hcond : ((2 * L - (genH0 n - 6)) / 2 = 0 ∧ c = 2) ∨ ((2 * L - (genH0 n - 6)) / 2 = 1 ∧ c = 1) ∨ ((2 * L - (genH0 n - 6)) / 2 = 2 ∧ c = 0)
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hcond), ite_eq_left_of_eq_true _ _ (eq_true (hc_iff.mp hcond))]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hcond), ite_eq_right_of_eq_false _ _ (eq_false (fun h => hcond (hc_iff.mpr h)))]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hbo), ite_eq_right_of_eq_false _ _ (eq_false hbo)]
    let isLm1 := decide (genBaseOff n = 4 ∧ 2 * L < 2)
    let slot := if isLm1 then genT n + k else k
    by_cases hsq : slot < 3 * genQExtra n
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hsq), ite_eq_left_of_eq_true _ _ (eq_true hsq)]
      rw [makeLayerPQ_sum _ (slot % 3) (by omega) isLm1 c hc]
      have hc3 : c = 0 ∨ c = 1 ∨ c = 2 := by omega
      rcases hcas with ⟨_, hh, _, hb⟩ | ⟨_, hh, _, hb⟩ | ⟨_, hh, _, hb⟩
      · omega
      · have hL0 : L = 0 := by omega
        subst hL0
        rcases hc3 with hc' | hc' | hc' <;> (simp only [isLm1, hh, hb, show (j - genCsz n) % 3 = c from rfl, hc']; decide)
      · have hL01 : L = 0 ∨ L = 1 := by omega
        rcases hL01 with rfl | rfl
        · rcases hc3 with hc' | hc' | hc' <;> (simp only [isLm1, hh, hb, show (j - genCsz n) % 3 = c from rfl, hc']; decide)
        · rcases hc3 with hc' | hc' | hc' <;> (simp only [isLm1, hh, hb, show (j - genCsz n) % 3 = c from rfl, hc']; decide)
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hsq), ite_eq_right_of_eq_false _ _ (eq_false hsq)]
      have hs_lt : slot - 3 * genQExtra n < (genSpec n).r_eff := by
        rw [hreff_eq]
        have : slot < 3 * genQExtra n + genREff n := by
          rw [hq]
          rcases hcas with ⟨_, hh, he, hbo'⟩ | ⟨_, hh, he, hbo'⟩ | ⟨_, hh, he, hbo'⟩
          · omega
          · simp [isLm1, slot, hbo', he]; omega
          · simp [isLm1, slot, hbo', he]; split <;> omega
        omega
      rw [hp.extraPQ_sum _ c (genLam n) hs_lt hc, hh0_eq]
      have hc3 : c = 0 ∨ c = 1 ∨ c = 2 := by omega
      rcases hcas with ⟨_, hh, he, hb⟩ | ⟨_, hh, he, hb⟩ | ⟨_, hh, he, hb⟩
      · omega
      · have hL0 : L = 0 := by omega
        subst hL0
        rcases hc3 with hc' | hc' | hc' <;> (simp only [hh, show (j - genCsz n) % 3 = c from rfl, hc']; decide)
      · have hL0 : L = 0 := by
          by_cases h0 : L = 0
          · exact h0
          · have his : isLm1 = false := by simp [isLm1, hb]; omega
            have hsl : slot = k := by simp [slot, his]
            have hr_lt : genREff n < 3 := by unfold genREff; omega
            have hq_ge : genT n ≤ 3 * genQExtra n := by rw [he] at hq; omega
            omega
        subst hL0
        rcases hc3 with hc' | hc' | hc' <;> (simp only [hh, show (j - genCsz n) % 3 = c from rfl, hc']; decide)

/-! ### 4. Back-Diagonal Grid Cancellation Lemmas -/

/-- For any `v43` pair `(s, u)` (`s < u`), block `(u, s)` is `-` block `(s, u)`. -/
theorem buildASMSRaw_grid_v43_antisym {n s u ri rj : Nat} (hn : 21 ≤ n) (hodd : n % 2 = 1)
    (hp_v43 : IsV43Pair (genWGrid n) s u) (hri : ri < 3) (hrj : rj < 3) :
    buildASMSRaw n (genH0 n + 3 * u + ri) (genH0 n + 3 * s + rj) =
      -buildASMSRaw n (genH0 n + 3 * s + ri) (genH0 n + 3 * u + rj) := by
  have ⟨hn_eq, _, ht3, hw5⟩ := gen_n_eq hn hodd
  have ⟨_, hh0_eq, _, he_eq⟩ := genSpec_ok hn hodd
  have hcsz : genCsz n = genH0 n + 6 := rfl
  rcases hp_v43 with ⟨hsu, huw, hne2, hne01⟩
  have hcsz_eq : (genSpec n).csz = genCsz n := by unfold CoreSpec.csz genCsz; rw [hh0_eq]
  have heval_pos :
      buildASMSRaw n (genH0 n + 3 * s + ri) (genH0 n + 3 * u + rj) =
      tagVal n (
        let v := v43Idx (genT n) s u
        if v < genT n then .lSlot (1 + (genT n - 1) / 2 + v) false ⟨0, by omega⟩ ⟨ri, hri⟩ ⟨rj, hrj⟩
        else if v < genT n + genQExtra n then .lSlot (1 + (genT n - 1) / 2 + genT n + (v - genT n)) false ⟨0, by omega⟩ ⟨ri, hri⟩ ⟨rj, hrj⟩
        else if v < genT n + genQExtra n + genE n then
          .coreSlot (genCsz n * genCsz n + (v - genT n - genQExtra n) * 9 + ri * 3 + rj)
        else
          let fv := v - (genT n + genQExtra n + genE n)
          .lSlot (1 + (genT n - 1) / 2 + genT n + genQExtra n + fv / 3) false (fin3Of fv) ⟨ri, hri⟩ ⟨rj, hrj⟩) := by
    unfold buildASMSRaw cellToTag; dsimp only
    have hc1 : ¬(genH0 n + 3 * s + ri < genCsz n ∧ genH0 n + 3 * u + rj < genCsz n ∧
                 ¬(genH0 n + 3 ≤ genH0 n + 3 * s + ri ∧ genH0 n + 3 ≤ genH0 n + 3 * u + rj)) := by omega
    have hc2 : genH0 n ≤ genH0 n + 3 * s + ri ∧ genH0 n ≤ genH0 n + 3 * u + rj := by omega
    rw [ite_eq_right_of_eq_false _ _ (eq_false hc1), ite_eq_left_of_eq_true _ _ (eq_true hc2)]
    have hs' : (genH0 n + 3 * s + ri - genH0 n) / 3 = s := by omega
    have hu' : (genH0 n + 3 * u + rj - genH0 n) / 3 = u := by omega
    have hri' : fin3Of (genH0 n + 3 * s + ri - genH0 n) = ⟨ri, hri⟩ := by apply Fin.ext; dsimp only [fin3Of]; omega
    have hrj' : fin3Of (genH0 n + 3 * u + rj - genH0 n) = ⟨rj, hrj⟩ := by apply Fin.ext; dsimp only [fin3Of]; omega
    rw [hs', hu', hri', hrj']
    have he1 : ¬(s = genWGrid n - 1 ∧ u = genWGrid n - 1) := by omega
    have he2 : ¬(s = genWGrid n - 3 ∧ u = genWGrid n - 1) := by omega
    have he3 : ¬(s = genWGrid n - 2 ∧ u = genWGrid n - 2) := by omega
    have he4 : ¬(s = genWGrid n - 1 ∧ u = genWGrid n - 3) := by omega
    have he5 : ¬(s = u) := by omega
    have he6 : ¬(u = s + 2) := by omega
    have he7 : ¬(s = u + 2) := by omega
    rw [ite_eq_right_of_eq_false _ _ (eq_false he1), ite_eq_right_of_eq_false _ _ (eq_false he2),
        ite_eq_right_of_eq_false _ _ (eq_false he3), ite_eq_right_of_eq_false _ _ (eq_false he4),
        ite_eq_right_of_eq_false _ _ (eq_false he5), ite_eq_right_of_eq_false _ _ (eq_false he6),
        ite_eq_right_of_eq_false _ _ (eq_false he7)]
    have hmin : min s u = s := by omega
    have hmax : max s u = u := by omega
    have hneg : ¬(u < s) := by omega
    simp only [hmin, hmax, decide_eq_false hneg, Bool.false_eq_true, ite_false]
  have heval_neg :
      buildASMSRaw n (genH0 n + 3 * u + ri) (genH0 n + 3 * s + rj) =
      tagVal n (
        let v := v43Idx (genT n) s u
        if v < genT n then .lSlot (1 + (genT n - 1) / 2 + v) true ⟨0, by omega⟩ ⟨ri, hri⟩ ⟨rj, hrj⟩
        else if v < genT n + genQExtra n then .lSlot (1 + (genT n - 1) / 2 + genT n + (v - genT n)) true ⟨0, by omega⟩ ⟨ri, hri⟩ ⟨rj, hrj⟩
        else if v < genT n + genQExtra n + genE n then
          .coreSlot (genCsz n * genCsz n + 9 * genE n + (v - genT n - genQExtra n) * 9 + ri * 3 + rj)
        else
          let fv := v - (genT n + genQExtra n + genE n)
          .lSlot (1 + (genT n - 1) / 2 + genT n + genQExtra n + fv / 3) true (fin3Of fv) ⟨ri, hri⟩ ⟨rj, hrj⟩) := by
    unfold buildASMSRaw cellToTag; dsimp only
    have hc1 : ¬(genH0 n + 3 * u + ri < genCsz n ∧ genH0 n + 3 * s + rj < genCsz n ∧
                 ¬(genH0 n + 3 ≤ genH0 n + 3 * u + ri ∧ genH0 n + 3 ≤ genH0 n + 3 * s + rj)) := by omega
    have hc2 : genH0 n ≤ genH0 n + 3 * u + ri ∧ genH0 n ≤ genH0 n + 3 * s + rj := by omega
    rw [ite_eq_right_of_eq_false _ _ (eq_false hc1), ite_eq_left_of_eq_true _ _ (eq_true hc2)]
    have hu' : (genH0 n + 3 * u + ri - genH0 n) / 3 = u := by omega
    have hs' : (genH0 n + 3 * s + rj - genH0 n) / 3 = s := by omega
    have hri' : fin3Of (genH0 n + 3 * u + ri - genH0 n) = ⟨ri, hri⟩ := by apply Fin.ext; dsimp only [fin3Of]; omega
    have hrj' : fin3Of (genH0 n + 3 * s + rj - genH0 n) = ⟨rj, hrj⟩ := by apply Fin.ext; dsimp only [fin3Of]; omega
    rw [hu', hs', hri', hrj']
    have he1 : ¬(u = genWGrid n - 1 ∧ s = genWGrid n - 1) := by omega
    have he2 : ¬(u = genWGrid n - 3 ∧ s = genWGrid n - 1) := by omega
    have he3 : ¬(u = genWGrid n - 2 ∧ s = genWGrid n - 2) := by omega
    have he4 : ¬(u = genWGrid n - 1 ∧ s = genWGrid n - 3) := by omega
    have he5 : ¬(u = s) := by omega
    have he6 : ¬(s = u + 2) := by omega
    have he7 : ¬(u = s + 2) := by omega
    rw [ite_eq_right_of_eq_false _ _ (eq_false he1), ite_eq_right_of_eq_false _ _ (eq_false he2),
        ite_eq_right_of_eq_false _ _ (eq_false he3), ite_eq_right_of_eq_false _ _ (eq_false he4),
        ite_eq_right_of_eq_false _ _ (eq_false he5), ite_eq_right_of_eq_false _ _ (eq_false he6),
        ite_eq_right_of_eq_false _ _ (eq_false he7)]
    have hmin : min u s = s := by omega
    have hmax : max u s = u := by omega
    simp only [hmin, hmax, decide_eq_true hsu, ite_true]
  rw [heval_pos, heval_neg]
  dsimp only
  generalize hv_def : v43Idx (genT n) s u = v
  by_cases hv1 : v < genT n
  · simp only [hv1, ite_true, tagVal, lSlotVal, Bool.false_eq_true, ite_false]
  · simp only [hv1, ite_false]
    by_cases hv2 : v < genT n + genQExtra n
    · simp only [hv2, ite_true, tagVal, lSlotVal, Bool.false_eq_true, ite_false]
    · simp only [hv2, ite_false]
      by_cases hv3 : v < genT n + genQExtra n + genE n
      · simp only [hv3, ite_true]
        let b := v - genT n - genQExtra n
        unfold tagVal CoreSpec.slotAff; dsimp only
        rw [hcsz_eq, he_eq]
        have ha1 : ¬(genCsz n * genCsz n + 9 * genE n + b * 9 + ri * 3 + rj < genCsz n * genCsz n) := by omega
        have ha2 : ¬(genCsz n * genCsz n + 9 * genE n + b * 9 + ri * 3 + rj < genCsz n * genCsz n + 9 * genE n) := by omega
        have ha3 : genCsz n * genCsz n + 9 * genE n + b * 9 + ri * 3 + rj < genCsz n * genCsz n + 18 * genE n := by omega
        have hb1 : ¬(genCsz n * genCsz n + b * 9 + ri * 3 + rj < genCsz n * genCsz n) := by omega
        have hb2 : genCsz n * genCsz n + b * 9 + ri * 3 + rj < genCsz n * genCsz n + 9 * genE n := by omega
        rw [ite_eq_right_of_eq_false _ _ (eq_false ha1), ite_eq_right_of_eq_false _ _ (eq_false ha2),
            ite_eq_left_of_eq_true _ _ (eq_true ha3),
            ite_eq_right_of_eq_false _ _ (eq_false hb1), ite_eq_left_of_eq_true _ _ (eq_true hb2), affEval_neg]
        congr 3; omega
      · simp only [hv3, ite_false, tagVal, lSlotVal, Bool.false_eq_true, ite_true, ite_false]

set_option maxHeartbeats 400000 in
/-- For any diagonal triple `1 ≤ h ≤ w - 3` and any slice `c < 5`, the sum of entries with `ri + rj = c`
across blocks `(h-1, h+1), (h, h), (h+1, h-1)` is 0. -/
theorem buildASMSRaw_grid_diag_slice {n h c : Nat} (hn : 21 ≤ n) (hodd : n % 2 = 1)
    (hh1 : 1 ≤ h) (hh2 : h ≤ genWGrid n - 3) (hc : c < 5) :
    finSum 3 (fun ri =>
      if ri.val ≤ c ∧ c - ri.val < 3 then
        buildASMSRaw n (genH0 n + 3 * (h - 1) + ri.val) (genH0 n + 3 * (h + 1) + (c - ri.val)) +
        buildASMSRaw n (genH0 n + 3 * h + ri.val) (genH0 n + 3 * h + (c - ri.val)) +
        buildASMSRaw n (genH0 n + 3 * (h + 1) + ri.val) (genH0 n + 3 * (h - 1) + (c - ri.val))
      else 0) = 0 := by
  have ⟨hn_eq, _, ht3, hw5⟩ := gen_n_eq hn hodd
  have hcsz : genCsz n = genH0 n + 6 := rfl
  let idx := 1 + (h - 1) / 2
  let tr := tripleAt (genM n) idx
  let sgn := decide ((h - 1) % 2 = 1)
  have hsum := tripleAt_sum_zero (genM n) idx
  have hev1 : ∀ (ri rj : Fin 3),
      buildASMSRaw n (genH0 n + 3 * (h - 1) + ri.val) (genH0 n + 3 * (h + 1) + rj.val) =
        if sgn then -makeM1 tr ri rj else makeM1 tr ri rj := by
    intro ri rj
    unfold buildASMSRaw cellToTag; dsimp only
    have hc1 : ¬(genH0 n + 3 * (h - 1) + ri.val < genCsz n ∧ genH0 n + 3 * (h + 1) + rj.val < genCsz n ∧
                 ¬(genH0 n + 3 ≤ genH0 n + 3 * (h - 1) + ri.val ∧ genH0 n + 3 ≤ genH0 n + 3 * (h + 1) + rj.val)) := by omega
    have hc2 : genH0 n ≤ genH0 n + 3 * (h - 1) + ri.val ∧ genH0 n ≤ genH0 n + 3 * (h + 1) + rj.val := by omega
    rw [ite_eq_right_of_eq_false _ _ (eq_false hc1), ite_eq_left_of_eq_true _ _ (eq_true hc2)]
    have hs' : (genH0 n + 3 * (h - 1) + ri.val - genH0 n) / 3 = h - 1 := by omega
    have hu' : (genH0 n + 3 * (h + 1) + rj.val - genH0 n) / 3 = h + 1 := by omega
    have hri' : fin3Of (genH0 n + 3 * (h - 1) + ri.val - genH0 n) = ri := by apply Fin.ext; dsimp only [fin3Of]; omega
    have hrj' : fin3Of (genH0 n + 3 * (h + 1) + rj.val - genH0 n) = rj := by apply Fin.ext; dsimp only [fin3Of]; omega
    rw [hs', hu', hri', hrj']
    have he1 : ¬(h - 1 = genWGrid n - 1 ∧ h + 1 = genWGrid n - 1) := by omega
    have he2 : ¬(h - 1 = genWGrid n - 3 ∧ h + 1 = genWGrid n - 1) := by omega
    have he3 : ¬(h - 1 = genWGrid n - 2 ∧ h + 1 = genWGrid n - 2) := by omega
    have he4 : ¬(h - 1 = genWGrid n - 1 ∧ h + 1 = genWGrid n - 3) := by omega
    have he5 : ¬(h - 1 = h + 1) := by omega
    have he6 : h + 1 = h - 1 + 2 := by omega
    rw [ite_eq_right_of_eq_false _ _ (eq_false he1), ite_eq_right_of_eq_false _ _ (eq_false he2),
        ite_eq_right_of_eq_false _ _ (eq_false he3), ite_eq_right_of_eq_false _ _ (eq_false he4),
        ite_eq_right_of_eq_false _ _ (eq_false he5), ite_eq_left_of_eq_true _ _ (eq_true he6)]
    rfl
  have hev2 : ∀ (ri rj : Fin 3),
      buildASMSRaw n (genH0 n + 3 * h + ri.val) (genH0 n + 3 * h + rj.val) =
        if sgn then -makeM2 tr ri rj else makeM2 tr ri rj := by
    intro ri rj
    unfold buildASMSRaw cellToTag; dsimp only
    have hc1 : ¬(genH0 n + 3 * h + ri.val < genCsz n ∧ genH0 n + 3 * h + rj.val < genCsz n ∧
                 ¬(genH0 n + 3 ≤ genH0 n + 3 * h + ri.val ∧ genH0 n + 3 ≤ genH0 n + 3 * h + rj.val)) := by omega
    have hc2 : genH0 n ≤ genH0 n + 3 * h + ri.val ∧ genH0 n ≤ genH0 n + 3 * h + rj.val := by omega
    rw [ite_eq_right_of_eq_false _ _ (eq_false hc1), ite_eq_left_of_eq_true _ _ (eq_true hc2)]
    have hs' : (genH0 n + 3 * h + ri.val - genH0 n) / 3 = h := by omega
    have hu' : (genH0 n + 3 * h + rj.val - genH0 n) / 3 = h := by omega
    have hri' : fin3Of (genH0 n + 3 * h + ri.val - genH0 n) = ri := by apply Fin.ext; dsimp only [fin3Of]; omega
    have hrj' : fin3Of (genH0 n + 3 * h + rj.val - genH0 n) = rj := by apply Fin.ext; dsimp only [fin3Of]; omega
    rw [hs', hu', hri', hrj']
    have he1 : ¬(h = genWGrid n - 1 ∧ h = genWGrid n - 1) := by omega
    have he2 : ¬(h = genWGrid n - 3 ∧ h = genWGrid n - 1) := by omega
    have he3 : ¬(h = genWGrid n - 2 ∧ h = genWGrid n - 2) := by omega
    have he4 : ¬(h = genWGrid n - 1 ∧ h = genWGrid n - 3) := by omega
    rw [ite_eq_right_of_eq_false _ _ (eq_false he1), ite_eq_right_of_eq_false _ _ (eq_false he2),
        ite_eq_right_of_eq_false _ _ (eq_false he3), ite_eq_right_of_eq_false _ _ (eq_false he4),
        ite_eq_left_of_eq_true _ _ (eq_true rfl)]
    rfl
  have hev3 : ∀ (ri rj : Fin 3),
      buildASMSRaw n (genH0 n + 3 * (h + 1) + ri.val) (genH0 n + 3 * (h - 1) + rj.val) =
        if sgn then -makeM3 tr ri rj else makeM3 tr ri rj := by
    intro ri rj
    unfold buildASMSRaw cellToTag; dsimp only
    have hc1 : ¬(genH0 n + 3 * (h + 1) + ri.val < genCsz n ∧ genH0 n + 3 * (h - 1) + rj.val < genCsz n ∧
                 ¬(genH0 n + 3 ≤ genH0 n + 3 * (h + 1) + ri.val ∧ genH0 n + 3 ≤ genH0 n + 3 * (h - 1) + rj.val)) := by omega
    have hc2 : genH0 n ≤ genH0 n + 3 * (h + 1) + ri.val ∧ genH0 n ≤ genH0 n + 3 * (h - 1) + rj.val := by omega
    rw [ite_eq_right_of_eq_false _ _ (eq_false hc1), ite_eq_left_of_eq_true _ _ (eq_true hc2)]
    have hs' : (genH0 n + 3 * (h + 1) + ri.val - genH0 n) / 3 = h + 1 := by omega
    have hu' : (genH0 n + 3 * (h - 1) + rj.val - genH0 n) / 3 = h - 1 := by omega
    have hri' : fin3Of (genH0 n + 3 * (h + 1) + ri.val - genH0 n) = ri := by apply Fin.ext; dsimp only [fin3Of]; omega
    have hrj' : fin3Of (genH0 n + 3 * (h - 1) + rj.val - genH0 n) = rj := by apply Fin.ext; dsimp only [fin3Of]; omega
    rw [hs', hu', hri', hrj']
    have he1 : ¬(h + 1 = genWGrid n - 1 ∧ h - 1 = genWGrid n - 1) := by omega
    have he2 : ¬(h + 1 = genWGrid n - 3 ∧ h - 1 = genWGrid n - 1) := by omega
    have he3 : ¬(h + 1 = genWGrid n - 2 ∧ h - 1 = genWGrid n - 2) := by omega
    have he4 : ¬(h + 1 = genWGrid n - 1 ∧ h - 1 = genWGrid n - 3) := by omega
    have he5 : ¬(h + 1 = h - 1) := by omega
    have he6 : ¬(h - 1 = h + 1 + 2) := by omega
    have he7 : h + 1 = h - 1 + 2 := by omega
    rw [ite_eq_right_of_eq_false _ _ (eq_false he1), ite_eq_right_of_eq_false _ _ (eq_false he2),
        ite_eq_right_of_eq_false _ _ (eq_false he3), ite_eq_right_of_eq_false _ _ (eq_false he4),
        ite_eq_right_of_eq_false _ _ (eq_false he5), ite_eq_right_of_eq_false _ _ (eq_false he6),
        ite_eq_left_of_eq_true _ _ (eq_true he7)]
    rfl
  have hfin3 : ∀ g : Fin 3 → Int, finSum 3 g = g ⟨0, by omega⟩ + g ⟨1, by omega⟩ + g ⟨2, by omega⟩ := fun g => by
    simp only [finSum, Int.zero_add]
  rw [hfin3]
  have hc5 : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 := by omega
  rcases hc5 with rfl | rfl | rfl | rfl | rfl
  · dsimp only
    simp only [show (0 : Nat) ≤ 0 ∧ 0 - 0 < 3 by omega, show ¬((1 : Nat) ≤ 0 ∧ 0 - 1 < 3) by omega, show ¬((2 : Nat) ≤ 0 ∧ 0 - 2 < 3) by omega,
               Nat.sub_zero, and_self, ite_true, ite_false]
    rw [hev1 ⟨0, by omega⟩ ⟨0, by omega⟩, hev2 ⟨0, by omega⟩ ⟨0, by omega⟩, hev3 ⟨0, by omega⟩ ⟨0, by omega⟩]
    have hbd := makeM_bd0 tr hsum; cases sgn <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> omega
  · dsimp only
    simp only [show (0 : Nat) ≤ 1 ∧ 1 - 0 < 3 by omega, show (1 : Nat) ≤ 1 ∧ 1 - 1 < 3 by omega, show ¬((2 : Nat) ≤ 1 ∧ 1 - 2 < 3) by omega,
               Nat.sub_zero, Nat.sub_self, and_self, ite_true, ite_false]
    rw [hev1 ⟨0, by omega⟩ ⟨1, by omega⟩, hev1 ⟨1, by omega⟩ ⟨0, by omega⟩,
        hev2 ⟨0, by omega⟩ ⟨1, by omega⟩, hev2 ⟨1, by omega⟩ ⟨0, by omega⟩,
        hev3 ⟨0, by omega⟩ ⟨1, by omega⟩, hev3 ⟨1, by omega⟩ ⟨0, by omega⟩]
    have hbd := makeM_bd1 tr hsum; cases sgn <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> omega
  · dsimp only
    simp only [show (0 : Nat) ≤ 2 ∧ 2 - 0 < 3 by omega, show (1 : Nat) ≤ 2 ∧ 2 - 1 < 3 by omega, show (2 : Nat) ≤ 2 ∧ 2 - 2 < 3 by omega,
               Nat.sub_zero, Nat.sub_self, show (2 : Nat) - 1 = 1 from rfl, and_self, ite_true, ite_false]
    rw [hev1 ⟨0, by omega⟩ ⟨2, by omega⟩, hev1 ⟨1, by omega⟩ ⟨1, by omega⟩, hev1 ⟨2, by omega⟩ ⟨0, by omega⟩,
        hev2 ⟨0, by omega⟩ ⟨2, by omega⟩, hev2 ⟨1, by omega⟩ ⟨1, by omega⟩, hev2 ⟨2, by omega⟩ ⟨0, by omega⟩,
        hev3 ⟨0, by omega⟩ ⟨2, by omega⟩, hev3 ⟨1, by omega⟩ ⟨1, by omega⟩, hev3 ⟨2, by omega⟩ ⟨0, by omega⟩]
    have hbd := makeM_antidiag_sum tr hsum; rw [hfin3, hfin3, hfin3] at hbd
    dsimp only at hbd; simp only [Nat.sub_zero, Nat.sub_self, show (2 : Nat) - 1 = 1 from rfl] at hbd
    cases sgn <;> simp only [Bool.false_eq_true, ite_true, ite_false] at * <;> omega
  · dsimp only
    simp only [show ¬((0 : Nat) ≤ 3 ∧ 3 - 0 < 3) by omega, show (1 : Nat) ≤ 3 ∧ 3 - 1 < 3 by omega, show (2 : Nat) ≤ 3 ∧ 3 - 2 < 3 by omega,
               show (3 : Nat) - 1 = 2 from rfl, show (3 : Nat) - 2 = 1 from rfl, and_self, ite_true, ite_false]
    rw [hev1 ⟨1, by omega⟩ ⟨2, by omega⟩, hev1 ⟨2, by omega⟩ ⟨1, by omega⟩,
        hev2 ⟨1, by omega⟩ ⟨2, by omega⟩, hev2 ⟨2, by omega⟩ ⟨1, by omega⟩,
        hev3 ⟨1, by omega⟩ ⟨2, by omega⟩, hev3 ⟨2, by omega⟩ ⟨1, by omega⟩]
    have hbd := makeM_bd3 tr hsum; cases sgn <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> omega
  · dsimp only
    simp only [show ¬((0 : Nat) ≤ 4 ∧ 4 - 0 < 3) by omega, show ¬((1 : Nat) ≤ 4 ∧ 4 - 1 < 3) by omega, show (2 : Nat) ≤ 4 ∧ 4 - 2 < 3 by omega,
               show (4 : Nat) - 2 = 2 from rfl, and_self, ite_true, ite_false]
    rw [hev1 ⟨2, by omega⟩ ⟨2, by omega⟩, hev2 ⟨2, by omega⟩ ⟨2, by omega⟩, hev3 ⟨2, by omega⟩ ⟨2, by omega⟩]
    have hbd := makeM_bd4 tr hsum; cases sgn <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> omega

/-- Sum of back-diagonal slice `ri + rj = c` over all `3 × 3` grid blocks `(s, v)` with `s + v = K`,
excluding the three core blocks `(0,0), (0,1), (1,0)`. -/
theorem buildASMSRaw_grid_bd_sum {n u K c : Nat} (hn : 21 ≤ n) (hodd : n % 2 = 1)
    (hu : 2 ≤ u) (huw : u ≤ genWGrid n) (hKu : K ≤ u - 1) (hc : c < 5) :
    finSum u (fun s =>
      if s.val ≤ K ∧ K - s.val < u ∧ ¬(s.val < 2 ∧ K - s.val < 2 ∧ ¬(s.val = 1 ∧ K - s.val = 1)) then
        finSum 3 (fun ri =>
          if ri.val ≤ c ∧ c - ri.val < 3 then
            buildASMSRaw n (genH0 n + 3 * s.val + ri.val) (genH0 n + 3 * (K - s.val) + (c - ri.val))
          else 0)
      else 0) = 0 := by
  have ⟨hn_eq, _, ht3, hw5⟩ := gen_n_eq hn hodd
  let F (s v : Nat) : Int :=
    finSum 3 (fun ri =>
      if ri.val ≤ c ∧ c - ri.val < 3 then
        buildASMSRaw n (genH0 n + 3 * s + ri.val) (genH0 n + 3 * v + (c - ri.val))
      else 0)
  -- For any v43 pair s < v: F s v + F v s = 0!
  have hv43_cancel : ∀ s v, IsV43Pair (genWGrid n) s v → F s v + F v s = 0 := by
    intro s v hp_v43
    dsimp only [F]
    have hrev : finSum 3 (fun ri =>
        if ri.val ≤ c ∧ c - ri.val < 3 then
          buildASMSRaw n (genH0 n + 3 * v + ri.val) (genH0 n + 3 * s + (c - ri.val))
        else 0) =
      finSum 3 (fun ri =>
        if ri.val ≤ c ∧ c - ri.val < 3 then
          -buildASMSRaw n (genH0 n + 3 * s + ri.val) (genH0 n + 3 * v + (c - ri.val))
        else 0) := by
      have h1 : ∀ ri : Fin 3,
          (if ri.val ≤ c ∧ c - ri.val < 3 then
            buildASMSRaw n (genH0 n + 3 * v + ri.val) (genH0 n + 3 * s + (c - ri.val))
          else 0) =
          (if ri.val ≤ c ∧ c - ri.val < 3 then
            -buildASMSRaw n (genH0 n + 3 * s + ri.val) (genH0 n + 3 * v + (c - ri.val))
          else 0) := by
        intro ri
        by_cases hri : ri.val ≤ c ∧ c - ri.val < 3
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hri), ite_eq_left_of_eq_true _ _ (eq_true hri)]
          exact buildASMSRaw_grid_v43_antisym hn hodd hp_v43 ri.isLt hri.2
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hri), ite_eq_right_of_eq_false _ _ (eq_false hri)]
      exact finSum_congr h1
    rw [hrev, ← finSum_add_fn]
    apply finSum_zero_fn; intro ri
    by_cases hri : ri.val ≤ c ∧ c - ri.val < 3
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hri), ite_eq_left_of_eq_true _ _ (eq_true hri)]; omega
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hri), ite_eq_right_of_eq_false _ _ (eq_false hri)]; omega
  -- If K < 2, all (s, K - s) are in {(0,0), (0,1), (1,0)}, so every term is 0!
  by_cases hK2 : K < 2
  · apply finSum_zero_fn; intro s
    have hfalse : ¬(s.val ≤ K ∧ K - s.val < u ∧ ¬(s.val < 2 ∧ K - s.val < 2 ∧ ¬(s.val = 1 ∧ K - s.val = 1))) := by omega
    rw [ite_eq_right_of_eq_false _ _ (eq_false hfalse)]
  -- For K ≥ 2: split sum over s ∈ [0..u-1] into s ≤ K (count K + 1) + rest (all 0)!
  · have hK1 : K + 1 ≤ u := by omega
    have hsplit : finSum u (fun s =>
        if s.val ≤ K ∧ K - s.val < u ∧ ¬(s.val < 2 ∧ K - s.val < 2 ∧ ¬(s.val = 1 ∧ K - s.val = 1)) then
          F s.val (K - s.val)
        else 0) =
      finSum (K + 1) (fun s => F s.val (K - s.val)) := by
      have hu_eq : u = (K + 1) + (u - (K + 1)) := by omega
      have h1 : finSum u (fun s =>
          if s.val ≤ K ∧ K - s.val < u ∧ ¬(s.val < 2 ∧ K - s.val < 2 ∧ ¬(s.val = 1 ∧ K - s.val = 1)) then
            F s.val (K - s.val)
          else 0) =
        finSum ((K + 1) + (u - (K + 1))) (fun s =>
          if s.val ≤ K ∧ K - s.val < u ∧ ¬(s.val < 2 ∧ K - s.val < 2 ∧ ¬(s.val = 1 ∧ K - s.val = 1)) then
            F s.val (K - s.val)
          else 0) := by
        exact finSum_cast hu_eq _ _ (fun _ => rfl)
      rw [h1, finSum_split (K + 1) (u - (K + 1))]
      have htail : finSum (u - (K + 1)) (fun j =>
          if K + 1 + j.val ≤ K ∧ K - (K + 1 + j.val) < u ∧ ¬(K + 1 + j.val < 2 ∧ K - (K + 1 + j.val) < 2 ∧ ¬(K + 1 + j.val = 1 ∧ K - (K + 1 + j.val) = 1)) then
            F (K + 1 + j.val) (K - (K + 1 + j.val))
          else 0) = 0 := by
        apply finSum_zero_fn; intro j
        have hf : ¬(K + 1 + j.val ≤ K ∧ K - (K + 1 + j.val) < u ∧ ¬(K + 1 + j.val < 2 ∧ K - (K + 1 + j.val) < 2 ∧ ¬(K + 1 + j.val = 1 ∧ K - (K + 1 + j.val) = 1))) := by omega
        rw [ite_eq_right_of_eq_false _ _ (eq_false hf)]
      rw [htail, Int.add_zero]
      apply finSum_congr; intro s
      have ht : s.val ≤ K ∧ K - s.val < u ∧ ¬(s.val < 2 ∧ K - s.val < 2 ∧ ¬(s.val = 1 ∧ K - s.val = 1)) := by omega
      rw [ite_eq_left_of_eq_true _ _ (eq_true ht)]
    change finSum u (fun s =>
      if s.val ≤ K ∧ K - s.val < u ∧ ¬(s.val < 2 ∧ K - s.val < 2 ∧ ¬(s.val = 1 ∧ K - s.val = 1)) then
        F s.val (K - s.val)
      else 0) = 0
    rw [hsplit]
    -- Now prove finSum (K + 1) (fun s => F s (K - s)) = 0 by pairing s with K - s!
    by_cases hKpar : K % 2 = 1
    · -- K = 2*p + 1 (odd): pair s ∈ [0..p] with K - s ∈ [p+1..K], EVERY pair is a v43 pair!
      let p := K / 2
      have hK_eq : K + 1 = (p + 1) + (p + 1) := by omega
      have h1 : finSum (K + 1) (fun s => F s.val (K - s.val)) =
          finSum ((p + 1) + (p + 1)) (fun s => F s.val (K - s.val)) := finSum_cast hK_eq _ _ (fun _ => rfl)
      rw [h1, finSum_split (p + 1) (p + 1)]
      have hrev : finSum (p + 1) (fun j => F (p + 1 + j.val) (K - (p + 1 + j.val))) =
          finSum (p + 1) (fun s => F (K - s.val) s.val) := by
        rw [← finSum_rev (p + 1) (fun j => F (p + 1 + j.val) (K - (p + 1 + j.val)))]
        apply finSum_congr; intro s; dsimp only
        have ha : p + 1 + (p + 1 - 1 - s.val) = K - s.val := by omega
        have hb : K - (p + 1 + (p + 1 - 1 - s.val)) = s.val := by omega
        rw [hb, ha]
      rw [hrev, ← finSum_add_fn]
      apply finSum_zero_fn; intro s
      exact hv43_cancel s.val (K - s.val) ⟨by omega, by omega, by omega, by omega⟩
    · -- K = 2*h (even, h ≥ 1, h ≤ (w-1)/2 ≤ w-3):
      -- Pair s ∈ [0..h-2] with K - s (all v43 pairs), plus diagonal triple (h-1, h+1), (h, h), (h+1, h-1)!
      let h := K / 2
      have hh1 : 1 ≤ h := by omega
      have hh2 : h ≤ genWGrid n - 3 := by omega
      have hK_eq : K + 1 = ((h - 1) + 3) + (h - 1) := by omega
      have h1 : finSum (K + 1) (fun s => F s.val (K - s.val)) =
          finSum (((h - 1) + 3) + (h - 1)) (fun s => F s.val (K - s.val)) := finSum_cast hK_eq _ _ (fun _ => rfl)
      rw [h1, finSum_split ((h - 1) + 3) (h - 1), finSum_split (h - 1) 3]
      have hmid : finSum 3 (fun j => F (h - 1 + j.val) (K - (h - 1 + j.val))) = 0 := by
        have hdiag := buildASMSRaw_grid_diag_slice hn hodd hh1 hh2 hc
        simp only [finSum, Int.zero_add]
        have h0 : F (h - 1 + 0) (K - (h - 1 + 0)) = F (h - 1) (h + 1) := by congr 1 <;> omega
        have h1' : F (h - 1 + 1) (K - (h - 1 + 1)) = F h h := by congr 1 <;> omega
        have h2' : F (h - 1 + 2) (K - (h - 1 + 2)) = F (h + 1) (h - 1) := by congr 1 <;> omega
        rw [h0, h1', h2']
        dsimp only [F]
        rw [← finSum_add_fn, ← finSum_add_fn]
        have hcongr : finSum 3 (fun ri =>
            ((if ri.val ≤ c ∧ c - ri.val < 3 then buildASMSRaw n (genH0 n + 3 * (h - 1) + ri.val) (genH0 n + 3 * (h + 1) + (c - ri.val)) else 0) +
             (if ri.val ≤ c ∧ c - ri.val < 3 then buildASMSRaw n (genH0 n + 3 * h + ri.val) (genH0 n + 3 * h + (c - ri.val)) else 0)) +
            (if ri.val ≤ c ∧ c - ri.val < 3 then buildASMSRaw n (genH0 n + 3 * (h + 1) + ri.val) (genH0 n + 3 * (h - 1) + (c - ri.val)) else 0)) =
          finSum 3 (fun ri =>
            if ri.val ≤ c ∧ c - ri.val < 3 then
              buildASMSRaw n (genH0 n + 3 * (h - 1) + ri.val) (genH0 n + 3 * (h + 1) + (c - ri.val)) +
              buildASMSRaw n (genH0 n + 3 * h + ri.val) (genH0 n + 3 * h + (c - ri.val)) +
              buildASMSRaw n (genH0 n + 3 * (h + 1) + ri.val) (genH0 n + 3 * (h - 1) + (c - ri.val))
            else 0) := by
          apply finSum_congr; intro ri
          by_cases hri : ri.val ≤ c ∧ c - ri.val < 3 <;> simp [hri]
        rw [hcongr] at *
        omega
      rw [hmid, Int.add_zero]
      have hrev : finSum (h - 1) (fun j => F (h - 1 + 3 + j.val) (K - (h - 1 + 3 + j.val))) =
          finSum (h - 1) (fun s => F (K - s.val) s.val) := by
        rw [← finSum_rev (h - 1) (fun j => F (h - 1 + 3 + j.val) (K - (h - 1 + 3 + j.val)))]
        apply finSum_congr; intro s; dsimp only
        have ha : h - 1 + 3 + (h - 1 - 1 - s.val) = K - s.val := by omega
        have hb : K - (h - 1 + 3 + (h - 1 - 1 - s.val)) = s.val := by omega
        rw [hb, ha]
      rw [hrev, ← finSum_add_fn]
      apply finSum_zero_fn; intro s
      exact hv43_cancel s.val (K - s.val) ⟨by omega, by omega, by omega, by omega⟩

/-! ### 5. Universal Strip Back-Diagonal Sum Lemma -/

private theorem strip_bd_pair {n r0 u S L : Nat} (hn : 21 ≤ n) (hodd : n % 2 = 1)
    (hr0_even : r0 % 2 = 0) (hr0_le : r0 ≤ genH0 n) (hu : 2 ≤ u) (huw : u ≤ genWGrid n)
    (hS_def : S = r0 + genH0 n + 3 * u - 1)
    (hS_ge : 2 * genH0 n + 1 ≤ S)
    (hL1 : r0 / 2 ≤ L) (hL2 : L < genH0 n / 2) :
    (if genCsz n ≤ S - 2 * L then buildASMSRaw n (2 * L) (S - 2 * L) + buildASMSRaw n (S - 2 * L) (2 * L) else 0) +
    (if genCsz n ≤ S - (2 * L + 1) then buildASMSRaw n (2 * L + 1) (S - (2 * L + 1)) + buildASMSRaw n (S - (2 * L + 1)) (2 * L + 1) else 0) =
    (if genCsz n ≤ S - 2 * L then stripSig (genH0 n) L ((S - 2 * L - genCsz n) % 3) else 0) -
    (if genCsz n ≤ S - (2 * L + 1) then stripSig (genH0 n) L ((S - (2 * L + 1) - genCsz n) % 3) else 0) := by
  have ⟨hn_eq, _, _, _⟩ := gen_n_eq hn hodd
  have hcas := genH0_cases hodd
  have hcsz : genCsz n = genH0 n + 6 := rfl
  have h1 : (if genCsz n ≤ S - 2 * L then buildASMSRaw n (2 * L) (S - 2 * L) + buildASMSRaw n (S - 2 * L) (2 * L) else 0) =
      (if genCsz n ≤ S - 2 * L then stripSig (genH0 n) L ((S - 2 * L - genCsz n) % 3) else 0) := by
    by_cases h : genCsz n ≤ S - 2 * L
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true h)]
      exact buildASMSRaw_stripPQ_sum hn hodd hL2 h (by omega)
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h), ite_eq_right_of_eq_false _ _ (eq_false h)]
  have h2 : (if genCsz n ≤ S - (2 * L + 1) then buildASMSRaw n (2 * L + 1) (S - (2 * L + 1)) + buildASMSRaw n (S - (2 * L + 1)) (2 * L + 1) else 0) =
      -(if genCsz n ≤ S - (2 * L + 1) then stripSig (genH0 n) L ((S - (2 * L + 1) - genCsz n) % 3) else 0) := by
    by_cases h : genCsz n ≤ S - (2 * L + 1)
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true h)]
      rw [buildASMSRaw_stripP_antisym hn hodd hL2 h (by omega),
          buildASMSRaw_stripQ_antisym hn hodd hL2 h (by omega)]
      have hsum := buildASMSRaw_stripPQ_sum hn hodd hL2 h (by omega)
      omega
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h), ite_eq_right_of_eq_false _ _ (eq_false h)]; omega
  rw [h1, h2]; omega

private theorem strip_bd_h6 {n r0 u S : Nat} (hn : 21 ≤ n) (hodd : n % 2 = 1)
    (hr0_even : r0 % 2 = 0) (hr0_le : r0 ≤ genH0 n) (hu : 2 ≤ u) (huw : u ≤ genWGrid n)
    (hS_def : S = r0 + genH0 n + 3 * u - 1)
    (hS_ge : 2 * genH0 n + 1 ≤ S)
    (hS_ne : S ≠ 2 * genH0 n + 2)
    (hh : genH0 n = 6) :
    finSum (genH0 n - r0) (fun di =>
      if genCsz n ≤ S - (r0 + di.val) then buildASMSRaw n (r0 + di.val) (S - (r0 + di.val)) + buildASMSRaw n (S - (r0 + di.val)) (r0 + di.val) else 0) =
    if S = 2 * genH0 n + 4 then 3 else 0 := by
  have hcsz : genCsz n = genH0 n + 6 := rfl
  have hpair := fun L h1 h2 => strip_bd_pair (L := L) hn hodd hr0_even hr0_le hu huw hS_def hS_ge h1 h2
  have hr0 : r0 = 0 ∨ r0 = 2 ∨ r0 = 4 ∨ r0 = 6 := by omega
  rcases hr0 with rfl | rfl | rfl | rfl
  · have hlen : genH0 n - 0 = 6 := by omega
    have h1 : finSum (genH0 n - 0) (fun di => if genCsz n ≤ S - (0 + di.val) then buildASMSRaw n (0 + di.val) (S - (0 + di.val)) + buildASMSRaw n (S - (0 + di.val)) (0 + di.val) else 0) =
        finSum 6 (fun di => if genCsz n ≤ S - di.val then buildASMSRaw n di.val (S - di.val) + buildASMSRaw n (S - di.val) di.val else 0) := by
      exact finSum_cast hlen _ _ (fun di => by simp)
    rw [h1]; simp only [finSum]
    have p0 := hpair 0 (by omega) (by omega); have p1 := hpair 1 (by omega) (by omega); have p2 := hpair 2 (by omega) (by omega)
    have htot : (0 + (if genCsz n ≤ S - 0 then buildASMSRaw n 0 (S - 0) + buildASMSRaw n (S - 0) 0 else 0) +
        (if genCsz n ≤ S - 1 then buildASMSRaw n 1 (S - 1) + buildASMSRaw n (S - 1) 1 else 0) +
        (if genCsz n ≤ S - 2 then buildASMSRaw n 2 (S - 2) + buildASMSRaw n (S - 2) 2 else 0) +
        (if genCsz n ≤ S - 3 then buildASMSRaw n 3 (S - 3) + buildASMSRaw n (S - 3) 3 else 0) +
        (if genCsz n ≤ S - 4 then buildASMSRaw n 4 (S - 4) + buildASMSRaw n (S - 4) 4 else 0) +
        (if genCsz n ≤ S - 5 then buildASMSRaw n 5 (S - 5) + buildASMSRaw n (S - 5) 5 else 0)) =
        ((if genCsz n ≤ S - 0 then stripSig 6 0 ((S - 0 - 12) % 3) else 0) -
         (if genCsz n ≤ S - 1 then stripSig 6 0 ((S - 1 - 12) % 3) else 0)) +
        ((if genCsz n ≤ S - 2 then stripSig 6 1 ((S - 2 - 12) % 3) else 0) -
         (if genCsz n ≤ S - 3 then stripSig 6 1 ((S - 3 - 12) % 3) else 0)) +
        ((if genCsz n ≤ S - 4 then stripSig 6 2 ((S - 4 - 12) % 3) else 0) -
         (if genCsz n ≤ S - 5 then stripSig 6 2 ((S - 5 - 12) % 3) else 0)) := by
      rw [hh] at p0 p1 p2; rw [show genCsz n = 12 by omega] at p0 p1 p2 ⊢; simp only [show 2 * 0 = 0 from rfl, show 2 * 0 + 1 = 1 from rfl, show 2 * 1 = 2 from rfl, show 2 * 1 + 1 = 3 from rfl, show 2 * 2 = 4 from rfl, show 2 * 2 + 1 = 5 from rfl, show 2 * 3 = 6 from rfl, show 2 * 3 + 1 = 7 from rfl, show 2 * 4 = 8 from rfl, show 2 * 4 + 1 = 9 from rfl] at p0 p1 p2; omega
    rw [htot]; rw [hh, show genCsz n = 12 by omega]
    clear hpair htot h1 p0 p1 p2
    have hS17 : 17 ≤ S ∨ S = 16 ∨ S = 15 ∨ S = 13 := by omega
    rcases hS17 with hge | h16 | h15 | h13
    · have hmod : S % 3 = 0 ∨ S % 3 = 1 ∨ S % 3 = 2 := by omega
      rcases hmod with hm | hm | hm
      · simp only [show 12 ≤ S - 0 by omega, show 12 ≤ S - 1 by omega, show 12 ≤ S - 2 by omega,
                   show 12 ≤ S - 3 by omega, show 12 ≤ S - 4 by omega, show 12 ≤ S - 5 by omega,
                   show ¬(S = 16) by omega, ite_true, ite_false,
                   show (S - 0 - 12) % 3 = 0 by omega, show (S - 1 - 12) % 3 = 2 by omega,
                   show (S - 2 - 12) % 3 = 1 by omega, show (S - 3 - 12) % 3 = 0 by omega,
                   show (S - 4 - 12) % 3 = 2 by omega, show (S - 5 - 12) % 3 = 1 by omega, stripSig]; decide
      · simp only [show 12 ≤ S - 0 by omega, show 12 ≤ S - 1 by omega, show 12 ≤ S - 2 by omega,
                   show 12 ≤ S - 3 by omega, show 12 ≤ S - 4 by omega, show 12 ≤ S - 5 by omega,
                   show ¬(S = 16) by omega, ite_true, ite_false,
                   show (S - 0 - 12) % 3 = 1 by omega, show (S - 1 - 12) % 3 = 0 by omega,
                   show (S - 2 - 12) % 3 = 2 by omega, show (S - 3 - 12) % 3 = 1 by omega,
                   show (S - 4 - 12) % 3 = 0 by omega, show (S - 5 - 12) % 3 = 2 by omega, stripSig]; decide
      · simp only [show 12 ≤ S - 0 by omega, show 12 ≤ S - 1 by omega, show 12 ≤ S - 2 by omega,
                   show 12 ≤ S - 3 by omega, show 12 ≤ S - 4 by omega, show 12 ≤ S - 5 by omega,
                   show ¬(S = 16) by omega, ite_true, ite_false,
                   show (S - 0 - 12) % 3 = 2 by omega, show (S - 1 - 12) % 3 = 1 by omega,
                   show (S - 2 - 12) % 3 = 0 by omega, show (S - 3 - 12) % 3 = 2 by omega,
                   show (S - 4 - 12) % 3 = 1 by omega, show (S - 5 - 12) % 3 = 0 by omega, stripSig]; decide
    · rw [h16]; decide
    · rw [h15]; decide
    · rw [h13]; decide
  · have hlen : genH0 n - 2 = 4 := by omega
    have h1 : finSum (genH0 n - 2) (fun di => if genCsz n ≤ S - (2 + di.val) then buildASMSRaw n (2 + di.val) (S - (2 + di.val)) + buildASMSRaw n (S - (2 + di.val)) (2 + di.val) else 0) =
        finSum 4 (fun di => if genCsz n ≤ S - (2 + di.val) then buildASMSRaw n (2 + di.val) (S - (2 + di.val)) + buildASMSRaw n (S - (2 + di.val)) (2 + di.val) else 0) := by
      exact finSum_cast hlen _ _ (fun _ => rfl)
    rw [h1]; simp only [finSum]
    have p1 := hpair 1 (by omega) (by omega); have p2 := hpair 2 (by omega) (by omega)
    have htot : (0 + (if genCsz n ≤ S - 2 then buildASMSRaw n 2 (S - 2) + buildASMSRaw n (S - 2) 2 else 0) +
        (if genCsz n ≤ S - 3 then buildASMSRaw n 3 (S - 3) + buildASMSRaw n (S - 3) 3 else 0) +
        (if genCsz n ≤ S - 4 then buildASMSRaw n 4 (S - 4) + buildASMSRaw n (S - 4) 4 else 0) +
        (if genCsz n ≤ S - 5 then buildASMSRaw n 5 (S - 5) + buildASMSRaw n (S - 5) 5 else 0)) =
        ((if genCsz n ≤ S - 2 then stripSig 6 1 ((S - 2 - 12) % 3) else 0) -
         (if genCsz n ≤ S - 3 then stripSig 6 1 ((S - 3 - 12) % 3) else 0)) +
        ((if genCsz n ≤ S - 4 then stripSig 6 2 ((S - 4 - 12) % 3) else 0) -
         (if genCsz n ≤ S - 5 then stripSig 6 2 ((S - 5 - 12) % 3) else 0)) := by
      rw [hh] at p1 p2; rw [show genCsz n = 12 by omega] at p1 p2 ⊢; simp only [show 2 * 0 = 0 from rfl, show 2 * 0 + 1 = 1 from rfl, show 2 * 1 = 2 from rfl, show 2 * 1 + 1 = 3 from rfl, show 2 * 2 = 4 from rfl, show 2 * 2 + 1 = 5 from rfl, show 2 * 3 = 6 from rfl, show 2 * 3 + 1 = 7 from rfl, show 2 * 4 = 8 from rfl, show 2 * 4 + 1 = 9 from rfl] at p1 p2; omega
    rw [htot, hh, show genCsz n = 12 by omega]
    clear hpair htot h1 p1 p2
    have hSmod : S % 3 = 1 := by omega
    have hS17 : 17 ≤ S ∨ S = 16 ∨ S = 13 := by omega
    rcases hS17 with hge | h16 | h13
    · simp only [show 12 ≤ S - 2 by omega, show 12 ≤ S - 3 by omega, show 12 ≤ S - 4 by omega, show 12 ≤ S - 5 by omega,
                 show ¬(S = 16) by omega, ite_true, ite_false,
                 show (S - 2 - 12) % 3 = 2 by omega, show (S - 3 - 12) % 3 = 1 by omega,
                 show (S - 4 - 12) % 3 = 0 by omega, show (S - 5 - 12) % 3 = 2 by omega, stripSig]; decide
    · rw [h16]; decide
    · rw [h13]; decide
  · have hlen : genH0 n - 4 = 2 := by omega
    have h1 : finSum (genH0 n - 4) (fun di => if genCsz n ≤ S - (4 + di.val) then buildASMSRaw n (4 + di.val) (S - (4 + di.val)) + buildASMSRaw n (S - (4 + di.val)) (4 + di.val) else 0) =
        finSum 2 (fun di => if genCsz n ≤ S - (4 + di.val) then buildASMSRaw n (4 + di.val) (S - (4 + di.val)) + buildASMSRaw n (S - (4 + di.val)) (4 + di.val) else 0) := by
      exact finSum_cast hlen _ _ (fun _ => rfl)
    rw [h1]; simp only [finSum]
    have p2 := hpair 2 (by omega) (by omega)
    have htot : (0 + (if genCsz n ≤ S - 4 then buildASMSRaw n 4 (S - 4) + buildASMSRaw n (S - 4) 4 else 0) +
        (if genCsz n ≤ S - 5 then buildASMSRaw n 5 (S - 5) + buildASMSRaw n (S - 5) 5 else 0)) =
        ((if genCsz n ≤ S - 4 then stripSig 6 2 ((S - 4 - 12) % 3) else 0) -
         (if genCsz n ≤ S - 5 then stripSig 6 2 ((S - 5 - 12) % 3) else 0)) := by
      rw [hh] at p2; rw [show genCsz n = 12 by omega] at p2 ⊢; simp only [show 2 * 0 = 0 from rfl, show 2 * 0 + 1 = 1 from rfl, show 2 * 1 = 2 from rfl, show 2 * 1 + 1 = 3 from rfl, show 2 * 2 = 4 from rfl, show 2 * 2 + 1 = 5 from rfl, show 2 * 3 = 6 from rfl, show 2 * 3 + 1 = 7 from rfl, show 2 * 4 = 8 from rfl, show 2 * 4 + 1 = 9 from rfl] at p2; omega
    rw [htot, hh, show genCsz n = 12 by omega]
    clear hpair htot h1 p2
    have hSmod : S % 3 = 0 := by omega
    have hS17 : 18 ≤ S ∨ S = 15 := by omega
    rcases hS17 with hge | h15
    · simp only [show 12 ≤ S - 4 by omega, show 12 ≤ S - 5 by omega, show ¬(S = 16) by omega, ite_true, ite_false,
                 show (S - 4 - 12) % 3 = 2 by omega, show (S - 5 - 12) % 3 = 1 by omega, stripSig]; decide
    · rw [h15]; decide
  · have hlen : genH0 n - 6 = 0 := by omega
    have hS_ne16 : S ≠ 2 * genH0 n + 4 := by omega
    have hz : finSum (genH0 n - 6) (fun di => if genCsz n ≤ S - (6 + di.val) then buildASMSRaw n (6 + di.val) (S - (6 + di.val)) + buildASMSRaw n (S - (6 + di.val)) (6 + di.val) else 0) = finSum 0 (fun _ => 0) := finSum_cast hlen _ _ (fun i => by omega)
    rw [hz]; simp [finSum, hS_ne16]

private theorem strip_bd_h8 {n r0 u S : Nat} (hn : 21 ≤ n) (hodd : n % 2 = 1)
    (hr0_even : r0 % 2 = 0) (hr0_le : r0 ≤ genH0 n) (hu : 2 ≤ u) (huw : u ≤ genWGrid n)
    (hS_def : S = r0 + genH0 n + 3 * u - 1)
    (hS_ge : 2 * genH0 n + 1 ≤ S)
    (hS_ne : S ≠ 2 * genH0 n + 2)
    (hh : genH0 n = 8) :
    finSum (genH0 n - r0) (fun di =>
      if genCsz n ≤ S - (r0 + di.val) then buildASMSRaw n (r0 + di.val) (S - (r0 + di.val)) + buildASMSRaw n (S - (r0 + di.val)) (r0 + di.val) else 0) =
    if S = 2 * genH0 n + 4 then 3 else 0 := by
  have hcsz : genCsz n = genH0 n + 6 := rfl
  have hpair := fun L h1 h2 => strip_bd_pair (L := L) hn hodd hr0_even hr0_le hu huw hS_def hS_ge h1 h2
  have hr0 : r0 = 0 ∨ r0 = 2 ∨ r0 = 4 ∨ r0 = 6 ∨ r0 = 8 := by omega
  rcases hr0 with rfl | rfl | rfl | rfl | rfl
  · have hlen : genH0 n - 0 = 8 := by omega
    have h1 : finSum (genH0 n - 0) (fun di => if genCsz n ≤ S - (0 + di.val) then buildASMSRaw n (0 + di.val) (S - (0 + di.val)) + buildASMSRaw n (S - (0 + di.val)) (0 + di.val) else 0) =
        finSum 8 (fun di => if genCsz n ≤ S - di.val then buildASMSRaw n di.val (S - di.val) + buildASMSRaw n (S - di.val) di.val else 0) := by
      exact finSum_cast hlen _ _ (fun di => by simp)
    rw [h1]; simp only [finSum]
    have p0 := hpair 0 (by omega) (by omega); have p1 := hpair 1 (by omega) (by omega)
    have p2 := hpair 2 (by omega) (by omega); have p3 := hpair 3 (by omega) (by omega)
    have htot : (0 + (if genCsz n ≤ S - 0 then buildASMSRaw n 0 (S - 0) + buildASMSRaw n (S - 0) 0 else 0) +
        (if genCsz n ≤ S - 1 then buildASMSRaw n 1 (S - 1) + buildASMSRaw n (S - 1) 1 else 0) +
        (if genCsz n ≤ S - 2 then buildASMSRaw n 2 (S - 2) + buildASMSRaw n (S - 2) 2 else 0) +
        (if genCsz n ≤ S - 3 then buildASMSRaw n 3 (S - 3) + buildASMSRaw n (S - 3) 3 else 0) +
        (if genCsz n ≤ S - 4 then buildASMSRaw n 4 (S - 4) + buildASMSRaw n (S - 4) 4 else 0) +
        (if genCsz n ≤ S - 5 then buildASMSRaw n 5 (S - 5) + buildASMSRaw n (S - 5) 5 else 0) +
        (if genCsz n ≤ S - 6 then buildASMSRaw n 6 (S - 6) + buildASMSRaw n (S - 6) 6 else 0) +
        (if genCsz n ≤ S - 7 then buildASMSRaw n 7 (S - 7) + buildASMSRaw n (S - 7) 7 else 0)) =
        ((if genCsz n ≤ S - 0 then stripSig 8 0 ((S - 0 - 14) % 3) else 0) -
         (if genCsz n ≤ S - 1 then stripSig 8 0 ((S - 1 - 14) % 3) else 0)) +
        ((if genCsz n ≤ S - 2 then stripSig 8 1 ((S - 2 - 14) % 3) else 0) -
         (if genCsz n ≤ S - 3 then stripSig 8 1 ((S - 3 - 14) % 3) else 0)) +
        ((if genCsz n ≤ S - 4 then stripSig 8 2 ((S - 4 - 14) % 3) else 0) -
         (if genCsz n ≤ S - 5 then stripSig 8 2 ((S - 5 - 14) % 3) else 0)) +
        ((if genCsz n ≤ S - 6 then stripSig 8 3 ((S - 6 - 14) % 3) else 0) -
         (if genCsz n ≤ S - 7 then stripSig 8 3 ((S - 7 - 14) % 3) else 0)) := by
      rw [hh] at p0 p1 p2 p3; rw [show genCsz n = 14 by omega] at p0 p1 p2 p3 ⊢; simp only [show 2 * 0 = 0 from rfl, show 2 * 0 + 1 = 1 from rfl, show 2 * 1 = 2 from rfl, show 2 * 1 + 1 = 3 from rfl, show 2 * 2 = 4 from rfl, show 2 * 2 + 1 = 5 from rfl, show 2 * 3 = 6 from rfl, show 2 * 3 + 1 = 7 from rfl, show 2 * 4 = 8 from rfl, show 2 * 4 + 1 = 9 from rfl] at p0 p1 p2 p3; omega
    rw [htot, hh, show genCsz n = 14 by omega]
    clear hpair htot h1 p0 p1 p2 p3
    have hSmod : S % 3 = 1 := by omega
    have hS22 : 22 ≤ S ∨ S = 19 := by omega
    rcases hS22 with hge | h19
    · simp only [show 14 ≤ S - 0 by omega, show 14 ≤ S - 1 by omega, show 14 ≤ S - 2 by omega, show 14 ≤ S - 3 by omega,
                 show 14 ≤ S - 4 by omega, show 14 ≤ S - 5 by omega, show 14 ≤ S - 6 by omega, show 14 ≤ S - 7 by omega,
                 show ¬(S = 20) by omega, ite_true, ite_false,
                 show (S - 0 - 14) % 3 = 2 by omega, show (S - 1 - 14) % 3 = 1 by omega,
                 show (S - 2 - 14) % 3 = 0 by omega, show (S - 3 - 14) % 3 = 2 by omega,
                 show (S - 4 - 14) % 3 = 1 by omega, show (S - 5 - 14) % 3 = 0 by omega,
                 show (S - 6 - 14) % 3 = 2 by omega, show (S - 7 - 14) % 3 = 1 by omega, stripSig]; decide
    · rw [h19]; decide
  · have hlen : genH0 n - 2 = 6 := by omega
    have h1 : finSum (genH0 n - 2) (fun di => if genCsz n ≤ S - (2 + di.val) then buildASMSRaw n (2 + di.val) (S - (2 + di.val)) + buildASMSRaw n (S - (2 + di.val)) (2 + di.val) else 0) =
        finSum 6 (fun di => if genCsz n ≤ S - (2 + di.val) then buildASMSRaw n (2 + di.val) (S - (2 + di.val)) + buildASMSRaw n (S - (2 + di.val)) (2 + di.val) else 0) := by
      exact finSum_cast hlen _ _ (fun _ => rfl)
    rw [h1]; simp only [finSum]
    have p1 := hpair 1 (by omega) (by omega); have p2 := hpair 2 (by omega) (by omega); have p3 := hpair 3 (by omega) (by omega)
    have htot : (0 + (if genCsz n ≤ S - 2 then buildASMSRaw n 2 (S - 2) + buildASMSRaw n (S - 2) 2 else 0) +
        (if genCsz n ≤ S - 3 then buildASMSRaw n 3 (S - 3) + buildASMSRaw n (S - 3) 3 else 0) +
        (if genCsz n ≤ S - 4 then buildASMSRaw n 4 (S - 4) + buildASMSRaw n (S - 4) 4 else 0) +
        (if genCsz n ≤ S - 5 then buildASMSRaw n 5 (S - 5) + buildASMSRaw n (S - 5) 5 else 0) +
        (if genCsz n ≤ S - 6 then buildASMSRaw n 6 (S - 6) + buildASMSRaw n (S - 6) 6 else 0) +
        (if genCsz n ≤ S - 7 then buildASMSRaw n 7 (S - 7) + buildASMSRaw n (S - 7) 7 else 0)) =
        ((if genCsz n ≤ S - 2 then stripSig 8 1 ((S - 2 - 14) % 3) else 0) -
         (if genCsz n ≤ S - 3 then stripSig 8 1 ((S - 3 - 14) % 3) else 0)) +
        ((if genCsz n ≤ S - 4 then stripSig 8 2 ((S - 4 - 14) % 3) else 0) -
         (if genCsz n ≤ S - 5 then stripSig 8 2 ((S - 5 - 14) % 3) else 0)) +
        ((if genCsz n ≤ S - 6 then stripSig 8 3 ((S - 6 - 14) % 3) else 0) -
         (if genCsz n ≤ S - 7 then stripSig 8 3 ((S - 7 - 14) % 3) else 0)) := by
      rw [hh] at p1 p2 p3; rw [show genCsz n = 14 by omega] at p1 p2 p3 ⊢; simp only [show 2 * 0 = 0 from rfl, show 2 * 0 + 1 = 1 from rfl, show 2 * 1 = 2 from rfl, show 2 * 1 + 1 = 3 from rfl, show 2 * 2 = 4 from rfl, show 2 * 2 + 1 = 5 from rfl, show 2 * 3 = 6 from rfl, show 2 * 3 + 1 = 7 from rfl, show 2 * 4 = 8 from rfl, show 2 * 4 + 1 = 9 from rfl] at p1 p2 p3; omega
    rw [htot, hh, show genCsz n = 14 by omega]
    clear hpair htot h1 p1 p2 p3
    have hSmod : S % 3 = 0 := by omega
    have hS21 : 21 ≤ S := by omega
    simp only [show 14 ≤ S - 2 by omega, show 14 ≤ S - 3 by omega, show 14 ≤ S - 4 by omega, show 14 ≤ S - 5 by omega,
               show 14 ≤ S - 6 by omega, show 14 ≤ S - 7 by omega, show ¬(S = 20) by omega, ite_true, ite_false,
               show (S - 2 - 14) % 3 = 2 by omega, show (S - 3 - 14) % 3 = 1 by omega,
               show (S - 4 - 14) % 3 = 0 by omega, show (S - 5 - 14) % 3 = 2 by omega,
               show (S - 6 - 14) % 3 = 1 by omega, show (S - 7 - 14) % 3 = 0 by omega, stripSig]; decide
  · have hlen : genH0 n - 4 = 4 := by omega
    have h1 : finSum (genH0 n - 4) (fun di => if genCsz n ≤ S - (4 + di.val) then buildASMSRaw n (4 + di.val) (S - (4 + di.val)) + buildASMSRaw n (S - (4 + di.val)) (4 + di.val) else 0) =
        finSum 4 (fun di => if genCsz n ≤ S - (4 + di.val) then buildASMSRaw n (4 + di.val) (S - (4 + di.val)) + buildASMSRaw n (S - (4 + di.val)) (4 + di.val) else 0) := by
      exact finSum_cast hlen _ _ (fun _ => rfl)
    rw [h1]; simp only [finSum]
    have p2 := hpair 2 (by omega) (by omega); have p3 := hpair 3 (by omega) (by omega)
    have htot : (0 + (if genCsz n ≤ S - 4 then buildASMSRaw n 4 (S - 4) + buildASMSRaw n (S - 4) 4 else 0) +
        (if genCsz n ≤ S - 5 then buildASMSRaw n 5 (S - 5) + buildASMSRaw n (S - 5) 5 else 0) +
        (if genCsz n ≤ S - 6 then buildASMSRaw n 6 (S - 6) + buildASMSRaw n (S - 6) 6 else 0) +
        (if genCsz n ≤ S - 7 then buildASMSRaw n 7 (S - 7) + buildASMSRaw n (S - 7) 7 else 0)) =
        ((if genCsz n ≤ S - 4 then stripSig 8 2 ((S - 4 - 14) % 3) else 0) -
         (if genCsz n ≤ S - 5 then stripSig 8 2 ((S - 5 - 14) % 3) else 0)) +
        ((if genCsz n ≤ S - 6 then stripSig 8 3 ((S - 6 - 14) % 3) else 0) -
         (if genCsz n ≤ S - 7 then stripSig 8 3 ((S - 7 - 14) % 3) else 0)) := by
      rw [hh] at p2 p3; rw [show genCsz n = 14 by omega] at p2 p3 ⊢; simp only [show 2 * 0 = 0 from rfl, show 2 * 0 + 1 = 1 from rfl, show 2 * 1 = 2 from rfl, show 2 * 1 + 1 = 3 from rfl, show 2 * 2 = 4 from rfl, show 2 * 2 + 1 = 5 from rfl, show 2 * 3 = 6 from rfl, show 2 * 3 + 1 = 7 from rfl, show 2 * 4 = 8 from rfl, show 2 * 4 + 1 = 9 from rfl] at p2 p3; omega
    rw [htot, hh, show genCsz n = 14 by omega]
    clear hpair htot h1 p2 p3
    have hSmod : S % 3 = 2 := by omega
    have hS23 : 23 ≤ S ∨ S = 20 ∨ S = 17 := by omega
    rcases hS23 with hge | h20 | h17
    · simp only [show 14 ≤ S - 4 by omega, show 14 ≤ S - 5 by omega, show 14 ≤ S - 6 by omega, show 14 ≤ S - 7 by omega,
                 show ¬(S = 20) by omega, ite_true, ite_false,
                 show (S - 4 - 14) % 3 = 2 by omega, show (S - 5 - 14) % 3 = 1 by omega,
                 show (S - 6 - 14) % 3 = 0 by omega, show (S - 7 - 14) % 3 = 2 by omega, stripSig]; decide
    · rw [h20]; decide
    · rw [h17]; decide
  · have hlen : genH0 n - 6 = 2 := by omega
    have h1 : finSum (genH0 n - 6) (fun di => if genCsz n ≤ S - (6 + di.val) then buildASMSRaw n (6 + di.val) (S - (6 + di.val)) + buildASMSRaw n (S - (6 + di.val)) (6 + di.val) else 0) =
        finSum 2 (fun di => if genCsz n ≤ S - (6 + di.val) then buildASMSRaw n (6 + di.val) (S - (6 + di.val)) + buildASMSRaw n (S - (6 + di.val)) (6 + di.val) else 0) := by
      exact finSum_cast hlen _ _ (fun _ => rfl)
    rw [h1]; simp only [finSum]
    have p3 := hpair 3 (by omega) (by omega)
    have htot : (0 + (if genCsz n ≤ S - 6 then buildASMSRaw n 6 (S - 6) + buildASMSRaw n (S - 6) 6 else 0) +
        (if genCsz n ≤ S - 7 then buildASMSRaw n 7 (S - 7) + buildASMSRaw n (S - 7) 7 else 0)) =
        ((if genCsz n ≤ S - 6 then stripSig 8 3 ((S - 6 - 14) % 3) else 0) -
         (if genCsz n ≤ S - 7 then stripSig 8 3 ((S - 7 - 14) % 3) else 0)) := by
      rw [hh] at p3; rw [show genCsz n = 14 by omega] at p3 ⊢; simp only [show 2 * 0 = 0 from rfl, show 2 * 0 + 1 = 1 from rfl, show 2 * 1 = 2 from rfl, show 2 * 1 + 1 = 3 from rfl, show 2 * 2 = 4 from rfl, show 2 * 2 + 1 = 5 from rfl, show 2 * 3 = 6 from rfl, show 2 * 3 + 1 = 7 from rfl, show 2 * 4 = 8 from rfl, show 2 * 4 + 1 = 9 from rfl] at p3; omega
    rw [htot, hh, show genCsz n = 14 by omega]
    clear hpair htot h1 p3
    have hSmod : S % 3 = 1 := by omega
    have hS22 : 22 ≤ S ∨ S = 19 := by omega
    rcases hS22 with hge | h19
    · simp only [show 14 ≤ S - 6 by omega, show 14 ≤ S - 7 by omega, show ¬(S = 20) by omega, ite_true, ite_false,
                 show (S - 6 - 14) % 3 = 2 by omega, show (S - 7 - 14) % 3 = 1 by omega, stripSig]; decide
    · rw [h19]; decide
  · have hlen : genH0 n - 8 = 0 := by omega
    have hS_ne20 : S ≠ 2 * genH0 n + 4 := by omega
    have hz : finSum (genH0 n - 8) (fun di => if genCsz n ≤ S - (8 + di.val) then buildASMSRaw n (8 + di.val) (S - (8 + di.val)) + buildASMSRaw n (S - (8 + di.val)) (8 + di.val) else 0) = finSum 0 (fun _ => 0) := finSum_cast hlen _ _ (fun i => by omega)
    rw [hz]; simp [finSum, hS_ne20]

set_option maxHeartbeats 400000 in
private theorem strip_bd_h10 {n r0 u S : Nat} (hn : 21 ≤ n) (hodd : n % 2 = 1)
    (hr0_even : r0 % 2 = 0) (hr0_le : r0 ≤ genH0 n) (hu : 2 ≤ u) (huw : u ≤ genWGrid n)
    (hS_def : S = r0 + genH0 n + 3 * u - 1)
    (hS_ge : 2 * genH0 n + 1 ≤ S)
    (hS_ne : S ≠ 2 * genH0 n + 2)
    (hh : genH0 n = 10) :
    finSum (genH0 n - r0) (fun di =>
      if genCsz n ≤ S - (r0 + di.val) then buildASMSRaw n (r0 + di.val) (S - (r0 + di.val)) + buildASMSRaw n (S - (r0 + di.val)) (r0 + di.val) else 0) =
    if S = 2 * genH0 n + 4 then 3 else 0 := by
  have hcsz : genCsz n = genH0 n + 6 := rfl
  have hpair := fun L h1 h2 => strip_bd_pair (L := L) hn hodd hr0_even hr0_le hu huw hS_def hS_ge h1 h2
  have hr0 : r0 = 0 ∨ r0 = 2 ∨ r0 = 4 ∨ r0 = 6 ∨ r0 = 8 ∨ r0 = 10 := by omega
  rcases hr0 with rfl | rfl | rfl | rfl | rfl | rfl
  · have hlen : genH0 n - 0 = 10 := by omega
    have h1 : finSum (genH0 n - 0) (fun di => if genCsz n ≤ S - (0 + di.val) then buildASMSRaw n (0 + di.val) (S - (0 + di.val)) + buildASMSRaw n (S - (0 + di.val)) (0 + di.val) else 0) =
        finSum 10 (fun di => if genCsz n ≤ S - di.val then buildASMSRaw n di.val (S - di.val) + buildASMSRaw n (S - di.val) di.val else 0) := by
      exact finSum_cast hlen _ _ (fun di => by simp)
    rw [h1]; simp only [finSum]
    have p0 := hpair 0 (by omega) (by omega); have p1 := hpair 1 (by omega) (by omega)
    have p2 := hpair 2 (by omega) (by omega); have p3 := hpair 3 (by omega) (by omega)
    have p4 := hpair 4 (by omega) (by omega)
    have htot : (0 + (if genCsz n ≤ S - 0 then buildASMSRaw n 0 (S - 0) + buildASMSRaw n (S - 0) 0 else 0) +
        (if genCsz n ≤ S - 1 then buildASMSRaw n 1 (S - 1) + buildASMSRaw n (S - 1) 1 else 0) +
        (if genCsz n ≤ S - 2 then buildASMSRaw n 2 (S - 2) + buildASMSRaw n (S - 2) 2 else 0) +
        (if genCsz n ≤ S - 3 then buildASMSRaw n 3 (S - 3) + buildASMSRaw n (S - 3) 3 else 0) +
        (if genCsz n ≤ S - 4 then buildASMSRaw n 4 (S - 4) + buildASMSRaw n (S - 4) 4 else 0) +
        (if genCsz n ≤ S - 5 then buildASMSRaw n 5 (S - 5) + buildASMSRaw n (S - 5) 5 else 0) +
        (if genCsz n ≤ S - 6 then buildASMSRaw n 6 (S - 6) + buildASMSRaw n (S - 6) 6 else 0) +
        (if genCsz n ≤ S - 7 then buildASMSRaw n 7 (S - 7) + buildASMSRaw n (S - 7) 7 else 0) +
        (if genCsz n ≤ S - 8 then buildASMSRaw n 8 (S - 8) + buildASMSRaw n (S - 8) 8 else 0) +
        (if genCsz n ≤ S - 9 then buildASMSRaw n 9 (S - 9) + buildASMSRaw n (S - 9) 9 else 0)) =
        ((if genCsz n ≤ S - 0 then stripSig 10 0 ((S - 0 - 16) % 3) else 0) -
         (if genCsz n ≤ S - 1 then stripSig 10 0 ((S - 1 - 16) % 3) else 0)) +
        ((if genCsz n ≤ S - 2 then stripSig 10 1 ((S - 2 - 16) % 3) else 0) -
         (if genCsz n ≤ S - 3 then stripSig 10 1 ((S - 3 - 16) % 3) else 0)) +
        ((if genCsz n ≤ S - 4 then stripSig 10 2 ((S - 4 - 16) % 3) else 0) -
         (if genCsz n ≤ S - 5 then stripSig 10 2 ((S - 5 - 16) % 3) else 0)) +
        ((if genCsz n ≤ S - 6 then stripSig 10 3 ((S - 6 - 16) % 3) else 0) -
         (if genCsz n ≤ S - 7 then stripSig 10 3 ((S - 7 - 16) % 3) else 0)) +
        ((if genCsz n ≤ S - 8 then stripSig 10 4 ((S - 8 - 16) % 3) else 0) -
         (if genCsz n ≤ S - 9 then stripSig 10 4 ((S - 9 - 16) % 3) else 0)) := by
      rw [hh] at p0 p1 p2 p3 p4; rw [show genCsz n = 16 by omega] at p0 p1 p2 p3 p4 ⊢; simp only [show 2 * 0 = 0 from rfl, show 2 * 0 + 1 = 1 from rfl, show 2 * 1 = 2 from rfl, show 2 * 1 + 1 = 3 from rfl, show 2 * 2 = 4 from rfl, show 2 * 2 + 1 = 5 from rfl, show 2 * 3 = 6 from rfl, show 2 * 3 + 1 = 7 from rfl, show 2 * 4 = 8 from rfl, show 2 * 4 + 1 = 9 from rfl] at p0 p1 p2 p3 p4; omega
    rw [htot, hh, show genCsz n = 16 by omega]
    clear hpair htot h1 p0 p1 p2 p3 p4
    have hSmod : S % 3 = 0 := by omega
    have hS27 : 27 ≤ S ∨ S = 24 ∨ S = 21 := by omega
    rcases hS27 with hge | h24 | h21
    · simp only [show 16 ≤ S - 0 by omega, show 16 ≤ S - 1 by omega, show 16 ≤ S - 2 by omega, show 16 ≤ S - 3 by omega,
                 show 16 ≤ S - 4 by omega, show 16 ≤ S - 5 by omega, show 16 ≤ S - 6 by omega, show 16 ≤ S - 7 by omega,
                 show 16 ≤ S - 8 by omega, show 16 ≤ S - 9 by omega, show ¬(S = 24) by omega, ite_true, ite_false,
                 show (S - 0 - 16) % 3 = 2 by omega, show (S - 1 - 16) % 3 = 1 by omega,
                 show (S - 2 - 16) % 3 = 0 by omega, show (S - 3 - 16) % 3 = 2 by omega,
                 show (S - 4 - 16) % 3 = 1 by omega, show (S - 5 - 16) % 3 = 0 by omega,
                 show (S - 6 - 16) % 3 = 2 by omega, show (S - 7 - 16) % 3 = 1 by omega,
                 show (S - 8 - 16) % 3 = 0 by omega, show (S - 9 - 16) % 3 = 2 by omega, stripSig]; decide
    · rw [h24]; decide
    · rw [h21]; decide
  · have hlen : genH0 n - 2 = 8 := by omega
    have h1 : finSum (genH0 n - 2) (fun di => if genCsz n ≤ S - (2 + di.val) then buildASMSRaw n (2 + di.val) (S - (2 + di.val)) + buildASMSRaw n (S - (2 + di.val)) (2 + di.val) else 0) =
        finSum 8 (fun di => if genCsz n ≤ S - (2 + di.val) then buildASMSRaw n (2 + di.val) (S - (2 + di.val)) + buildASMSRaw n (S - (2 + di.val)) (2 + di.val) else 0) := by
      exact finSum_cast hlen _ _ (fun _ => rfl)
    rw [h1]; simp only [finSum]
    have p1 := hpair 1 (by omega) (by omega); have p2 := hpair 2 (by omega) (by omega)
    have p3 := hpair 3 (by omega) (by omega); have p4 := hpair 4 (by omega) (by omega)
    have htot : (0 + (if genCsz n ≤ S - 2 then buildASMSRaw n 2 (S - 2) + buildASMSRaw n (S - 2) 2 else 0) +
        (if genCsz n ≤ S - 3 then buildASMSRaw n 3 (S - 3) + buildASMSRaw n (S - 3) 3 else 0) +
        (if genCsz n ≤ S - 4 then buildASMSRaw n 4 (S - 4) + buildASMSRaw n (S - 4) 4 else 0) +
        (if genCsz n ≤ S - 5 then buildASMSRaw n 5 (S - 5) + buildASMSRaw n (S - 5) 5 else 0) +
        (if genCsz n ≤ S - 6 then buildASMSRaw n 6 (S - 6) + buildASMSRaw n (S - 6) 6 else 0) +
        (if genCsz n ≤ S - 7 then buildASMSRaw n 7 (S - 7) + buildASMSRaw n (S - 7) 7 else 0) +
        (if genCsz n ≤ S - 8 then buildASMSRaw n 8 (S - 8) + buildASMSRaw n (S - 8) 8 else 0) +
        (if genCsz n ≤ S - 9 then buildASMSRaw n 9 (S - 9) + buildASMSRaw n (S - 9) 9 else 0)) =
        ((if genCsz n ≤ S - 2 then stripSig 10 1 ((S - 2 - 16) % 3) else 0) -
         (if genCsz n ≤ S - 3 then stripSig 10 1 ((S - 3 - 16) % 3) else 0)) +
        ((if genCsz n ≤ S - 4 then stripSig 10 2 ((S - 4 - 16) % 3) else 0) -
         (if genCsz n ≤ S - 5 then stripSig 10 2 ((S - 5 - 16) % 3) else 0)) +
        ((if genCsz n ≤ S - 6 then stripSig 10 3 ((S - 6 - 16) % 3) else 0) -
         (if genCsz n ≤ S - 7 then stripSig 10 3 ((S - 7 - 16) % 3) else 0)) +
        ((if genCsz n ≤ S - 8 then stripSig 10 4 ((S - 8 - 16) % 3) else 0) -
         (if genCsz n ≤ S - 9 then stripSig 10 4 ((S - 9 - 16) % 3) else 0)) := by
      rw [hh] at p1 p2 p3 p4; rw [show genCsz n = 16 by omega] at p1 p2 p3 p4 ⊢; simp only [show 2 * 0 = 0 from rfl, show 2 * 0 + 1 = 1 from rfl, show 2 * 1 = 2 from rfl, show 2 * 1 + 1 = 3 from rfl, show 2 * 2 = 4 from rfl, show 2 * 2 + 1 = 5 from rfl, show 2 * 3 = 6 from rfl, show 2 * 3 + 1 = 7 from rfl, show 2 * 4 = 8 from rfl, show 2 * 4 + 1 = 9 from rfl] at p1 p2 p3 p4; omega
    rw [htot, hh, show genCsz n = 16 by omega]
    clear hpair htot h1 p1 p2 p3 p4
    have hSmod : S % 3 = 2 := by omega
    have hS26 : 26 ≤ S ∨ S = 23 := by omega
    rcases hS26 with hge | h23
    · simp only [show 16 ≤ S - 2 by omega, show 16 ≤ S - 3 by omega, show 16 ≤ S - 4 by omega, show 16 ≤ S - 5 by omega,
                 show 16 ≤ S - 6 by omega, show 16 ≤ S - 7 by omega, show 16 ≤ S - 8 by omega, show 16 ≤ S - 9 by omega,
                 show ¬(S = 24) by omega, ite_true, ite_false,
                 show (S - 2 - 16) % 3 = 2 by omega, show (S - 3 - 16) % 3 = 1 by omega,
                 show (S - 4 - 16) % 3 = 0 by omega, show (S - 5 - 16) % 3 = 2 by omega,
                 show (S - 6 - 16) % 3 = 1 by omega, show (S - 7 - 16) % 3 = 0 by omega,
                 show (S - 8 - 16) % 3 = 2 by omega, show (S - 9 - 16) % 3 = 1 by omega, stripSig]; decide
    · rw [h23]; decide
  · have hlen : genH0 n - 4 = 6 := by omega
    have h1 : finSum (genH0 n - 4) (fun di => if genCsz n ≤ S - (4 + di.val) then buildASMSRaw n (4 + di.val) (S - (4 + di.val)) + buildASMSRaw n (S - (4 + di.val)) (4 + di.val) else 0) =
        finSum 6 (fun di => if genCsz n ≤ S - (4 + di.val) then buildASMSRaw n (4 + di.val) (S - (4 + di.val)) + buildASMSRaw n (S - (4 + di.val)) (4 + di.val) else 0) := by
      exact finSum_cast hlen _ _ (fun _ => rfl)
    rw [h1]; simp only [finSum]
    have p2 := hpair 2 (by omega) (by omega); have p3 := hpair 3 (by omega) (by omega); have p4 := hpair 4 (by omega) (by omega)
    have htot : (0 + (if genCsz n ≤ S - 4 then buildASMSRaw n 4 (S - 4) + buildASMSRaw n (S - 4) 4 else 0) +
        (if genCsz n ≤ S - 5 then buildASMSRaw n 5 (S - 5) + buildASMSRaw n (S - 5) 5 else 0) +
        (if genCsz n ≤ S - 6 then buildASMSRaw n 6 (S - 6) + buildASMSRaw n (S - 6) 6 else 0) +
        (if genCsz n ≤ S - 7 then buildASMSRaw n 7 (S - 7) + buildASMSRaw n (S - 7) 7 else 0) +
        (if genCsz n ≤ S - 8 then buildASMSRaw n 8 (S - 8) + buildASMSRaw n (S - 8) 8 else 0) +
        (if genCsz n ≤ S - 9 then buildASMSRaw n 9 (S - 9) + buildASMSRaw n (S - 9) 9 else 0)) =
        ((if genCsz n ≤ S - 4 then stripSig 10 2 ((S - 4 - 16) % 3) else 0) -
         (if genCsz n ≤ S - 5 then stripSig 10 2 ((S - 5 - 16) % 3) else 0)) +
        ((if genCsz n ≤ S - 6 then stripSig 10 3 ((S - 6 - 16) % 3) else 0) -
         (if genCsz n ≤ S - 7 then stripSig 10 3 ((S - 7 - 16) % 3) else 0)) +
        ((if genCsz n ≤ S - 8 then stripSig 10 4 ((S - 8 - 16) % 3) else 0) -
         (if genCsz n ≤ S - 9 then stripSig 10 4 ((S - 9 - 16) % 3) else 0)) := by
      rw [hh] at p2 p3 p4; rw [show genCsz n = 16 by omega] at p2 p3 p4 ⊢; simp only [show 2 * 0 = 0 from rfl, show 2 * 0 + 1 = 1 from rfl, show 2 * 1 = 2 from rfl, show 2 * 1 + 1 = 3 from rfl, show 2 * 2 = 4 from rfl, show 2 * 2 + 1 = 5 from rfl, show 2 * 3 = 6 from rfl, show 2 * 3 + 1 = 7 from rfl, show 2 * 4 = 8 from rfl, show 2 * 4 + 1 = 9 from rfl] at p2 p3 p4; omega
    rw [htot, hh, show genCsz n = 16 by omega]
    clear hpair htot h1 p2 p3 p4
    have hSmod : S % 3 = 1 := by omega
    have hS25 : 25 ≤ S := by omega
    simp only [show 16 ≤ S - 4 by omega, show 16 ≤ S - 5 by omega, show 16 ≤ S - 6 by omega, show 16 ≤ S - 7 by omega,
               show 16 ≤ S - 8 by omega, show 16 ≤ S - 9 by omega, show ¬(S = 24) by omega, ite_true, ite_false,
               show (S - 4 - 16) % 3 = 2 by omega, show (S - 5 - 16) % 3 = 1 by omega,
               show (S - 6 - 16) % 3 = 0 by omega, show (S - 7 - 16) % 3 = 2 by omega,
               show (S - 8 - 16) % 3 = 1 by omega, show (S - 9 - 16) % 3 = 0 by omega, stripSig]; decide
  · have hlen : genH0 n - 6 = 4 := by omega
    have h1 : finSum (genH0 n - 6) (fun di => if genCsz n ≤ S - (6 + di.val) then buildASMSRaw n (6 + di.val) (S - (6 + di.val)) + buildASMSRaw n (S - (6 + di.val)) (6 + di.val) else 0) =
        finSum 4 (fun di => if genCsz n ≤ S - (6 + di.val) then buildASMSRaw n (6 + di.val) (S - (6 + di.val)) + buildASMSRaw n (S - (6 + di.val)) (6 + di.val) else 0) := by
      exact finSum_cast hlen _ _ (fun _ => rfl)
    rw [h1]; simp only [finSum]
    have p3 := hpair 3 (by omega) (by omega); have p4 := hpair 4 (by omega) (by omega)
    have htot : (0 + (if genCsz n ≤ S - 6 then buildASMSRaw n 6 (S - 6) + buildASMSRaw n (S - 6) 6 else 0) +
        (if genCsz n ≤ S - 7 then buildASMSRaw n 7 (S - 7) + buildASMSRaw n (S - 7) 7 else 0) +
        (if genCsz n ≤ S - 8 then buildASMSRaw n 8 (S - 8) + buildASMSRaw n (S - 8) 8 else 0) +
        (if genCsz n ≤ S - 9 then buildASMSRaw n 9 (S - 9) + buildASMSRaw n (S - 9) 9 else 0)) =
        ((if genCsz n ≤ S - 6 then stripSig 10 3 ((S - 6 - 16) % 3) else 0) -
         (if genCsz n ≤ S - 7 then stripSig 10 3 ((S - 7 - 16) % 3) else 0)) +
        ((if genCsz n ≤ S - 8 then stripSig 10 4 ((S - 8 - 16) % 3) else 0) -
         (if genCsz n ≤ S - 9 then stripSig 10 4 ((S - 9 - 16) % 3) else 0)) := by
      rw [hh] at p3 p4; rw [show genCsz n = 16 by omega] at p3 p4 ⊢; simp only [show 2 * 0 = 0 from rfl, show 2 * 0 + 1 = 1 from rfl, show 2 * 1 = 2 from rfl, show 2 * 1 + 1 = 3 from rfl, show 2 * 2 = 4 from rfl, show 2 * 2 + 1 = 5 from rfl, show 2 * 3 = 6 from rfl, show 2 * 3 + 1 = 7 from rfl, show 2 * 4 = 8 from rfl, show 2 * 4 + 1 = 9 from rfl] at p3 p4; omega
    rw [htot, hh, show genCsz n = 16 by omega]
    clear hpair htot h1 p3 p4
    have hSmod : S % 3 = 0 := by omega
    have hS27 : 27 ≤ S ∨ S = 24 ∨ S = 21 := by omega
    rcases hS27 with hge | h24 | h21
    · simp only [show 16 ≤ S - 6 by omega, show 16 ≤ S - 7 by omega, show 16 ≤ S - 8 by omega, show 16 ≤ S - 9 by omega,
                 show ¬(S = 24) by omega, ite_true, ite_false,
                 show (S - 6 - 16) % 3 = 2 by omega, show (S - 7 - 16) % 3 = 1 by omega,
                 show (S - 8 - 16) % 3 = 0 by omega, show (S - 9 - 16) % 3 = 2 by omega, stripSig]; decide
    · rw [h24]; decide
    · rw [h21]; decide
  · have hlen : genH0 n - 8 = 2 := by omega
    have h1 : finSum (genH0 n - 8) (fun di => if genCsz n ≤ S - (8 + di.val) then buildASMSRaw n (8 + di.val) (S - (8 + di.val)) + buildASMSRaw n (S - (8 + di.val)) (8 + di.val) else 0) =
        finSum 2 (fun di => if genCsz n ≤ S - (8 + di.val) then buildASMSRaw n (8 + di.val) (S - (8 + di.val)) + buildASMSRaw n (S - (8 + di.val)) (8 + di.val) else 0) := by
      exact finSum_cast hlen _ _ (fun _ => rfl)
    rw [h1]; simp only [finSum]
    have p4 := hpair 4 (by omega) (by omega)
    have htot : (0 + (if genCsz n ≤ S - 8 then buildASMSRaw n 8 (S - 8) + buildASMSRaw n (S - 8) 8 else 0) +
        (if genCsz n ≤ S - 9 then buildASMSRaw n 9 (S - 9) + buildASMSRaw n (S - 9) 9 else 0)) =
        ((if genCsz n ≤ S - 8 then stripSig 10 4 ((S - 8 - 16) % 3) else 0) -
         (if genCsz n ≤ S - 9 then stripSig 10 4 ((S - 9 - 16) % 3) else 0)) := by
      rw [hh] at p4; rw [show genCsz n = 16 by omega] at p4 ⊢; simp only [show 2 * 0 = 0 from rfl, show 2 * 0 + 1 = 1 from rfl, show 2 * 1 = 2 from rfl, show 2 * 1 + 1 = 3 from rfl, show 2 * 2 = 4 from rfl, show 2 * 2 + 1 = 5 from rfl, show 2 * 3 = 6 from rfl, show 2 * 3 + 1 = 7 from rfl, show 2 * 4 = 8 from rfl, show 2 * 4 + 1 = 9 from rfl] at p4; omega
    rw [htot, hh, show genCsz n = 16 by omega]
    clear hpair htot h1 p4
    have hSmod : S % 3 = 2 := by omega
    have hS26 : 26 ≤ S ∨ S = 23 := by omega
    rcases hS26 with hge | h23
    · simp only [show 16 ≤ S - 8 by omega, show 16 ≤ S - 9 by omega, show ¬(S = 24) by omega, ite_true, ite_false,
                 show (S - 8 - 16) % 3 = 2 by omega, show (S - 9 - 16) % 3 = 1 by omega, stripSig]; decide
    · rw [h23]; decide
  · have hlen : genH0 n - 10 = 0 := by omega
    have hS_ne24 : S ≠ 2 * genH0 n + 4 := by omega
    have hz : finSum (genH0 n - 10) (fun di => if genCsz n ≤ S - (10 + di.val) then buildASMSRaw n (10 + di.val) (S - (10 + di.val)) + buildASMSRaw n (S - (10 + di.val)) (10 + di.val) else 0) = finSum 0 (fun _ => 0) := finSum_cast hlen _ _ (fun i => by omega)
    rw [hz]; simp [finSum, hS_ne24]


/-- Exact back-diagonal contribution of the strips `P/Q` in `[r0 .. h0 + 3*u - 1]^2` for `S = r0 + h0 + 3*u - 1`. -/
theorem strip_bd_total {n r0 u : Nat} (hn : 21 ≤ n) (hodd : n % 2 = 1)
    (hr0_even : r0 % 2 = 0) (hr0_le : r0 ≤ genH0 n) (hu : 2 ≤ u) (huw : u ≤ genWGrid n)
    (hS_ge : 2 * genH0 n + 1 ≤ r0 + genH0 n + 3 * u - 1)
    (hS_ne : r0 + genH0 n + 3 * u - 1 ≠ 2 * genH0 n + 2) :
    let S := r0 + genH0 n + 3 * u - 1
    finSum (genH0 n - r0) (fun di =>
      let i := r0 + di.val
      let j := S - i
      if genCsz n ≤ j then buildASMSRaw n i j + buildASMSRaw n j i else 0) =
    if S = 2 * genH0 n + 4 then 3 else 0 := by
  rcases genH0_cases hodd with ⟨_, hh, _, _⟩ | ⟨_, hh, _, _⟩ | ⟨_, hh, _, _⟩
  · exact strip_bd_h6 hn hodd hr0_even hr0_le hu huw rfl hS_ge hS_ne hh
  · exact strip_bd_h8 hn hodd hr0_even hr0_le hu huw rfl hS_ge hS_ne hh
  · exact strip_bd_h10 hn hodd hr0_even hr0_le hu huw rfl hS_ge hS_ne hh

/-! ### 6. Uniform Block Subsquare Theorem and `exists_centered_asms_ge21` -/

private theorem buildASMS_grid_backdiag {n r0 u : Nat} (hn : 21 ≤ n) (hodd : n % 2 = 1)
    (hr0_le : r0 ≤ genH0 n) (hu : 2 ≤ u) (huw : u ≤ genWGrid n)
    (hS_ge : 2 * genH0 n + 1 ≤ r0 + genH0 n + 3 * u - 1) :
    let k := genH0 n + 3 * u - r0
    let S := r0 + genH0 n + 3 * u - 1
    finSum k (fun di =>
      if genH0 n ≤ r0 + di.val ∧ genH0 n ≤ S - (r0 + di.val) ∧
         ¬(r0 + di.val < genCsz n ∧ S - (r0 + di.val) < genCsz n ∧ ¬(genH0 n + 3 ≤ r0 + di.val ∧ genH0 n + 3 ≤ S - (r0 + di.val)))
      then buildASMSRaw n (r0 + di.val) (S - (r0 + di.val)) else 0) = 0 := by
  have hcsz : genCsz n = genH0 n + 6 := rfl
  let k := genH0 n + 3 * u - r0
  let S := r0 + genH0 n + 3 * u - 1
  let isCore (i j : Nat) : Prop := i < genCsz n ∧ j < genCsz n ∧ ¬(genH0 n + 3 ≤ i ∧ genH0 n + 3 ≤ j)
  let isGridNC (i j : Nat) : Prop := genH0 n ≤ i ∧ genH0 n ≤ j ∧ ¬isCore i j
  show finSum k (fun di => if isGridNC (r0 + di.val) (S - (r0 + di.val)) then buildASMSRaw n (r0 + di.val) (S - (r0 + di.val)) else 0) = 0
  have hk_sp : k = (genH0 n - r0) + 3 * u := by omega
  have h1 : finSum k (fun di => if isGridNC (r0 + di.val) (S - (r0 + di.val)) then buildASMSRaw n (r0 + di.val) (S - (r0 + di.val)) else 0) =
      finSum ((genH0 n - r0) + 3 * u) (fun di => if isGridNC (r0 + di.val) (S - (r0 + di.val)) then buildASMSRaw n (r0 + di.val) (S - (r0 + di.val)) else 0) := by
    exact finSum_cast hk_sp _ _ (fun _ => rfl)
  rw [h1, finSum_split (genH0 n - r0) (3 * u)]
  have hhead : finSum (genH0 n - r0) (fun di => if isGridNC (r0 + di.val) (S - (r0 + di.val)) then buildASMSRaw n (r0 + di.val) (S - (r0 + di.val)) else 0) = 0 := by
    apply finSum_zero_fn; intro di
    have hf : ¬isGridNC (r0 + di.val) (S - (r0 + di.val)) := by dsimp only [isGridNC]; omega
    rw [ite_eq_right_of_eq_false _ _ (eq_false hf)]
  rw [hhead, Int.zero_add]
  let d := S - 2 * genH0 n
  let q := d / 3
  let rem := d % 3
  have hq_le : q ≤ u - 1 := by omega
  have hreidx : finSum (3 * u) (fun j =>
      if isGridNC (r0 + (genH0 n - r0 + j.val)) (S - (r0 + (genH0 n - r0 + j.val))) then
        buildASMSRaw n (r0 + (genH0 n - r0 + j.val)) (S - (r0 + (genH0 n - r0 + j.val)))
      else 0) =
    finSum u (fun s =>
      finSum 3 (fun ri =>
        if isGridNC (genH0 n + 3 * s.val + ri.val) (S - (genH0 n + 3 * s.val + ri.val)) then
          buildASMSRaw n (genH0 n + 3 * s.val + ri.val) (S - (genH0 n + 3 * s.val + ri.val))
        else 0)) := by
    have hcongr : finSum (3 * u) (fun j =>
        if isGridNC (r0 + (genH0 n - r0 + j.val)) (S - (r0 + (genH0 n - r0 + j.val))) then
          buildASMSRaw n (r0 + (genH0 n - r0 + j.val)) (S - (r0 + (genH0 n - r0 + j.val)))
        else 0) =
      finSum (3 * u) (fun j =>
        if isGridNC (genH0 n + j.val) (S - (genH0 n + j.val)) then
          buildASMSRaw n (genH0 n + j.val) (S - (genH0 n + j.val))
        else 0) := by
      apply finSum_congr; intro j
      have heq : r0 + (genH0 n - r0 + j.val) = genH0 n + j.val := by omega
      rw [heq]
    rw [hcongr, finSum_blocks3_val u (fun idx =>
      if isGridNC (genH0 n + idx) (S - (genH0 n + idx)) then
        buildASMSRaw n (genH0 n + idx) (S - (genH0 n + idx))
      else 0)]
    apply finSum_congr; intro s; apply finSum_congr; intro ri
    have heq : genH0 n + (3 * s.val + ri.val) = genH0 n + 3 * s.val + ri.val := by omega
    rw [heq]
  rw [hreidx]
  have hsplit_slice : ∀ s : Fin u,
      finSum 3 (fun ri =>
        if isGridNC (genH0 n + 3 * s.val + ri.val) (S - (genH0 n + 3 * s.val + ri.val)) then
          buildASMSRaw n (genH0 n + 3 * s.val + ri.val) (S - (genH0 n + 3 * s.val + ri.val))
        else 0) =
      (if s.val ≤ q ∧ q - s.val < u ∧ ¬(s.val < 2 ∧ q - s.val < 2 ∧ ¬(s.val = 1 ∧ q - s.val = 1)) then
        finSum 3 (fun ri =>
          if ri.val ≤ rem ∧ rem - ri.val < 3 then
            buildASMSRaw n (genH0 n + 3 * s.val + ri.val) (genH0 n + 3 * (q - s.val) + (rem - ri.val))
          else 0)
      else 0) +
      (if rem < 2 ∧ 1 ≤ q then
        if s.val ≤ q - 1 ∧ (q - 1) - s.val < u ∧ ¬(s.val < 2 ∧ (q - 1) - s.val < 2 ∧ ¬(s.val = 1 ∧ (q - 1) - s.val = 1)) then
          finSum 3 (fun ri =>
            if ri.val ≤ rem + 3 ∧ (rem + 3) - ri.val < 3 then
              buildASMSRaw n (genH0 n + 3 * s.val + ri.val) (genH0 n + 3 * ((q - 1) - s.val) + ((rem + 3) - ri.val))
            else 0)
        else 0
      else 0) := by
    intro s
    have hp1 : ∀ (P : Prop) [Decidable P] (g : Fin 3 → Int),
        (if P then finSum 3 g else 0) = finSum 3 (fun ri => if P then g ri else 0) := by
      intro P _ g; by_cases h : P <;> simp [h, finSum]
    rw [hp1, hp1, hp1, ← finSum_add_fn]
    apply finSum_congr; intro ri
    by_cases hgn : isGridNC (genH0 n + 3 * s.val + ri.val) (S - (genH0 n + 3 * s.val + ri.val))
    · have hbound : 3 * s.val + ri.val ≤ d := by dsimp only [isGridNC] at hgn; omega
      by_cases hri_le : ri.val ≤ rem
      · have hc1 : s.val ≤ q ∧ q - s.val < u ∧ ¬(s.val < 2 ∧ q - s.val < 2 ∧ ¬(s.val = 1 ∧ q - s.val = 1)) := by
          dsimp only [isGridNC, isCore] at hgn; omega
        have hc1b : ri.val ≤ rem ∧ rem - ri.val < 3 := by omega
        have hc2b : ¬(ri.val ≤ rem + 3 ∧ rem + 3 - ri.val < 3) := by omega
        have hj_eq : S - (genH0 n + 3 * s.val + ri.val) = genH0 n + 3 * (q - s.val) + (rem - ri.val) := by omega
        rw [ite_eq_left_of_eq_true _ _ (eq_true hgn), ite_eq_left_of_eq_true _ _ (eq_true hc1),
            ite_eq_left_of_eq_true _ _ (eq_true hc1b), hj_eq]
        by_cases h2a : rem < 2 ∧ 1 ≤ q
        · rw [ite_eq_left_of_eq_true _ _ (eq_true h2a)]
          split <;> simp only [hc2b, ite_false, Int.add_zero]
        · simp only [h2a, ite_false, Int.add_zero]
      · have h2a : rem < 2 ∧ 1 ≤ q := by omega
        have hc2 : s.val ≤ q - 1 ∧ (q - 1) - s.val < u ∧ ¬(s.val < 2 ∧ (q - 1) - s.val < 2 ∧ ¬(s.val = 1 ∧ (q - 1) - s.val = 1)) := by
          dsimp only [isGridNC, isCore] at hgn; omega
        have hc2b : ri.val ≤ rem + 3 ∧ rem + 3 - ri.val < 3 := by omega
        have hc1b : ¬(ri.val ≤ rem ∧ rem - ri.val < 3) := by omega
        have hj_eq : S - (genH0 n + 3 * s.val + ri.val) = genH0 n + 3 * (q - 1 - s.val) + (rem + 3 - ri.val) := by omega
        rw [ite_eq_left_of_eq_true _ _ (eq_true hgn), ite_eq_left_of_eq_true _ _ (eq_true h2a),
            ite_eq_left_of_eq_true _ _ (eq_true hc2), ite_eq_left_of_eq_true _ _ (eq_true hc2b), hj_eq]
        split <;> simp only [hc1b, ite_false, Int.zero_add]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hgn)]
      have hz1 : (if s.val ≤ q ∧ q - s.val < u ∧ ¬(s.val < 2 ∧ q - s.val < 2 ∧ ¬(s.val = 1 ∧ q - s.val = 1)) then
          if ri.val ≤ rem ∧ rem - ri.val < 3 then
            buildASMSRaw n (genH0 n + 3 * s.val + ri.val) (genH0 n + 3 * (q - s.val) + (rem - ri.val))
          else 0 else 0) = 0 := by
        by_cases h1a : s.val ≤ q ∧ q - s.val < u ∧ ¬(s.val < 2 ∧ q - s.val < 2 ∧ ¬(s.val = 1 ∧ q - s.val = 1))
        · rw [ite_eq_left_of_eq_true _ _ (eq_true h1a)]
          by_cases h1b : ri.val ≤ rem ∧ rem - ri.val < 3
          · exfalso; apply hgn; dsimp only [isGridNC, isCore]; omega
          · rw [ite_eq_right_of_eq_false _ _ (eq_false h1b)]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false h1a)]
      have hz2 : (if rem < 2 ∧ 1 ≤ q then
          if s.val ≤ q - 1 ∧ q - 1 - s.val < u ∧ ¬(s.val < 2 ∧ q - 1 - s.val < 2 ∧ ¬(s.val = 1 ∧ q - 1 - s.val = 1)) then
            if ri.val ≤ rem + 3 ∧ rem + 3 - ri.val < 3 then
              buildASMSRaw n (genH0 n + 3 * s.val + ri.val) (genH0 n + 3 * (q - 1 - s.val) + (rem + 3 - ri.val))
            else 0 else 0 else 0) = 0 := by
        by_cases h2a : rem < 2 ∧ 1 ≤ q
        · rw [ite_eq_left_of_eq_true _ _ (eq_true h2a)]
          by_cases h2b : s.val ≤ q - 1 ∧ q - 1 - s.val < u ∧ ¬(s.val < 2 ∧ q - 1 - s.val < 2 ∧ ¬(s.val = 1 ∧ q - 1 - s.val = 1))
          · rw [ite_eq_left_of_eq_true _ _ (eq_true h2b)]
            by_cases h2c : ri.val ≤ rem + 3 ∧ rem + 3 - ri.val < 3
            · exfalso; apply hgn; dsimp only [isGridNC, isCore]; omega
            · rw [ite_eq_right_of_eq_false _ _ (eq_false h2c)]
          · rw [ite_eq_right_of_eq_false _ _ (eq_false h2b)]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false h2a)]
      rw [hz1, hz2]; omega
  rw [finSum_congr hsplit_slice, finSum_add_fn]
  have hs1 := buildASMSRaw_grid_bd_sum hn hodd hu huw hq_le (by omega : rem < 5)
  rw [hs1, Int.zero_add]
  by_cases h2a : rem < 2 ∧ 1 ≤ q
  · simp only [h2a, ite_true]
    exact buildASMSRaw_grid_bd_sum hn hodd hu huw (by omega : q - 1 ≤ u - 1) (by omega : rem + 3 < 5)
  · simp only [h2a, ite_false]; exact finSum_zero_fn u _ (fun _ => rfl)

set_option maxHeartbeats 400000 in
private theorem buildASMS_block_bd {n r0 u : Nat} (hn : 21 ≤ n) (hodd : n % 2 = 1)
    (hr0_even : r0 % 2 = 0) (hr0_le : r0 ≤ genH0 n) (hu : 2 ≤ u) (huw : u ≤ genWGrid n)
    (hS_ge : 2 * genH0 n + 1 ≤ r0 + genH0 n + 3 * u - 1)
    (hS_ne : r0 + genH0 n + 3 * u - 1 ≠ 2 * genH0 n + 2) :
    let k := genH0 n + 3 * u - r0
    finSum k (fun di => buildASMSRaw n (r0 + di.val) (r0 + (k - 1 - di.val))) = 0 := by
  have ⟨hn_eq, _, ht3, hw5⟩ := gen_n_eq hn hodd
  have ⟨_, hh0_eq, _, _⟩ := genSpec_ok hn hodd
  have hp := genSpec_props hn hodd
  have hcas := genH0_cases hodd
  have hcsz : genCsz n = genH0 n + 6 := rfl
  let k := genH0 n + 3 * u - r0
  let S := r0 + genH0 n + 3 * u - 1
  have hgoal_eq : finSum k (fun di => buildASMSRaw n (r0 + di.val) (r0 + (k - 1 - di.val))) =
      finSum k (fun di => buildASMSRaw n (r0 + di.val) (S - (r0 + di.val))) := by
    apply finSum_congr; intro di; congr 1; omega
  show finSum k (fun di => buildASMSRaw n (r0 + di.val) (r0 + (k - 1 - di.val))) = 0
  rw [hgoal_eq]
  -- Partition each cell (i, S - i) into: Core, Strip P/Q, and Non-core 3x3 Grid!
  let isCore (i j : Nat) : Prop := i < genCsz n ∧ j < genCsz n ∧ ¬(genH0 n + 3 ≤ i ∧ genH0 n + 3 ≤ j)
  let isStripP (i j : Nat) : Prop := i < genH0 n ∧ genCsz n ≤ j
  let isStripQ (i j : Nat) : Prop := genCsz n ≤ i ∧ j < genH0 n
  let isGridNC (i j : Nat) : Prop := genH0 n ≤ i ∧ genH0 n ≤ j ∧ ¬isCore i j
  have hpart : ∀ di : Fin k,
      buildASMSRaw n (r0 + di.val) (S - (r0 + di.val)) =
      (if isCore (r0 + di.val) (S - (r0 + di.val)) then buildASMSRaw n (r0 + di.val) (S - (r0 + di.val)) else 0) +
      (if isStripP (r0 + di.val) (S - (r0 + di.val)) then buildASMSRaw n (r0 + di.val) (S - (r0 + di.val)) else 0) +
      (if isStripQ (r0 + di.val) (S - (r0 + di.val)) then buildASMSRaw n (r0 + di.val) (S - (r0 + di.val)) else 0) +
      (if isGridNC (r0 + di.val) (S - (r0 + di.val)) then buildASMSRaw n (r0 + di.val) (S - (r0 + di.val)) else 0) := by
    intro di
    by_cases h1 : isCore (r0 + di.val) (S - (r0 + di.val))
    · have h2 : ¬isStripP (r0 + di.val) (S - (r0 + di.val)) := by dsimp only [isCore, isStripP] at *; omega
      have h3 : ¬isStripQ (r0 + di.val) (S - (r0 + di.val)) := by dsimp only [isCore, isStripQ] at *; omega
      have h4 : ¬isGridNC (r0 + di.val) (S - (r0 + di.val)) := by dsimp only [isGridNC]; intro h; exact h.2.2 h1
      simp only [h1, h2, h3, h4, ite_true, ite_false, Int.add_zero, Int.zero_add]
    · by_cases h2 : isStripP (r0 + di.val) (S - (r0 + di.val))
      · have h3 : ¬isStripQ (r0 + di.val) (S - (r0 + di.val)) := by dsimp only [isStripP, isStripQ] at *; omega
        have h4 : ¬isGridNC (r0 + di.val) (S - (r0 + di.val)) := by dsimp only [isStripP, isGridNC] at *; omega
        simp only [h1, h2, h3, h4, ite_true, ite_false, Int.add_zero, Int.zero_add]
      · by_cases h3 : isStripQ (r0 + di.val) (S - (r0 + di.val))
        · have h4 : ¬isGridNC (r0 + di.val) (S - (r0 + di.val)) := by dsimp only [isStripQ, isGridNC] at *; omega
          simp only [h1, h2, h3, h4, ite_true, ite_false, Int.add_zero, Int.zero_add]
        · have h4 : isGridNC (r0 + di.val) (S - (r0 + di.val)) := by
            dsimp only [isCore, isStripP, isStripQ, isGridNC] at *; refine ⟨by omega, by omega, h1⟩
          simp only [h1, h2, h3, h4, ite_true, ite_false, Int.add_zero, Int.zero_add]
  rw [finSum_congr hpart, finSum_add_fn, finSum_add_fn, finSum_add_fn]
  -- Part A: Core sum = if S = 2*h0 + 4 then -3 else 0
  have hCore : finSum k (fun di => if isCore (r0 + di.val) (S - (r0 + di.val)) then buildASMSRaw n (r0 + di.val) (S - (r0 + di.val)) else 0) =
      if S = 2 * genH0 n + 4 then -3 else 0 := by
    by_cases hS11 : S < 2 * genH0 n + 11
    · have hbd := hp.bd_sum (S - (2 * genH0 n + 1)) (genLam n) (by omega) (by omega)
      dsimp only at hbd
      rw [hh0_eq] at hbd
      have hS_eq : 2 * genH0 n + 1 + (S - (2 * genH0 n + 1)) = S := by omega
      rw [hS_eq] at hbd
      -- Split finSum k into [r0 .. csz-1] + rest (all 0), and finSum csz into [0 .. r0-1] (all 0!) + [r0 .. csz-1]!
      have hcsz_eq : (genSpec n).csz = genCsz n := by unfold CoreSpec.csz genCsz; rw [hh0_eq]
      rw [hcsz_eq] at hbd
      have hk_ge : genCsz n - r0 ≤ k := by omega
      have hk_sp : k = (genCsz n - r0) + (k - (genCsz n - r0)) := by omega
      have h1 : finSum k (fun di => if isCore (r0 + di.val) (S - (r0 + di.val)) then buildASMSRaw n (r0 + di.val) (S - (r0 + di.val)) else 0) =
          finSum (genCsz n - r0) (fun di => if isCore (r0 + di.val) (S - (r0 + di.val)) then buildASMSRaw n (r0 + di.val) (S - (r0 + di.val)) else 0) := by
        have ha : finSum k (fun di => if isCore (r0 + di.val) (S - (r0 + di.val)) then buildASMSRaw n (r0 + di.val) (S - (r0 + di.val)) else 0) =
            finSum ((genCsz n - r0) + (k - (genCsz n - r0))) (fun di => if isCore (r0 + di.val) (S - (r0 + di.val)) then buildASMSRaw n (r0 + di.val) (S - (r0 + di.val)) else 0) := by
          exact finSum_cast hk_sp _ _ (fun _ => rfl)
        rw [ha, finSum_split (genCsz n - r0)]
        have htail : finSum (k - (genCsz n - r0)) (fun j => if isCore (r0 + (genCsz n - r0 + j.val)) (S - (r0 + (genCsz n - r0 + j.val))) then buildASMSRaw n (r0 + (genCsz n - r0 + j.val)) (S - (r0 + (genCsz n - r0 + j.val))) else 0) = 0 := by
          apply finSum_zero_fn; intro j
          have hf : ¬isCore (r0 + (genCsz n - r0 + j.val)) (S - (r0 + (genCsz n - r0 + j.val))) := by dsimp only [isCore]; omega
          rw [ite_eq_right_of_eq_false _ _ (eq_false hf)]
        rw [htail, Int.add_zero]
      have h2 : finSum (genCsz n) (fun i =>
          if i.val ≤ S ∧ S - i.val < genCsz n ∧ ¬(genH0 n + 3 ≤ i.val ∧ genH0 n + 3 ≤ S - i.val) then
            affEval ((genSpec n).coreAt i.val (S - i.val)) (genLam n)
          else 0) =
        finSum (genCsz n - r0) (fun di => if isCore (r0 + di.val) (S - (r0 + di.val)) then buildASMSRaw n (r0 + di.val) (S - (r0 + di.val)) else 0) := by
        have hc_sp : genCsz n = r0 + (genCsz n - r0) := by omega
        have hb : finSum (genCsz n) (fun i =>
            if i.val ≤ S ∧ S - i.val < genCsz n ∧ ¬(genH0 n + 3 ≤ i.val ∧ genH0 n + 3 ≤ S - i.val) then
              affEval ((genSpec n).coreAt i.val (S - i.val)) (genLam n)
            else 0) =
          finSum (r0 + (genCsz n - r0)) (fun i =>
            if i.val ≤ S ∧ S - i.val < genCsz n ∧ ¬(genH0 n + 3 ≤ i.val ∧ genH0 n + 3 ≤ S - i.val) then
              affEval ((genSpec n).coreAt i.val (S - i.val)) (genLam n)
            else 0) := finSum_cast hc_sp _ _ (fun _ => rfl)
        rw [hb, finSum_split r0 (genCsz n - r0)]
        have hhead : finSum r0 (fun i =>
            if i.val ≤ S ∧ S - i.val < genCsz n ∧ ¬(genH0 n + 3 ≤ i.val ∧ genH0 n + 3 ≤ S - i.val) then
              affEval ((genSpec n).coreAt i.val (S - i.val)) (genLam n)
            else 0) = 0 := by
          apply finSum_zero_fn; intro i
          have hf : ¬(i.val ≤ S ∧ S - i.val < genCsz n ∧ ¬(genH0 n + 3 ≤ i.val ∧ genH0 n + 3 ≤ S - i.val)) := by omega
          rw [ite_eq_right_of_eq_false _ _ (eq_false hf)]
        rw [hhead, Int.zero_add]
        apply finSum_congr; intro di
        by_cases hc : isCore (r0 + di.val) (S - (r0 + di.val))
        · have hc' : r0 + di.val ≤ S ∧ S - (r0 + di.val) < genCsz n ∧ ¬(genH0 n + 3 ≤ r0 + di.val ∧ genH0 n + 3 ≤ S - (r0 + di.val)) := by
            dsimp only [isCore] at hc; omega
          rw [ite_eq_left_of_eq_true _ _ (eq_true hc'), ite_eq_left_of_eq_true _ _ (eq_true hc)]
          exact (buildASMSRaw_core hn hodd hc.1 hc.2.1 hc.2.2).symm
        · have hc' : ¬(r0 + di.val ≤ S ∧ S - (r0 + di.val) < genCsz n ∧ ¬(genH0 n + 3 ≤ r0 + di.val ∧ genH0 n + 3 ≤ S - (r0 + di.val))) := by
            dsimp only [isCore] at hc; omega
          rw [ite_eq_right_of_eq_false _ _ (eq_false hc'), ite_eq_right_of_eq_false _ _ (eq_false hc)]
      rw [h1, ← h2, hbd]
      by_cases h4 : S = 2 * genH0 n + 4
      · have h3 : S - (2 * genH0 n + 1) = 3 := by omega
        rw [ite_eq_left_of_eq_true _ _ (eq_true h3), ite_eq_left_of_eq_true _ _ (eq_true h4)]
      · have h3 : S - (2 * genH0 n + 1) ≠ 3 := by omega
        rw [ite_eq_right_of_eq_false _ _ (eq_false h3), ite_eq_right_of_eq_false _ _ (eq_false h4)]
    · have hne4 : S ≠ 2 * genH0 n + 4 := by omega
      rw [ite_eq_right_of_eq_false _ _ (eq_false hne4)]
      apply finSum_zero_fn; intro di
      have hf : ¬isCore (r0 + di.val) (S - (r0 + di.val)) := by dsimp only [isCore]; omega
      rw [ite_eq_right_of_eq_false _ _ (eq_false hf)]
  clear hp
  -- Part B: Strip P + Strip Q = if S = 2*h0 + 4 then 3 else 0
  have hStrip :
      finSum k (fun di => if isStripP (r0 + di.val) (S - (r0 + di.val)) then buildASMSRaw n (r0 + di.val) (S - (r0 + di.val)) else 0) +
      finSum k (fun di => if isStripQ (r0 + di.val) (S - (r0 + di.val)) then buildASMSRaw n (r0 + di.val) (S - (r0 + di.val)) else 0) =
      if S = 2 * genH0 n + 4 then 3 else 0 := by
    -- Reverse the Q sum so index di pairs (r0 + di, S - (r0 + di)) with (S - (r0 + di), r0 + di)!
    have hQrev : finSum k (fun di => if isStripQ (r0 + di.val) (S - (r0 + di.val)) then buildASMSRaw n (r0 + di.val) (S - (r0 + di.val)) else 0) =
        finSum k (fun di => if isStripP (r0 + di.val) (S - (r0 + di.val)) then buildASMSRaw n (S - (r0 + di.val)) (r0 + di.val) else 0) := by
      rw [← finSum_rev k (fun di => if isStripQ (r0 + di.val) (S - (r0 + di.val)) then buildASMSRaw n (r0 + di.val) (S - (r0 + di.val)) else 0)]
      apply finSum_congr; intro di; dsimp only
      have ha : r0 + (k - 1 - di.val) = S - (r0 + di.val) := by omega
      have hb : S - (r0 + (k - 1 - di.val)) = r0 + di.val := by omega
      rw [hb, ha]
      by_cases h : isStripP (r0 + di.val) (S - (r0 + di.val))
      · have h' : isStripQ (S - (r0 + di.val)) (r0 + di.val) := ⟨h.2, h.1⟩
        rw [ite_eq_left_of_eq_true _ _ (eq_true h'), ite_eq_left_of_eq_true _ _ (eq_true h)]
      · have h' : ¬isStripQ (S - (r0 + di.val)) (r0 + di.val) := fun hq => h ⟨hq.2, hq.1⟩
        rw [ite_eq_right_of_eq_false _ _ (eq_false h'), ite_eq_right_of_eq_false _ _ (eq_false h)]
    rw [hQrev, ← finSum_add_fn]
    -- Split k = (genH0 n - r0) + 3*u; tail has r0 + di ≥ genH0 n so isStripP is false!
    have hk_sp : k = (genH0 n - r0) + 3 * u := by omega
    have h1 : finSum k (fun di =>
        (if isStripP (r0 + di.val) (S - (r0 + di.val)) then buildASMSRaw n (r0 + di.val) (S - (r0 + di.val)) else 0) +
        (if isStripP (r0 + di.val) (S - (r0 + di.val)) then buildASMSRaw n (S - (r0 + di.val)) (r0 + di.val) else 0)) =
      finSum ((genH0 n - r0) + 3 * u) (fun di =>
        (if isStripP (r0 + di.val) (S - (r0 + di.val)) then buildASMSRaw n (r0 + di.val) (S - (r0 + di.val)) else 0) +
        (if isStripP (r0 + di.val) (S - (r0 + di.val)) then buildASMSRaw n (S - (r0 + di.val)) (r0 + di.val) else 0)) := by
      exact finSum_cast hk_sp _ _ (fun _ => rfl)
    rw [h1, finSum_split (genH0 n - r0) (3 * u)]
    have htail : finSum (3 * u) (fun j =>
        (if isStripP (r0 + (genH0 n - r0 + j.val)) (S - (r0 + (genH0 n - r0 + j.val))) then buildASMSRaw n (r0 + (genH0 n - r0 + j.val)) (S - (r0 + (genH0 n - r0 + j.val))) else 0) +
        (if isStripP (r0 + (genH0 n - r0 + j.val)) (S - (r0 + (genH0 n - r0 + j.val))) then buildASMSRaw n (S - (r0 + (genH0 n - r0 + j.val))) (r0 + (genH0 n - r0 + j.val)) else 0)) = 0 := by
      apply finSum_zero_fn; intro j
      have hf : ¬isStripP (r0 + (genH0 n - r0 + j.val)) (S - (r0 + (genH0 n - r0 + j.val))) := by dsimp only [isStripP]; omega
      simp only [hf, ite_false, Int.add_zero]
    rw [htail, Int.add_zero]
    have hcongr : finSum (genH0 n - r0) (fun di =>
        (if isStripP (r0 + di.val) (S - (r0 + di.val)) then buildASMSRaw n (r0 + di.val) (S - (r0 + di.val)) else 0) +
        (if isStripP (r0 + di.val) (S - (r0 + di.val)) then buildASMSRaw n (S - (r0 + di.val)) (r0 + di.val) else 0)) =
      finSum (genH0 n - r0) (fun di =>
        if genCsz n ≤ S - (r0 + di.val) then buildASMSRaw n (r0 + di.val) (S - (r0 + di.val)) + buildASMSRaw n (S - (r0 + di.val)) (r0 + di.val) else 0) := by
      apply finSum_congr; intro di
      by_cases h : genCsz n ≤ S - (r0 + di.val)
      · have hp' : isStripP (r0 + di.val) (S - (r0 + di.val)) := ⟨by omega, h⟩
        simp only [h, hp', ite_true, ite_false, Int.add_zero]
      · have hp' : ¬isStripP (r0 + di.val) (S - (r0 + di.val)) := fun hx => h hx.2
        simp only [h, hp', ite_true, ite_false, Int.add_zero]
    rw [hcongr]
    exact strip_bd_total hn hodd hr0_even hr0_le hu huw hS_ge hS_ne
  -- Part C: Non-core 3x3 grid sum = 0 (from buildASMS_grid_backdiag)
  have hGrid : finSum k (fun di => if isGridNC (r0 + di.val) (S - (r0 + di.val)) then buildASMSRaw n (r0 + di.val) (S - (r0 + di.val)) else 0) = 0 :=
    buildASMS_grid_backdiag hn hodd hr0_le hu huw hS_ge
  rw [hCore, hGrid]
  omega


set_option maxHeartbeats 400000 in
theorem buildASMS_block_gms {n r0 u : Nat} (hn : 21 ≤ n) (hodd : n % 2 = 1)
    (hr0_even : r0 % 2 = 0) (hr0_le : r0 ≤ genH0 n) (hu : 2 ≤ u) (huw : u ≤ genWGrid n)
    (hS_ge : 2 * genH0 n + 1 ≤ r0 + genH0 n + 3 * u - 1)
    (hS_ne : r0 + genH0 n + 3 * u - 1 ≠ 2 * genH0 n + 2) :
    let k := genH0 n + 3 * u - r0
    IsGMSWith k (submatrix (buildASMS n) r0 r0 (by have ⟨hn_eq, _, _, _⟩ := gen_n_eq hn hodd; omega)
                                               (by have ⟨hn_eq, _, _, _⟩ := gen_n_eq hn hodd; omega)) 0 := by
  have ⟨hn_eq, _, ht3, hw5⟩ := gen_n_eq hn hodd
  have ⟨_, hh0_eq, _, _⟩ := genSpec_ok hn hodd
  have hp := genSpec_props hn hodd
  have hcas := genH0_cases hodd
  have hh0_even : genH0 n % 2 = 0 := by rcases hcas with ⟨_, h, _, _⟩ | ⟨_, h, _, _⟩ | ⟨_, h, _, _⟩ <;> omega
  have hcsz : genCsz n = genH0 n + 6 := rfl
  let k := genH0 n + 3 * u - r0
  refine ⟨?_, ?_, ?_, ?_⟩
  -- 1. Row sums = 0
  · intro di
    let i := r0 + di.val
    show finSum k (fun dj => buildASMSRaw n i (r0 + dj.val)) = 0
    by_cases hi_lt : i < genH0 n
    · -- Row i < h0: split [r0 .. csz-1] (core) + [csz .. h0+3*u-1] (u - 2 strip blocks of width 3)
      have hk_eq : k = (genCsz n - r0) + 3 * (u - 2) := by omega
      have h1 : finSum k (fun dj => buildASMSRaw n i (r0 + dj.val)) =
          finSum ((genCsz n - r0) + 3 * (u - 2)) (fun dj => buildASMSRaw n i (r0 + dj.val)) := by
        exact finSum_cast hk_eq _ _ (fun _ => rfl)
      rw [h1, finSum_split (genCsz n - r0) (3 * (u - 2))]
      have hcore_sum : finSum (genCsz n - r0) (fun dj => buildASMSRaw n i (r0 + dj.val)) = 0 := by
        have hcongr : finSum (genCsz n - r0) (fun dj => buildASMSRaw n i (r0 + dj.val)) =
            finSum ((genSpec n).csz - 2 * (r0 / 2)) (fun dj => affEval ((genSpec n).coreAt i (2 * (r0 / 2) + dj.val)) (genLam n)) := by
          have hlen : genCsz n - r0 = (genSpec n).csz - 2 * (r0 / 2) := by unfold CoreSpec.csz genCsz; rw [hh0_eq]; omega
          refine finSum_cast hlen _ _ (fun dj => ?_)
          have heq : r0 + dj.val = 2 * (r0 / 2) + dj.val := by omega
          rw [heq]; exact buildASMSRaw_core hn hodd (by omega) (by unfold CoreSpec.csz at *; rw [hh0_eq] at *; omega) (by omega)
        rw [hcongr]
        exact hp.row_sum (r0 / 2) i (genLam n) (by rw [hh0_eq]; omega) (by omega) (by rw [hh0_eq]; exact hi_lt)
      have hstrip_sum : finSum (3 * (u - 2)) (fun dj => buildASMSRaw n i (r0 + (genCsz n - r0 + dj.val))) = 0 := by
        apply finSum_blocks3 (u - 2)
        intro b
        have hcongr : finSum 3 (fun r => buildASMSRaw n i (r0 + (genCsz n - r0 + (3 * b.val + r.val)))) =
            finSum 3 (fun r => buildASMSRaw n i (genCsz n + 3 * b.val + r.val)) := by
          apply finSum_congr; intro r; congr 1; omega
        rw [hcongr]
        exact buildASMSRaw_stripP_row_sum hn hodd hi_lt (by unfold genWGrid at huw; omega)
      rw [hcore_sum, hstrip_sum]; omega
    · -- Row i ≥ h0: split [r0 .. h0-1] (pairs cancelling by antisymmetry) + u blocks of width 3 in 3x3 grid!
      have hk_eq : k = 2 * ((genH0 n - r0) / 2) + 3 * u := by omega
      have h1 : finSum k (fun dj => buildASMSRaw n i (r0 + dj.val)) =
          finSum (2 * ((genH0 n - r0) / 2) + 3 * u) (fun dj => buildASMSRaw n i (r0 + dj.val)) := by
        exact finSum_cast hk_eq _ _ (fun _ => rfl)
      rw [h1, finSum_split (2 * ((genH0 n - r0) / 2)) (3 * u)]
      have hleft : finSum (2 * ((genH0 n - r0) / 2)) (fun dj => buildASMSRaw n i (r0 + dj.val)) = 0 := by
        apply finSum_pairs ((genH0 n - r0) / 2)
        intro L
        let L' := r0 / 2 + L.val
        have hL'_lt : L' < genH0 n / 2 := by
          rcases hcas with ⟨_, hh, _, _⟩ | ⟨_, hh, _, _⟩ | ⟨_, hh, _, _⟩ <;> omega
        have hj0 : r0 + 2 * L.val = 2 * L' := by omega
        have hj1 : r0 + (2 * L.val + 1) = 2 * L' + 1 := by omega
        rw [hj0, hj1]
        by_cases hicsz : i < genCsz n
        · rw [buildASMSRaw_core hn hodd hicsz (by omega) (by omega),
              buildASMSRaw_core hn hodd hicsz (by omega) (by omega)]
          have hanti := hp.col_antisym L' i (by rw [hh0_eq]; exact hL'_lt) (by omega) (by unfold CoreSpec.csz; rw [hh0_eq]; exact hicsz)
          rw [hanti, affEval_neg]; omega
        · rw [buildASMSRaw_stripQ_antisym hn hodd hL'_lt (by omega) (by omega)]; omega
      have hright : finSum (3 * u) (fun dj => buildASMSRaw n i (r0 + (2 * ((genH0 n - r0) / 2) + dj.val))) = 0 := by
        apply finSum_blocks3 u
        intro b
        let s := (i - genH0 n) / 3
        let ri : Fin 3 := ⟨(i - genH0 n) % 3, by omega⟩
        have hcongr : finSum 3 (fun r => buildASMSRaw n i (r0 + (2 * ((genH0 n - r0) / 2) + (3 * b.val + r.val)))) =
            finSum 3 (fun r => buildASMSRaw n (genH0 n + 3 * s + ri.val) (genH0 n + 3 * b.val + r.val)) := by
          apply finSum_congr; intro r; congr 1 <;> ((try dsimp only [s, ri]); omega)
        rw [hcongr]
        exact (buildASMSRaw_grid_qmr hn hodd (by dsimp only [s, i, k] at *; have := di.isLt; omega) (by omega)).1 ri
      rw [hleft, hright]; omega
  -- 2. Column sums = 0
  · intro dj
    let j := r0 + dj.val
    show finSum k (fun di => buildASMSRaw n (r0 + di.val) j) = 0
    by_cases hj_lt : j < genH0 n
    · have hk_eq : k = (genCsz n - r0) + 3 * (u - 2) := by omega
      have h1 : finSum k (fun di => buildASMSRaw n (r0 + di.val) j) =
          finSum ((genCsz n - r0) + 3 * (u - 2)) (fun di => buildASMSRaw n (r0 + di.val) j) := by
        exact finSum_cast hk_eq _ _ (fun _ => rfl)
      rw [h1, finSum_split (genCsz n - r0) (3 * (u - 2))]
      have hcore_sum : finSum (genCsz n - r0) (fun di => buildASMSRaw n (r0 + di.val) j) = 0 := by
        have hcongr : finSum (genCsz n - r0) (fun di => buildASMSRaw n (r0 + di.val) j) =
            finSum ((genSpec n).csz - 2 * (r0 / 2)) (fun di => affEval ((genSpec n).coreAt (2 * (r0 / 2) + di.val) j) (genLam n)) := by
          have hlen : genCsz n - r0 = (genSpec n).csz - 2 * (r0 / 2) := by unfold CoreSpec.csz genCsz; rw [hh0_eq]; omega
          refine finSum_cast hlen _ _ (fun di => ?_)
          have heq : r0 + di.val = 2 * (r0 / 2) + di.val := by omega
          rw [heq]; exact buildASMSRaw_core hn hodd (by unfold CoreSpec.csz at *; rw [hh0_eq] at *; omega) (by omega) (by omega)
        rw [hcongr]
        exact hp.col_sum (r0 / 2) j (genLam n) (by rw [hh0_eq]; omega) (by omega) (by rw [hh0_eq]; exact hj_lt)
      have hstrip_sum : finSum (3 * (u - 2)) (fun di => buildASMSRaw n (r0 + (genCsz n - r0 + di.val)) j) = 0 := by
        apply finSum_blocks3 (u - 2)
        intro b
        have hcongr : finSum 3 (fun r => buildASMSRaw n (r0 + (genCsz n - r0 + (3 * b.val + r.val))) j) =
            finSum 3 (fun r => buildASMSRaw n (genCsz n + 3 * b.val + r.val) j) := by
          apply finSum_congr; intro r; congr 1; omega
        rw [hcongr]
        exact buildASMSRaw_stripQ_col_sum hn hodd hj_lt (by unfold genWGrid at huw; omega)
      rw [hcore_sum, hstrip_sum]; omega
    · have hk_eq : k = 2 * ((genH0 n - r0) / 2) + 3 * u := by omega
      have h1 : finSum k (fun di => buildASMSRaw n (r0 + di.val) j) =
          finSum (2 * ((genH0 n - r0) / 2) + 3 * u) (fun di => buildASMSRaw n (r0 + di.val) j) := by
        exact finSum_cast hk_eq _ _ (fun _ => rfl)
      rw [h1, finSum_split (2 * ((genH0 n - r0) / 2)) (3 * u)]
      have htop : finSum (2 * ((genH0 n - r0) / 2)) (fun di => buildASMSRaw n (r0 + di.val) j) = 0 := by
        apply finSum_pairs ((genH0 n - r0) / 2)
        intro L
        let L' := r0 / 2 + L.val
        have hL'_lt : L' < genH0 n / 2 := by
          rcases hcas with ⟨_, hh, _, _⟩ | ⟨_, hh, _, _⟩ | ⟨_, hh, _, _⟩ <;> omega
        have hi0 : r0 + 2 * L.val = 2 * L' := by omega
        have hi1 : r0 + (2 * L.val + 1) = 2 * L' + 1 := by omega
        rw [hi0, hi1]
        by_cases hjcsz : j < genCsz n
        · rw [buildASMSRaw_core hn hodd (by omega) hjcsz (by omega),
              buildASMSRaw_core hn hodd (by omega) hjcsz (by omega)]
          have hanti := hp.row_antisym L' j (by rw [hh0_eq]; exact hL'_lt) (by omega) (by unfold CoreSpec.csz; rw [hh0_eq]; exact hjcsz)
          rw [hanti, affEval_neg]; omega
        · rw [buildASMSRaw_stripP_antisym hn hodd hL'_lt (by omega) (by omega)]; omega
      have hbot : finSum (3 * u) (fun di => buildASMSRaw n (r0 + (2 * ((genH0 n - r0) / 2) + di.val)) j) = 0 := by
        apply finSum_blocks3 u
        intro b
        let v := (j - genH0 n) / 3
        let rj : Fin 3 := ⟨(j - genH0 n) % 3, by omega⟩
        have hcongr : finSum 3 (fun r => buildASMSRaw n (r0 + (2 * ((genH0 n - r0) / 2) + (3 * b.val + r.val))) j) =
            finSum 3 (fun r => buildASMSRaw n (genH0 n + 3 * b.val + r.val) (genH0 n + 3 * v + rj.val)) := by
          apply finSum_congr; intro r; congr 1 <;> ((try dsimp only [v, rj]); omega)
        rw [hcongr]
        exact (buildASMSRaw_grid_qmr hn hodd (by omega) (by dsimp only [v, j, k] at *; have := dj.isLt; omega)).2 rj
      rw [htop, hbot]; omega
  -- 3. Main diagonal sum = 0
  · show finSum k (fun di => buildASMSRaw n (r0 + di.val) (r0 + di.val)) = 0
    have hk_eq : k = 2 * ((genH0 n - r0) / 2) + 3 * u := by omega
    have h1 : finSum k (fun di => buildASMSRaw n (r0 + di.val) (r0 + di.val)) =
        finSum (2 * ((genH0 n - r0) / 2) + 3 * u) (fun di => buildASMSRaw n (r0 + di.val) (r0 + di.val)) := by
      exact finSum_cast hk_eq _ _ (fun _ => rfl)
    rw [h1, finSum_split (2 * ((genH0 n - r0) / 2)) (3 * u)]
    have htop : finSum (2 * ((genH0 n - r0) / 2)) (fun di => buildASMSRaw n (r0 + di.val) (r0 + di.val)) = 0 := by
      apply finSum_pairs ((genH0 n - r0) / 2)
      intro L
      let L' := r0 / 2 + L.val
      have hL'_lt : L' < genH0 n / 2 := by
        rcases hcas with ⟨_, hh, _, _⟩ | ⟨_, hh, _, _⟩ | ⟨_, hh, _, _⟩ <;> omega
      have hi0 : r0 + 2 * L.val = 2 * L' := by omega
      have hi1 : r0 + (2 * L.val + 1) = 2 * L' + 1 := by omega
      rw [hi0, hi1,
          buildASMSRaw_core hn hodd (by omega) (by omega) (by omega),
          buildASMSRaw_core hn hodd (by omega) (by omega) (by omega)]
      have hcd := hp.corner_diag L' (by rw [hh0_eq]; exact hL'_lt)
      rw [hcd, affEval_neg]; omega
    have hbot : finSum (3 * u) (fun di => buildASMSRaw n (r0 + (2 * ((genH0 n - r0) / 2) + di.val)) (r0 + (2 * ((genH0 n - r0) / 2) + di.val))) = 0 := by
      apply finSum_blocks3 u
      intro b
      have hcongr : finSum 3 (fun r => buildASMSRaw n (r0 + (2 * ((genH0 n - r0) / 2) + (3 * b.val + r.val))) (r0 + (2 * ((genH0 n - r0) / 2) + (3 * b.val + r.val)))) =
          finSum 3 (fun r => buildASMSRaw n (genH0 n + 3 * b.val + r.val) (genH0 n + 3 * b.val + r.val)) := by
        apply finSum_congr; intro r; congr 1 <;> omega
      rw [hcongr]
      exact buildASMSRaw_grid_md hn hodd (by omega)
    rw [htop, hbot]; omega
  -- 4. Back diagonal sum = 0
  · exact buildASMS_block_bd hn hodd hr0_even hr0_le hu huw hS_ge hS_ne

private theorem buildASMS_hasSubsquare_of_block {n r0 u k : Nat} (hn : 21 ≤ n) (hodd : n % 2 = 1)
    (hev : r0 % 2 = 0) (hle : r0 ≤ genH0 n) (hu : 2 ≤ u) (huw : u ≤ genWGrid n)
    (hSg : 2 * genH0 n + 1 ≤ r0 + genH0 n + 3 * u - 1)
    (hSn : r0 + genH0 n + 3 * u - 1 ≠ 2 * genH0 n + 2)
    (heq : genH0 n + 3 * u - r0 = k) :
    HasSubsquare n k (buildASMS n) := by
  have ⟨hn_eq, _, _, _⟩ := gen_n_eq hn hodd
  have hgms := buildASMS_block_gms hn hodd hev hle hu huw hSg hSn
  refine ⟨r0, r0, by omega, by omega, 0, ?_⟩
  subst heq; exact hgms

private theorem block_params_ge21 {n k h0 w : Nat}
    (hn_eq : n = h0 + 3 * w) (hw5 : 5 ≤ w) (hh0 : h0 = 6 ∨ h0 = 8 ∨ h0 = 10)
    (hk1 : 3 ≤ k) (hk2 : k ≤ n - 2) (hk3 : k ≠ 3) (hk4 : k ≠ 4) (hk5 : k ≠ 5) (hk7 : k ≠ 7) :
    ∃ r0 u, r0 % 2 = 0 ∧ r0 ≤ h0 ∧ 2 ≤ u ∧ u ≤ w ∧
      2 * h0 + 1 ≤ r0 + h0 + 3 * u - 1 ∧ r0 + h0 + 3 * u - 1 ≠ 2 * h0 + 2 ∧ h0 + 3 * u - r0 = k := by
  by_cases hkn3 : k = n - 3
  · exact ⟨0, w - 1, by omega, by omega, by omega, by omega, by rcases hh0 with rfl | rfl | rfl <;> omega, by rcases hh0 with rfl | rfl | rfl <;> omega, by omega⟩
  · by_cases hkn2 : 8 ≤ h0 ∧ k = n - 2
    · exact ⟨2, w, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
    · by_cases hkn5 : 8 ≤ h0 ∧ k = n - 5
      · exact ⟨2, w - 1, by omega, by omega, by omega, by omega, by rcases hh0 with rfl | rfl | rfl <;> omega, by rcases hh0 with rfl | rfl | rfl <;> omega, by omega⟩
      · by_cases hkn4 : h0 = 10 ∧ k = n - 4
        · exact ⟨4, w, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
        · by_cases hkn7 : h0 = 10 ∧ k = n - 7
          · exact ⟨4, w - 1, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
          · have hmod3 : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
            rcases hmod3 with hm | hm | hm
            · exact ⟨h0, k / 3, by rcases hh0 with rfl | rfl | rfl <;> omega, Nat.le_refl _, by omega, by rcases hh0 with rfl | rfl | rfl <;> omega, by omega, by omega, by omega⟩
            · exact ⟨h0 - 4, (k - 4) / 3, by rcases hh0 with rfl | rfl | rfl <;> omega, by omega, by omega, by rcases hh0 with rfl | rfl | rfl <;> omega, by rcases hh0 with rfl | rfl | rfl <;> omega, by rcases hh0 with rfl | rfl | rfl <;> omega, by rcases hh0 with rfl | rfl | rfl <;> omega⟩
            · exact ⟨h0 - 2, (k - 2) / 3, by rcases hh0 with rfl | rfl | rfl <;> omega, by omega, by omega, by rcases hh0 with rfl | rfl | rfl <;> omega, by rcases hh0 with rfl | rfl | rfl <;> omega, by rcases hh0 with rfl | rfl | rfl <;> omega, by rcases hh0 with rfl | rfl | rfl <;> omega⟩

private theorem buildASMS_hasSubsquare_block_ge21 {n k : Nat} (hn : 21 ≤ n) (hodd : n % 2 = 1)
    (hk1 : 3 ≤ k) (hk2 : k ≤ n - 2) (hk3 : k ≠ 3) (hk4 : k ≠ 4) (hk5 : k ≠ 5) (hk7 : k ≠ 7) :
    HasSubsquare n k (buildASMS n) := by
  have ⟨hn_eq, _, _, hw5⟩ := gen_n_eq hn hodd
  have hh0 : genH0 n = 6 ∨ genH0 n = 8 ∨ genH0 n = 10 := by
    rcases genH0_cases hodd with ⟨_, h, _, _⟩ | ⟨_, h, _, _⟩ | ⟨_, h, _, _⟩
    · left; exact h
    · right; left; exact h
    · right; right; exact h
  have ⟨r0, u, h1, h2, h3, h4, h5, h6, h7⟩ := block_params_ge21 hn_eq hw5 hh0 hk1 hk2 hk3 hk4 hk5 hk7
  exact buildASMS_hasSubsquare_of_block hn hodd h1 h2 h3 h4 h5 h6 h7

theorem exists_centered_asms_ge21 (n : Nat) (hn : 21 ≤ n) (hodd : n % 2 = 1) :
    ∃ M : Fin n → Fin n → Int, IsCenteredASMS n M := by
  have ⟨hn_eq, _, ht3, hw5⟩ := gen_n_eq hn hodd
  have ⟨_, hh0_eq, _, _⟩ := genSpec_ok hn hodd
  have hp := genSpec_props hn hodd
  have hcas := genH0_cases hodd
  have hh0_even : genH0 n % 2 = 0 := by rcases hcas with ⟨_, h, _, _⟩ | ⟨_, h, _, _⟩ | ⟨_, h, _, _⟩ <;> omega
  have hh0_ge6 : 6 ≤ genH0 n := by rcases hcas with ⟨_, h, _, _⟩ | ⟨_, h, _, _⟩ | ⟨_, h, _, _⟩ <;> omega
  have hh0_le10 : genH0 n ≤ 10 := by rcases hcas with ⟨_, h, _, _⟩ | ⟨_, h, _, _⟩ | ⟨_, h, _, _⟩ <;> omega
  clear hcas
  have hcsz : genCsz n = genH0 n + 6 := rfl
  refine ⟨buildASMS n, ?_, ?_⟩
  -- 1. IsCenteredMS n (buildASMS n)
  · refine ⟨?_, ?_⟩
    · have hfull := buildASMS_block_gms hn hodd (r0 := 0) (u := genWGrid n)
        (by omega) (by omega) (by omega) (Nat.le_refl _) (by omega) (by omega)
      have hk_eq : genH0 n + 3 * genWGrid n - 0 = n := by omega
      rcases hfull with ⟨hr, hc, hmd, hbd⟩
      refine ⟨fun i => ?_, fun j => ?_, ?_, ?_⟩
      · rw [← hr ⟨i.val, by omega⟩]
        exact finSum_cast hk_eq.symm _ _ (fun j => by unfold submatrix; congr 1 <;> apply Fin.ext <;> simp)
      · rw [← hc ⟨j.val, by omega⟩]
        exact finSum_cast hk_eq.symm _ _ (fun i => by unfold submatrix; congr 1 <;> apply Fin.ext <;> simp)
      · rw [← hmd]
        exact finSum_cast hk_eq.symm _ _ (fun i => by unfold submatrix; congr 1 <;> apply Fin.ext <;> simp)
      · rw [← hbd]
        exact finSum_cast hk_eq.symm _ _ (fun i => by unfold submatrix; congr 1 <;> apply Fin.ext <;> dsimp only <;> omega)
    · exact buildASMS_bijection hn hodd
  -- 2. HasSubsquare n k (buildASMS n) for all 3 ≤ k ≤ n - 2
  · intro k hk1 hk2
    by_cases hk3 : k = 3
    · subst hk3
      refine ⟨n - 6, n - 6, by omega, by omega, 0, ?_⟩
      have hT0 := makeM2_T0_gms (genM n)
      have heq : submatrix (k := 3) (buildASMS n) (n - 6) (n - 6) (by omega) (by omega) = makeM2 (tripleAt (genM n) 0) := by
        funext i j; exact buildASMSRaw_T0_M2 hn hodd i j
      rw [heq]; exact hT0
    · by_cases hk4 : k = 4
      · subst hk4
        refine ⟨genH0 n - 6, genH0 n - 6 + 7, by omega, by omega, 0, ?_⟩
        have hg4 := hp.gms4 (genLam n); rw [hh0_eq] at hg4
        have heq : submatrix (k := 4) (buildASMS n) (genH0 n - 6) (genH0 n - 6 + 7) (by omega) (by omega) =
            fun i j => affEval ((genSpec n).coreAt (genH0 n - 6 + i.val) (genH0 n - 6 + 7 + j.val)) (genLam n) := by
          funext i j; unfold submatrix buildASMS; dsimp only; exact buildASMSRaw_core hn hodd (by omega) (by omega) (by omega)
        rw [heq]; exact hg4
      · by_cases hk5 : k = 5
        · subst hk5
          refine ⟨genH0 n - 2, genH0 n - 2, by omega, by omega, 0, ?_⟩
          have hg5 := hp.gms5 (genLam n); rw [hh0_eq] at hg5
          have heq : submatrix (k := 5) (buildASMS n) (genH0 n - 2) (genH0 n - 2) (by omega) (by omega) =
              fun i j => affEval ((genSpec n).coreAt (genH0 n - 2 + i.val) (genH0 n - 2 + j.val)) (genLam n) := by
            funext i j; unfold submatrix buildASMS; dsimp only; exact buildASMSRaw_core hn hodd (by omega) (by omega) (by omega)
          rw [heq]; exact hg5
        · by_cases hk7 : k = 7
          · subst hk7
            refine ⟨genH0 n - 4, genH0 n - 4, by omega, by omega, 0, ?_⟩
            have hg7 := hp.gms7 (genLam n); rw [hh0_eq] at hg7
            have heq : submatrix (k := 7) (buildASMS n) (genH0 n - 4) (genH0 n - 4) (by omega) (by omega) =
                fun i j => affEval ((genSpec n).coreAt (genH0 n - 4 + i.val) (genH0 n - 4 + j.val)) (genLam n) := by
              funext i j; unfold submatrix buildASMS; dsimp only; exact buildASMSRaw_core hn hodd (by omega) (by omega) (by omega)
            rw [heq]; exact hg7
          · exact buildASMS_hasSubsquare_block_ge21 hn hodd hk1 hk2 hk3 hk4 hk5 hk7

end AbeASMS

/- ===== Module: AbeConjecture212.lean ===== -/
/-!
# Complete Formal Resolution of Abe (1994), Conjecture 2.12

**Conjecture 2.12** (G. Abe, *"Unsolved problems on magic squares"*, *Discrete Mathematics*
127(1–3), 1994, pp. 3–13, DOI: `10.1016/0012-365x(92)00462-z`):
For every odd integer `n ≥ 5`, there exists a normal magic square of order `n` over
`{1, 2, ..., n^2}` containing a contiguous general magic subsquare `GMS(k)` for every
integer `k` with `3 ≤ k ≤ n - 2` (an `ASMS(n)`).

This module combines:
1. Explicit verified centered `ASMS(n)` witnesses for all 8 small odd orders
   `n ∈ {5, 7, 9, 11, 13, 15, 17, 19}` (`ASMS_Small.lean`).
2. The unified general construction covering all odd `n ≥ 21` across all 9 odd residue
   classes modulo 18 (`ASMS_Langford.lean`, `ASMS_Blocks.lean`, `ASMS_Cores.lean`,
   `ASMS_CoreProps.lean`, `ASMS_General.lean`, `ASMS_Subsquares.lean`).
3. Shift equivalence `centered_to_normal_ASMS` (`ASMS_Defs.lean`) mapping centered
   `ASMS(n)` over `[-(n^2-1)/2, (n^2-1)/2]` to normal `ASMS(n)` over `[1, n^2]`.
-/

namespace AbeASMS

/-- **Centered form of Abe (1994), Conjecture 2.12**: for every odd `n ≥ 5`, there exists a
centered `ASMS(n)` over `[-(n^2 - 1)/2, (n^2 - 1)/2]`. -/
theorem abe_conjecture_2_12_centered :
    ∀ n : Nat, 5 ≤ n → n % 2 = 1 → ∃ M : Fin n → Fin n → Int, IsCenteredASMS n M := by
  intro n hn hodd
  by_cases h21 : 21 ≤ n
  · exact exists_centered_asms_ge21 n h21 hodd
  · have hsmall : n = 5 ∨ n = 7 ∨ n = 9 ∨ n = 11 ∨ n = 13 ∨ n = 15 ∨ n = 17 ∨ n = 19 := by omega
    rcases hsmall with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact exists_centered_asms_5
    · exact exists_centered_asms_7
    · exact exists_centered_asms_9
    · exact exists_centered_asms_11
    · exact exists_centered_asms_13
    · exact exists_centered_asms_15
    · exact exists_centered_asms_17
    · exact exists_centered_asms_19

/-- **Abe (1994), Conjecture 2.12**: for every odd integer `n ≥ 5`, there exists a normal
magic square `M` of order `n` over `{1, 2, ..., n^2}` containing a contiguous general magic
subsquare `GMS(k)` for every integer `k` with `3 ≤ k ≤ n - 2`. -/
theorem abe_conjecture_2_12 :
    ∀ n : Nat, 5 ≤ n → n % 2 = 1 → ∃ M : Fin n → Fin n → Int, IsNormalASMS n M := by
  intro n hn hodd
  obtain ⟨M, hM⟩ := abe_conjecture_2_12_centered n hn hodd
  exact ⟨fun i j => M i j + (((n * n + 1) / 2 : Nat) : Int), centered_to_normal_ASMS hodd hM⟩

end AbeASMS

#print axioms AbeASMS.abe_conjecture_2_12
