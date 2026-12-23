/-!
# Complete Disproof of Problem 15 from Drakakis (arXiv:1102.5727)

Konstantinos Drakakis, "Open problems in Costas arrays" (arXiv:1102.5727, Section 6.2, Problem 15):
  "Let a Costas array have the property that, if a blank row is added at the top,
   then any cyclic shift of the rows leads to a (non-square) array with the Costas property.
   Is such a Costas array necessarily a W_1^exp array?"

We disprove Problem 15 completely and unconditionally:
1. Exact Characterization (`blankRowShiftCostas_iff_distinctModDiffs`):
   A permutation `f : Fin n -> Fin n` has the blank-row cyclic-shift Costas property
   if and only if its vertical differences `f(i+k) - f(i)` are pairwise distinct modulo `n + 1`
   for every horizontal lag `k`.
2. Minimal symmetric counterexample at order `n = 3` (`f = (1, 3, 2)` in 1-indexed notation),
   where `n + 1 = 4` is composite so no `W_1^exp` array exists.
3. Symmetric counterexample at order `n = 6` (`f = (3, 6, 1, 5, 4, 2)` in 1-indexed notation),
   where `n + 1 = 7` IS prime (so `W_1^exp` arrays do exist), proving the conjecture fails
   even when restricted to prime orders `n + 1 = p`.
4. Counterexample at order `n = 8` (`f = (1, 6, 4, 7, 8, 3, 5, 2)` in 1-indexed notation),
   where neither `W_1^exp` (`n + 1 = 9` not prime) nor `G_2` (`n + 2 = 10` not a prime power) exists.
5. Infinite algebraic family: for EVERY prime `p >= 5` and primitive roots `a, b` of `F_p`,
   the Golomb `G_2(p, 1, a, b)` Costas array of order `n = p - 2` has the blank-row
   cyclic-shift Costas property, yet is NOT `W_1^exp` (since `n + 1 = p - 1 >= 4` is even).
-/

namespace CostasProblem15

/-! ## Section 1: Core Definitions -/

/-- A function `f : Fin n -> Fin n` is a permutation if it is injective and surjective. -/
def IsPermutation (n : Nat) (f : Fin n → Fin n) : Prop :=
  (∀ x y : Fin n, f x = f y → x = y) ∧ (∀ y : Fin n, ∃ x : Fin n, f x = y)

/-- Definition 1 (Eq. 3) of Drakakis (arXiv:1102.5727):
    A permutation `f : Fin n -> Fin n` has the Costas property iff equal horizontal
    lags `k` yield distinct vertical differences `f(i+k) - f(i)`. -/
def IsCostasPerm (n : Nat) (f : Fin n → Fin n) : Prop :=
  IsPermutation n f ∧
  ∀ (i j k : Nat) (hi : i < n) (hj : j < n) (hik : i + k < n) (hjk : j + k < n),
    ((f ⟨i + k, hik⟩).val : Int) - ((f ⟨i, hi⟩).val : Int) =
    ((f ⟨j + k, hjk⟩).val : Int) - ((f ⟨j, hj⟩).val : Int) →
    i = j ∨ k = 0

/-- Adding a blank row at the top (row 0 of an `(n+1) x n` array) places the dot
    of column `j` at row `(f j).val + 1`. Cyclically shifting the `n + 1` rows by `s`
    moves that dot to row `((f j).val + 1 + s) % (n + 1)`. -/
def shiftedRow (n : Nat) (f : Fin n → Fin n) (s : Nat) (j : Fin n) : Nat :=
  ((f j).val + 1 + s) % (n + 1)

/-- The `(n + 1) x n` array obtained after cyclic row shift `s` has the Costas property:
    all distance vectors between dots are distinct. Since there is one dot per column,
    this is equivalent to distinct vertical differences for each horizontal lag `k > 0`. -/
def ShiftedArrayIsCostas (n : Nat) (f : Fin n → Fin n) (s : Nat) : Prop :=
  ∀ (i j k : Nat) (hi : i < n) (hj : j < n) (hik : i + k < n) (hjk : j + k < n),
    (shiftedRow n f s ⟨i + k, hik⟩ : Int) - (shiftedRow n f s ⟨i, hi⟩ : Int) =
    (shiftedRow n f s ⟨j + k, hjk⟩ : Int) - (shiftedRow n f s ⟨j, hj⟩ : Int) →
    i = j ∨ k = 0

/-- Hypothesis of Problem 15 (Drakakis, arXiv:1102.5727, Section 6.2):
    `f` is a Costas permutation such that adding a blank row at the top and applying
    ANY cyclic shift of the rows produces a `(n + 1) x n` array with the Costas property. -/
def HasBlankRowShiftCostas (n : Nat) (f : Fin n → Fin n) : Prop :=
  IsCostasPerm n f ∧ ∀ s : Nat, ShiftedArrayIsCostas n f s

/-- Modular distinct-differences property modulo `n + 1`:
    for every lag `k > 0`, the differences `f(i+k) - f(i)` are pairwise distinct modulo `n + 1`. -/
def HasDistinctModDiffs (n : Nat) (f : Fin n → Fin n) : Prop :=
  ∀ (i j k : Nat) (hi : i < n) (hj : j < n) (hik : i + k < n) (hjk : j + k < n),
    (((f ⟨i + k, hik⟩).val : Int) - ((f ⟨i, hi⟩).val : Int)) % ((n + 1 : Nat) : Int) =
    (((f ⟨j + k, hjk⟩).val : Int) - ((f ⟨j, hj⟩).val : Int)) % ((n + 1 : Nat) : Int) →
    i = j ∨ k = 0

/-- Primality of a natural number. -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- Prime power predicate: `q = p ^ m` for a prime `p` and `m >= 1`. -/
def IsPrimePower (q : Nat) : Prop :=
  ∃ p m : Nat, IsPrime p ∧ 1 ≤ m ∧ q = p ^ m

/-- `a` is a primitive root modulo `p` (for prime `p`): `1 <= a < p` and the powers
    `a^0, a^1, ..., a^(p-2)` cover all nonzero residues `1, ..., p - 1` modulo `p`. -/
def IsPrimitiveRoot (p a : Nat) : Prop :=
  1 ≤ a ∧ a < p ∧
  ∀ y : Nat, 1 ≤ y → y < p → ∃ k : Nat, k < p - 1 ∧ a ^ k % p = y

/-- Theorem 1 of Drakakis (arXiv:1102.5727):
    Exponential Welch construction `W_1^exp(p, a, c)` of order `n = p - 1`,
    where `p = n + 1` is prime, `a` is a primitive root of `F_p`, `c < n`,
    and `f_1(j+1) = (f j).val + 1 = a ^ (j + c) mod p`. -/
def IsWelchExp (n : Nat) (f : Fin n → Fin n) : Prop :=
  IsPrime (n + 1) ∧
  ∃ (a c : Nat), IsPrimitiveRoot (n + 1) a ∧ c < n ∧
    ∀ j : Fin n, (f j).val + 1 = a ^ (j.val + c) % (n + 1)

/-! ## Section 2: Exact Characterization Theorem -/

private theorem shiftedRow_mod_sub (n : Nat) (f : Fin n → Fin n) (s : Nat) (u v : Fin n) :
    ((shiftedRow n f s u : Int) - (shiftedRow n f s v : Int)) % ((n + 1 : Nat) : Int) =
    (((f u).val : Int) - ((f v).val : Int)) % ((n + 1 : Nat) : Int) := by
  unfold shiftedRow
  have h1 : (((((f u).val + 1 + s) % (n + 1) : Nat) : Int)) =
      (((f u).val : Int) + 1 + (s : Int)) % ((n + 1 : Nat) : Int) := by
    rw [Int.natCast_emod, Int.natCast_add, Int.natCast_add]
    rfl
  have h2 : (((((f v).val + 1 + s) % (n + 1) : Nat) : Int)) =
      (((f v).val : Int) + 1 + (s : Int)) % ((n + 1 : Nat) : Int) := by
    rw [Int.natCast_emod, Int.natCast_add, Int.natCast_add]
    rfl
  rw [h1, h2]
  rw [Int.sub_emod, Int.emod_emod, Int.emod_emod, ← Int.sub_emod]
  congr 1
  omega

/-- Distinct differences modulo `n + 1` implies the standard Costas property. -/
theorem hasDistinctModDiffs_implies_costas (n : Nat) (f : Fin n → Fin n)
    (hf : IsPermutation n f) (hd : HasDistinctModDiffs n f) :
    IsCostasPerm n f := by
  refine ⟨hf, ?_⟩
  intro i j k hi hj hik hjk heq
  apply hd i j k hi hj hik hjk
  rw [heq]

/-- Distinct differences modulo `n + 1` implies every blank-row cyclic shift is Costas. -/
theorem hasDistinctModDiffs_implies_blankRowShiftCostas (n : Nat) (f : Fin n → Fin n)
    (hf : IsPermutation n f) (hd : HasDistinctModDiffs n f) :
    HasBlankRowShiftCostas n f := by
  refine ⟨hasDistinctModDiffs_implies_costas n f hf hd, ?_⟩
  intro s i j k hi hj hik hjk heq
  apply hd i j k hi hj hik hjk
  have h1 := shiftedRow_mod_sub n f s ⟨i + k, hik⟩ ⟨i, hi⟩
  have h2 := shiftedRow_mod_sub n f s ⟨j + k, hjk⟩ ⟨j, hj⟩
  rw [← h1, ← h2, heq]

/-- Key arithmetic lemma: for `m > 0`, `b1, a1, b2, a2 < m`, if `a1 - b1 ≡ a2 - b2 ≡ d (mod m)`
    with `1 <= d < m` and `b1 ≠ b2`, then either some cyclic shift `s` gives equal
    unwrapped differences `(a1+s)%m - (b1+s)%m = (a2+s)%m - (b2+s)%m`,
    or `a1 = b2 ∧ a2 = b1`. -/
private theorem cyclic_shift_collision_or_swap (m b1 a1 b2 a2 d : Nat)
    (hm : 0 < m) (hb1 : b1 < m) (ha1 : a1 < m) (hb2 : b2 < m) (ha2 : a2 < m)
    (hd1 : 1 ≤ d) (hdm : d < m) (hbne : b1 ≠ b2)
    (h1 : (b1 + d) % m = a1) (h2 : (b2 + d) % m = a2)
    (hno : ∀ s : Nat,
      (((a1 + s) % m : Nat) : Int) - (((b1 + s) % m : Nat) : Int) ≠
      (((a2 + s) % m : Nat) : Int) - (((b2 + s) % m : Nat) : Int)) :
    a1 = b2 ∧ a2 = b1 := by
  have eval_diff : ∀ b a s : Nat, b < m → a < m → (b + d) % m = a →
      (((a + s) % m : Nat) : Int) - (((b + s) % m : Nat) : Int) =
      if (b + s) % m + d < m then (d : Int) else (d : Int) - (m : Int) := by
    intro b a s hb ha hba
    have hmod : (a + s) % m = ((b + s) % m + d) % m := by
      rw [← hba]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [Nat.add_mod ((b + s) % m) d, Nat.mod_mod, ← Nat.add_mod]
      congr 1
      omega
    rw [hmod]
    split
    · next hlt =>
      rw [Nat.mod_eq_of_lt hlt]
      omega
    · next hge =>
      have hlt2 : (b + s) % m + d < 2 * m := by
        have := Nat.mod_lt (b + s) hm
        omega
      have hmod2 : ((b + s) % m + d) % m = (b + s) % m + d - m := by
        have h1' : (b + s) % m + d = ((b + s) % m + d - m) + m := by omega
        conv => lhs; rw [h1']
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hmod2]
      omega
  -- Shift 1: s1 = m - b1
  have hs1 : (b2 + (m - b1)) % m + d ≥ m := by
    apply Decidable.byContradiction
    intro hlt
    have hlt' : (b2 + (m - b1)) % m + d < m := by omega
    have e1 := eval_diff b1 a1 (m - b1) hb1 ha1 h1
    have e2 := eval_diff b2 a2 (m - b1) hb2 ha2 h2
    have h0 : (b1 + (m - b1)) % m = 0 := by
      have : b1 + (m - b1) = m := by omega
      rw [this, Nat.mod_self]
    have hlt1 : (b1 + (m - b1)) % m + d < m := by rw [h0]; omega
    simp only [hlt1, hlt', ↓reduceIte] at e1 e2
    exact hno (m - b1) (e1.trans e2.symm)
  -- Shift 2: s2 = m - b2
  have hs2 : (b1 + (m - b2)) % m + d ≥ m := by
    apply Decidable.byContradiction
    intro hlt
    have hlt' : (b1 + (m - b2)) % m + d < m := by omega
    have e1 := eval_diff b1 a1 (m - b2) hb1 ha1 h1
    have e2 := eval_diff b2 a2 (m - b2) hb2 ha2 h2
    have h0 : (b2 + (m - b2)) % m = 0 := by
      have : b2 + (m - b2) = m := by omega
      rw [this, Nat.mod_self]
    have hlt2 : (b2 + (m - b2)) % m + d < m := by rw [h0]; omega
    simp only [hlt2, hlt', ↓reduceIte] at e1 e2
    exact hno (m - b2) (e1.trans e2.symm)
  -- Helper: `(b + (m - a)) % m = m - d` when `(b + d) % m = a`
  have hshift_a : ∀ b a : Nat, b < m → a < m → (b + d) % m = a →
      (b + (m - a)) % m = m - d := by
    intro b a hb ha hba
    by_cases hlt : b + d < m
    · have ha_eq : a = b + d := by rw [← hba, Nat.mod_eq_of_lt hlt]
      have : b + (m - a) = m - d := by omega
      rw [this, Nat.mod_eq_of_lt (by omega)]
    · have ha_eq : a = b + d - m := by
        have h1' : b + d = (b + d - m) + m := by omega
        rw [← hba]
        conv => lhs; rw [h1']
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have : b + (m - a) = (m - d) + m := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  -- Shift 3: s3 = m - a1
  have hs3 : (b2 + (m - a1)) % m + d < m := by
    apply Decidable.byContradiction
    intro hge
    have e1 := eval_diff b1 a1 (m - a1) hb1 ha1 h1
    have e2 := eval_diff b2 a2 (m - a1) hb2 ha2 h2
    have h1' := hshift_a b1 a1 hb1 ha1 h1
    have hge1 : ¬ ((b1 + (m - a1)) % m + d < m) := by omega
    simp only [hge1, hge, ↓reduceIte] at e1 e2
    exact hno (m - a1) (e1.trans e2.symm)
  -- Shift 4: s4 = m - a2
  have hs4 : (b1 + (m - a2)) % m + d < m := by
    apply Decidable.byContradiction
    intro hge
    have e1 := eval_diff b1 a1 (m - a2) hb1 ha1 h1
    have e2 := eval_diff b2 a2 (m - a2) hb2 ha2 h2
    have h2' := hshift_a b2 a2 hb2 ha2 h2
    have hge2 : ¬ ((b2 + (m - a2)) % m + d < m) := by omega
    simp only [hge, hge2, ↓reduceIte] at e1 e2
    exact hno (m - a2) (e1.trans e2.symm)
  -- `(b2 + (m - b1)) % m + (b1 + (m - b2)) % m = m` since `b1 ≠ b2`.
  have hsum : (b2 + (m - b1)) % m + (b1 + (m - b2)) % m = m := by
    by_cases hlt : b1 < b2
    · have hA : (b2 + (m - b1)) % m = b2 - b1 := by
        have : b2 + (m - b1) = (b2 - b1) + m := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hB : (b1 + (m - b2)) % m = m - (b2 - b1) := by
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      omega
    · have hgt : b2 < b1 := by omega
      have hA : (b2 + (m - b1)) % m = m - (b1 - b2) := by
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      have hB : (b1 + (m - b2)) % m = b1 - b2 := by
        have : b1 + (m - b2) = (b1 - b2) + m := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
  -- Helper: `(x + (m - a)) % m = ((x + (m - b)) % m + (m - d)) % m` when `(b + d) % m = a`
  have hrel : ∀ x b a : Nat, x < m → b < m → a < m → (b + d) % m = a →
      (x + (m - a)) % m = ((x + (m - b)) % m + (m - d)) % m := by
    intro x b a hx hb ha hba
    rw [Nat.add_mod ((x + (m - b)) % m) (m - d), Nat.mod_mod, ← Nat.add_mod]
    by_cases hlt : b + d < m
    · have ha_eq : a = b + d := by rw [← hba, Nat.mod_eq_of_lt hlt]
      have : x + (m - b) + (m - d) = (x + (m - a)) + m := by omega
      rw [this, Nat.add_mod_right]
    · have ha_eq : a = b + d - m := by
        have h1' : b + d = (b + d - m) + m := by omega
        rw [← hba]
        conv => lhs; rw [h1']
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have : x + (m - b) + (m - d) = x + (m - a) := by omega
      rw [this]
  have hrel3 := hrel b2 b1 a1 hb2 hb1 ha1 h1
  have hrel4 := hrel b1 b2 a2 hb1 hb2 ha2 h2
  have hge3 : (b2 + (m - b1)) % m ≥ d := by
    apply Decidable.byContradiction
    intro hlt
    have hlt' : (b2 + (m - b1)) % m + (m - d) < m := by omega
    rw [hrel3, Nat.mod_eq_of_lt hlt'] at hs3
    omega
  have hge4 : (b1 + (m - b2)) % m ≥ d := by
    apply Decidable.byContradiction
    intro hlt
    have hlt' : (b1 + (m - b2)) % m + (m - d) < m := by omega
    rw [hrel4, Nat.mod_eq_of_lt hlt'] at hs4
    omega
  have hdiff1 : (b2 + (m - b1)) % m = d := by omega
  have hdiff2 : (b1 + (m - b2)) % m = d := by omega
  constructor
  · rw [← h1, ← hdiff1]
    rw [Nat.add_mod b1 ((b2 + (m - b1)) % m), Nat.mod_mod, ← Nat.add_mod]
    have : b1 + (b2 + (m - b1)) = b2 + m := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hb2]
  · rw [← h2, ← hdiff2]
    rw [Nat.add_mod b2 ((b1 + (m - b2)) % m), Nat.mod_mod, ← Nat.add_mod]
    have : b2 + (b1 + (m - b2)) = b1 + m := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hb1]

/-- Converse direction: if a permutation `f` has the blank-row cyclic-shift Costas property,
    then its vertical differences are pairwise distinct modulo `n + 1`. -/
theorem blankRowShiftCostas_implies_distinctModDiffs (n : Nat) (f : Fin n → Fin n)
    (h : HasBlankRowShiftCostas n f) :
    HasDistinctModDiffs n f := by
  obtain ⟨⟨hf, _⟩, hshifts⟩ := h
  intro i j k hi hj hik hjk hmod
  by_cases hk : k = 0
  · exact Or.inr hk
  by_cases hij : i = j
  · exact Or.inl hij
  exfalso
  let m := n + 1
  have hm : 0 < m := Nat.succ_pos n
  let b1 := (f ⟨i, hi⟩).val + 1
  let a1 := (f ⟨i + k, hik⟩).val + 1
  let b2 := (f ⟨j, hj⟩).val + 1
  let a2 := (f ⟨j + k, hjk⟩).val + 1
  have hb1 : b1 < m := Nat.succ_lt_succ (f ⟨i, hi⟩).isLt
  have ha1 : a1 < m := Nat.succ_lt_succ (f ⟨i + k, hik⟩).isLt
  have hb2 : b2 < m := Nat.succ_lt_succ (f ⟨j, hj⟩).isLt
  have ha2 : a2 < m := Nat.succ_lt_succ (f ⟨j + k, hjk⟩).isLt
  have hbne : b1 ≠ b2 := by
    intro heq
    have hval : (f ⟨i, hi⟩).val = (f ⟨j, hj⟩).val := by omega
    have hfin : f ⟨i, hi⟩ = f ⟨j, hj⟩ := Fin.ext hval
    have := hf.1 _ _ hfin
    exact hij (congrArg Fin.val this)
  have hane1 : a1 ≠ b1 := by
    intro heq
    have hval : (f ⟨i + k, hik⟩).val = (f ⟨i, hi⟩).val := by omega
    have hfin : f ⟨i + k, hik⟩ = f ⟨i, hi⟩ := Fin.ext hval
    have := hf.1 _ _ hfin
    have : i + k = i := congrArg Fin.val this
    omega
  let d := (a1 + m - b1) % m
  have hdm : d < m := Nat.mod_lt _ hm
  have hd1 : 1 ≤ d := by
    apply Decidable.byContradiction
    intro h0
    have hd0 : (a1 + m - b1) % m = 0 := by omega
    by_cases hlt : a1 < b1
    · rw [Nat.mod_eq_of_lt (by omega)] at hd0; omega
    · have : a1 + m - b1 = (a1 - b1) + m := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hd0
      omega
  have hd_eq1 : (b1 + d) % m = a1 := by
    show (b1 + (a1 + m - b1) % m) % m = a1
    rw [Nat.add_mod b1 ((a1 + m - b1) % m), Nat.mod_mod, ← Nat.add_mod]
    have : b1 + (a1 + m - b1) = a1 + m := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt ha1]
  have hd_eq2 : (b2 + d) % m = a2 := by
    have hdiff_eq : (a1 + m - b1) % m = (a2 + m - b2) % m := by
      have hm_int : (m : Int) = ((n + 1 : Nat) : Int) := rfl
      have hcast1 : (((a1 + m - b1) % m : Nat) : Int) =
          (((f ⟨i + k, hik⟩).val : Int) - ((f ⟨i, hi⟩).val : Int)) % (m : Int) := by
        have : ((a1 + m - b1 : Nat) : Int) = ((f ⟨i + k, hik⟩).val : Int) - ((f ⟨i, hi⟩).val : Int) + (m : Int) := by
          omega
        have h1' : (((a1 + m - b1) % m : Nat) : Int) = ((a1 + m - b1 : Nat) : Int) % (m : Int) := by omega
        rw [h1', this, Int.add_emod_right]
      have hcast2 : (((a2 + m - b2) % m : Nat) : Int) =
          (((f ⟨j + k, hjk⟩).val : Int) - ((f ⟨j, hj⟩).val : Int)) % (m : Int) := by
        have : ((a2 + m - b2 : Nat) : Int) = ((f ⟨j + k, hjk⟩).val : Int) - ((f ⟨j, hj⟩).val : Int) + (m : Int) := by
          omega
        have h2' : (((a2 + m - b2) % m : Nat) : Int) = ((a2 + m - b2 : Nat) : Int) % (m : Int) := by omega
        rw [h2', this, Int.add_emod_right]
      have h12 : (((a1 + m - b1) % m : Nat) : Int) = (((a2 + m - b2) % m : Nat) : Int) := by
        rw [hcast1, hcast2, hm_int]
        exact hmod
      exact Int.ofNat.inj h12
    show (b2 + (a1 + m - b1) % m) % m = a2
    rw [hdiff_eq]
    rw [Nat.add_mod b2 ((a2 + m - b2) % m), Nat.mod_mod, ← Nat.add_mod]
    have : b2 + (a2 + m - b2) = a2 + m := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt ha2]
  have hno : ∀ s : Nat,
      (((a1 + s) % m : Nat) : Int) - (((b1 + s) % m : Nat) : Int) ≠
      (((a2 + s) % m : Nat) : Int) - (((b2 + s) % m : Nat) : Int) := by
    intro s heq
    have := hshifts s i j k hi hj hik hjk heq
    rcases this with rfl | rfl
    · exact hij rfl
    · exact hk rfl
  have ⟨hswap1, hswap2⟩ := cyclic_shift_collision_or_swap m b1 a1 b2 a2 d
    hm hb1 ha1 hb2 ha2 hd1 hdm hbne hd_eq1 hd_eq2 hno
  have hfin1 : f ⟨i + k, hik⟩ = f ⟨j, hj⟩ := Fin.ext (by omega)
  have hfin2 : f ⟨j + k, hjk⟩ = f ⟨i, hi⟩ := Fin.ext (by omega)
  have heq1 : i + k = j := congrArg Fin.val (hf.1 _ _ hfin1)
  have heq2 : j + k = i := congrArg Fin.val (hf.1 _ _ hfin2)
  omega

/-- **Theorem 1 (Exact Characterization of Problem 15's Property):**
    For any permutation `f : Fin n -> Fin n`, adding a blank row at the top produces
    a Costas array under all cyclic row shifts if and only if all vertical differences
    for each horizontal lag `k` are distinct modulo `n + 1`. -/
theorem blankRowShiftCostas_iff_distinctModDiffs (n : Nat) (f : Fin n → Fin n)
    (hf : IsPermutation n f) :
    HasBlankRowShiftCostas n f ↔ HasDistinctModDiffs n f :=
  ⟨blankRowShiftCostas_implies_distinctModDiffs n f,
   hasDistinctModDiffs_implies_blankRowShiftCostas n f hf⟩

/-! ## Section 3: Concrete Counterexamples to Problem 15 -/

/-- Helper: build an `IsPermutation n f` proof from an involution `∀ j, f (f j) = j`. -/
private theorem isPermutation_of_invol {n : Nat} {f : Fin n → Fin n}
    (h : ∀ j : Fin n, f (f j) = j) : IsPermutation n f := by
  refine ⟨?_, ?_⟩
  · intro x y hxy
    have := congrArg f hxy
    rwa [h x, h y] at this
  · intro y
    exact ⟨f y, h y⟩

/-- Helper: build an `IsPermutation n f` proof from an explicit inverse `g`. -/
private theorem isPermutation_of_inv {n : Nat} {f g : Fin n → Fin n}
    (h1 : ∀ j : Fin n, g (f j) = j) (h2 : ∀ j : Fin n, f (g j) = j) :
    IsPermutation n f := by
  refine ⟨?_, ?_⟩
  · intro x y hxy
    have := congrArg g hxy
    rwa [h1 x, h1 y] at this
  · intro y
    exact ⟨g y, h2 y⟩

/-- Helper: reduce `HasDistinctModDiffs n f` to a finite `Fin n` check. -/
private theorem hasDistinctModDiffs_of_fin {n : Nat} {f : Fin n → Fin n}
    (h : ∀ (i j k : Fin n),
      (hik : i.val + k.val < n) → (hjk : j.val + k.val < n) →
      (((f ⟨i.val + k.val, hik⟩).val : Int) - ((f i).val : Int)) % ((n + 1 : Nat) : Int) =
      (((f ⟨j.val + k.val, hjk⟩).val : Int) - ((f j).val : Int)) % ((n + 1 : Nat) : Int) →
      i.val = j.val ∨ k.val = 0) :
    HasDistinctModDiffs n f := by
  intro i j k hi hj hik hjk heq
  have hk : k < n := by omega
  exact h ⟨i, hi⟩ ⟨j, hj⟩ ⟨k, hk⟩ hik hjk heq

/-- Minimal counterexample at order `n = 3`:
    1-indexed `(1, 3, 2)`, which is the symmetric Golomb array `G_2(5, 1, 2, 2)`. -/
def counterexample3 : Fin 3 → Fin 3
  | ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨1, _⟩ => ⟨2, by decide⟩
  | ⟨2, _⟩ => ⟨1, by decide⟩

theorem counterexample3_symmetric : ∀ j : Fin 3, counterexample3 (counterexample3 j) = j := by
  decide

theorem counterexample3_hasBlankRowShiftCostas : HasBlankRowShiftCostas 3 counterexample3 := by
  apply hasDistinctModDiffs_implies_blankRowShiftCostas 3 counterexample3
    (isPermutation_of_invol counterexample3_symmetric)
  apply hasDistinctModDiffs_of_fin
  decide

theorem not_isPrime_4 : ¬ IsPrime 4 := by
  intro ⟨_, hdiv⟩
  have h2 : 2 ∣ 4 := ⟨2, by decide⟩
  rcases hdiv 2 h2 with h | h <;> omega

theorem counterexample3_not_welchExp : ¬ IsWelchExp 3 counterexample3 := by
  intro ⟨hp, _⟩
  exact not_isPrime_4 hp

/-- **Theorem 2 (Minimal Counterexample, Order 3):**
    `f = (1, 3, 2)` is a symmetric Costas array of order 3 satisfying Problem 15's
    blank-row cyclic-shift property, yet it is NOT a `W_1^exp` array. -/
theorem problem15_disproved_n3 :
    ∃ f : Fin 3 → Fin 3,
      (∀ j : Fin 3, f (f j) = j) ∧
      HasBlankRowShiftCostas 3 f ∧
      ¬ IsWelchExp 3 f :=
  ⟨counterexample3, counterexample3_symmetric,
   counterexample3_hasBlankRowShiftCostas, counterexample3_not_welchExp⟩

/-- **Headline Theorem (Disproof of Drakakis Problem 15):**
    Not every Costas array with the blank-row cyclic-shift property is a `W_1^exp` array. -/
theorem problem15_disproved :
    ¬ (∀ (n : Nat) (f : Fin n → Fin n), HasBlankRowShiftCostas n f → IsWelchExp n f) := by
  intro hall
  exact counterexample3_not_welchExp (hall 3 counterexample3 counterexample3_hasBlankRowShiftCostas)

/-- Counterexample at order `n = 6`, where `n + 1 = 7` IS prime:
    1-indexed `(3, 6, 1, 5, 4, 2)`, which is a symmetric Lempel-Golomb `G_2(2, 3)` array. -/
def counterexample6 : Fin 6 → Fin 6
  | ⟨0, _⟩ => ⟨2, by decide⟩
  | ⟨1, _⟩ => ⟨5, by decide⟩
  | ⟨2, _⟩ => ⟨0, by decide⟩
  | ⟨3, _⟩ => ⟨4, by decide⟩
  | ⟨4, _⟩ => ⟨3, by decide⟩
  | ⟨5, _⟩ => ⟨1, by decide⟩

theorem isPrime_7 : IsPrime 7 := by
  refine ⟨by decide, ?_⟩
  intro d hd
  have hle : d ≤ 7 := Nat.le_of_dvd (by decide) hd
  rcases hd with ⟨k, hk⟩
  have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

theorem counterexample6_symmetric : ∀ j : Fin 6, counterexample6 (counterexample6 j) = j := by
  decide

theorem counterexample6_hasBlankRowShiftCostas : HasBlankRowShiftCostas 6 counterexample6 := by
  apply hasDistinctModDiffs_implies_blankRowShiftCostas 6 counterexample6
    (isPermutation_of_invol counterexample6_symmetric)
  apply hasDistinctModDiffs_of_fin
  decide

theorem counterexample6_not_welchExp : ¬ IsWelchExp 6 counterexample6 := by
  intro ⟨_, a, c, ⟨ha1, ha7, _⟩, hc, hval⟩
  have h0 : 3 = a ^ c % 7 := by
    have := hval ⟨0, by decide⟩
    rw [Nat.zero_add] at this
    exact this
  have h1 : 6 = a ^ (1 + c) % 7 := by
    have := hval ⟨1, by decide⟩
    exact this
  have h2 : 1 = a ^ (2 + c) % 7 := by
    have := hval ⟨2, by decide⟩
    exact this
  have hstep1 : a ^ (1 + c) % 7 = (a * (a ^ c % 7)) % 7 := by
    rw [Nat.add_comm 1 c, Nat.pow_succ, Nat.mul_comm, Nat.mul_mod]
    rw [Nat.mul_mod a (a ^ c % 7), Nat.mod_mod]
  have hstep2 : a ^ (2 + c) % 7 = (a * (a ^ (1 + c) % 7)) % 7 := by
    have : 2 + c = (1 + c) + 1 := by omega
    rw [this, Nat.pow_succ, Nat.mul_comm, Nat.mul_mod]
    rw [Nat.mul_mod a (a ^ (1 + c) % 7), Nat.mod_mod]
  rw [← h0, ← h1] at hstep1
  rw [← h1, ← h2] at hstep2
  -- Now `(a * 3) % 7 = 6` and `(a * 6) % 7 = 1` with `1 <= a < 7`, impossible.
  omega

/-- **Theorem 3 (Prime-Order Counterexample, Order 6, `p = 7`):**
    Even when restricted to orders `n` where `n + 1` is prime (so `W_1^exp` arrays exist),
    Problem 15 is false: `f = (3, 6, 1, 5, 4, 2)` is a symmetric counterexample at `n = 6`. -/
theorem problem15_disproved_prime_order :
    ¬ (∀ (n : Nat) (f : Fin n → Fin n),
        IsPrime (n + 1) → HasBlankRowShiftCostas n f → IsWelchExp n f) := by
  intro hall
  exact counterexample6_not_welchExp
    (hall 6 counterexample6 isPrime_7 counterexample6_hasBlankRowShiftCostas)

/-- Counterexample at order `n = 8`, where `n + 1 = 9` is not prime AND `n + 2 = 10`
    is not a prime power (so neither `W_1^exp` nor `G_2` arrays exist at order 8):
    1-indexed `(1, 6, 4, 7, 8, 3, 5, 2)`. -/
def counterexample8 : Fin 8 → Fin 8
  | ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨1, _⟩ => ⟨5, by decide⟩
  | ⟨2, _⟩ => ⟨3, by decide⟩
  | ⟨3, _⟩ => ⟨6, by decide⟩
  | ⟨4, _⟩ => ⟨7, by decide⟩
  | ⟨5, _⟩ => ⟨2, by decide⟩
  | ⟨6, _⟩ => ⟨4, by decide⟩
  | ⟨7, _⟩ => ⟨1, by decide⟩

def counterexample8_inv : Fin 8 → Fin 8
  | ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨1, _⟩ => ⟨7, by decide⟩
  | ⟨2, _⟩ => ⟨5, by decide⟩
  | ⟨3, _⟩ => ⟨2, by decide⟩
  | ⟨4, _⟩ => ⟨6, by decide⟩
  | ⟨5, _⟩ => ⟨1, by decide⟩
  | ⟨6, _⟩ => ⟨3, by decide⟩
  | ⟨7, _⟩ => ⟨4, by decide⟩

theorem counterexample8_isPerm : IsPermutation 8 counterexample8 :=
  isPermutation_of_inv (by decide : ∀ j : Fin 8, counterexample8_inv (counterexample8 j) = j)
                       (by decide : ∀ j : Fin 8, counterexample8 (counterexample8_inv j) = j)

theorem counterexample8_hasBlankRowShiftCostas : HasBlankRowShiftCostas 8 counterexample8 := by
  apply hasDistinctModDiffs_implies_blankRowShiftCostas 8 counterexample8 counterexample8_isPerm
  apply hasDistinctModDiffs_of_fin
  decide

theorem not_isPrime_9 : ¬ IsPrime 9 := by
  intro ⟨_, hdiv⟩
  rcases hdiv 3 ⟨3, by decide⟩ with h | h <;> omega

theorem counterexample8_not_welchExp : ¬ IsWelchExp 8 counterexample8 := by
  intro ⟨hp, _⟩
  exact not_isPrime_9 hp

theorem not_isPrimePower_10 : ¬ IsPrimePower 10 := by
  intro ⟨p, m, ⟨hp2, hpdiv⟩, hm1, heq⟩
  have hpdvd : p ∣ 10 := by
    match m with
    | 0 => omega
    | m' + 1 =>
      rw [heq, Nat.pow_succ, Nat.mul_comm]
      exact ⟨p ^ m', rfl⟩
  have hple : p ≤ 10 := Nat.le_of_dvd (by decide) hpdvd
  have h2or5 : p = 2 ∨ p = 5 := by
    have : p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 ∨ p = 8 ∨ p = 9 ∨ p = 10 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · rcases hpdvd with ⟨k, hk⟩; omega
    · rcases hpdiv 2 ⟨2, by decide⟩ with h | h <;> omega
    · exact Or.inr rfl
    · rcases hpdiv 2 ⟨3, by decide⟩ with h | h <;> omega
    · rcases hpdvd with ⟨k, hk⟩; omega
    · rcases hpdiv 2 ⟨4, by decide⟩ with h | h <;> omega
    · rcases hpdiv 3 ⟨3, by decide⟩ with h | h <;> omega
    · rcases hpdiv 2 ⟨5, by decide⟩ with h | h <;> omega
  rcases h2or5 with rfl | rfl
  · match m with
    | 0 => omega
    | 1 | 2 | 3 => simp at heq
    | m' + 4 =>
      have h16 : 16 ≤ 2 ^ (m' + 4) := by
        calc 16 = 2 ^ 4 := by decide
          _ ≤ 2 ^ (m' + 4) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
  · match m with
    | 0 => omega
    | 1 => simp at heq
    | m' + 2 =>
      have h25 : 25 ≤ 5 ^ (m' + 2) := by
        calc 25 = 5 ^ 2 := by decide
          _ ≤ 5 ^ (m' + 2) := Nat.pow_le_pow_right (by decide) (by omega)
      omega

/-- **Theorem 4 (Counterexample Outside Both `W_1^exp` and `G_2`, Order 8):**
    At order `n = 8`, neither `W_1^exp` nor `G_2` arrays exist, yet `counterexample8`
    satisfies Problem 15's blank-row cyclic-shift property. -/
theorem problem15_disproved_neither_W1_nor_G2_n8 :
    ∃ f : Fin 8 → Fin 8,
      HasBlankRowShiftCostas 8 f ∧ ¬ IsWelchExp 8 f ∧ ¬ IsPrimePower (8 + 2) :=
  ⟨counterexample8, counterexample8_hasBlankRowShiftCostas,
   counterexample8_not_welchExp, not_isPrimePower_10⟩

/-! ## Section 4: General Algebraic Family (Golomb `G_2` over `F_p` for all primes `p >= 5`) -/

/-- Prime divisibility of a product (Euclid's lemma). -/
private theorem prime_dvd_mul {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · right
    have hgcd : Nat.gcd p a = 1 := by
      have hdvd : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
      rcases hp.2 _ hdvd with h1 | h2
      · exact h1
      · exfalso; exact ha (h2 ▸ Nat.gcd_dvd_right p a)
    exact Nat.Coprime.dvd_of_dvd_mul_left hgcd h

/-- Modular additive cancellation in `Nat`. -/
private theorem add_mod_cancel_left {m c x y : Nat}
    (h : (c + x) % m = (c + y) % m) : x % m = y % m := by
  have hm : m = 0 ∨ 0 < m := Nat.eq_zero_or_pos m
  rcases hm with rfl | hpos
  · simp at h; simp [h]
  · have h1 : (c % m + x % m) % m = (c % m + y % m) % m := by
      rw [← Nat.add_mod, ← Nat.add_mod]; exact h
    have hc := Nat.mod_lt c hpos
    have hx := Nat.mod_lt x hpos
    have hy := Nat.mod_lt y hpos
    have hreduce : ∀ u : Nat, u < m → (c % m + u) % m = if c % m + u < m then c % m + u else c % m + u - m := by
      intro u hu
      split
      · next hlt => exact Nat.mod_eq_of_lt hlt
      · next hge =>
        have hEq : c % m + u = (c % m + u - m) + m := by omega
        conv => lhs; rw [hEq]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hreduce (x % m) hx, hreduce (y % m) hy] at h1
    split at h1 <;> split at h1 <;> omega

/-- Cancellation modulo a prime `p`. -/
private theorem prime_mul_cancel {p c x y : Nat} (hp : IsPrime p)
    (hc : c % p ≠ 0) (heq : (c * x) % p = (c * y) % p) :
    x % p = y % p := by
  have h1 : x % p ≤ y % p ∨ y % p ≤ x % p := Nat.le_total _ _
  have hsub : ∀ u v : Nat, u ≤ v → (c * u) % p = (c * v) % p → u % p = v % p := by
    intro u v huv hcv
    have hdvd : p ∣ c * (v - u) := by
      have hmul : c * v = c * u + c * (v - u) := by
        rw [← Nat.mul_add, Nat.add_sub_of_le huv]
      have hmod : (c * u + c * (v - u)) % p = (c * u + 0) % p := by
        rw [Nat.add_zero, ← hmul, hcv]
      have hzero : (c * (v - u)) % p = 0 := by
        have := add_mod_cancel_left hmod
        rwa [Nat.zero_mod] at this
      exact Nat.dvd_of_mod_eq_zero hzero
    rcases prime_dvd_mul hp hdvd with hpc | hpvu
    · exact absurd (Nat.mod_eq_zero_of_dvd hpc) hc
    · rcases hpvu with ⟨q, hq⟩
      have hv : v = u + p * q := by omega
      rw [hv, Nat.add_mul_mod_self_left]
  rcases h1 with hle | hle
  · have hcu : (c * (x % p)) % p = (c * (y % p)) % p := by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      rw [Nat.mul_mod c (y % p), Nat.mod_mod, ← Nat.mul_mod]
      exact heq
    have := hsub (x % p) (y % p) hle hcu
    rwa [Nat.mod_mod, Nat.mod_mod] at this
  · have hcu : (c * (y % p)) % p = (c * (x % p)) % p := by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      rw [Nat.mul_mod c (x % p), Nat.mod_mod, ← Nat.mul_mod]
      exact heq.symm
    have := hsub (y % p) (x % p) hle hcu
    rw [Nat.mod_mod, Nat.mod_mod] at this
    exact this.symm

/-- Powers of a primitive root are never `0 mod p`. -/
private theorem pow_mod_ne_zero {p a k : Nat} (hp : IsPrime p) (ha1 : 1 ≤ a) (hap : a < p) :
    a ^ k % p ≠ 0 := by
  induction k with
  | zero =>
    have hp2 := hp.1
    simp [Nat.mod_eq_of_lt (by omega : 1 < p)]
  | succ k ih =>
    intro h0
    have hdvd : p ∣ a ^ k * a := Nat.dvd_of_mod_eq_zero (by rwa [Nat.pow_succ] at h0)
    rcases prime_dvd_mul hp hdvd with h1 | h2
    · exact ih (Nat.mod_eq_zero_of_dvd h1)
    · have := Nat.le_of_dvd (by omega) h2
      omega

/-- A primitive root `a` modulo prime `p` has injective powers on `{0, ..., p - 2}`. -/
private theorem primRoot_pow_inj {p a k1 k2 : Nat} (hp : IsPrime p)
    (ha : IsPrimitiveRoot p a) (hk1 : k1 < p - 1) (hk2 : k2 < p - 1)
    (heq : a ^ k1 % p = a ^ k2 % p) : k1 = k2 := by
  apply Decidable.byContradiction
  intro hne
  have hlt : ∀ u v : Nat, u < v → v < p - 1 → a ^ u % p = a ^ v % p → False := by
    intro u v huv hv huv_eq
    let d := v - u
    have hd_pos : 0 < d := by omega
    have hd_lt : d < p - 1 := by omega
    have had : a ^ d % p = 1 := by
      have hmul : (a ^ u * a ^ d) % p = (a ^ u * 1) % p := by
        rw [← Nat.pow_add, Nat.add_sub_of_le (by omega : u ≤ v), Nat.mul_one]
        exact huv_eq.symm
      have hau : a ^ u % p ≠ 0 := pow_mod_ne_zero hp ha.1 ha.2.1
      have := prime_mul_cancel hp hau hmul
      have hp2 := hp.1
      rwa [Nat.mod_eq_of_lt (by omega : 1 < p)] at this
    have hper : ∀ k : Nat, a ^ k % p = a ^ (k % d) % p := by
      intro k
      have hk_eq : k = d * (k / d) + k % d := (Nat.div_add_mod k d).symm
      conv => lhs; rw [hk_eq, Nat.pow_add, Nat.pow_mul]
      rw [Nat.mul_mod, Nat.pow_mod, had]
      have h1pow : 1 ^ (k / d) = 1 := Nat.one_pow _
      rw [h1pow]
      have hp2 := hp.1
      rw [Nat.mod_eq_of_lt (by omega : 1 < p), Nat.one_mul, Nat.mod_mod]
    have hex : ∀ y : Fin (p - 1), ∃ r : Fin d, a ^ r.val % p = y.val + 1 := by
      intro y
      obtain ⟨k, _, hk⟩ := ha.2.2 (y.val + 1) (by omega) (by omega)
      refine ⟨⟨k % d, Nat.mod_lt k hd_pos⟩, ?_⟩
      rw [← hper k, hk]
    let g : Fin (p - 1) → Fin d := fun y => Classical.choose (hex y)
    have hg_inj : ∀ y1 y2 : Fin (p - 1), g y1 = g y2 → y1 = y2 := by
      intro y1 y2 hgy
      have h1' := Classical.choose_spec (hex y1)
      have h2' := Classical.choose_spec (hex y2)
      have : y1.val + 1 = y2.val + 1 := by
        rw [← h1', ← h2']
        exact congrArg (fun r : Fin d => a ^ r.val % p) hgy
      exact Fin.ext (by omega)
    have no_inj : ∀ (m n : Nat), m < n →
        ∀ (φ : Fin n → Fin m), ¬ (∀ x y : Fin n, φ x = φ y → x = y) := by
      intro m
      induction m with
      | zero =>
        intro n hn φ _
        exact Fin.elim0 (φ ⟨0, hn⟩)
      | succ m ih =>
        intro n hn φ hφ
        match n with
        | 0 => omega
        | n' + 1 =>
          let last : Fin (n' + 1) := ⟨n', Nat.lt_succ_self n'⟩
          let ψ : Fin n' → Fin m := fun i =>
            let v := φ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
            if hlt_v : v.val < (φ last).val then
              ⟨v.val, by omega⟩
            else
              ⟨v.val - 1, by
                have hne_v : v ≠ φ last := fun heq => by
                  have := hφ _ _ heq
                  have : i.val = n' := congrArg Fin.val this
                  omega
                have hne_val : v.val ≠ (φ last).val := fun hv => hne_v (Fin.ext hv)
                omega⟩
          apply ih n' (by omega) ψ
          intro i j hij
          dsimp only [ψ] at hij
          split at hij <;> split at hij
          · next hi_lt hj_lt =>
            have hval : (φ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val =
                        (φ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).val := by
              exact Fin.mk.inj hij
            have hEq := hφ _ _ (Fin.ext hval)
            have hval_ij : i.val = j.val := Fin.mk.inj hEq
            exact Fin.ext hval_ij
          · next hi_lt hj_ge =>
            have hval : (φ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val =
                        (φ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).val - 1 := Fin.mk.inj hij
            have hne_j : (φ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).val ≠ (φ last).val := by
              intro hv
              have hEq := hφ _ _ (Fin.ext hv)
              have : j.val = n' := Fin.mk.inj hEq
              omega
            omega
          · next hi_ge hj_lt =>
            have hval : (φ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val - 1 =
                        (φ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).val := Fin.mk.inj hij
            have hne_i : (φ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val ≠ (φ last).val := by
              intro hv
              have hEq := hφ _ _ (Fin.ext hv)
              have : i.val = n' := Fin.mk.inj hEq
              omega
            omega
          · next hi_ge hj_ge =>
            have hval : (φ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val - 1 =
                        (φ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).val - 1 := Fin.mk.inj hij
            have hne_i : (φ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val ≠ (φ last).val := by
              intro hv
              have hEq := hφ _ _ (Fin.ext hv)
              have : i.val = n' := Fin.mk.inj hEq
              omega
            have hne_j : (φ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).val ≠ (φ last).val := by
              intro hv
              have hEq := hφ _ _ (Fin.ext hv)
              have : j.val = n' := Fin.mk.inj hEq
              omega
            have hval' : (φ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val =
                         (φ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).val := by omega
            have hEq := hφ _ _ (Fin.ext hval')
            have hval_ij : i.val = j.val := Fin.mk.inj hEq
            exact Fin.ext hval_ij
    exact no_inj d (p - 1) hd_lt g hg_inj
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact hlt k1 k2 h hk2 heq
  · exact hlt k2 k1 h hk1 heq.symm

/-- Fermat's Little Theorem for a primitive root `a`: `a ^ (p - 1) % p = 1`. -/
private theorem primRoot_pow_p_sub_one {p a : Nat} (hp : IsPrime p) (ha : IsPrimitiveRoot p a) :
    a ^ (p - 1) % p = 1 := by
  have hne0 : a ^ (p - 1) % p ≠ 0 := pow_mod_ne_zero hp ha.1 ha.2.1
  have hlt : a ^ (p - 1) % p < p := Nat.mod_lt _ (by have := hp.1; omega)
  obtain ⟨k, hk, hkeq⟩ := ha.2.2 (a ^ (p - 1) % p) (by omega) hlt
  by_cases hk0 : k = 0
  · subst hk0
    have hp2 := hp.1
    rw [Nat.pow_zero, Nat.mod_eq_of_lt (by omega : 1 < p)] at hkeq
    exact hkeq.symm
  · exfalso
    let d := p - 1 - k
    have hd_pos : 0 < d := by omega
    have hd_lt : d < p - 1 := by omega
    have hmul : (a ^ k * a ^ d) % p = (a ^ k * 1) % p := by
      rw [← Nat.pow_add, Nat.add_sub_of_le (by omega : k ≤ p - 1), Nat.mul_one]
      exact hkeq.symm
    have hcancel := prime_mul_cancel hp (pow_mod_ne_zero hp ha.1 ha.2.1) hmul
    have hp2 := hp.1
    rw [Nat.mod_eq_of_lt (by omega : 1 < p)] at hcancel
    have h0 : a ^ 0 % p = 1 := by rw [Nat.pow_zero, Nat.mod_eq_of_lt (by omega : 1 < p)]
    have := primRoot_pow_inj hp ha hd_lt (by omega : 0 < p - 1) (hcancel.trans h0.symm)
    omega

/-- Periodicity of powers of a primitive root modulo `p - 1`. -/
private theorem primRoot_pow_mod {p a e : Nat} (hp : IsPrime p) (ha : IsPrimitiveRoot p a) :
    a ^ e % p = a ^ (e % (p - 1)) % p := by
  have hp2 := hp.1
  have he : e = (p - 1) * (e / (p - 1)) + e % (p - 1) := (Nat.div_add_mod e (p - 1)).symm
  conv => lhs; rw [he, Nat.pow_add, Nat.pow_mul]
  rw [Nat.mul_mod, Nat.pow_mod, primRoot_pow_p_sub_one hp ha, Nat.one_pow,
      Nat.mod_eq_of_lt (by omega : 1 < p), Nat.one_mul, Nat.mod_mod]

/-- For any odd prime `p >= 5`, `(p - 2) + 1 = p - 1` is even and `>= 4`, hence NOT prime. -/
private theorem not_isPrime_p_sub_one {p : Nat} (hp : IsPrime p) (hp5 : 5 ≤ p) :
    ¬ IsPrime (p - 1) := by
  intro ⟨_, hdiv⟩
  have hp_odd : p % 2 = 1 := by
    apply Decidable.byContradiction
    intro heven
    have h2 : 2 ∣ p := Nat.dvd_of_mod_eq_zero (by omega)
    rcases hp.2 2 h2 with h | h <;> omega
  have h2dvd : 2 ∣ p - 1 := Nat.dvd_of_mod_eq_zero (by omega)
  rcases hdiv 2 h2dvd with h | h <;> omega

/-- **Theorem 5 (General Algebraic Family: Golomb `G_2` over `F_p` for every prime `p >= 5`):**
    For every prime `p >= 5`, any primitive roots `a, b` of `F_p`, and any function
    `f : Fin (p - 2) -> Fin (p - 2)` satisfying the Golomb `G_2(p, 1, a, b)` equation
      `(a ^ ((f j).val + 1) + b ^ (j.val + 1)) % p = 1`,
    `f` is a Costas permutation of order `n = p - 2` satisfying Problem 15's blank-row
    cyclic-shift property, yet `f` is NOT a `W_1^exp` array. -/
theorem golombG2_prime_refutes_problem15 (p a b : Nat)
    (hp : IsPrime p) (hp5 : 5 ≤ p)
    (ha : IsPrimitiveRoot p a) (hb : IsPrimitiveRoot p b)
    (f : Fin (p - 2) → Fin (p - 2))
    (hf_eq : ∀ j : Fin (p - 2), (a ^ ((f j).val + 1) + b ^ (j.val + 1)) % p = 1) :
    HasBlankRowShiftCostas (p - 2) f ∧ ¬ IsWelchExp (p - 2) f := by
  have hp2 : 2 ≤ p := hp.1
  have hnm : p - 2 + 1 = p - 1 := by omega
  -- Step 1: `f` is injective and surjective.
  have hf_inj : ∀ j1 j2 : Fin (p - 2), f j1 = f j2 → j1 = j2 := by
    intro j1 j2 hfj
    have h1 := hf_eq j1
    have h2 := hf_eq j2
    rw [hfj] at h1
    have hbeq := add_mod_cancel_left (h1.trans h2.symm)
    have := primRoot_pow_inj hp hb (by omega) (by omega) hbeq
    exact Fin.ext (by omega)
  have hf_surj : ∀ y : Fin (p - 2), ∃ j : Fin (p - 2), f j = y := by
    intro y
    let ay := a ^ (y.val + 1) % p
    have hay_ne0 : ay ≠ 0 := pow_mod_ne_zero hp ha.1 ha.2.1
    have hay_ne1 : ay ≠ 1 := by
      intro h1
      have h0 : a ^ 0 % p = 1 := by rw [Nat.pow_zero, Nat.mod_eq_of_lt (by omega : 1 < p)]
      have := primRoot_pow_inj hp ha (by omega : y.val + 1 < p - 1) (by omega : 0 < p - 1) (h1.trans h0.symm)
      omega
    have hay_lt : ay < p := Nat.mod_lt _ (by omega)
    let target := p + 1 - ay
    have ht1 : 1 ≤ target := by omega
    have htp : target < p := by omega
    obtain ⟨k, hk, hkeq⟩ := hb.2.2 target ht1 htp
    have hk_ne0 : k ≠ 0 := by
      intro hk0
      subst hk0
      rw [Nat.pow_zero, Nat.mod_eq_of_lt (by omega : 1 < p)] at hkeq
      omega
    refine ⟨⟨k - 1, by omega⟩, ?_⟩
    have hfj := hf_eq ⟨k - 1, by omega⟩
    have hk1 : k - 1 + 1 = k := by omega
    rw [hk1] at hfj
    have h1' : (b ^ k + a ^ ((f ⟨k - 1, by omega⟩).val + 1)) % p =
               (b ^ k + a ^ (y.val + 1)) % p := by
      rw [Nat.add_comm (b ^ k), hfj]
      rw [Nat.add_mod, hkeq]
      show 1 = (target + ay) % p
      have : target + ay = 1 + p := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : 1 < p)]
    have haeq := add_mod_cancel_left h1'
    have := primRoot_pow_inj hp ha (by omega) (by omega) haeq
    exact Fin.ext (by omega)
  have hf_perm : IsPermutation (p - 2) f := ⟨hf_inj, hf_surj⟩
  -- Step 2: Prove `HasDistinctModDiffs (p - 2) f`.
  have hmod_diffs : HasDistinctModDiffs (p - 2) f := by
    intro i j k hi hj hik hjk hmod
    by_cases hk : k = 0
    · exact Or.inr hk
    by_cases hij : i = j
    · exact Or.inl hij
    exfalso
    let u1 := (f ⟨i, hi⟩).val + 1
    let v1 := (f ⟨i + k, hik⟩).val + 1
    let u2 := (f ⟨j, hj⟩).val + 1
    let v2 := (f ⟨j + k, hjk⟩).val + 1
    have hcong : (v1 + u2) % (p - 1) = (v2 + u1) % (p - 1) := by
      have hm' : ((p - 2 + 1 : Nat) : Int) = ((p - 1 : Nat) : Int) := by omega
      rw [hm'] at hmod
      have h1 : (((v1 : Int) - (u1 : Int)) % ((p - 1 : Nat) : Int)) =
                (((v2 : Int) - (u2 : Int)) % ((p - 1 : Nat) : Int)) := by
        have e1 : (v1 : Int) - (u1 : Int) = ((f ⟨i + k, hik⟩).val : Int) - ((f ⟨i, hi⟩).val : Int) := by omega
        have e2 : (v2 : Int) - (u2 : Int) = ((f ⟨j + k, hjk⟩).val : Int) - ((f ⟨j, hj⟩).val : Int) := by omega
        rw [e1, e2]
        exact hmod
      have hsub0 : (((v1 + u2 : Nat) : Int) - ((v2 + u1 : Nat) : Int)) % ((p - 1 : Nat) : Int) = 0 := by
        have : ((v1 + u2 : Nat) : Int) - ((v2 + u1 : Nat) : Int) =
               ((v1 : Int) - (u1 : Int)) - ((v2 : Int) - (u2 : Int)) := by omega
        rw [this, Int.sub_emod, h1, Int.sub_self, Int.zero_emod]
      have hmod_int : ((v1 + u2 : Nat) : Int) % ((p - 1 : Nat) : Int) =
                      ((v2 + u1 : Nat) : Int) % ((p - 1 : Nat) : Int) := by
        let q1 := ((v1 + u2 : Nat) : Int) % ((p - 1 : Nat) : Int)
        let q2 := ((v2 + u1 : Nat) : Int) % ((p - 1 : Nat) : Int)
        have hlt1 : 0 ≤ q1 := Int.emod_nonneg _ (by omega)
        have hlt2 : q1 < ((p - 1 : Nat) : Int) := Int.emod_lt_of_pos _ (by omega)
        have hlt3 : 0 ≤ q2 := Int.emod_nonneg _ (by omega)
        have hlt4 : q2 < ((p - 1 : Nat) : Int) := Int.emod_lt_of_pos _ (by omega)
        rw [Int.sub_emod] at hsub0
        change (q1 - q2) % ((p - 1 : Nat) : Int) = 0 at hsub0
        by_cases hle : q2 ≤ q1
        · rw [Int.emod_eq_of_lt (by omega) (by omega)] at hsub0; omega
        · have : (q1 - q2) % ((p - 1 : Nat) : Int) = q1 - q2 + ((p - 1 : Nat) : Int) := by
            rw [← Int.add_emod_right (q1 - q2) ((p - 1 : Nat) : Int),
                Int.emod_eq_of_lt (by omega) (by omega)]
          rw [this] at hsub0; omega
      rw [← Int.natCast_emod, ← Int.natCast_emod] at hmod_int
      exact Int.ofNat.inj hmod_int
    have ha_cross : (a ^ v1 * a ^ u2) % p = (a ^ v2 * a ^ u1) % p := by
      rw [← Nat.pow_add, ← Nat.pow_add,
          primRoot_pow_mod hp ha, primRoot_pow_mod hp ha (e := v2 + u1), hcong]
    let A1 : Int := (a ^ v1 : Nat)
    let B1 : Int := (a ^ u1 : Nat)
    let A2 : Int := (a ^ v2 : Nat)
    let B2 : Int := (a ^ u2 : Nat)
    let X1 : Int := (b ^ (i + 1) : Nat)
    let X2 : Int := (b ^ (j + 1) : Nat)
    let K  : Int := (b ^ k : Nat)
    have hA1 : (A1 + X1 * K) % (p : Int) = 1 := by
      have hx := hf_eq ⟨i + k, hik⟩
      have hpow : b ^ (i + k + 1) = b ^ (i + 1) * b ^ k := by
        rw [← Nat.pow_add]; congr 1; omega
      have hcast : A1 + X1 * K = ((a ^ v1 + b ^ (i + k + 1) : Nat) : Int) := by
        change ((a ^ v1 : Nat) : Int) + ((b ^ (i + 1) : Nat) : Int) * ((b ^ k : Nat) : Int) = _
        rw [hpow, Int.natCast_add, Int.natCast_mul]
      rw [hcast, ← Int.natCast_emod]
      exact congrArg Int.ofNat hx
    have hB1 : (B1 + X1) % (p : Int) = 1 := by
      have hx := hf_eq ⟨i, hi⟩
      have hcast : B1 + X1 = ((a ^ u1 + b ^ (i + 1) : Nat) : Int) := by
        change ((a ^ u1 : Nat) : Int) + ((b ^ (i + 1) : Nat) : Int) = _; rw [Int.natCast_add]
      rw [hcast, ← Int.natCast_emod]
      exact congrArg Int.ofNat hx
    have hA2 : (A2 + X2 * K) % (p : Int) = 1 := by
      have hx := hf_eq ⟨j + k, hjk⟩
      have hpow : b ^ (j + k + 1) = b ^ (j + 1) * b ^ k := by
        rw [← Nat.pow_add]; congr 1; omega
      have hcast : A2 + X2 * K = ((a ^ v2 + b ^ (j + k + 1) : Nat) : Int) := by
        change ((a ^ v2 : Nat) : Int) + ((b ^ (j + 1) : Nat) : Int) * ((b ^ k : Nat) : Int) = _
        rw [hpow, Int.natCast_add, Int.natCast_mul]
      rw [hcast, ← Int.natCast_emod]
      exact congrArg Int.ofNat hx
    have hB2 : (B2 + X2) % (p : Int) = 1 := by
      have hx := hf_eq ⟨j, hj⟩
      have hcast : B2 + X2 = ((a ^ u2 + b ^ (j + 1) : Nat) : Int) := by
        change ((a ^ u2 : Nat) : Int) + ((b ^ (j + 1) : Nat) : Int) = _; rw [Int.natCast_add]
      rw [hcast, ← Int.natCast_emod]
      exact congrArg Int.ofNat hx
    have hcross_int : (A1 * B2 - A2 * B1) % (p : Int) = 0 := by
      have hcast1 : A1 * B2 = ((a ^ v1 * a ^ u2 : Nat) : Int) := by
        change ((a ^ v1 : Nat) : Int) * ((a ^ u2 : Nat) : Int) = _; rw [Int.natCast_mul]
      have hcast2 : A2 * B1 = ((a ^ v2 * a ^ u1 : Nat) : Int) := by
        change ((a ^ v2 : Nat) : Int) * ((a ^ u1 : Nat) : Int) = _; rw [Int.natCast_mul]
      rw [hcast1, hcast2, Int.sub_emod, ← Int.natCast_emod, ← Int.natCast_emod,
          ha_cross, Int.sub_self, Int.zero_emod]
    have hmod_from_sum : ∀ U V : Int, (U + V) % (p : Int) = 1 → U % (p : Int) = (1 - V) % (p : Int) := by
      intro U V hUV
      have h1 : (U % (p : Int) + V % (p : Int)) % (p : Int) = 1 := by
        rw [← Int.add_emod]; exact hUV
      have h2 : (1 - V) % (p : Int) = (1 - V % (p : Int)) % (p : Int) := by
        rw [Int.sub_emod, Int.sub_emod 1 (V % (p : Int)), Int.emod_emod]
      rw [h2]
      have hU0 : 0 ≤ U % (p : Int) := Int.emod_nonneg _ (by omega)
      have hUp : U % (p : Int) < (p : Int) := Int.emod_lt_of_pos _ (by omega)
      have hV0 : 0 ≤ V % (p : Int) := Int.emod_nonneg _ (by omega)
      have hVp : V % (p : Int) < (p : Int) := Int.emod_lt_of_pos _ (by omega)
      by_cases hV1 : V % (p : Int) ≤ 1
      · have hL : (1 - V % (p : Int)) % (p : Int) = 1 - V % (p : Int) :=
          Int.emod_eq_of_lt (by omega) (by omega)
        rw [hL]
        by_cases hsum_lt : U % (p : Int) + V % (p : Int) < (p : Int)
        · rw [Int.emod_eq_of_lt (by omega) hsum_lt] at h1; omega
        · have : U % (p : Int) + V % (p : Int) = (U % (p : Int) + V % (p : Int) - (p : Int)) + (p : Int) := by omega
          rw [this, Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)] at h1; omega
      · have hL : (1 - V % (p : Int)) % (p : Int) = 1 - V % (p : Int) + (p : Int) := by
          have : 1 - V % (p : Int) = (1 - V % (p : Int) + (p : Int)) + (-(p : Int)) := by omega
          rw [← Int.add_emod_right (1 - V % (p : Int)) (p : Int),
              Int.emod_eq_of_lt (by omega) (by omega)]
        rw [hL]
        by_cases hsum_lt : U % (p : Int) + V % (p : Int) < (p : Int)
        · rw [Int.emod_eq_of_lt (by omega) hsum_lt] at h1; omega
        · have : U % (p : Int) + V % (p : Int) = (U % (p : Int) + V % (p : Int) - (p : Int)) + (p : Int) := by omega
          rw [this, Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)] at h1; omega
    have hmod_A1 : A1 % (p : Int) = (1 - X1 * K) % (p : Int) := hmod_from_sum A1 (X1 * K) hA1
    have hmod_B1 : B1 % (p : Int) = (1 - X1) % (p : Int) := hmod_from_sum B1 X1 hB1
    have hmod_A2 : A2 % (p : Int) = (1 - X2 * K) % (p : Int) := hmod_from_sum A2 (X2 * K) hA2
    have hmod_B2 : B2 % (p : Int) = (1 - X2) % (p : Int) := hmod_from_sum B2 X2 hB2
    have hprod1 : (A1 * B2) % (p : Int) = ((1 - X1 * K) * (1 - X2)) % (p : Int) := by
      rw [Int.mul_emod, hmod_A1, hmod_B2, ← Int.mul_emod]
    have hprod2 : (A2 * B1) % (p : Int) = ((1 - X2 * K) * (1 - X1)) % (p : Int) := by
      rw [Int.mul_emod, hmod_A2, hmod_B1, ← Int.mul_emod]
    have hfac_zero : ((X1 - X2) * (1 - K)) % (p : Int) = 0 := by
      have hid : (1 - X1 * K) * (1 - X2) - (1 - X2 * K) * (1 - X1) = (X1 - X2) * (1 - K) := by
        have e1 : (1 - X1 * K) * (1 - X2) = 1 - X2 - X1 * K + X1 * K * X2 := by
          rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul, Int.mul_one]
          omega
        have e2 : (1 - X2 * K) * (1 - X1) = 1 - X1 - X2 * K + X2 * K * X1 := by
          rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul, Int.mul_one]
          omega
        have e3 : (X1 - X2) * (1 - K) = X1 - X1 * K - X2 + X2 * K := by
          rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_one, Int.mul_one]
          omega
        have ecomm : X1 * K * X2 = X2 * K * X1 := by
          rw [Int.mul_right_comm X1 K X2, Int.mul_comm X1 X2, Int.mul_right_comm X2 X1 K]
        omega
      rw [← hid, Int.sub_emod, ← hprod1, ← hprod2, ← Int.sub_emod]
      exact hcross_int
    have hbk_ne1 : b ^ k % p ≠ 1 := by
      intro h1
      have h0 : b ^ 0 % p = 1 := by rw [Nat.pow_zero, Nat.mod_eq_of_lt (by omega : 1 < p)]
      have := primRoot_pow_inj hp hb (by omega : k < p - 1) (by omega : 0 < p - 1) (h1.trans h0.symm)
      omega
    let r1 := b ^ (i + 1) % p
    let r2 := b ^ (j + 1) % p
    let rk := b ^ k % p
    have hr1 : r1 < p := Nat.mod_lt _ (by omega)
    have hr2 : r2 < p := Nat.mod_lt _ (by omega)
    have hrk : rk < p := Nat.mod_lt _ (by omega)
    have hrk_ne1 : rk ≠ 1 := hbk_ne1
    have hX : (X1 - X2) % (p : Int) = (((r1 + p - r2) % p : Nat) : Int) := by
      rw [Int.sub_emod]
      have e1 : X1 % (p : Int) = (r1 : Int) := by
        show ((b ^ (i + 1) : Nat) : Int) % (p : Int) = ((b ^ (i + 1) % p : Nat) : Int); omega
      have e2 : X2 % (p : Int) = (r2 : Int) := by
        show ((b ^ (j + 1) : Nat) : Int) % (p : Int) = ((b ^ (j + 1) % p : Nat) : Int); omega
      rw [e1, e2]
      have hcast : (((r1 + p - r2) % p : Nat) : Int) = ((r1 + p - r2 : Nat) : Int) % (p : Int) := by omega
      rw [hcast]
      have : ((r1 + p - r2 : Nat) : Int) = (r1 : Int) - (r2 : Int) + (p : Int) := by omega
      rw [this, Int.add_emod_right]
    have hK : (1 - K) % (p : Int) = (((1 + p - rk) % p : Nat) : Int) := by
      rw [Int.sub_emod]
      have e1 : (1 : Int) % (p : Int) = 1 := Int.emod_eq_of_lt (by omega) (by omega)
      have e2 : K % (p : Int) = (rk : Int) := by
        show ((b ^ k : Nat) : Int) % (p : Int) = ((b ^ k % p : Nat) : Int); omega
      rw [e1, e2]
      have hcast : (((1 + p - rk) % p : Nat) : Int) = ((1 + p - rk : Nat) : Int) % (p : Int) := by omega
      rw [hcast]
      have : ((1 + p - rk : Nat) : Int) = 1 - (rk : Int) + (p : Int) := by omega
      rw [this, Int.add_emod_right]
    have hprod_nat : (((r1 + p - r2) % p) * ((1 + p - rk) % p)) % p = 0 := by
      have h0 : ((((r1 + p - r2) % p : Nat) : Int) * (((1 + p - rk) % p : Nat) : Int)) % (p : Int) = 0 := by
        rw [← hX, ← hK, ← Int.mul_emod]
        exact hfac_zero
      have hcast : ((((r1 + p - r2) % p) * ((1 + p - rk) % p) : Nat) : Int) % (p : Int) = 0 := by
        rw [Int.natCast_mul]; exact h0
      rw [← Int.natCast_emod] at hcast
      exact Int.ofNat.inj hcast
    have hdvd : p ∣ ((r1 + p - r2) % p) * ((1 + p - rk) % p) :=
      Nat.dvd_of_mod_eq_zero hprod_nat
    rcases prime_dvd_mul hp hdvd with hleft | hright
    · have h0 : (r1 + p - r2) % p = 0 := by
        have := Nat.mod_eq_zero_of_dvd hleft
        rwa [Nat.mod_mod] at this
      have hr12 : r1 = r2 := by
        by_cases hlt : r1 < r2
        · rw [Nat.mod_eq_of_lt (by omega)] at h0; omega
        · have : r1 + p - r2 = (r1 - r2) + p := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h0; omega
      have := primRoot_pow_inj hp hb (by omega) (by omega) hr12
      exact hij (by omega)
    · have h0 : (1 + p - rk) % p = 0 := by
        have := Nat.mod_eq_zero_of_dvd hright
        rwa [Nat.mod_mod] at this
      by_cases hlt : rk = 0
      · have : 1 + p - rk = 1 + p := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h0; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at h0; omega
  refine ⟨hasDistinctModDiffs_implies_blankRowShiftCostas (p - 2) f hf_perm hmod_diffs, ?_⟩
  intro ⟨hprime, _⟩
  rw [hnm] at hprime
  exact not_isPrime_p_sub_one hp hp5 hprime

/-- Existence of a Golomb `G_2(p, 1, a, b)` counterexample for any prime `p >= 5`
    and any primitive roots `a, b` of `F_p`. -/
theorem exists_golombG2_prime_counterexample (p a b : Nat)
    (hp : IsPrime p) (hp5 : 5 ≤ p)
    (ha : IsPrimitiveRoot p a) (hb : IsPrimitiveRoot p b) :
    ∃ f : Fin (p - 2) → Fin (p - 2),
      HasBlankRowShiftCostas (p - 2) f ∧ ¬ IsWelchExp (p - 2) f := by
  have hp2 : 2 ≤ p := hp.1
  have hex : ∀ j : Fin (p - 2), ∃ y : Fin (p - 2),
      (a ^ (y.val + 1) + b ^ (j.val + 1)) % p = 1 := by
    intro j
    let bj := b ^ (j.val + 1) % p
    have hbj_ne0 : bj ≠ 0 := pow_mod_ne_zero hp hb.1 hb.2.1
    have hbj_ne1 : bj ≠ 1 := by
      intro h1
      have h0 : b ^ 0 % p = 1 := by rw [Nat.pow_zero, Nat.mod_eq_of_lt (by omega : 1 < p)]
      have := primRoot_pow_inj hp hb (by omega : j.val + 1 < p - 1) (by omega : 0 < p - 1) (h1.trans h0.symm)
      omega
    have hbj_lt : bj < p := Nat.mod_lt _ (by omega)
    let target := p + 1 - bj
    obtain ⟨k, hk, hkeq⟩ := ha.2.2 target (by omega) (by omega)
    have hk_ne0 : k ≠ 0 := by
      intro hk0
      subst hk0
      rw [Nat.pow_zero, Nat.mod_eq_of_lt (by omega : 1 < p)] at hkeq
      omega
    refine ⟨⟨k - 1, by omega⟩, ?_⟩
    have hk1 : k - 1 + 1 = k := by omega
    rw [hk1, Nat.add_mod, hkeq]
    show (target + bj) % p = 1
    have : target + bj = 1 + p := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : 1 < p)]
  let f : Fin (p - 2) → Fin (p - 2) := fun j => Classical.choose (hex j)
  have hf_eq : ∀ j : Fin (p - 2), (a ^ ((f j).val + 1) + b ^ (j.val + 1)) % p = 1 :=
    fun j => Classical.choose_spec (hex j)
  exact ⟨f, golombG2_prime_refutes_problem15 p a b hp hp5 ha hb f hf_eq⟩

/-! ## Section 5: Unconditional Infinitely Many Counterexample Orders -/

/-- Factorial for Euclid's theorem. -/
private def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

private theorem fact_pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => decide
  | succ n ih => exact Nat.mul_pos (Nat.succ_pos n) ih

private theorem dvd_fact {k n : Nat} (hk1 : 1 ≤ k) (hkn : k ≤ n) : k ∣ fact n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : k = n + 1
    · subst h; exact ⟨fact n, rfl⟩
    · exact Nat.dvd_trans (ih (by omega)) ⟨n + 1, (Nat.mul_comm (fact n) (n + 1)).symm⟩

/-- Every integer `m >= 2` has a prime divisor. -/
private theorem exists_prime_dvd (m : Nat) (hm : 2 ≤ m) : ∃ p : Nat, IsPrime p ∧ p ∣ m := by
  -- Strong induction on `m`
  have aux : ∀ n : Nat, ∀ m : Nat, m ≤ n → 2 ≤ m → ∃ p : Nat, IsPrime p ∧ p ∣ m := by
    intro n
    induction n with
    | zero => intro m hm1 hm2; omega
    | succ n ih =>
      intro m hm1 hm2
      by_cases hpr : IsPrime m
      · exact ⟨m, hpr, Nat.dvd_refl m⟩
      · -- Not prime: exists `d ∣ m` with `d ≠ 1` and `d ≠ m`, so `2 <= d < m`.
        have hex_d : ∃ d : Nat, d ∣ m ∧ 2 ≤ d ∧ d < m := by
          apply Classical.byContradiction
          intro hno
          apply hpr
          refine ⟨hm2, ?_⟩
          intro d hd
          have hd_le : d ≤ m := Nat.le_of_dvd (by omega) hd
          have hd_ne0 : d ≠ 0 := by
            intro h0; subst h0; rcases hd with ⟨k, hk⟩; simp at hk; omega
          by_cases h1 : d = 1
          · exact Or.inl h1
          · by_cases h2 : d = m
            · exact Or.inr h2
            · exfalso; exact hno ⟨d, hd, by omega, by omega⟩
        obtain ⟨d, hdm, hd2, hdlt⟩ := hex_d
        obtain ⟨p, hp, hpd⟩ := ih d (by omega) hd2
        exact ⟨p, hp, Nat.dvd_trans hpd hdm⟩
  exact aux m m (Nat.le_refl m) hm

/-- Euclid's Theorem: there are arbitrarily large primes. -/
private theorem exists_prime_ge (N : Nat) : ∃ p : Nat, N ≤ p ∧ IsPrime p := by
  have hge2 : 2 ≤ fact N + 1 := by have := fact_pos N; omega
  obtain ⟨p, hp, hpdvd⟩ := exists_prime_dvd (fact N + 1) hge2
  refine ⟨p, ?_, hp⟩
  apply Decidable.byContradiction
  intro hlt
  have hple : p ≤ N := by omega
  have hpfact : p ∣ fact N := dvd_fact (by have := hp.1; omega) hple
  have hp1 : p ∣ 1 := by
    rcases hpfact with ⟨k1, hk1⟩
    rcases hpdvd with ⟨k2, hk2⟩
    have : p * (k2 - k1) = 1 := by
      rw [Nat.mul_sub_left_distrib, ← hk2, ← hk1]; omega
    exact ⟨k2 - k1, this.symm⟩
  have := Nat.le_of_dvd (by decide) hp1
  have := hp.1
  omega

/-- Polynomial evaluation over `Int` (little-endian coefficient list). -/
private def evalPoly : List Int → Int → Int
  | [], _ => 0
  | c :: cs, x => c + x * evalPoly cs x

/-- Synthetic division by `(x - r)`. -/
private def divLinear : List Int → Int → List Int
  | [], _ => []
  | [_], _ => []
  | _ :: a :: rest, r => evalPoly (a :: rest) r :: divLinear (a :: rest) r

private theorem divLinear_length (cs : List Int) (r : Int) :
    (divLinear cs r).length = cs.length - 1 := by
  induction cs with
  | nil => rfl
  | cons c cs' ih =>
    cases cs' with
    | nil => rfl
    | cons a rest =>
      simp only [divLinear, List.length_cons] at ih ⊢
      omega

private theorem evalPoly_divLinear (cs : List Int) (r x : Int) :
    evalPoly cs x = evalPoly cs r + (x - r) * evalPoly (divLinear cs r) x := by
  induction cs with
  | nil => simp [evalPoly, divLinear]
  | cons c cs' ih =>
    cases cs' with
    | nil => simp [evalPoly, divLinear]
    | cons a rest =>
      simp only [evalPoly, divLinear] at ih ⊢
      rw [ih]
      let P := evalPoly (a :: rest) r
      let Q := evalPoly (divLinear (a :: rest) r) x
      show c + x * (P + (x - r) * Q) = c + r * P + (x - r) * (P + x * Q)
      have e1 : x * (P + (x - r) * Q) = x * P + x * ((x - r) * Q) := Int.mul_add x P _
      have e2 : (x - r) * (P + x * Q) = (x - r) * P + (x - r) * (x * Q) := Int.mul_add (x - r) P _
      have e3 : (x - r) * P = x * P - r * P := Int.sub_mul x r P
      have e4 : x * ((x - r) * Q) = (x - r) * (x * Q) := by
        rw [← Int.mul_assoc, Int.mul_comm x (x - r), Int.mul_assoc]
      rw [e1, e2, e3, e4]
      omega

/-- Last (leading) coefficient of a polynomial, or `0` if empty. -/
private def leadCoeff : List Int → Int
  | [] => 0
  | [a] => a
  | _ :: a :: rest => leadCoeff (a :: rest)

private theorem leadCoeff_divLinear (c : Int) (cs : List Int) (r : Int) (hcs : cs ≠ []) :
    leadCoeff (divLinear (c :: cs) r) = leadCoeff (c :: cs) := by
  cases cs with
  | nil => exact absurd rfl hcs
  | cons a rest =>
    induction rest generalizing c a with
    | nil => simp [divLinear, leadCoeff, evalPoly]
    | cons b rest' ih =>
      simp only [divLinear, leadCoeff]
      exact ih a b (by simp)

/-- Count of roots of `cs` modulo `p` among a list of distinct residues `xs`. -/
private def countRoots (p : Nat) (cs : List Int) : List Nat → Nat
  | [] => 0
  | x :: xs => (if evalPoly cs (x : Int) % (p : Int) = 0 then 1 else 0) + countRoots p cs xs

/-- Lagrange's Theorem: a polynomial `cs` of length `d + 1` whose leading coefficient
    is not divisible by prime `p` has at most `d` roots among any list `xs` of
    pairwise distinct elements of `{0, ..., p - 1}`. -/
private theorem lagrange_roots_le (p : Nat) (hp : IsPrime p) :
    ∀ (d : Nat) (cs : List Int),
      cs.length = d + 1 →
      leadCoeff cs % (p : Int) ≠ 0 →
      ∀ (xs : List Nat),
        (∀ x ∈ xs, x < p) →
        xs.Nodup →
        countRoots p cs xs ≤ d := by
  intro d
  induction d with
  | zero =>
    intro cs hlen hlead xs _ _
    match cs with
    | [c] =>
      simp only [leadCoeff] at hlead
      have aux0 : ∀ (ys : List Nat), countRoots p [c] ys = 0 := by
        intro ys
        induction ys with
        | nil => rfl
        | cons x xs ihx =>
          simp only [countRoots, evalPoly, Int.mul_zero, Int.add_zero, hlead, ↓reduceIte, Nat.zero_add]
          exact ihx
      rw [aux0 xs]
      exact Nat.le_refl 0
    | [] | _ :: _ :: _ => simp at hlen
  | succ d ih =>
    intro cs hlen hlead xs hxs_lt hxs_nodup
    -- Induction on `xs`: wait for the first root `r` in `xs`, then factor out `(x - r)`.
    induction xs with
    | nil => simp [countRoots]
    | cons r rest ihr =>
      have hr_lt : r < p := hxs_lt r (List.mem_cons_self ..)
      have hrest_lt : ∀ x ∈ rest, x < p := fun x hx => hxs_lt x (List.mem_cons_of_mem r hx)
      have hrest_nodup : rest.Nodup := (List.nodup_cons.mp hxs_nodup).2
      have hr_not_mem : r ∉ rest := (List.nodup_cons.mp hxs_nodup).1
      by_cases hroot : evalPoly cs (r : Int) % (p : Int) = 0
      · -- `r` is a root! Every root `x ∈ rest` must be a root of `divLinear cs r`!
        simp only [countRoots, hroot, ↓reduceIte]
        have hq_len : (divLinear cs (r : Int)).length = d + 1 := by
          rw [divLinear_length]; omega
        have hq_lead : leadCoeff (divLinear cs (r : Int)) % (p : Int) ≠ 0 := by
          match cs with
          | c :: a :: rest_cs =>
            rw [leadCoeff_divLinear c (a :: rest_cs) (r : Int) (by simp)]
            exact hlead
          | [] | [_] => simp at hlen
        have hle_q : ∀ (ys : List Nat), (∀ x ∈ ys, x < p) → r ∉ ys →
            countRoots p cs ys ≤ countRoots p (divLinear cs (r : Int)) ys := by
          intro ys
          induction ys with
          | nil => intro _ _; simp [countRoots]
          | cons x xs ihx =>
            intro hys_lt hr_nm
            have hx_lt : x < p := hys_lt x (List.mem_cons_self ..)
            have hx_ne : x ≠ r := fun heq => hr_nm (heq ▸ List.mem_cons_self ..)
            have hxs_lt' : ∀ y ∈ xs, y < p := fun y hy => hys_lt y (List.mem_cons_of_mem x hy)
            have hr_nm' : r ∉ xs := fun hmem => hr_nm (List.mem_cons_of_mem x hmem)
            have hstep := ihx hxs_lt' hr_nm'
            simp only [countRoots]
            by_cases hxroot : evalPoly cs (x : Int) % (p : Int) = 0
            · have hqroot : evalPoly (divLinear cs (r : Int)) (x : Int) % (p : Int) = 0 := by
                have hid := evalPoly_divLinear cs (r : Int) (x : Int)
                have hprod0 : (((x : Int) - (r : Int)) * evalPoly (divLinear cs (r : Int)) (x : Int)) % (p : Int) = 0 := by
                  have h1 : (evalPoly cs (r : Int) + ((x : Int) - (r : Int)) * evalPoly (divLinear cs (r : Int)) (x : Int)) % (p : Int) = 0 := by
                    rw [← hid]; exact hxroot
                  rw [Int.add_emod, hroot, Int.zero_add, Int.emod_emod] at h1
                  exact h1
                have hp_pos : (0 : Int) < (p : Int) := by have := hp.1; omega
                let u := (((x : Int) - (r : Int)) % (p : Int)).toNat
                let v := (evalPoly (divLinear cs (r : Int)) (x : Int) % (p : Int)).toNat
                have hu_eq : (u : Int) = ((x : Int) - (r : Int)) % (p : Int) :=
                  Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
                have hv_eq : (v : Int) = evalPoly (divLinear cs (r : Int)) (x : Int) % (p : Int) :=
                  Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
                have huv0 : (u * v) % p = 0 := by
                  have : (((u * v : Nat) : Int)) % (p : Int) = 0 := by
                    rw [Int.natCast_mul, hu_eq, hv_eq, ← Int.mul_emod]
                    exact hprod0
                  rw [← Int.natCast_emod] at this
                  exact Int.ofNat.inj this
                rcases prime_dvd_mul hp (Nat.dvd_of_mod_eq_zero huv0) with hpu | hpv
                · exfalso
                  have hu_lt : u < p := by
                    have := Int.emod_lt_of_pos ((x : Int) - (r : Int)) hp_pos
                    omega
                  have hu0 : u = 0 := by
                    have := Nat.mod_eq_zero_of_dvd hpu
                    rwa [Nat.mod_eq_of_lt hu_lt] at this
                  have hxr0 : ((x : Int) - (r : Int)) % (p : Int) = 0 := by
                    rw [← hu_eq, hu0]; rfl
                  by_cases hle : r ≤ x
                  · rw [Int.emod_eq_of_lt (by omega) (by omega)] at hxr0; omega
                  · have : ((x : Int) - (r : Int)) % (p : Int) = (x : Int) - (r : Int) + (p : Int) := by
                      rw [← Int.add_emod_right ((x : Int) - (r : Int)) (p : Int),
                          Int.emod_eq_of_lt (by omega) (by omega)]
                    rw [this] at hxr0; omega
                · have hv_lt : v < p := by
                    have := Int.emod_lt_of_pos (evalPoly (divLinear cs (r : Int)) (x : Int)) hp_pos
                    omega
                  have hv0 : v = 0 := by
                    have := Nat.mod_eq_zero_of_dvd hpv
                    rwa [Nat.mod_eq_of_lt hv_lt] at this
                  rw [← hv_eq, hv0]; rfl
              simp only [hxroot, hqroot, ↓reduceIte]
              omega
            · simp only [hxroot, ↓reduceIte, Nat.zero_add]
              omega
        have hle_rest := hle_q rest hrest_lt hr_not_mem
        have hbound := ih (divLinear cs (r : Int)) hq_len hq_lead rest hrest_lt hrest_nodup
        omega
      · simp only [countRoots, hroot, ↓reduceIte, Nat.zero_add]
        exact ihr hrest_lt hrest_nodup

/-- The polynomial `x^d - 1` represented as `-1 :: 0 :: ... :: 0 :: [1]` of length `d + 1`. -/
private def polyPowSubOne (d : Nat) : List Int :=
  match d with
  | 0 => [0]
  | d' + 1 => (-1) :: (List.replicate d' (0 : Int) ++ [1])

private theorem evalPoly_zeros_one (k : Nat) (x : Int) :
    evalPoly (List.replicate k (0 : Int) ++ [1]) x = x ^ k := by
  induction k with
  | zero => simp [evalPoly]
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append, evalPoly, Int.zero_add, ih]
    rw [Int.pow_succ, Int.mul_comm]

private theorem evalPoly_polyPowSubOne (d : Nat) (hd : 1 ≤ d) (x : Int) :
    evalPoly (polyPowSubOne d) x = x ^ d - 1 := by
  match d with
  | 0 => omega
  | d' + 1 =>
    simp only [polyPowSubOne, evalPoly, evalPoly_zeros_one]
    rw [Int.pow_succ, Int.mul_comm]
    omega

private theorem polyPowSubOne_length (d : Nat) (hd : 1 ≤ d) :
    (polyPowSubOne d).length = d + 1 := by
  match d with
  | 0 => omega
  | d' + 1 => simp [polyPowSubOne]

private theorem leadCoeff_zeros_one (k : Nat) :
    leadCoeff (List.replicate k (0 : Int) ++ [1]) = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append]
    match k with
    | 0 => rfl
    | k' + 1 =>
      simp only [List.replicate_succ, List.cons_append, leadCoeff] at ih ⊢
      exact ih

private theorem leadCoeff_polyPowSubOne (d : Nat) (hd : 1 ≤ d) :
    leadCoeff (polyPowSubOne d) = 1 := by
  match d with
  | 0 => omega
  | d' + 1 =>
    simp only [polyPowSubOne]
    match d' with
    | 0 => rfl
    | d'' + 1 =>
      simp only [List.replicate_succ, List.cons_append, leadCoeff]
      exact leadCoeff_zeros_one (d'' + 1)

/-- Helper: mapping a `Nodup` list by a function injective on its elements preserves `Nodup`. -/
private theorem nodup_map_on {α β : Type} {f : α → β} {l : List α}
    (hinj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) (hnd : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd ⊢
    refine ⟨?_, ih (fun a ha b hb => hinj a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb)) hnd.2⟩
    intro hmem
    simp only [List.mem_map] at hmem
    rcases hmem with ⟨y, hy, hfy⟩
    have hxy := hinj y (List.mem_cons_of_mem x hy) x (List.mem_cons_self ..) hfy
    exact hnd.1 (hxy ▸ hy)

/-- For any prime `p` and `1 <= d < p - 1`, there exists `a` with `1 <= a < p` and `a^d % p ≠ 1`. -/
private theorem exists_pow_ne_one (p d : Nat) (hp : IsPrime p) (hd1 : 1 ≤ d) (hdlt : d < p - 1) :
    ∃ a : Nat, 1 ≤ a ∧ a < p ∧ a ^ d % p ≠ 1 := by
  let xs : List Nat := (List.range (p - 1)).map (· + 1)
  have hxs_len : xs.length = p - 1 := by simp [xs]
  have hxs_lt : ∀ x ∈ xs, x < p := by
    intro x hx
    simp only [xs, List.mem_map, List.mem_range] at hx
    rcases hx with ⟨i, hi, rfl⟩
    omega
  have hxs_pos : ∀ x ∈ xs, 1 ≤ x := by
    intro x hx
    simp only [xs, List.mem_map, List.mem_range] at hx
    rcases hx with ⟨i, _, rfl⟩
    omega
  have hxs_nodup : xs.Nodup :=
    nodup_map_on (fun a _ b _ h => by omega) List.nodup_range
  have hlead : leadCoeff (polyPowSubOne d) % (p : Int) ≠ 0 := by
    rw [leadCoeff_polyPowSubOne d hd1]
    have hp2 := hp.1
    rw [Int.emod_eq_of_lt (by omega) (by omega)]
    omega
  have hcount_le : countRoots p (polyPowSubOne d) xs ≤ d :=
    lagrange_roots_le p hp d (polyPowSubOne d) (polyPowSubOne_length d hd1) hlead xs hxs_lt hxs_nodup
  have hall_count : ∀ (ys : List Nat),
      (∀ x ∈ ys, evalPoly (polyPowSubOne d) (x : Int) % (p : Int) = 0) →
      countRoots p (polyPowSubOne d) ys = ys.length := by
    intro ys
    induction ys with
    | nil => intro _; rfl
    | cons y ys' ihy =>
      intro hall
      simp only [countRoots, hall y (List.mem_cons_self ..), ↓reduceIte, List.length_cons]
      have := ihy (fun z hz => hall z (List.mem_cons_of_mem y hz))
      omega
  have hex_nonroot : ∃ a ∈ xs, evalPoly (polyPowSubOne d) (a : Int) % (p : Int) ≠ 0 := by
    apply Classical.byContradiction
    intro hno
    have hall : ∀ x ∈ xs, evalPoly (polyPowSubOne d) (x : Int) % (p : Int) = 0 := by
      intro x hx
      apply Classical.byContradiction
      intro hne
      exact hno ⟨x, hx, hne⟩
    have := hall_count xs hall
    omega
  obtain ⟨a, ha_mem, ha_ne⟩ := hex_nonroot
  refine ⟨a, hxs_pos a ha_mem, hxs_lt a ha_mem, ?_⟩
  intro heq
  apply ha_ne
  rw [evalPoly_polyPowSubOne d hd1 (a : Int)]
  have hpow_cast : ∀ k : Nat, ((a : Int) ^ k) = ((a ^ k : Nat) : Int) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ihk => rw [Int.pow_succ, Nat.pow_succ, Int.natCast_mul, ihk]
  rw [hpow_cast d, Int.sub_emod, ← Int.natCast_emod, heq]
  have hp2 := hp.1
  rw [Int.emod_eq_of_lt (by omega : (0 : Int) ≤ 1) (by omega : (1 : Int) < (p : Int))]
  simp

/-- Fermat's Little Theorem for any `1 <= a < p` modulo prime `p`: `a ^ (p - 1) % p = 1`.
    Proved via the product of `{1, ..., p - 1}` and `{a*1, ..., a*(p-1)}` mod `p`. -/
private theorem fermat_little (p a : Nat) (hp : IsPrime p) (ha1 : 1 ≤ a) (hap : a < p) :
    a ^ (p - 1) % p = 1 := by
  -- Product of a list modulo p
  let prodList : List Nat → Nat := fun l => l.foldr (fun x acc => (x * acc) % p) 1
  have hprod_mul : ∀ (l : List Nat),
      prodList (l.map (fun x => (a * x) % p)) % p = (a ^ l.length * prodList l) % p := by
    intro l
    induction l with
    | nil =>
      simp [prodList]
    | cons x xs ih =>
      simp only [List.map_cons, List.foldr_cons, List.length_cons, prodList] at ih ⊢
      have h1 : ((a * x) % p * (xs.map (fun x => (a * x) % p)).foldr (fun x acc => (x * acc) % p) 1) % p =
                ((a * x) * (a ^ xs.length * xs.foldr (fun x acc => (x * acc) % p) 1)) % p := by
        rw [Nat.mul_mod, Nat.mod_mod, ih, ← Nat.mul_mod]
      rw [Nat.mod_mod, h1, Nat.pow_succ]
      rw [Nat.mul_mod (a ^ xs.length * a), Nat.mod_mod, ← Nat.mul_mod]
      congr 1
      have : a * x * (a ^ xs.length * xs.foldr (fun x acc => (x * acc) % p) 1) =
             a ^ xs.length * a * (x * xs.foldr (fun x acc => (x * acc) % p) 1) := by
        let P := xs.foldr (fun x acc => (x * acc) % p) 1
        show a * x * (a ^ xs.length * P) = a ^ xs.length * a * (x * P)
        calc a * x * (a ^ xs.length * P)
            = a * (x * (a ^ xs.length * P)) := Nat.mul_assoc a x _
          _ = a * (a ^ xs.length * (x * P)) := by rw [Nat.mul_left_comm x (a ^ xs.length) P]
          _ = (a * a ^ xs.length) * (x * P) := (Nat.mul_assoc a (a ^ xs.length) (x * P)).symm
          _ = (a ^ xs.length * a) * (x * P) := by rw [Nat.mul_comm a (a ^ xs.length)]
      rw [this]
  -- Let `S = [1, ..., p - 1]`. Then `S.map (fun x => (a * x) % p)` is a permutation of `S`.
  let S : List Nat := (List.range (p - 1)).map (· + 1)
  have hS_len : S.length = p - 1 := by simp [S]
  have hS_mem : ∀ x : Nat, x ∈ S ↔ 1 ≤ x ∧ x < p := by
    intro x
    simp only [S, List.mem_map, List.mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩; omega
    · intro ⟨h1, h2⟩; exact ⟨x - 1, by omega, by omega⟩
  have hS_nodup : S.Nodup := nodup_map_on (fun x _ y _ h => by omega) List.nodup_range
  let T : List Nat := S.map (fun x => (a * x) % p)
  have hT_sub : ∀ y ∈ T, y ∈ S := by
    intro y hy
    simp only [T, List.mem_map] at hy
    rcases hy with ⟨x, hx, rfl⟩
    rw [hS_mem] at hx ⊢
    refine ⟨?_, Nat.mod_lt _ (by have := hp.1; omega)⟩
    have hne0 : (a * x) % p ≠ 0 := by
      intro h0
      rcases prime_dvd_mul hp (Nat.dvd_of_mod_eq_zero h0) with hpa | hpx
      · have := Nat.le_of_dvd (by omega) hpa; omega
      · have := Nat.le_of_dvd (by omega) hpx; omega
    omega
  have hT_nodup : T.Nodup := by
    apply nodup_map_on _ hS_nodup
    intro x hx y hy hxy
    rw [hS_mem] at hx hy
    have ha_ne0 : a % p ≠ 0 := by rw [Nat.mod_eq_of_lt hap]; omega
    have := prime_mul_cancel hp ha_ne0 hxy
    rwa [Nat.mod_eq_of_lt hx.2, Nat.mod_eq_of_lt hy.2] at this
  -- Two Nodup lists of equal length with `T ⊆ S` have the same `prodList` (by erasing elements one by one).
  have hprod_perm : ∀ (l1 l2 : List Nat),
      l1.Nodup → l2.Nodup → l1.length = l2.length → (∀ y ∈ l1, y ∈ l2) →
      prodList l1 % p = prodList l2 % p := by
    intro l1
    induction l1 with
    | nil =>
      intro l2 _ _ hlen _
      cases l2 with
      | nil => rfl
      | cons _ _ => simp at hlen
    | cons y ys ihl =>
      intro l2 hnd1 hnd2 hlen hsub
      have hy_in : y ∈ l2 := hsub y (List.mem_cons_self ..)
      -- Split `l2 = pre ++ y :: post`
      have hsplit : ∃ pre post : List Nat, l2 = pre ++ y :: post := List.append_of_mem hy_in
      obtain ⟨pre, post, rfl⟩ := hsplit
      have hprod_app : ∀ (u v : List Nat),
          prodList (u ++ v) % p = (prodList u * prodList v) % p := by
        intro u v
        induction u with
        | nil => simp [prodList]
        | cons z zs ihu =>
          simp only [List.cons_append, List.foldr_cons, prodList] at ihu ⊢
          rw [Nat.mod_mod, Nat.mul_mod, ihu, ← Nat.mul_mod]
          rw [Nat.mul_mod (z * zs.foldr _ 1 % p), Nat.mod_mod, ← Nat.mul_mod, Nat.mul_assoc]
      have hprod_y : prodList (pre ++ y :: post) % p = (y * prodList (pre ++ post)) % p := by
        rw [hprod_app pre (y :: post)]
        rw [Nat.mul_mod y (prodList (pre ++ post)), hprod_app pre post, ← Nat.mul_mod]
        simp only [List.foldr_cons, prodList]
        rw [Nat.mul_mod (pre.foldr _ 1), Nat.mod_mod, ← Nat.mul_mod]
        congr 1
        rw [Nat.mul_left_comm]
      have hnd_ys : ys.Nodup := (List.nodup_cons.mp hnd1).2
      have hy_not_ys : y ∉ ys := (List.nodup_cons.mp hnd1).1
      have hnd_pp : (pre ++ post).Nodup := by
        have h1 : ∀ a ∈ pre, a ∉ y :: post := by
          intro a ha
          have := (List.nodup_append.mp hnd2).2.2 a ha
          exact fun hmem => this a hmem rfl
        have hnd_pre := (List.nodup_append.mp hnd2).1
        have hnd_ypost := (List.nodup_append.mp hnd2).2.1
        have hnd_post := (List.nodup_cons.mp hnd_ypost).2
        apply List.nodup_append.mpr
        refine ⟨hnd_pre, hnd_post, fun a ha b hb hab => ?_⟩
        exact h1 a ha (List.mem_cons_of_mem y (hab ▸ hb))
      have hlen_pp : ys.length = (pre ++ post).length := by
        simp only [List.length_cons, List.length_append] at hlen ⊢; omega
      have hsub_pp : ∀ z ∈ ys, z ∈ pre ++ post := by
        intro z hz
        have hmem := hsub z (List.mem_cons_of_mem y hz)
        simp only [List.mem_append, List.mem_cons] at hmem ⊢
        rcases hmem with hpre | rfl | hpost
        · exact Or.inl hpre
        · exact absurd hz hy_not_ys
        · exact Or.inr hpost
      have ih_eq := ihl (pre ++ post) hnd_ys hnd_pp hlen_pp hsub_pp
      rw [hprod_y]
      simp only [List.foldr_cons, prodList] at ih_eq ⊢
      rw [Nat.mod_mod, Nat.mul_mod y (ys.foldr _ 1), ih_eq, ← Nat.mul_mod]
  have hT_len : T.length = S.length := List.length_map ..
  have hprod_eq : prodList T % p = prodList S % p :=
    hprod_perm T S hT_nodup hS_nodup hT_len hT_sub
  rw [hprod_mul S, hS_len] at hprod_eq
  -- `prodList S % p ≠ 0` since every element of `S` is in `{1, ..., p - 1}`.
  have hS_ne0 : prodList S % p ≠ 0 := by
    have aux : ∀ (l : List Nat), (∀ x ∈ l, 1 ≤ x ∧ x < p) → prodList l % p ≠ 0 := by
      intro l
      induction l with
      | nil =>
        intro _; simp [prodList]; have hp2 := hp.1; omega
      | cons x xs ihl =>
        intro hall
        have hx := hall x (List.mem_cons_self ..)
        have hxs := ihl (fun y hy => hall y (List.mem_cons_of_mem x hy))
        simp only [prodList, List.foldr_cons, Nat.mod_mod] at hxs ⊢
        intro h0
        rcases prime_dvd_mul hp (Nat.dvd_of_mod_eq_zero h0) with hpx | hpxs
        · have := Nat.le_of_dvd (by omega) hpx; omega
        · exact hxs (Nat.mod_eq_zero_of_dvd hpxs)
    exact aux S (fun x hx => (hS_mem x).mp hx)
  have hmul_eq : (prodList S * a ^ (p - 1)) % p = (prodList S * 1) % p := by
    rw [Nat.mul_comm, hprod_eq, Nat.mul_one]
  have hcancel := prime_mul_cancel hp hS_ne0 hmul_eq
  have hp2 := hp.1
  rwa [Nat.mod_eq_of_lt (by omega : 1 < p)] at hcancel

/-- Exact multiplicative order predicate: `d >= 1`, `a^d % p = 1`, and no smaller positive exponent works. -/
private def HasOrder (p a d : Nat) : Prop :=
  1 ≤ d ∧ a ^ d % p = 1 ∧ ∀ k : Nat, 1 ≤ k → k < d → a ^ k % p ≠ 1

/-- If `a` has order `d` mod `p`, then `a ^ e % p = 1 ↔ d ∣ e`. -/
private theorem hasOrder_dvd_iff {p a d e : Nat} (hp : IsPrime p) (hd : HasOrder p a d) :
    a ^ e % p = 1 ↔ d ∣ e := by
  constructor
  · intro he
    have he_eq : e = d * (e / d) + e % d := (Nat.div_add_mod e d).symm
    have hrem : a ^ (e % d) % p = 1 := by
      have h1 : (a ^ (d * (e / d)) * a ^ (e % d)) % p = 1 := by
        rw [← Nat.pow_add, ← he_eq]; exact he
      rw [Nat.pow_mul, Nat.mul_mod, Nat.pow_mod, hd.2.1, Nat.one_pow] at h1
      have hp2 := hp.1
      rw [Nat.mod_eq_of_lt (by omega : 1 < p), Nat.one_mul, Nat.mod_mod] at h1
      exact h1
    by_cases h0 : e % d = 0
    · exact Nat.dvd_of_mod_eq_zero h0
    · exfalso
      exact hd.2.2 (e % d) (Nat.pos_of_ne_zero h0) (Nat.mod_lt e (Nat.lt_of_lt_of_le Nat.zero_lt_one hd.1)) hrem
  · rintro ⟨q, rfl⟩
    rw [Nat.pow_mul, Nat.pow_mod, hd.2.1, Nat.one_pow]
    have hp2 := hp.1
    exact Nat.mod_eq_of_lt (by omega : 1 < p)

/-- If `a` has order `r` and `b` has order `s` with `gcd r s = 1`, then `(a * b) % p` has order `r * s`. -/
private theorem hasOrder_mul_coprime {p a b r s : Nat} (hp : IsPrime p)
    (ha : HasOrder p a r) (hb : HasOrder p b s) (hcop : Nat.gcd r s = 1) :
    HasOrder p ((a * b) % p) (r * s) := by
  have hp2 := hp.1
  have hpow_ab : ∀ k : Nat, ((a * b) % p) ^ k % p = (a ^ k * b ^ k) % p := by
    intro k
    rw [Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, Nat.mul_pow]
  refine ⟨Nat.mul_pos ha.1 hb.1, ?_, ?_⟩
  · rw [hpow_ab, Nat.mul_mod]
    have har : a ^ (r * s) % p = 1 := (hasOrder_dvd_iff hp ha).mpr ⟨s, rfl⟩
    have hbs : b ^ (r * s) % p = 1 := (hasOrder_dvd_iff hp hb).mpr ⟨r, Nat.mul_comm r s⟩
    rw [har, hbs, Nat.mul_one, Nat.mod_eq_of_lt (by omega : 1 < p)]
  · intro k hk1 hklt heq
    rw [hpow_ab] at heq
    -- Raise to power `s`: `a^(k*s) * b^(k*s) ≡ 1`, and `b^(k*s) ≡ 1`, so `a^(k*s) ≡ 1`, hence `r ∣ k*s`, so `r ∣ k`.
    have hks : a ^ (k * s) % p = 1 := by
      have h1 : ((a ^ k * b ^ k) ^ s) % p = 1 := by
        rw [Nat.pow_mod, heq, Nat.one_pow, Nat.mod_eq_of_lt (by omega : 1 < p)]
      rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_mod] at h1
      have hbs : b ^ (k * s) % p = 1 := (hasOrder_dvd_iff hp hb).mpr ⟨k, Nat.mul_comm k s⟩
      rw [hbs, Nat.mul_one, Nat.mod_mod] at h1
      exact h1
    have hrk : r ∣ k :=
      Nat.Coprime.dvd_of_dvd_mul_right hcop ((hasOrder_dvd_iff hp ha).mp hks)
    have hkr : b ^ (k * r) % p = 1 := by
      have h1 : ((a ^ k * b ^ k) ^ r) % p = 1 := by
        rw [Nat.pow_mod, heq, Nat.one_pow, Nat.mod_eq_of_lt (by omega : 1 < p)]
      rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_mod] at h1
      have har : a ^ (k * r) % p = 1 := (hasOrder_dvd_iff hp ha).mpr ⟨k, Nat.mul_comm k r⟩
      rw [har, Nat.one_mul, Nat.mod_mod] at h1
      exact h1
    have hsk : s ∣ k :=
      Nat.Coprime.dvd_of_dvd_mul_right (Nat.Coprime.symm hcop) ((hasOrder_dvd_iff hp hb).mp hkr)
    have hrsk : r * s ∣ k := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop hrk hsk
    have := Nat.le_of_dvd (by omega) hrsk
    omega

/-- For every prime power `q^e ∣ (p - 1)` (with `q` prime, `e >= 1`, `q^(e+1) ∤ (p - 1)`),
    there exists `c` with `1 <= c < p` and `HasOrder p c (q ^ e)`. -/
private theorem exists_elem_of_prime_pow_order (p q e : Nat) (hp : IsPrime p) (hq : IsPrime q)
    (he1 : 1 ≤ e) (hdvd : q ^ e ∣ p - 1) (hndvd : ¬ q ^ (e + 1) ∣ p - 1) :
    ∃ c : Nat, 1 ≤ c ∧ c < p ∧ HasOrder p c (q ^ e) := by
  have hp2 := hp.1
  have hq2 := hq.1
  have hqe_pos : 0 < q ^ e := Nat.pow_pos (by omega)
  have hq_dvd : q ∣ p - 1 := by
    match e with
    | 0 => omega
    | e' + 1 => exact Nat.dvd_trans ⟨q ^ e', by rw [Nat.pow_succ, Nat.mul_comm]⟩ hdvd
  let m := (p - 1) / q
  have hm_eq : m * q = p - 1 := Nat.div_mul_cancel hq_dvd
  have hm1 : 1 ≤ m := by
    have : 0 < p - 1 := by omega
    by_cases hm0 : m = 0
    · rw [hm0, Nat.zero_mul] at hm_eq; omega
    · exact Nat.pos_of_ne_zero hm0
  have hmlt : m < p - 1 := by
    have : m * 1 < m * q := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    rw [Nat.mul_one, hm_eq] at this; exact this
  obtain ⟨a, ha1, hap, ham_ne1⟩ := exists_pow_ne_one p m hp hm1 hmlt
  let t := (p - 1) / (q ^ e)
  have ht_eq : t * q ^ e = p - 1 := Nat.div_mul_cancel hdvd
  let c := a ^ t % p
  have hc_ne0 : c ≠ 0 := pow_mod_ne_zero hp ha1 hap
  have hc_lt : c < p := Nat.mod_lt _ (by omega)
  refine ⟨c, by omega, hc_lt, hqe_pos, ?_, ?_⟩
  · rw [Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.pow_mul, ht_eq]
    exact fermat_little p a hp ha1 hap
  · -- Suppose `c ^ k % p = 1` with `1 <= k < q ^ e`. Let `g = gcd k (q ^ e)`.
    -- Wait: simpler! Let `d` be the minimal positive exponent with `c ^ d % p = 1`.
    -- Then `d ∣ q ^ e` and `d < q ^ e`, so `d ∣ q ^ (e - 1)`, so `c ^ (q ^ (e - 1)) % p = 1`,
    -- which means `a ^ (t * q ^ (e - 1)) % p = 1`, i.e., `a ^ m % p = 1`, contradiction!
    intro k hk1 hklt hck
    -- Find the smallest positive `d <= k` with `c ^ d % p = 1`
    have hex_min : ∃ d : Nat, 1 ≤ d ∧ d ≤ k ∧ HasOrder p c d := by
      have aux : ∀ n : Nat, (∃ j : Nat, 1 ≤ j ∧ j ≤ n ∧ c ^ j % p = 1) →
          ∃ d : Nat, 1 ≤ d ∧ d ≤ n ∧ HasOrder p c d := by
        intro n
        induction n with
        | zero => rintro ⟨j, hj1, hj0, _⟩; omega
        | succ n ihn =>
          intro hex
          by_cases hprev : ∃ j : Nat, 1 ≤ j ∧ j ≤ n ∧ c ^ j % p = 1
          · obtain ⟨d, hd1, hdn, hord⟩ := ihn hprev
            exact ⟨d, hd1, by omega, hord⟩
          · obtain ⟨j, hj1, hjn, hcj⟩ := hex
            have hjeq : j = n + 1 := by
              apply Decidable.byContradiction
              intro hne
              exact hprev ⟨j, hj1, by omega, hcj⟩
            subst hjeq
            refine ⟨n + 1, hj1, Nat.le_refl _, hj1, hcj, ?_⟩
            intro r hr1 hrlt hcr
            exact hprev ⟨r, hr1, by omega, hcr⟩
      exact aux k ⟨k, hk1, Nat.le_refl k, hck⟩
    obtain ⟨d, hd1, hdk, hord_d⟩ := hex_min
    have hd_dvd : d ∣ q ^ e := (hasOrder_dvd_iff hp hord_d).mp (by
      rw [Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.pow_mul, ht_eq]
      exact fermat_little p a hp ha1 hap)
    -- Every divisor `d` of `q ^ e` with `d < q ^ e` divides `q ^ (e - 1)`!
    have hd_dvd_prev : d ∣ q ^ (e - 1) := by
      have aux_div : ∀ (r u : Nat), u ∣ q ^ r → ∃ s : Nat, s ≤ r ∧ u = q ^ s := by
        intro r
        induction r with
        | zero =>
          intro u hu
          rw [Nat.pow_zero] at hu
          have : u ≤ 1 := Nat.le_of_dvd (by decide) hu
          have : u ≠ 0 := by intro h0; subst h0; rcases hu with ⟨w, hw⟩; simp at hw
          exact ⟨0, Nat.le_refl 0, by rw [Nat.pow_zero]; omega⟩
        | succ r ihr =>
          intro u hu
          by_cases hqu : q ∣ u
          · rcases hqu with ⟨v, rfl⟩
            have hv : v ∣ q ^ r := by
              rcases hu with ⟨w, hw⟩
              rw [Nat.pow_succ, Nat.mul_comm (q ^ r) q, Nat.mul_assoc] at hw
              have := Nat.eq_of_mul_eq_mul_left (by omega : 0 < q) hw
              exact ⟨w, this⟩
            obtain ⟨s, hsr, rfl⟩ := ihr v hv
            exact ⟨s + 1, by omega, by rw [Nat.pow_succ, Nat.mul_comm]⟩
          · have hcop : Nat.gcd q u = 1 := by
              rcases hq.2 _ (Nat.gcd_dvd_left q u) with h1 | h2
              · exact h1
              · exact absurd (h2 ▸ Nat.gcd_dvd_right q u) hqu
            have hcop_pow : Nat.gcd (q ^ (r + 1)) u = 1 := Nat.Coprime.pow_left (r + 1) hcop
            have hu1 : u = 1 := by
              have : u ∣ Nat.gcd (q ^ (r + 1)) u := Nat.dvd_gcd hu (Nat.dvd_refl u)
              rw [hcop_pow] at this
              have hle := Nat.le_of_dvd (by decide) this
              have hne0 : u ≠ 0 := by intro h0; subst h0; rcases this with ⟨w, hw⟩; simp at hw
              omega
            exact ⟨0, Nat.zero_le _, by simp [hu1]⟩
      obtain ⟨s, hse, rfl⟩ := aux_div e d hd_dvd
      have hslt : s < e := by
        by_cases hseq : s = e
        · subst hseq; omega
        · omega
      exact ⟨q ^ (e - 1 - s), by rw [← Nat.pow_add]; congr 1; omega⟩
    have hc_prev : c ^ (q ^ (e - 1)) % p = 1 := (hasOrder_dvd_iff hp hord_d).mpr hd_dvd_prev
    rw [Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.pow_mul] at hc_prev
    have htm : t * q ^ (e - 1) = m := by
      have hmulq : (t * q ^ (e - 1)) * q = m * q := by
        have hpe : q ^ (e - 1) * q = q ^ e := by
          rw [← Nat.pow_succ]; congr 1; omega
        rw [Nat.mul_assoc, hpe, ht_eq, hm_eq]
      exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < q) hmulq
    rw [htm] at hc_prev
    exact ham_ne1 hc_prev

/-- Existence of a primitive root modulo every prime `p >= 2`. -/
private theorem exists_primitive_root (p : Nat) (hp : IsPrime p) :
    ∃ a : Nat, IsPrimitiveRoot p a := by
  have hp2 := hp.1
  -- Strong induction on `n`: for every `n ∣ (p - 1)` with `n >= 1`, there exists `a` with `1 <= a < p` and `HasOrder p a n`.
  have hex_ord : ∀ (bound n : Nat), n ≤ bound → 1 ≤ n → n ∣ p - 1 →
      ∃ a : Nat, 1 ≤ a ∧ a < p ∧ HasOrder p a n := by
    intro bound
    induction bound with
    | zero => intro n hn1 hn2 _; omega
    | succ bound ih =>
      intro n hnle hn1 hndvd
      by_cases hn_eq1 : n = 1
      · subst hn_eq1
        refine ⟨1, by decide, by omega, by decide, ?_, ?_⟩
        · rw [Nat.one_pow, Nat.mod_eq_of_lt (by omega : 1 < p)]
        · intro k hk1 hklt; omega
      · -- `n >= 2`: pick a prime `q ∣ n`, factor out the maximal power `q^e ∥ n`
        obtain ⟨q, hq, hqn⟩ := exists_prime_dvd n (by omega)
        have hq2 := hq.1
        -- Find maximal `e >= 1` such that `q ^ e ∣ n`
        have hex_max : ∀ (fuel : Nat), (∀ k, fuel < k → ¬ q ^ k ∣ n) →
            ∃ e : Nat, 1 ≤ e ∧ q ^ e ∣ n ∧ ¬ q ^ (e + 1) ∣ n := by
          intro fuel
          induction fuel with
          | zero =>
            intro hno
            exfalso
            exact hno 1 (by decide) (by rwa [Nat.pow_one])
          | succ fuel ihf =>
            intro hno
            by_cases hd : q ^ (fuel + 1) ∣ n
            · exact ⟨fuel + 1, by omega, hd, hno (fuel + 2) (by omega)⟩
            · exact ihf (fun k hk hkd => by
                by_cases hkeq : k = fuel + 1
                · subst hkeq; exact hd hkd
                · exact hno k (by omega) hkd)
        have hlt_pow : ∀ k : Nat, k < q ^ k := by
          intro k
          induction k with
          | zero => rw [Nat.pow_zero]; decide
          | succ k ihk =>
            rw [Nat.pow_succ]
            have h2le : q ^ k * 2 ≤ q ^ k * q := Nat.mul_le_mul_left (q ^ k) hq2
            omega
        have hbound_pow : ∀ k : Nat, n < k → ¬ q ^ k ∣ n := by
          intro k hk hkd
          have hle := Nat.le_of_dvd (by omega) hkd
          have hlt := hlt_pow k
          omega
        obtain ⟨e, he1, hqe_n, hqe1_n⟩ := hex_max n hbound_pow
        have hbound_p : ∀ k : Nat, p - 1 < k → ¬ q ^ k ∣ p - 1 := by
          intro k hk hkd
          have hle := Nat.le_of_dvd (by omega) hkd
          have hlt := hlt_pow k
          omega
        have hex_max_p : ∀ (fuel : Nat), (∀ k, fuel < k → ¬ q ^ k ∣ p - 1) →
            ∃ E : Nat, 1 ≤ E ∧ q ^ E ∣ p - 1 ∧ ¬ q ^ (E + 1) ∣ p - 1 := by
          intro fuel
          induction fuel with
          | zero =>
            intro hno
            exfalso
            exact hno 1 (by decide) (by rw [Nat.pow_one]; exact Nat.dvd_trans hqn hndvd)
          | succ fuel ihf =>
            intro hno
            by_cases hd : q ^ (fuel + 1) ∣ p - 1
            · exact ⟨fuel + 1, by omega, hd, hno (fuel + 2) (by omega)⟩
            · exact ihf (fun k hk hkd => by
                by_cases hkeq : k = fuel + 1
                · subst hkeq; exact hd hkd
                · exact hno k (by omega) hkd)
        obtain ⟨E, hE1, hqE_p, hqE1_p⟩ := hex_max_p (p - 1) hbound_p
        have heE : e ≤ E := by
          apply Decidable.byContradiction
          intro hgt
          have : q ^ (E + 1) ∣ q ^ e := ⟨q ^ (e - (E + 1)), by rw [← Nat.pow_add]; congr 1; omega⟩
          exact hqE1_p (Nat.dvd_trans this (Nat.dvd_trans hqe_n hndvd))
        -- Get element `c` of order `q ^ E`, then `c1 = c ^ (q ^ (E - e)) % p` has order `q ^ e`!
        obtain ⟨c, hc1, hcp, hord_c⟩ := exists_elem_of_prime_pow_order p q E hp hq hE1 hqE_p hqE1_p
        let c1 := c ^ (q ^ (E - e)) % p
        have hc1_ne0 : c1 ≠ 0 := pow_mod_ne_zero hp hc1 hcp
        have hc1_lt : c1 < p := Nat.mod_lt _ (by omega)
        have hord_c1 : HasOrder p c1 (q ^ e) := by
          have hqe_pos : 1 ≤ q ^ e := Nat.pow_pos (by omega)
          refine ⟨hqe_pos, ?_, ?_⟩
          · rw [Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.pow_mul, ← Nat.pow_add, Nat.sub_add_cancel heE]
            exact hord_c.2.1
          · intro k hk1 hklt hck
            rw [Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.pow_mul] at hck
            have hdvdE := (hasOrder_dvd_iff hp hord_c).mp hck
            have hqE_eq : q ^ E = q ^ (E - e) * q ^ e := by rw [← Nat.pow_add, Nat.sub_add_cancel heE]
            rw [hqE_eq] at hdvdE
            have hq_pos : 0 < q ^ (E - e) := Nat.pow_pos (by omega)
            have hqek : q ^ e ∣ k := by
              rcases hdvdE with ⟨w, hw⟩
              rw [Nat.mul_assoc] at hw
              exact ⟨w, Nat.eq_of_mul_eq_mul_left hq_pos hw⟩
            have := Nat.le_of_dvd (by omega) hqek
            omega
        -- Let `n' = n / (q ^ e)`. Then `n' < n`, `n' ∣ p - 1`, and `gcd (q ^ e) n' = 1`!
        let n' := n / (q ^ e)
        have hn_eq : q ^ e * n' = n := by rw [Nat.mul_comm]; exact Nat.div_mul_cancel hqe_n
        have hn'1 : 1 ≤ n' := by
          by_cases h0 : n' = 0
          · rw [h0, Nat.mul_zero] at hn_eq; omega
          · exact Nat.pos_of_ne_zero h0
        have hn'_lt : n' < n := by
          have hqe2 : 2 ≤ q ^ e := by
            match e with
            | 0 => omega
            | e' + 1 =>
              rw [Nat.pow_succ]
              have : 1 ≤ q ^ e' := Nat.pow_pos (by omega)
              have : 1 * q ≤ q ^ e' * q := Nat.mul_le_mul_right q this
              omega
          have : 1 * n' < q ^ e * n' := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
          rw [Nat.one_mul, hn_eq] at this; exact this
        have hn'_dvd : n' ∣ p - 1 := Nat.dvd_trans ⟨q ^ e, by rw [Nat.mul_comm, hn_eq]⟩ hndvd
        obtain ⟨b, hb1, hbp, hord_b⟩ := ih n' (by omega) hn'1 hn'_dvd
        have hcop_q : Nat.gcd q n' = 1 := by
          rcases hq.2 _ (Nat.gcd_dvd_left q n') with h1 | h2
          · exact h1
          · exfalso
            have hqn' : q ∣ n' := h2 ▸ Nat.gcd_dvd_right q n'
            rcases hqn' with ⟨w, hw⟩
            apply hqe1_n
            refine ⟨w, ?_⟩
            rw [Nat.pow_succ, Nat.mul_assoc, ← hw, hn_eq]
        have hcop : Nat.gcd (q ^ e) n' = 1 := Nat.Coprime.pow_left e hcop_q
        have hord_prod := hasOrder_mul_coprime hp hord_c1 hord_b hcop
        rw [hn_eq] at hord_prod
        have hne0 : (c1 * b) % p ≠ 0 := by
          intro h0
          rcases prime_dvd_mul hp (Nat.dvd_of_mod_eq_zero h0) with h1 | h2
          · have := Nat.le_of_dvd (by omega) h1; omega
          · have := Nat.le_of_dvd (by omega) h2; omega
        exact ⟨(c1 * b) % p, by omega, Nat.mod_lt _ (by omega), hord_prod⟩
  obtain ⟨a, ha1, hap, hord⟩ := hex_ord (p - 1) (p - 1) (Nat.le_refl _) (by omega) (Nat.dvd_refl _)
  refine ⟨a, ha1, hap, ?_⟩
  -- Since `a` has order `p - 1`, the map `k : Fin (p - 1) -> Fin (p - 1)` given by `(a^k % p) - 1`
  -- is injective, hence surjective!
  intro y hy1 hyp
  let f : Fin (p - 1) → Fin (p - 1) := fun k =>
    ⟨a ^ k.val % p - 1, by
      have hne0 := pow_mod_ne_zero hp ha1 hap (k := k.val)
      have hlt := Nat.mod_lt (a ^ k.val) (by omega : 0 < p)
      omega⟩
  have hf_inj : ∀ k1 k2 : Fin (p - 1), f k1 = f k2 → k1 = k2 := by
    intro k1 k2 hk
    have hval : a ^ k1.val % p = a ^ k2.val % p := by
      have h1 := congrArg Fin.val hk
      dsimp only [f] at h1
      have hne1 := pow_mod_ne_zero hp ha1 hap (k := k1.val)
      have hne2 := pow_mod_ne_zero hp ha1 hap (k := k2.val)
      omega
    have hlt_aux : ∀ u v : Nat, u < v → v < p - 1 → a ^ u % p = a ^ v % p → False := by
      intro u v huv hv huv_eq
      have hmul : (a ^ u * a ^ (v - u)) % p = (a ^ u * 1) % p := by
        rw [← Nat.pow_add, Nat.add_sub_of_le (by omega : u ≤ v), Nat.mul_one]
        exact huv_eq.symm
      have hcancel := prime_mul_cancel hp (pow_mod_ne_zero hp ha1 hap) hmul
      rw [Nat.mod_eq_of_lt (by omega : 1 < p)] at hcancel
      exact hord.2.2 (v - u) (by omega) (by omega) hcancel
    by_cases heq : k1.val = k2.val
    · exact Fin.ext heq
    · rcases Nat.lt_or_gt_of_ne heq with h | h
      · exact absurd hval (hlt_aux k1.val k2.val h k2.isLt)
      · exact absurd hval.symm (hlt_aux k2.val k1.val h k1.isLt)
  -- Any injective function `Fin m -> Fin m` is surjective!
  have inj_surj : ∀ (m : Nat) (φ : Fin m → Fin m),
      (∀ x y, φ x = φ y → x = y) → ∀ z : Fin m, ∃ x : Fin m, φ x = z := by
    intro m
    induction m with
    | zero => intro _ _ z; exact Fin.elim0 z
    | succ m ihm =>
      intro φ hφ z
      let last : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
      by_cases hzl : z = φ last
      · exact ⟨last, hzl.symm⟩
      · -- Map `Fin m -> Fin m` by omitting `φ last`
        let drop : (v : Fin (m + 1)) → v ≠ φ last → Fin m := fun v hv =>
          if hlt : v.val < (φ last).val then ⟨v.val, by omega⟩
          else ⟨v.val - 1, by
            have hne : v.val ≠ (φ last).val := fun h => hv (Fin.ext h)
            omega⟩
        have drop_inj : ∀ v1 v2 h1 h2, drop v1 h1 = drop v2 h2 → v1 = v2 := by
          intro v1 v2 h1 h2 heq
          dsimp only [drop] at heq
          have hne1 : v1.val ≠ (φ last).val := fun h => h1 (Fin.ext h)
          have hne2 : v2.val ≠ (φ last).val := fun h => h2 (Fin.ext h)
          split at heq <;> split at heq
          · exact Fin.ext (Fin.mk.inj heq)
          · have := Fin.mk.inj heq; omega
          · have := Fin.mk.inj heq; omega
          · have := Fin.mk.inj heq; exact Fin.ext (by omega)
        have hneq : ∀ i : Fin m, φ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ≠ φ last := fun i heq => by
          have := hφ _ _ heq
          have : i.val = m := Fin.mk.inj this
          omega
        let ψ : Fin m → Fin m := fun i =>
          drop (φ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (hneq i)
        have hψ_inj : ∀ i j, ψ i = ψ j → i = j := by
          intro i j hij
          dsimp only [ψ] at hij
          have hv := drop_inj _ _ (hneq i) (hneq j) hij
          have := hφ _ _ hv
          exact Fin.ext (Fin.mk.inj this)
        obtain ⟨i, hi⟩ := ihm ψ hψ_inj (drop z hzl)
        dsimp only [ψ] at hi
        refine ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, ?_⟩
        exact drop_inj _ _ (hneq i) hzl hi
  obtain ⟨k, hk⟩ := inj_surj (p - 1) f hf_inj ⟨y - 1, by omega⟩
  refine ⟨k.val, k.isLt, ?_⟩
  have hval := congrArg Fin.val hk
  dsimp only [f] at hval
  have hne0 := pow_mod_ne_zero hp ha1 hap (k := k.val)
  omega

/-- **Theorem 6 (Infinitely Many Counterexample Orders):**
    For every `N : Nat`, there exist an order `n >= N` and a Costas permutation `f : Fin n -> Fin n`
    satisfying Problem 15's blank-row cyclic-shift property that is NOT a `W_1^exp` array. -/
theorem problem15_infinitely_many_orders :
    ∀ N : Nat, ∃ (n : Nat) (f : Fin n → Fin n),
      N ≤ n ∧ HasBlankRowShiftCostas n f ∧ ¬ IsWelchExp n f := by
  intro N
  obtain ⟨p, hpN, hp⟩ := exists_prime_ge (max (N + 2) 5)
  have hp5 : 5 ≤ p := Nat.le_trans (Nat.le_max_right _ _) hpN
  have hNle : N ≤ p - 2 := by
    have : N + 2 ≤ p := Nat.le_trans (Nat.le_max_left _ _) hpN
    omega
  obtain ⟨a, ha⟩ := exists_primitive_root p hp
  obtain ⟨f, hf_shift, hf_notW⟩ := exists_golombG2_prime_counterexample p a a hp hp5 ha ha
  exact ⟨p - 2, f, hNle, hf_shift, hf_notW⟩

end CostasProblem15

#print axioms CostasProblem15.blankRowShiftCostas_iff_distinctModDiffs
#print axioms CostasProblem15.problem15_disproved
#print axioms CostasProblem15.problem15_disproved_n3
#print axioms CostasProblem15.problem15_disproved_prime_order
#print axioms CostasProblem15.problem15_disproved_neither_W1_nor_G2_n8
#print axioms CostasProblem15.golombG2_prime_refutes_problem15
#print axioms CostasProblem15.exists_golombG2_prime_counterexample
#print axioms CostasProblem15.problem15_infinitely_many_orders
