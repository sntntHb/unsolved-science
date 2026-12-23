/-!
# Resolution of Problem 5.4 (Lancien & Randrianantoanina, 2005) in the Metric-Space Setting

Source: V. K. Maslyuchenko and A. M. Plichko (eds.),
"Some Open Problems on Functional Analysis and Function Theory",
Extracta Mathematicae, Vol. 20, No. 1 (2005), pp. 51-70, Section 5, Problem 5.4 (p. 56).

Problem 5.4 asks whether for every pair of spaces (X, Y) there exists C > 0 such that
B(X, Y) = B_C(X, Y), where B_C(X, Y) is the set of exponents alpha in (0, 1] such that
every (K, alpha)-Holder map from a subset of X into Y extends to a (C * K, alpha)-Holder
map on all of X, and B(X, Y) = Union_{C >= 1} B_C(X, Y).
The authors explicitly note (p. 56) that the questions make sense in both the metric-space
and Banach-space settings.

We construct an explicit pair of metric spaces (X, d) and (Y, rho) such that:
1. B(X, Y) = (0, 1) exactly.
2. For every C > 0, B(X, Y) != B_C(X, Y) (in fact, there exists alpha in (0, 1) with
   alpha in B(X, Y) and alpha not in B_C(X, Y)).

Everything is constructed from first principles in pure Lean 4 (Init only, zero external imports).
-/

namespace Problem5_4

/-! ## Section 1: Auxiliary Rational Lemmas -/

section RatAux

theorem rat_lt_of_not_le {a b : Rat} (h : ¬ b ≤ a) : a < b := by
  have := @Rat.le_total a b
  grind

theorem rat_le_of_not_lt {a b : Rat} (h : ¬ b < a) : a ≤ b := by
  have := @Rat.le_total a b
  grind

theorem rat_mid_lt {a b : Rat} (h : a < b) : a < (a + b) / 2 ∧ (a + b) / 2 < b := by
  grind

theorem rat_pow_nonneg {q : Rat} (hq : 0 ≤ q) : ∀ n : Nat, 0 ≤ q ^ n
  | 0 => by simp; grind
  | n + 1 => by
    rw [Rat.pow_succ]
    exact Rat.mul_nonneg (rat_pow_nonneg hq n) hq

theorem rat_pow_pos {q : Rat} (hq : 0 < q) : ∀ n : Nat, 0 < q ^ n
  | 0 => by simp; grind
  | n + 1 => by
    rw [Rat.pow_succ]
    exact Rat.mul_pos (rat_pow_pos hq n) hq

theorem rat_pow_lt_pow {p q : Rat} (hp : 0 ≤ p) (hpq : p < q) :
    ∀ {n : Nat}, 0 < n → p ^ n < q ^ n
  | 0, h => by omega
  | 1, _ => by simpa using hpq
  | n + 2, _ => by
    have ih := rat_pow_lt_pow hp hpq (n := n + 1) (by omega)
    have hp2 : p ^ (n + 2) = p ^ (n + 1) * p := Rat.pow_succ p (n + 1)
    have hq2 : q ^ (n + 2) = q ^ (n + 1) * q := Rat.pow_succ q (n + 1)
    rw [hp2, hq2]
    have h1 : p ^ (n + 1) * p ≤ p ^ (n + 1) * q := by
      have hnn := rat_pow_nonneg hp (n + 1)
      have := Rat.mul_nonneg hnn (show 0 ≤ q - p by grind)
      grind
    have h2 : p ^ (n + 1) * q < q ^ (n + 1) * q := by
      have hq : 0 < q := by grind
      have := Rat.mul_pos (show 0 < q ^ (n + 1) - p ^ (n + 1) by grind) hq
      grind
    grind

theorem rat_pow_le_pow {p q : Rat} (hp : 0 ≤ p) (hpq : p ≤ q) (n : Nat) :
    p ^ n ≤ q ^ n := by
  cases n with
  | zero => simp
  | succ k =>
    by_cases heq : p = q
    · rw [heq]; exact Rat.le_refl
    · have hlt : p < q := by grind
      have := rat_pow_lt_pow hp hlt (n := k + 1) (by omega)
      grind

theorem rat_pow_mul (a b : Rat) : ∀ n : Nat, (a * b) ^ n = a ^ n * b ^ n
  | 0 => by simp
  | n + 1 => by
    rw [Rat.pow_succ, Rat.pow_succ, Rat.pow_succ, rat_pow_mul a b n]
    grind

theorem rat_pow_add (a : Rat) (m : Nat) : ∀ n : Nat, a ^ (m + n) = a ^ m * a ^ n
  | 0 => by simp
  | n + 1 => by
    rw [Nat.add_succ, Rat.pow_succ, Rat.pow_succ, rat_pow_add a m n]
    grind

theorem rat_pow_pow (a : Rat) (m : Nat) : ∀ n : Nat, (a ^ m) ^ n = a ^ (m * n)
  | 0 => by simp
  | n + 1 => by
    rw [Rat.pow_succ, rat_pow_pow a m n, Nat.mul_succ, rat_pow_add]

theorem rat_pow_ge_one {q : Rat} (hq : 1 ≤ q) : ∀ n : Nat, 1 ≤ q ^ n
  | 0 => by simp
  | n + 1 => by
    rw [Rat.pow_succ]
    have ih := rat_pow_ge_one hq n
    have := Rat.mul_nonneg (show 0 ≤ q ^ n - 1 by grind) (show 0 ≤ q by grind)
    grind

theorem rat_pow_le_one {q : Rat} (h0 : 0 ≤ q) (h1 : q ≤ 1) : ∀ n : Nat, q ^ n ≤ 1
  | 0 => by simp
  | n + 1 => by
    rw [Rat.pow_succ]
    have ih := rat_pow_le_one h0 h1 n
    have hnn := rat_pow_nonneg h0 n
    have := Rat.mul_nonneg hnn (show 0 ≤ 1 - q by grind)
    grind

theorem rat_one_add_pow_le {eps : Rat} (h0 : 0 ≤ eps) :
    ∀ n : Nat, eps ≤ 1 → (1 + eps) ^ n ≤ 1 + (3 ^ n : Rat) * eps
  | 0, _ => by simp; grind
  | n + 1, h1 => by
    rw [Rat.pow_succ, Rat.pow_succ]
    have ih := rat_one_add_pow_le h0 n h1
    have h1pe : 0 ≤ 1 + eps := by grind
    have h2 : (1 + eps) ^ n * (1 + eps) ≤ (1 + (3 ^ n : Rat) * eps) * (1 + eps) := by
      have := Rat.mul_nonneg (show 0 ≤ (1 + (3 ^ n : Rat) * eps) - (1 + eps) ^ n by grind) h1pe
      grind
    have h3n : (1 : Rat) ≤ (3 ^ n : Rat) := rat_pow_ge_one (by grind) n
    have he2 : eps * eps ≤ eps := by
      have := Rat.mul_nonneg h0 (show 0 ≤ 1 - eps by grind)
      grind
    have h3 : (3 ^ n : Rat) * (eps * eps) ≤ (3 ^ n : Rat) * eps := by
      have := Rat.mul_nonneg (show 0 ≤ (3 ^ n : Rat) by grind) (show 0 ≤ eps - eps * eps by grind)
      grind
    have h4 : eps ≤ (3 ^ n : Rat) * eps := by
      have := Rat.mul_nonneg (show 0 ≤ (3 ^ n : Rat) - 1 by grind) h0
      grind
    have h5 : (1 + (3 ^ n : Rat) * eps) * (1 + eps) ≤ 1 + (3 ^ n : Rat) * 3 * eps := by grind
    exact Rat.le_trans h2 h5

theorem rat_exists_pow_lt {q r : Rat} (hq : 0 ≤ q) (k : Nat) (hk : 0 < k)
    (hqr : q ^ k < r) : ∃ q' : Rat, q < q' ∧ q' ^ k < r := by
  by_cases hq0 : q = 0
  · subst hq0
    have hr0 : 0 < r := by
      have : (0 : Rat) ^ k = 0 := by
        cases k with
        | zero => omega
        | succ m => rw [Rat.pow_succ]; simp
      grind
    by_cases hr1 : r ≤ 1
    · refine ⟨r / 2, by grind, ?_⟩
      have h0 : 0 ≤ r / 2 := by grind
      have h1 : r / 2 ≤ 1 := by grind
      cases k with
      | zero => omega
      | succ m =>
        rw [Rat.pow_succ]
        have hm := rat_pow_le_one h0 h1 m
        have := Rat.mul_nonneg (show 0 ≤ 1 - (r / 2) ^ m by grind) h0
        grind
    · refine ⟨1 / 2, by grind, ?_⟩
      have h1 := rat_pow_le_one (q := 1 / 2) (by grind) (by grind) k
      grind
  · have hqp : 0 < q := by grind
    have hqkp : 0 < q ^ k := rat_pow_pos hqp k
    have hdiff : 0 < r - q ^ k := by grind
    let M : Rat := (3 ^ k : Rat) * q ^ k
    have hMp : 0 < M := Rat.mul_pos (rat_pow_pos (by grind) k) hqkp
    let eps : Rat := if (r - q ^ k) / (2 * M) ≤ 1 then (r - q ^ k) / (2 * M) else 1
    have heps_pos : 0 < eps := by
      dsimp [eps]
      split
      · have hinv : 0 < (2 * M)⁻¹ := Rat.inv_pos.mpr (by grind)
        have : (r - q ^ k) / (2 * M) = (r - q ^ k) * (2 * M)⁻¹ := by grind
        rw [this]
        exact Rat.mul_pos hdiff hinv
      · grind
    have heps_le1 : eps ≤ 1 := by
      dsimp [eps]
      split <;> grind
    have heps_bound : eps * M < r - q ^ k := by
      dsimp [eps]
      split
      · have h1 : (r - q ^ k) / (2 * M) * M = (r - q ^ k) / 2 := by
          have hMne : M ≠ 0 := by grind
          grind
        grind
      · rename_i hnot
        have hgt : 1 < (r - q ^ k) / (2 * M) := rat_lt_of_not_le hnot
        have h2Mp : 0 < 2 * M := by grind
        have hmul : 2 * M < r - q ^ k := by
          have := Rat.mul_pos (show 0 < (r - q ^ k) / (2 * M) - 1 by grind) h2Mp
          have hne : (2 * M) ≠ 0 := by grind
          have hcancel : (r - q ^ k) / (2 * M) * (2 * M) = r - q ^ k := by grind
          grind
        grind
    refine ⟨q * (1 + eps), ?_, ?_⟩
    · have := Rat.mul_pos hqp heps_pos
      grind
    · rw [rat_pow_mul]
      have h1 := rat_one_add_pow_le (show 0 ≤ eps by grind) k heps_le1
      have hmul : q ^ k * (1 + eps) ^ k ≤ q ^ k * (1 + (3 ^ k : Rat) * eps) := by
        have := Rat.mul_nonneg (show 0 ≤ q ^ k by grind)
          (show 0 ≤ (1 + (3 ^ k : Rat) * eps) - (1 + eps) ^ k by grind)
        grind
      have hrewrite : q ^ k * (1 + (3 ^ k : Rat) * eps) = q ^ k + eps * M := by
        dsimp [M]; grind
      grind

theorem rat_exists_nat_gt (q : Rat) : ∃ n : Nat, q < (n : Rat) := by
  refine ⟨q.num.natAbs + 1, ?_⟩
  rw [Rat.lt_iff]
  have hden : 1 ≤ q.den := by
    have := q.den_nz; omega
  have hnum : ((q.num.natAbs + 1 : Nat) : Rat).num = ((q.num.natAbs + 1 : Nat) : Int) := rfl
  have hden2 : ((q.num.natAbs + 1 : Nat) : Rat).den = 1 := rfl
  rw [hnum, hden2]
  have h1 : q.num ≤ (q.num.natAbs : Int) := by omega
  have h2 : ((q.num.natAbs + 1 : Nat) : Int) * 1 ≤ ((q.num.natAbs + 1 : Nat) : Int) * (q.den : Int) := by
    exact Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  omega

end RatAux

/-! ## Section 2: Dedekind Reals -/

structure Real where
  L : Rat → Prop
  nonempty : ∃ q, L q
  bounded : ∃ q, ¬ L q
  downward : ∀ {p q}, L q → p < q → L p
  no_max : ∀ {p}, L p → ∃ q, p < q ∧ L q

namespace Real

theorem ext {x y : Real} (h : ∀ q, x.L q ↔ y.L q) : x = y := by
  cases x; cases y; congr; funext q; exact propext (h q)

def le (x y : Real) : Prop := ∀ q, x.L q → y.L q
def lt (x y : Real) : Prop := ∃ q, y.L q ∧ ¬ x.L q

instance : LE Real := ⟨Real.le⟩
instance : LT Real := ⟨Real.lt⟩

theorem le_refl (x : Real) : x ≤ x := fun _ h => h
theorem le_trans {x y z : Real} (h1 : x ≤ y) (h2 : y ≤ z) : x ≤ z :=
  fun q hq => h2 q (h1 q hq)
theorem le_antisymm {x y : Real} (h1 : x ≤ y) (h2 : y ≤ x) : x = y :=
  Real.ext fun q => ⟨h1 q, h2 q⟩

theorem not_L_of_ge {x : Real} {p q : Rat} (hp : ¬ x.L p) (hpq : p ≤ q) : ¬ x.L q := by
  intro hq
  by_cases heq : p = q
  · subst heq; exact hp hq
  · exact hp (x.downward hq (by grind))

theorem lt_of_L_not_L {x : Real} {p q : Rat} (hp : x.L p) (hq : ¬ x.L q) : p < q := by
  exact Classical.byContradiction fun h => not_L_of_ge hq (rat_le_of_not_lt h) hp

theorem le_total (x y : Real) : x ≤ y ∨ y ≤ x := by
  by_cases h : x ≤ y
  · exact Or.inl h
  · right
    intro q hqy
    have hnot : ∃ p, x.L p ∧ ¬ y.L p :=
      Classical.byContradiction fun hall => h fun p hpx =>
        Classical.byContradiction fun hpy => hall ⟨p, hpx, hpy⟩
    rcases hnot with ⟨p, hpx, hnpy⟩
    have hqp : q < p := lt_of_L_not_L hqy hnpy
    exact x.downward hpx hqp

theorem lt_iff_le_not_le {x y : Real} : x < y ↔ x ≤ y ∧ ¬ y ≤ x := by
  constructor
  · rintro ⟨q, hqy, hnqx⟩
    refine ⟨?_, fun hyx => hnqx (hyx q hqy)⟩
    intro p hpx
    exact y.downward hqy (lt_of_L_not_L hpx hnqx)
  · rintro ⟨_, hnyx⟩
    exact Classical.byContradiction fun h => hnyx fun q hqy =>
      Classical.byContradiction fun hnqx => h ⟨q, hqy, hnqx⟩

theorem not_le_iff_lt {x y : Real} : ¬ x ≤ y ↔ y < x := by
  constructor
  · intro h
    have htot := le_total x y
    rw [lt_iff_le_not_le]
    cases htot with
    | inl hxy => exact False.elim (h hxy)
    | inr hyx => exact ⟨hyx, h⟩
  · intro h hxy
    exact (lt_iff_le_not_le.mp h).2 hxy

theorem not_lt_iff_le {x y : Real} : ¬ x < y ↔ y ≤ x := by
  rw [← not_le_iff_lt]; exact Classical.not_not

theorem le_of_lt {x y : Real} (h : x < y) : x ≤ y := (lt_iff_le_not_le.mp h).1

theorem lt_of_lt_of_le {x y z : Real} (h1 : x < y) (h2 : y ≤ z) : x < z := by
  rcases h1 with ⟨q, hqy, hnqx⟩
  exact ⟨q, h2 q hqy, hnqx⟩

theorem lt_of_le_of_lt {x y z : Real} (h1 : x ≤ y) (h2 : y < z) : x < z := by
  rcases h2 with ⟨q, hqz, hnqy⟩
  exact ⟨q, hqz, fun hqx => hnqy (h1 q hqx)⟩

theorem lt_trans {x y z : Real} (h1 : x < y) (h2 : y < z) : x < z :=
  lt_of_lt_of_le h1 (le_of_lt h2)

theorem lt_irrefl (x : Real) : ¬ x < x := fun h => (lt_iff_le_not_le.mp h).2 (le_refl x)

def ofRat (r : Rat) : Real where
  L q := q < r
  nonempty := ⟨r - 1, by grind⟩
  bounded := ⟨r, by grind⟩
  downward hq hpq := by grind
  no_max {p} hp := ⟨(p + r) / 2, by grind, by grind⟩

def ofNat (n : Nat) : Real := ofRat (n : Rat)

instance (n : Nat) : OfNat Real n := ⟨ofNat n⟩

theorem zero_def : (0 : Real) = ofRat 0 := rfl
theorem one_def : (1 : Real) = ofRat 1 := rfl
theorem ofNat_def (n : Nat) : ofNat n = ofRat (n : Rat) := rfl

theorem ofRat_lt_iff {a b : Rat} : ofRat a < ofRat b ↔ a < b := by
  constructor
  · rintro ⟨q, hqb, hnqa⟩
    change q < b at hqb
    change ¬ q < a at hnqa
    grind
  · intro hab
    exact ⟨a, hab, by change ¬ a < a; grind⟩

theorem ofRat_le_iff {a b : Rat} : ofRat a ≤ ofRat b ↔ a ≤ b := by
  rw [← not_lt_iff_le, ofRat_lt_iff]
  constructor
  · exact rat_le_of_not_lt
  · intro h hlt; grind

theorem ofRat_lt_self_iff {r : Rat} {x : Real} : ofRat r < x ↔ x.L r := by
  constructor
  · rintro ⟨q, hqx, hnq⟩
    change ¬ q < r at hnq
    by_cases heq : r = q
    · rw [heq]; exact hqx
    · exact x.downward hqx (by grind)
  · intro hxr
    exact ⟨r, hxr, by change ¬ r < r; grind⟩

theorem self_le_ofRat_iff {x : Real} {r : Rat} : x ≤ ofRat r ↔ ¬ x.L r := by
  rw [← not_lt_iff_le, ofRat_lt_self_iff]

theorem self_lt_ofRat_iff {x : Real} {r : Rat} : x < ofRat r ↔ ∃ q, q < r ∧ ¬ x.L q := by
  constructor
  · rintro ⟨q, hqr, hnqx⟩; exact ⟨q, hqr, hnqx⟩
  · rintro ⟨q, hqr, hnqx⟩; exact ⟨q, hqr, hnqx⟩

theorem ofRat_le_self_iff {r : Rat} {x : Real} : ofRat r ≤ x ↔ ∀ q, q < r → x.L q :=
  Iff.rfl

theorem exists_rat_between {x y : Real} (h : x < y) : ∃ q : Rat, x < ofRat q ∧ ofRat q < y := by
  rcases h with ⟨p, hpy, hnpx⟩
  rcases y.no_max hpy with ⟨q, hpq, hqy⟩
  refine ⟨q, ?_, ofRat_lt_self_iff.mpr hqy⟩
  exact ⟨p, hpq, hnpx⟩

theorem archimedean (x : Real) : ∃ n : Nat, x < ofNat n := by
  rcases x.bounded with ⟨q, hnq⟩
  rcases rat_exists_nat_gt q with ⟨n, hqn⟩
  exact ⟨n, self_lt_ofRat_iff.mpr ⟨q, hqn, hnq⟩⟩

/-! ### Completeness: Supremum and Infimum -/

def sSup (S : Real → Prop) (hne : ∃ x, S x) (hbdd : ∃ M, ∀ x, S x → x ≤ M) : Real where
  L q := ∃ x, S x ∧ x.L q
  nonempty := by
    rcases hne with ⟨x, hx⟩
    rcases x.nonempty with ⟨q, hq⟩
    exact ⟨q, x, hx, hq⟩
  bounded := by
    rcases hbdd with ⟨M, hM⟩
    rcases M.bounded with ⟨q, hnq⟩
    exact ⟨q, fun ⟨x, hx, hxq⟩ => hnq (hM x hx q hxq)⟩
  downward := by
    rintro p _ ⟨x, hx, hxq⟩ hpq
    exact ⟨x, hx, x.downward hxq hpq⟩
  no_max := by
    rintro p ⟨x, hx, hxp⟩
    rcases x.no_max hxp with ⟨q, hpq, hxq⟩
    exact ⟨q, hpq, x, hx, hxq⟩

theorem le_sSup {S : Real → Prop} {hne : ∃ x, S x} {hbdd : ∃ M, ∀ x, S x → x ≤ M}
    {x : Real} (hx : S x) : x ≤ sSup S hne hbdd :=
  fun _ hq => ⟨x, hx, hq⟩

theorem sSup_le {S : Real → Prop} {hne : ∃ x, S x} {hbdd : ∃ M, ∀ x, S x → x ≤ M}
    {M : Real} (hM : ∀ x, S x → x ≤ M) : sSup S hne hbdd ≤ M :=
  fun q ⟨x, hx, hxq⟩ => hM x hx q hxq

/-! ### Addition and Negation -/

def add (x y : Real) : Real where
  L q := ∃ a b, x.L a ∧ y.L b ∧ q = a + b
  nonempty := by
    rcases x.nonempty with ⟨a, ha⟩
    rcases y.nonempty with ⟨b, hb⟩
    exact ⟨a + b, a, b, ha, hb, rfl⟩
  bounded := by
    rcases x.bounded with ⟨a, ha⟩
    rcases y.bounded with ⟨b, hb⟩
    refine ⟨a + b, ?_⟩
    rintro ⟨a', b', ha', hb', heq⟩
    have h1 := lt_of_L_not_L ha' ha
    have h2 := lt_of_L_not_L hb' hb
    grind
  downward := by
    rintro p q ⟨a, b, ha, hb, rfl⟩ hpq
    exact ⟨p - b, b, x.downward ha (by grind), hb, by grind⟩
  no_max := by
    rintro p ⟨a, b, ha, hb, rfl⟩
    rcases x.no_max ha with ⟨a', haa', ha'⟩
    exact ⟨a' + b, by grind, a', b, ha', hb, rfl⟩

instance : Add Real := ⟨Real.add⟩

theorem add_comm (x y : Real) : x + y = y + x := by
  apply Real.ext; intro q; constructor
  · rintro ⟨a, b, ha, hb, rfl⟩; exact ⟨b, a, hb, ha, by grind⟩
  · rintro ⟨a, b, ha, hb, rfl⟩; exact ⟨b, a, hb, ha, by grind⟩

theorem add_assoc (x y z : Real) : x + y + z = x + (y + z) := by
  apply Real.ext; intro q; constructor
  · rintro ⟨ab, c, ⟨a, b, ha, hb, rfl⟩, hc, rfl⟩
    exact ⟨a, b + c, ha, ⟨b, c, hb, hc, rfl⟩, by grind⟩
  · rintro ⟨a, bc, ha, ⟨b, c, hb, hc, rfl⟩, rfl⟩
    exact ⟨a + b, c, ⟨a, b, ha, hb, rfl⟩, hc, by grind⟩

theorem add_zero (x : Real) : x + 0 = x := by
  apply Real.ext; intro q; constructor
  · rintro ⟨a, b, ha, hb, rfl⟩
    change b < 0 at hb
    exact x.downward ha (by grind)
  · intro hq
    rcases x.no_max hq with ⟨a, hqa, ha⟩
    exact ⟨a, q - a, ha, by change q - a < 0; grind, by grind⟩

theorem zero_add (x : Real) : 0 + x = x := by rw [add_comm, add_zero]

theorem add_le_add {x₁ x₂ y₁ y₂ : Real} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) :
    x₁ + y₁ ≤ x₂ + y₂ := by
  rintro q ⟨a, b, ha, hb, rfl⟩
  exact ⟨a, b, hx a ha, hy b hb, rfl⟩

theorem add_ofRat (a b : Rat) : ofRat a + ofRat b = ofRat (a + b) := by
  apply Real.ext; intro q; constructor
  · rintro ⟨p, r, hp, hr, rfl⟩
    change p < a at hp; change r < b at hr; change p + r < a + b; grind
  · intro hq
    change q < a + b at hq
    let d := (a + b - q) / 2
    exact ⟨a - d, b - d, by change a - d < a; grind, by change b - d < b; grind, by grind⟩

def neg (x : Real) : Real where
  L q := ∃ r, q < r ∧ ¬ x.L (-r)
  nonempty := by
    rcases x.bounded with ⟨r, hr⟩
    exact ⟨-r - 1, -r, by grind, by simpa using hr⟩
  bounded := by
    rcases x.nonempty with ⟨r, hr⟩
    refine ⟨-r, ?_⟩
    rintro ⟨s, hrs, hns⟩
    exact hns (x.downward hr (by grind))
  downward := by
    rintro p q ⟨r, hqr, hnr⟩ hpq
    exact ⟨r, by grind, hnr⟩
  no_max := by
    rintro p ⟨r, hpr, hnr⟩
    exact ⟨(p + r) / 2, by grind, r, by grind, hnr⟩

instance : Neg Real := ⟨Real.neg⟩
instance : Sub Real := ⟨fun x y => x + (-y)⟩

theorem sub_def (x y : Real) : x - y = x + (-y) := rfl

theorem neg_ofRat (a : Rat) : -(ofRat a) = ofRat (-a) := by
  apply Real.ext; intro q; constructor
  · rintro ⟨r, hqr, hnr⟩
    change ¬ (-r < a) at hnr
    change q < -a; grind
  · intro hq
    change q < -a at hq
    exact ⟨(q + -a) / 2, by grind, by change ¬ (-( (q + -a) / 2 ) < a); grind⟩

theorem add_neg_cancel (x : Real) : x + (-x) = 0 := by
  apply Real.ext; intro q; constructor
  · rintro ⟨a, b, ha, ⟨r, hbr, hnr⟩, rfl⟩
    have h1 := lt_of_L_not_L ha hnr
    change a + b < 0; grind
  · intro hq
    change q < 0 at hq
    -- Find a in x.L and r not in x.L with r - a < -q
    -- Pick any a0 in x.L and b0 not in x.L; step by d = (-q)/3
    rcases x.nonempty with ⟨a0, ha0⟩
    rcases x.bounded with ⟨b0, hb0⟩
    let d : Rat := (-q) / 3
    have hd : 0 < d := by grind
    -- By induction find n such that a0 + n * d in x.L and a0 + (n+1) * d not in x.L
    have hex : ∃ n : Nat, x.L (a0 + (n : Rat) * d) ∧ ¬ x.L (a0 + ((n + 1 : Nat) : Rat) * d) := by
      rcases rat_exists_nat_gt ((b0 - a0) / d) with ⟨N, hN⟩
      have hnotN : ¬ x.L (a0 + (N : Rat) * d) := by
        apply not_L_of_ge hb0
        have hmul : b0 - a0 < (N : Rat) * d := by
          have := Rat.mul_pos (show 0 < (N : Rat) - (b0 - a0) / d by grind) hd
          have hdne : d ≠ 0 := by grind
          have hcan : (b0 - a0) / d * d = b0 - a0 := by grind
          grind
        grind
      -- Strong induction on N
      suffices ∀ k : Nat, ¬ x.L (a0 + (k : Rat) * d) →
          ∃ n : Nat, x.L (a0 + (n : Rat) * d) ∧ ¬ x.L (a0 + ((n + 1 : Nat) : Rat) * d) from
        this N hnotN
      intro k
      induction k with
      | zero =>
        intro h0; exfalso; apply h0
        have : a0 + ((0 : Nat) : Rat) * d = a0 := by simp; grind
        rw [this]; exact ha0
      | succ m ih =>
        intro hm1
        by_cases hm : x.L (a0 + (m : Rat) * d)
        · exact ⟨m, hm, hm1⟩
        · exact ih hm
    rcases hex with ⟨n, hn, hn1⟩
    let a := a0 + (n : Rat) * d
    let r := a0 + ((n + 1 : Nat) : Rat) * d
    have hra : r - a = d := by
      dsimp [a, r]; rw [Rat.natCast_add]; simp; grind
    refine ⟨a, q - a, hn, ?_, by grind⟩
    refine ⟨-r, ?_, ?_⟩
    · grind
    · have : - -r = r := by grind
      rw [this]; exact hn1

theorem neg_add_cancel (x : Real) : (-x) + x = 0 := by rw [add_comm, add_neg_cancel]

theorem neg_neg (x : Real) : -(-x) = x := by
  have h1 : -(-x) = -(-x) + (x + (-x)) := by rw [add_neg_cancel, add_zero]
  rw [h1, ← add_assoc, add_comm (-(-x)) x, add_assoc, neg_add_cancel, add_zero]

theorem neg_le_neg {x y : Real} (h : x ≤ y) : -y ≤ -x := by
  rintro q ⟨r, hqr, hnr⟩
  exact ⟨r, hqr, fun hxr => hnr (h (-r) hxr)⟩

theorem add_lt_add_right {x y : Real} (z : Real) (h : x < y) : x + z < y + z := by
  rw [lt_iff_le_not_le]
  refine ⟨add_le_add (le_of_lt h) (le_refl z), ?_⟩
  intro hle
  have h1 := add_le_add hle (le_refl (-z))
  rw [add_assoc, add_assoc, add_neg_cancel, add_zero, add_zero] at h1
  exact (lt_iff_le_not_le.mp h).2 h1

theorem add_lt_add_left {x y : Real} (z : Real) (h : x < y) : z + x < z + y := by
  rw [add_comm z x, add_comm z y]; exact add_lt_add_right z h

theorem sub_nonneg {x y : Real} : 0 ≤ x - y ↔ y ≤ x := by
  constructor
  · intro h
    have h1 := add_le_add h (le_refl y)
    rw [zero_add, sub_def, add_assoc, neg_add_cancel, add_zero] at h1
    exact h1
  · intro h
    have h1 := add_le_add h (le_refl (-y))
    rw [add_neg_cancel] at h1
    exact h1

theorem sub_pos {x y : Real} : 0 < x - y ↔ y < x := by
  rw [← not_le_iff_lt, ← not_le_iff_lt]
  constructor
  · intro h hxy; apply h
    have := add_le_add hxy (le_refl (-y))
    rw [add_neg_cancel] at this; exact this
  · intro h hle; apply h
    have := add_le_add hle (le_refl y)
    rw [zero_add, sub_def, add_assoc, neg_add_cancel, add_zero] at this; exact this

theorem sub_self (x : Real) : x - x = 0 := add_neg_cancel x

theorem neg_sub (x y : Real) : -(x - y) = y - x := by
  have h : (x - y) + (y - x) = 0 := by
    rw [sub_def, sub_def, add_assoc, ← add_assoc (-y) y (-x), neg_add_cancel, zero_add, add_neg_cancel]
  have h2 : -(x - y) = -(x - y) + ((x - y) + (y - x)) := by rw [h, add_zero]
  rw [h2, ← add_assoc, neg_add_cancel, zero_add]

theorem neg_add (x y : Real) : -(x + y) = (-x) + (-y) := by
  have h : (x + y) + ((-x) + (-y)) = 0 := by
    rw [add_assoc, ← add_assoc y (-x) (-y), add_comm y (-x), add_assoc (-x) y (-y),
        add_neg_cancel, add_zero, add_neg_cancel]
  have h2 : -(x + y) = -(x + y) + ((x + y) + ((-x) + (-y))) := by rw [h, add_zero]
  rw [h2, ← add_assoc, neg_add_cancel, zero_add]

/-! ### Absolute Value -/

noncomputable def abs (x : Real) : Real :=
  @ite Real (0 ≤ x) (Classical.propDecidable _) x (-x)

theorem abs_of_nonneg {x : Real} (h : 0 ≤ x) : abs x = x := by
  unfold abs; split
  · rfl
  · rename_i h'; exact False.elim (h' h)

theorem abs_of_neg {x : Real} (h : ¬ 0 ≤ x) : abs x = -x := by
  unfold abs; split
  · rename_i h'; exact False.elim (h h')
  · rfl

theorem neg_zero : -(0 : Real) = 0 := by
  rw [zero_def, neg_ofRat]; simp

theorem abs_nonneg (x : Real) : 0 ≤ abs x := by
  by_cases h : 0 ≤ x
  · rw [abs_of_nonneg h]; exact h
  · rw [abs_of_neg h]
    have hlt : x < 0 := not_le_iff_lt.mp h
    have := neg_le_neg (le_of_lt hlt)
    rwa [neg_zero] at this

theorem abs_neg (x : Real) : abs (-x) = abs x := by
  by_cases h : 0 ≤ x
  · by_cases h0 : x = 0
    · subst h0; rw [neg_zero]
    · have hpos : 0 < x := by
        rw [lt_iff_le_not_le]; exact ⟨h, fun hx0 => h0 (le_antisymm hx0 h)⟩
      have hneg : ¬ 0 ≤ -x := by
        intro hnx
        have := add_le_add hnx (le_refl x)
        rw [zero_add, neg_add_cancel] at this
        exact (lt_iff_le_not_le.mp hpos).2 this
      rw [abs_of_nonneg h, abs_of_neg hneg, neg_neg]
  · have hlt : x < 0 := not_le_iff_lt.mp h
    have hnn : 0 ≤ -x := by
      have := neg_le_neg (le_of_lt hlt)
      rwa [neg_zero] at this
    rw [abs_of_neg h, abs_of_nonneg hnn]

theorem abs_sub_comm (x y : Real) : abs (x - y) = abs (y - x) := by
  rw [← neg_sub x y, abs_neg]

theorem abs_eq_zero {x : Real} : abs x = 0 ↔ x = 0 := by
  constructor
  · intro h
    by_cases hx : 0 ≤ x
    · rw [abs_of_nonneg hx] at h; exact h
    · rw [abs_of_neg hx] at h
      have h1 : x = -(-x) := (neg_neg x).symm
      rw [h1, h, neg_zero]
  · intro h; subst h; rw [abs_of_nonneg (le_refl 0)]

theorem le_abs_self (x : Real) : x ≤ abs x := by
  by_cases h : 0 ≤ x
  · rw [abs_of_nonneg h]; exact le_refl x
  · rw [abs_of_neg h]
    have hlt := not_le_iff_lt.mp h
    have hnn : 0 ≤ -x := by
      have := neg_le_neg (le_of_lt hlt); rwa [neg_zero] at this
    exact le_trans (le_of_lt hlt) hnn

theorem neg_le_abs_self (x : Real) : -x ≤ abs x := by
  rw [← abs_neg]; exact le_abs_self (-x)

theorem abs_le_iff {x y : Real} : abs x ≤ y ↔ -y ≤ x ∧ x ≤ y := by
  constructor
  · intro h
    refine ⟨?_, le_trans (le_abs_self x) h⟩
    have := neg_le_neg (le_trans (neg_le_abs_self x) h)
    rwa [neg_neg] at this
  · rintro ⟨h1, h2⟩
    by_cases h : 0 ≤ x
    · rw [abs_of_nonneg h]; exact h2
    · rw [abs_of_neg h]
      have := neg_le_neg h1; rwa [neg_neg] at this

theorem abs_add_le (x y : Real) : abs (x + y) ≤ abs x + abs y := by
  rw [abs_le_iff]
  refine ⟨?_, add_le_add (le_abs_self x) (le_abs_self y)⟩
  rw [neg_add]
  have h1 := neg_le_neg (neg_le_abs_self x); rw [neg_neg] at h1
  have h2 := neg_le_neg (neg_le_abs_self y); rw [neg_neg] at h2
  exact add_le_add h1 h2

theorem abs_sub_le (x y z : Real) : abs (x - z) ≤ abs (x - y) + abs (y - z) := by
  have h : x - z = (x - y) + (y - z) := by
    rw [sub_def, sub_def, sub_def, add_assoc, ← add_assoc (-y) y (-z), neg_add_cancel, zero_add]
  rw [h]
  exact abs_add_le (x - y) (y - z)

/-! ### Infimum (via Negation of Supremum) -/

def sInf (S : Real → Prop) (hne : ∃ x, S x) (hbdd : ∃ m, ∀ x, S x → m ≤ x) : Real :=
  -(sSup (fun y => S (-y))
    (by rcases hne with ⟨x, hx⟩; exact ⟨-x, by rwa [neg_neg]⟩)
    (by rcases hbdd with ⟨m, hm⟩; exact ⟨-m, fun y hy => by
          have := neg_le_neg (hm (-y) hy); rwa [neg_neg] at this⟩))

theorem sInf_le {S : Real → Prop} {hne : ∃ x, S x} {hbdd : ∃ m, ∀ x, S x → m ≤ x}
    {x : Real} (hx : S x) : sInf S hne hbdd ≤ x := by
  unfold sInf
  have h1 : -x ≤ sSup (fun y => S (-y))
      (by rcases hne with ⟨z, hz⟩; exact ⟨-z, by rwa [neg_neg]⟩)
      (by rcases hbdd with ⟨m, hm⟩; exact ⟨-m, fun y hy => by
            have := neg_le_neg (hm (-y) hy); rwa [neg_neg] at this⟩) :=
    le_sSup (by rwa [neg_neg])
  have h2 := neg_le_neg h1
  rwa [neg_neg] at h2

theorem le_sInf {S : Real → Prop} {hne : ∃ x, S x} {hbdd : ∃ m, ∀ x, S x → m ≤ x}
    {m : Real} (hm : ∀ x, S x → m ≤ x) : m ≤ sInf S hne hbdd := by
  unfold sInf
  have h1 : sSup (fun y => S (-y))
      (by rcases hne with ⟨z, hz⟩; exact ⟨-z, by rwa [neg_neg]⟩)
      (by rcases hbdd with ⟨m0, hm0⟩; exact ⟨-m0, fun y hy => by
            have := neg_le_neg (hm0 (-y) hy); rwa [neg_neg] at this⟩) ≤ -m :=
    sSup_le fun y hy => by
      have := neg_le_neg (hm (-y) hy); rwa [neg_neg] at this
  have h2 := neg_le_neg h1
  rwa [neg_neg] at h2

/-! ### Multiplication, Powers, and Positive Inverses -/

def mulNonneg (x y : Real) : Real where
  L q := q < 0 ∨ ∃ a b, 0 < a ∧ 0 < b ∧ x.L a ∧ y.L b ∧ q < a * b
  nonempty := ⟨-1, Or.inl (by grind)⟩
  bounded := by
    rcases x.bounded with ⟨a0, ha0⟩
    rcases y.bounded with ⟨b0, hb0⟩
    let A : Rat := if 0 ≤ a0 then a0 else 0
    let B : Rat := if 0 ≤ b0 then b0 else 0
    have hA0 : 0 ≤ A := by dsimp [A]; split <;> grind
    have hB0 : 0 ≤ B := by dsimp [B]; split <;> grind
    have hAB0 : 0 ≤ A * B := Rat.mul_nonneg hA0 hB0
    refine ⟨A * B, ?_⟩
    rintro (hneg | ⟨a, b, ha_pos, hb_pos, hax, hby, hlt⟩)
    · grind
    · have ha_lt : a < A := by
        have h1 := lt_of_L_not_L hax ha0
        dsimp [A]; split <;> grind
      have hb_lt : b < B := by
        have h1 := lt_of_L_not_L hby hb0
        dsimp [B]; split <;> grind
      have hab_lt : a * b < A * B := by
        have h1 : a * b < A * b := by
          have := Rat.mul_pos (show 0 < A - a by grind) hb_pos; grind
        have h2 : A * b < A * B := by
          have := Rat.mul_pos (show 0 < A by grind) (show 0 < B - b by grind); grind
        grind
      grind
  downward := by
    rintro p _ (hneg | ⟨a, b, ha, hb, hax, hby, hlt⟩) hpq
    · exact Or.inl (by grind)
    · exact Or.inr ⟨a, b, ha, hb, hax, hby, by grind⟩
  no_max := by
    rintro p (hneg | ⟨a, b, ha, hb, hax, hby, hlt⟩)
    · exact ⟨p / 2, by grind, Or.inl (by grind)⟩
    · exact ⟨(p + a * b) / 2, by grind, Or.inr ⟨a, b, ha, hb, hax, hby, by grind⟩⟩

noncomputable def mul (x y : Real) : Real :=
  @ite Real (0 ≤ x) (Classical.propDecidable _)
    (@ite Real (0 ≤ y) (Classical.propDecidable _) (mulNonneg x y) (-(mulNonneg x (-y))))
    (@ite Real (0 ≤ y) (Classical.propDecidable _) (-(mulNonneg (-x) y)) (mulNonneg (-x) (-y)))

noncomputable instance : Mul Real := ⟨Real.mul⟩

theorem zero_le_one : (0 : Real) ≤ 1 := ofRat_le_iff.mpr (by grind)
theorem zero_lt_one : (0 : Real) < 1 := ofRat_lt_iff.mpr (by grind)

theorem mul_of_nonneg {x y : Real} (hx : 0 ≤ x) (hy : 0 ≤ y) : x * y = mulNonneg x y := by
  change mul x y = mulNonneg x y
  unfold mul
  simp [hx, hy]

theorem mulNonneg_nonneg (x y : Real) : 0 ≤ mulNonneg x y := by
  intro q hq
  change q < 0 at hq
  exact Or.inl hq

theorem mul_nonneg {x y : Real} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ x * y := by
  rw [mul_of_nonneg hx hy]; exact mulNonneg_nonneg x y

theorem mul_pos {x y : Real} (hx : 0 < x) (hy : 0 < y) : 0 < x * y := by
  rw [mul_of_nonneg (le_of_lt hx) (le_of_lt hy)]
  have hx0 : x.L 0 := ofRat_lt_self_iff.mp hx
  have hy0 : y.L 0 := ofRat_lt_self_iff.mp hy
  rcases x.no_max hx0 with ⟨a, ha0, hax⟩
  rcases y.no_max hy0 with ⟨b, hb0, hby⟩
  exact ofRat_lt_self_iff.mpr (Or.inr ⟨a, b, ha0, hb0, hax, hby, Rat.mul_pos ha0 hb0⟩)

theorem mulNonneg_comm (x y : Real) : mulNonneg x y = mulNonneg y x := by
  apply Real.ext; intro q; constructor
  · rintro (h | ⟨a, b, ha, hb, hax, hby, hlt⟩)
    · exact Or.inl h
    · exact Or.inr ⟨b, a, hb, ha, hby, hax, by grind⟩
  · rintro (h | ⟨a, b, ha, hb, hax, hby, hlt⟩)
    · exact Or.inl h
    · exact Or.inr ⟨b, a, hb, ha, hby, hax, by grind⟩

theorem mul_comm_nonneg {x y : Real} (hx : 0 ≤ x) (hy : 0 ≤ y) : x * y = y * x := by
  rw [mul_of_nonneg hx hy, mul_of_nonneg hy hx, mulNonneg_comm]

theorem mulNonneg_assoc (x y z : Real) :
    mulNonneg (mulNonneg x y) z = mulNonneg x (mulNonneg y z) := by
  apply Real.ext; intro q; constructor
  · rintro (h | ⟨ab, c, hab_pos, hc_pos, hab, hcz, hlt⟩)
    · exact Or.inl h
    · rcases hab with (hneg | ⟨a, b, ha, hb, hax, hby, hab_lt⟩)
      · grind
      · have hq_lt : q < a * (b * c) := by
          have := Rat.mul_pos (show 0 < a * b - ab by grind) hc_pos
          grind
        -- Pick bc' slightly less than b*c so that q < a * bc' and bc' > 0
        let bc' := if 0 < q then (q / a + b * c) / 2 else (b * c) / 2
        have hbc'_pos : 0 < bc' := by
          dsimp [bc']; split
          · have hqa : 0 < q / a := by
              have := Rat.inv_pos.mpr ha
              have h1 : q / a = q * a⁻¹ := by grind
              rw [h1]; exact Rat.mul_pos (by assumption) this
            have hbc : 0 < b * c := Rat.mul_pos hb hc_pos
            grind
          · have hbc : 0 < b * c := Rat.mul_pos hb hc_pos; grind
        have hbc'_lt : bc' < b * c := by
          dsimp [bc']; split
          · have hqa : q / a < b * c := by
              have hinv : 0 < a⁻¹ := Rat.inv_pos.mpr ha
              have := Rat.mul_pos (show 0 < a * (b * c) - q by grind) hinv
              have h1 : q / a = q * a⁻¹ := by grind
              have h2 : a * (b * c) * a⁻¹ = b * c := by
                have hane : a ≠ 0 := by grind
                grind
              grind
            grind
          · have hbc : 0 < b * c := Rat.mul_pos hb hc_pos; grind
        have hq_lt' : q < a * bc' := by
          dsimp [bc']; split
          · have hqa : q / a < b * c := by
              have hinv : 0 < a⁻¹ := Rat.inv_pos.mpr ha
              have := Rat.mul_pos (show 0 < a * (b * c) - q by grind) hinv
              have h1 : q / a = q * a⁻¹ := by grind
              have h2 : a * (b * c) * a⁻¹ = b * c := by
                have hane : a ≠ 0 := by grind
                grind
              grind
            have hmid : q / a < (q / a + b * c) / 2 := by grind
            have := Rat.mul_pos ha (show 0 < (q / a + b * c) / 2 - q / a by grind)
            have hane : a ≠ 0 := by grind
            have hcan : a * (q / a) = q := by grind
            grind
          · rename_i hnq
            have : 0 < a * (b * c / 2) := Rat.mul_pos ha (by have := Rat.mul_pos hb hc_pos; grind)
            grind
        exact Or.inr ⟨a, bc', ha, hbc'_pos, hax, Or.inr ⟨b, c, hb, hc_pos, hby, hcz, hbc'_lt⟩, hq_lt'⟩
  · rintro (h | ⟨a, bc, ha_pos, hbc_pos, hax, hbc, hlt⟩)
    · exact Or.inl h
    · rcases hbc with (hneg | ⟨b, c, hb, hc, hby, hcz, hbc_lt⟩)
      · grind
      · have hq_lt : q < (a * b) * c := by
          have := Rat.mul_pos ha_pos (show 0 < b * c - bc by grind)
          grind
        let ab' := if 0 < q then (q / c + a * b) / 2 else (a * b) / 2
        have hab'_pos : 0 < ab' := by
          dsimp [ab']; split
          · have hqc : 0 < q / c := by
              have := Rat.inv_pos.mpr hc
              have h1 : q / c = q * c⁻¹ := by grind
              rw [h1]; exact Rat.mul_pos (by assumption) this
            have hab : 0 < a * b := Rat.mul_pos ha_pos hb
            grind
          · have hab : 0 < a * b := Rat.mul_pos ha_pos hb; grind
        have hab'_lt : ab' < a * b := by
          dsimp [ab']; split
          · have hqc : q / c < a * b := by
              have hinv : 0 < c⁻¹ := Rat.inv_pos.mpr hc
              have := Rat.mul_pos (show 0 < (a * b) * c - q by grind) hinv
              have h1 : q / c = q * c⁻¹ := by grind
              have h2 : (a * b) * c * c⁻¹ = a * b := by
                have hcne : c ≠ 0 := by grind
                grind
              grind
            grind
          · have hab : 0 < a * b := Rat.mul_pos ha_pos hb; grind
        have hq_lt' : q < ab' * c := by
          dsimp [ab']; split
          · have hqc : q / c < a * b := by
              have hinv : 0 < c⁻¹ := Rat.inv_pos.mpr hc
              have := Rat.mul_pos (show 0 < (a * b) * c - q by grind) hinv
              have h1 : q / c = q * c⁻¹ := by grind
              have h2 : (a * b) * c * c⁻¹ = a * b := by
                have hcne : c ≠ 0 := by grind
                grind
              grind
            have := Rat.mul_pos (show 0 < (q / c + a * b) / 2 - q / c by grind) hc
            have hcne : c ≠ 0 := by grind
            have hcan : q / c * c = q := by grind
            grind
          · rename_i hnq
            have : 0 < (a * b / 2) * c := Rat.mul_pos (by have := Rat.mul_pos ha_pos hb; grind) hc
            grind
        exact Or.inr ⟨ab', c, hab'_pos, hc, Or.inr ⟨a, b, ha_pos, hb, hax, hby, hab'_lt⟩, hcz, hq_lt'⟩

theorem mul_assoc_nonneg {x y z : Real} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    (x * y) * z = x * (y * z) := by
  rw [mul_of_nonneg hx hy, mul_of_nonneg hy hz,
      mul_of_nonneg (mulNonneg_nonneg x y) hz, mul_of_nonneg hx (mulNonneg_nonneg y z),
      mulNonneg_assoc x y z]

theorem mul_zero_nonneg {x : Real} (hx : 0 ≤ x) : x * 0 = 0 := by
  rw [mul_of_nonneg hx (le_refl 0)]
  apply Real.ext; intro q; constructor
  · rintro (h | ⟨_, b, _, hb, _, hb0, _⟩)
    · exact h
    · change b < 0 at hb0; grind
  · intro hq; exact Or.inl hq

theorem zero_mul_nonneg {x : Real} (hx : 0 ≤ x) : 0 * x = 0 := by
  rw [mul_comm_nonneg (le_refl 0) hx, mul_zero_nonneg hx]

theorem mul_one_nonneg {x : Real} (hx : 0 ≤ x) : x * 1 = x := by
  rw [mul_of_nonneg hx zero_le_one]
  apply Real.ext; intro q; constructor
  · rintro (h | ⟨a, b, ha, hb, hax, hb1, hlt⟩)
    · exact hx q h
    · change b < 1 at hb1
      have : a * b < a := by
        have := Rat.mul_pos ha (show 0 < 1 - b by grind); grind
      exact x.downward hax (by grind)
  · intro hqx
    by_cases hq0 : q < 0
    · exact Or.inl hq0
    · rcases x.no_max hqx with ⟨a, hqa, hax⟩
      have ha_pos : 0 < a := by grind
      by_cases hq_eq0 : q = 0
      · subst hq_eq0
        exact Or.inr ⟨a, 1 / 2, ha_pos, by grind, hax, by change (1 : Rat) / 2 < 1; grind,
          Rat.mul_pos ha_pos (by grind)⟩
      · have hqp : 0 < q := by grind
        let b := (q / a + 1) / 2
        have hqa_lt1 : q / a < 1 := by
          have hinv : 0 < a⁻¹ := Rat.inv_pos.mpr ha_pos
          have := Rat.mul_pos (show 0 < a - q by grind) hinv
          have h1 : q / a = q * a⁻¹ := by grind
          have h2 : a * a⁻¹ = 1 := by
            have hane : a ≠ 0 := by grind
            grind
          grind
        have hb_pos : 0 < b := by
          have hqa_pos : 0 < q / a := by
            have hinv : 0 < a⁻¹ := Rat.inv_pos.mpr ha_pos
            have h1 : q / a = q * a⁻¹ := by grind
            rw [h1]; exact Rat.mul_pos hqp hinv
          dsimp [b]; grind
        have hb_lt1 : b < 1 := by dsimp [b]; grind
        have hq_lt : q < a * b := by
          have := Rat.mul_pos ha_pos (show 0 < b - q / a by dsimp [b]; grind)
          have hane : a ≠ 0 := by grind
          have hcan : a * (q / a) = q := by grind
          grind
        exact Or.inr ⟨a, b, ha_pos, hb_pos, hax, hb_lt1, hq_lt⟩

theorem one_mul_nonneg {x : Real} (hx : 0 ≤ x) : 1 * x = x := by
  rw [mul_comm_nonneg zero_le_one hx, mul_one_nonneg hx]

theorem mul_le_mul_nonneg {x₁ x₂ y₁ y₂ : Real}
    (hx₁ : 0 ≤ x₁) (hy₁ : 0 ≤ y₁) (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) :
    x₁ * y₁ ≤ x₂ * y₂ := by
  rw [mul_of_nonneg hx₁ hy₁, mul_of_nonneg (le_trans hx₁ hx) (le_trans hy₁ hy)]
  rintro q (h | ⟨a, b, ha, hb, hax, hby, hlt⟩)
  · exact Or.inl h
  · exact Or.inr ⟨a, b, ha, hb, hx a hax, hy b hby, hlt⟩

theorem mul_ofRat_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ofRat a * ofRat b = ofRat (a * b) := by
  rw [mul_of_nonneg (ofRat_le_iff.mpr ha) (ofRat_le_iff.mpr hb)]
  apply Real.ext; intro q; constructor
  · rintro (h | ⟨a', b', ha', hb', ha'a, hb'b, hlt⟩)
    · change q < a * b
      have := Rat.mul_nonneg ha hb; grind
    · change a' < a at ha'a; change b' < b at hb'b; change q < a * b
      have h1 : a' * b' < a * b' := by
        have := Rat.mul_pos (show 0 < a - a' by grind) hb'; grind
      have h2 : a * b' < a * b := by
        have := Rat.mul_pos (show 0 < a by grind) (show 0 < b - b' by grind); grind
      grind
  · intro hq
    change q < a * b at hq
    by_cases hq0 : q < 0
    · exact Or.inl hq0
    · have hab_pos : 0 < a * b := by grind
      have ha_pos : 0 < a := by
        exact Classical.byContradiction fun hna => by
          have ha0 : a = 0 := by grind
          subst ha0; grind
      have hb_pos : 0 < b := by
        exact Classical.byContradiction fun hnb => by
          have hb0 : b = 0 := by grind
          subst hb0; grind
      -- Pick a' < a, b' < b with q < a' * b'
      by_cases hq_eq : q = 0
      · subst hq_eq
        exact Or.inr ⟨a / 2, b / 2, by grind, by grind, by change a / 2 < a; grind,
          by change b / 2 < b; grind, Rat.mul_pos (by grind) (by grind)⟩
      · have hqp : 0 < q := by grind
        have hqb_lt_a : q / b < a := by
          have hinv : 0 < b⁻¹ := Rat.inv_pos.mpr hb_pos
          have := Rat.mul_pos (show 0 < a * b - q by grind) hinv
          have h1 : q / b = q * b⁻¹ := by grind
          have h2 : a * b * b⁻¹ = a := by
            have hbne : b ≠ 0 := by grind
            grind
          grind
        let a' := (q / b + a) / 2
        have ha'_pos : 0 < a' := by
          have hqb_pos : 0 < q / b := by
            have hinv : 0 < b⁻¹ := Rat.inv_pos.mpr hb_pos
            have h1 : q / b = q * b⁻¹ := by grind
            rw [h1]; exact Rat.mul_pos hqp hinv
          dsimp [a']; grind
        have ha'_lt : a' < a := by dsimp [a']; grind
        have hqa'_lt_b : q / a' < b := by
          have h1 : q < a' * b := by
            have := Rat.mul_pos (show 0 < a' - q / b by dsimp [a']; grind) hb_pos
            have hbne : b ≠ 0 := by grind
            have hcan : q / b * b = q := by grind
            grind
          have hinv : 0 < a'⁻¹ := Rat.inv_pos.mpr ha'_pos
          have := Rat.mul_pos (show 0 < a' * b - q by grind) hinv
          have h2 : q / a' = q * a'⁻¹ := by grind
          have h3 : a' * b * a'⁻¹ = b := by
            have ha'ne : a' ≠ 0 := by grind
            grind
          grind
        let b' := (q / a' + b) / 2
        have hb'_pos : 0 < b' := by
          have hqa'_pos : 0 < q / a' := by
            have hinv : 0 < a'⁻¹ := Rat.inv_pos.mpr ha'_pos
            have h1 : q / a' = q * a'⁻¹ := by grind
            rw [h1]; exact Rat.mul_pos hqp hinv
          dsimp [b']; grind
        have hb'_lt : b' < b := by dsimp [b']; grind
        have hq_lt : q < a' * b' := by
          have := Rat.mul_pos ha'_pos (show 0 < b' - q / a' by dsimp [b']; grind)
          have ha'ne : a' ≠ 0 := by grind
          have hcan : a' * (q / a') = q := by grind
          grind
        exact Or.inr ⟨a', b', ha'_pos, hb'_pos, ha'_lt, hb'_lt, hq_lt⟩

theorem left_distrib_nonneg {x y z : Real} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    x * (y + z) = x * y + x * z := by
  by_cases hy0 : y = 0
  · subst hy0; rw [zero_add, mul_zero_nonneg hx, zero_add]
  by_cases hz0 : z = 0
  · subst hz0; rw [add_zero, mul_zero_nonneg hx, add_zero]
  by_cases hx0 : x = 0
  · subst hx0
    have hyz : 0 ≤ y + z := by have := add_le_add hy hz; rwa [add_zero] at this
    rw [zero_mul_nonneg hyz, zero_mul_nonneg hy, zero_mul_nonneg hz, add_zero]
  have hy_pos : 0 < y := lt_iff_le_not_le.mpr ⟨hy, fun h => hy0 (le_antisymm h hy)⟩
  have hz_pos : 0 < z := lt_iff_le_not_le.mpr ⟨hz, fun h => hz0 (le_antisymm h hz)⟩
  have hx_pos : 0 < x := lt_iff_le_not_le.mpr ⟨hx, fun h => hx0 (le_antisymm h hx)⟩
  have hyz : 0 ≤ y + z := by have := add_le_add hy hz; rwa [add_zero] at this
  rw [mul_of_nonneg hx hyz, mul_of_nonneg hx hy, mul_of_nonneg hx hz]
  apply Real.ext; intro q; constructor
  · rintro (h | ⟨a, bc, ha, hbc, hax, ⟨b, c, hby, hcz, rfl⟩, hlt⟩)
    · exact ⟨q / 2, q / 2, Or.inl (by grind), Or.inl (by grind), by grind⟩
    · have hb_pos : ∃ b', 0 < b' ∧ y.L b' ∧ b ≤ b' := by
        by_cases hbp : 0 < b
        · exact ⟨b, hbp, hby, by grind⟩
        · rcases y.no_max (ofRat_lt_self_iff.mp hy_pos) with ⟨b', hb'0, hb'y⟩
          exact ⟨b', hb'0, hb'y, by grind⟩
      have hc_pos : ∃ c', 0 < c' ∧ z.L c' ∧ c ≤ c' := by
        by_cases hcp : 0 < c
        · exact ⟨c, hcp, hcz, by grind⟩
        · rcases z.no_max (ofRat_lt_self_iff.mp hz_pos) with ⟨c', hc'0, hc'z⟩
          exact ⟨c', hc'0, hc'z, by grind⟩
      rcases hb_pos with ⟨b', hb'0, hb'y, hbb'⟩
      rcases hc_pos with ⟨c', hc'0, hc'z, hcc'⟩
      have hq_lt : q < a * b' + a * c' := by
        have h1 : a * (b + c) ≤ a * (b' + c') := by
          have := Rat.mul_nonneg (show 0 ≤ a by grind) (show 0 ≤ (b' + c') - (b + c) by grind)
          grind
        grind
      let d := (a * b' + a * c' - q) / 2
      have hd : 0 < d := by dsimp [d]; grind
      exact ⟨a * b' - d, a * c' - d,
        Or.inr ⟨a, b', ha, hb'0, hax, hb'y, by dsimp [d]; grind⟩,
        Or.inr ⟨a, c', ha, hc'0, hax, hc'z, by dsimp [d]; grind⟩,
        by dsimp [d]; grind⟩
  · rintro ⟨q₁, q₂, hq₁, hq₂, rfl⟩
    by_cases hq12 : q₁ + q₂ < 0
    · exact Or.inl hq12
    · -- At least one of q₁, q₂ is >= 0, so we can extract positive witnesses for both
      have hw1 : ∃ a₁ b₁, 0 < a₁ ∧ 0 < b₁ ∧ x.L a₁ ∧ y.L b₁ ∧ q₁ < a₁ * b₁ := by
        rcases hq₁ with (hneg | h)
        · rcases x.no_max (ofRat_lt_self_iff.mp hx_pos) with ⟨a₁, ha₁0, ha₁x⟩
          rcases y.no_max (ofRat_lt_self_iff.mp hy_pos) with ⟨b₁, hb₁0, hb₁y⟩
          exact ⟨a₁, b₁, ha₁0, hb₁0, ha₁x, hb₁y, by have := Rat.mul_pos ha₁0 hb₁0; grind⟩
        · exact h
      have hw2 : ∃ a₂ c₂, 0 < a₂ ∧ 0 < c₂ ∧ x.L a₂ ∧ z.L c₂ ∧ q₂ < a₂ * c₂ := by
        rcases hq₂ with (hneg | h)
        · rcases x.no_max (ofRat_lt_self_iff.mp hx_pos) with ⟨a₂, ha₂0, ha₂x⟩
          rcases z.no_max (ofRat_lt_self_iff.mp hz_pos) with ⟨c₂, hc₂0, hc₂z⟩
          exact ⟨a₂, c₂, ha₂0, hc₂0, ha₂x, hc₂z, by have := Rat.mul_pos ha₂0 hc₂0; grind⟩
        · exact h
      rcases hw1 with ⟨a₁, b₁, ha₁, hb₁, ha₁x, hb₁y, hlt₁⟩
      rcases hw2 with ⟨a₂, c₂, ha₂, hc₂, ha₂x, hc₂z, hlt₂⟩
      let a := if a₁ ≤ a₂ then a₂ else a₁
      have ha_pos : 0 < a := by dsimp [a]; split <;> grind
      have hax : x.L a := by dsimp [a]; split <;> assumption
      have ha1_le : a₁ ≤ a := by dsimp [a]; split <;> grind
      have ha2_le : a₂ ≤ a := by dsimp [a]; split <;> grind
      have h1 : a₁ * b₁ ≤ a * b₁ := by
        have := Rat.mul_nonneg (show 0 ≤ a - a₁ by grind) (show 0 ≤ b₁ by grind); grind
      have h2 : a₂ * c₂ ≤ a * c₂ := by
        have := Rat.mul_nonneg (show 0 ≤ a - a₂ by grind) (show 0 ≤ c₂ by grind); grind
      exact Or.inr ⟨a, b₁ + c₂, ha_pos, by grind, hax, ⟨b₁, c₂, hb₁y, hc₂z, rfl⟩, by grind⟩

theorem right_distrib_nonneg {x y z : Real} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    (x + y) * z = x * z + y * z := by
  have hxy : 0 ≤ x + y := by have := add_le_add hx hy; rwa [add_zero] at this
  rw [mul_comm_nonneg hxy hz, left_distrib_nonneg hz hx hy,
      mul_comm_nonneg hz hx, mul_comm_nonneg hz hy]

theorem mul_lt_mul_of_pos_left {x y z : Real} (hx : 0 < x) (hy : 0 ≤ y) (hyz : y < z) :
    x * y < x * z := by
  have hdiff : 0 < z - y := sub_pos.mpr hyz
  have hprod : 0 < x * (z - y) := mul_pos hx hdiff
  have hz_eq : z = y + (z - y) := by
    rw [sub_def, add_comm y (z + -y), add_assoc, neg_add_cancel, add_zero]
  have hdist : x * z = x * y + x * (z - y) := by
    conv => lhs; rw [hz_eq]
    exact left_distrib_nonneg (le_of_lt hx) hy (le_of_lt hdiff)
  rw [hdist]
  have := add_lt_add_left (x * y) hprod
  rwa [add_zero] at this

theorem mul_lt_mul_of_pos_right {x y z : Real} (hz : 0 < z) (hx : 0 ≤ x) (hxy : x < y) :
    x * z < y * z := by
  rw [mul_comm_nonneg hx (le_of_lt hz), mul_comm_nonneg (le_trans hx (le_of_lt hxy)) (le_of_lt hz)]
  exact mul_lt_mul_of_pos_left hz hx hxy

/-! ### Positive Inverse -/

def invPos (x : Real) (hx : 0 < x) : Real where
  L q := q ≤ 0 ∨ ∃ r, 0 < r ∧ ¬ x.L r ∧ q * r < 1
  nonempty := ⟨0, Or.inl (by grind)⟩
  bounded := by
    rcases x.no_max (ofRat_lt_self_iff.mp hx) with ⟨a, ha0, hax⟩
    refine ⟨1 / a, ?_⟩
    rintro (hle | ⟨r, hr0, hnr, hlt⟩)
    · have : 0 < 1 / a := by
        have hinv := Rat.inv_pos.mpr ha0
        have h1 : (1 : Rat) / a = 1 * a⁻¹ := by grind
        grind
      grind
    · have har : a < r := lt_of_L_not_L hax hnr
      have h1 : 1 / a * a = 1 := by
        have hane : a ≠ 0 := by grind
        grind
      have h2 : 1 / a * a < 1 / a * r := by
        have hinv : 0 < 1 / a := by
          have := Rat.inv_pos.mpr ha0
          have : (1 : Rat) / a = 1 * a⁻¹ := by grind
          grind
        have := Rat.mul_pos hinv (show 0 < r - a by grind); grind
      grind
  downward := by
    rintro p q (hle | ⟨r, hr0, hnr, hlt⟩) hpq
    · exact Or.inl (by grind)
    · exact Or.inr ⟨r, hr0, hnr, by
        have := Rat.mul_pos (show 0 < q - p by grind) hr0; grind⟩
  no_max := by
    rintro p (hle | ⟨r, hr0, hnr, hlt⟩)
    · rcases x.bounded with ⟨r, hnr⟩
      have hr0 : 0 < r := lt_of_L_not_L (ofRat_lt_self_iff.mp hx) hnr
      have h2r : 0 < 2 * r := by grind
      have hinv : 0 < 1 / (2 * r) := by
        have := Rat.inv_pos.mpr h2r
        have : (1 : Rat) / (2 * r) = 1 * (2 * r)⁻¹ := by grind
        grind
      have hprod : 1 / (2 * r) * r < 1 := by
        have hrne : r ≠ 0 := by grind
        have : 1 / (2 * r) * r = 1 / 2 := by grind
        grind
      exact ⟨1 / (2 * r), by grind, Or.inr ⟨r, hr0, hnr, hprod⟩⟩
    · have hinv : 0 < r⁻¹ := Rat.inv_pos.mpr hr0
      have hp_lt : p < 1 / r := by
        have := Rat.mul_pos (show 0 < 1 - p * r by grind) hinv
        have hrne : r ≠ 0 := by grind
        have h1 : 1 / r = 1 * r⁻¹ := by grind
        have h2 : p * r * r⁻¹ = p := by grind
        grind
      let p' := (p + 1 / r) / 2
      have hp'r : p' * r < 1 := by
        have hrne : r ≠ 0 := by grind
        have h1 : (1 / r) * r = 1 := by grind
        have := Rat.mul_pos (show 0 < 1 / r - p' by dsimp [p']; grind) hr0
        grind
      exact ⟨p', by dsimp [p']; grind, Or.inr ⟨r, hr0, hnr, hp'r⟩⟩

theorem invPos_pos (x : Real) (hx : 0 < x) : 0 < invPos x hx := by
  rcases x.bounded with ⟨r, hnr⟩
  have hr0 : 0 < r := lt_of_L_not_L (ofRat_lt_self_iff.mp hx) hnr
  exact ofRat_lt_self_iff.mpr (Or.inl (by grind))

theorem mul_invPos_cancel (x : Real) (hx : 0 < x) : x * invPos x hx = 1 := by
  have hinv_pos := invPos_pos x hx
  rw [mul_of_nonneg (le_of_lt hx) (le_of_lt hinv_pos)]
  apply Real.ext; intro q; constructor
  · rintro (hneg | ⟨a, b, ha, hb, hax, hbinv, hlt⟩)
    · change q < 1; grind
    · change q < 1
      rcases hbinv with (hble | ⟨r, _, hnr, hbr⟩)
      · grind
      · have har : a < r := lt_of_L_not_L hax hnr
        have hab_lt : a * b < r * b := by
          have := Rat.mul_pos (show 0 < r - a by grind) hb; grind
        grind
  · intro hq1
    change q < 1 at hq1
    by_cases hq0 : q < 0
    · exact Or.inl hq0
    · rcases x.no_max (ofRat_lt_self_iff.mp hx) with ⟨a0, ha0_pos, ha0x⟩
      rcases x.bounded with ⟨b0, hb0⟩
      -- Choose step d > 0 so small that a0 / (a0 + d) > (q + 1) / 2
      let q' := (q + 1) / 2
      have hq'_lt1 : q' < 1 := by dsimp [q']; grind
      have hq'_pos : 0 < q' := by dsimp [q']; grind
      have hq_lt_q' : q < q' := by dsimp [q']; grind
      let d := a0 * (1 - q') / (2 * q')
      have hd_pos : 0 < d := by
        dsimp [d]
        have h1 : 0 < a0 * (1 - q') := Rat.mul_pos ha0_pos (by grind)
        have h2 : 0 < (2 * q')⁻¹ := Rat.inv_pos.mpr (by grind)
        have h3 : a0 * (1 - q') / (2 * q') = a0 * (1 - q') * (2 * q')⁻¹ := by grind
        rw [h3]; exact Rat.mul_pos h1 h2
      have hex : ∃ n : Nat, x.L (a0 + (n : Rat) * d) ∧ ¬ x.L (a0 + ((n + 1 : Nat) : Rat) * d) := by
        rcases rat_exists_nat_gt ((b0 - a0) / d) with ⟨N, hN⟩
        have hnotN : ¬ x.L (a0 + (N : Rat) * d) := by
          apply not_L_of_ge hb0
          have := Rat.mul_pos (show 0 < (N : Rat) - (b0 - a0) / d by grind) hd_pos
          have hdne : d ≠ 0 := by grind
          have hcan : (b0 - a0) / d * d = b0 - a0 := by grind
          grind
        suffices ∀ k : Nat, ¬ x.L (a0 + (k : Rat) * d) →
            ∃ n : Nat, x.L (a0 + (n : Rat) * d) ∧ ¬ x.L (a0 + ((n + 1 : Nat) : Rat) * d) from
          this N hnotN
        intro k
        induction k with
        | zero =>
          intro h0; exfalso; apply h0
          have : a0 + ((0 : Nat) : Rat) * d = a0 := by simp; grind
          rw [this]; exact ha0x
        | succ m ih =>
          intro hm1
          by_cases hm : x.L (a0 + (m : Rat) * d)
          · exact ⟨m, hm, hm1⟩
          · exact ih hm
      rcases hex with ⟨n, hn, hn1⟩
      let a := a0 + (n : Rat) * d
      let r := a0 + ((n + 1 : Nat) : Rat) * d
      have ha_ge : a0 ≤ a := by
        dsimp [a]
        have hnn : (0 : Rat) ≤ (n : Rat) := Rat.natCast_nonneg
        have := Rat.mul_nonneg hnn (show 0 ≤ d by grind); grind
      have ha_pos : 0 < a := by grind
      have hr_eq : r = a + d := by
        dsimp [a, r]; rw [Rat.natCast_add]; simp; grind
      have hr_pos : 0 < r := by grind
      let b := q' / a
      have hb_pos : 0 < b := by
        dsimp [b]
        have hinv := Rat.inv_pos.mpr ha_pos
        have h1 : q' / a = q' * a⁻¹ := by grind
        rw [h1]; exact Rat.mul_pos hq'_pos hinv
      have hbr_lt1 : b * r < 1 := by
        -- b * r = q' * (a + d) / a = q' + q' * d / a <= q' + q' * d / a0 = q' + (1 - q')/2 < 1
        have hq'd : q' * d = a0 * (1 - q') / 2 := by
          dsimp [d]
          have hq'ne : q' ≠ 0 := by grind
          grind
        have hnum_lt : q' * (a + d) < a := by
          have h1 : a0 * (1 - q') / 2 < a0 * (1 - q') := by
            have := Rat.mul_pos ha0_pos (show 0 < 1 - q' by grind); grind
          have h2 : a0 * (1 - q') ≤ a * (1 - q') := by
            have := Rat.mul_nonneg (show 0 ≤ a - a0 by grind) (show 0 ≤ 1 - q' by grind); grind
          grind
        have hinv : 0 < a⁻¹ := Rat.inv_pos.mpr ha_pos
        have := Rat.mul_pos (show 0 < a - q' * (a + d) by grind) hinv
        have hane : a ≠ 0 := by grind
        have hbr_eq : b * r = q' * (a + d) * a⁻¹ := by dsimp [b]; rw [hr_eq]; grind
        have hcan : a * a⁻¹ = 1 := by grind
        grind
      have hq_lt_ab : q < a * b := by
        have hane : a ≠ 0 := by grind
        have : a * b = q' := by dsimp [b]; grind
        grind
      exact Or.inr ⟨a, b, ha_pos, hb_pos, hn, Or.inr ⟨r, hr_pos, hn1, hbr_lt1⟩, hq_lt_ab⟩

theorem invPos_mul_cancel (x : Real) (hx : 0 < x) : invPos x hx * x = 1 := by
  rw [mul_comm_nonneg (le_of_lt (invPos_pos x hx)) (le_of_lt hx), mul_invPos_cancel x hx]

/-! ### Natural Number Powers on Real -/

noncomputable def pow (x : Real) : Nat → Real
  | 0 => 1
  | n + 1 => pow x n * x

theorem pow_zero (x : Real) : pow x 0 = 1 := rfl
theorem pow_succ (x : Real) (n : Nat) : pow x (n + 1) = pow x n * x := rfl

theorem pow_one {x : Real} (hx : 0 ≤ x) : pow x 1 = x := by
  rw [pow_succ, pow_zero, one_mul_nonneg hx]

theorem pow_nonneg {x : Real} (hx : 0 ≤ x) : ∀ n : Nat, 0 ≤ pow x n
  | 0 => ofRat_le_iff.mpr (by grind)
  | n + 1 => mul_nonneg (pow_nonneg hx n) hx

theorem pow_pos {x : Real} (hx : 0 < x) : ∀ n : Nat, 0 < pow x n
  | 0 => ofRat_lt_iff.mpr (by grind)
  | n + 1 => mul_pos (pow_pos hx n) hx

theorem pow_ofRat {r : Rat} (hr : 0 ≤ r) : ∀ n : Nat, pow (ofRat r) n = ofRat (r ^ n)
  | 0 => by simp [pow_zero]; rfl
  | n + 1 => by
    rw [pow_succ, pow_ofRat hr n, mul_ofRat_nonneg (rat_pow_nonneg hr n) hr, Rat.pow_succ]

theorem pow_add {x : Real} (hx : 0 ≤ x) (m : Nat) : ∀ n : Nat,
    pow x (m + n) = pow x m * pow x n
  | 0 => by rw [Nat.add_zero, pow_zero, mul_one_nonneg (pow_nonneg hx m)]
  | n + 1 => by
    rw [Nat.add_succ, pow_succ, pow_succ, pow_add hx m n,
        mul_assoc_nonneg (pow_nonneg hx m) (pow_nonneg hx n) hx]

theorem pow_mul_exp {x : Real} (hx : 0 ≤ x) (m : Nat) : ∀ n : Nat,
    pow (pow x m) n = pow x (m * n)
  | 0 => by simp [pow_zero]
  | n + 1 => by
    rw [pow_succ, pow_mul_exp hx m n, Nat.mul_succ, pow_add hx]

theorem mul_pow {x y : Real} (hx : 0 ≤ x) (hy : 0 ≤ y) : ∀ n : Nat,
    pow (x * y) n = pow x n * pow y n
  | 0 => by rw [pow_zero, pow_zero, pow_zero, mul_one_nonneg zero_le_one]
  | n + 1 => by
    rw [pow_succ, pow_succ, pow_succ, mul_pow hx hy n]
    have hxn := pow_nonneg hx n
    have hyn := pow_nonneg hy n
    rw [mul_assoc_nonneg hxn hyn (mul_nonneg hx hy),
        ← mul_assoc_nonneg hyn hx hy,
        mul_comm_nonneg hyn hx,
        mul_assoc_nonneg hx hyn hy,
        ← mul_assoc_nonneg hxn hx (mul_nonneg hyn hy)]

theorem pow_le_pow {x y : Real} (hx : 0 ≤ x) (hxy : x ≤ y) : ∀ n : Nat,
    pow x n ≤ pow y n
  | 0 => le_refl 1
  | n + 1 => mul_le_mul_nonneg (pow_nonneg hx n) hx (pow_le_pow hx hxy n) hxy

theorem pow_lt_pow {x y : Real} (hx : 0 ≤ x) (hxy : x < y) : ∀ {n : Nat}, 0 < n →
    pow x n < pow y n
  | 0, h => by omega
  | 1, _ => by rw [pow_one hx, pow_one (le_trans hx (le_of_lt hxy))]; exact hxy
  | n + 2, _ => by
    have ih := pow_lt_pow hx hxy (n := n + 1) (by omega)
    rw [pow_succ, pow_succ]
    have h1 : pow x (n + 1) * x ≤ pow x (n + 1) * y :=
      mul_le_mul_nonneg (pow_nonneg hx (n + 1)) hx (le_refl _) (le_of_lt hxy)
    have h2 : pow x (n + 1) * y < pow y (n + 1) * y :=
      mul_lt_mul_of_pos_right (lt_of_le_of_lt hx hxy) (pow_nonneg hx (n + 1)) ih
    exact lt_of_le_of_lt h1 h2

theorem pow_inj_nonneg {x y : Real} (hx : 0 ≤ x) (hy : 0 ≤ y) {n : Nat} (hn : 0 < n)
    (heq : pow x n = pow y n) : x = y := by
  cases le_total x y with
  | inl hxy =>
    by_cases he : x = y
    · exact he
    · exfalso
      have hlt : x < y := lt_iff_le_not_le.mpr ⟨hxy, fun hyx => he (le_antisymm hxy hyx)⟩
      have := pow_lt_pow hx hlt hn
      rw [heq] at this; exact lt_irrefl _ this
  | inr hyx =>
    by_cases he : y = x
    · exact he.symm
    · exfalso
      have hlt : y < x := lt_iff_le_not_le.mpr ⟨hyx, fun hxy => he (le_antisymm hyx hxy)⟩
      have := pow_lt_pow hy hlt hn
      rw [heq] at this; exact lt_irrefl _ this

theorem pow_one_base : ∀ n : Nat, pow 1 n = 1
  | 0 => rfl
  | n + 1 => by rw [pow_succ, pow_one_base n, mul_one_nonneg zero_le_one]

theorem pow_zero_base : ∀ {n : Nat}, 0 < n → pow 0 n = 0
  | 0, h => by omega
  | n + 1, _ => by rw [pow_succ, mul_zero_nonneg (pow_nonneg (le_refl 0) n)]

theorem pow_ge_one {x : Real} (hx : 1 ≤ x) : ∀ n : Nat, 1 ≤ pow x n
  | 0 => le_refl 1
  | n + 1 => by
    rw [pow_succ]
    have h1 := mul_le_mul_nonneg zero_le_one zero_le_one (pow_ge_one hx n) hx
    rwa [mul_one_nonneg zero_le_one] at h1

theorem pow_le_pow_exp {x : Real} (hx : 1 ≤ x) {m n : Nat} (hmn : m ≤ n) :
    pow x m ≤ pow x n := by
  have hx0 : 0 ≤ x := le_trans zero_le_one hx
  have hdiff : n = m + (n - m) := by omega
  rw [hdiff, pow_add hx0 m (n - m)]
  have h1 := mul_le_mul_nonneg (pow_nonneg hx0 m) zero_le_one
    (le_refl (pow x m)) (pow_ge_one hx (n - m))
  rwa [mul_one_nonneg (pow_nonneg hx0 m)] at h1

theorem ofNat_nonneg (n : Nat) : 0 ≤ ofNat n := ofRat_le_iff.mpr Rat.natCast_nonneg

theorem bernoulli_ge {eps : Real} (heps : 0 ≤ eps) :
    ∀ n : Nat, 1 + ofNat n * eps ≤ pow (1 + eps) n
  | 0 => by
    rw [pow_zero, ofNat_def]; change 1 + 0 * eps ≤ 1
    rw [zero_mul_nonneg heps, add_zero]; exact le_refl 1
  | n + 1 => by
    rw [pow_succ]
    have ih := bernoulli_ge heps n
    have h1pe : 0 ≤ 1 + eps := by
      have := add_le_add zero_le_one heps; rwa [add_zero] at this
    have hnn : 0 ≤ 1 + ofNat n * eps := by
      have hne : 0 ≤ ofNat n * eps := mul_nonneg (ofNat_nonneg n) heps
      have := add_le_add zero_le_one hne; rwa [add_zero] at this
    have h1 : (1 + ofNat n * eps) * (1 + eps) ≤ pow (1 + eps) n * (1 + eps) :=
      mul_le_mul_nonneg hnn h1pe ih (le_refl _)
    have h2 : (1 + ofNat n * eps) * (1 + eps) =
        1 + (ofNat n * eps + eps) + (ofNat n * eps) * eps := by
      have hne : 0 ≤ ofNat n * eps := mul_nonneg (ofNat_nonneg n) heps
      rw [right_distrib_nonneg zero_le_one hne h1pe,
          one_mul_nonneg h1pe,
          left_distrib_nonneg hne zero_le_one heps,
          mul_one_nonneg hne,
          add_assoc, add_assoc, ← add_assoc eps (ofNat n * eps), add_comm eps (ofNat n * eps),
          ← add_assoc 1 (ofNat n * eps + eps)]
    have h3 : ofNat (n + 1) * eps = ofNat n * eps + eps := by
      have hn1 : ofNat (n + 1) = ofNat n + 1 := by
        rw [ofNat_def, ofNat_def, one_def, add_ofRat, Rat.natCast_add]; rfl
      rw [hn1, right_distrib_nonneg (ofNat_nonneg n) zero_le_one heps,
          one_mul_nonneg heps]
    have h4 : 0 ≤ (ofNat n * eps) * eps :=
      mul_nonneg (mul_nonneg (ofNat_nonneg n) heps) heps
    have h5 : 1 + ofNat (n + 1) * eps ≤ (1 + ofNat n * eps) * (1 + eps) := by
      rw [h2, h3]
      have := add_le_add (le_refl (1 + (ofNat n * eps + eps))) h4
      rwa [add_zero] at this
    exact le_trans h5 h1

/-! ### N-th Roots, Square Roots, and Rational Powers -/

def nthRoot (x : Real) (k : Nat) (hk : 0 < k) : Real where
  L q := q < 0 ∨ (0 ≤ q ∧ x.L (q ^ k))
  nonempty := ⟨-1, Or.inl (by grind)⟩
  bounded := by
    rcases x.bounded with ⟨b, hnb⟩
    let B : Rat := if 1 ≤ b then b else 1
    have hB1 : 1 ≤ B := by dsimp [B]; split <;> grind
    have hB_ge_b : b ≤ B := by dsimp [B]; split <;> grind
    have hB_le_Bk : B ≤ B ^ k := by
      cases k with
      | zero => omega
      | succ m =>
        rw [Rat.pow_succ]
        have h1 := rat_pow_ge_one hB1 m
        have := Rat.mul_nonneg (show 0 ≤ B ^ m - 1 by grind) (show 0 ≤ B by grind)
        grind
    refine ⟨B, ?_⟩
    rintro (hneg | ⟨_, hBk⟩)
    · grind
    · exact not_L_of_ge hnb (Rat.le_trans hB_ge_b hB_le_Bk) hBk
  downward := by
    rintro p q (hneg | ⟨hq0, hqk⟩) hpq
    · exact Or.inl (by grind)
    · by_cases hp0 : p < 0
      · exact Or.inl hp0
      · exact Or.inr ⟨by grind, x.downward hqk (rat_pow_lt_pow (by grind) hpq hk)⟩
  no_max := by
    rintro p (hneg | ⟨hp0, hpk⟩)
    · exact ⟨p / 2, by grind, Or.inl (by grind)⟩
    · rcases x.no_max hpk with ⟨r, hpkr, hrx⟩
      rcases rat_exists_pow_lt hp0 k hk hpkr with ⟨q, hpq, hqr⟩
      exact ⟨q, hpq, Or.inr ⟨by grind, x.downward hrx hqr⟩⟩

theorem nthRoot_nonneg (x : Real) (k : Nat) (hk : 0 < k) : 0 ≤ nthRoot x k hk := by
  intro q hq; change q < 0 at hq; exact Or.inl hq

theorem nthRoot_pow_cancel {x : Real} (hx : 0 ≤ x) (k : Nat) (hk : 0 < k) :
    pow (nthRoot x k hk) k = x := by
  apply le_antisymm
  · -- pow (nthRoot x k hk) k <= x
    intro q hq
    by_cases hq0 : q < 0
    · exact hx q hq0
    · -- Since q < (nthRoot x k)^k, there exists r > 0 with r < nthRoot x k and q < r^k?
      -- Prove by showing for any y >= 0, (pow y k).L q -> (q < 0) ∨ ∃ a > 0, y.L a ∧ q < a^k
      have hex : ∀ (y : Real) (m : Nat) (r : Rat), 0 ≤ y → (pow y m).L r →
          r < 0 ∨ (m = 0 ∧ r < 1) ∨ (0 < m ∧ ∃ a : Rat, 0 < a ∧ y.L a ∧ r < a ^ m) := by
        intro y m
        induction m with
        | zero => intro r _ hr; exact Or.inr (Or.inl ⟨rfl, hr⟩)
        | succ m ih =>
          intro r hy hr
          rw [pow_succ, mul_of_nonneg (pow_nonneg hy m) hy] at hr
          rcases hr with (hneg | ⟨a, b, ha, hb, ham, hby, hlt⟩)
          · exact Or.inl hneg
          · rcases ih a hy ham with (haneg | ⟨rfl, ha1⟩ | ⟨hm, c, hc, hcy, hac⟩)
            · grind
            · refine Or.inr (Or.inr ⟨by omega, b, hb, hby, ?_⟩)
              rw [Rat.pow_succ]; simp
              have := Rat.mul_pos (show 0 < 1 - a by grind) hb; grind
            · let d := if c ≤ b then b else c
              have hd_pos : 0 < d := by dsimp [d]; split <;> grind
              have hdy : y.L d := by dsimp [d]; split <;> assumption
              have hcd : c ≤ d := by dsimp [d]; split <;> grind
              have hbd : b ≤ d := by dsimp [d]; split <;> grind
              refine Or.inr (Or.inr ⟨by omega, d, hd_pos, hdy, ?_⟩)
              rw [Rat.pow_succ]
              have h1 : c ^ m ≤ d ^ m := rat_pow_le_pow (by grind) hcd m
              have h2 : a * b < d ^ m * d := by
                have h2a : a * b < c ^ m * b := by
                  have := Rat.mul_pos (show 0 < c ^ m - a by grind) hb; grind
                have h2b : c ^ m * b ≤ d ^ m * b := by
                  have := Rat.mul_nonneg (show 0 ≤ d ^ m - c ^ m by grind) (show 0 ≤ b by grind); grind
                have h2c : d ^ m * b ≤ d ^ m * d := by
                  have hdm : 0 ≤ d ^ m := rat_pow_nonneg (q := d) (by grind) m
                  have := Rat.mul_nonneg hdm (show 0 ≤ d - b by grind); grind
                grind
              grind
      rcases hex (nthRoot x k hk) k q (nthRoot_nonneg x k hk) hq with
        (hneg | ⟨hk0, _⟩ | ⟨_, a, ha_pos, ha_root, hq_lt⟩)
      · grind
      · omega
      · rcases ha_root with (haneg | ⟨_, hak⟩)
        · grind
        · exact x.downward hak hq_lt
  · -- x <= pow (nthRoot x k hk) k
    exact Classical.byContradiction fun hnot => by
      have hlt : pow (nthRoot x k hk) k < x := not_le_iff_lt.mp hnot
      rcases exists_rat_between hlt with ⟨q0, hpow_lt_q0, hq0_lt_x⟩
      rcases x.no_max (ofRat_lt_self_iff.mp hq0_lt_x) with ⟨r, hq0r, hrx⟩
      let y := nthRoot x k hk
      have hy0 : 0 ≤ y := nthRoot_nonneg x k hk
      have hpow_nn : 0 ≤ pow y k := pow_nonneg hy0 k
      have hq0_pos : 0 < q0 := ofRat_lt_iff.mp (lt_of_le_of_lt hpow_nn hpow_lt_q0)
      by_cases hy_pos : y.L 0
      · rcases y.no_max hy_pos with ⟨a0, ha0_pos, ha0y⟩
        rcases y.bounded with ⟨b0, hb0⟩
        -- Choose eps in (0, 1] such that (1 + 3^k * eps) * q0 < r
        let M : Rat := (3 ^ k : Rat) * q0
        have hMp : 0 < M := Rat.mul_pos (rat_pow_pos (by grind) k) hq0_pos
        let eps : Rat := if (r - q0) / (2 * M) ≤ 1 then (r - q0) / (2 * M) else 1
        have heps_pos : 0 < eps := by
          dsimp [eps]; split
          · have hinv : 0 < (2 * M)⁻¹ := Rat.inv_pos.mpr (by grind)
            have h1 : (r - q0) / (2 * M) = (r - q0) * (2 * M)⁻¹ := by grind
            rw [h1]; exact Rat.mul_pos (by grind) hinv
          · grind
        have heps_le1 : eps ≤ 1 := by dsimp [eps]; split <;> grind
        have heps_M : eps * M < r - q0 := by
          dsimp [eps]; split
          · have hMne : M ≠ 0 := by grind
            have h1 : (r - q0) / (2 * M) * M = (r - q0) / 2 := by grind
            grind
          · rename_i hnot'
            have hgt : 1 < (r - q0) / (2 * M) := rat_lt_of_not_le hnot'
            have h2Mne : 2 * M ≠ 0 := by grind
            have h1 : (r - q0) / (2 * M) * (2 * M) = r - q0 := by grind
            have := Rat.mul_pos (show 0 < (r - q0) / (2 * M) - 1 by grind) (show 0 < 2 * M by grind)
            grind
        let d : Rat := a0 * eps
        have hd_pos : 0 < d := Rat.mul_pos ha0_pos heps_pos
        have hex : ∃ n : Nat, y.L (a0 + (n : Rat) * d) ∧ ¬ y.L (a0 + ((n + 1 : Nat) : Rat) * d) := by
          rcases rat_exists_nat_gt ((b0 - a0) / d) with ⟨N, hN⟩
          have hnotN : ¬ y.L (a0 + (N : Rat) * d) := by
            apply not_L_of_ge hb0
            have := Rat.mul_pos (show 0 < (N : Rat) - (b0 - a0) / d by grind) hd_pos
            have hdne : d ≠ 0 := by grind
            have hcan : (b0 - a0) / d * d = b0 - a0 := by grind
            grind
          suffices ∀ m : Nat, ¬ y.L (a0 + (m : Rat) * d) →
              ∃ n : Nat, y.L (a0 + (n : Rat) * d) ∧ ¬ y.L (a0 + ((n + 1 : Nat) : Rat) * d) from
            this N hnotN
          intro m
          induction m with
          | zero =>
            intro h0; exfalso; apply h0
            have : a0 + ((0 : Nat) : Rat) * d = a0 := by simp; grind
            rw [this]; exact ha0y
          | succ m ih =>
            intro hm1
            by_cases hm : y.L (a0 + (m : Rat) * d)
            · exact ⟨m, hm, hm1⟩
            · exact ih hm
        rcases hex with ⟨n, hn, hn1⟩
        let p := a0 + (n : Rat) * d
        let p' := a0 + ((n + 1 : Nat) : Rat) * d
        have hp_ge : a0 ≤ p := by
          dsimp [p]
          have hnn : (0 : Rat) ≤ (n : Rat) := Rat.natCast_nonneg
          have := Rat.mul_nonneg hnn (show 0 ≤ d by grind); grind
        have hp_pos : 0 < p := by grind
        have hp'_eq : p' = p + d := by
          dsimp [p, p']; rw [Rat.natCast_add]; simp; grind
        have hp'_le : p' ≤ p * (1 + eps) := by
          rw [hp'_eq]
          have : a0 * eps ≤ p * eps := by
            have := Rat.mul_nonneg (show 0 ≤ p - a0 by grind) (show 0 ≤ eps by grind); grind
          dsimp [d]; grind
        have hpk_lt_q0 : p ^ k < q0 := by
          have hp_lt_y : ofRat p < y := ofRat_lt_self_iff.mpr hn
          have h1 : pow (ofRat p) k < pow y k := pow_lt_pow (ofRat_le_iff.mpr (by grind)) hp_lt_y hk
          rw [pow_ofRat (by grind)] at h1
          exact ofRat_lt_iff.mp (lt_trans h1 hpow_lt_q0)
        have hp'k_lt_r : p' ^ k < r := by
          have h1 : p' ^ k ≤ (p * (1 + eps)) ^ k := rat_pow_le_pow (by grind) hp'_le k
          rw [rat_pow_mul] at h1
          have h2 : (1 + eps) ^ k ≤ 1 + (3 ^ k : Rat) * eps :=
            rat_one_add_pow_le (by grind) k heps_le1
          have h3 : p ^ k * (1 + eps) ^ k ≤ q0 * (1 + (3 ^ k : Rat) * eps) := by
            have hpk_nn : 0 ≤ p ^ k := rat_pow_nonneg (q := p) (by grind) k
            have h3k_nn : (0 : Rat) ≤ (3 ^ k : Rat) := rat_pow_nonneg (q := 3) (by grind) k
            have h3a : p ^ k * (1 + eps) ^ k ≤ p ^ k * (1 + (3 ^ k : Rat) * eps) := by
              have := Rat.mul_nonneg hpk_nn
                (show 0 ≤ (1 + (3 ^ k : Rat) * eps) - (1 + eps) ^ k by grind)
              grind
            have h3b : p ^ k * (1 + (3 ^ k : Rat) * eps) ≤ q0 * (1 + (3 ^ k : Rat) * eps) := by
              have hpos : 0 ≤ 1 + (3 ^ k : Rat) * eps := by
                have := Rat.mul_nonneg h3k_nn (show 0 ≤ eps by grind); grind
              have := Rat.mul_nonneg (show 0 ≤ q0 - p ^ k by grind) hpos
              grind
            grind
          have h4 : q0 * (1 + (3 ^ k : Rat) * eps) = q0 + eps * M := by dsimp [M]; grind
          grind
        have hp'_in_y : y.L p' := Or.inr ⟨by grind, x.downward hrx hp'k_lt_r⟩
        exact hn1 hp'_in_y
      · -- ¬ y.L 0, so pick small a > 0 with a^k < r, then y.L a -> y.L 0, contradiction!
        have hr_pos : 0 < r := by grind
        have h0k : (0 : Rat) ^ k < r := by
          cases k with
          | zero => omega
          | succ m => rw [Rat.pow_succ]; simp; grind
        rcases rat_exists_pow_lt (by grind) k hk h0k with ⟨a, ha_pos, hak_lt⟩
        have hay : y.L a := Or.inr ⟨by grind, x.downward hrx hak_lt⟩
        exact hy_pos (y.downward hay ha_pos)

theorem pow_nthRoot_cancel {x : Real} (hx : 0 ≤ x) (k : Nat) (hk : 0 < k) :
    nthRoot (pow x k) k hk = x := by
  apply pow_inj_nonneg (nthRoot_nonneg _ k hk) hx hk
  exact nthRoot_pow_cancel (pow_nonneg hx k) k hk

theorem nthRoot_mono {x y : Real} (hxy : x ≤ y) (k : Nat) (hk : 0 < k) :
    nthRoot x k hk ≤ nthRoot y k hk := by
  rintro q (hneg | ⟨hq0, hqk⟩)
  · exact Or.inl hneg
  · exact Or.inr ⟨hq0, hxy (q ^ k) hqk⟩

theorem nthRoot_mul {x y : Real} (hx : 0 ≤ x) (hy : 0 ≤ y) (k : Nat) (hk : 0 < k) :
    nthRoot (x * y) k hk = nthRoot x k hk * nthRoot y k hk := by
  apply pow_inj_nonneg (nthRoot_nonneg _ k hk)
    (mul_nonneg (nthRoot_nonneg x k hk) (nthRoot_nonneg y k hk)) hk
  rw [nthRoot_pow_cancel (mul_nonneg hx hy) k hk,
      mul_pow (nthRoot_nonneg x k hk) (nthRoot_nonneg y k hk) k,
      nthRoot_pow_cancel hx k hk, nthRoot_pow_cancel hy k hk]

theorem nthRoot_one (k : Nat) (hk : 0 < k) : nthRoot 1 k hk = 1 := by
  apply pow_inj_nonneg (nthRoot_nonneg 1 k hk) zero_le_one hk
  rw [nthRoot_pow_cancel zero_le_one k hk, pow_one_base k]

theorem nthRoot_zero (k : Nat) (hk : 0 < k) : nthRoot 0 k hk = 0 := by
  apply pow_inj_nonneg (nthRoot_nonneg 0 k hk) (le_refl 0) hk
  rw [nthRoot_pow_cancel (le_refl 0) k hk, pow_zero_base hk]

theorem nthRoot_ge_one {x : Real} (hx : 1 ≤ x) (k : Nat) (hk : 0 < k) :
    1 ≤ nthRoot x k hk := by
  rw [← nthRoot_one k hk]
  exact nthRoot_mono hx k hk

/-! ### Square Root -/

def sqrt (x : Real) : Real := nthRoot x 2 (by omega)

theorem sqrt_nonneg (x : Real) : 0 ≤ sqrt x := nthRoot_nonneg x 2 (by omega)

theorem sqrt_sq {x : Real} (hx : 0 ≤ x) : sqrt x * sqrt x = x := by
  have h := nthRoot_pow_cancel hx 2 (by omega)
  change pow (sqrt x) 2 = x at h
  rw [pow_succ, pow_one (sqrt_nonneg x)] at h
  exact h

theorem sq_sqrt {x : Real} (hx : 0 ≤ x) : sqrt (x * x) = x := by
  have h := pow_nthRoot_cancel hx 2 (by omega)
  change sqrt (pow x 2) = x at h
  rw [pow_succ, pow_one hx] at h
  exact h

theorem sqrt_mono {x y : Real} (hxy : x ≤ y) : sqrt x ≤ sqrt y :=
  nthRoot_mono hxy 2 (by omega)

theorem sqrt_mul {x y : Real} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    sqrt (x * y) = sqrt x * sqrt y :=
  nthRoot_mul hx hy 2 (by omega)

theorem sqrt_zero : sqrt 0 = 0 := nthRoot_zero 2 (by omega)
theorem sqrt_one : sqrt 1 = 1 := nthRoot_one 2 (by omega)

theorem sqrt_eq_zero {x : Real} (hx : 0 ≤ x) : sqrt x = 0 ↔ x = 0 := by
  constructor
  · intro h
    rw [← sqrt_sq hx, h, mul_zero_nonneg (le_refl 0)]
  · intro h; subst h; exact sqrt_zero

theorem sqrt_le_iff {x y : Real} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    sqrt x ≤ y ↔ x ≤ y * y := by
  constructor
  · intro h
    have := mul_le_mul_nonneg (sqrt_nonneg x) (sqrt_nonneg x) h h
    rwa [sqrt_sq hx] at this
  · intro h
    have := sqrt_mono h
    rwa [sq_sqrt hy] at this

theorem sqrt_add_le {a b : Real} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    sqrt (a + b) ≤ sqrt a + sqrt b := by
  have hab : 0 ≤ a + b := by have := add_le_add ha hb; rwa [add_zero] at this
  have hsab : 0 ≤ sqrt a + sqrt b := by
    have := add_le_add (sqrt_nonneg a) (sqrt_nonneg b); rwa [add_zero] at this
  rw [sqrt_le_iff hab hsab]
  have hexp : (sqrt a + sqrt b) * (sqrt a + sqrt b) =
      a + b + (sqrt a * sqrt b + sqrt b * sqrt a) := by
    rw [left_distrib_nonneg hsab (sqrt_nonneg a) (sqrt_nonneg b),
        right_distrib_nonneg (sqrt_nonneg a) (sqrt_nonneg b) (sqrt_nonneg a),
        right_distrib_nonneg (sqrt_nonneg a) (sqrt_nonneg b) (sqrt_nonneg b),
        sqrt_sq ha, sqrt_sq hb]
    rw [add_assoc a (sqrt b * sqrt a), ← add_assoc (sqrt b * sqrt a) (sqrt a * sqrt b) b,
        add_comm (sqrt b * sqrt a + sqrt a * sqrt b) b,
        ← add_assoc a b, add_comm (sqrt b * sqrt a) (sqrt a * sqrt b)]
  rw [hexp]
  have hcross : 0 ≤ sqrt a * sqrt b + sqrt b * sqrt a := by
    have h1 := mul_nonneg (sqrt_nonneg a) (sqrt_nonneg b)
    have h2 := mul_nonneg (sqrt_nonneg b) (sqrt_nonneg a)
    have := add_le_add h1 h2; rwa [add_zero] at this
  have := add_le_add (le_refl (a + b)) hcross
  rwa [add_zero] at this

/-! ### Rational Powers `ratPow` -/

noncomputable def ratPow (x : Real) (p k : Nat) (hk : 0 < k) : Real :=
  nthRoot (pow x p) k hk

theorem ratPow_nonneg (x : Real) (p k : Nat) (hk : 0 < k) : 0 ≤ ratPow x p k hk :=
  nthRoot_nonneg _ k hk

theorem ratPow_pow {x : Real} (hx : 0 ≤ x) (p k : Nat) (hk : 0 < k) :
    pow (ratPow x p k hk) k = pow x p :=
  nthRoot_pow_cancel (pow_nonneg hx p) k hk

theorem ratPow_eq_of_eq {x : Real} (hx : 0 ≤ x) {p₁ k₁ p₂ k₂ : Nat}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (h : p₁ * k₂ = p₂ * k₁) :
    ratPow x p₁ k₁ hk₁ = ratPow x p₂ k₂ hk₂ := by
  have hk12 : 0 < k₁ * k₂ := Nat.mul_pos hk₁ hk₂
  apply pow_inj_nonneg (ratPow_nonneg x p₁ k₁ hk₁) (ratPow_nonneg x p₂ k₂ hk₂) hk12
  rw [← pow_mul_exp (ratPow_nonneg x p₁ k₁ hk₁) k₁ k₂, ratPow_pow hx p₁ k₁ hk₁,
      pow_mul_exp hx p₁ k₂, h,
      Nat.mul_comm k₁ k₂, ← pow_mul_exp (ratPow_nonneg x p₂ k₂ hk₂) k₂ k₁,
      ratPow_pow hx p₂ k₂ hk₂, pow_mul_exp hx p₂ k₁]

theorem ratPow_mono_exp {x : Real} (hx : 1 ≤ x) {p₁ k₁ p₂ k₂ : Nat}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (h : p₁ * k₂ ≤ p₂ * k₁) :
    ratPow x p₁ k₁ hk₁ ≤ ratPow x p₂ k₂ hk₂ := by
  have hx0 : 0 ≤ x := le_trans zero_le_one hx
  have hk12 : 0 < k₁ * k₂ := Nat.mul_pos hk₁ hk₂
  exact Classical.byContradiction fun hnot => by
    have hlt : ratPow x p₂ k₂ hk₂ < ratPow x p₁ k₁ hk₁ := not_le_iff_lt.mp hnot
    have hpow := pow_lt_pow (ratPow_nonneg x p₂ k₂ hk₂) hlt hk12
    have hL : pow (ratPow x p₁ k₁ hk₁) (k₁ * k₂) = pow x (p₁ * k₂) := by
      rw [← pow_mul_exp (ratPow_nonneg x p₁ k₁ hk₁) k₁ k₂, ratPow_pow hx0 p₁ k₁ hk₁,
          pow_mul_exp hx0 p₁ k₂]
    have hR : pow (ratPow x p₂ k₂ hk₂) (k₁ * k₂) = pow x (p₂ * k₁) := by
      rw [Nat.mul_comm k₁ k₂, ← pow_mul_exp (ratPow_nonneg x p₂ k₂ hk₂) k₂ k₁,
          ratPow_pow hx0 p₂ k₂ hk₂, pow_mul_exp hx0 p₂ k₁]
    rw [hL, hR] at hpow
    exact (lt_iff_le_not_le.mp hpow).2 (pow_le_pow_exp hx h)

theorem ratPow_mono_base {x y : Real} (hx : 0 ≤ x) (hxy : x ≤ y)
    (p k : Nat) (hk : 0 < k) : ratPow x p k hk ≤ ratPow y p k hk :=
  nthRoot_mono (pow_le_pow hx hxy p) k hk

theorem ratPow_mul_base {x y : Real} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (p k : Nat) (hk : 0 < k) :
    ratPow (x * y) p k hk = ratPow x p k hk * ratPow y p k hk := by
  unfold ratPow
  rw [mul_pow hx hy p, nthRoot_mul (pow_nonneg hx p) (pow_nonneg hy p) k hk]

theorem ratPow_add_exp {x : Real} (hx : 0 ≤ x) {p₁ k₁ p₂ k₂ : Nat}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) :
    ratPow x (p₁ * k₂ + p₂ * k₁) (k₁ * k₂) (Nat.mul_pos hk₁ hk₂) =
    ratPow x p₁ k₁ hk₁ * ratPow x p₂ k₂ hk₂ := by
  have hk12 : 0 < k₁ * k₂ := Nat.mul_pos hk₁ hk₂
  apply pow_inj_nonneg (ratPow_nonneg x _ _ hk12)
    (mul_nonneg (ratPow_nonneg x p₁ k₁ hk₁) (ratPow_nonneg x p₂ k₂ hk₂)) hk12
  rw [ratPow_pow hx _ _ hk12, mul_pow (ratPow_nonneg x p₁ k₁ hk₁) (ratPow_nonneg x p₂ k₂ hk₂) _,
      ← pow_mul_exp (ratPow_nonneg x p₁ k₁ hk₁) k₁ k₂, ratPow_pow hx p₁ k₁ hk₁,
      pow_mul_exp hx p₁ k₂,
      Nat.mul_comm k₁ k₂, ← pow_mul_exp (ratPow_nonneg x p₂ k₂ hk₂) k₂ k₁,
      ratPow_pow hx p₂ k₂ hk₂, pow_mul_exp hx p₂ k₁,
      ← pow_add hx (p₁ * k₂) (p₂ * k₁)]

theorem ratPow_mul_exp {x : Real} (hx : 0 ≤ x) {p₁ k₁ p₂ k₂ : Nat}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) :
    ratPow (ratPow x p₁ k₁ hk₁) p₂ k₂ hk₂ =
    ratPow x (p₁ * p₂) (k₁ * k₂) (Nat.mul_pos hk₁ hk₂) := by
  have hk12 : 0 < k₁ * k₂ := Nat.mul_pos hk₁ hk₂
  apply pow_inj_nonneg (ratPow_nonneg _ p₂ k₂ hk₂) (ratPow_nonneg x _ _ hk12) hk12
  rw [ratPow_pow hx _ _ hk12,
      Nat.mul_comm k₁ k₂, ← pow_mul_exp (ratPow_nonneg _ p₂ k₂ hk₂) k₂ k₁,
      ratPow_pow (ratPow_nonneg x p₁ k₁ hk₁) p₂ k₂ hk₂,
      pow_mul_exp (ratPow_nonneg x p₁ k₁ hk₁) p₂ k₁,
      Nat.mul_comm p₂ k₁, ← pow_mul_exp (ratPow_nonneg x p₁ k₁ hk₁) k₁ p₂,
      ratPow_pow hx p₁ k₁ hk₁, pow_mul_exp hx p₁ p₂]

theorem ratPow_one_exp {x : Real} (hx : 0 ≤ x) (k : Nat) (hk : 0 < k) :
    ratPow x k k hk = x := pow_nthRoot_cancel hx k hk

theorem ratPow_nat_exp {x : Real} (hx : 0 ≤ x) (n : Nat) :
    ratPow x n 1 (by omega) = pow x n := by
  have h := ratPow_pow hx n 1 (by omega)
  rwa [pow_one (ratPow_nonneg x n 1 (by omega))] at h

theorem ratPow_one_base (p k : Nat) (hk : 0 < k) : ratPow 1 p k hk = 1 := by
  unfold ratPow; rw [pow_one_base p, nthRoot_one k hk]

theorem ratPow_ge_one {x : Real} (hx : 1 ≤ x) (p k : Nat) (hk : 0 < k) :
    1 ≤ ratPow x p k hk := by
  unfold ratPow; exact nthRoot_ge_one (pow_ge_one hx p) k hk

theorem ratPow_exact_pow {x : Real} (hx : 0 ≤ x) (a b c : Nat) (hb : 0 < b) :
    ratPow (pow x (a * b)) c b hb = pow x (a * c) := by
  apply pow_inj_nonneg (ratPow_nonneg _ c b hb) (pow_nonneg hx (a * c)) hb
  rw [ratPow_pow (pow_nonneg hx (a * b)) c b hb,
      pow_mul_exp hx (a * b) c, pow_mul_exp hx (a * c) b,
      Nat.mul_assoc, Nat.mul_comm b c, ← Nat.mul_assoc]

/-! ### Real Powers `rpow` -/

theorem invPos_congr {x y : Real} (hx : 0 < x) (hy : 0 < y) (h : x = y) :
    invPos x hx = invPos y hy := by
  subst h; rfl

theorem rat_natCast_pos {k : Nat} (hk : 0 < k) : (0 : Rat) < (k : Rat) := by
  rw [Rat.lt_iff]
  change (0 : Int) * 1 < (k : Int) * 1
  omega

theorem rat_natCast_ne_zero {k : Nat} (hk : 0 < k) : (k : Rat) ≠ 0 := by
  have := rat_natCast_pos hk; grind

theorem nthRoot_lt_of_gt_one {x t : Real} (hx : 1 ≤ x) (ht : 1 < t) :
    ∃ N : Nat, ∃ hN : 0 < N, nthRoot x N hN < t := by
  -- Use Bernoulli: (1 + eps)^N >= 1 + N * eps > x for large N
  let eps := t - 1
  have heps : 0 < eps := sub_pos.mpr ht
  have h1pe : 1 + eps = t := by
    dsimp [eps]; rw [sub_def, add_comm t (-1), ← add_assoc, add_neg_cancel, zero_add]
  -- Pick N > x * invPos eps heps
  rcases archimedean (x * invPos eps heps) with ⟨M, hM⟩
  refine ⟨M + 1, by omega, ?_⟩
  have hM1 : ofNat M < ofNat (M + 1) := by
    rw [ofNat_def, ofNat_def, ofRat_lt_iff, Rat.natCast_add]; simp; grind
  have hx_lt : x < ofNat (M + 1) * eps := by
    have h1 := lt_trans hM hM1
    have h2 := mul_lt_mul_of_pos_right heps (mul_nonneg (le_trans zero_le_one hx) (le_of_lt (invPos_pos eps heps))) h1
    rw [mul_assoc_nonneg (le_trans zero_le_one hx) (le_of_lt (invPos_pos eps heps)) (le_of_lt heps),
        invPos_mul_cancel eps heps, mul_one_nonneg (le_trans zero_le_one hx)] at h2
    exact h2
  have hx_lt2 : x < 1 + ofNat (M + 1) * eps := by
    have h1 := add_lt_add_right (ofNat (M + 1) * eps) zero_lt_one
    rw [zero_add] at h1
    exact lt_trans hx_lt h1
  have hbern := bernoulli_ge (le_of_lt heps) (M + 1)
  rw [h1pe] at hbern
  have hxt : x < pow t (M + 1) := lt_of_lt_of_le hx_lt2 hbern
  exact Classical.byContradiction fun hnot => by
    have htle : t ≤ nthRoot x (M + 1) (by omega) := not_lt_iff_le.mp hnot
    have hpow := pow_le_pow (le_trans zero_le_one (le_of_lt ht)) htle (M + 1)
    rw [nthRoot_pow_cancel (le_trans zero_le_one hx) (M + 1) (by omega)] at hpow
    exact (lt_iff_le_not_le.mp hxt).2 hpow

theorem rat_div_nat_lt_iff {p k m n : Nat} (hk : 0 < k) (hn : 0 < n) :
    ((p : Rat) / (k : Rat)) < ((m : Rat) / (n : Rat)) ↔ p * n < m * k := by
  have hk_pos : (0 : Rat) < (k : Rat) := rat_natCast_pos hk
  have hn_pos : (0 : Rat) < (n : Rat) := rat_natCast_pos hn
  have hk_ne : (k : Rat) ≠ 0 := rat_natCast_ne_zero hk
  have hn_ne : (n : Rat) ≠ 0 := rat_natCast_ne_zero hn
  constructor
  · intro h
    have hkn : (0 : Rat) < (k : Rat) * (n : Rat) := Rat.mul_pos hk_pos hn_pos
    have h1 := Rat.mul_pos (show 0 < (m : Rat) / (n : Rat) - (p : Rat) / (k : Rat) by grind) hkn
    have h2 : ((m : Rat) / (n : Rat) - (p : Rat) / (k : Rat)) * ((k : Rat) * (n : Rat)) =
        (m : Rat) * (k : Rat) - (p : Rat) * (n : Rat) := by grind
    have h3 : ((p * n : Nat) : Rat) < ((m * k : Nat) : Rat) := by
      rw [Rat.natCast_mul, Rat.natCast_mul]; grind
    rw [Rat.lt_iff] at h3
    change ((p * n : Nat) : Int) * 1 < ((m * k : Nat) : Int) * 1 at h3
    omega
  · intro h
    have h3 : (p : Rat) * (n : Rat) < (m : Rat) * (k : Rat) := by
      rw [← Rat.natCast_mul, ← Rat.natCast_mul, Rat.lt_iff]
      change ((p * n : Nat) : Int) * 1 < ((m * k : Nat) : Int) * 1
      omega
    have hinv : (0 : Rat) < ((k : Rat) * (n : Rat))⁻¹ := Rat.inv_pos.mpr (Rat.mul_pos hk_pos hn_pos)
    have h1 := Rat.mul_pos (show 0 < (m : Rat) * (k : Rat) - (p : Rat) * (n : Rat) by grind) hinv
    have h2 : ((m : Rat) * (k : Rat) - (p : Rat) * (n : Rat)) * ((k : Rat) * (n : Rat))⁻¹ =
        (m : Rat) / (n : Rat) - (p : Rat) / (k : Rat) := by grind
    grind

theorem rat_div_nat_le_iff {p k m n : Nat} (hk : 0 < k) (hn : 0 < n) :
    ((p : Rat) / (k : Rat)) ≤ ((m : Rat) / (n : Rat)) ↔ p * n ≤ m * k := by
  constructor
  · intro h
    exact Classical.byContradiction fun hnot => by
      have hgt : m * k < p * n := by omega
      have hlt := (rat_div_nat_lt_iff hn hk).mpr hgt
      grind
  · intro h
    exact Classical.byContradiction fun hnot => by
      have hlt : (m : Rat) / (n : Rat) < (p : Rat) / (k : Rat) := rat_lt_of_not_le hnot
      have hgt := (rat_div_nat_lt_iff hn hk).mp hlt
      omega

theorem rat_eq_nat_div {q : Rat} (hq : 0 ≤ q) :
    ∃ p k : Nat, 0 < k ∧ q = (p : Rat) / (k : Rat) := by
  refine ⟨q.num.natAbs, q.den, ?_, ?_⟩
  · have := q.den_nz; omega
  · have hq0 : (0 : Int) ≤ q.num := by
      rw [Rat.le_iff] at hq
      change (0 : Int) * (q.den : Int) ≤ q.num * 1 at hq
      omega
    have hnum : (q.num.natAbs : Int) = q.num := by omega
    have h1 : ((q.num.natAbs : Nat) : Rat) = ((q.num.natAbs : Int) : Rat) := rfl
    rw [h1, hnum, ← Rat.mkRat_eq_div]
    exact (Rat.mkRat_self q).symm

noncomputable def rpowGeOneSet (x α : Real) : Real → Prop :=
  fun y => ∃ (p k : Nat) (hk : 0 < k), α.L ((p : Rat) / (k : Rat)) ∧ y = ratPow x p k hk

theorem rpowGeOneSet_nonempty {x α : Real} (hα : 0 < α) : ∃ y, rpowGeOneSet x α y := by
  refine ⟨ratPow x 0 1 (by omega), 0, 1, by omega, ?_, rfl⟩
  have : ((0 : Nat) : Rat) / ((1 : Nat) : Rat) = 0 := by grind
  rw [this]; exact ofRat_lt_self_iff.mp hα

theorem rpowGeOneSet_bdd {x α : Real} (hx : 1 ≤ x) :
    ∃ M, ∀ y, rpowGeOneSet x α y → y ≤ M := by
  rcases archimedean α with ⟨N, hN⟩
  refine ⟨pow x N, ?_⟩
  rintro y ⟨p, k, hk, hpα, rfl⟩
  have hlt : ofRat ((p : Rat) / (k : Rat)) < ofNat N :=
    lt_trans (ofRat_lt_self_iff.mpr hpα) hN
  rw [ofNat_def, ofRat_lt_iff] at hlt
  have hN1 : ((N : Nat) : Rat) = (N : Rat) / ((1 : Nat) : Rat) := by grind
  rw [hN1, rat_div_nat_lt_iff hk (by omega)] at hlt
  have hle : p * 1 ≤ N * k := by omega
  have h1 := ratPow_mono_exp hx hk (by omega) hle
  rwa [ratPow_nat_exp (le_trans zero_le_one hx) N] at h1

noncomputable def rpowGeOne (x α : Real) (hx : 1 ≤ x) (hα : 0 < α) : Real :=
  sSup (rpowGeOneSet x α) (rpowGeOneSet_nonempty hα) (rpowGeOneSet_bdd hx)

theorem rpowGeOne_congr {x₁ x₂ α₁ α₂ : Real}
    (hx₁ : 1 ≤ x₁) (hα₁ : 0 < α₁) (hx₂ : 1 ≤ x₂) (hα₂ : 0 < α₂)
    (hx : x₁ = x₂) (hα : α₁ = α₂) :
    rpowGeOne x₁ α₁ hx₁ hα₁ = rpowGeOne x₂ α₂ hx₂ hα₂ := by
  subst hx; subst hα; rfl

theorem rpowGeOne_ge_one {x α : Real} (hx : 1 ≤ x) (hα : 0 < α) :
    1 ≤ rpowGeOne x α hx hα := by
  have h1 : ratPow x 0 1 (by omega) ≤ rpowGeOne x α hx hα :=
    le_sSup ⟨0, 1, by omega, by
      have : ((0 : Nat) : Rat) / ((1 : Nat) : Rat) = 0 := by grind
      rw [this]; exact ofRat_lt_self_iff.mp hα, rfl⟩
  rwa [ratPow_nat_exp (le_trans zero_le_one hx) 0, pow_zero] at h1

theorem rpowGeOne_pos {x α : Real} (hx : 1 ≤ x) (hα : 0 < α) :
    0 < rpowGeOne x α hx hα :=
  lt_of_lt_of_le zero_lt_one (rpowGeOne_ge_one hx hα)

theorem ratPow_le_rpowGeOne {x α : Real} (hx : 1 ≤ x) (hα : 0 < α)
    {p k : Nat} (hk : 0 < k) (hpk : α.L ((p : Rat) / (k : Rat))) :
    ratPow x p k hk ≤ rpowGeOne x α hx hα :=
  le_sSup ⟨p, k, hk, hpk, rfl⟩

theorem rpowGeOne_le_iff {x α M : Real} (hx : 1 ≤ x) (hα : 0 < α) :
    rpowGeOne x α hx hα ≤ M ↔
    ∀ (p k : Nat) (hk : 0 < k), α.L ((p : Rat) / (k : Rat)) → ratPow x p k hk ≤ M := by
  constructor
  · intro h p k hk hpk
    exact le_trans (ratPow_le_rpowGeOne hx hα hk hpk) h
  · intro h
    exact sSup_le fun y ⟨p, k, hk, hpk, hy⟩ => hy ▸ h p k hk hpk

theorem rpowGeOne_mono_base {x y α : Real} (hx : 1 ≤ x) (hxy : x ≤ y) (hα : 0 < α) :
    rpowGeOne x α hx hα ≤ rpowGeOne y α (le_trans hx hxy) hα := by
  rw [rpowGeOne_le_iff]
  intro p k hk hpk
  exact le_trans (ratPow_mono_base (le_trans zero_le_one hx) hxy p k hk)
    (ratPow_le_rpowGeOne (le_trans hx hxy) hα hk hpk)

theorem rpowGeOne_mono_exp {x α β : Real} (hx : 1 ≤ x) (hα : 0 < α) (hαβ : α ≤ β) :
    rpowGeOne x α hx hα ≤ rpowGeOne x β hx (lt_of_lt_of_le hα hαβ) := by
  rw [rpowGeOne_le_iff]
  intro p k hk hpk
  exact ratPow_le_rpowGeOne hx (lt_of_lt_of_le hα hαβ) hk (hαβ _ hpk)

theorem rpowGeOne_one_base {α : Real} (hα : 0 < α) :
    rpowGeOne 1 α (le_refl 1) hα = 1 := by
  apply le_antisymm
  · rw [rpowGeOne_le_iff]
    intro p k hk _; rw [ratPow_one_base]; exact le_refl 1
  · exact rpowGeOne_ge_one (le_refl 1) hα

theorem rpowGeOne_rat {x : Real} (hx : 1 ≤ x) {p k : Nat} (hp : 0 < p) (hk : 0 < k)
    (hα_pos : 0 < ofRat ((p : Rat) / (k : Rat))) :
    rpowGeOne x (ofRat ((p : Rat) / (k : Rat))) hx hα_pos = ratPow x p k hk := by
  apply le_antisymm
  · rw [rpowGeOne_le_iff]
    intro p' k' hk' hlt
    change (p' : Rat) / (k' : Rat) < (p : Rat) / (k : Rat) at hlt
    have hnat := (rat_div_nat_lt_iff hk' hk).mp hlt
    exact ratPow_mono_exp hx hk' hk (by omega)
  · exact Classical.byContradiction fun hnot => by
      have hlt : rpowGeOne x (ofRat ((p : Rat) / (k : Rat))) hx hα_pos < ratPow x p k hk :=
        not_le_iff_lt.mp hnot
      let S := rpowGeOne x (ofRat ((p : Rat) / (k : Rat))) hx hα_pos
      have hS_pos : 0 < S := rpowGeOne_pos hx hα_pos
      let t := ratPow x p k hk * invPos S hS_pos
      have ht_gt1 : 1 < t := by
        dsimp [t]
        have h1 := mul_lt_mul_of_pos_right (invPos_pos S hS_pos) (le_of_lt hS_pos) hlt
        rwa [mul_invPos_cancel S hS_pos] at h1
      rcases nthRoot_lt_of_gt_one hx ht_gt1 with ⟨N0, hN0, hroot_lt⟩
      let N := N0 + k + 1
      have hN_ge : N0 ≤ N := by omega
      have hN_pos : 0 < N := by omega
      have hrootN_le : ratPow x 1 N hN_pos ≤ nthRoot x N0 hN0 := by
        have h1 : nthRoot x N0 hN0 = ratPow x 1 N0 hN0 := by
          unfold ratPow; rw [pow_one (le_trans zero_le_one hx)]
        rw [h1]
        exact ratPow_mono_exp hx hN_pos hN0 (by omega)
      have hrootN_lt : ratPow x 1 N hN_pos < t := lt_of_le_of_lt hrootN_le hroot_lt
      have hpN : k ≤ p * N := by
        have h1 : 1 * k ≤ p * N := Nat.mul_le_mul hp (by omega)
        omega
      let p' := p * N - k
      let k' := k * N
      have hk'_pos : 0 < k' := Nat.mul_pos hk hN_pos
      have hlt_exp : ((p' : Rat) / (k' : Rat)) < ((p : Rat) / (k : Rat)) := by
        rw [rat_div_nat_lt_iff hk'_pos hk]
        have hsum : p' * k + k * k = p * k' := by
          dsimp [p', k']
          have h1 : (p * N - k) * k + k * k = p * N * k := by
            rw [← Nat.add_mul, Nat.sub_add_cancel hpN]
          rw [h1, Nat.mul_assoc, Nat.mul_comm N k, ← Nat.mul_assoc]
        have hkk : 0 < k * k := Nat.mul_pos hk hk
        omega
      have hle_S : ratPow x p' k' hk'_pos ≤ S :=
        ratPow_le_rpowGeOne hx hα_pos hk'_pos hlt_exp
      have hprod_eq : ratPow x p' k' hk'_pos * ratPow x 1 N hN_pos = ratPow x p k hk := by
        rw [← ratPow_add_exp (le_trans zero_le_one hx) hk'_pos hN_pos]
        apply ratPow_eq_of_eq (le_trans zero_le_one hx) (Nat.mul_pos hk'_pos hN_pos) hk
        dsimp [p', k']
        have h1 : ((p * N - k) * N + 1 * (k * N)) * k = (p * N * N) * k := by
          have : (p * N - k) * N + k * N = p * N * N := by
            rw [← Nat.add_mul, Nat.sub_add_cancel hpN]
          rw [Nat.one_mul, this]
        rw [h1]
        have h2 : p * (k * N * N) = p * N * N * k := by
          rw [Nat.mul_assoc k N N, Nat.mul_comm k (N * N), ← Nat.mul_assoc, ← Nat.mul_assoc]
        rw [h2]
      have hmul_lt : ratPow x p' k' hk'_pos * ratPow x 1 N hN_pos < S * t := by
        have h1 : ratPow x p' k' hk'_pos * ratPow x 1 N hN_pos ≤ S * ratPow x 1 N hN_pos :=
          mul_le_mul_nonneg (ratPow_nonneg x p' k' hk'_pos) (ratPow_nonneg x 1 N hN_pos)
            hle_S (le_refl _)
        have h2 : S * ratPow x 1 N hN_pos < S * t :=
          mul_lt_mul_of_pos_left hS_pos (ratPow_nonneg x 1 N hN_pos) hrootN_lt
        exact lt_of_le_of_lt h1 h2
      have hSt : S * t = ratPow x p k hk := by
        dsimp [t]
        rw [mul_comm_nonneg (le_of_lt hS_pos) (mul_nonneg (ratPow_nonneg x p k hk) (le_of_lt (invPos_pos S hS_pos))),
            mul_assoc_nonneg (ratPow_nonneg x p k hk) (le_of_lt (invPos_pos S hS_pos)) (le_of_lt hS_pos),
            invPos_mul_cancel S hS_pos, mul_one_nonneg (ratPow_nonneg x p k hk)]
      rw [hprod_eq, hSt] at hmul_lt
      exact lt_irrefl _ hmul_lt

theorem rpowGeOne_one_exp {x : Real} (hx : 1 ≤ x) :
    rpowGeOne x 1 hx zero_lt_one = x := by
  have h1 : (1 : Real) = ofRat (((1 : Nat) : Rat) / ((1 : Nat) : Rat)) := by
    rw [one_def]; congr 1; grind
  have hpos : 0 < ofRat (((1 : Nat) : Rat) / ((1 : Nat) : Rat)) := by rw [← h1]; exact zero_lt_one
  rw [rpowGeOne_congr hx zero_lt_one hx hpos rfl h1,
      rpowGeOne_rat hx (by omega) (by omega) hpos,
      ratPow_one_exp (le_trans zero_le_one hx) 1 (by omega)]

theorem rpowGeOne_add_exp {x α β : Real} (hx : 1 ≤ x) (hα : 0 < α) (hβ : 0 < β) :
    rpowGeOne x (α + β) hx (by
      have := add_lt_add_left α hβ; rw [add_zero] at this; exact lt_trans hα this) =
    rpowGeOne x α hx hα * rpowGeOne x β hx hβ := by
  have hαβ : 0 < α + β := by
    have := add_lt_add_left α hβ; rw [add_zero] at this; exact lt_trans hα this
  apply le_antisymm
  · rw [rpowGeOne_le_iff]
    intro p k hk hpk
    rcases hpk with ⟨a, b, haα, hbβ, heq⟩
    -- Replace a, b by positive rationals a' < α, b' < β with p/k <= a' + b'
    have ha_pos : ∃ a', 0 ≤ a' ∧ α.L a' ∧ a ≤ a' := by
      by_cases ha0 : 0 ≤ a
      · exact ⟨a, ha0, haα, by grind⟩
      · exact ⟨0, by grind, ofRat_lt_self_iff.mp hα, by grind⟩
    have hb_pos : ∃ b', 0 ≤ b' ∧ β.L b' ∧ b ≤ b' := by
      by_cases hb0 : 0 ≤ b
      · exact ⟨b, hb0, hbβ, by grind⟩
      · exact ⟨0, by grind, ofRat_lt_self_iff.mp hβ, by grind⟩
    rcases ha_pos with ⟨a', ha'0, ha'α, haa'⟩
    rcases hb_pos with ⟨b', hb'0, hb'β, hbb'⟩
    rcases rat_eq_nat_div ha'0 with ⟨p₁, k₁, hk₁, rfl⟩
    rcases rat_eq_nat_div hb'0 with ⟨p₂, k₂, hk₂, rfl⟩
    have hle_sum : (p : Rat) / (k : Rat) ≤ (p₁ * k₂ + p₂ * k₁ : Nat) / (k₁ * k₂ : Nat) := by
      have h1 : ((p₁ * k₂ + p₂ * k₁ : Nat) : Rat) / ((k₁ * k₂ : Nat) : Rat) =
          (p₁ : Rat) / (k₁ : Rat) + (p₂ : Rat) / (k₂ : Rat) := by
        rw [Rat.natCast_add, Rat.natCast_mul, Rat.natCast_mul, Rat.natCast_mul]
        have hk1ne : (k₁ : Rat) ≠ 0 := rat_natCast_ne_zero hk₁
        have hk2ne : (k₂ : Rat) ≠ 0 := rat_natCast_ne_zero hk₂
        grind
      rw [h1]; grind
    have hnat := (rat_div_nat_le_iff hk (Nat.mul_pos hk₁ hk₂)).mp hle_sum
    have h1 := ratPow_mono_exp hx hk (Nat.mul_pos hk₁ hk₂) hnat
    rw [ratPow_add_exp (le_trans zero_le_one hx) hk₁ hk₂] at h1
    exact le_trans h1 (mul_le_mul_nonneg (ratPow_nonneg x p₁ k₁ hk₁) (ratPow_nonneg x p₂ k₂ hk₂)
      (ratPow_le_rpowGeOne hx hα hk₁ ha'α) (ratPow_le_rpowGeOne hx hβ hk₂ hb'β))
  · -- rpowGeOne x α * rpowGeOne x β <= rpowGeOne x (α + β)
    have hA := rpowGeOne_ge_one hx hα
    have hB := rpowGeOne_ge_one hx hβ
    rw [mul_of_nonneg (le_trans zero_le_one hA) (le_trans zero_le_one hB)]
    rintro q (hneg | ⟨a, b, ha, hb, haA, hbB, hlt⟩)
    · exact le_trans zero_le_one (rpowGeOne_ge_one hx hαβ) q hneg
    · rcases haA with ⟨y₁, ⟨p₁, k₁, hk₁, hp₁, rfl⟩, ha1⟩
      rcases hbB with ⟨y₂, ⟨p₂, k₂, hk₂, hp₂, rfl⟩, hb2⟩
      have hprod : ofRat a * ofRat b < ratPow x p₁ k₁ hk₁ * ratPow x p₂ k₂ hk₂ := by
        have h1 : ofRat a * ofRat b < ratPow x p₁ k₁ hk₁ * ofRat b :=
          mul_lt_mul_of_pos_right (ofRat_lt_iff.mpr hb) (ofRat_le_iff.mpr (by grind))
            (ofRat_lt_self_iff.mpr ha1)
        have h2 : ratPow x p₁ k₁ hk₁ * ofRat b < ratPow x p₁ k₁ hk₁ * ratPow x p₂ k₂ hk₂ :=
          mul_lt_mul_of_pos_left (lt_of_lt_of_le zero_lt_one (ratPow_ge_one hx p₁ k₁ hk₁))
            (ofRat_le_iff.mpr (by grind)) (ofRat_lt_self_iff.mpr hb2)
        exact lt_trans h1 h2
      rw [mul_ofRat_nonneg (by grind) (by grind),
          ← ratPow_add_exp (le_trans zero_le_one hx) hk₁ hk₂] at hprod
      have hsum_L : (α + β).L (((p₁ * k₂ + p₂ * k₁ : Nat) : Rat) / ((k₁ * k₂ : Nat) : Rat)) := by
        have h1 : ((p₁ * k₂ + p₂ * k₁ : Nat) : Rat) / ((k₁ * k₂ : Nat) : Rat) =
            (p₁ : Rat) / (k₁ : Rat) + (p₂ : Rat) / (k₂ : Rat) := by
          rw [Rat.natCast_add, Rat.natCast_mul, Rat.natCast_mul, Rat.natCast_mul]
          have hk1ne : (k₁ : Rat) ≠ 0 := rat_natCast_ne_zero hk₁
          have hk2ne : (k₂ : Rat) ≠ 0 := rat_natCast_ne_zero hk₂
          grind
        rw [h1]; exact ⟨_, _, hp₁, hp₂, rfl⟩
      have hle := ratPow_le_rpowGeOne hx hαβ (Nat.mul_pos hk₁ hk₂) hsum_L
      exact (rpowGeOne x (α + β) hx hαβ).downward (ofRat_lt_self_iff.mp (lt_of_lt_of_le hprod hle)) hlt

theorem rpowGeOne_mul_base {x y α : Real} (hx : 1 ≤ x) (hy : 1 ≤ y) (hα : 0 < α) :
    rpowGeOne (x * y) α (by
      have := mul_le_mul_nonneg zero_le_one zero_le_one hx hy
      rwa [mul_one_nonneg zero_le_one] at this) hα =
    rpowGeOne x α hx hα * rpowGeOne y α hy hα := by
  have hxy : 1 ≤ x * y := by
    have := mul_le_mul_nonneg zero_le_one zero_le_one hx hy
    rwa [mul_one_nonneg zero_le_one] at this
  apply le_antisymm
  · rw [rpowGeOne_le_iff]
    intro p k hk hpk
    rw [ratPow_mul_base (le_trans zero_le_one hx) (le_trans zero_le_one hy) p k hk]
    exact mul_le_mul_nonneg (ratPow_nonneg x p k hk) (ratPow_nonneg y p k hk)
      (ratPow_le_rpowGeOne hx hα hk hpk) (ratPow_le_rpowGeOne hy hα hk hpk)
  · have hA := rpowGeOne_ge_one hx hα
    have hB := rpowGeOne_ge_one hy hα
    rw [mul_of_nonneg (le_trans zero_le_one hA) (le_trans zero_le_one hB)]
    rintro q (hneg | ⟨a, b, ha, hb, haA, hbB, hlt⟩)
    · exact le_trans zero_le_one (rpowGeOne_ge_one hxy hα) q hneg
    · rcases haA with ⟨_, ⟨p₁, k₁, hk₁, hp₁, rfl⟩, ha1⟩
      rcases hbB with ⟨_, ⟨p₂, k₂, hk₂, hp₂, rfl⟩, hb2⟩
      -- Pick max of p₁/k₁ and p₂/k₂
      by_cases hcmp : p₁ * k₂ ≤ p₂ * k₁
      · have h1 := ratPow_mono_exp hx hk₁ hk₂ hcmp
        have hprod : ofRat a * ofRat b < ratPow x p₂ k₂ hk₂ * ratPow y p₂ k₂ hk₂ := by
          have ha2 : ofRat a < ratPow x p₂ k₂ hk₂ := lt_of_lt_of_le (ofRat_lt_self_iff.mpr ha1) h1
          have hb2' : ofRat b < ratPow y p₂ k₂ hk₂ := ofRat_lt_self_iff.mpr hb2
          have hm1 := mul_lt_mul_of_pos_right (ofRat_lt_iff.mpr hb) (ofRat_le_iff.mpr (by grind)) ha2
          have hm2 := mul_lt_mul_of_pos_left (lt_of_lt_of_le zero_lt_one (ratPow_ge_one hx p₂ k₂ hk₂))
            (ofRat_le_iff.mpr (by grind)) hb2'
          exact lt_trans hm1 hm2
        rw [mul_ofRat_nonneg (by grind) (by grind),
            ← ratPow_mul_base (le_trans zero_le_one hx) (le_trans zero_le_one hy) p₂ k₂ hk₂] at hprod
        have hle := ratPow_le_rpowGeOne hxy hα hk₂ hp₂
        exact (rpowGeOne (x * y) α hxy hα).downward (ofRat_lt_self_iff.mp (lt_of_lt_of_le hprod hle)) hlt
      · have h2 : ratPow y p₂ k₂ hk₂ ≤ ratPow y p₁ k₁ hk₁ :=
          ratPow_mono_exp hy hk₂ hk₁ (by omega)
        have hprod : ofRat a * ofRat b < ratPow x p₁ k₁ hk₁ * ratPow y p₁ k₁ hk₁ := by
          have ha1' : ofRat a < ratPow x p₁ k₁ hk₁ := ofRat_lt_self_iff.mpr ha1
          have hb1 : ofRat b < ratPow y p₁ k₁ hk₁ := lt_of_lt_of_le (ofRat_lt_self_iff.mpr hb2) h2
          have hm1 := mul_lt_mul_of_pos_right (ofRat_lt_iff.mpr hb) (ofRat_le_iff.mpr (by grind)) ha1'
          have hm2 := mul_lt_mul_of_pos_left (lt_of_lt_of_le zero_lt_one (ratPow_ge_one hx p₁ k₁ hk₁))
            (ofRat_le_iff.mpr (by grind)) hb1
          exact lt_trans hm1 hm2
        rw [mul_ofRat_nonneg (by grind) (by grind),
            ← ratPow_mul_base (le_trans zero_le_one hx) (le_trans zero_le_one hy) p₁ k₁ hk₁] at hprod
        have hle := ratPow_le_rpowGeOne hxy hα hk₁ hp₁
        exact (rpowGeOne (x * y) α hxy hα).downward (ofRat_lt_self_iff.mp (lt_of_lt_of_le hprod hle)) hlt

theorem rpowGeOne_mul_exp {x α β : Real} (hx : 1 ≤ x) (hα : 0 < α) (hβ : 0 < β) :
    rpowGeOne (rpowGeOne x β hx hβ) α (rpowGeOne_ge_one hx hβ) hα =
    rpowGeOne x (α * β) hx (mul_pos hα hβ) := by
  have hαβ : 0 < α * β := mul_pos hα hβ
  have hxβ : 1 ≤ rpowGeOne x β hx hβ := rpowGeOne_ge_one hx hβ
  apply le_antisymm
  · rw [rpowGeOne_le_iff]
    intro p₁ k₁ hk₁ hp₁
    -- Show ratPow (rpowGeOne x β) p₁ k₁ <= rpowGeOne x (α * β)
    -- Equivalently: pow (rpowGeOne x β) p₁ <= pow (rpowGeOne x (α * β)) k₁
    -- Wait: easier! Show ∀ q, (ratPow (rpowGeOne x β) p₁ k₁).L q -> (rpowGeOne x (α * β)).L q
    -- Since p₁/k₁ < α, pick a positive rational p₁'/k₁' with p₁/k₁ <= p₁'/k₁' < α
    have hpk1_nn : 0 ≤ (p₁ : Rat) / (k₁ : Rat) := by
      have hp1 : (0 : Rat) ≤ (p₁ : Rat) := Rat.natCast_nonneg
      have hk1 : (0 : Rat) < (k₁ : Rat) := by rw [Rat.lt_iff]; simp; omega
      have hinv := Rat.inv_pos.mpr hk1
      have h1 : (p₁ : Rat) / (k₁ : Rat) = (p₁ : Rat) * (k₁ : Rat)⁻¹ := by grind
      rw [h1]; exact Rat.mul_nonneg hp1 (by grind)
    -- Show rpowGeOne x β <= rpowGeOne x ((α * β) * (k₁/p₁)) if p₁ > 0!
    -- Even simpler: prove by pow_le_pow!
    -- For any natural m, pow (rpowGeOne x γ) m = rpowGeOne x (ofNat m * γ) by induction using rpowGeOne_add_exp!
    have hpow_eq : ∀ (γ : Real) (hγ : 0 < γ) (m : Nat) (hm : 0 < m),
        pow (rpowGeOne x γ hx hγ) m = rpowGeOne x (ofNat m * γ) hx
          (mul_pos (by rw [ofNat_def, zero_def, ofRat_lt_iff]; exact rat_natCast_pos hm) hγ) := by
      intro γ hγ m
      induction m with
      | zero => intro h; omega
      | succ m ih =>
        intro hm
        cases m with
        | zero =>
          rw [pow_one (le_trans zero_le_one (rpowGeOne_ge_one hx hγ))]
          have h1 : ofNat 1 * γ = γ := one_mul_nonneg (le_of_lt hγ)
          exact rpowGeOne_congr hx hγ hx _ rfl h1.symm
        | succ m' =>
          rw [pow_succ, ih (by omega), ← rpowGeOne_add_exp hx _ hγ]
          have hadd : ofNat (m' + 1) * γ + γ = ofNat (m' + 2) * γ := by
            have hn : ofNat (m' + 2) = ofNat (m' + 1) + 1 := by
              rw [ofNat_def, ofNat_def, one_def, add_ofRat]; congr 1
              rw [Rat.natCast_add, Rat.natCast_add]; grind
            rw [hn, right_distrib_nonneg (ofNat_nonneg (m' + 1)) zero_le_one (le_of_lt hγ),
                one_mul_nonneg (le_of_lt hγ)]
          exact rpowGeOne_congr hx _ hx _ rfl hadd
    by_cases hp1_0 : p₁ = 0
    · subst hp1_0
      have h0eq : ratPow (rpowGeOne x β hx hβ) 0 k₁ hk₁ = ratPow (rpowGeOne x β hx hβ) 0 1 (by omega) :=
        ratPow_eq_of_eq (le_trans zero_le_one hxβ) hk₁ (by omega) (by omega)
      rw [h0eq, ratPow_nat_exp (le_trans zero_le_one hxβ) 0, pow_zero]
      exact rpowGeOne_ge_one hx hαβ
    · have hp1_pos : 0 < p₁ := by omega
      exact Classical.byContradiction fun hnot => by
        have hlt : rpowGeOne x (α * β) hx hαβ < ratPow (rpowGeOne x β hx hβ) p₁ k₁ hk₁ :=
          not_le_iff_lt.mp hnot
        have hpow_lt := pow_lt_pow (le_trans zero_le_one (rpowGeOne_ge_one hx hαβ)) hlt hk₁
        rw [ratPow_pow (le_trans zero_le_one hxβ) p₁ k₁ hk₁,
            hpow_eq (α * β) hαβ k₁ hk₁, hpow_eq β hβ p₁ hp1_pos] at hpow_lt
        have hexp_le : ofNat p₁ * β ≤ ofNat k₁ * (α * β) := by
          have hp1_lt_k1α : ofNat p₁ ≤ ofNat k₁ * α := by
            have h1 : ofRat ((p₁ : Rat) / (k₁ : Rat)) < α := ofRat_lt_self_iff.mpr hp₁
            have hk1_pos : 0 < ofNat k₁ := by
              rw [ofNat_def, zero_def, ofRat_lt_iff]; exact rat_natCast_pos hk₁
            have h2 := mul_lt_mul_of_pos_left hk1_pos (ofRat_le_iff.mpr hpk1_nn) h1
            rw [ofNat_def, mul_ofRat_nonneg Rat.natCast_nonneg hpk1_nn] at h2
            have hcan : (k₁ : Rat) * ((p₁ : Rat) / (k₁ : Rat)) = (p₁ : Rat) := by
              have hk1ne : (k₁ : Rat) ≠ 0 := rat_natCast_ne_zero hk₁
              grind
            rw [hcan] at h2
            exact le_of_lt h2
          have h2 := mul_le_mul_nonneg (ofNat_nonneg p₁) (le_of_lt hβ) hp1_lt_k1α (le_refl β)
          rwa [mul_assoc_nonneg (ofNat_nonneg k₁) (le_of_lt hα) (le_of_lt hβ)] at h2
        have hle := rpowGeOne_mono_exp hx (mul_pos (by rw [ofNat_def, zero_def, ofRat_lt_iff]; exact rat_natCast_pos hp1_pos) hβ) hexp_le
        exact (lt_iff_le_not_le.mp hpow_lt).2 hle
  · rw [rpowGeOne_le_iff]
    intro p k hk hpk
    rw [mul_of_nonneg (le_of_lt hα) (le_of_lt hβ)] at hpk
    rcases hpk with (hneg | ⟨a, b, ha, hb, haα, hbβ, hlt⟩)
    · have hnn : (0 : Rat) ≤ (p : Rat) / (k : Rat) := by
        have hp0 : (0 : Rat) ≤ (p : Rat) := Rat.natCast_nonneg
        have hk0 : (0 : Rat) < (k : Rat) := rat_natCast_pos hk
        have hinv := Rat.inv_pos.mpr hk0
        have h1 : (p : Rat) / (k : Rat) = (p : Rat) * (k : Rat)⁻¹ := by grind
        rw [h1]; exact Rat.mul_nonneg hp0 (by grind)
      grind
    · rcases rat_eq_nat_div (show 0 ≤ a by grind) with ⟨p₁, k₁, hk₁, rfl⟩
      rcases rat_eq_nat_div (show 0 ≤ b by grind) with ⟨p₂, k₂, hk₂, rfl⟩
      have hprod_lt : ((p : Rat) / (k : Rat)) < ((p₁ * p₂ : Nat) : Rat) / ((k₁ * k₂ : Nat) : Rat) := by
        rw [Rat.natCast_mul, Rat.natCast_mul]
        have hk1ne : (k₁ : Rat) ≠ 0 := rat_natCast_ne_zero hk₁
        have hk2ne : (k₂ : Rat) ≠ 0 := rat_natCast_ne_zero hk₂
        have : ((p₁ : Rat) * (p₂ : Rat)) / ((k₁ : Rat) * (k₂ : Rat)) =
            ((p₁ : Rat) / (k₁ : Rat)) * ((p₂ : Rat) / (k₂ : Rat)) := by grind
        rw [this]; exact hlt
      have hnat := (rat_div_nat_lt_iff hk (Nat.mul_pos hk₁ hk₂)).mp hprod_lt
      have h1 : ratPow x p k hk ≤ ratPow x (p₁ * p₂) (k₁ * k₂) (Nat.mul_pos hk₁ hk₂) :=
        ratPow_mono_exp hx hk (Nat.mul_pos hk₁ hk₂) (by omega)
      have h1' : ratPow x (p₁ * p₂) (k₁ * k₂) (Nat.mul_pos hk₁ hk₂) =
          ratPow (ratPow x p₂ k₂ hk₂) p₁ k₁ hk₁ := by
        rw [ratPow_mul_exp (le_trans zero_le_one hx) hk₂ hk₁]
        exact ratPow_eq_of_eq (le_trans zero_le_one hx) (Nat.mul_pos hk₁ hk₂) (Nat.mul_pos hk₂ hk₁)
          (by rw [Nat.mul_comm k₂ k₁, Nat.mul_comm p₂ p₁])
      rw [h1'] at h1
      have h2 := ratPow_mono_base (ratPow_nonneg x p₂ k₂ hk₂) (ratPow_le_rpowGeOne hx hβ hk₂ hbβ) p₁ k₁ hk₁
      have h3 := ratPow_le_rpowGeOne hxβ hα hk₁ haα
      exact le_trans h1 (le_trans h2 h3)

/-! ### General `rpow` for all `x ≥ 0` and `α > 0` -/

noncomputable def rpow (x α : Real) : Real :=
  @dite Real (0 < x ∧ 0 < α) (Classical.propDecidable _)
    (fun h =>
      @dite Real (1 ≤ x) (Classical.propDecidable _)
        (fun hx1 => rpowGeOne x α hx1 h.2)
        (fun hxlt =>
          have hinv1 : 1 ≤ invPos x h.1 := by
            have hlt : x < 1 := not_le_iff_lt.mp hxlt
            have h1 := mul_lt_mul_of_pos_right (invPos_pos x h.1) (le_of_lt h.1) hlt
            rw [mul_invPos_cancel x h.1, one_mul_nonneg (le_of_lt (invPos_pos x h.1))] at h1
            exact le_of_lt h1
          invPos (rpowGeOne (invPos x h.1) α hinv1 h.2) (rpowGeOne_pos hinv1 h.2)))
    (fun _ => 0)

theorem rpow_of_ge_one {x α : Real} (hx : 1 ≤ x) (hα : 0 < α) :
    rpow x α = rpowGeOne x α hx hα := by
  unfold rpow
  have hpos : 0 < x ∧ 0 < α := ⟨lt_of_lt_of_le zero_lt_one hx, hα⟩
  simp [hpos, hx]

theorem rpow_of_lt_one {x α : Real} (hx0 : 0 < x) (hx1 : x < 1) (hα : 0 < α) :
    ∃ (hinv1 : 1 ≤ invPos x hx0),
      rpow x α = invPos (rpowGeOne (invPos x hx0) α hinv1 hα) (rpowGeOne_pos hinv1 hα) := by
  have hinv1 : 1 ≤ invPos x hx0 := by
    have h1 := mul_lt_mul_of_pos_right (invPos_pos x hx0) (le_of_lt hx0) hx1
    rw [mul_invPos_cancel x hx0, one_mul_nonneg (le_of_lt (invPos_pos x hx0))] at h1
    exact le_of_lt h1
  refine ⟨hinv1, ?_⟩
  unfold rpow
  have hpos : 0 < x ∧ 0 < α := ⟨hx0, hα⟩
  have hnot1 : ¬ 1 ≤ x := not_le_iff_lt.mpr hx1
  simp [hpos, hnot1]

theorem rpow_zero (α : Real) : rpow 0 α = 0 := by
  unfold rpow
  have hnot : ¬ (0 < (0 : Real) ∧ 0 < α) := fun h => lt_irrefl 0 h.1
  simp [hnot]

theorem rpow_nonneg (x α : Real) : 0 ≤ rpow x α := by
  unfold rpow
  split
  · split
    · exact le_trans zero_le_one (rpowGeOne_ge_one _ _)
    · exact le_of_lt (invPos_pos _ _)
  · exact le_refl 0

theorem rpow_pos {x α : Real} (hx : 0 < x) (hα : 0 < α) : 0 < rpow x α := by
  by_cases hx1 : 1 ≤ x
  · rw [rpow_of_ge_one hx1 hα]; exact rpowGeOne_pos hx1 hα
  · rcases rpow_of_lt_one hx (not_le_iff_lt.mp hx1) hα with ⟨_, heq⟩
    rw [heq]; exact invPos_pos _ _

theorem rpow_one_base {α : Real} (hα : 0 < α) : rpow 1 α = 1 := by
  rw [rpow_of_ge_one (le_refl 1) hα, rpowGeOne_one_base hα]

theorem invPos_invPos {x : Real} (hx : 0 < x) :
    invPos (invPos x hx) (invPos_pos x hx) = x := by
  have h1 : invPos (invPos x hx) (invPos_pos x hx) * invPos x hx = 1 :=
    invPos_mul_cancel (invPos x hx) (invPos_pos x hx)
  have h2 : (invPos (invPos x hx) (invPos_pos x hx) * invPos x hx) * x = 1 * x :=
    congrArg (fun z => z * x) h1
  rw [mul_assoc_nonneg (le_of_lt (invPos_pos _ _)) (le_of_lt (invPos_pos x hx)) (le_of_lt hx),
      invPos_mul_cancel x hx, mul_one_nonneg (le_of_lt (invPos_pos _ _)),
      one_mul_nonneg (le_of_lt hx)] at h2
  exact h2

theorem rpow_one_exp {x : Real} (hx : 0 ≤ x) : rpow x 1 = x := by
  by_cases hx0 : x = 0
  · subst hx0; exact rpow_zero 1
  · have hx_pos : 0 < x := lt_iff_le_not_le.mpr ⟨hx, fun h => hx0 (le_antisymm h hx)⟩
    by_cases hx1 : 1 ≤ x
    · rw [rpow_of_ge_one hx1 zero_lt_one, rpowGeOne_one_exp hx1]
    · rcases rpow_of_lt_one hx_pos (not_le_iff_lt.mp hx1) zero_lt_one with ⟨hinv1, heq⟩
      rw [heq, invPos_congr (rpowGeOne_pos hinv1 zero_lt_one) (invPos_pos x hx_pos)
            (rpowGeOne_one_exp hinv1), invPos_invPos hx_pos]

theorem rpow_invPos {x α : Real} (hx : 0 < x) (hα : 0 < α) :
    rpow (invPos x hx) α = invPos (rpow x α) (rpow_pos hx hα) := by
  by_cases hx1 : 1 ≤ x
  · by_cases heq1 : x = 1
    · subst heq1
      have hinv1 : invPos 1 zero_lt_one = 1 := by
        have := mul_invPos_cancel 1 zero_lt_one
        rwa [one_mul_nonneg (le_of_lt (invPos_pos 1 zero_lt_one))] at this
      have h1 : rpow 1 α = 1 := rpow_one_base hα
      rw [invPos_congr hx zero_lt_one rfl, hinv1,
          invPos_congr (rpow_pos hx hα) zero_lt_one h1, h1, hinv1]
    · have hxgt1 : 1 < x := lt_iff_le_not_le.mpr ⟨hx1, fun h => heq1 (le_antisymm h hx1)⟩
      have hinv_lt1 : invPos x hx < 1 := by
        have h1 := mul_lt_mul_of_pos_right (invPos_pos x hx) zero_le_one hxgt1
        rw [one_mul_nonneg (le_of_lt (invPos_pos x hx)), mul_invPos_cancel x hx] at h1
        exact h1
      rcases rpow_of_lt_one (invPos_pos x hx) hinv_lt1 hα with ⟨hinv_ge, heq⟩
      rw [heq]
      have heq_base : rpowGeOne (invPos (invPos x hx) (invPos_pos x hx)) α hinv_ge hα = rpow x α := by
        rw [rpow_of_ge_one hx1 hα]
        exact rpowGeOne_congr hinv_ge hα hx1 hα (invPos_invPos hx) rfl
      exact invPos_congr (rpowGeOne_pos hinv_ge hα) (rpow_pos hx hα) heq_base
  · have hx_lt1 : x < 1 := not_le_iff_lt.mp hx1
    rcases rpow_of_lt_one hx hx_lt1 hα with ⟨hinv1, heq⟩
    rw [rpow_of_ge_one hinv1 hα]
    rw [invPos_congr (rpow_pos hx hα) (invPos_pos _ _) heq, invPos_invPos (rpowGeOne_pos hinv1 hα)]

theorem invPos_mul {x y : Real} (hx : 0 < x) (hy : 0 < y) :
    invPos (x * y) (mul_pos hx hy) = invPos x hx * invPos y hy := by
  have h1 : (x * y) * (invPos x hx * invPos y hy) = 1 := by
    rw [mul_assoc_nonneg (le_of_lt hx) (le_of_lt hy) (mul_nonneg (le_of_lt (invPos_pos x hx)) (le_of_lt (invPos_pos y hy))),
        ← mul_assoc_nonneg (le_of_lt hy) (le_of_lt (invPos_pos x hx)) (le_of_lt (invPos_pos y hy)),
        mul_comm_nonneg (le_of_lt hy) (le_of_lt (invPos_pos x hx)),
        mul_assoc_nonneg (le_of_lt (invPos_pos x hx)) (le_of_lt hy) (le_of_lt (invPos_pos y hy)),
        mul_invPos_cancel y hy, mul_one_nonneg (le_of_lt (invPos_pos x hx)),
        mul_invPos_cancel x hx]
  have h2 : invPos (x * y) (mul_pos hx hy) * ((x * y) * (invPos x hx * invPos y hy)) =
      invPos (x * y) (mul_pos hx hy) * 1 := congrArg (fun z => invPos (x * y) (mul_pos hx hy) * z) h1
  rw [← mul_assoc_nonneg (le_of_lt (invPos_pos _ _)) (le_of_lt (mul_pos hx hy))
        (mul_nonneg (le_of_lt (invPos_pos x hx)) (le_of_lt (invPos_pos y hy))),
      invPos_mul_cancel (x * y) (mul_pos hx hy),
      one_mul_nonneg (mul_nonneg (le_of_lt (invPos_pos x hx)) (le_of_lt (invPos_pos y hy))),
      mul_one_nonneg (le_of_lt (invPos_pos _ _))] at h2
  exact h2.symm

theorem rpow_mul_base {x y α : Real} (hx : 0 ≤ x) (hy : 0 ≤ y) (hα : 0 < α) :
    rpow (x * y) α = rpow x α * rpow y α := by
  by_cases hx0 : x = 0
  · subst hx0; rw [zero_mul_nonneg hy, rpow_zero, zero_mul_nonneg (rpow_nonneg y α)]
  by_cases hy0 : y = 0
  · subst hy0; rw [mul_zero_nonneg hx, rpow_zero, mul_zero_nonneg (rpow_nonneg x α)]
  have hx_pos : 0 < x := lt_iff_le_not_le.mpr ⟨hx, fun h => hx0 (le_antisymm h hx)⟩
  have hy_pos : 0 < y := lt_iff_le_not_le.mpr ⟨hy, fun h => hy0 (le_antisymm h hy)⟩
  by_cases hx1 : 1 ≤ x
  · by_cases hy1 : 1 ≤ y
    · have hxy1 : 1 ≤ x * y := by
        have := mul_le_mul_nonneg zero_le_one zero_le_one hx1 hy1
        rwa [mul_one_nonneg zero_le_one] at this
      rw [rpow_of_ge_one hxy1 hα, rpow_of_ge_one hx1 hα, rpow_of_ge_one hy1 hα,
          rpowGeOne_mul_base hx1 hy1 hα]
    · -- x >= 1, 0 < y < 1
      have hy_lt1 : y < 1 := not_le_iff_lt.mp hy1
      have hinv_y : 1 ≤ invPos y hy_pos := by
        have h1 := mul_lt_mul_of_pos_right (invPos_pos y hy_pos) (le_of_lt hy_pos) hy_lt1
        rw [mul_invPos_cancel y hy_pos, one_mul_nonneg (le_of_lt (invPos_pos y hy_pos))] at h1
        exact le_of_lt h1
      by_cases hxy1 : 1 ≤ x * y
      · -- x = (x * y) * invPos y, both >= 1!
        have hx_eq : x = (x * y) * invPos y hy_pos := by
          rw [mul_assoc_nonneg hx hy (le_of_lt (invPos_pos y hy_pos)),
              mul_invPos_cancel y hy_pos, mul_one_nonneg hx]
        have h1 : rpow x α = rpow (x * y) α * rpow (invPos y hy_pos) α := by
          conv => lhs; rw [hx_eq]
          rw [rpow_of_ge_one (by rw [← hx_eq]; exact hx1) hα,
              rpow_of_ge_one hxy1 hα, rpow_of_ge_one hinv_y hα,
              rpowGeOne_mul_base hxy1 hinv_y hα]
        rw [rpow_invPos hy_pos hα] at h1
        have h2 : rpow x α * rpow y α = (rpow (x * y) α * invPos (rpow y α) (rpow_pos hy_pos hα)) * rpow y α :=
          congrArg (fun z => z * rpow y α) h1
        rw [mul_assoc_nonneg (rpow_nonneg _ α) (le_of_lt (invPos_pos _ _)) (rpow_nonneg y α),
            invPos_mul_cancel (rpow y α) (rpow_pos hy_pos hα),
            mul_one_nonneg (rpow_nonneg _ α)] at h2
        exact h2.symm
      · have hxy_lt1 : x * y < 1 := not_le_iff_lt.mp hxy1
        have hinv_xy : 1 ≤ invPos (x * y) (mul_pos hx_pos hy_pos) := by
          have h1 := mul_lt_mul_of_pos_right (invPos_pos (x * y) (mul_pos hx_pos hy_pos))
            (le_of_lt (mul_pos hx_pos hy_pos)) hxy_lt1
          rw [mul_invPos_cancel (x * y) (mul_pos hx_pos hy_pos),
              one_mul_nonneg (le_of_lt (invPos_pos (x * y) (mul_pos hx_pos hy_pos)))] at h1
          exact le_of_lt h1
        have hiy_eq : invPos y hy_pos = x * invPos (x * y) (mul_pos hx_pos hy_pos) := by
          rw [invPos_mul hx_pos hy_pos,
              ← mul_assoc_nonneg hx (le_of_lt (invPos_pos x hx_pos)) (le_of_lt (invPos_pos y hy_pos)),
              mul_invPos_cancel x hx_pos, one_mul_nonneg (le_of_lt (invPos_pos y hy_pos))]
        have h1 : rpow (invPos y hy_pos) α = rpow x α * rpow (invPos (x * y) (mul_pos hx_pos hy_pos)) α := by
          conv => lhs; rw [hiy_eq]
          rw [rpow_of_ge_one (by rw [← hiy_eq]; exact hinv_y) hα,
              rpow_of_ge_one hx1 hα, rpow_of_ge_one hinv_xy hα,
              rpowGeOne_mul_base hx1 hinv_xy hα]
        rw [rpow_invPos hy_pos hα, rpow_invPos (mul_pos hx_pos hy_pos) hα] at h1
        have h2 : rpow (x * y) α * (invPos (rpow y α) (rpow_pos hy_pos hα) * rpow y α) =
            rpow (x * y) α * ((rpow x α * invPos (rpow (x * y) α) (rpow_pos (mul_pos hx_pos hy_pos) hα)) * rpow y α) :=
          congrArg (fun z => rpow (x * y) α * (z * rpow y α)) h1
        rw [invPos_mul_cancel (rpow y α) (rpow_pos hy_pos hα),
            mul_one_nonneg (rpow_nonneg (x * y) α),
            ← mul_assoc_nonneg (rpow_nonneg (x * y) α)
              (mul_nonneg (rpow_nonneg x α) (le_of_lt (invPos_pos _ _))) (rpow_nonneg y α),
            mul_comm_nonneg (rpow_nonneg (x * y) α) (mul_nonneg (rpow_nonneg x α) (le_of_lt (invPos_pos _ _))),
            mul_assoc_nonneg (rpow_nonneg x α) (le_of_lt (invPos_pos _ _)) (rpow_nonneg (x * y) α),
            invPos_mul_cancel (rpow (x * y) α) (rpow_pos (mul_pos hx_pos hy_pos) hα),
            mul_one_nonneg (rpow_nonneg x α)] at h2
        exact h2
  · by_cases hy1 : 1 ≤ y
    · rw [mul_comm_nonneg hx hy, mul_comm_nonneg (rpow_nonneg x α) (rpow_nonneg y α)]
      have hx_lt1 : x < 1 := not_le_iff_lt.mp hx1
      have hinv_x : 1 ≤ invPos x hx_pos := by
        have h1 := mul_lt_mul_of_pos_right (invPos_pos x hx_pos) (le_of_lt hx_pos) hx_lt1
        rw [mul_invPos_cancel x hx_pos, one_mul_nonneg (le_of_lt (invPos_pos x hx_pos))] at h1
        exact le_of_lt h1
      by_cases hyx1 : 1 ≤ y * x
      · have hy_eq : y = (y * x) * invPos x hx_pos := by
          rw [mul_assoc_nonneg hy hx (le_of_lt (invPos_pos x hx_pos)),
              mul_invPos_cancel x hx_pos, mul_one_nonneg hy]
        have h1 : rpow y α = rpow (y * x) α * rpow (invPos x hx_pos) α := by
          conv => lhs; rw [hy_eq]
          rw [rpow_of_ge_one (by rw [← hy_eq]; exact hy1) hα,
              rpow_of_ge_one hyx1 hα, rpow_of_ge_one hinv_x hα,
              rpowGeOne_mul_base hyx1 hinv_x hα]
        rw [rpow_invPos hx_pos hα] at h1
        have h2 : rpow y α * rpow x α = (rpow (y * x) α * invPos (rpow x α) (rpow_pos hx_pos hα)) * rpow x α :=
          congrArg (fun z => z * rpow x α) h1
        rw [mul_assoc_nonneg (rpow_nonneg _ α) (le_of_lt (invPos_pos _ _)) (rpow_nonneg x α),
            invPos_mul_cancel (rpow x α) (rpow_pos hx_pos hα),
            mul_one_nonneg (rpow_nonneg _ α)] at h2
        exact h2.symm
      · have hyx_lt1 : y * x < 1 := not_le_iff_lt.mp hyx1
        have hinv_yx : 1 ≤ invPos (y * x) (mul_pos hy_pos hx_pos) := by
          have h1 := mul_lt_mul_of_pos_right (invPos_pos (y * x) (mul_pos hy_pos hx_pos))
            (le_of_lt (mul_pos hy_pos hx_pos)) hyx_lt1
          rw [mul_invPos_cancel (y * x) (mul_pos hy_pos hx_pos),
              one_mul_nonneg (le_of_lt (invPos_pos (y * x) (mul_pos hy_pos hx_pos)))] at h1
          exact le_of_lt h1
        have hix_eq : invPos x hx_pos = y * invPos (y * x) (mul_pos hy_pos hx_pos) := by
          rw [invPos_mul hy_pos hx_pos,
              ← mul_assoc_nonneg hy (le_of_lt (invPos_pos y hy_pos)) (le_of_lt (invPos_pos x hx_pos)),
              mul_invPos_cancel y hy_pos, one_mul_nonneg (le_of_lt (invPos_pos x hx_pos))]
        have h1 : rpow (invPos x hx_pos) α = rpow y α * rpow (invPos (y * x) (mul_pos hy_pos hx_pos)) α := by
          conv => lhs; rw [hix_eq]
          rw [rpow_of_ge_one (by rw [← hix_eq]; exact hinv_x) hα,
              rpow_of_ge_one hy1 hα, rpow_of_ge_one hinv_yx hα,
              rpowGeOne_mul_base hy1 hinv_yx hα]
        rw [rpow_invPos hx_pos hα, rpow_invPos (mul_pos hy_pos hx_pos) hα] at h1
        have h2 : rpow (y * x) α * (invPos (rpow x α) (rpow_pos hx_pos hα) * rpow x α) =
            rpow (y * x) α * ((rpow y α * invPos (rpow (y * x) α) (rpow_pos (mul_pos hy_pos hx_pos) hα)) * rpow x α) :=
          congrArg (fun z => rpow (y * x) α * (z * rpow x α)) h1
        rw [invPos_mul_cancel (rpow x α) (rpow_pos hx_pos hα),
            mul_one_nonneg (rpow_nonneg (y * x) α),
            ← mul_assoc_nonneg (rpow_nonneg (y * x) α)
              (mul_nonneg (rpow_nonneg y α) (le_of_lt (invPos_pos _ _))) (rpow_nonneg x α),
            mul_comm_nonneg (rpow_nonneg (y * x) α) (mul_nonneg (rpow_nonneg y α) (le_of_lt (invPos_pos _ _))),
            mul_assoc_nonneg (rpow_nonneg y α) (le_of_lt (invPos_pos _ _)) (rpow_nonneg (y * x) α),
            invPos_mul_cancel (rpow (y * x) α) (rpow_pos (mul_pos hy_pos hx_pos) hα),
            mul_one_nonneg (rpow_nonneg y α)] at h2
        exact h2
    · have hx_lt1 : x < 1 := not_le_iff_lt.mp hx1
      have hy_lt1 : y < 1 := not_le_iff_lt.mp hy1
      have hinv_x : 1 ≤ invPos x hx_pos := by
        have h1 := mul_lt_mul_of_pos_right (invPos_pos x hx_pos) (le_of_lt hx_pos) hx_lt1
        rw [mul_invPos_cancel x hx_pos, one_mul_nonneg (le_of_lt (invPos_pos x hx_pos))] at h1
        exact le_of_lt h1
      have hinv_y : 1 ≤ invPos y hy_pos := by
        have h1 := mul_lt_mul_of_pos_right (invPos_pos y hy_pos) (le_of_lt hy_pos) hy_lt1
        rw [mul_invPos_cancel y hy_pos, one_mul_nonneg (le_of_lt (invPos_pos y hy_pos))] at h1
        exact le_of_lt h1
      have hinv_xy : 1 ≤ invPos (x * y) (mul_pos hx_pos hy_pos) := by
        rw [invPos_mul hx_pos hy_pos]
        have := mul_le_mul_nonneg zero_le_one zero_le_one hinv_x hinv_y
        rwa [mul_one_nonneg zero_le_one] at this
      have h1 : rpow (invPos (x * y) (mul_pos hx_pos hy_pos)) α =
          rpow (invPos x hx_pos) α * rpow (invPos y hy_pos) α := by
        rw [rpow_of_ge_one hinv_xy hα, rpow_of_ge_one hinv_x hα, rpow_of_ge_one hinv_y hα,
            ← rpowGeOne_mul_base hinv_x hinv_y hα]
        exact rpowGeOne_congr hinv_xy hα _ hα (invPos_mul hx_pos hy_pos) rfl
      rw [rpow_invPos (mul_pos hx_pos hy_pos) hα, rpow_invPos hx_pos hα, rpow_invPos hy_pos hα,
          ← invPos_mul (rpow_pos hx_pos hα) (rpow_pos hy_pos hα)] at h1
      have h3 : rpow (x * y) α * (invPos (rpow (x * y) α) (rpow_pos (mul_pos hx_pos hy_pos) hα) * (rpow x α * rpow y α)) =
          rpow (x * y) α * (invPos (rpow x α * rpow y α) (mul_pos (rpow_pos hx_pos hα) (rpow_pos hy_pos hα)) * (rpow x α * rpow y α)) :=
        congrArg (fun z => rpow (x * y) α * (z * (rpow x α * rpow y α))) h1
      rw [invPos_mul_cancel (rpow x α * rpow y α) (mul_pos (rpow_pos hx_pos hα) (rpow_pos hy_pos hα)),
          mul_one_nonneg (rpow_nonneg (x * y) α),
          ← mul_assoc_nonneg (rpow_nonneg (x * y) α) (le_of_lt (invPos_pos _ _))
            (mul_nonneg (rpow_nonneg x α) (rpow_nonneg y α)),
          mul_invPos_cancel (rpow (x * y) α) (rpow_pos (mul_pos hx_pos hy_pos) hα),
          one_mul_nonneg (mul_nonneg (rpow_nonneg x α) (rpow_nonneg y α))] at h3
      exact h3.symm

theorem rpow_ge_self_of_le_one {x α : Real} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hα0 : 0 < α) (hα1 : α ≤ 1) : x ≤ rpow x α := by
  by_cases hx_zero : x = 0
  · subst hx_zero; rw [rpow_zero]; exact le_refl 0
  have hx_pos : 0 < x := lt_iff_le_not_le.mpr ⟨hx0, fun h => hx_zero (le_antisymm h hx0)⟩
  by_cases hx_one : x = 1
  · subst hx_one; rw [rpow_one_base hα0]; exact le_refl 1
  have hx_lt1 : x < 1 := lt_iff_le_not_le.mpr ⟨hx1, fun h => hx_one (le_antisymm hx1 h)⟩
  rcases rpow_of_lt_one hx_pos hx_lt1 hα0 with ⟨hinv1, heq⟩
  rw [heq]
  have hmono : rpowGeOne (invPos x hx_pos) α hinv1 hα0 ≤ rpowGeOne (invPos x hx_pos) 1 hinv1 zero_lt_one :=
    rpowGeOne_mono_exp hinv1 hα0 hα1
  rw [rpowGeOne_one_exp hinv1] at hmono
  -- Invert both sides: x = invPos (invPos x) <= invPos (rpowGeOne (invPos x) α)
  have h1 := mul_le_mul_nonneg (le_of_lt (rpowGeOne_pos hinv1 hα0)) (le_of_lt (invPos_pos _ _))
    hmono (le_refl (invPos (rpowGeOne (invPos x hx_pos) α hinv1 hα0) (rpowGeOne_pos hinv1 hα0)))
  rw [mul_invPos_cancel _ _] at h1
  have h2 := mul_le_mul_nonneg (le_of_lt hx_pos) zero_le_one (le_refl x) h1
  rw [mul_one_nonneg (le_of_lt hx_pos),
      ← mul_assoc_nonneg (le_of_lt hx_pos) (le_of_lt (invPos_pos x hx_pos)) (le_of_lt (invPos_pos _ _)),
      mul_invPos_cancel x hx_pos, one_mul_nonneg (le_of_lt (invPos_pos _ _))] at h2
  exact h2

theorem rpow_subadd {a b α : Real} (ha : 0 ≤ a) (hb : 0 ≤ b) (hα0 : 0 < α) (hα1 : α ≤ 1) :
    rpow (a + b) α ≤ rpow a α + rpow b α := by
  by_cases ha0 : a = 0
  · subst ha0; rw [zero_add, rpow_zero, zero_add]; exact le_refl _
  by_cases hb0 : b = 0
  · subst hb0; rw [add_zero, rpow_zero, add_zero]; exact le_refl _
  have ha_pos : 0 < a := lt_iff_le_not_le.mpr ⟨ha, fun h => ha0 (le_antisymm h ha)⟩
  have hb_pos : 0 < b := lt_iff_le_not_le.mpr ⟨hb, fun h => hb0 (le_antisymm h hb)⟩
  let s := a + b
  have hs_pos : 0 < s := by
    have := add_lt_add_left a hb_pos; rw [add_zero] at this; exact lt_trans ha_pos this
  let u := a * invPos s hs_pos
  let v := b * invPos s hs_pos
  have hu0 : 0 ≤ u := mul_nonneg ha (le_of_lt (invPos_pos s hs_pos))
  have hv0 : 0 ≤ v := mul_nonneg hb (le_of_lt (invPos_pos s hs_pos))
  have huv : u + v = 1 := by
    dsimp [u, v]
    rw [← right_distrib_nonneg ha hb (le_of_lt (invPos_pos s hs_pos))]
    exact mul_invPos_cancel s hs_pos
  have hu1 : u ≤ 1 := by
    rw [← huv]; have := add_le_add (le_refl u) hv0; rwa [add_zero] at this
  have hv1 : v ≤ 1 := by
    rw [← huv]; have := add_le_add hu0 (le_refl v); rwa [zero_add] at this
  have h1 : 1 ≤ rpow u α + rpow v α := by
    rw [← huv]
    exact add_le_add (rpow_ge_self_of_le_one hu0 hu1 hα0 hα1) (rpow_ge_self_of_le_one hv0 hv1 hα0 hα1)
  have h2 := mul_le_mul_nonneg zero_le_one (rpow_nonneg s α) h1 (le_refl (rpow s α))
  rw [one_mul_nonneg (rpow_nonneg s α),
      right_distrib_nonneg (rpow_nonneg u α) (rpow_nonneg v α) (rpow_nonneg s α),
      ← rpow_mul_base hu0 (le_of_lt hs_pos) hα0,
      ← rpow_mul_base hv0 (le_of_lt hs_pos) hα0] at h2
  have hus : u * s = a := by
    dsimp [u]; rw [mul_assoc_nonneg ha (le_of_lt (invPos_pos s hs_pos)) (le_of_lt hs_pos),
      invPos_mul_cancel s hs_pos, mul_one_nonneg ha]
  have hvs : v * s = b := by
    dsimp [v]; rw [mul_assoc_nonneg hb (le_of_lt (invPos_pos s hs_pos)) (le_of_lt hs_pos),
      invPos_mul_cancel s hs_pos, mul_one_nonneg hb]
  rw [hus, hvs] at h2
  exact h2

theorem rpow_mono_base_ge_one {x y α : Real} (hx : 1 ≤ x) (hxy : x ≤ y) (hα : 0 < α) :
    rpow x α ≤ rpow y α := by
  rw [rpow_of_ge_one hx hα, rpow_of_ge_one (le_trans hx hxy) hα]
  exact rpowGeOne_mono_base hx hxy hα

theorem rpow_mono_exp_ge_one {x α β : Real} (hx : 1 ≤ x) (hα : 0 < α) (hαβ : α ≤ β) :
    rpow x α ≤ rpow x β := by
  rw [rpow_of_ge_one hx hα, rpow_of_ge_one hx (lt_of_lt_of_le hα hαβ)]
  exact rpowGeOne_mono_exp hx hα hαβ

theorem rpow_add_exp_ge_one {x α β : Real} (hx : 1 ≤ x) (hα : 0 < α) (hβ : 0 < β) :
    rpow x (α + β) = rpow x α * rpow x β := by
  have hαβ : 0 < α + β := by
    have := add_lt_add_left α hβ; rw [add_zero] at this; exact lt_trans hα this
  rw [rpow_of_ge_one hx hαβ, rpow_of_ge_one hx hα, rpow_of_ge_one hx hβ]
  exact rpowGeOne_add_exp hx hα hβ

theorem rpow_mul_exp_ge_one {x α β : Real} (hx : 1 ≤ x) (hα : 0 < α) (hβ : 0 < β) :
    rpow (rpow x β) α = rpow x (α * β) := by
  have hxβ : 1 ≤ rpow x β := by
    rw [rpow_of_ge_one hx hβ]; exact rpowGeOne_ge_one hx hβ
  rw [rpow_of_ge_one hxβ hα, rpow_of_ge_one hx (mul_pos hα hβ)]
  have h1 : rpow x β = rpowGeOne x β hx hβ := rpow_of_ge_one hx hβ
  rw [← rpowGeOne_mul_exp hx hα hβ]
  -- Both sides are rpowGeOne of equal bases
  apply le_antisymm
  · rw [rpowGeOne_le_iff]; intro p k hk hpk
    rw [h1]; exact ratPow_le_rpowGeOne (rpowGeOne_ge_one hx hβ) hα hk hpk
  · rw [rpowGeOne_le_iff]; intro p k hk hpk
    rw [← h1]; exact ratPow_le_rpowGeOne hxβ hα hk hpk

theorem rpow_rat_ge_one {x : Real} (hx : 1 ≤ x) {p k : Nat} (hp : 0 < p) (hk : 0 < k) :
    rpow x (ofRat ((p : Rat) / (k : Rat))) = ratPow x p k hk := by
  have hα : 0 < ofRat ((p : Rat) / (k : Rat)) := by
    rw [zero_def, ofRat_lt_iff]
    have hp_pos : (0 : Rat) < (p : Rat) := rat_natCast_pos hp
    have hk_pos : (0 : Rat) < (k : Rat) := rat_natCast_pos hk
    have hinv := Rat.inv_pos.mpr hk_pos
    have h1 : (p : Rat) / (k : Rat) = (p : Rat) * (k : Rat)⁻¹ := by grind
    rw [h1]; exact Rat.mul_pos hp_pos hinv
  rw [rpow_of_ge_one hx hα]
  exact rpowGeOne_rat hx hp hk hα

theorem rpow_sq_eq {x α : Real} (hx : 0 ≤ x) (hα : 0 < α) :
    rpow x α * rpow x α = rpow x (α + α) := by
  by_cases hx0 : x = 0
  · subst hx0; rw [rpow_zero, rpow_zero, mul_zero_nonneg (le_refl 0)]
  have hx_pos : 0 < x := lt_iff_le_not_le.mpr ⟨hx, fun h => hx0 (le_antisymm h hx)⟩
  by_cases hx1 : 1 ≤ x
  · exact (rpow_add_exp_ge_one hx1 hα hα).symm
  · have hx_lt1 : x < 1 := not_le_iff_lt.mp hx1
    have hinv1 : 1 ≤ invPos x hx_pos := by
      have h1 := mul_lt_mul_of_pos_right (invPos_pos x hx_pos) (le_of_lt hx_pos) hx_lt1
      rw [mul_invPos_cancel x hx_pos, one_mul_nonneg (le_of_lt (invPos_pos x hx_pos))] at h1
      exact le_of_lt h1
    have hα2 : 0 < α + α := by
      have := add_lt_add_left α hα; rw [add_zero] at this; exact lt_trans hα this
    have h1 := rpow_add_exp_ge_one hinv1 hα hα
    rw [rpow_invPos hx_pos hα2, rpow_invPos hx_pos hα, ← invPos_mul (rpow_pos hx_pos hα) (rpow_pos hx_pos hα)] at h1
    have h3 : rpow x (α + α) * (invPos (rpow x (α + α)) (rpow_pos hx_pos hα2) * (rpow x α * rpow x α)) =
        rpow x (α + α) * (invPos (rpow x α * rpow x α) (mul_pos (rpow_pos hx_pos hα) (rpow_pos hx_pos hα)) * (rpow x α * rpow x α)) :=
      congrArg (fun z => rpow x (α + α) * (z * (rpow x α * rpow x α))) h1
    rw [invPos_mul_cancel (rpow x α * rpow x α) (mul_pos (rpow_pos hx_pos hα) (rpow_pos hx_pos hα)),
        mul_one_nonneg (rpow_nonneg x (α + α)),
        ← mul_assoc_nonneg (rpow_nonneg x (α + α)) (le_of_lt (invPos_pos _ _))
          (mul_nonneg (rpow_nonneg x α) (rpow_nonneg x α)),
        mul_invPos_cancel (rpow x (α + α)) (rpow_pos hx_pos hα2),
        one_mul_nonneg (mul_nonneg (rpow_nonneg x α) (rpow_nonneg x α))] at h3
    exact h3

end Real

/-! ## Section 3: Metric Spaces, Holder Maps, and McShane Extension -/

/-- A metric space (X, d) over `Real`. -/
structure MetricSpace (X : Type) where
  dist : X → X → Real
  dist_nonneg : ∀ x y, 0 ≤ dist x y
  dist_self : ∀ x, dist x x = 0
  eq_of_dist_eq_zero : ∀ {x y}, dist x y = 0 → x = y
  dist_comm : ∀ x y, dist x y = dist y x
  dist_triangle : ∀ x y z, dist x z ≤ dist x y + dist y z

/-- A map f from a subset S of X into Y is (K, α)-Holder. -/
def IsHolderOn {X Y : Type} (mX : MetricSpace X) (mY : MetricSpace Y)
    (S : X → Prop) (f : {x : X // S x} → Y) (K α : Real) : Prop :=
  ∀ (x y : {x : X // S x}), mY.dist (f x) (f y) ≤ K * Real.rpow (mX.dist x.1 y.1) α

/-- A map F : X → Y is (K, α)-Holder on all of X. -/
def IsHolder {X Y : Type} (mX : MetricSpace X) (mY : MetricSpace Y)
    (F : X → Y) (K α : Real) : Prop :=
  ∀ (x y : X), mY.dist (F x) (F y) ≤ K * Real.rpow (mX.dist x y) α

/-- B_C(X, Y): the set of exponents α ∈ (0, 1] such that every (K, α)-Holder map
    from any subset S ⊆ X into Y extends to a (C * K, α)-Holder map on all of X. -/
def B_C {X Y : Type} (mX : MetricSpace X) (mY : MetricSpace Y) (C α : Real) : Prop :=
  0 < α ∧ α ≤ 1 ∧
  ∀ (S : X → Prop) (K : Real), 0 < K →
    ∀ (f : {x : X // S x} → Y), IsHolderOn mX mY S f K α →
      ∃ F : X → Y, (∀ (x : {x : X // S x}), F x.1 = f x) ∧ IsHolder mX mY F (C * K) α

/-- B(X, Y) = ⋃_{C ≥ 1} B_C(X, Y). -/
def B_union {X Y : Type} (mX : MetricSpace X) (mY : MetricSpace Y) (α : Real) : Prop :=
  ∃ C : Real, 1 ≤ C ∧ B_C mX mY C α

/-! ### McShane's Lipschitz Extension Theorem for Real-Valued Maps -/

theorem mcshane_extension {X : Type} (mX : MetricSpace X) (S : X → Prop)
    (L : Real) (hL : 0 ≤ L) (f : {x : X // S x} → Real)
    (hf : ∀ (a b : {x : X // S x}), Real.abs (f a - f b) ≤ L * mX.dist a.1 b.1) :
    ∃ F : X → Real, (∀ (a : {x : X // S x}), F a.1 = f a) ∧
      ∀ (x y : X), Real.abs (F x - F y) ≤ L * mX.dist x y := by
  by_cases hne : ∃ a : X, S a
  · rcases hne with ⟨a0, ha0⟩
    let s0 : {x : X // S x} := ⟨a0, ha0⟩
    let E (x : X) : Real → Prop :=
      fun v => ∃ a : {x : X // S x}, v = f a + L * mX.dist x a.1
    have hE_ne : ∀ x, ∃ v, E x v := fun x => ⟨f s0 + L * mX.dist x s0.1, s0, rfl⟩
    have hE_bdd : ∀ x, ∃ m, ∀ v, E x v → m ≤ v := by
      intro x
      refine ⟨f s0 - L * mX.dist x s0.1, ?_⟩
      rintro v ⟨a, rfl⟩
      have hlip := hf s0 a
      have hle : f s0 - f a ≤ L * mX.dist s0.1 a.1 :=
        Real.le_trans (Real.le_abs_self (f s0 - f a)) hlip
      have htri : mX.dist s0.1 a.1 ≤ mX.dist s0.1 x + mX.dist x a.1 :=
        mX.dist_triangle s0.1 x a.1
      rw [mX.dist_comm s0.1 x] at htri
      have hLtri : L * mX.dist s0.1 a.1 ≤ L * mX.dist x s0.1 + L * mX.dist x a.1 := by
        have h1 := Real.mul_le_mul_nonneg hL (mX.dist_nonneg s0.1 a.1) (Real.le_refl L) htri
        rwa [Real.left_distrib_nonneg hL (mX.dist_nonneg x s0.1) (mX.dist_nonneg x a.1)] at h1
      have h2 := Real.le_trans hle hLtri
      -- f s0 - f a <= L*d(x, s0) + L*d(x, a) => f s0 - L*d(x, s0) <= f a + L*d(x, a)
      have h3 := Real.add_le_add h2 (Real.le_refl (f a + -(L * mX.dist x s0.1)))
      have hL_eq : (f s0 - f a) + (f a + -(L * mX.dist x s0.1)) = f s0 - L * mX.dist x s0.1 := by
        rw [Real.sub_def, Real.sub_def, Real.add_assoc, ← Real.add_assoc (-f a) (f a),
            Real.neg_add_cancel, Real.zero_add]
      have hR_eq : (L * mX.dist x s0.1 + L * mX.dist x a.1) + (f a + -(L * mX.dist x s0.1)) =
          f a + L * mX.dist x a.1 := by
        rw [Real.add_comm (f a) (-(L * mX.dist x s0.1)),
            Real.add_comm (L * mX.dist x s0.1) (L * mX.dist x a.1),
            Real.add_assoc, ← Real.add_assoc (L * mX.dist x s0.1),
            Real.add_neg_cancel, Real.zero_add, Real.add_comm]
      rw [hL_eq, hR_eq] at h3
      exact h3
    let F : X → Real := fun x => Real.sInf (E x) (hE_ne x) (hE_bdd x)
    refine ⟨F, ?_, ?_⟩
    · intro a
      apply Real.le_antisymm
      · have h1 : F a.1 ≤ f a + L * mX.dist a.1 a.1 := Real.sInf_le ⟨a, rfl⟩
        rw [mX.dist_self, Real.mul_zero_nonneg hL, Real.add_zero] at h1
        exact h1
      · apply Real.le_sInf
        rintro v ⟨b, rfl⟩
        have hlip := hf a b
        have hle : f a - f b ≤ L * mX.dist a.1 b.1 :=
          Real.le_trans (Real.le_abs_self (f a - f b)) hlip
        have h1 := Real.add_le_add hle (Real.le_refl (f b))
        rw [Real.sub_def, Real.add_assoc, Real.neg_add_cancel, Real.add_zero, Real.add_comm] at h1
        exact h1
    · intro x y
      have hdir : ∀ u v : X, F u - F v ≤ L * mX.dist u v := by
        intro u v
        have h1 : F u ≤ F v + L * mX.dist u v := by
          have h2 : F u - L * mX.dist u v ≤ F v := by
            apply Real.le_sInf
            rintro w ⟨a, rfl⟩
            have h3 : F u ≤ f a + L * mX.dist u a.1 := Real.sInf_le ⟨a, rfl⟩
            have htri := mX.dist_triangle u v a.1
            have hLtri : L * mX.dist u a.1 ≤ L * mX.dist u v + L * mX.dist v a.1 := by
              have := Real.mul_le_mul_nonneg hL (mX.dist_nonneg u a.1) (Real.le_refl L) htri
              rwa [Real.left_distrib_nonneg hL (mX.dist_nonneg u v) (mX.dist_nonneg v a.1)] at this
            have h4 : F u ≤ f a + (L * mX.dist u v + L * mX.dist v a.1) :=
              Real.le_trans h3 (Real.add_le_add (Real.le_refl (f a)) hLtri)
            have h5 := Real.add_le_add h4 (Real.le_refl (-(L * mX.dist u v)))
            have hR : (f a + (L * mX.dist u v + L * mX.dist v a.1)) + -(L * mX.dist u v) =
                f a + L * mX.dist v a.1 := by
              rw [Real.add_assoc, Real.add_comm (L * mX.dist u v) (L * mX.dist v a.1),
                  Real.add_assoc, Real.add_neg_cancel, Real.add_zero]
            rw [hR] at h5
            exact h5
          have h3 := Real.add_le_add h2 (Real.le_refl (L * mX.dist u v))
          rw [Real.sub_def, Real.add_assoc, Real.neg_add_cancel, Real.add_zero] at h3
          exact h3
        have h2 := Real.add_le_add h1 (Real.le_refl (-F v))
        rw [Real.add_comm (F v) (L * mX.dist u v), Real.add_assoc, Real.add_neg_cancel, Real.add_zero] at h2
        exact h2
      rw [Real.abs_le_iff]
      refine ⟨?_, hdir x y⟩
      have h1 := hdir y x
      rw [mX.dist_comm y x] at h1
      have h2 := Real.neg_le_neg h1
      rwa [Real.neg_sub] at h2
  · refine ⟨fun _ => 0, ?_, ?_⟩
    · intro a; exact False.elim (hne ⟨a.1, a.2⟩)
    · intro x y
      rw [Real.sub_self, Real.abs_of_nonneg (Real.le_refl 0)]
      exact Real.mul_nonneg hL (mX.dist_nonneg x y)

/-! ## Section 4: The Counterexample Metric Spaces (X, d) and (Y, rho) -/

/-- Target metric space Y = (Real, sqrt |u - v|). -/
noncomputable def metricY : MetricSpace Real where
  dist u v := Real.sqrt (Real.abs (u - v))
  dist_nonneg u v := Real.sqrt_nonneg _
  dist_self u := by rw [Real.sub_self, Real.abs_of_nonneg (Real.le_refl 0), Real.sqrt_zero]
  eq_of_dist_eq_zero {u v} h := by
    have h1 : Real.abs (u - v) = 0 := (Real.sqrt_eq_zero (Real.abs_nonneg _)).mp h
    have h2 : u - v = 0 := Real.abs_eq_zero.mp h1
    have h3 : (u - v) + v = 0 + v := congrArg (fun z => z + v) h2
    rw [Real.sub_def, Real.add_assoc, Real.neg_add_cancel, Real.add_zero, Real.zero_add] at h3
    exact h3
  dist_comm u v := by rw [Real.abs_sub_comm]
  dist_triangle u v w := by
    have h1 := Real.sqrt_mono (Real.abs_sub_le u v w)
    exact Real.le_trans h1 (Real.sqrt_add_le (Real.abs_nonneg _) (Real.abs_nonneg _))

/-- Parameters of the domain space X = ⨆_{n : Nat} {0, ..., mSeq n}. -/
def mExp (n : Nat) : Nat := 4 * (n + 2) * (n + 1)
def mSeq (n : Nat) : Nat := 2 ^ (mExp n)

theorem mSeq_pos (n : Nat) : 0 < mSeq n := by
  unfold mSeq; exact Nat.pow_pos (by omega)

theorem mSeq_ge_one (n : Nat) : 1 ≤ mSeq n := mSeq_pos n

theorem mSeq_mono {n k : Nat} (h : n ≤ k) : mSeq n ≤ mSeq k := by
  unfold mSeq mExp
  have hexp : 4 * (n + 2) * (n + 1) ≤ 4 * (k + 2) * (k + 1) := by
    have h1 : 4 * (n + 2) ≤ 4 * (k + 2) := by omega
    exact Nat.mul_le_mul h1 (by omega)
  exact Nat.pow_le_pow_right (by omega) hexp

def gammaRat (n : Nat) : Rat := ((n + 3 : Nat) : Rat) / ((2 * (n + 2) : Nat) : Rat)
def gamma (n : Nat) : Real := Real.ofRat (gammaRat n)

theorem gamma_pos (n : Nat) : 0 < gamma n := by
  unfold gamma gammaRat
  rw [Real.zero_def, Real.ofRat_lt_iff]
  have h1 : (0 : Rat) < ((n + 3 : Nat) : Rat) := Real.rat_natCast_pos (by omega)
  have h2 : (0 : Rat) < ((2 * (n + 2) : Nat) : Rat) := Real.rat_natCast_pos (by omega)
  have hinv := Rat.inv_pos.mpr h2
  have hdiv : ((n + 3 : Nat) : Rat) / ((2 * (n + 2) : Nat) : Rat) =
      ((n + 3 : Nat) : Rat) * ((2 * (n + 2) : Nat) : Rat)⁻¹ := by grind
  rw [hdiv]; exact Rat.mul_pos h1 hinv

theorem gamma_lt_one (n : Nat) : gamma n < 1 := by
  unfold gamma gammaRat
  rw [Real.one_def, Real.ofRat_lt_iff]
  have h1 : (1 : Rat) = ((1 : Nat) : Rat) / ((1 : Nat) : Rat) := by grind
  rw [h1, Real.rat_div_nat_lt_iff (by omega) (by omega)]
  omega

theorem gamma_le_one (n : Nat) : gamma n ≤ 1 := Real.le_of_lt (gamma_lt_one n)

/-- Points of X: disjoint union of finite paths {0, ..., mSeq n}. -/
abbrev XSpace : Type := Sigma (fun n : Nat => Fin (mSeq n + 1))

def natAbsDiff (a b : Nat) : Nat := if a ≤ b then b - a else a - b

theorem natAbsDiff_self (a : Nat) : natAbsDiff a a = 0 := by
  unfold natAbsDiff; simp

theorem natAbsDiff_comm (a b : Nat) : natAbsDiff a b = natAbsDiff b a := by
  unfold natAbsDiff; split <;> split <;> omega

theorem natAbsDiff_eq_zero {a b : Nat} (h : natAbsDiff a b = 0) : a = b := by
  unfold natAbsDiff at h; split at h <;> omega

theorem natAbsDiff_triangle (a b c : Nat) :
    natAbsDiff a c ≤ natAbsDiff a b + natAbsDiff b c := by
  unfold natAbsDiff; split <;> split <;> split <;> omega

theorem natAbsDiff_le {a b M : Nat} (ha : a ≤ M) (hb : b ≤ M) : natAbsDiff a b ≤ M := by
  unfold natAbsDiff; split <;> omega

theorem ofNat_le_ofNat {a b : Nat} (h : a ≤ b) : Real.ofNat a ≤ Real.ofNat b := by
  rw [Real.ofNat_def, Real.ofNat_def, Real.ofRat_le_iff, Rat.le_iff]
  change (a : Int) * 1 ≤ (b : Int) * 1
  omega

theorem ofNat_add (a b : Nat) : Real.ofNat (a + b) = Real.ofNat a + Real.ofNat b := by
  rw [Real.ofNat_def, Real.ofNat_def, Real.ofNat_def, Real.add_ofRat, Rat.natCast_add]

theorem ofNat_pow (a k : Nat) : Real.ofNat (a ^ k) = Real.pow (Real.ofNat a) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.pow_succ, Real.pow_succ, ← ih, Real.ofNat_def, Real.ofNat_def, Real.ofNat_def,
        Real.mul_ofRat_nonneg Rat.natCast_nonneg Rat.natCast_nonneg, Rat.natCast_mul]

theorem one_le_ofNat {a : Nat} (ha : 1 ≤ a) : (1 : Real) ≤ Real.ofNat a := by
  change Real.ofNat 1 ≤ Real.ofNat a
  exact ofNat_le_ofNat ha

/-- Metric on XSpace: |i - j|^{gamma n} within component n, and mSeq (max n k) between components. -/
noncomputable def distX (x y : XSpace) : Real :=
  if x.1 = y.1 then
    Real.rpow (Real.ofNat (natAbsDiff x.2.val y.2.val)) (gamma x.1)
  else
    Real.ofNat (mSeq (max x.1 y.1))

theorem distX_eq {x y : XSpace} (h : x.1 = y.1) :
    distX x y = Real.rpow (Real.ofNat (natAbsDiff x.2.val y.2.val)) (gamma x.1) := by
  unfold distX; simp [h]

theorem distX_ne {x y : XSpace} (h : x.1 ≠ y.1) :
    distX x y = Real.ofNat (mSeq (max x.1 y.1)) := by
  unfold distX; simp [h]

theorem distX_nonneg (x y : XSpace) : 0 ≤ distX x y := by
  unfold distX; split
  · exact Real.rpow_nonneg _ _
  · exact Real.ofNat_nonneg _

theorem distX_comm (x y : XSpace) : distX x y = distX y x := by
  by_cases h : x.1 = y.1
  · rw [distX_eq h, distX_eq h.symm, natAbsDiff_comm, congrArg gamma h]
  · rw [distX_ne h, distX_ne (Ne.symm h), Nat.max_comm]

theorem rpow_nat_le_self {a : Nat} {α : Real} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    Real.rpow (Real.ofNat a) α ≤ Real.ofNat a := by
  by_cases ha0 : a = 0
  · subst ha0; change Real.rpow 0 α ≤ 0; rw [Real.rpow_zero]; exact Real.le_refl 0
  · have ha1 : (1 : Real) ≤ Real.ofNat a := one_le_ofNat (by omega)
    have h1 := Real.rpow_mono_exp_ge_one ha1 hα0 hα1
    rwa [Real.rpow_one_exp (Real.le_trans Real.zero_le_one ha1)] at h1

theorem rpow_nat_mono {a b : Nat} (h : a ≤ b) {α : Real} (hα : 0 < α) :
    Real.rpow (Real.ofNat a) α ≤ Real.rpow (Real.ofNat b) α := by
  by_cases ha0 : a = 0
  · subst ha0; change Real.rpow 0 α ≤ _; rw [Real.rpow_zero]; exact Real.rpow_nonneg _ _
  · exact Real.rpow_mono_base_ge_one (one_le_ofNat (by omega)) (ofNat_le_ofNat h) hα

noncomputable def metricX : MetricSpace XSpace where
  dist := distX
  dist_nonneg := distX_nonneg
  dist_self x := by
    rw [distX_eq rfl, natAbsDiff_self]; exact Real.rpow_zero _
  eq_of_dist_eq_zero {x y} h := by
    by_cases hnk : x.1 = y.1
    · rw [distX_eq hnk] at h
      have hdiff0 : natAbsDiff x.2.val y.2.val = 0 := by
        exact Classical.byContradiction fun hne => by
          have hpos : (0 : Real) < Real.ofNat (natAbsDiff x.2.val y.2.val) :=
            Real.lt_of_lt_of_le Real.zero_lt_one (one_le_ofNat (Nat.pos_of_ne_zero hne))
          have hrpos := Real.rpow_pos hpos (gamma_pos x.1)
          rw [h] at hrpos; exact Real.lt_irrefl 0 hrpos
      have hval : x.2.val = y.2.val := natAbsDiff_eq_zero hdiff0
      cases x; cases y; dsimp at hnk hval; subst hnk; congr; exact Fin.ext hval
    · rw [distX_ne hnk] at h
      exfalso
      have hpos : (0 : Real) < Real.ofNat (mSeq (max x.1 y.1)) :=
        Real.lt_of_lt_of_le Real.zero_lt_one (one_le_ofNat (mSeq_ge_one _))
      rw [h] at hpos; exact Real.lt_irrefl 0 hpos
  dist_comm := distX_comm
  dist_triangle x y z := by
    by_cases hxy : x.1 = y.1
    · by_cases hyz : y.1 = z.1
      · have hxz : x.1 = z.1 := hxy.trans hyz
        rw [distX_eq hxz, distX_eq hxy, distX_eq hyz, congrArg gamma hxy.symm]
        have h1 : Real.rpow (Real.ofNat (natAbsDiff x.2.val z.2.val)) (gamma x.1) ≤
            Real.rpow (Real.ofNat (natAbsDiff x.2.val y.2.val + natAbsDiff y.2.val z.2.val)) (gamma x.1) :=
          rpow_nat_mono (natAbsDiff_triangle x.2.val y.2.val z.2.val) (gamma_pos x.1)
        rw [ofNat_add] at h1
        have h2 := Real.rpow_subadd (Real.ofNat_nonneg (natAbsDiff x.2.val y.2.val))
          (Real.ofNat_nonneg (natAbsDiff y.2.val z.2.val))
          (gamma_pos x.1) (gamma_le_one x.1)
        exact Real.le_trans h1 h2
      · have hxz : x.1 ≠ z.1 := fun heq => hyz (hxy.symm.trans heq)
        rw [distX_ne hxz, distX_eq hxy, distX_ne hyz,
            congrArg (fun k => Real.ofNat (mSeq (max k z.1))) hxy]
        have := Real.add_le_add (Real.rpow_nonneg (Real.ofNat (natAbsDiff x.2.val y.2.val)) (gamma x.1))
          (Real.le_refl (Real.ofNat (mSeq (max y.1 z.1))))
        rwa [Real.zero_add] at this
    · by_cases hyz : y.1 = z.1
      · have hxz : x.1 ≠ z.1 := fun heq => hxy (heq.trans hyz.symm)
        rw [distX_ne hxz, distX_ne hxy, distX_eq hyz,
            congrArg (fun k => Real.ofNat (mSeq (max x.1 k))) hyz]
        have := Real.add_le_add (Real.le_refl (Real.ofNat (mSeq (max x.1 z.1))))
          (Real.rpow_nonneg (Real.ofNat (natAbsDiff y.2.val z.2.val)) (gamma y.1))
        rwa [Real.add_zero] at this
      · by_cases hxz : x.1 = z.1
        · rw [distX_eq hxz, distX_ne hxy, distX_ne hyz]
          have hle_m : natAbsDiff x.2.val z.2.val ≤ mSeq x.1 := by
            have hx : x.2.val ≤ mSeq x.1 := Nat.le_of_lt_succ x.2.isLt
            have hz : z.2.val ≤ mSeq x.1 := by rw [hxz]; exact Nat.le_of_lt_succ z.2.isLt
            exact natAbsDiff_le hx hz
          have h1 : Real.rpow (Real.ofNat (natAbsDiff x.2.val z.2.val)) (gamma x.1) ≤
              Real.ofNat (natAbsDiff x.2.val z.2.val) :=
            rpow_nat_le_self (gamma_pos x.1) (gamma_le_one x.1)
          have h2 : Real.ofNat (natAbsDiff x.2.val z.2.val) ≤ Real.ofNat (mSeq (max x.1 y.1)) :=
            ofNat_le_ofNat (Nat.le_trans hle_m (mSeq_mono (Nat.le_max_left x.1 y.1)))
          have h3 := Real.add_le_add (Real.le_trans h1 h2) (Real.ofNat_nonneg (mSeq (max y.1 z.1)))
          rwa [Real.add_zero] at h3
        · rw [distX_ne hxz, distX_ne hxy, distX_ne hyz]
          by_cases hcmp : x.1 ≤ z.1
          · have hmax : max x.1 z.1 ≤ max y.1 z.1 := by omega
            have h1 := ofNat_le_ofNat (mSeq_mono hmax)
            have h2 := Real.add_le_add (Real.ofNat_nonneg (mSeq (max x.1 y.1))) h1
            rwa [Real.zero_add] at h2
          · have hmax : max x.1 z.1 ≤ max x.1 y.1 := by omega
            have h1 := ofNat_le_ofNat (mSeq_mono hmax)
            have h2 := Real.add_le_add h1 (Real.ofNat_nonneg (mSeq (max y.1 z.1)))
            rwa [Real.add_zero] at h2

/-! ## Section 5: Upper Bound — Every α ∈ (0, 1) Belongs to B(X, Y) -/

/-- Auxiliary metric d̃_α on XSpace used to apply McShane extension. -/
noncomputable def auxDist (α : Real) (x y : XSpace) : Real :=
  if x.1 = y.1 then
    @ite Real ((α + α) * gamma x.1 ≤ 1) (Classical.propDecidable _)
      (Real.rpow (Real.ofNat (natAbsDiff x.2.val y.2.val)) ((α + α) * gamma x.1))
      (Real.ofNat (natAbsDiff x.2.val y.2.val))
  else
    Real.rpow (Real.ofNat (mSeq (max x.1 y.1))) (α + α)

theorem auxDist_eq {α : Real} {x y : XSpace} (h : x.1 = y.1) :
    auxDist α x y =
      @ite Real ((α + α) * gamma x.1 ≤ 1) (Classical.propDecidable _)
        (Real.rpow (Real.ofNat (natAbsDiff x.2.val y.2.val)) ((α + α) * gamma x.1))
        (Real.ofNat (natAbsDiff x.2.val y.2.val)) := by
  unfold auxDist; simp [h]

theorem auxDist_ne {α : Real} {x y : XSpace} (h : x.1 ≠ y.1) :
    auxDist α x y = Real.rpow (Real.ofNat (mSeq (max x.1 y.1))) (α + α) := by
  unfold auxDist; simp [h]

noncomputable def auxMetric (α : Real) (hα0 : 0 < α) : MetricSpace XSpace where
  dist := auxDist α
  dist_nonneg x y := by
    unfold auxDist; split
    · split
      · exact Real.rpow_nonneg _ _
      · exact Real.ofNat_nonneg _
    · exact Real.rpow_nonneg _ _
  dist_self x := by
    rw [auxDist_eq rfl, natAbsDiff_self]; split
    · exact Real.rpow_zero _
    · rfl
  eq_of_dist_eq_zero {x y} h := by
    have hα2 : 0 < α + α := by
      have := Real.add_lt_add_left α hα0; rw [Real.add_zero] at this; exact Real.lt_trans hα0 this
    by_cases hnk : x.1 = y.1
    · rw [auxDist_eq hnk] at h
      have hdiff0 : natAbsDiff x.2.val y.2.val = 0 := by
        exact Classical.byContradiction fun hne => by
          have hpos : (0 : Real) < Real.ofNat (natAbsDiff x.2.val y.2.val) :=
            Real.lt_of_lt_of_le Real.zero_lt_one (one_le_ofNat (Nat.pos_of_ne_zero hne))
          split at h
          · have hrpos := Real.rpow_pos hpos (Real.mul_pos hα2 (gamma_pos x.1))
            rw [h] at hrpos; exact Real.lt_irrefl 0 hrpos
          · rw [h] at hpos; exact Real.lt_irrefl 0 hpos
      have hval : x.2.val = y.2.val := natAbsDiff_eq_zero hdiff0
      cases x; cases y; dsimp at hnk hval; subst hnk; congr; exact Fin.ext hval
    · rw [auxDist_ne hnk] at h
      exfalso
      have hpos : (0 : Real) < Real.ofNat (mSeq (max x.1 y.1)) :=
        Real.lt_of_lt_of_le Real.zero_lt_one (one_le_ofNat (mSeq_ge_one _))
      have hrpos := Real.rpow_pos hpos hα2
      rw [h] at hrpos; exact Real.lt_irrefl 0 hrpos
  dist_comm x y := by
    by_cases h : x.1 = y.1
    · rw [auxDist_eq h, auxDist_eq h.symm, natAbsDiff_comm, congrArg gamma h]
    · rw [auxDist_ne h, auxDist_ne (Ne.symm h), Nat.max_comm]
  dist_triangle x y z := by
    have hα2 : 0 < α + α := by
      have := Real.add_lt_add_left α hα0; rw [Real.add_zero] at this; exact Real.lt_trans hα0 this
    by_cases hxy : x.1 = y.1
    · by_cases hyz : y.1 = z.1
      · have hxz : x.1 = z.1 := hxy.trans hyz
        rw [auxDist_eq hxz, auxDist_eq hxy, auxDist_eq hyz, congrArg gamma hxy.symm]
        split
        · rename_i hle1
          have h1 := rpow_nat_mono (natAbsDiff_triangle x.2.val y.2.val z.2.val)
            (Real.mul_pos hα2 (gamma_pos x.1))
          rw [ofNat_add] at h1
          have h2 := Real.rpow_subadd (Real.ofNat_nonneg (natAbsDiff x.2.val y.2.val))
            (Real.ofNat_nonneg (natAbsDiff y.2.val z.2.val))
            (Real.mul_pos hα2 (gamma_pos x.1)) hle1
          exact Real.le_trans h1 h2
        · have h1 := ofNat_le_ofNat (natAbsDiff_triangle x.2.val y.2.val z.2.val)
          rwa [ofNat_add] at h1
      · have hxz : x.1 ≠ z.1 := fun heq => hyz (hxy.symm.trans heq)
        rw [auxDist_ne hxz, auxDist_eq hxy, auxDist_ne hyz,
            congrArg (fun k => Real.rpow (Real.ofNat (mSeq (max k z.1))) (α + α)) hxy]
        have hnn : 0 ≤ @ite Real ((α + α) * gamma x.1 ≤ 1) (Classical.propDecidable _)
            (Real.rpow (Real.ofNat (natAbsDiff x.2.val y.2.val)) ((α + α) * gamma x.1))
            (Real.ofNat (natAbsDiff x.2.val y.2.val)) := by
          split
          · exact Real.rpow_nonneg _ _
          · exact Real.ofNat_nonneg _
        have := Real.add_le_add hnn (Real.le_refl (Real.rpow (Real.ofNat (mSeq (max y.1 z.1))) (α + α)))
        rwa [Real.zero_add] at this
    · by_cases hyz : y.1 = z.1
      · have hxz : x.1 ≠ z.1 := fun heq => hxy (heq.trans hyz.symm)
        rw [auxDist_ne hxz, auxDist_ne hxy, auxDist_eq hyz,
            congrArg (fun k => Real.rpow (Real.ofNat (mSeq (max x.1 k))) (α + α)) hyz]
        have hnn : 0 ≤ @ite Real ((α + α) * gamma y.1 ≤ 1) (Classical.propDecidable _)
            (Real.rpow (Real.ofNat (natAbsDiff y.2.val z.2.val)) ((α + α) * gamma y.1))
            (Real.ofNat (natAbsDiff y.2.val z.2.val)) := by
          split
          · exact Real.rpow_nonneg _ _
          · exact Real.ofNat_nonneg _
        have := Real.add_le_add (Real.le_refl (Real.rpow (Real.ofNat (mSeq (max x.1 z.1))) (α + α))) hnn
        rwa [Real.add_zero] at this
      · by_cases hxz : x.1 = z.1
        · rw [auxDist_eq hxz, auxDist_ne hxy, auxDist_ne hyz]
          have hle_m : natAbsDiff x.2.val z.2.val ≤ mSeq x.1 := by
            have hx : x.2.val ≤ mSeq x.1 := Nat.le_of_lt_succ x.2.isLt
            have hz : z.2.val ≤ mSeq x.1 := by rw [hxz]; exact Nat.le_of_lt_succ z.2.isLt
            exact natAbsDiff_le hx hz
          have h1 : @ite Real ((α + α) * gamma x.1 ≤ 1) (Classical.propDecidable _)
              (Real.rpow (Real.ofNat (natAbsDiff x.2.val z.2.val)) ((α + α) * gamma x.1))
              (Real.ofNat (natAbsDiff x.2.val z.2.val)) ≤
              Real.rpow (Real.ofNat (mSeq (max x.1 y.1))) (α + α) := by
            split
            · have ha := rpow_nat_mono hle_m (Real.mul_pos hα2 (gamma_pos x.1))
              have hb : Real.rpow (Real.ofNat (mSeq x.1)) ((α + α) * gamma x.1) ≤
                  Real.rpow (Real.ofNat (mSeq x.1)) (α + α) := by
                apply Real.rpow_mono_exp_ge_one (one_le_ofNat (mSeq_ge_one x.1))
                  (Real.mul_pos hα2 (gamma_pos x.1))
                have := Real.mul_le_mul_nonneg (Real.le_of_lt hα2) (Real.le_of_lt (gamma_pos x.1))
                  (Real.le_refl (α + α)) (gamma_le_one x.1)
                rwa [Real.mul_one_nonneg (Real.le_of_lt hα2)] at this
              have hc := rpow_nat_mono (mSeq_mono (Nat.le_max_left x.1 y.1)) hα2
              exact Real.le_trans ha (Real.le_trans hb hc)
            · rename_i hgt1
              have h1_le_2a : 1 ≤ α + α := by
                exact Classical.byContradiction fun hnot => by
                  have hlt : α + α < 1 := Real.not_le_iff_lt.mp hnot
                  have hprod := Real.mul_le_mul_nonneg (Real.le_of_lt hα2) (Real.le_of_lt (gamma_pos x.1))
                    (Real.le_of_lt hlt) (gamma_le_one x.1)
                  rw [Real.mul_one_nonneg Real.zero_le_one] at hprod
                  exact hgt1 hprod
              have ha := ofNat_le_ofNat (Nat.le_trans hle_m (mSeq_mono (Nat.le_max_left x.1 y.1)))
              have hb : Real.ofNat (mSeq (max x.1 y.1)) ≤
                  Real.rpow (Real.ofNat (mSeq (max x.1 y.1))) (α + α) := by
                have h := Real.rpow_mono_exp_ge_one (one_le_ofNat (mSeq_ge_one (max x.1 y.1)))
                  Real.zero_lt_one h1_le_2a
                rwa [Real.rpow_one_exp (Real.ofNat_nonneg _)] at h
              exact Real.le_trans ha hb
          have h2 := Real.add_le_add h1 (Real.rpow_nonneg (Real.ofNat (mSeq (max y.1 z.1))) (α + α))
          rwa [Real.add_zero] at h2
        · rw [auxDist_ne hxz, auxDist_ne hxy, auxDist_ne hyz]
          by_cases hcmp : x.1 ≤ z.1
          · have hmax : max x.1 z.1 ≤ max y.1 z.1 := by omega
            have h1 := rpow_nat_mono (mSeq_mono hmax) hα2
            have h2 := Real.add_le_add (Real.rpow_nonneg (Real.ofNat (mSeq (max x.1 y.1))) (α + α)) h1
            rwa [Real.zero_add] at h2
          · have hmax : max x.1 z.1 ≤ max x.1 y.1 := by omega
            have h1 := rpow_nat_mono (mSeq_mono hmax) hα2
            have h2 := Real.add_le_add h1 (Real.rpow_nonneg (Real.ofNat (mSeq (max y.1 z.1))) (α + α))
            rwa [Real.add_zero] at h2

theorem upper_bound_all_lt_one {α : Real} (hα0 : 0 < α) (hα1 : α < 1) :
    B_union metricX metricY α := by
  have hα2 : 0 < α + α := by
    have := Real.add_lt_add_left α hα0; rw [Real.add_zero] at this; exact Real.lt_trans hα0 this
  -- Find N such that for all n >= N, (α + α) * gamma n <= 1
  have h1ma : 0 < 1 - α := Real.sub_pos.mpr hα1
  rcases Real.archimedean (α * Real.invPos (1 - α) h1ma) with ⟨N, hN⟩
  have hcutoff : ∀ n : Nat, N ≤ n → (α + α) * gamma n ≤ 1 := by
    intro n hn
    -- Equivalent to α * (n + 3) <= n + 2, i.e., α <= (n + 2) * (1 - α)
    have hN_le : Real.ofNat N ≤ Real.ofNat (n + 2) := ofNat_le_ofNat (by omega)
    have h1 : α * Real.invPos (1 - α) h1ma < Real.ofNat (n + 2) := Real.lt_of_lt_of_le hN hN_le
    have h2 := Real.mul_lt_mul_of_pos_right h1ma
      (Real.mul_nonneg (Real.le_of_lt hα0) (Real.le_of_lt (Real.invPos_pos (1 - α) h1ma))) h1
    rw [Real.mul_assoc_nonneg (Real.le_of_lt hα0) (Real.le_of_lt (Real.invPos_pos (1 - α) h1ma)) (Real.le_of_lt h1ma),
        Real.invPos_mul_cancel (1 - α) h1ma, Real.mul_one_nonneg (Real.le_of_lt hα0)] at h2
    -- α < (n + 2) * (1 - α), so α + (n + 2) * α < n + 2, i.e., α * (n + 3) < n + 2
    have h3 : Real.ofNat (n + 2) * (1 - α) + Real.ofNat (n + 2) * α = Real.ofNat (n + 2) := by
      rw [← Real.left_distrib_nonneg (Real.ofNat_nonneg (n + 2)) (Real.le_of_lt h1ma) (Real.le_of_lt hα0)]
      have h1a : (1 - α) + α = 1 := by
        rw [Real.sub_def, Real.add_assoc, Real.neg_add_cancel, Real.add_zero]
      rw [h1a, Real.mul_one_nonneg (Real.ofNat_nonneg (n + 2))]
    have h4 : α + Real.ofNat (n + 2) * α ≤ Real.ofNat (n + 2) := by
      have := Real.add_le_add (Real.le_of_lt h2) (Real.le_refl (Real.ofNat (n + 2) * α))
      rwa [h3] at this
    have h5 : Real.ofNat (n + 3) * α = α + Real.ofNat (n + 2) * α := by
      have hn3 : Real.ofNat (n + 3) = Real.ofNat (n + 2) + 1 := by
        change Real.ofNat ((n + 2) + 1) = Real.ofNat (n + 2) + Real.ofNat 1
        exact ofNat_add (n + 2) 1
      rw [hn3, Real.right_distrib_nonneg (Real.ofNat_nonneg (n + 2)) Real.zero_le_one (Real.le_of_lt hα0),
          Real.one_mul_nonneg (Real.le_of_lt hα0), Real.add_comm]
    rw [← h5] at h4
    -- Now (α + α) * gamma n = (2 * α) * ((n+3) / (2*(n+2))) = (α * (n+3)) / (n+2) <= 1!
    have h2n2_pos : (0 : Real) < Real.ofNat (2 * (n + 2)) :=
      Real.lt_of_lt_of_le Real.zero_lt_one (one_le_ofNat (by omega))
    have hprod_eq : ((α + α) * gamma n) * Real.ofNat (2 * (n + 2)) =
        Real.ofNat (n + 3) * α + Real.ofNat (n + 3) * α := by
      rw [Real.mul_assoc_nonneg (Real.le_of_lt hα2) (Real.le_of_lt (gamma_pos n)) (Real.ofNat_nonneg _)]
      have hgn : gamma n * Real.ofNat (2 * (n + 2)) = Real.ofNat (n + 3) := by
        unfold gamma gammaRat
        rw [Real.ofNat_def, Real.mul_ofRat_nonneg (by
          have h1 := Real.rat_natCast_pos (k := n + 3) (by omega)
          have h2 := Real.rat_natCast_pos (k := 2 * (n + 2)) (by omega)
          have hinv := Rat.inv_pos.mpr h2
          have hd : ((n + 3 : Nat) : Rat) / ((2 * (n + 2) : Nat) : Rat) =
              ((n + 3 : Nat) : Rat) * ((2 * (n + 2) : Nat) : Rat)⁻¹ := by grind
          rw [hd]; exact Rat.mul_nonneg (by grind) (by grind)) Rat.natCast_nonneg]
        congr 1
        have hne : ((2 * (n + 2) : Nat) : Rat) ≠ 0 := Real.rat_natCast_ne_zero (by omega)
        grind
      rw [hgn, Real.right_distrib_nonneg (Real.le_of_lt hα0) (Real.le_of_lt hα0) (Real.ofNat_nonneg _),
          Real.mul_comm_nonneg (Real.le_of_lt hα0) (Real.ofNat_nonneg _)]
    have hprod_le : ((α + α) * gamma n) * Real.ofNat (2 * (n + 2)) ≤ Real.ofNat (2 * (n + 2)) := by
      rw [hprod_eq]
      have h2eq : Real.ofNat (2 * (n + 2)) = Real.ofNat (n + 2) + Real.ofNat (n + 2) := by
        rw [← ofNat_add]; congr 1; omega
      rw [h2eq]
      exact Real.add_le_add h4 h4
    -- Cancel Real.ofNat (2 * (n + 2)) > 0
    have hmul_inv := Real.mul_le_mul_nonneg
      (Real.mul_nonneg (Real.mul_nonneg (Real.le_of_lt hα2) (Real.le_of_lt (gamma_pos n))) (Real.ofNat_nonneg _))
      (Real.le_of_lt (Real.invPos_pos _ h2n2_pos)) hprod_le (Real.le_refl _)
    rw [Real.mul_assoc_nonneg (Real.mul_nonneg (Real.le_of_lt hα2) (Real.le_of_lt (gamma_pos n)))
          (Real.ofNat_nonneg _) (Real.le_of_lt (Real.invPos_pos _ h2n2_pos)),
        Real.mul_invPos_cancel _ h2n2_pos,
        Real.mul_one_nonneg (Real.mul_nonneg (Real.le_of_lt hα2) (Real.le_of_lt (gamma_pos n)))] at hmul_inv
    exact hmul_inv
  -- Two-sided comparison: auxDist α x y <= (distX x y)^{2α} <= mSeq N * auxDist α x y
  have hcomp_le : ∀ x y : XSpace, auxDist α x y ≤ Real.rpow (distX x y) (α + α) := by
    intro x y
    unfold auxDist distX
    split
    · split
      · by_cases h0 : natAbsDiff x.2.val y.2.val = 0
        · rw [h0]; change Real.rpow 0 _ ≤ Real.rpow (Real.rpow 0 _) _
          rw [Real.rpow_zero, Real.rpow_zero, Real.rpow_zero]; exact Real.le_refl 0
        · rw [Real.rpow_mul_exp_ge_one (one_le_ofNat (by omega)) hα2 (gamma_pos x.1)]
          exact Real.le_refl _
      · rename_i hgt1
        by_cases h0 : natAbsDiff x.2.val y.2.val = 0
        · rw [h0]; change (0 : Real) ≤ _; exact Real.rpow_nonneg _ _
        · rw [Real.rpow_mul_exp_ge_one (one_le_ofNat (Nat.pos_of_ne_zero h0)) hα2 (gamma_pos x.1)]
          have h1le : 1 ≤ (α + α) * gamma x.1 := Real.le_of_lt (Real.not_le_iff_lt.mp hgt1)
          have h := Real.rpow_mono_exp_ge_one (one_le_ofNat (Nat.pos_of_ne_zero h0)) Real.zero_lt_one h1le
          rwa [Real.rpow_one_exp (Real.ofNat_nonneg _)] at h
    · exact Real.le_refl _
  have hcomp_ge : ∀ x y : XSpace,
      Real.rpow (distX x y) (α + α) ≤ Real.ofNat (mSeq N) * auxDist α x y := by
    intro x y
    have hmN1 : (1 : Real) ≤ Real.ofNat (mSeq N) := one_le_ofNat (mSeq_ge_one N)
    unfold auxDist distX
    split
    · split
      · by_cases h0 : natAbsDiff x.2.val y.2.val = 0
        · rw [h0]
          have h00 : Real.rpow (Real.rpow (Real.ofNat 0) (gamma x.1)) (α + α) = 0 := by
            change Real.rpow (Real.rpow 0 (gamma x.1)) (α + α) = 0
            rw [Real.rpow_zero, Real.rpow_zero]
          rw [h00]
          exact Real.mul_nonneg (Real.ofNat_nonneg _) (Real.rpow_nonneg _ _)
        · rw [Real.rpow_mul_exp_ge_one (one_le_ofNat (Nat.pos_of_ne_zero h0)) hα2 (gamma_pos x.1)]
          have h1 := Real.mul_le_mul_nonneg Real.zero_le_one
            (Real.rpow_nonneg (Real.ofNat (natAbsDiff x.2.val y.2.val)) ((α + α) * gamma x.1))
            hmN1 (Real.le_refl _)
          rwa [Real.one_mul_nonneg (Real.rpow_nonneg _ _)] at h1
      · rename_i hnk hgt1
        have hxltN : x.1 < N := Classical.byContradiction fun hge => hgt1 (hcutoff x.1 (by omega))
        by_cases h0 : natAbsDiff x.2.val y.2.val = 0
        · rw [h0]
          have h00 : Real.rpow (Real.rpow (Real.ofNat 0) (gamma x.1)) (α + α) = 0 := by
            change Real.rpow (Real.rpow 0 (gamma x.1)) (α + α) = 0
            rw [Real.rpow_zero, Real.rpow_zero]
          rw [h00]
          exact Real.mul_nonneg (Real.ofNat_nonneg _) (Real.ofNat_nonneg _)
        · rw [Real.rpow_mul_exp_ge_one (one_le_ofNat (Nat.pos_of_ne_zero h0)) hα2 (gamma_pos x.1)]
          have hexp_le2 : (α + α) * gamma x.1 ≤ 1 + 1 := by
            have h1 : α + α ≤ 1 + 1 := Real.add_le_add (Real.le_of_lt hα1) (Real.le_of_lt hα1)
            have h2 := Real.mul_le_mul_nonneg (Real.le_of_lt hα2) (Real.le_of_lt (gamma_pos x.1))
              h1 (gamma_le_one x.1)
            rwa [Real.mul_one_nonneg (by have := Real.add_le_add Real.zero_le_one Real.zero_le_one; rwa [Real.add_zero] at this)] at h2
          have hle2 := Real.rpow_mono_exp_ge_one (one_le_ofNat (Nat.pos_of_ne_zero h0))
            (Real.mul_pos hα2 (gamma_pos x.1)) hexp_le2
          rw [Real.rpow_add_exp_ge_one (one_le_ofNat (Nat.pos_of_ne_zero h0)) Real.zero_lt_one Real.zero_lt_one,
              Real.rpow_one_exp (Real.ofNat_nonneg _)] at hle2
          have hdiff_le : natAbsDiff x.2.val y.2.val ≤ mSeq N := by
            have hx : x.2.val ≤ mSeq x.1 := Nat.le_of_lt_succ x.2.isLt
            have hy : y.2.val ≤ mSeq x.1 := by rw [hnk]; exact Nat.le_of_lt_succ y.2.isLt
            exact Nat.le_trans (natAbsDiff_le hx hy) (mSeq_mono (by omega))
          have h3 := Real.mul_le_mul_nonneg (Real.ofNat_nonneg _) (Real.ofNat_nonneg _)
            (ofNat_le_ofNat hdiff_le) (Real.le_refl (Real.ofNat (natAbsDiff x.2.val y.2.val)))
          exact Real.le_trans hle2 h3
    · have h1 := Real.mul_le_mul_nonneg Real.zero_le_one
        (Real.rpow_nonneg (Real.ofNat (mSeq (max x.1 y.1))) (α + α)) hmN1 (Real.le_refl _)
      rwa [Real.one_mul_nonneg (Real.rpow_nonneg _ _)] at h1
  -- Set C = sqrt (ofNat (mSeq N)) >= 1
  let C := Real.sqrt (Real.ofNat (mSeq N))
  have hC1 : 1 ≤ C := Real.nthRoot_ge_one (one_le_ofNat (mSeq_ge_one N)) 2 (by omega)
  refine ⟨C, hC1, hα0, Real.le_of_lt hα1, ?_⟩
  intro S K hK f hf
  let L := (K * K) * Real.ofNat (mSeq N)
  have hL : 0 ≤ L := Real.mul_nonneg (Real.mul_nonneg (Real.le_of_lt hK) (Real.le_of_lt hK))
    (Real.ofNat_nonneg _)
  have hlip : ∀ (a b : {x : XSpace // S x}),
      Real.abs (f a - f b) ≤ L * (auxMetric α hα0).dist a.1 b.1 := by
    intro a b
    have hfa := hf a b
    change Real.sqrt (Real.abs (f a - f b)) ≤ K * Real.rpow (distX a.1 b.1) α at hfa
    have hsq := (Real.sqrt_le_iff (Real.abs_nonneg _)
      (Real.mul_nonneg (Real.le_of_lt hK) (Real.rpow_nonneg _ _))).mp hfa
    have hsq_eq : (K * Real.rpow (distX a.1 b.1) α) * (K * Real.rpow (distX a.1 b.1) α) =
        (K * K) * Real.rpow (distX a.1 b.1) (α + α) := by
      have hK0 := Real.le_of_lt hK
      have hr0 := Real.rpow_nonneg (distX a.1 b.1) α
      rw [Real.mul_assoc_nonneg hK0 hr0 (Real.mul_nonneg hK0 hr0),
          ← Real.mul_assoc_nonneg hr0 hK0 hr0,
          Real.mul_comm_nonneg hr0 hK0,
          Real.mul_assoc_nonneg hK0 hr0 hr0,
          ← Real.mul_assoc_nonneg hK0 hK0 (Real.mul_nonneg hr0 hr0),
          Real.rpow_sq_eq (distX_nonneg a.1 b.1) hα0]
    rw [hsq_eq] at hsq
    have h1 := Real.mul_le_mul_nonneg (Real.mul_nonneg (Real.le_of_lt hK) (Real.le_of_lt hK))
      (Real.rpow_nonneg _ _) (Real.le_refl (K * K)) (hcomp_ge a.1 b.1)
    change Real.abs (f a - f b) ≤ L * auxDist α a.1 b.1
    have haux_nn : 0 ≤ auxDist α a.1 b.1 := (auxMetric α hα0).dist_nonneg a.1 b.1
    rw [← Real.mul_assoc_nonneg (Real.mul_nonneg (Real.le_of_lt hK) (Real.le_of_lt hK))
          (Real.ofNat_nonneg _) haux_nn] at h1
    exact Real.le_trans hsq h1
  rcases mcshane_extension (auxMetric α hα0) S L hL f hlip with ⟨F, hFext, hFlip⟩
  refine ⟨F, hFext, ?_⟩
  intro x y
  change Real.sqrt (Real.abs (F x - F y)) ≤ (C * K) * Real.rpow (distX x y) α
  rw [Real.sqrt_le_iff (Real.abs_nonneg _)
    (Real.mul_nonneg (Real.mul_nonneg (Real.sqrt_nonneg _) (Real.le_of_lt hK)) (Real.rpow_nonneg _ _))]
  have hFxy : Real.abs (F x - F y) ≤ L * auxDist α x y := hFlip x y
  have haux_nn : 0 ≤ auxDist α x y := (auxMetric α hα0).dist_nonneg x y
  have h1 := Real.le_trans hFxy
    (Real.mul_le_mul_nonneg hL haux_nn (Real.le_refl L) (hcomp_le x y))
  have hsq_eq : ((C * K) * Real.rpow (distX x y) α) * ((C * K) * Real.rpow (distX x y) α) =
      L * Real.rpow (distX x y) (α + α) := by
    have hC0 := Real.sqrt_nonneg (Real.ofNat (mSeq N))
    have hK0 := Real.le_of_lt hK
    have hCK0 := Real.mul_nonneg hC0 hK0
    have hr0 := Real.rpow_nonneg (distX x y) α
    rw [Real.mul_assoc_nonneg hCK0 hr0 (Real.mul_nonneg hCK0 hr0),
        ← Real.mul_assoc_nonneg hr0 hCK0 hr0,
        Real.mul_comm_nonneg hr0 hCK0,
        Real.mul_assoc_nonneg hCK0 hr0 hr0,
        ← Real.mul_assoc_nonneg hCK0 hCK0 (Real.mul_nonneg hr0 hr0),
        Real.rpow_sq_eq (distX_nonneg x y) hα0]
    congr 1
    rw [Real.mul_assoc_nonneg hC0 hK0 (Real.mul_nonneg hC0 hK0),
        ← Real.mul_assoc_nonneg hK0 hC0 hK0,
        Real.mul_comm_nonneg hK0 hC0,
        Real.mul_assoc_nonneg hC0 hK0 hK0,
        ← Real.mul_assoc_nonneg hC0 hC0 (Real.mul_nonneg hK0 hK0),
        Real.sqrt_sq (Real.ofNat_nonneg _),
        Real.mul_comm_nonneg (Real.ofNat_nonneg _) (Real.mul_nonneg hK0 hK0)]
  rw [hsq_eq]
  exact h1

/-! ## Section 6: Lower Bounds — Unbounded Extension Constants and 1 ∉ B(X, Y) -/

theorem path_telescoping (n : Nat) (F : XSpace → Real) (M : Real) (hM : 0 ≤ M)
    (hstep : ∀ (i : Nat) (hi : i < mSeq n),
      Real.abs (F ⟨n, ⟨i + 1, by omega⟩⟩ - F ⟨n, ⟨i, by omega⟩⟩) ≤ M) :
    ∀ (k : Nat) (hk : k ≤ mSeq n),
      Real.abs (F ⟨n, ⟨k, by omega⟩⟩ - F ⟨n, ⟨0, by omega⟩⟩) ≤ Real.ofNat k * M
  | 0, _ => by
    rw [Real.sub_self, Real.abs_of_nonneg (Real.le_refl 0)]
    change (0 : Real) ≤ 0 * M
    rw [Real.zero_mul_nonneg hM]; exact Real.le_refl 0
  | k + 1, hk => by
    have ih := path_telescoping n F M hM hstep k (by omega)
    have htri := Real.abs_sub_le (F ⟨n, ⟨k + 1, by omega⟩⟩)
      (F ⟨n, ⟨k, by omega⟩⟩) (F ⟨n, ⟨0, by omega⟩⟩)
    have hs := hstep k (by omega)
    have hsum := Real.add_le_add hs ih
    have h1 := Real.le_trans htri hsum
    have hM_eq : M + Real.ofNat k * M = Real.ofNat (k + 1) * M := by
      have hk1 : Real.ofNat (k + 1) = Real.ofNat k + 1 := by
        change Real.ofNat (k + 1) = Real.ofNat k + Real.ofNat 1
        exact ofNat_add k 1
      rw [hk1, Real.right_distrib_nonneg (Real.ofNat_nonneg k) Real.zero_le_one hM,
          Real.one_mul_nonneg hM, Real.add_comm]
    rwa [hM_eq] at h1

theorem pow2_gt_nat : ∀ n : Nat, n < 2 ^ (n + 1)
  | 0 => by omega
  | n + 1 => by
    have ih := pow2_gt_nat n
    rw [Nat.pow_succ]; omega

/-- Core lower bound on component n: if α * gamma n = r / d with exact integer exponents,
    then any (C * K, α)-Holder extension on XSpace forces C ≥ 2^{...}. -/
theorem not_in_B_C_of_component (C : Real) (hC : 0 < C) :
    ∃ α : Real, 0 < α ∧ α < 1 ∧ ¬ B_C metricX metricY C α := by
  rcases Real.archimedean C with ⟨n, hn⟩
  -- Pick α = (2n + 5) / (2 * (n + 3)) ∈ (0, 1)
  let α : Real := Real.ofRat (((2 * n + 5 : Nat) : Rat) / ((2 * (n + 3) : Nat) : Rat))
  have hα0 : 0 < α := by
    dsimp [α]; rw [Real.zero_def, Real.ofRat_lt_iff]
    have h1 := Real.rat_natCast_pos (k := 2 * n + 5) (by omega)
    have h2 := Real.rat_natCast_pos (k := 2 * (n + 3)) (by omega)
    have hinv := Rat.inv_pos.mpr h2
    have hd : ((2 * n + 5 : Nat) : Rat) / ((2 * (n + 3) : Nat) : Rat) =
        ((2 * n + 5 : Nat) : Rat) * ((2 * (n + 3) : Nat) : Rat)⁻¹ := by grind
    rw [hd]; exact Rat.mul_pos h1 hinv
  have hα1 : α < 1 := by
    dsimp [α]; rw [Real.one_def, Real.ofRat_lt_iff]
    have h1 : (1 : Rat) = ((1 : Nat) : Rat) / ((1 : Nat) : Rat) := by grind
    rw [h1, Real.rat_div_nat_lt_iff (by omega) (by omega)]
    omega
  refine ⟨α, hα0, hα1, ?_⟩
  intro hBC
  -- Define 2-point subset S = {(n, 0), (n, mSeq n)} and f(n, 0) = 0, f(n, mSeq n) = mSeq n
  let p0 : XSpace := ⟨n, ⟨0, by omega⟩⟩
  let pm : XSpace := ⟨n, ⟨mSeq n, by omega⟩⟩
  let S : XSpace → Prop := fun x => x = p0 ∨ x = pm
  let f : {x : XSpace // S x} → Real := fun x =>
    @ite Real (x.1 = p0) (Classical.propDecidable _) 0 (Real.ofNat (mSeq n))
  -- Exact power computations:
  -- d(p0, pm) = (mSeq n)^{gamma n} = 2^{2(n+3)(n+1)}
  -- d(p0, pm)^α = 2^{(2n+5)(n+1)}
  -- rho(f p0, f pm) = sqrt(mSeq n) = 2^{2(n+2)(n+1)}
  -- K = invPos (2^{n+1}) > 0
  have h2_ge1 : (1 : Real) ≤ Real.ofNat 2 := one_le_ofNat (by omega)
  have h2_nn : (0 : Real) ≤ Real.ofNat 2 := Real.ofNat_nonneg 2
  have hm_eq : Real.ofNat (mSeq n) = Real.pow (Real.ofNat 2) (4 * (n + 2) * (n + 1)) :=
    ofNat_pow 2 (mExp n)
  have hd_eq : distX p0 pm = Real.pow (Real.ofNat 2) (2 * (n + 3) * (n + 1)) := by
    unfold distX
    have h1 : p0.1 = pm.1 := rfl
    simp [h1]
    have hdiff : natAbsDiff 0 (mSeq n) = mSeq n := by unfold natAbsDiff; simp
    rw [hdiff, hm_eq]
    unfold gamma gammaRat
    rw [Real.rpow_rat_ge_one (Real.pow_ge_one h2_ge1 _) (by omega) (by omega)]
    have hexp : 4 * (n + 2) * (n + 1) = (2 * (n + 1)) * (2 * (n + 2)) := by
      have : 4 * (n + 2) * (n + 1) = 2 * (n + 1) * (2 * (n + 2)) := by
        rw [Nat.mul_assoc 4 (n + 2) (n + 1), Nat.mul_comm (n + 2) (n + 1),
            ← Nat.mul_assoc 4 (n + 1) (n + 2)]
        have : 4 * (n + 1) = 2 * (n + 1) * 2 := by omega
        rw [this, Nat.mul_assoc]
      exact this
    rw [hexp, Real.ratPow_exact_pow h2_nn (2 * (n + 1)) (2 * (n + 2)) (n + 3) (by omega)]
    congr 1
    rw [Nat.mul_assoc 2 (n + 1) (n + 3), Nat.mul_comm (n + 1) (n + 3), ← Nat.mul_assoc]
  have hda_eq : Real.rpow (distX p0 pm) α = Real.pow (Real.ofNat 2) ((2 * n + 5) * (n + 1)) := by
    rw [hd_eq]
    dsimp [α]
    rw [Real.rpow_rat_ge_one (Real.pow_ge_one h2_ge1 _) (by omega) (by omega)]
    have hexp : 2 * (n + 3) * (n + 1) = (n + 1) * (2 * (n + 3)) := by
      rw [Nat.mul_comm (2 * (n + 3)) (n + 1)]
    rw [hexp, Real.ratPow_exact_pow h2_nn (n + 1) (2 * (n + 3)) (2 * n + 5) (by omega),
        Nat.mul_comm (n + 1) (2 * n + 5)]
  have hrho_eq : Real.sqrt (Real.ofNat (mSeq n)) = Real.pow (Real.ofNat 2) (2 * (n + 2) * (n + 1)) := by
    rw [hm_eq]
    have hexp : 4 * (n + 2) * (n + 1) = (2 * (n + 2) * (n + 1)) * 2 := by
      rw [Nat.mul_comm (2 * (n + 2) * (n + 1)) 2]
      have : 2 * (2 * (n + 2) * (n + 1)) = 4 * (n + 2) * (n + 1) := by
        rw [← Nat.mul_assoc 2 (2 * (n + 2)) (n + 1), ← Nat.mul_assoc 2 2 (n + 2)]
      exact this.symm
    rw [hexp, ← Real.pow_mul_exp h2_nn (2 * (n + 2) * (n + 1)) 2]
    exact Real.pow_nthRoot_cancel (Real.pow_nonneg h2_nn _) 2 (by omega)
  have h2n1_pos : (0 : Real) < Real.pow (Real.ofNat 2) (n + 1) :=
    Real.pow_pos (Real.lt_of_lt_of_le Real.zero_lt_one h2_ge1) (n + 1)
  let K := Real.invPos (Real.pow (Real.ofNat 2) (n + 1)) h2n1_pos
  have hK_pos : 0 < K := Real.invPos_pos _ h2n1_pos
  have hK_da : K * Real.rpow (distX p0 pm) α = Real.sqrt (Real.ofNat (mSeq n)) := by
    rw [hda_eq, hrho_eq]
    have hexp : (2 * n + 5) * (n + 1) = (n + 1) + 2 * (n + 2) * (n + 1) := by
      have : 2 * n + 5 = 1 + 2 * (n + 2) := by omega
      rw [this, Nat.add_mul, Nat.one_mul]
    rw [hexp, Real.pow_add h2_nn (n + 1) (2 * (n + 2) * (n + 1))]
    dsimp [K]
    rw [← Real.mul_assoc_nonneg (Real.le_of_lt hK_pos) (Real.pow_nonneg h2_nn _) (Real.pow_nonneg h2_nn _),
        Real.invPos_mul_cancel _ h2n1_pos, Real.one_mul_nonneg (Real.pow_nonneg h2_nn _)]
  have hp0_ne_pm : p0 ≠ pm := by
    intro h
    have hval := congrArg (fun x : XSpace => x.2.val) h
    dsimp [p0, pm] at hval
    have := mSeq_pos n; omega
  have hf_holder : IsHolderOn metricX metricY S f K α := by
    intro x y
    rcases x.2 with hx0 | hxm <;> rcases y.2 with hy0 | hym
    · have hxy : x = y := Subtype.ext (hx0.trans hy0.symm)
      rw [hxy, metricY.dist_self]
      exact Real.mul_nonneg (Real.le_of_lt hK_pos) (Real.rpow_nonneg _ _)
    · have hfx : f x = 0 := by dsimp [f]; rw [hx0]; simp
      have hfy : f y = Real.ofNat (mSeq n) := by
        dsimp [f]; rw [hym]; exact ite_eq_right (fun hc => False.elim (hp0_ne_pm hc.symm))
      change Real.sqrt (Real.abs (f x - f y)) ≤ K * Real.rpow (distX x.1 y.1) α
      rw [hfx, hfy, hx0, hym, Real.abs_sub_comm, Real.sub_def, Real.neg_zero, Real.add_zero,
          Real.abs_of_nonneg (Real.ofNat_nonneg _), hK_da]
      exact Real.le_refl _
    · have hfx : f x = Real.ofNat (mSeq n) := by
        dsimp [f]; rw [hxm]; exact ite_eq_right (fun hc => False.elim (hp0_ne_pm hc.symm))
      have hfy : f y = 0 := by dsimp [f]; rw [hy0]; simp
      change Real.sqrt (Real.abs (f x - f y)) ≤ K * Real.rpow (distX x.1 y.1) α
      rw [hfx, hfy, hxm, hy0, Real.sub_def, Real.neg_zero, Real.add_zero,
          Real.abs_of_nonneg (Real.ofNat_nonneg _), distX_comm pm p0, hK_da]
      exact Real.le_refl _
    · have hxy : x = y := Subtype.ext (hxm.trans hym.symm)
      rw [hxy, metricY.dist_self]
      exact Real.mul_nonneg (Real.le_of_lt hK_pos) (Real.rpow_nonneg _ _)
  rcases hBC.2.2 S K hK_pos f hf_holder with ⟨F, hFext, hFhol⟩
  have hF0 : F p0 = 0 := by
    have := hFext ⟨p0, Or.inl rfl⟩
    dsimp [f] at this; simpa using this
  have hFm : F pm = Real.ofNat (mSeq n) := by
    have := hFext ⟨pm, Or.inr rfl⟩
    dsimp [f] at this
    rw [ite_eq_right (fun hc => False.elim (hp0_ne_pm hc.symm))] at this
    exact this
  -- Every unit step on component n has distX = 1, hence |F(n,i+1) - F(n,i)| <= (C * K)^2
  have hstep : ∀ (i : Nat) (hi : i < mSeq n),
      Real.abs (F ⟨n, ⟨i + 1, by omega⟩⟩ - F ⟨n, ⟨i, by omega⟩⟩) ≤ (C * K) * (C * K) := by
    intro i hi
    have h1 := hFhol ⟨n, ⟨i + 1, by omega⟩⟩ ⟨n, ⟨i, by omega⟩⟩
    change Real.sqrt (Real.abs (F ⟨n, ⟨i + 1, by omega⟩⟩ - F ⟨n, ⟨i, by omega⟩⟩)) ≤
        (C * K) * Real.rpow (distX ⟨n, ⟨i + 1, by omega⟩⟩ ⟨n, ⟨i, by omega⟩⟩) α at h1
    have hd1 : distX ⟨n, ⟨i + 1, by omega⟩⟩ ⟨n, ⟨i, by omega⟩⟩ = 1 := by
      unfold distX; simp
      have hdiff : natAbsDiff (i + 1) i = 1 := by unfold natAbsDiff; split <;> omega
      rw [hdiff]; exact Real.rpow_one_base (gamma_pos n)
    rw [hd1, Real.rpow_one_base hα0, Real.mul_one_nonneg (Real.mul_nonneg (Real.le_of_lt hC) (Real.le_of_lt hK_pos))] at h1
    exact (Real.sqrt_le_iff (Real.abs_nonneg _)
      (Real.mul_nonneg (Real.le_of_lt hC) (Real.le_of_lt hK_pos))).mp h1
  have htele := path_telescoping n F ((C * K) * (C * K))
    (Real.mul_nonneg (Real.mul_nonneg (Real.le_of_lt hC) (Real.le_of_lt hK_pos))
      (Real.mul_nonneg (Real.le_of_lt hC) (Real.le_of_lt hK_pos))) hstep (mSeq n) (Nat.le_refl _)
  change Real.abs (F pm - F p0) ≤ Real.ofNat (mSeq n) * ((C * K) * (C * K)) at htele
  rw [hFm, hF0, Real.sub_def, Real.neg_zero, Real.add_zero,
      Real.abs_of_nonneg (Real.ofNat_nonneg _)] at htele
  -- Divide by mSeq n > 0: 1 <= (C * K)^2, so 1 <= C * K, so 2^{n+1} <= C
  have hm_pos : (0 : Real) < Real.ofNat (mSeq n) :=
    Real.lt_of_lt_of_le Real.zero_lt_one (one_le_ofNat (mSeq_ge_one n))
  have h1_le_sq : 1 ≤ (C * K) * (C * K) := by
    have h1 := Real.mul_le_mul_nonneg (Real.le_of_lt (Real.invPos_pos _ hm_pos))
      (Real.ofNat_nonneg _) (Real.le_refl _) htele
    rw [Real.invPos_mul_cancel _ hm_pos,
        ← Real.mul_assoc_nonneg (Real.le_of_lt (Real.invPos_pos _ hm_pos)) (Real.ofNat_nonneg _)
          (Real.mul_nonneg (Real.mul_nonneg (Real.le_of_lt hC) (Real.le_of_lt hK_pos))
            (Real.mul_nonneg (Real.le_of_lt hC) (Real.le_of_lt hK_pos))),
        Real.invPos_mul_cancel _ hm_pos,
        Real.one_mul_nonneg (Real.mul_nonneg (Real.mul_nonneg (Real.le_of_lt hC) (Real.le_of_lt hK_pos))
          (Real.mul_nonneg (Real.le_of_lt hC) (Real.le_of_lt hK_pos)))] at h1
    exact h1
  have h1_le_CK : 1 ≤ C * K := by
    have h1 := Real.sqrt_mono h1_le_sq
    rw [Real.sqrt_one,
        Real.sq_sqrt (Real.mul_nonneg (Real.le_of_lt hC) (Real.le_of_lt hK_pos))] at h1
    exact h1
  have h2n1_le_C : Real.pow (Real.ofNat 2) (n + 1) ≤ C := by
    have h1 := Real.mul_le_mul_nonneg Real.zero_le_one (Real.pow_nonneg h2_nn (n + 1)) h1_le_CK (Real.le_refl _)
    rw [Real.one_mul_nonneg (Real.pow_nonneg h2_nn (n + 1))] at h1
    dsimp [K] at h1
    rw [Real.mul_assoc_nonneg (Real.le_of_lt hC) (Real.le_of_lt hK_pos) (Real.pow_nonneg h2_nn (n + 1)),
        Real.invPos_mul_cancel _ h2n1_pos, Real.mul_one_nonneg (Real.le_of_lt hC)] at h1
    exact h1
  -- Contradiction with C < ofNat n < ofNat (2^(n+1)) = pow (ofNat 2) (n+1)
  have hC_lt : C < Real.pow (Real.ofNat 2) (n + 1) := by
    rw [← ofNat_pow 2 (n + 1)]
    have hlt : Real.ofNat n < Real.ofNat (2 ^ (n + 1)) := by
      rw [Real.ofNat_def, Real.ofNat_def, Real.ofRat_lt_iff, Rat.lt_iff]
      change (n : Int) * 1 < ((2 ^ (n + 1) : Nat) : Int) * 1
      have := pow2_gt_nat n; omega
    exact Real.lt_trans hn hlt
  exact (Real.lt_iff_le_not_le.mp hC_lt).2 h2n1_le_C

/-- Proof that 1 ∉ B(X, Y). -/
theorem one_not_in_B_union : ¬ B_union metricX metricY 1 := by
  rintro ⟨C, hC1, hBC⟩
  have hC : 0 < C := Real.lt_of_lt_of_le Real.zero_lt_one hC1
  rcases Real.archimedean C with ⟨n, hn⟩
  let p0 : XSpace := ⟨n, ⟨0, by omega⟩⟩
  let pm : XSpace := ⟨n, ⟨mSeq n, by omega⟩⟩
  let S : XSpace → Prop := fun x => x = p0 ∨ x = pm
  let f : {x : XSpace // S x} → Real := fun x =>
    @ite Real (x.1 = p0) (Classical.propDecidable _) 0 (Real.ofNat (mSeq n))
  have h2_ge1 : (1 : Real) ≤ Real.ofNat 2 := one_le_ofNat (by omega)
  have h2_nn : (0 : Real) ≤ Real.ofNat 2 := Real.ofNat_nonneg 2
  have hm_eq : Real.ofNat (mSeq n) = Real.pow (Real.ofNat 2) (4 * (n + 2) * (n + 1)) :=
    ofNat_pow 2 (mExp n)
  have hd_eq : distX p0 pm = Real.pow (Real.ofNat 2) (2 * (n + 3) * (n + 1)) := by
    unfold distX
    have h1 : p0.1 = pm.1 := rfl
    simp [h1]
    have hdiff : natAbsDiff 0 (mSeq n) = mSeq n := by unfold natAbsDiff; simp
    rw [hdiff, hm_eq]
    unfold gamma gammaRat
    rw [Real.rpow_rat_ge_one (Real.pow_ge_one h2_ge1 _) (by omega) (by omega)]
    have hexp : 4 * (n + 2) * (n + 1) = (2 * (n + 1)) * (2 * (n + 2)) := by
      rw [Nat.mul_assoc 4 (n + 2) (n + 1), Nat.mul_comm (n + 2) (n + 1),
          ← Nat.mul_assoc 4 (n + 1) (n + 2)]
      have : 4 * (n + 1) = 2 * (n + 1) * 2 := by omega
      rw [this, Nat.mul_assoc]
    rw [hexp, Real.ratPow_exact_pow h2_nn (2 * (n + 1)) (2 * (n + 2)) (n + 3) (by omega)]
    congr 1
    rw [Nat.mul_assoc 2 (n + 1) (n + 3), Nat.mul_comm (n + 1) (n + 3), ← Nat.mul_assoc]
  have hrho_eq : Real.sqrt (Real.ofNat (mSeq n)) = Real.pow (Real.ofNat 2) (2 * (n + 2) * (n + 1)) := by
    rw [hm_eq]
    have hexp : 4 * (n + 2) * (n + 1) = (2 * (n + 2) * (n + 1)) * 2 := by
      rw [Nat.mul_comm (2 * (n + 2) * (n + 1)) 2]
      rw [← Nat.mul_assoc 2 (2 * (n + 2)) (n + 1), ← Nat.mul_assoc 2 2 (n + 2)]
    rw [hexp, ← Real.pow_mul_exp h2_nn (2 * (n + 2) * (n + 1)) 2]
    exact Real.pow_nthRoot_cancel (Real.pow_nonneg h2_nn _) 2 (by omega)
  have h2e_pos : (0 : Real) < Real.pow (Real.ofNat 2) (2 * (n + 1)) :=
    Real.pow_pos (Real.lt_of_lt_of_le Real.zero_lt_one h2_ge1) (2 * (n + 1))
  let K := Real.invPos (Real.pow (Real.ofNat 2) (2 * (n + 1))) h2e_pos
  have hK_pos : 0 < K := Real.invPos_pos _ h2e_pos
  have hK_d : K * Real.rpow (distX p0 pm) 1 = Real.sqrt (Real.ofNat (mSeq n)) := by
    rw [Real.rpow_one_exp (distX_nonneg p0 pm), hd_eq, hrho_eq]
    have hexp : 2 * (n + 3) * (n + 1) = 2 * (n + 1) + 2 * (n + 2) * (n + 1) := by
      have : 2 * (n + 3) = 2 + 2 * (n + 2) := by omega
      rw [this, Nat.add_mul]
    rw [hexp, Real.pow_add h2_nn (2 * (n + 1)) (2 * (n + 2) * (n + 1))]
    dsimp [K]
    rw [← Real.mul_assoc_nonneg (Real.le_of_lt hK_pos) (Real.pow_nonneg h2_nn _) (Real.pow_nonneg h2_nn _),
        Real.invPos_mul_cancel _ h2e_pos, Real.one_mul_nonneg (Real.pow_nonneg h2_nn _)]
  have hp0_ne_pm : p0 ≠ pm := by
    intro h
    have hval := congrArg (fun x : XSpace => x.2.val) h
    dsimp [p0, pm] at hval
    have := mSeq_pos n; omega
  have hf_holder : IsHolderOn metricX metricY S f K 1 := by
    intro x y
    rcases x.2 with hx0 | hxm <;> rcases y.2 with hy0 | hym
    · have hxy : x = y := Subtype.ext (hx0.trans hy0.symm)
      rw [hxy, metricY.dist_self]
      exact Real.mul_nonneg (Real.le_of_lt hK_pos) (Real.rpow_nonneg _ _)
    · have hfx : f x = 0 := by dsimp [f]; rw [hx0]; simp
      have hfy : f y = Real.ofNat (mSeq n) := by
        dsimp [f]; rw [hym]; exact ite_eq_right (fun hc => False.elim (hp0_ne_pm hc.symm))
      change Real.sqrt (Real.abs (f x - f y)) ≤ K * Real.rpow (distX x.1 y.1) 1
      rw [hfx, hfy, hx0, hym, Real.abs_sub_comm, Real.sub_def, Real.neg_zero, Real.add_zero,
          Real.abs_of_nonneg (Real.ofNat_nonneg _), hK_d]
      exact Real.le_refl _
    · have hfx : f x = Real.ofNat (mSeq n) := by
        dsimp [f]; rw [hxm]; exact ite_eq_right (fun hc => False.elim (hp0_ne_pm hc.symm))
      have hfy : f y = 0 := by dsimp [f]; rw [hy0]; simp
      change Real.sqrt (Real.abs (f x - f y)) ≤ K * Real.rpow (distX x.1 y.1) 1
      rw [hfx, hfy, hxm, hy0, Real.sub_def, Real.neg_zero, Real.add_zero,
          Real.abs_of_nonneg (Real.ofNat_nonneg _), distX_comm pm p0, hK_d]
      exact Real.le_refl _
    · have hxy : x = y := Subtype.ext (hxm.trans hym.symm)
      rw [hxy, metricY.dist_self]
      exact Real.mul_nonneg (Real.le_of_lt hK_pos) (Real.rpow_nonneg _ _)
  rcases hBC.2.2 S K hK_pos f hf_holder with ⟨F, hFext, hFhol⟩
  have hF0 : F p0 = 0 := by
    have := hFext ⟨p0, Or.inl rfl⟩
    dsimp [f] at this; simpa using this
  have hFm : F pm = Real.ofNat (mSeq n) := by
    have := hFext ⟨pm, Or.inr rfl⟩
    dsimp [f] at this
    rw [ite_eq_right (fun hc => False.elim (hp0_ne_pm hc.symm))] at this
    exact this
  have hstep : ∀ (i : Nat) (hi : i < mSeq n),
      Real.abs (F ⟨n, ⟨i + 1, by omega⟩⟩ - F ⟨n, ⟨i, by omega⟩⟩) ≤ (C * K) * (C * K) := by
    intro i hi
    have h1 := hFhol ⟨n, ⟨i + 1, by omega⟩⟩ ⟨n, ⟨i, by omega⟩⟩
    change Real.sqrt (Real.abs (F ⟨n, ⟨i + 1, by omega⟩⟩ - F ⟨n, ⟨i, by omega⟩⟩)) ≤
        (C * K) * Real.rpow (distX ⟨n, ⟨i + 1, by omega⟩⟩ ⟨n, ⟨i, by omega⟩⟩) 1 at h1
    have hd1 : distX ⟨n, ⟨i + 1, by omega⟩⟩ ⟨n, ⟨i, by omega⟩⟩ = 1 := by
      unfold distX; simp
      have hdiff : natAbsDiff (i + 1) i = 1 := by unfold natAbsDiff; split <;> omega
      rw [hdiff]; exact Real.rpow_one_base (gamma_pos n)
    rw [hd1, Real.rpow_one_base Real.zero_lt_one,
        Real.mul_one_nonneg (Real.mul_nonneg (Real.le_of_lt hC) (Real.le_of_lt hK_pos))] at h1
    exact (Real.sqrt_le_iff (Real.abs_nonneg _)
      (Real.mul_nonneg (Real.le_of_lt hC) (Real.le_of_lt hK_pos))).mp h1
  have htele := path_telescoping n F ((C * K) * (C * K))
    (Real.mul_nonneg (Real.mul_nonneg (Real.le_of_lt hC) (Real.le_of_lt hK_pos))
      (Real.mul_nonneg (Real.le_of_lt hC) (Real.le_of_lt hK_pos))) hstep (mSeq n) (Nat.le_refl _)
  change Real.abs (F pm - F p0) ≤ Real.ofNat (mSeq n) * ((C * K) * (C * K)) at htele
  rw [hFm, hF0, Real.sub_def, Real.neg_zero, Real.add_zero,
      Real.abs_of_nonneg (Real.ofNat_nonneg _)] at htele
  have hm_pos : (0 : Real) < Real.ofNat (mSeq n) :=
    Real.lt_of_lt_of_le Real.zero_lt_one (one_le_ofNat (mSeq_ge_one n))
  have h1_le_sq : 1 ≤ (C * K) * (C * K) := by
    have h1 := Real.mul_le_mul_nonneg (Real.le_of_lt (Real.invPos_pos _ hm_pos))
      (Real.ofNat_nonneg _) (Real.le_refl _) htele
    rw [Real.invPos_mul_cancel _ hm_pos,
        ← Real.mul_assoc_nonneg (Real.le_of_lt (Real.invPos_pos _ hm_pos)) (Real.ofNat_nonneg _)
          (Real.mul_nonneg (Real.mul_nonneg (Real.le_of_lt hC) (Real.le_of_lt hK_pos))
            (Real.mul_nonneg (Real.le_of_lt hC) (Real.le_of_lt hK_pos))),
        Real.invPos_mul_cancel _ hm_pos,
        Real.one_mul_nonneg (Real.mul_nonneg (Real.mul_nonneg (Real.le_of_lt hC) (Real.le_of_lt hK_pos))
          (Real.mul_nonneg (Real.le_of_lt hC) (Real.le_of_lt hK_pos)))] at h1
    exact h1
  have h1_le_CK : 1 ≤ C * K := by
    have h1 := Real.sqrt_mono h1_le_sq
    rw [Real.sqrt_one,
        Real.sq_sqrt (Real.mul_nonneg (Real.le_of_lt hC) (Real.le_of_lt hK_pos))] at h1
    exact h1
  have h2e_le_C : Real.pow (Real.ofNat 2) (2 * (n + 1)) ≤ C := by
    have h1 := Real.mul_le_mul_nonneg Real.zero_le_one (Real.pow_nonneg h2_nn (2 * (n + 1))) h1_le_CK (Real.le_refl _)
    rw [Real.one_mul_nonneg (Real.pow_nonneg h2_nn (2 * (n + 1)))] at h1
    dsimp [K] at h1
    rw [Real.mul_assoc_nonneg (Real.le_of_lt hC) (Real.le_of_lt hK_pos) (Real.pow_nonneg h2_nn (2 * (n + 1))),
        Real.invPos_mul_cancel _ h2e_pos, Real.mul_one_nonneg (Real.le_of_lt hC)] at h1
    exact h1
  have hC_lt : C < Real.pow (Real.ofNat 2) (2 * (n + 1)) := by
    rw [← ofNat_pow 2 (2 * (n + 1))]
    have hlt : Real.ofNat n < Real.ofNat (2 ^ (2 * (n + 1))) := by
      rw [Real.ofNat_def, Real.ofNat_def, Real.ofRat_lt_iff, Rat.lt_iff]
      change (n : Int) * 1 < ((2 ^ (2 * (n + 1)) : Nat) : Int) * 1
      have h1 := pow2_gt_nat n
      have h2 : 2 ^ (n + 1) ≤ 2 ^ (2 * (n + 1)) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    exact Real.lt_trans hn hlt
  exact (Real.lt_iff_le_not_le.mp hC_lt).2 h2e_le_C

/-! ## Section 7: Main Theorem (Resolution of Problem 5.4) -/

/-- Exact characterization of B(X, Y) for our counterexample pair (XSpace, Real):
    B(X, Y) = (0, 1). -/
theorem B_union_eq_open_unit_interval (α : Real) :
    B_union metricX metricY α ↔ (0 < α ∧ α < 1) := by
  constructor
  · rintro ⟨C, hC1, hα0, hα1, hExt⟩
    refine ⟨hα0, ?_⟩
    by_cases heq : α = 1
    · subst heq
      exact False.elim (one_not_in_B_union ⟨C, hC1, hα0, hα1, hExt⟩)
    · exact Real.lt_iff_le_not_le.mpr ⟨hα1, fun h1α => heq (Real.le_antisymm hα1 h1α)⟩
  · rintro ⟨hα0, hα1⟩
    exact upper_bound_all_lt_one hα0 hα1

/-- **Main Theorem (Disproof of Problem 5.4 in the Metric-Space Setting)**:
    There exist metric spaces (X, d) and (Y, rho) such that:
    (1) B(X, Y) = (0, 1), and
    (2) For every C > 0, B(X, Y) ≠ B_C(X, Y).
    This resolves Problem 5.4 of G. Lancien and B. Randrianantoanina
    (Extracta Mathematicae 20 (2005), p. 56) in the negative for metric spaces. -/
theorem problem_5_4_disproved :
    ∃ (X Y : Type) (mX : MetricSpace X) (mY : MetricSpace Y),
      (∀ α : Real, B_union mX mY α ↔ (0 < α ∧ α < 1)) ∧
      (∀ C : Real, 0 < C → ¬ (∀ α : Real, B_union mX mY α ↔ B_C mX mY C α)) := by
  refine ⟨XSpace, Real, metricX, metricY, B_union_eq_open_unit_interval, ?_⟩
  intro C hC heq
  rcases not_in_B_C_of_component C hC with ⟨α, hα0, hα1, hnotBC⟩
  have hinB : B_union metricX metricY α := upper_bound_all_lt_one hα0 hα1
  exact hnotBC ((heq α).mp hinB)

end Problem5_4

#print axioms Problem5_4.problem_5_4_disproved

