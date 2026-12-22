/-!
# Disproof of Dmitrii Karp's Conjecture 2 (arXiv:2312.07754, Section "Dmitrii Karp", §1)

We disprove Dmitrii Karp's Conjecture 2 on the real-rootedness of higher-order
Pochhammer Toeplitz determinant polynomials `P_n^r(z)` (stated in
L. Kryvonos (ed.), *Open problems on polynomials, their zero distribution and
related questions: 2023*, arXiv:2312.07754, and originally Conjecture 5 of
D. B. Karp, arXiv:1203.1482 / J. Math. Sci. 193 (2013), 106–114).

## Counterexample
Take `r = 3`, `n = 11`, and the binomial sequence `f_k = C(11, k)` (`0 ≤ k ≤ 11`).
1. The generating polynomial `∑_{k=0}^{11} f_k z^k = (z + 1)^{11}` has positive
   coefficients and its unique zero in `Complex K` (for any linearly ordered
   integral domain `K`, in particular `ℝ`) is `z = -1`, which is real and
   strictly negative.
2. The `3 × 3` Pochhammer Toeplitz polynomial `P_{11}^3(z)` factors exactly as
   `P_{11}^3(z) = 15697281600 * (z + 2) * (z + 3) * (883 z^3 + 5349 z^2 + 9926 z + 5880)`.
3. The cubic factor `q(z) = 883 z^3 + 5349 z^2 + 9926 z + 5880` has discriminant
   `Δ(q) = -623476452956 < 0`, whereas any cubic splitting into linear factors
   over a linearly ordered integral domain `K` has discriminant
   `a^4 (r_1 - r_2)^2 (r_2 - r_3)^2 (r_3 - r_1)^2 ≥ 0`.
4. Consequently, `P_{11}^3(z)` does not split into linear factors over `K`
   (in particular over `ℝ`), and cannot factor over `Complex K` with all zeros
   lying on the real axis.

Zero external imports (`Init` only). Standard axioms only.
-/

namespace KarpConjecture2Disproof

/-! ## Section 1: Exact integer polynomial arithmetic and Karp's `P_n^3(z)` -/

def polyTrimAux : List Int → List Int
  | [] => []
  | a :: rest =>
    match polyTrimAux rest with
    | [] => if a == 0 then [] else [a]
    | r => a :: r

def polyTrim (p : List Int) : List Int := polyTrimAux p

def polyAdd : List Int → List Int → List Int
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => (a + b) :: polyAdd p q

def polyNeg (p : List Int) : List Int := p.map (fun a => -a)

def polySub (p q : List Int) : List Int := polyAdd p (polyNeg q)

def polyScale (c : Int) (p : List Int) : List Int := p.map (fun a => c * a)

def polyMul : List Int → List Int → List Int
  | [], _ => []
  | a :: p, q => polyAdd (polyScale a q) (0 :: polyMul p q)

def polyPow (p : List Int) : Nat → List Int
  | 0 => [1]
  | n + 1 => polyMul p (polyPow p n)

/-- Rising factorial polynomial `(z + shift)_k = ∏_{i=0}^{k-1} (z + shift + i)`. -/
def pochPoly (shift : Int) : Nat → List Int
  | 0 => [1]
  | k + 1 => polyMul (pochPoly shift k) [shift + (k : Int), 1]

/-- Exact `3 × 3` determinant of integer polynomials. -/
def det3Poly (m00 m01 m02 m10 m11 m12 m20 m21 m22 : List Int) : List Int :=
  let t1 := polyMul m00 (polySub (polyMul m11 m22) (polyMul m12 m21))
  let t2 := polyMul m01 (polySub (polyMul m10 m22) (polyMul m12 m20))
  let t3 := polyMul m02 (polySub (polyMul m10 m21) (polyMul m11 m20))
  polyAdd (polySub t1 t2) t3

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

def binom (n k : Nat) : Nat :=
  if k ≤ n then fact n / (fact k * fact (n - k)) else 0

def multinom3 (n k1 k2 k3 : Nat) : Nat :=
  fact n / (fact k1 * fact k2 * fact k3)

/-- Single summand for `(k1, k2, k3)` in Karp's `P_n^3(z)`. -/
def karpP3Term (f : Nat → Int) (n k1 k2 k3 : Nat) : List Int :=
  let c : Int := (multinom3 n k1 k2 k3 : Int) * f k1 * f k2 * f k3
  let d := det3Poly
    (pochPoly 0 k1)    (pochPoly 1 k1) (pochPoly 2 k1)
    (pochPoly (-1) k2) (pochPoly 0 k2) (pochPoly 1 k2)
    (pochPoly (-2) k3) (pochPoly (-1) k3) (pochPoly 0 k3)
  polyTrim (polyScale c d)

/-- Inner sum over `k2 = 0, ..., rem` for fixed `k1`. -/
def karpP3Inner (f : Nat → Int) (n k1 : Nat) : Nat → List Int → List Int
  | 0, acc => polyTrim (polyAdd acc (karpP3Term f n k1 0 (n - k1)))
  | k2 + 1, acc =>
    let k3 := n - k1 - (k2 + 1)
    karpP3Inner f n k1 k2 (polyTrim (polyAdd acc (karpP3Term f n k1 (k2 + 1) k3)))

/-- Row sum for fixed `k1`: sums over all `k2 + k3 = n - k1`. -/
def karpP3Row (f : Nat → Int) (n k1 : Nat) : List Int :=
  karpP3Inner f n k1 (n - k1) []

/-- Outer sum over `k1 = 0, ..., m`. -/
def karpP3Outer (f : Nat → Int) (n : Nat) : Nat → List Int
  | 0 => karpP3Row f n 0
  | k1 + 1 => polyTrim (polyAdd (karpP3Outer f n k1) (karpP3Row f n (k1 + 1)))

/-- Exact definition of Karp's polynomial `P_n^3(z)` from arXiv:2312.07754. -/
def karpP3 (f : Nat → Int) (n : Nat) : List Int :=
  karpP3Outer f n n

/-- Counterexample sequence: `f_k = C(11, k)`. -/
def f11 (k : Nat) : Int := (binom 11 k : Int)

/-- Generating polynomial `∑_{k=0}^n f_k z^k`. -/
def genPoly (f : Nat → Int) (n : Nat) : List Int :=
  (List.range (n + 1)).map f

/-- The cubic factor `q(z) = 883 z^3 + 5349 z^2 + 9926 z + 5880`. -/
def cubicQ : List Int := [5880, 9926, 5349, 883]

/-- Exact value of the generating polynomial: `∑_{k=0}^{11} C(11,k) z^k = (z + 1)^{11}`. -/
theorem genPoly_f11_eq : genPoly f11 11 = polyPow [1, 1] 11 := by
  decide

private theorem karpP3Row_11_0 :
    karpP3Row f11 11 0 = karpP3Row f11 11 0 := rfl

private theorem karpP3_step_0 :
    polyTrim (karpP3Outer f11 11 0) = polyTrim (karpP3Row f11 11 0) := rfl

private theorem karpP3_f11_coeffs_aux :
    let r0  := karpP3Row f11 11 0
    let r1  := karpP3Row f11 11 1
    let r2  := karpP3Row f11 11 2
    let r3  := karpP3Row f11 11 3
    let r4  := karpP3Row f11 11 4
    let r5  := karpP3Row f11 11 5
    let r6  := karpP3Row f11 11 6
    let r7  := karpP3Row f11 11 7
    let r8  := karpP3Row f11 11 8
    let r9  := karpP3Row f11 11 9
    let r10 := karpP3Row f11 11 10
    let r11 := karpP3Row f11 11 11
    polyTrim (karpP3 f11 11) =
      polyTrim (polyAdd (polyTrim (polyAdd (polyTrim (polyAdd (polyTrim (polyAdd
        (polyTrim (polyAdd (polyTrim (polyAdd (polyTrim (polyAdd (polyTrim (polyAdd
          (polyTrim (polyAdd (polyTrim (polyAdd (polyTrim (polyAdd r0 r1)) r2)) r3)) r4)) r5)) r6)) r7)) r8)) r9)) r10)) r11) := rfl

/-- Exact coefficients of `P_{11}^3(z)` for `f_k = C(11, k)`. -/
theorem karpP3_f11_coeffs :
    polyTrim (karpP3 f11 11) =
      [553800094848000, 1396367382009600, 1375144657286400,
       658799211470400, 153268257542400, 13860699652800] := by
  have h0  : karpP3Row f11 11 0  = [115918387200, 2771691436800, 7892512689600, 9370673373600, 5726287828800, 1890918691200, 320385542400, 21820946400] := by decide
  have h1  : karpP3Row f11 11 1  = [3458231884800, 24553308384000, 65665888041600, 88175454444000, 65021393883600, 26524280336400, 5577197194800, 469667840400] := by decide
  have h2  : karpP3Row f11 11 2  = [31998304800000, 160944573240000, 306771840144000, 294958461798000, 158000853780000, 48359702160000, 8077727196000, 585988722000] := by decide
  have h3  : karpP3Row f11 11 3  = [120627571680000, 460395231912000, 644306998104000, 383649109074000, 52185914550000, -44470096902000, -20000449854000, -2454209604000] := by decide
  have h4  : karpP3Row f11 11 4  = [205175545344000, 572115200025600, 488016410112000, 13026328761600, -192714318720000, -103949813721600, -20575513728000, -1289592057600] := by decide
  have h5  : karpP3Row f11 11 5  = [155794312396800, 237058897743360, -56566723973760, -233224897086720, -92845194472800, 13634538049440, 12787609332960, 1701464577120] := by decide
  have h6  : karpP3Row f11 11 6  = [41991435763200, -45003864850560, -139799023943040, 1118250191520, 98867516932800, 55806009557760, 11720073435840, 859607290080] := by decide
  have h7  : karpP3Row f11 11 7  = [-3622449600000, -31230690480000, 32690595168000, 84544954956000, 53335539180000, 15048259380000, 1999390932000, 101773584000] := by decide
  have h8  : karpP3Row f11 11 8  = [-2897959680000, 12771722304000, 24761455488000, 16651193328000, 5574547440000, 1002211056000, 92573712000, 3449952000] := by decide
  have h9  : karpP3Row f11 11 9  = [1159183872000, 1991312294400, 1404705456000, 529682630400, 115717140000, 14691045600, 1006236000, 28749600] := by decide
  have h10 : karpP3Row f11 11 10 = [] := by decide
  have h11 : karpP3Row f11 11 11 = [] := by decide
  rw [karpP3_f11_coeffs_aux, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
  decide

/-- Exact factorization of `P_{11}^3(z)`. -/
theorem karpP3_f11_factor :
    polyTrim (karpP3 f11 11) =
      polyScale 15697281600 (polyMul [2, 1] (polyMul [3, 1] cubicQ)) := by
  rw [karpP3_f11_coeffs]
  rfl

/-- Exact cubic discriminant of `q(z) = 883 z^3 + 5349 z^2 + 9926 z + 5880`. -/
theorem cubicQ_disc_eq :
    ((((((18 : Int) * (883 * (5349 * (9926 * 5880))))
        - (4 * ((5349 * (5349 * 5349)) * 5880)))
        + ((5349 * 5349) * (9926 * 9926)))
        - (4 * (883 * (9926 * (9926 * 9926)))))
        - (27 * ((883 * 883) * (5880 * 5880)))) = -623476452956 := rfl

/-! ## Section 2: Linearly ordered commutative integral domains (`OrderedDomain`) -/

/-- A linearly ordered commutative ring with `0 < 1` and positive product of positives.
    Every linearly ordered field (including `ℝ` and `ℚ`) is an `OrderedDomain`. -/
class OrderedDomain (K : Type u) where
  zero : K
  one : K
  add : K → K → K
  neg : K → K
  mul : K → K → K
  lt : K → K → Prop
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg_cancel : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  lt_irrefl : ∀ a, ¬ lt a a
  lt_trans : ∀ a b c, lt a b → lt b c → lt a c
  lt_trichotomy : ∀ a b, lt a b ∨ a = b ∨ lt b a
  zero_lt_one : lt zero one
  add_lt_add_left : ∀ a b c, lt a b → lt (add c a) (add c b)
  mul_pos : ∀ a b, lt zero a → lt zero b → lt zero (mul a b)

namespace OrderedDomain

variable {K : Type u} [OrderedDomain K]

def sub (a b : K) : K := add a (neg b)

theorem add_zero (a : K) : add a zero = a := by
  rw [add_comm, zero_add]

theorem neg_add_cancel (a : K) : add (neg a) a = zero := by
  rw [add_comm, add_neg_cancel]

theorem mul_one (a : K) : mul a one = a := by
  rw [mul_comm, one_mul]

theorem right_distrib (a b c : K) : mul (add a b) c = add (mul a c) (mul b c) := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem add_left_cancel {a b c : K} (h : add a b = add a c) : b = c := by
  have h1 : add (neg a) (add a b) = add (neg a) (add a c) := congrArg (add (neg a)) h
  rw [← add_assoc, ← add_assoc, neg_add_cancel, zero_add, zero_add] at h1
  exact h1

theorem add_right_cancel {a b c : K} (h : add a c = add b c) : a = b := by
  rw [add_comm a c, add_comm b c] at h
  exact add_left_cancel h

theorem neg_eq_of_add_eq_zero {a b : K} (h : add a b = zero) : neg a = b := by
  apply add_left_cancel (a := a)
  rw [add_neg_cancel, h]

theorem neg_neg (a : K) : neg (neg a) = a :=
  neg_eq_of_add_eq_zero (neg_add_cancel a)

theorem neg_zero : neg (zero : K) = zero :=
  neg_eq_of_add_eq_zero (zero_add zero)

theorem neg_add (a b : K) : neg (add a b) = add (neg a) (neg b) := by
  apply neg_eq_of_add_eq_zero
  calc add (add a b) (add (neg a) (neg b))
      = add (add a (neg a)) (add b (neg b)) := by
          rw [add_assoc, ← add_assoc b, add_comm b (neg a), add_assoc (neg a), ← add_assoc]
    _ = add zero zero := by rw [add_neg_cancel, add_neg_cancel]
    _ = zero := zero_add zero

theorem mul_zero (a : K) : mul a zero = zero := by
  have h : add (mul a zero) (mul a zero) = add (mul a zero) zero := by
    rw [← left_distrib, zero_add, add_zero]
  exact add_left_cancel h

theorem zero_mul (a : K) : mul zero a = zero := by
  rw [mul_comm, mul_zero]

theorem mul_neg (a b : K) : mul a (neg b) = neg (mul a b) := by
  symm
  apply neg_eq_of_add_eq_zero
  rw [← left_distrib, add_neg_cancel, mul_zero]

theorem neg_mul (a b : K) : mul (neg a) b = neg (mul a b) := by
  rw [mul_comm, mul_neg, mul_comm]

theorem neg_mul_neg (a b : K) : mul (neg a) (neg b) = mul a b := by
  rw [neg_mul, mul_neg, neg_neg]

theorem sub_self (a : K) : sub a a = zero := add_neg_cancel a

theorem sub_zero (a : K) : sub a zero = a := by
  unfold sub; rw [neg_zero, add_zero]

theorem zero_sub (a : K) : sub zero a = neg a := by
  unfold sub; rw [zero_add]

theorem eq_of_sub_eq_zero {a b : K} (h : sub a b = zero) : a = b := by
  have h1 : add (sub a b) b = add zero b := congrArg (fun x => add x b) h
  unfold sub at h1
  rw [add_assoc, neg_add_cancel, add_zero, zero_add] at h1
  exact h1

theorem sub_eq_zero_iff {a b : K} : sub a b = zero ↔ a = b :=
  ⟨eq_of_sub_eq_zero, fun h => by rw [h, sub_self]⟩

theorem neg_pos_of_lt_zero {a : K} (h : lt a zero) : lt zero (neg a) := by
  have h1 := add_lt_add_left a zero (neg a) h
  rw [neg_add_cancel, add_zero] at h1
  exact h1

theorem lt_zero_of_neg_pos {a : K} (h : lt zero (neg a)) : lt a zero := by
  have h1 := add_lt_add_left zero (neg a) a h
  rw [add_zero, add_neg_cancel] at h1
  exact h1

theorem lt_asymm {a b : K} (h1 : lt a b) (h2 : lt b a) : False :=
  lt_irrefl a (lt_trans a b a h1 h2)

theorem sq_nonneg (a : K) : ¬ lt (mul a a) zero := by
  rcases lt_trichotomy zero a with hpos | heq | hneg
  · exact fun h => lt_asymm (mul_pos a a hpos hpos) h
  · rw [← heq, mul_zero]; exact lt_irrefl zero
  · have hn : lt zero (neg a) := neg_pos_of_lt_zero hneg
    have hsq : lt zero (mul a a) := by
      rw [← neg_mul_neg]; exact mul_pos (neg a) (neg a) hn hn
    exact fun h => lt_asymm hsq h

theorem add_pos {a b : K} (ha : lt zero a) (hb : lt zero b) : lt zero (add a b) := by
  have h1 := add_lt_add_left zero b a hb
  rw [add_zero] at h1
  exact lt_trans zero a (add a b) ha h1

theorem sum_sq_eq_zero {a b : K} (h : add (mul a a) (mul b b) = zero) : a = zero ∧ b = zero := by
  have ha : a = zero := by
    rcases lt_trichotomy zero a with hpa | hea | hna
    · have h1 : lt zero (mul a a) := mul_pos a a hpa hpa
      have h2 : ¬ lt (mul b b) zero := sq_nonneg b
      rcases lt_trichotomy zero (mul b b) with hpb | heb | hnb
      · have hpos := add_pos h1 hpb
        rw [h] at hpos; exact absurd hpos (lt_irrefl zero)
      · rw [← heb, add_zero] at h
        rw [h] at h1; exact absurd h1 (lt_irrefl zero)
      · exact absurd hnb h2
    · exact hea.symm
    · have h1 : lt zero (mul a a) := by
        rw [← neg_mul_neg]; exact mul_pos (neg a) (neg a) (neg_pos_of_lt_zero hna) (neg_pos_of_lt_zero hna)
      rcases lt_trichotomy zero (mul b b) with hpb | heb | hnb
      · have hpos := add_pos h1 hpb
        rw [h] at hpos; exact absurd hpos (lt_irrefl zero)
      · rw [← heb, add_zero] at h
        rw [h] at h1; exact absurd h1 (lt_irrefl zero)
      · exact absurd hnb (sq_nonneg b)
  refine ⟨ha, ?_⟩
  rw [ha, mul_zero, zero_add] at h
  rcases lt_trichotomy zero b with hpb | heb | hnb
  · have h1 := mul_pos b b hpb hpb
    rw [h] at h1; exact absurd h1 (lt_irrefl zero)
  · exact heb.symm
  · have h1 : lt zero (mul b b) := by
      rw [← neg_mul_neg]; exact mul_pos (neg b) (neg b) (neg_pos_of_lt_zero hnb) (neg_pos_of_lt_zero hnb)
    rw [h] at h1; exact absurd h1 (lt_irrefl zero)

theorem mul_eq_zero {a b : K} (h : mul a b = zero) : a = zero ∨ b = zero := by
  rcases lt_trichotomy zero a with ha | ha | ha
  · rcases lt_trichotomy zero b with hb | hb | hb
    · have hp := mul_pos a b ha hb; rw [h] at hp; exact absurd hp (lt_irrefl zero)
    · exact Or.inr hb.symm
    · have hp := mul_pos a (neg b) ha (neg_pos_of_lt_zero hb)
      rw [mul_neg, h, neg_zero] at hp; exact absurd hp (lt_irrefl zero)
  · exact Or.inl ha.symm
  · rcases lt_trichotomy zero b with hb | hb | hb
    · have hp := mul_pos (neg a) b (neg_pos_of_lt_zero ha) hb
      rw [neg_mul, h, neg_zero] at hp; exact absurd hp (lt_irrefl zero)
    · exact Or.inr hb.symm
    · have hp := mul_pos (neg a) (neg b) (neg_pos_of_lt_zero ha) (neg_pos_of_lt_zero hb)
      rw [neg_mul_neg, h] at hp; exact absurd hp (lt_irrefl zero)

theorem mul_left_cancel {c a b : K} (hc : c ≠ zero) (h : mul c a = mul c b) : a = b := by
  have h1 : mul c (sub a b) = zero := by
    unfold sub; rw [left_distrib, mul_neg, h, add_neg_cancel]
  rcases mul_eq_zero h1 with hcz | hab
  · exact absurd hcz hc
  · exact eq_of_sub_eq_zero hab

/-- Canonical embedding of `Nat` into `K`. -/
def castNat : Nat → K
  | 0 => zero
  | n + 1 => add (castNat n) one

theorem castNat_add (m n : Nat) : castNat (m + n) = add (castNat m : K) (castNat n) := by
  induction n with
  | zero => simp [castNat, add_zero]
  | succ n ih =>
    rw [Nat.add_succ, castNat, ih, castNat, add_assoc]

theorem castNat_mul (m n : Nat) : castNat (m * n) = mul (castNat m : K) (castNat n) := by
  induction n with
  | zero => simp [castNat, mul_zero]
  | succ n ih =>
    rw [Nat.mul_succ, castNat_add, ih, castNat, left_distrib, mul_one]

theorem castNat_pos {n : Nat} (h : 0 < n) : lt (zero : K) (castNat n) := by
  induction n with
  | zero => exact absurd h (Nat.lt_irrefl 0)
  | succ n ih =>
    cases n with
    | zero => simp [castNat, zero_add, zero_lt_one]
    | succ m =>
      rw [castNat]
      exact add_pos (ih (Nat.succ_pos m)) zero_lt_one

theorem castNat_lt {m n : Nat} (h : m < n) : lt (castNat m : K) (castNat n) := by
  have ⟨k, hk⟩ : ∃ k, n = m + (k + 1) := ⟨n - m - 1, by omega⟩
  rw [hk, castNat_add]
  have hpos : lt (zero : K) (castNat (k + 1)) := castNat_pos (Nat.succ_pos k)
  have h1 := add_lt_add_left zero (castNat (k + 1)) (castNat m) hpos
  rw [add_zero] at h1
  exact h1

/-- Canonical embedding of `Int` into `K`. -/
def castInt : Int → K
  | Int.ofNat n => castNat n
  | Int.negSucc n => neg (castNat (n + 1))

theorem castInt_zero : castInt (0 : Int) = (zero : K) := rfl

theorem castInt_one : castInt (1 : Int) = (one : K) := by
  change add zero one = one; exact zero_add one

theorem castInt_neg (a : Int) : castInt (-a) = neg (castInt a : K) := by
  cases a with
  | ofNat n =>
    cases n with
    | zero => exact neg_zero.symm
    | succ m => rfl
  | negSucc n =>
    change castNat (n + 1) = neg (neg (castNat (n + 1)))
    exact (neg_neg _).symm

theorem castInt_ofNat_add (m n : Nat) :
    castInt ((m : Int) + (n : Int)) = add (castNat m : K) (castNat n) := by
  change castNat (m + n) = add (castNat m) (castNat n)
  exact castNat_add m n

theorem castInt_sub_ofNat (m n : Nat) :
    castInt ((m : Int) - (n : Int)) = sub (castNat m : K) (castNat n) := by
  by_cases h : n ≤ m
  · have ⟨k, hk⟩ : ∃ k, m = n + k := ⟨m - n, by omega⟩
    have hInt : (m : Int) - (n : Int) = (k : Int) := by omega
    rw [hInt]
    change castNat k = sub (castNat m) (castNat n)
    rw [hk, castNat_add]
    unfold sub
    rw [add_comm (castNat n) (castNat k), add_assoc, add_neg_cancel, add_zero]
  · have ⟨k, hk⟩ : ∃ k, n = m + (k + 1) := ⟨n - m - 1, by omega⟩
    have hInt : (m : Int) - (n : Int) = Int.negSucc k := by omega
    rw [hInt]
    change neg (castNat (k + 1)) = sub (castNat m) (castNat n)
    rw [hk, castNat_add m (k + 1)]
    unfold sub
    rw [neg_add, ← add_assoc, add_neg_cancel, zero_add]

theorem castInt_add (a b : Int) : castInt (a + b) = add (castInt a : K) (castInt b) := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact castInt_ofNat_add m n
    | negSucc n =>
      have h : Int.ofNat m + Int.negSucc n = (m : Int) - ((n + 1 : Nat) : Int) := by
        simp [Int.negSucc_eq]; omega
      rw [h, castInt_sub_ofNat]; rfl
  | negSucc m =>
    cases b with
    | ofNat n =>
      have h : Int.negSucc m + Int.ofNat n = (n : Int) - ((m + 1 : Nat) : Int) := by
        simp [Int.negSucc_eq]; omega
      rw [h, castInt_sub_ofNat]; unfold sub; rw [add_comm]; rfl
    | negSucc n =>
      have h : Int.negSucc m + Int.negSucc n = -(((m + 1) + (n + 1) : Nat) : Int) := by
        simp [Int.negSucc_eq]; omega
      rw [h, castInt_neg]
      change neg (castNat ((m + 1) + (n + 1))) = add (neg (castNat (m + 1))) (neg (castNat (n + 1)))
      rw [castNat_add, neg_add]

theorem castInt_sub (a b : Int) : castInt (a - b) = sub (castInt a : K) (castInt b) := by
  have h : a - b = a + (-b) := by omega
  rw [h, castInt_add, castInt_neg]; rfl

theorem castInt_mul (a b : Int) : castInt (a * b) = mul (castInt a : K) (castInt b) := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact castNat_mul m n
    | negSucc n =>
      have h : Int.ofNat m * Int.negSucc n = -(((m * (n + 1)) : Nat) : Int) := by
        change (m : Int) * (-((n + 1 : Nat) : Int)) = _
        rw [Int.mul_neg, Int.natCast_mul]
      rw [h, castInt_neg]
      change neg (castNat (m * (n + 1))) = mul (castNat m) (neg (castNat (n + 1)))
      rw [castNat_mul, mul_neg]
  | negSucc m =>
    cases b with
    | ofNat n =>
      have h : Int.negSucc m * Int.ofNat n = -((((m + 1) * n) : Nat) : Int) := by
        change (-((m + 1 : Nat) : Int)) * (n : Int) = _
        rw [Int.neg_mul, Int.natCast_mul]
      rw [h, castInt_neg]
      change neg (castNat ((m + 1) * n)) = mul (neg (castNat (m + 1))) (castNat n)
      rw [castNat_mul, neg_mul]
    | negSucc n =>
      have h : Int.negSucc m * Int.negSucc n = Int.ofNat ((m + 1) * (n + 1)) := by
        change (-((m + 1 : Nat) : Int)) * (-((n + 1 : Nat) : Int)) = _
        rw [Int.neg_mul_neg, ← Int.natCast_mul]; rfl
      rw [h]
      change castNat ((m + 1) * (n + 1)) = mul (neg (castNat (m + 1))) (neg (castNat (n + 1)))
      rw [castNat_mul, neg_mul_neg]

theorem castInt_pos {a : Int} (h : 0 < a) : lt (zero : K) (castInt a) := by
  cases a with
  | ofNat n => exact castNat_pos (Int.ofNat_lt.mp h)
  | negSucc n => exact absurd h (by simp [Int.negSucc_eq]; omega)

theorem castInt_neg_lt_zero {a : Int} (h : a < 0) : lt (castInt a : K) zero := by
  have hpos : 0 < -a := by omega
  have h1 : lt (zero : K) (castInt (-a)) := castInt_pos hpos
  rw [castInt_neg] at h1
  exact lt_zero_of_neg_pos h1

theorem castInt_ne_zero {a : Int} (h : a ≠ 0) : (castInt a : K) ≠ zero := by
  intro heq
  by_cases hp : 0 < a
  · have hlt := castInt_pos (K := K) hp; rw [heq] at hlt; exact lt_irrefl zero hlt
  · have hn : a < 0 := by omega
    have hlt := castInt_neg_lt_zero (K := K) hn; rw [heq] at hlt; exact lt_irrefl zero hlt

end OrderedDomain

/-! ## Section 3: Polynomial evaluation over `K` and `Complex K` -/

section PolyEval

variable {K : Type u} [OrderedDomain K]

open OrderedDomain

/-- Evaluate a polynomial with coefficients in `K` at `x : K`. -/
def evalK : List K → K → K
  | [], _ => zero
  | a :: rest, x => add a (mul x (evalK rest x))

/-- Evaluate an integer polynomial in `K`. -/
def evalIntK (p : List Int) (x : K) : K :=
  evalK (p.map castInt) x

theorem evalIntK_nil (x : K) : evalIntK [] x = zero := rfl

theorem evalIntK_cons (a : Int) (p : List Int) (x : K) :
    evalIntK (a :: p) x = add (castInt a) (mul x (evalIntK p x)) := rfl

theorem evalIntK_trimAux (p : List Int) (x : K) :
    evalIntK (polyTrimAux p) x = evalIntK p x := by
  induction p with
  | nil => rfl
  | cons a rest ih =>
    simp only [polyTrimAux]
    cases h : polyTrimAux rest with
    | nil =>
      rw [h] at ih
      by_cases ha : a == 0
      · simp only [ha, ↓reduceIte]
        have ha0 : a = 0 := beq_iff_eq.mp ha
        rw [evalIntK_nil, evalIntK_cons, ha0, castInt_zero, ← ih, evalIntK_nil, mul_zero, add_zero]
      · simp only [ha, Bool.false_eq_true, ↓reduceIte]
        rw [evalIntK_cons, evalIntK_cons, evalIntK_nil, ← ih, evalIntK_nil]
    | cons b bs =>
      rw [h] at ih
      rw [evalIntK_cons, ih, evalIntK_cons]

theorem evalIntK_trim (p : List Int) (x : K) :
    evalIntK (polyTrim p) x = evalIntK p x :=
  evalIntK_trimAux p x

theorem evalIntK_add (p q : List Int) (x : K) :
    evalIntK (polyAdd p q) x = add (evalIntK p x) (evalIntK q x) := by
  induction p generalizing q with
  | nil => rw [polyAdd, evalIntK_nil, zero_add]
  | cons a ps ih =>
    cases q with
    | nil => rw [polyAdd, evalIntK_nil, add_zero]
    | cons b qs =>
      rw [polyAdd, evalIntK_cons, evalIntK_cons, evalIntK_cons, ih, castInt_add, left_distrib]
      rw [add_assoc, ← add_assoc (castInt b), add_comm (castInt b) (mul x (evalIntK ps x)),
          add_assoc, ← add_assoc]

theorem evalIntK_scale (c : Int) (p : List Int) (x : K) :
    evalIntK (polyScale c p) x = mul (castInt c) (evalIntK p x) := by
  induction p with
  | nil => rw [polyScale, List.map_nil, evalIntK_nil, mul_zero]
  | cons a ps ih =>
    rw [polyScale, List.map_cons, evalIntK_cons, evalIntK_cons, castInt_mul, left_distrib]
    change add (mul (castInt c) (castInt a)) (mul x (evalIntK (polyScale c ps) x)) = _
    rw [ih, ← mul_assoc, mul_comm x (castInt c), mul_assoc]

theorem evalIntK_mul (p q : List Int) (x : K) :
    evalIntK (polyMul p q) x = mul (evalIntK p x) (evalIntK q x) := by
  induction p with
  | nil => rw [polyMul, evalIntK_nil, zero_mul]
  | cons a ps ih =>
    rw [polyMul, evalIntK_add, evalIntK_scale, evalIntK_cons, castInt_zero, zero_add,
        ih, evalIntK_cons, right_distrib, mul_assoc]

/-- Product `∏_{r ∈ roots} (x - r)` in `K`. -/
def prodLinear : List K → K → K
  | [], _ => one
  | r :: rs, x => mul (sub x r) (prodLinear rs x)

/-- Formal polynomial operations over `K`. -/
def polyAddK : List K → List K → List K
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => add a b :: polyAddK p q

def polyNegK (p : List K) : List K := p.map neg

def polySubK (p q : List K) : List K := polyAddK p (polyNegK q)

def polyScaleK (c : K) (p : List K) : List K := p.map (mul c)

def polyMulK : List K → List K → List K
  | [], _ => []
  | a :: p, q => polyAddK (polyScaleK a q) (zero :: polyMulK p q)

def polyFromRoots : List K → List K
  | [] => [one]
  | r :: rs => polyMulK [neg r, one] (polyFromRoots rs)

theorem evalK_add (p q : List K) (x : K) :
    evalK (polyAddK p q) x = add (evalK p x) (evalK q x) := by
  induction p generalizing q with
  | nil => rw [polyAddK, evalK, zero_add]
  | cons a ps ih =>
    cases q with
    | nil => rw [polyAddK, evalK, add_zero]
    | cons b qs =>
      rw [polyAddK, evalK, evalK, evalK, ih, left_distrib]
      rw [add_assoc, ← add_assoc b, add_comm b (mul x (evalK ps x)), add_assoc, ← add_assoc]

theorem evalK_neg (p : List K) (x : K) :
    evalK (polyNegK p) x = neg (evalK p x) := by
  induction p with
  | nil => rw [polyNegK, List.map_nil, evalK, neg_zero]
  | cons a ps ih =>
    rw [polyNegK, List.map_cons, evalK, evalK]
    change add (neg a) (mul x (evalK (polyNegK ps) x)) = neg (add a (mul x (evalK ps x)))
    rw [ih, mul_neg, neg_add]

theorem evalK_sub (p q : List K) (x : K) :
    evalK (polySubK p q) x = sub (evalK p x) (evalK q x) := by
  rw [polySubK, evalK_add, evalK_neg]; rfl

theorem evalK_scale (c : K) (p : List K) (x : K) :
    evalK (polyScaleK c p) x = mul c (evalK p x) := by
  induction p with
  | nil => rw [polyScaleK, List.map_nil, evalK, mul_zero]
  | cons a ps ih =>
    rw [polyScaleK, List.map_cons, evalK, evalK, left_distrib]
    change add (mul c a) (mul x (evalK (polyScaleK c ps) x)) = _
    rw [ih, ← mul_assoc, mul_comm x c, mul_assoc]

theorem evalK_mul (p q : List K) (x : K) :
    evalK (polyMulK p q) x = mul (evalK p x) (evalK q x) := by
  induction p with
  | nil => rw [polyMulK, evalK, zero_mul]
  | cons a ps ih =>
    rw [polyMulK, evalK_add, evalK_scale, evalK, zero_add, ih, evalK, right_distrib, mul_assoc]

theorem evalK_polyFromRoots (roots : List K) (x : K) :
    evalK (polyFromRoots roots) x = prodLinear roots x := by
  induction roots with
  | nil =>
    simp only [polyFromRoots, evalK, prodLinear, mul_zero, add_zero]
  | cons r rs ih =>
    rw [polyFromRoots, evalK_mul, ih, prodLinear]
    simp only [evalK, mul_zero, add_zero, mul_one]
    rw [add_comm]; rfl

/-! ### Complexification `Complex K` -/

structure Complex (K : Type u) where
  re : K
  im : K

namespace Complex

def zeroC : Complex K := ⟨zero, zero⟩
def oneC : Complex K := ⟨one, zero⟩
def ofReal (x : K) : Complex K := ⟨x, zero⟩

def addC (z w : Complex K) : Complex K := ⟨add z.re w.re, add z.im w.im⟩
def negC (z : Complex K) : Complex K := ⟨neg z.re, neg z.im⟩
def subC (z w : Complex K) : Complex K := addC z (negC w)
def mulC (z w : Complex K) : Complex K :=
  ⟨sub (mul z.re w.re) (mul z.im w.im), add (mul z.re w.im) (mul z.im w.re)⟩

def powC (z : Complex K) : Nat → Complex K
  | 0 => oneC
  | n + 1 => mulC z (powC z n)

theorem ofReal_add (a b : K) : addC (ofReal a) (ofReal b) = ofReal (add a b) := by
  simp only [addC, ofReal, add_zero]

theorem ofReal_mul (a b : K) : mulC (ofReal a) (ofReal b) = ofReal (mul a b) := by
  simp only [mulC, ofReal, mul_zero, zero_mul, sub_zero, add_zero]

theorem addC_assoc (a b c : Complex K) : addC (addC a b) c = addC a (addC b c) := by
  simp only [addC, add_assoc]

theorem addC_comm (a b : Complex K) : addC a b = addC b a := by
  simp only [addC, add_comm]

theorem zeroC_add (a : Complex K) : addC zeroC a = a := by
  cases a; simp only [addC, zeroC, zero_add]

theorem addC_zero (a : Complex K) : addC a zeroC = a := by
  cases a; simp only [addC, zeroC, add_zero]

theorem mulC_zero (a : Complex K) : mulC a zeroC = zeroC := by
  simp only [mulC, zeroC, mul_zero, sub_self, add_zero]

theorem zeroC_mul (a : Complex K) : mulC zeroC a = zeroC := by
  simp only [mulC, zeroC, zero_mul, sub_self, add_zero]

theorem oneC_mul (a : Complex K) : mulC oneC a = a := by
  cases a; simp only [mulC, oneC, one_mul, zero_mul, sub_zero, add_zero]

theorem mulC_one (a : Complex K) : mulC a oneC = a := by
  cases a; simp only [mulC, oneC, mul_one, mul_zero, sub_zero, zero_add]

theorem mulC_comm (a b : Complex K) : mulC a b = mulC b a := by
  simp only [mulC, mul_comm, add_comm]

theorem left_distribC (a b c : Complex K) : mulC a (addC b c) = addC (mulC a b) (mulC a c) := by
  simp only [mulC, addC, sub, left_distrib, neg_add]
  congr 1
  · rw [add_assoc, ← add_assoc (mul a.re c.re), add_comm (mul a.re c.re), add_assoc, ← add_assoc]
  · rw [add_assoc, ← add_assoc (mul a.re c.im), add_comm (mul a.re c.im), add_assoc, ← add_assoc]

theorem right_distribC (a b c : Complex K) : mulC (addC a b) c = addC (mulC a c) (mulC b c) := by
  rw [mulC_comm, left_distribC, mulC_comm c a, mulC_comm c b]

theorem mulC_assoc (a b c : Complex K) : mulC (mulC a b) c = mulC a (mulC b c) := by
  simp only [mulC, sub, left_distrib, right_distrib, mul_neg, neg_mul, neg_add, mul_assoc]
  congr 1
  · rw [add_assoc, ← add_assoc (neg (mul a.im (mul b.im c.re))),
        add_comm (neg (mul a.im (mul b.im c.re))), add_assoc,
        add_comm (neg (mul a.im (mul b.re c.im))), ← add_assoc]
  · rw [add_assoc, ← add_assoc (neg (mul a.im (mul b.im c.im))),
        add_comm (neg (mul a.im (mul b.im c.im))), add_assoc,
        ← add_assoc (mul a.re (mul b.re c.im)),
        add_comm (mul a.im (mul b.re c.re)) (neg (mul a.im (mul b.im c.im)))]

/-- Norm squared `a^2 + b^2` is multiplicative: `|z * w|^2 = |z|^2 * |w|^2`. -/
def normSq (z : Complex K) : K := add (mul z.re z.re) (mul z.im z.im)

private theorem normSq_cancel_helper (A B C D X : K) :
    add (add (add A (neg X)) (add (neg X) B)) (add (add C X) (add X D))
    = add (add A C) (add D B) := by
  have h1 : add (add A (neg X)) (add (neg X) B) = add (add A (add (neg X) (neg X))) B := by
    rw [add_assoc A (neg X), ← add_assoc (neg X) (neg X) B, ← add_assoc A]
  have h2 : add (add C X) (add X D) = add C (add (add X X) D) := by
    rw [add_assoc C X, ← add_assoc X X D]
  rw [h1, h2]
  calc add (add (add A (add (neg X) (neg X))) B) (add C (add (add X X) D))
      = add (add A (add (neg X) (neg X))) (add B (add C (add (add X X) D))) :=
          add_assoc (add A (add (neg X) (neg X))) B _
    _ = add (add A (add (neg X) (neg X))) (add C (add B (add (add X X) D))) := by
          congr 1; rw [← add_assoc B C, add_comm B C, add_assoc C B]
    _ = add (add A C) (add (add (neg X) (neg X)) (add B (add (add X X) D))) := by
          rw [← add_assoc (add A (add (neg X) (neg X))) C, add_assoc A (add (neg X) (neg X)) C,
              add_comm (add (neg X) (neg X)) C, ← add_assoc A C, add_assoc (add A C)]
    _ = add (add A C) (add (add (add (neg X) (neg X)) (add X X)) (add D B)) := by
          congr 1
          rw [add_comm B (add (add X X) D), ← add_assoc (add (neg X) (neg X)) (add (add X X) D) B,
              ← add_assoc (add (neg X) (neg X)) (add X X) D, add_assoc _ D B]
    _ = add (add A C) (add zero (add D B)) := by
          have hz : add (add (neg X) (neg X)) (add X X) = zero := by
            rw [← neg_add, neg_add_cancel]
          rw [hz]
    _ = add (add A C) (add D B) := by rw [zero_add]

theorem normSq_mul (z w : Complex K) : normSq (mulC z w) = mul (normSq z) (normSq w) := by
  simp only [normSq, mulC, sub, left_distrib, right_distrib, mul_neg, neg_mul, neg_add, neg_neg]
  have hcross1 : mul (mul z.re w.re) (mul z.im w.im) = mul (mul z.re w.im) (mul z.im w.re) := by
    rw [mul_assoc, ← mul_assoc w.re, mul_comm w.re z.im, mul_assoc z.im,
        mul_comm w.re w.im, ← mul_assoc z.im, mul_comm z.im w.im, mul_assoc w.im, ← mul_assoc]
  have hcross2 : mul (mul z.im w.im) (mul z.re w.re) = mul (mul z.re w.im) (mul z.im w.re) := by
    rw [mul_comm, hcross1]
  have hcross3 : mul (mul z.im w.re) (mul z.re w.im) = mul (mul z.re w.im) (mul z.im w.re) := by
    rw [mul_comm]
  rw [hcross1, hcross2, hcross3, normSq_cancel_helper]
  have hA : mul (mul z.re w.re) (mul z.re w.re) = mul (mul z.re z.re) (mul w.re w.re) := by
    rw [mul_assoc, ← mul_assoc w.re, mul_comm w.re z.re, mul_assoc, ← mul_assoc]
  have hC : mul (mul z.re w.im) (mul z.re w.im) = mul (mul z.re z.re) (mul w.im w.im) := by
    rw [mul_assoc, ← mul_assoc w.im, mul_comm w.im z.re, mul_assoc, ← mul_assoc]
  have hD : mul (mul z.im w.re) (mul z.im w.re) = mul (mul z.im z.im) (mul w.re w.re) := by
    rw [mul_assoc, ← mul_assoc w.re, mul_comm w.re z.im, mul_assoc, ← mul_assoc]
  have hB : mul (mul z.im w.im) (mul z.im w.im) = mul (mul z.im z.im) (mul w.im w.im) := by
    rw [mul_assoc, ← mul_assoc w.im, mul_comm w.im z.im, mul_assoc, ← mul_assoc]
  rw [hA, hC, hD, hB]
  rw [add_assoc (mul (mul z.re z.re) (mul w.re w.re)),
      ← add_assoc (mul (mul z.re z.re) (mul w.im w.im)),
      add_comm (mul (mul z.re z.re) (mul w.im w.im)) (mul (mul z.im z.im) (mul w.re w.re)),
      add_assoc (mul (mul z.im z.im) (mul w.re w.re)), ← add_assoc]

theorem mulC_eq_zero {z w : Complex K} (h : mulC z w = zeroC) : z = zeroC ∨ w = zeroC := by
  have hn : normSq (mulC z w) = zero := by
    rw [h]; simp only [normSq, zeroC, mul_zero, add_zero]
  rw [normSq_mul] at hn
  rcases mul_eq_zero hn with hz | hw
  · have ⟨h1, h2⟩ := sum_sq_eq_zero hz
    left; cases z; simp_all [zeroC]
  · have ⟨h1, h2⟩ := sum_sq_eq_zero hw
    right; cases w; simp_all [zeroC]

theorem powC_eq_zero {z : Complex K} {n : Nat} (h : powC z n = zeroC) : z = zeroC := by
  induction n with
  | zero =>
    have h1 : (one : K) = zero := congrArg Complex.re h
    have hlt := zero_lt_one (K := K)
    rw [h1] at hlt; exact absurd hlt (lt_irrefl zero)
  | succ n ih =>
    rcases mulC_eq_zero h with hz | hpn
    · exact hz
    · exact ih hpn

def evalIntC (p : List Int) (z : Complex K) : Complex K :=
  match p with
  | [] => zeroC
  | a :: rest => addC (ofReal (castInt a)) (mulC z (evalIntC rest z))

theorem evalIntC_add (p q : List Int) (z : Complex K) :
    evalIntC (polyAdd p q) z = addC (evalIntC p z) (evalIntC q z) := by
  induction p generalizing q with
  | nil => rw [polyAdd, evalIntC, zeroC_add]
  | cons a ps ih =>
    cases q with
    | nil => rw [polyAdd, evalIntC, addC_zero]
    | cons b qs =>
      rw [polyAdd, evalIntC, evalIntC, evalIntC, ih, castInt_add, ← ofReal_add, left_distribC]
      rw [addC_assoc, ← addC_assoc (ofReal (castInt b)), addC_comm (ofReal (castInt b)),
          addC_assoc, ← addC_assoc]

theorem evalIntC_scale (c : Int) (p : List Int) (z : Complex K) :
    evalIntC (polyScale c p) z = mulC (ofReal (castInt c)) (evalIntC p z) := by
  induction p with
  | nil => rw [polyScale, List.map_nil, evalIntC, mulC_zero]
  | cons a ps ih =>
    rw [polyScale, List.map_cons, evalIntC, evalIntC, castInt_mul, ← ofReal_mul, left_distribC]
    change addC (mulC (ofReal (castInt c)) (ofReal (castInt a)))
                (mulC z (evalIntC (polyScale c ps) z)) = _
    rw [ih, ← mulC_assoc, mulC_comm z (ofReal (castInt c)), mulC_assoc]

theorem evalIntC_mul (p q : List Int) (z : Complex K) :
    evalIntC (polyMul p q) z = mulC (evalIntC p z) (evalIntC q z) := by
  induction p with
  | nil => rw [polyMul, evalIntC, zeroC_mul]
  | cons a ps ih =>
    rw [polyMul, evalIntC_add, evalIntC_scale, evalIntC, castInt_zero]
    change addC (mulC (ofReal (castInt a)) (evalIntC q z))
                (addC zeroC (mulC z (evalIntC (polyMul ps q) z))) = _
    rw [zeroC_add, ih, evalIntC, right_distribC, mulC_assoc]

theorem evalIntC_pow (p : List Int) (n : Nat) (z : Complex K) :
    evalIntC (polyPow p n) z = powC (evalIntC p z) n := by
  induction n with
  | zero =>
    simp only [polyPow, evalIntC, castInt_one, powC, mulC_zero, addC_zero]; rfl
  | succ n ih =>
    rw [polyPow, evalIntC_mul, ih, powC]

theorem evalIntC_ofReal (p : List Int) (x : K) :
    evalIntC p (ofReal x) = ofReal (evalIntK p x) := by
  induction p with
  | nil => rfl
  | cons a rest ih =>
    rw [evalIntC, ih, ofReal_mul, ofReal_add]; rfl

def prodLinearC : List (Complex K) → Complex K → Complex K
  | [], _ => oneC
  | r :: rs, z => mulC (subC z r) (prodLinearC rs z)

theorem prodLinearC_ofReal_all (roots : List (Complex K)) (hreal : ∀ w ∈ roots, w.im = zero)
    (x : K) :
    prodLinearC roots (ofReal x) = ofReal (prodLinear (roots.map Complex.re) x) := by
  induction roots with
  | nil => rfl
  | cons w ws ih =>
    have hw : w.im = zero := hreal w (List.mem_cons_self ..)
    have hws : ∀ u ∈ ws, u.im = zero := fun u hu => hreal u (List.mem_cons_of_mem w hu)
    rw [prodLinearC, ih hws, List.map_cons, prodLinear]
    have hsub : subC (ofReal x) w = ofReal (sub x w.re) := by
      cases w; simp_all [subC, addC, negC, ofReal, sub, neg_zero, add_zero]
    rw [hsub, ofReal_mul]

/-- Hypothesis verification: every complex zero of `∑_{k=0}^{11} f_{11}(k) z^k` is
    equal to `-1` (hence real and strictly negative). -/
theorem genPoly_f11_zeros_real_neg (z : Complex K)
    (h : evalIntC (genPoly f11 11) z = zeroC) :
    z.im = zero ∧ lt z.re zero := by
  rw [genPoly_f11_eq, evalIntC_pow] at h
  have h1 : evalIntC [1, 1] z = zeroC := powC_eq_zero h
  rw [evalIntC, evalIntC, evalIntC, mulC_zero, addC_zero, castInt_one] at h1
  change addC oneC (mulC z oneC) = zeroC at h1
  rw [mulC_one] at h1
  have hre : add one z.re = zero := congrArg Complex.re h1
  have him : add zero z.im = zero := congrArg Complex.im h1
  rw [zero_add] at him
  have hzre : z.re = neg one := (neg_eq_of_add_eq_zero hre).symm
  refine ⟨him, ?_⟩
  rw [hzre]
  apply lt_zero_of_neg_pos
  rw [neg_neg]
  exact zero_lt_one

end Complex

/-! ## Section 4: Synthetic division, coefficient uniqueness, and root extraction -/

/-- All coefficients of a list polynomial are zero. -/
def allZero : List K → Prop
  | [] => True
  | a :: rest => a = zero ∧ allZero rest

/-- `i`-th coefficient of a list polynomial (`zero` if out of bounds). -/
def coeffK : List K → Nat → K
  | [], _ => zero
  | a :: _, 0 => a
  | _ :: rest, i + 1 => coeffK rest i

theorem coeffK_eq_zero_of_allZero {p : List K} (h : allZero p) (i : Nat) :
    coeffK p i = zero := by
  induction p generalizing i with
  | nil => rfl
  | cons a rest ih =>
    cases i with
    | zero => exact h.1
    | succ i => exact ih h.2 i

theorem evalK_eq_zero_of_allZero {p : List K} (h : allZero p) (x : K) :
    evalK p x = zero := by
  induction p with
  | nil => rfl
  | cons a rest ih =>
    rw [evalK, h.1, ih h.2, mul_zero, add_zero]

/-- Horner / synthetic division of `p` by `(z - a)`: returns `(quotient, remainder)`. -/
def divLinear : List K → K → List K × K
  | [], _ => ([], zero)
  | [c], _ => ([], c)
  | c :: d :: rest, a =>
    let qr := divLinear (d :: rest) a
    (qr.2 :: qr.1, add c (mul a qr.2))

private theorem divLinear_rearrange (c U V W : K) :
    add c (add U V) = add (add (add V (neg W)) U) (add c W) := by
  calc add c (add U V)
      = add (add V U) (add c zero) := by rw [add_zero, add_comm U V, add_comm]
    _ = add (add V U) (add c (add (neg W) W)) := by rw [neg_add_cancel]
    _ = add (add V U) (add (neg W) (add c W)) := by
          congr 1; rw [← add_assoc c (neg W) W, add_comm c (neg W), add_assoc (neg W) c W]
    _ = add (add (add V (neg W)) U) (add c W) := by
          rw [← add_assoc (add V U) (neg W), add_assoc V U (neg W),
              add_comm U (neg W), ← add_assoc V (neg W) U]

theorem divLinear_eval (p : List K) (a x : K) :
    evalK p x = add (mul (sub x a) (evalK (divLinear p a).1 x)) (divLinear p a).2 := by
  match p with
  | [] => simp only [divLinear, evalK, mul_zero, add_zero]
  | [c] => simp only [divLinear, evalK, mul_zero, add_zero, zero_add]
  | c :: d :: rest =>
    have ih := divLinear_eval (d :: rest) a x
    simp only [divLinear, evalK]
    have h1 : mul (sub x a) (add (divLinear (d :: rest) a).2 (mul x (evalK (divLinear (d :: rest) a).1 x))) =
        add (add (mul x (divLinear (d :: rest) a).2) (neg (mul a (divLinear (d :: rest) a).2)))
            (mul x (mul (sub x a) (evalK (divLinear (d :: rest) a).1 x))) := by
      rw [left_distrib]
      congr 1
      · unfold sub; rw [right_distrib, neg_mul]
      · rw [← mul_assoc, mul_comm (sub x a) x, mul_assoc]
    rw [h1]
    change add c (mul x (evalK (d :: rest) x)) = _
    rw [ih, left_distrib]
    exact divLinear_rearrange c _ _ _

theorem divLinear_rem (p : List K) (a : K) : (divLinear p a).2 = evalK p a := by
  have h := divLinear_eval p a a
  rw [sub_self, zero_mul, zero_add] at h
  exact h.symm

theorem divLinear_length (c : K) (rest : List K) (a : K) :
    (divLinear (c :: rest) a).1.length = rest.length := by
  induction rest generalizing c with
  | nil => rfl
  | cons d ds ih =>
    simp only [divLinear, List.length_cons]
    exact congrArg Nat.succ (ih d)

theorem divLinear_allZero (p : List K) (a : K)
    (hq : allZero (divLinear p a).1) (hr : (divLinear p a).2 = zero) :
    allZero p := by
  match p with
  | [] => trivial
  | [c] => exact ⟨hr, trivial⟩
  | c :: d :: rest =>
    simp only [divLinear] at hq hr
    have hrem : (divLinear (d :: rest) a).2 = zero := hq.1
    have hqrest : allZero (divLinear (d :: rest) a).1 := hq.2
    have hc : c = zero := by
      rw [hrem, mul_zero, add_zero] at hr; exact hr
    exact ⟨hc, divLinear_allZero (d :: rest) a hqrest hrem⟩

/-- Any polynomial vanishing on `{m, m+1, m+2, ...}` has all coefficients zero. -/
theorem allZero_of_eval_nat_zero :
    ∀ (n : Nat) (p : List K), p.length ≤ n →
    ∀ (m : Nat), (∀ k : Nat, evalK p (castNat (m + k)) = zero) → allZero p
  | 0, [], _, _, _ => trivial
  | 0, _ :: _, hlen, _, _ => absurd hlen (by simp)
  | n + 1, [], _, _, _ => trivial
  | n + 1, c :: rest, hlen, m, hzero => by
    have hrlen : rest.length ≤ n := Nat.le_of_succ_le_succ hlen
    have hrem : (divLinear (c :: rest) (castNat m)).2 = zero := by
      rw [divLinear_rem]
      have h0 := hzero 0
      rw [Nat.add_zero] at h0
      exact h0
    have hqlen : (divLinear (c :: rest) (castNat m)).1.length ≤ n := by
      rw [divLinear_length]; exact hrlen
    have hqzero : ∀ k : Nat, evalK (divLinear (c :: rest) (castNat m)).1 (castNat (m + 1 + k)) = zero := by
      intro k
      have hk := hzero (1 + k)
      rw [← Nat.add_assoc] at hk
      rw [divLinear_eval (c :: rest) (castNat m), hrem, add_zero] at hk
      rcases mul_eq_zero hk with hdiff | hqk
      · have heq := eq_of_sub_eq_zero hdiff
        have hlt : lt (castNat m : K) (castNat (m + 1 + k)) := castNat_lt (by omega)
        rw [heq] at hlt
        exact absurd hlt (lt_irrefl _)
      · exact hqk
    have hqall := allZero_of_eval_nat_zero n (divLinear (c :: rest) (castNat m)).1 hqlen (m + 1) hqzero
    exact divLinear_allZero (c :: rest) (castNat m) hqall hrem

theorem coeffK_add (p q : List K) (i : Nat) :
    coeffK (polyAddK p q) i = add (coeffK p i) (coeffK q i) := by
  induction p generalizing q i with
  | nil => rw [polyAddK, coeffK, zero_add]
  | cons a ps ih =>
    cases q with
    | nil => rw [polyAddK, coeffK, add_zero]
    | cons b qs =>
      cases i with
      | zero => rfl
      | succ i => exact ih qs i

theorem coeffK_neg (p : List K) (i : Nat) :
    coeffK (polyNegK p) i = neg (coeffK p i) := by
  induction p generalizing i with
  | nil => rw [polyNegK, List.map_nil, coeffK, neg_zero]
  | cons a ps ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

theorem coeffK_sub (p q : List K) (i : Nat) :
    coeffK (polySubK p q) i = sub (coeffK p i) (coeffK q i) := by
  rw [polySubK, coeffK_add, coeffK_neg]; rfl

theorem coeffK_scale (c : K) (p : List K) (i : Nat) :
    coeffK (polyScaleK c p) i = mul c (coeffK p i) := by
  induction p generalizing i with
  | nil => rw [polyScaleK, List.map_nil, coeffK, mul_zero]
  | cons a ps ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

/-- If two polynomials agree on all `castNat k`, they have identical coefficients and agree everywhere. -/
theorem coeffK_eq_of_eval_nat_eq {p q : List K}
    (h : ∀ k : Nat, evalK p (castNat k) = evalK q (castNat k)) :
    ∀ i : Nat, coeffK p i = coeffK q i := by
  have hall : allZero (polySubK p q) := by
    apply allZero_of_eval_nat_zero (polySubK p q).length (polySubK p q) (Nat.le_refl _) 0
    intro k
    rw [Nat.zero_add, evalK_sub, h k, sub_self]
  intro i
  have hi := coeffK_eq_zero_of_allZero hall i
  rw [coeffK_sub] at hi
  exact eq_of_sub_eq_zero hi

theorem evalK_eq_of_eval_nat_eq {p q : List K}
    (h : ∀ k : Nat, evalK p (castNat k) = evalK q (castNat k)) (x : K) :
    evalK p x = evalK q x := by
  have hall : allZero (polySubK p q) := by
    apply allZero_of_eval_nat_zero (polySubK p q).length (polySubK p q) (Nat.le_refl _) 0
    intro k
    rw [Nat.zero_add, evalK_sub, h k, sub_self]
  have hx := evalK_eq_zero_of_allZero hall x
  rw [evalK_sub] at hx
  exact eq_of_sub_eq_zero hx

/-- Leading coefficient of `polyFromRoots roots` is `one` at index `roots.length`,
    and `zero` at all strictly larger indices. -/
theorem coeffK_polyFromRoots_gt :
    ∀ (roots : List K) (i : Nat), roots.length < i → coeffK (polyFromRoots roots) i = zero
  | [], 0, h => absurd h (Nat.lt_irrefl 0)
  | [], _ + 1, _ => rfl
  | r :: rs, i, h => by
    rw [polyFromRoots, polyMulK, polyMulK, polyMulK, coeffK_add]
    have h1 : coeffK (polyScaleK (neg r) (polyFromRoots rs)) i = zero := by
      rw [coeffK_scale, coeffK_polyFromRoots_gt rs i (by simp at h; omega), mul_zero]
    rw [h1, zero_add]
    cases i with
    | zero => simp at h
    | succ j =>
      change coeffK (polyAddK (polyScaleK one (polyFromRoots rs)) [zero]) j = zero
      rw [coeffK_add, coeffK_scale, one_mul, coeffK_polyFromRoots_gt rs j (by simp at h; omega)]
      cases j with
      | zero => simp at h
      | succ k => rw [coeffK, coeffK, add_zero]

theorem coeffK_polyFromRoots_eq :
    ∀ (roots : List K), coeffK (polyFromRoots roots) roots.length = one
  | [] => rfl
  | r :: rs => by
    rw [polyFromRoots, polyMulK, polyMulK, polyMulK, List.length_cons, coeffK_add]
    have h1 : coeffK (polyScaleK (neg r) (polyFromRoots rs)) (rs.length + 1) = zero := by
      rw [coeffK_scale, coeffK_polyFromRoots_gt rs (rs.length + 1) (Nat.lt_succ_self _), mul_zero]
    rw [h1, zero_add]
    change coeffK (polyAddK (polyScaleK one (polyFromRoots rs)) [zero]) rs.length = one
    rw [coeffK_add, coeffK_scale, one_mul, coeffK_polyFromRoots_eq rs]
    cases rs with
    | nil => exact add_zero one
    | cons _ _ => exact add_zero one

/-- If `prodLinear roots a = zero`, we can factor out one occurrence of `(x - a)`. -/
theorem prodLinear_factor_root (roots : List K) (a : K) (h : prodLinear roots a = zero) :
    ∃ roots' : List K, ∀ x : K, prodLinear roots x = mul (sub x a) (prodLinear roots' x) := by
  induction roots with
  | nil =>
    have hlt := zero_lt_one (K := K)
    rw [prodLinear] at h
    rw [h] at hlt
    exact absurd hlt (lt_irrefl zero)
  | cons r rs ih =>
    rw [prodLinear] at h
    rcases mul_eq_zero h with har | hrs
    · have ha : a = r := eq_of_sub_eq_zero har
      exact ⟨rs, fun x => by rw [ha]; rfl⟩
    · obtain ⟨rs', hrs'⟩ := ih hrs
      refine ⟨r :: rs', fun x => ?_⟩
      rw [prodLinear, prodLinear, hrs' x, ← mul_assoc, mul_comm (sub x r) (sub x a), mul_assoc]

/-! ## Section 5: The cubic discriminant identity and main disproof theorems -/

/-- Monic cubic discriminant in terms of elementary symmetric polynomials `(e1, e2, e3)`. -/
def monicCubicDisc (e1 e2 e3 : K) : K :=
  let c18 := castNat 18
  let c4 := castNat 4
  let c27 := castNat 27
  let t1 := mul c18 (mul e1 (mul e2 e3))
  let t2 := mul c4 (mul (mul e1 (mul e1 e1)) e3)
  let t3 := mul (mul e1 e1) (mul e2 e2)
  let t4 := mul c4 (mul e2 (mul e2 e2))
  let t5 := mul c27 (mul e3 e3)
  sub (sub (add (sub t1 t2) t3) t4) t5

/-- Discriminant of `a z^3 + b z^2 + c z + d`. -/
def cubicDisc (a b c d : K) : K :=
  let c18 := castNat 18
  let c4 := castNat 4
  let c27 := castNat 27
  let t1 := mul c18 (mul a (mul b (mul c d)))
  let t2 := mul c4 (mul (mul b (mul b b)) d)
  let t3 := mul (mul b b) (mul c c)
  let t4 := mul c4 (mul a (mul c (mul c c)))
  let t5 := mul c27 (mul (mul a a) (mul d d))
  sub (sub (add (sub t1 t2) t3) t4) t5

/-! ### 3-variable integer polynomials `(s, p, t)` for algebraic identity checking -/

private def evalSP (q : List (List Int)) (s p : K) : K :=
  match q with
  | [] => zero
  | row :: rest => add (evalIntK row s) (mul p (evalSP rest s p))

private def evalSPT (P : List (List (List Int))) (s p t : K) : K :=
  match P with
  | [] => zero
  | slice :: rest => add (evalSP slice s p) (mul t (evalSPT rest s p t))

private def addSP : List (List Int) → List (List Int) → List (List Int)
  | [], b => b
  | x :: xs, [] => x :: xs
  | x :: xs, y :: ys => polyAdd x y :: addSP xs ys

private def negSP (a : List (List Int)) : List (List Int) := a.map polyNeg

private def subSP (a b : List (List Int)) : List (List Int) := addSP a (negSP b)

private def scaleSP (c : List Int) (a : List (List Int)) : List (List Int) := a.map (polyMul c)

private def mulSP : List (List Int) → List (List Int) → List (List Int)
  | [], _ => []
  | x :: xs, b => addSP (scaleSP x b) ([] :: mulSP xs b)

private def addSPT : List (List (List Int)) → List (List (List Int)) → List (List (List Int))
  | [], b => b
  | x :: xs, [] => x :: xs
  | x :: xs, y :: ys => addSP x y :: addSPT xs ys

private def negSPT (a : List (List (List Int))) : List (List (List Int)) := a.map negSP

private def subSPT (a b : List (List (List Int))) : List (List (List Int)) := addSPT a (negSPT b)

private def scaleSPT (c : List (List Int)) (a : List (List (List Int))) : List (List (List Int)) :=
  a.map (mulSP c)

private def mulSPT : List (List (List Int)) → List (List (List Int)) → List (List (List Int))
  | [], _ => []
  | x :: xs, b => addSPT (scaleSPT x b) ([] :: mulSPT xs b)

private def trimSPGo : List (List Int) → List (List Int)
  | [] => []
  | x :: xs =>
    let x' := polyTrim x
    match trimSPGo xs with
    | [] => if x'.isEmpty then [] else [x']
    | r => x' :: r

private def trimSP (a : List (List Int)) : List (List Int) := trimSPGo a

private def trimSPTGo : List (List (List Int)) → List (List (List Int))
  | [] => []
  | x :: xs =>
    let x' := trimSP x
    match trimSPTGo xs with
    | [] => if x'.isEmpty then [] else [x']
    | r => x' :: r

private def trimSPT (a : List (List (List Int))) : List (List (List Int)) := trimSPTGo a

private theorem evalSP_add (a b : List (List Int)) (s p : K) :
    evalSP (addSP a b) s p = add (evalSP a s p) (evalSP b s p) := by
  induction a generalizing b with
  | nil => rw [addSP, evalSP, zero_add]
  | cons x xs ih =>
    cases b with
    | nil => rw [addSP, evalSP, add_zero]
    | cons y ys =>
      rw [addSP, evalSP, evalSP, evalSP, ih, evalIntK_add, left_distrib]
      rw [add_assoc, ← add_assoc (evalIntK y s), add_comm (evalIntK y s), add_assoc, ← add_assoc]

private theorem evalSP_neg (a : List (List Int)) (s p : K) :
    evalSP (negSP a) s p = neg (evalSP a s p) := by
  induction a with
  | nil => rw [negSP, List.map_nil, evalSP, neg_zero]
  | cons x xs ih =>
    rw [negSP, List.map_cons, evalSP, evalSP]
    have hneg : evalIntK (polyNeg x) s = neg (evalIntK x s) := by
      have h := evalIntK_scale (-1) x s
      have hmap : polyScale (-1) x = polyNeg x := by
        unfold polyScale polyNeg; congr 1; funext a; omega
      rw [hmap, castInt_neg, castInt_one, neg_mul, one_mul] at h
      exact h
    change add (evalIntK (polyNeg x) s) (mul p (evalSP (negSP xs) s p)) = _
    rw [hneg, ih, mul_neg, neg_add]

private theorem evalSP_sub (a b : List (List Int)) (s p : K) :
    evalSP (subSP a b) s p = sub (evalSP a s p) (evalSP b s p) := by
  rw [subSP, evalSP_add, evalSP_neg]; rfl

private theorem evalSP_scale (c : List Int) (a : List (List Int)) (s p : K) :
    evalSP (scaleSP c a) s p = mul (evalIntK c s) (evalSP a s p) := by
  induction a with
  | nil => rw [scaleSP, List.map_nil, evalSP, mul_zero]
  | cons x xs ih =>
    rw [scaleSP, List.map_cons, evalSP, evalSP, evalIntK_mul, left_distrib]
    change add (mul (evalIntK c s) (evalIntK x s)) (mul p (evalSP (scaleSP c xs) s p)) = _
    rw [ih, ← mul_assoc, mul_comm p (evalIntK c s), mul_assoc]

private theorem evalSP_mul (a b : List (List Int)) (s p : K) :
    evalSP (mulSP a b) s p = mul (evalSP a s p) (evalSP b s p) := by
  induction a with
  | nil => rw [mulSP, evalSP, zero_mul]
  | cons x xs ih =>
    rw [mulSP, evalSP_add, evalSP_scale, evalSP, evalIntK_nil, zero_add, ih, evalSP,
        right_distrib, mul_assoc]

private theorem evalSP_trim (a : List (List Int)) (s p : K) :
    evalSP (trimSP a) s p = evalSP a s p := by
  unfold trimSP
  induction a with
  | nil => rfl
  | cons x xs ih =>
    simp only [trimSPGo]
    cases h : trimSPGo xs with
    | nil =>
      rw [h] at ih
      by_cases hx : (polyTrim x).isEmpty
      · simp only [hx, ↓reduceIte]
        have hxnil : polyTrim x = [] := by
          cases hpx : polyTrim x with | nil => rfl | cons _ _ => simp [hpx] at hx
        rw [evalSP, evalSP, ← evalIntK_trim x s, hxnil, evalIntK_nil, ← ih, evalSP, mul_zero, add_zero]
      · simp only [hx, Bool.false_eq_true, ↓reduceIte]
        rw [evalSP, evalIntK_trim, ih, evalSP]
    | cons y ys =>
      rw [h] at ih
      rw [evalSP, evalIntK_trim, ih, evalSP]

private theorem evalSPT_add (a b : List (List (List Int))) (s p t : K) :
    evalSPT (addSPT a b) s p t = add (evalSPT a s p t) (evalSPT b s p t) := by
  induction a generalizing b with
  | nil => rw [addSPT, evalSPT, zero_add]
  | cons x xs ih =>
    cases b with
    | nil => rw [addSPT, evalSPT, add_zero]
    | cons y ys =>
      rw [addSPT, evalSPT, evalSPT, evalSPT, ih, evalSP_add, left_distrib]
      rw [add_assoc, ← add_assoc (evalSP y s p), add_comm (evalSP y s p), add_assoc, ← add_assoc]

private theorem evalSPT_neg (a : List (List (List Int))) (s p t : K) :
    evalSPT (negSPT a) s p t = neg (evalSPT a s p t) := by
  induction a with
  | nil => rw [negSPT, List.map_nil, evalSPT, neg_zero]
  | cons x xs ih =>
    rw [negSPT, List.map_cons, evalSPT, evalSPT]
    change add (evalSP (negSP x) s p) (mul t (evalSPT (negSPT xs) s p t)) = _
    rw [evalSP_neg, ih, mul_neg, neg_add]

private theorem evalSPT_sub (a b : List (List (List Int))) (s p t : K) :
    evalSPT (subSPT a b) s p t = sub (evalSPT a s p t) (evalSPT b s p t) := by
  rw [subSPT, evalSPT_add, evalSPT_neg]; rfl

private theorem evalSPT_scale (c : List (List Int)) (a : List (List (List Int))) (s p t : K) :
    evalSPT (scaleSPT c a) s p t = mul (evalSP c s p) (evalSPT a s p t) := by
  induction a with
  | nil => rw [scaleSPT, List.map_nil, evalSPT, mul_zero]
  | cons x xs ih =>
    rw [scaleSPT, List.map_cons, evalSPT, evalSPT, evalSP_mul, left_distrib]
    change add (mul (evalSP c s p) (evalSP x s p)) (mul t (evalSPT (scaleSPT c xs) s p t)) = _
    rw [ih, ← mul_assoc, mul_comm t (evalSP c s p), mul_assoc]

private theorem evalSPT_mul (a b : List (List (List Int))) (s p t : K) :
    evalSPT (mulSPT a b) s p t = mul (evalSPT a s p t) (evalSPT b s p t) := by
  induction a with
  | nil => rw [mulSPT, evalSPT, zero_mul]
  | cons x xs ih =>
    rw [mulSPT, evalSPT_add, evalSPT_scale, evalSPT, evalSP, zero_add, ih, evalSPT,
        right_distrib, mul_assoc]

private theorem evalSPT_trim (a : List (List (List Int))) (s p t : K) :
    evalSPT (trimSPT a) s p t = evalSPT a s p t := by
  unfold trimSPT
  induction a with
  | nil => rfl
  | cons x xs ih =>
    simp only [trimSPTGo]
    cases h : trimSPTGo xs with
    | nil =>
      rw [h] at ih
      by_cases hx : (trimSP x).isEmpty
      · simp only [hx, ↓reduceIte]
        have hxnil : trimSP x = [] := by
          cases hpx : trimSP x with | nil => rfl | cons _ _ => simp [hpx] at hx
        rw [evalSPT, evalSPT, ← evalSP_trim x s p, hxnil, evalSP, ← ih, evalSPT, mul_zero, add_zero]
      · simp only [hx, Bool.false_eq_true, ↓reduceIte]
        rw [evalSPT, evalSP_trim, ih, evalSPT]
    | cons y ys =>
      rw [h] at ih
      rw [evalSPT, evalSP_trim, ih, evalSPT]

private def sptConst (c : Int) : List (List (List Int)) := [[[c]]]
private def sptS : List (List (List Int)) := [[[0, 1]]]
private def sptP : List (List (List Int)) := [[[], [1]]]
private def sptT : List (List (List Int)) := [[], [[1]]]

private def sptLHS : List (List (List Int)) :=
  let e1 := addSPT sptS sptT
  let e2 := addSPT sptP (mulSPT sptS sptT)
  let e3 := mulSPT sptP sptT
  let t1 := mulSPT (sptConst 18) (mulSPT e1 (mulSPT e2 e3))
  let t2 := mulSPT (sptConst 4) (mulSPT (mulSPT e1 (mulSPT e1 e1)) e3)
  let t3 := mulSPT (mulSPT e1 e1) (mulSPT e2 e2)
  let t4 := mulSPT (sptConst 4) (mulSPT e2 (mulSPT e2 e2))
  let t5 := mulSPT (sptConst 27) (mulSPT e3 e3)
  subSPT (subSPT (addSPT (subSPT t1 t2) t3) t4) t5

private def sptRHS : List (List (List Int)) :=
  let d12sq := subSPT (mulSPT sptS sptS) (mulSPT (sptConst 4) sptP)
  let d23_31 := addSPT (subSPT (mulSPT sptT sptT) (mulSPT sptS sptT)) sptP
  mulSPT d12sq (mulSPT d23_31 d23_31)

private theorem spt_disc_eq : trimSPT sptLHS = trimSPT sptRHS := by
  decide

private theorem evalSPT_const (c : Int) (s p t : K) :
    evalSPT (sptConst c) s p t = castInt c := by
  simp only [sptConst, evalSPT, evalSP, evalIntK, List.map, evalK, mul_zero, add_zero]

private theorem evalSPT_S (s p t : K) : evalSPT sptS s p t = s := by
  simp only [sptS, evalSPT, evalSP, evalIntK, List.map, evalK, castInt_zero, castInt_one,
             mul_zero, add_zero, mul_one, zero_add]

private theorem evalSPT_P (s p t : K) : evalSPT sptP s p t = p := by
  simp only [sptP, evalSPT, evalSP, evalIntK, List.map, evalK, castInt_one,
             mul_zero, add_zero, mul_one, zero_add]

private theorem evalSPT_T (s p t : K) : evalSPT sptT s p t = t := by
  simp only [sptT, evalSPT, evalSP, evalIntK, List.map, evalK, castInt_one,
             mul_zero, add_zero, mul_one, zero_add]

private theorem diff_sq_helper (X Y Z : K) :
    add (add X (neg Z)) (add (neg Z) Y) =
    add (add (add X Z) (add Z Y)) (add (add (neg Z) (neg Z)) (add (neg Z) (neg Z))) := by
  calc add (add X (neg Z)) (add (neg Z) Y)
      = add (add X Y) (add (neg Z) (neg Z)) := by
          rw [add_assoc X, add_comm (neg Z) (add (neg Z) Y), add_assoc (neg Z) Y (neg Z),
              add_comm Y (neg Z), ← add_assoc (neg Z) (neg Z) Y, add_comm (add (neg Z) (neg Z)) Y,
              ← add_assoc X Y]
    _ = add (add (add X Z) (add Z Y)) (add (add (neg Z) (neg Z)) (add (neg Z) (neg Z))) := by
          have hstep : add (add X Z) (add Z Y) = add (add X Y) (add Z Z) := by
            rw [add_assoc X, add_comm Z (add Z Y), add_assoc Z Y Z, add_comm Y Z,
                ← add_assoc Z Z Y, add_comm (add Z Z) Y, ← add_assoc X Y]
          rw [hstep, add_assoc (add X Y), ← add_assoc (add Z Z),
              show add (add Z Z) (add (neg Z) (neg Z)) = zero by rw [← neg_add, add_neg_cancel],
              zero_add]

private theorem mul_sq_assoc (A B : K) :
    mul (mul A A) (mul B B) = mul (mul A B) (mul A B) := by
  rw [mul_assoc A A, ← mul_assoc A B B, mul_comm A B, mul_assoc B A B, ← mul_assoc A B, mul_comm B A]

/-- The monic cubic discriminant equals `((r1 - r2)(r2 - r3)(r3 - r1))^2`. -/
theorem monicCubicDisc_eq_sq (r1 r2 r3 : K) :
    monicCubicDisc (add (add r1 r2) r3)
                   (add (mul r1 r2) (mul (add r1 r2) r3))
                   (mul (mul r1 r2) r3) =
      mul (mul (sub r1 r2) (mul (sub r2 r3) (sub r3 r1)))
          (mul (sub r1 r2) (mul (sub r2 r3) (sub r3 r1))) := by
  have h := congrArg (fun P => evalSPT P (add r1 r2) (mul r1 r2) r3) spt_disc_eq
  rw [evalSPT_trim, evalSPT_trim] at h
  have hL : evalSPT sptLHS (add r1 r2) (mul r1 r2) r3 =
      monicCubicDisc (add (add r1 r2) r3)
                     (add (mul r1 r2) (mul (add r1 r2) r3))
                     (mul (mul r1 r2) r3) := by
    simp only [sptLHS, monicCubicDisc, evalSPT_sub, evalSPT_add, evalSPT_mul,
               evalSPT_const, evalSPT_S, evalSPT_P, evalSPT_T]
    rfl
  have hR : evalSPT sptRHS (add r1 r2) (mul r1 r2) r3 =
      mul (sub (mul (add r1 r2) (add r1 r2)) (mul (castInt 4) (mul r1 r2)))
          (mul (add (sub (mul r3 r3) (mul (add r1 r2) r3)) (mul r1 r2))
               (add (sub (mul r3 r3) (mul (add r1 r2) r3)) (mul r1 r2))) := by
    simp only [sptRHS, evalSPT_sub, evalSPT_add, evalSPT_mul,
               evalSPT_const, evalSPT_S, evalSPT_P, evalSPT_T]
  rw [hL, hR] at h
  have hd12 : mul (sub r1 r2) (sub r1 r2) =
      sub (mul (add r1 r2) (add r1 r2)) (mul (castInt 4) (mul r1 r2)) := by
    have hc4 : (castInt 4 : K) = add (add one one) (add one one) := by
      change add (add (add (add zero one) one) one) one = _
      rw [zero_add, add_assoc]
    simp only [sub, left_distrib, right_distrib, mul_neg, neg_mul, neg_neg,
               hc4, one_mul, neg_add]
    rw [mul_comm r2 r1]
    exact diff_sq_helper (mul r1 r1) (mul r2 r2) (mul r1 r2)
  have hd23 : mul (sub r2 r3) (sub r3 r1) =
      neg (add (sub (mul r3 r3) (mul (add r1 r2) r3)) (mul r1 r2)) := by
    simp only [sub, left_distrib, right_distrib, mul_neg, neg_mul, neg_add, neg_neg]
    rw [mul_comm r2 r3, mul_comm r3 r1, mul_comm r2 r1]
    rw [add_assoc (mul r3 r2) (neg (mul r3 r3)),
        add_comm (neg (mul r1 r2)) (mul r1 r3),
        ← add_assoc (neg (mul r3 r3)) (mul r1 r3) (neg (mul r1 r2)),
        ← add_assoc (mul r3 r2) (add (neg (mul r3 r3)) (mul r1 r3)) (neg (mul r1 r2))]
    congr 1
    rw [add_comm (mul r3 r2) (add (neg (mul r3 r3)) (mul r1 r3)),
        add_assoc (neg (mul r3 r3)) (mul r1 r3) (mul r3 r2)]
  rw [h, ← hd12]
  have hsq : mul (add (sub (mul r3 r3) (mul (add r1 r2) r3)) (mul r1 r2))
                 (add (sub (mul r3 r3) (mul (add r1 r2) r3)) (mul r1 r2)) =
      mul (mul (sub r2 r3) (sub r3 r1)) (mul (sub r2 r3) (sub r3 r1)) := by
    rw [hd23, neg_mul_neg]
  rw [hsq]
  exact mul_sq_assoc (sub r1 r2) (mul (sub r2 r3) (sub r3 r1))

/-- Scaling property of the cubic discriminant:
    for `b = -a*e1`, `c = a*e2`, `d = -a*e3`, `cubicDisc a b c d = a^4 * monicCubicDisc e1 e2 e3`. -/
theorem cubicDisc_of_vieta (a r1 r2 r3 : K) :
    cubicDisc a
              (neg (mul a (add (add r1 r2) r3)))
              (mul a (add (mul r1 r2) (mul (add r1 r2) r3)))
              (neg (mul a (mul (mul r1 r2) r3))) =
      mul (mul (mul a a) (mul (sub r1 r2) (mul (sub r2 r3) (sub r3 r1))))
          (mul (mul a a) (mul (sub r1 r2) (mul (sub r2 r3) (sub r3 r1)))) := by
  let e1 := add (add r1 r2) r3
  let e2 := add (mul r1 r2) (mul (add r1 r2) r3)
  let e3 := mul (mul r1 r2) r3
  have hscale : cubicDisc a (neg (mul a e1)) (mul a e2) (neg (mul a e3)) =
      mul (mul (mul a a) (mul a a)) (monicCubicDisc e1 e2 e3) := by
    simp only [cubicDisc, monicCubicDisc, sub, left_distrib, mul_neg, neg_mul, neg_neg]
    congr 1
    · congr 1
      · congr 1
        · congr 1
          · have h1 : mul a (mul (mul a e1) (mul (mul a e2) (mul a e3))) =
                mul (mul (mul a a) (mul a a)) (mul e1 (mul e2 e3)) := by
              have h1a : mul (mul a e2) (mul a e3) = mul (mul a a) (mul e2 e3) := by
                rw [mul_assoc a e2, ← mul_assoc e2 a e3, mul_comm e2 a, mul_assoc a e2 e3,
                    ← mul_assoc a a]
              rw [h1a, ← mul_assoc a (mul a e1), ← mul_assoc a a e1,
                  mul_assoc (mul a a) e1, ← mul_assoc e1 (mul a a), mul_comm e1 (mul a a),
                  mul_assoc (mul a a) e1, ← mul_assoc (mul a a) (mul a a)]
            rw [h1, ← mul_assoc (castNat 18), mul_comm (castNat 18) (mul (mul a a) (mul a a)),
                mul_assoc]
          · congr 1
            have h2 : mul (mul (mul a e1) (mul (mul a e1) (mul a e1))) (mul a e3) =
                mul (mul (mul a a) (mul a a)) (mul (mul e1 (mul e1 e1)) e3) := by
              rw [← mul_assoc (mul a e1) (mul a e1) (mul a e1),
                  mul_assoc a e1 (mul a e1), ← mul_assoc e1 a e1, mul_comm e1 a,
                  mul_assoc a e1 e1, ← mul_assoc a a (mul e1 e1),
                  mul_assoc (mul a a) (mul e1 e1) (mul a e1),
                  ← mul_assoc (mul e1 e1) a e1, mul_comm (mul e1 e1) a,
                  mul_assoc a (mul e1 e1) e1, ← mul_assoc (mul a a) a,
                  mul_assoc (mul (mul a a) a) (mul (mul e1 e1) e1) (mul a e3),
                  ← mul_assoc (mul (mul e1 e1) e1) a e3, mul_comm (mul (mul e1 e1) e1) a,
                  mul_assoc a (mul (mul e1 e1) e1) e3, ← mul_assoc (mul (mul a a) a) a,
                  mul_assoc (mul a a) a a, mul_assoc e1 e1 e1]
            rw [h2, ← mul_assoc (castNat 4), mul_comm (castNat 4) (mul (mul a a) (mul a a)),
                mul_assoc]
        · rw [mul_assoc a e1 (mul a e1), ← mul_assoc e1 a e1, mul_comm e1 a,
              mul_assoc a e1 e1, ← mul_assoc a a (mul e1 e1),
              mul_assoc a e2 (mul a e2), ← mul_assoc e2 a e2, mul_comm e2 a,
              mul_assoc a e2 e2, ← mul_assoc a a (mul e2 e2),
              mul_assoc (mul a a) (mul e1 e1), ← mul_assoc (mul e1 e1) (mul a a),
              mul_comm (mul e1 e1) (mul a a), mul_assoc (mul a a) (mul e1 e1),
              ← mul_assoc (mul a a) (mul a a)]
      · congr 1
        have h4 : mul a (mul (mul a e2) (mul (mul a e2) (mul a e2))) =
            mul (mul (mul a a) (mul a a)) (mul e2 (mul e2 e2)) := by
          rw [mul_assoc a e2 (mul a e2), ← mul_assoc e2 a e2, mul_comm e2 a,
              mul_assoc a e2 e2, ← mul_assoc a a (mul e2 e2),
              mul_assoc a e2 (mul (mul a a) (mul e2 e2)),
              ← mul_assoc e2 (mul a a), mul_comm e2 (mul a a),
              mul_assoc (mul a a) e2, ← mul_assoc a (mul a a),
              ← mul_assoc a (mul a (mul a a)), ← mul_assoc a a (mul a a)]
        rw [h4, ← mul_assoc (castNat 4), mul_comm (castNat 4) (mul (mul a a) (mul a a)),
            mul_assoc]
    · congr 1
      have h5 : mul (mul a a) (mul (mul a e3) (mul a e3)) =
          mul (mul (mul a a) (mul a a)) (mul e3 e3) := by
        rw [mul_assoc a e3 (mul a e3), ← mul_assoc e3 a e3, mul_comm e3 a,
            mul_assoc a e3 e3, ← mul_assoc a a (mul e3 e3), ← mul_assoc (mul a a) (mul a a)]
      rw [h5, ← mul_assoc (castNat 27), mul_comm (castNat 27) (mul (mul a a) (mul a a)),
          mul_assoc]
  rw [hscale, monicCubicDisc_eq_sq]
  exact mul_sq_assoc (mul a a) (mul (sub r1 r2) (mul (sub r2 r3) (sub r3 r1)))

/-- Helper for expanding `(x - r1)(x - r2)(x - r3)` directly. -/
private theorem rearrange8 (A B1 B2 B3 C12 C13 C23 D : K) :
    add (add (add A B1) (add B2 C12)) (add (add B3 C13) (add C23 D)) =
    add D (add (add C12 (add C13 C23)) (add (add (add B1 B2) B3) A)) := by
  have hL1 : add (add A B1) (add B2 C12) = add (add A (add B1 B2)) C12 := by
    rw [← add_assoc (add A B1) B2 C12, add_assoc A B1 B2]
  have hL2 : add (add B3 C13) (add C23 D) = add (add B3 (add C13 C23)) D := by
    rw [← add_assoc (add B3 C13) C23 D, add_assoc B3 C13 C23]
  rw [hL1, hL2]
  calc add (add (add A (add B1 B2)) C12) (add (add B3 (add C13 C23)) D)
      = add D (add (add (add A (add B1 B2)) C12) (add B3 (add C13 C23))) := by
          rw [← add_assoc _ _ D, add_comm _ D]
    _ = add D (add (add (add A (add B1 B2)) B3) (add C12 (add C13 C23))) := by
          congr 1
          rw [add_assoc (add A (add B1 B2)) C12, ← add_assoc C12 B3,
              add_comm C12 B3, add_assoc B3 C12, ← add_assoc (add A (add B1 B2)) B3]
    _ = add D (add (add C12 (add C13 C23)) (add (add (add B1 B2) B3) A)) := by
          congr 1
          rw [add_comm (add (add A (add B1 B2)) B3), add_comm A (add B1 B2),
              add_assoc (add B1 B2) A B3, add_comm A B3, ← add_assoc (add B1 B2) B3 A]

private theorem polyFromRoots_three (r1 r2 r3 : K) :
    polyFromRoots [r1, r2, r3] =
      [neg (mul (mul r1 r2) r3),
       add (mul r1 r2) (mul (add r1 r2) r3),
       neg (add (add r1 r2) r3),
       one] := by
  have heval : ∀ x : K,
      evalK (polyFromRoots [r1, r2, r3]) x =
      evalK [neg (mul (mul r1 r2) r3),
             add (mul r1 r2) (mul (add r1 r2) r3),
             neg (add (add r1 r2) r3),
             one] x := by
    intro x
    rw [evalK_polyFromRoots]
    simp only [prodLinear, evalK, mul_one, mul_zero, add_zero, sub,
               left_distrib, right_distrib, mul_neg, neg_mul, neg_add, neg_neg]
    have h1 : mul x (mul r2 x) = mul x (mul x r2) := by rw [mul_comm r2 x]
    have h2 : mul r1 (mul x x) = mul x (mul x r1) := by rw [mul_comm r1, mul_assoc]
    have h3 : mul r1 (mul x r3) = mul x (mul r1 r3) := by rw [← mul_assoc r1 x r3, mul_comm r1 x, mul_assoc]
    have h4 : mul r1 (mul r2 x) = mul x (mul r1 r2) := by rw [mul_comm r2 x, ← mul_assoc r1 x r2, mul_comm r1 x, mul_assoc]
    have h5 : mul r1 (mul r2 r3) = mul (mul r1 r2) r3 := (mul_assoc r1 r2 r3).symm
    rw [h1, h2, h3, h4, h5]
    exact rearrange8 _ _ _ _ _ _ _ _
  have hce := coeffK_eq_of_eval_nat_eq (fun k => heval (castNat k))
  have hlen4 : (polyFromRoots [r1, r2, r3]).length = 4 := rfl
  match hpf : polyFromRoots [r1, r2, r3], hlen4 with
  | [a0, a1, a2, a3], _ =>
    have h0 := hce 0; have h1 := hce 1; have h2 := hce 2; have h3 := hce 3
    rw [hpf] at h0 h1 h2 h3
    simp only [coeffK] at h0 h1 h2 h3
    rw [h0, h1, h2, h3]

/-- Main theorem (over any linearly ordered integral domain `K`, in particular `ℝ`):
    1. Every complex zero of `∑_{k=0}^{11} f_{11}(k) z^k` in `Complex K` is real and strictly negative.
    2. `P_{11}^3(z)` does NOT split into linear factors over `K`. -/
theorem karp_conjecture_2_disproved :
    (∀ z : Complex K, Complex.evalIntC (genPoly f11 11) z = Complex.zeroC →
        z.im = zero ∧ lt z.re zero) ∧
    (¬ ∃ (c : K) (roots : List K), c ≠ zero ∧
        ∀ x : K, evalIntK (karpP3 f11 11) x = mul c (prodLinear roots x)) := by
  refine ⟨Complex.genPoly_f11_zeros_real_neg, ?_⟩
  rintro ⟨c, roots, hcne, hfact⟩
  have hP : ∀ x : K, evalIntK (karpP3 f11 11) x =
      mul (castInt 15697281600)
          (mul (add (castInt 2) x)
               (mul (add (castInt 3) x) (evalIntK cubicQ x))) := by
    intro x
    rw [← evalIntK_trim, karpP3_f11_factor, evalIntK_scale, evalIntK_mul, evalIntK_mul]
    simp only [evalIntK, List.map, evalK, castInt_one, mul_zero, add_zero, mul_one]
  -- Extract root `-2`
  have hneg2 : prodLinear roots (castInt (-2)) = zero := by
    have h0 := hfact (castInt (-2))
    rw [hP] at h0
    have hsum : add (castInt 2 : K) (castInt (-2)) = zero := by
      rw [← castInt_add]; rfl
    rw [hsum, zero_mul, mul_zero] at h0
    rcases mul_eq_zero h0.symm with hc0 | hr0
    · exact absurd hc0 hcne
    · exact hr0
  obtain ⟨roots1, hroots1⟩ := prodLinear_factor_root roots (castInt (-2)) hneg2
  have hnat1 : ∀ k : Nat,
      evalK (polyScaleK (castInt 15697281600)
              (polyMulK [castInt 3, one] (cubicQ.map castInt))) (castNat k) =
      evalK (polyScaleK c (polyFromRoots roots1)) (castNat k) := by
    intro k
    have hk := hfact (castNat k)
    rw [hP, hroots1] at hk
    have hsub2 : sub (castNat k : K) (castInt (-2)) = add (castInt 2) (castNat k) := by
      unfold sub; rw [castInt_neg, neg_neg, add_comm]
    rw [hsub2, ← mul_assoc c, mul_comm c (add (castInt 2) (castNat k)), mul_assoc] at hk
    rw [← mul_assoc (castInt 15697281600),
        mul_comm (castInt 15697281600) (add (castInt 2) (castNat k)),
        mul_assoc (add (castInt 2) (castNat k))] at hk
    have hne : add (castInt 2 : K) (castNat k) ≠ zero := by
      intro hz
      have h2 : lt (zero : K) (castInt 2) := castInt_pos (by omega)
      have hpos : lt (zero : K) (add (castInt 2) (castNat k)) := by
        cases k with
        | zero => change lt zero (add (castInt 2) zero); rw [add_zero]; exact h2
        | succ m => exact add_pos h2 (castNat_pos (Nat.succ_pos m))
      rw [hz] at hpos; exact lt_irrefl zero hpos
    have hcancel := mul_left_cancel hne hk
    rw [evalK_scale, evalK_mul, evalK_scale, evalK_polyFromRoots]
    simp only [evalK, mul_zero, add_zero, mul_one]
    exact hcancel
  have hall1 : ∀ x : K,
      mul (castInt 15697281600) (mul (add (castInt 3) x) (evalIntK cubicQ x)) =
      mul c (prodLinear roots1 x) := by
    intro x
    have hx := evalK_eq_of_eval_nat_eq hnat1 x
    rw [evalK_scale, evalK_mul, evalK_scale, evalK_polyFromRoots] at hx
    simp only [evalK, mul_zero, add_zero, mul_one] at hx
    exact hx
  -- Extract root `-3`
  have hneg3 : prodLinear roots1 (castInt (-3)) = zero := by
    have h0 := hall1 (castInt (-3))
    have hsum : add (castInt 3 : K) (castInt (-3)) = zero := by
      rw [← castInt_add]; rfl
    rw [hsum, zero_mul, mul_zero] at h0
    rcases mul_eq_zero h0.symm with hc0 | hr0
    · exact absurd hc0 hcne
    · exact hr0
  obtain ⟨roots2, hroots2⟩ := prodLinear_factor_root roots1 (castInt (-3)) hneg3
  have hnat2 : ∀ k : Nat,
      evalK (polyScaleK (castInt 15697281600) (cubicQ.map castInt)) (castNat k) =
      evalK (polyScaleK c (polyFromRoots roots2)) (castNat k) := by
    intro k
    have hk := hall1 (castNat k)
    rw [hroots2] at hk
    have hsub3 : sub (castNat k : K) (castInt (-3)) = add (castInt 3) (castNat k) := by
      unfold sub; rw [castInt_neg, neg_neg, add_comm]
    rw [hsub3, ← mul_assoc c, mul_comm c (add (castInt 3) (castNat k)), mul_assoc] at hk
    rw [← mul_assoc (castInt 15697281600),
        mul_comm (castInt 15697281600) (add (castInt 3) (castNat k)),
        mul_assoc (add (castInt 3) (castNat k))] at hk
    have hne : add (castInt 3 : K) (castNat k) ≠ zero := by
      intro hz
      have h3 : lt (zero : K) (castInt 3) := castInt_pos (by omega)
      have hpos : lt (zero : K) (add (castInt 3) (castNat k)) := by
        cases k with
        | zero => change lt zero (add (castInt 3) zero); rw [add_zero]; exact h3
        | succ m => exact add_pos h3 (castNat_pos (Nat.succ_pos m))
      rw [hz] at hpos; exact lt_irrefl zero hpos
    have hcancel := mul_left_cancel hne hk
    rw [evalK_scale, evalK_scale, evalK_polyFromRoots]
    exact hcancel
  have hcoeff := coeffK_eq_of_eval_nat_eq hnat2
  have h1569_ne : (castInt 15697281600 : K) ≠ zero := castInt_ne_zero (by decide)
  have h883_ne : (castInt 883 : K) ≠ zero := castInt_ne_zero (by decide)
  have hlen : roots2.length = 3 := by
    by_cases hlt : roots2.length < 3
    · have h3 := hcoeff 3
      rw [coeffK_scale, coeffK_scale, coeffK_polyFromRoots_gt roots2 3 hlt, mul_zero] at h3
      simp only [cubicQ, List.map, coeffK] at h3
      rcases mul_eq_zero h3 with h1 | h2
      · exact absurd h1 h1569_ne
      · exact absurd h2 h883_ne
    · by_cases hgt : 3 < roots2.length
      · have hd := hcoeff roots2.length
        rw [coeffK_scale, coeffK_scale, coeffK_polyFromRoots_eq roots2, mul_one] at hd
        have hlhs : coeffK (cubicQ.map (castInt : Int → K)) roots2.length = zero := by
          match hlen_eq : roots2.length with
          | 0 | 1 | 2 | 3 => omega
          | _ + 4 => rfl
        rw [hlhs, mul_zero] at hd
        exact absurd hd.symm hcne
      · omega
  match roots2, hlen with
  | [r1, r2, r3], _ =>
    have hc3 := hcoeff 3
    have hc2 := hcoeff 2
    have hc1 := hcoeff 1
    have hc0 := hcoeff 0
    rw [polyFromRoots_three r1 r2 r3] at hc0 hc1 hc2 hc3
    simp only [cubicQ, polyScaleK, List.map, coeffK, mul_one] at hc0 hc1 hc2 hc3
    rw [← hc3, mul_assoc] at hc2 hc1 hc0
    have hb : (castInt 5349 : K) = neg (mul (castInt 883) (add (add r1 r2) r3)) := by
      have h := mul_left_cancel h1569_ne hc2
      rw [mul_neg] at h; exact h
    have hc : (castInt 9926 : K) = mul (castInt 883) (add (mul r1 r2) (mul (add r1 r2) r3)) :=
      mul_left_cancel h1569_ne hc1
    have hd : (castInt 5880 : K) = neg (mul (castInt 883) (mul (mul r1 r2) r3)) := by
      have h := mul_left_cancel h1569_ne hc0
      rw [mul_neg] at h; exact h
    have hdisc_nonneg : ¬ lt (cubicDisc (castInt 883 : K) (castInt 5349) (castInt 9926) (castInt 5880)) zero := by
      rw [hb, hc, hd, cubicDisc_of_vieta]
      exact sq_nonneg _
    have hdisc_neg : lt (cubicDisc (castInt 883 : K) (castInt 5349) (castInt 9926) (castInt 5880)) zero := by
      have hval : cubicDisc (castInt 883 : K) (castInt 5349) (castInt 9926) (castInt 5880) =
          castInt (-623476452956) := by
        rw [← cubicQ_disc_eq]
        simp only [cubicDisc, castInt_sub, castInt_add, castInt_mul]
        rfl
      rw [hval]
      exact castInt_neg_lt_zero (by decide)
    exact hdisc_nonneg hdisc_neg

/-- Corollary over `Complex K`: `P_{11}^3(z)` cannot factor over `Complex K` with all
    zeros on the real axis (`w.im = 0`). -/
theorem karp_conjecture_2_disproved_complex :
    ¬ ∃ (c : Complex K) (roots : List (Complex K)),
        c ≠ Complex.zeroC ∧
        (∀ w ∈ roots, w.im = zero) ∧
        (∀ z : Complex K, Complex.evalIntC (karpP3 f11 11) z =
            Complex.mulC c (Complex.prodLinearC roots z)) := by
  rintro ⟨c, roots, hcne, hreal, hfact⟩
  have hreal_eval : ∀ x : K,
      Complex.ofReal (evalIntK (karpP3 f11 11) x) =
      Complex.mulC c (Complex.ofReal (prodLinear (roots.map Complex.re) x)) := by
    intro x
    have hx := hfact (Complex.ofReal x)
    rw [Complex.evalIntC_ofReal, Complex.prodLinearC_ofReal_all roots hreal x] at hx
    exact hx
  have h0_ne : evalIntK (karpP3 f11 11) (castInt 0 : K) ≠ zero := by
    rw [← evalIntK_trim, karpP3_f11_coeffs]
    simp only [evalIntK, List.map, evalK, castInt_zero, zero_mul, add_zero]
    exact castInt_ne_zero (by decide)
  have hprod0_ne : prodLinear (roots.map Complex.re) (castInt 0 : K) ≠ zero := by
    intro hz
    have h0 := hreal_eval (castInt 0 : K)
    rw [hz] at h0
    have hre : evalIntK (karpP3 f11 11) (castInt 0 : K) = zero := by
      have := congrArg Complex.re h0
      simp only [Complex.ofReal, Complex.mulC, mul_zero, sub_zero] at this
      exact this
    exact h0_ne hre
  have hcim : c.im = zero := by
    have h0 := hreal_eval (castInt 0 : K)
    have him := congrArg Complex.im h0
    simp only [Complex.ofReal, Complex.mulC, mul_zero, zero_add] at him
    rcases mul_eq_zero him.symm with hci | hp0
    · exact hci
    · exact absurd hp0 hprod0_ne
  have hcre_ne : c.re ≠ zero := by
    intro hcr
    apply hcne
    cases c; simp_all [Complex.zeroC]
  have hsplit : ∀ x : K, evalIntK (karpP3 f11 11) x = mul c.re (prodLinear (roots.map Complex.re) x) := by
    intro x
    have hx := congrArg Complex.re (hreal_eval x)
    simp only [Complex.ofReal, Complex.mulC, mul_zero, sub_zero] at hx
    exact hx
  exact (karp_conjecture_2_disproved (K := K)).2 ⟨c.re, roots.map Complex.re, hcre_ne, hsplit⟩

end PolyEval

#print axioms KarpConjecture2Disproof.genPoly_f11_eq
#print axioms KarpConjecture2Disproof.karpP3_f11_coeffs
#print axioms KarpConjecture2Disproof.karpP3_f11_factor
#print axioms KarpConjecture2Disproof.cubicQ_disc_eq
#print axioms KarpConjecture2Disproof.karp_conjecture_2_disproved
#print axioms KarpConjecture2Disproof.karp_conjecture_2_disproved_complex

end KarpConjecture2Disproof
