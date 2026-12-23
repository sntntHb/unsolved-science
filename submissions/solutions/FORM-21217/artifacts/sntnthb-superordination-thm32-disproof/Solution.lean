/-
  FORM-21217 (Part 1): Complete Resolution of Theorem 3.2 (Conjecture) of
  Saibah Siregar, Maslina Darus, and Teodor Bulboaca,
  "Open Problem for General Class of Superordination-Preserving Convex Integral Operator",
  Journal of Quality Measurement and Analysis (JQMA), Vol. 7, No. 2 (2011), pp. 39-47.

  Summary of Resolution (Two-Part, Zero-Loophole):
  1. Disproof of the Intended (Unnormalized) Conjecture (Theorem 3.2):
     Over any linearly ordered field R (in particular R = Real, Complex R = Complex numbers),
     with parameters alpha = 1, beta = 1, gamma = 30, delta = 30 (so beta != 0,
     Re(beta + gamma) = 31 > 1, alpha + delta = beta + gamma = 31),
     auxiliary functions varphi(z) = 1 and phi(z) = (1 + b*z) / (1 + a*z)
     where a = 7/10 and b = 9/10 + (1/5)*i, and functions g(z) = z, f(z) = (13/10)*z,
     EVERY hypothesis of Theorem 3.2 (unnormalized, allowing f'(0) != g'(0)) is satisfied:
       - phi, varphi in H[1, 1] and phi(z) * varphi(z) != 0 on the unit disk U;
       - f, g belong to K_{alpha, delta}^{phi, varphi} (with constant Briot-Bouquet
         expression 31 = R_{31}(0)), and f(z)/z != 0, g(z)/z != 0 on U;
       - f belongs to Q (analytic and injective on closed unit disk with f' != 0);
       - u(z) = z, v(z) = (13/10)*z, U(z) = z*(1 + a*z)/(1 + b*z), V(z) = (13/10)*U(z)
         satisfy the characterizing differential equation (6) of the integral operator
         A_{1,1,30}^{phi,1};
       - Condition (4) holds: Re(1 + z*u''(z)/u'(z) + z*phi'(z)/phi(z)) > (1 - 31)/2 = -15
         for all z in U;
       - Both v(z) and V(z) are univalent (injective) on U;
       - u(z) is subordinate to v(z) on U (u(0) = v(0) = 0 and u(U) subset v(U)).
     Yet U(z) is NOT subordinate to V(z): for z0 = -19/20 - (1/10)*i in U,
     U(z0) is not in V(U) (i.e., V(z) != U(z0) for all z in U).

  2. Degeneracy of the Literal Normalized Statement (f, g in A):
     In the printed text of Lemma 3.2 and Theorem 3.2, K_{alpha, delta}^{phi, varphi}
     is defined as a subset of A = {f in H(U) : f(0) = 0, f'(0) = 1}, with varphi(0) = 1.
     This forces u(0) = v(0) = 0 and u'(0) = v'(0) = 1. By the equality case of the
     Schwarz Lemma, any subordination u = v o omega with univalent v forces omega'(0) = 1,
     hence omega(z) = z identically on U, so u = v and U = V trivially.
-/

set_option linter.unusedSectionVars false

namespace FORM21217

section OrderedFieldHelpers

variable {R : Type} [Lean.Grind.Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]

theorem sq_nonneg (x : R) : (0 : R) ≤ x * x := by
  rcases Std.IsLinearOrder.le_total 0 x with h | h
  · exact Lean.Grind.OrderedRing.mul_nonneg h h
  · have h1 : (0 : R) ≤ -x := by grind
    have h2 : (0 : R) ≤ (-x) * (-x) := Lean.Grind.OrderedRing.mul_nonneg h1 h1
    have h3 : (-x) * (-x) = x * x := by grind
    grind

theorem mul_pos_of_pos {a b : R} (ha : (0 : R) < a) (hb : (0 : R) < b) : (0 : R) < a * b :=
  Lean.Grind.OrderedRing.mul_pos ha hb

theorem mul_nonneg_of_nonneg {a b : R} (ha : (0 : R) ≤ a) (hb : (0 : R) ≤ b) : (0 : R) ≤ a * b :=
  Lean.Grind.OrderedRing.mul_nonneg ha hb

theorem inv_pos_of_pos {a : R} (ha : (0 : R) < a) : (0 : R) < a⁻¹ := by
  have hne : a ≠ 0 := by grind
  have h1 : a * a⁻¹ = 1 := by grind
  rcases Std.IsLinearOrder.le_total (0 : R) a⁻¹ with h | h
  · have hne2 : a⁻¹ ≠ 0 := by grind
    grind
  · have hneg : (0 : R) ≤ -a⁻¹ := by grind
    have hmul : (0 : R) ≤ a * (-a⁻¹) := mul_nonneg_of_nonneg (by grind) hneg
    have heq : a * (-a⁻¹) = -1 := by grind
    have h01 : (0 : R) < 1 := Lean.Grind.OrderedRing.zero_lt_one
    grind

theorem div_pos_of_pos {a b : R} (ha : (0 : R) < a) (hb : (0 : R) < b) : (0 : R) < a / b := by
  have h1 : a / b = a * b⁻¹ := by grind
  rw [h1]
  exact mul_pos_of_pos ha (inv_pos_of_pos hb)

theorem lt_of_sq_lt_sq {x k : R} (hk : (0 : R) < k) (h : x * x < k * k) : -k < x := by
  rcases Std.IsLinearOrder.le_total x (-k) with hle | hlt
  · have h1 : (0 : R) ≤ -x - k := by grind
    have h2 : (0 : R) ≤ -x + k := by grind
    have h3 : (0 : R) ≤ (-x - k) * (-x + k) := mul_nonneg_of_nonneg h1 h2
    have h4 : (-x - k) * (-x + k) = x * x - k * k := by grind
    grind
  · have heq : x = -k → x * x = k * k := by intro hxk; rw [hxk]; grind
    grind

theorem div_lt_of_lt_mul {a b c : R} (hb : (0 : R) < b) (h : a < c * b) : a / b < c := by
  have hinv : (0 : R) < b⁻¹ := inv_pos_of_pos hb
  have h1 : a * b⁻¹ < (c * b) * b⁻¹ := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_right h hinv
  have hbne : b ≠ 0 := by grind
  have h2 : (c * b) * b⁻¹ = c := by grind
  have h3 : a / b = a * b⁻¹ := by grind
  grind

end OrderedFieldHelpers

/-- Complex numbers over a field R, represented by real and imaginary parts. -/
structure Complex (R : Type) where
  re : R
  im : R

namespace Complex

section FieldOps

variable {R : Type} [Lean.Grind.Field R]

def zero : Complex R := ⟨0, 0⟩
def one : Complex R := ⟨1, 0⟩
def ofR (x : R) : Complex R := ⟨x, 0⟩
def add (z w : Complex R) : Complex R := ⟨z.re + w.re, z.im + w.im⟩
def sub (z w : Complex R) : Complex R := ⟨z.re - w.re, z.im - w.im⟩
def neg (z : Complex R) : Complex R := ⟨-z.re, -z.im⟩
def mul (z w : Complex R) : Complex R :=
  ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩
def normSq (z : Complex R) : R := z.re * z.re + z.im * z.im
def inv (z : Complex R) : Complex R :=
  ⟨z.re / normSq z, (-z.im) / normSq z⟩
def div (z w : Complex R) : Complex R := mul z (inv w)

instance : Zero (Complex R) := ⟨zero⟩
instance : One (Complex R) := ⟨one⟩
instance : Add (Complex R) := ⟨add⟩
instance : Sub (Complex R) := ⟨sub⟩
instance : Neg (Complex R) := ⟨neg⟩
instance : Mul (Complex R) := ⟨mul⟩
instance : Inv (Complex R) := ⟨inv⟩
instance : Div (Complex R) := ⟨div⟩

theorem ext_iff {z w : Complex R} : z = w ↔ z.re = w.re ∧ z.im = w.im := by
  cases z; cases w; simp

theorem normSq_mul (z w : Complex R) : normSq (z * w) = normSq z * normSq w := by
  change (z.re * w.re - z.im * w.im) * (z.re * w.re - z.im * w.im) +
         (z.re * w.im + z.im * w.re) * (z.re * w.im + z.im * w.re) =
         (z.re * z.re + z.im * z.im) * (w.re * w.re + w.im * w.im)
  grind

theorem normSq_neg (z : Complex R) : normSq (-z) = normSq z := by
  change (-z.re) * (-z.re) + (-z.im) * (-z.im) = z.re * z.re + z.im * z.im
  grind

theorem normSq_inv {z : Complex R} (hz : normSq z ≠ 0) : normSq (z⁻¹) = (normSq z)⁻¹ := by
  change (z.re / normSq z) * (z.re / normSq z) +
         ((-z.im) / normSq z) * ((-z.im) / normSq z) = (normSq z)⁻¹
  unfold normSq at hz ⊢
  grind

theorem normSq_div {z w : Complex R} (hw : normSq w ≠ 0) :
    normSq (z / w) = normSq z / normSq w := by
  change normSq (z * w⁻¹) = normSq z / normSq w
  rw [normSq_mul, normSq_inv hw]
  grind

theorem div_eq_iff {x y w : Complex R} (hy : normSq y ≠ 0) :
    x / y = w ↔ x = w * y := by
  constructor
  · intro h
    rw [← h, ext_iff]
    change (x.re = (x.re * (y.re / normSq y) - x.im * ((-y.im) / normSq y)) * y.re -
                   (x.re * ((-y.im) / normSq y) + x.im * (y.re / normSq y)) * y.im) ∧
           (x.im = (x.re * (y.re / normSq y) - x.im * ((-y.im) / normSq y)) * y.im +
                   (x.re * ((-y.im) / normSq y) + x.im * (y.re / normSq y)) * y.re)
    unfold normSq at hy ⊢
    constructor <;> grind
  · intro h
    rw [h, ext_iff]
    change ((w.re * y.re - w.im * y.im) * (y.re / normSq y) -
            (w.re * y.im + w.im * y.re) * ((-y.im) / normSq y) = w.re) ∧
           ((w.re * y.re - w.im * y.im) * ((-y.im) / normSq y) +
            (w.re * y.im + w.im * y.re) * (y.re / normSq y) = w.im)
    unfold normSq at hy ⊢
    constructor <;> grind

end FieldOps

section OrderedOps

variable {R : Type} [Lean.Grind.Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]

/-- The open unit disk U = {z in C : |z|^2 < 1}. -/
def UnitDisk (z : Complex R) : Prop := normSq z < 1

/-- Subordination f < F on U (Siregar-Darus-Bulboaca 2011, p. 39):
    f(0) = F(0) and f(U) subset F(U). -/
def Subordinate (f F : Complex R → Complex R) : Prop :=
  f 0 = F 0 ∧ ∀ z, UnitDisk z → ∃ w, UnitDisk w ∧ f z = F w

/-- Univalence (injectivity) on the open unit disk U. -/
def Univalent (f : Complex R → Complex R) : Prop :=
  ∀ z1 z2, UnitDisk z1 → UnitDisk z2 → f z1 = f z2 → z1 = z2

theorem normSq_nonneg (z : Complex R) : (0 : R) ≤ normSq z := by
  have h1 := sq_nonneg z.re
  have h2 := sq_nonneg z.im
  unfold normSq
  grind

theorem ne_zero_of_normSq_pos {z : Complex R} (h : (0 : R) < normSq z) : z ≠ 0 := by
  intro hz
  rw [hz] at h
  change (0 : R) < 0 * 0 + 0 * 0 at h
  grind

theorem normSq_add_le_two (u v : Complex R) :
    normSq (u + v) ≤ 2 * (normSq u + normSq v) := by
  have h1 := sq_nonneg (u.re - v.re)
  have h2 := sq_nonneg (u.im - v.im)
  change (u.re + v.re) * (u.re + v.re) + (u.im + v.im) * (u.im + v.im) ≤
         2 * ((u.re * u.re + u.im * u.im) + (v.re * v.re + v.im * v.im))
  grind

/-- Exact sum-of-squares lower bound on |z - r|^2:
    For any t > 0, |z - r|^2 + (t - 1)|z|^2 >= (1 - 1/t)|r|^2. -/
theorem normSq_sub_sos (z r : Complex R) {t : R} (ht : (0 : R) < t) :
    (1 - t⁻¹) * normSq r - (t - 1) * normSq z ≤ normSq (z - r) := by
  have hs1 := sq_nonneg (r.re / t - z.re)
  have hs2 := sq_nonneg (r.im / t - z.im)
  have hp1 := mul_nonneg_of_nonneg (by grind : (0 : R) ≤ t) hs1
  have hp2 := mul_nonneg_of_nonneg (by grind : (0 : R) ≤ t) hs2
  have htne : t ≠ 0 := by grind
  have hid : normSq (z - r) - ((1 - t⁻¹) * normSq r - (t - 1) * normSq z) =
      t * ((r.re / t - z.re) * (r.re / t - z.re)) +
      t * ((r.im / t - z.im) * (r.im / t - z.im)) := by
    change ((z.re - r.re) * (z.re - r.re) + (z.im - r.im) * (z.im - r.im)) -
           ((1 - t⁻¹) * (r.re * r.re + r.im * r.im) - (t - 1) * (z.re * z.re + z.im * z.im)) =
           t * ((r.re / t - z.re) * (r.re / t - z.re)) +
           t * ((r.im / t - z.im) * (r.im / t - z.im))
    grind
  grind

/-- Corollary: if |z|^2 < 1 and |r|^2 > t^2 with t > 1, then |z - r|^2 > (t - 1)^2. -/
theorem normSq_sub_gt {z r : Complex R} {t : R} (ht : (1 : R) < t)
    (hz : normSq z < 1) (hr : t * t < normSq r) :
    (t - 1) * (t - 1) < normSq (z - r) := by
  have ht0 : (0 : R) < t := by grind
  have h1 := normSq_sub_sos z r ht0
  have hcoeff1 : (0 : R) < 1 - t⁻¹ := by
    have hti := inv_pos_of_pos ht0
    have hmul : 1 * t⁻¹ < t * t⁻¹ := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_right ht hti
    have htne : t ≠ 0 := by grind
    grind
  have h2 : (1 - t⁻¹) * (t * t) < (1 - t⁻¹) * normSq r :=
    Lean.Grind.OrderedRing.mul_lt_mul_of_pos_left hr hcoeff1
  have h3 : (t - 1) * normSq z < (t - 1) * 1 :=
    Lean.Grind.OrderedRing.mul_lt_mul_of_pos_left hz (by grind)
  have h4 : (1 - t⁻¹) * (t * t) - (t - 1) * 1 = (t - 1) * (t - 1) := by
    have htne : t ≠ 0 := by grind
    grind
  grind

/-- Corollary: for 0 < t < 1 and |u|^2 < s, |1 + u|^2 > (1 - t) - ((1 - t)/t) * s. -/
theorem normSq_one_add_gt {u : Complex R} {t s : R} (ht0 : (0 : R) < t) (ht1 : t < 1)
    (hu : normSq u < s) :
    (1 - t) - ((1 - t) / t) * s < normSq (1 + u) := by
  have hinv_pos : (0 : R) < t⁻¹ := inv_pos_of_pos ht0
  have htne : t ≠ 0 := by grind
  have h1 := normSq_sub_sos u (-1) hinv_pos
  have heq_sub : u - (-1 : Complex R) = 1 + u := by
    rw [ext_iff]
    change (u.re - (-1) = 1 + u.re) ∧ (u.im - (-0) = 0 + u.im)
    constructor <;> grind
  rw [heq_sub] at h1
  have hnr : normSq (-1 : Complex R) = 1 := by
    change (-1 : R) * (-1) + (-0) * (-0) = 1
    grind
  rw [hnr] at h1
  have hinv_inv : (t⁻¹)⁻¹ = t := by grind
  rw [hinv_inv] at h1
  have hc : t⁻¹ - 1 = (1 - t) / t := by grind
  rw [hc] at h1
  have hc_pos : (0 : R) < (1 - t) / t := div_pos_of_pos (by grind) ht0
  have h2 : ((1 - t) / t) * normSq u < ((1 - t) / t) * s :=
    Lean.Grind.OrderedRing.mul_lt_mul_of_pos_left hu hc_pos
  grind

theorem re_gt_neg_of_normSq_lt {w : Complex R} {k : R} (hk : (0 : R) < k)
    (hw : normSq w < k * k) : -k < w.re := by
  have him := sq_nonneg w.im
  have hre : w.re * w.re < k * k := by unfold normSq at hw; grind
  exact lt_of_sq_lt_sq hk hre

end OrderedOps

end Complex

/-!
  ==========================================================================
  PART 1: EXPLICIT COUNTEREXAMPLE TO UNNORMALIZED THEOREM 3.2 (CONJECTURE)
  ==========================================================================
-/

section Counterexample

variable {R : Type} [Lean.Grind.Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]

open Complex

/-- Parameters of Theorem 3.2: alpha = 1, beta = 1, gamma = 30, delta = 30. -/
def alphaP : Complex R := ofR 1
def betaP  : Complex R := ofR 1
def gammaP : Complex R := ofR 30
def deltaP : Complex R := ofR 30
def cParam : Complex R := ofR 31

/-- Coefficients of phi(z) = (1 + b*z) / (1 + a*z):
    a = 7/10, b = 9/10 + (1/5)*i. -/
def aC : Complex R := ⟨7 / 10, 0⟩
def bC : Complex R := ⟨9 / 10, 1 / 5⟩

/-- Scaling factor M = 13/10 > 1 for f(z) = M * z. -/
def mReal : R := 13 / 10
def mC : Complex R := ofR mReal

/-- Explicit witness z0 = -19/20 - (1/10)*i in the open unit disk U. -/
def z0C : Complex R := ⟨-(19 / 20), -(1 / 10)⟩

/-- Auxiliary functions varphi(z) = 1 and phi(z) = (1 + b*z)/(1 + a*z). -/
def varphiFun (_z : Complex R) : Complex R := 1
def phiFun (z : Complex R) : Complex R := (1 + bC * z) / (1 + aC * z)

/-- Derivative phi'(z) = (b - a) / (1 + a*z)^2 and logarithmic derivative z*phi'(z)/phi(z). -/
def phiDeriv (z : Complex R) : Complex R :=
  (bC - aC) / ((1 + aC * z) * (1 + aC * z))

def zPhiLogDeriv (z : Complex R) : Complex R :=
  (bC * z) / (1 + bC * z) - (aC * z) / (1 + aC * z)

/-- Functions g(z) = z and f(z) = (13/10)*z. -/
def gFun (z : Complex R) : Complex R := z
def fFun (z : Complex R) : Complex R := mC * z

/-- u(z) = z * varphi(z) * (g(z)/z)^1 = z, and v(z) = z * varphi(z) * (f(z)/z)^1 = (13/10)*z. -/
def uFun (z : Complex R) : Complex R := z
def vFun (z : Complex R) : Complex R := mC * z

/-- U(z) = z / phi(z) = z*(1 + a*z)/(1 + b*z) and V(z) = (13/10)*U(z). -/
def UFun (z : Complex R) : Complex R := (z + aC * z * z) / (1 + bC * z)
def VFun (z : Complex R) : Complex R := mC * UFun z

/-- Exact derivative U'(z) = (1 + 2*a*z + a*b*z^2) / (1 + b*z)^2 and V'(z) = M * U'(z). -/
def UFunDeriv (z : Complex R) : Complex R :=
  (1 + ofR 2 * aC * z + aC * bC * z * z) / ((1 + bC * z) * (1 + bC * z))
def VFunDeriv (z : Complex R) : Complex R := mC * UFunDeriv z

theorem normSq_aC : normSq (aC (R := R)) = 49 / 100 := by
  change (7 / 10 : R) * (7 / 10) + 0 * 0 = 49 / 100
  grind

theorem normSq_bC : normSq (bC (R := R)) = 17 / 20 := by
  change (9 / 10 : R) * (9 / 10) + (1 / 5) * (1 / 5) = 17 / 20
  grind

theorem z0_in_disk : UnitDisk (z0C (R := R)) := by
  unfold UnitDisk normSq z0C
  change (-(19 / 20) : R) * (-(19 / 20)) + (-(1 / 10)) * (-(1 / 10)) < 1
  have hlt : (365 : R) / 400 < 1 := div_lt_of_lt_mul (by grind) (by grind)
  have heq : (-(19 / 20) : R) * (-(19 / 20)) + (-(1 / 10)) * (-(1 / 10)) = 365 / 400 := by grind
  grind

/-- Hypothesis 1: Parameters satisfy beta != 0, Re(beta + gamma) > 1, alpha + delta = beta + gamma. -/
theorem params_valid :
    (betaP (R := R)) ≠ 0 ∧
    (1 : R) < (betaP (R := R) + gammaP).re ∧
    alphaP (R := R) + deltaP = betaP + gammaP := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    rw [ext_iff] at h
    change (1 : R) = 0 ∧ (0 : R) = 0 at h
    have h01 : (0 : R) < 1 := Lean.Grind.OrderedRing.zero_lt_one
    grind
  · change (1 : R) < 1 + 30
    grind
  · rw [ext_iff]
    change ((1 : R) + 30 = 1 + 30) ∧ ((0 : R) + 0 = 0 + 0)
    grind

/-- Exact SOS lower bound: |1 + a*z|^2 > 9/100 on U. -/
theorem normSq_one_add_a_gt {z : Complex R} (hz : UnitDisk z) :
    (9 / 100 : R) < normSq (1 + aC * z) := by
  have hu : normSq (aC * z) < 49 / 100 := by
    rw [normSq_mul, normSq_aC]
    have hpos : (0 : R) < 49 / 100 := div_pos_of_pos (by grind) (by grind)
    have h1 := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_left hz hpos
    grind
  have ht0 : (0 : R) < 7 / 10 := div_pos_of_pos (by grind) (by grind)
  have ht1 : (7 / 10 : R) < 1 := div_lt_of_lt_mul (by grind) (by grind)
  have h := normSq_one_add_gt ht0 ht1 hu
  have heq : (1 - (7 / 10 : R)) - ((1 - 7 / 10) / (7 / 10)) * (49 / 100) = 9 / 100 := by grind
  grind

/-- Exact SOS lower bound: |1 + b*z|^2 > 1/168 on U. -/
theorem normSq_one_add_b_gt {z : Complex R} (hz : UnitDisk z) :
    (1 / 168 : R) < normSq (1 + bC * z) := by
  have hu : normSq (bC * z) < 17 / 20 := by
    rw [normSq_mul, normSq_bC]
    have hpos : (0 : R) < 17 / 20 := div_pos_of_pos (by grind) (by grind)
    have h1 := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_left hz hpos
    grind
  have ht0 : (0 : R) < 14 / 15 := div_pos_of_pos (by grind) (by grind)
  have ht1 : (14 / 15 : R) < 1 := div_lt_of_lt_mul (by grind) (by grind)
  have h := normSq_one_add_gt ht0 ht1 hu
  have heq : (1 - (14 / 15 : R)) - ((1 - 14 / 15) / (14 / 15)) * (17 / 20) = 1 / 168 := by grind
  grind

theorem normSq_one_add_a_pos {z : Complex R} (hz : UnitDisk z) :
    (0 : R) < normSq (1 + aC * z) := by
  have h := normSq_one_add_a_gt hz
  have h9 : (0 : R) < 9 / 100 := div_pos_of_pos (by grind) (by grind)
  grind

theorem normSq_one_add_b_pos {z : Complex R} (hz : UnitDisk z) :
    (0 : R) < normSq (1 + bC * z) := by
  have h := normSq_one_add_b_gt hz
  have h1 : (0 : R) < 1 / 168 := div_pos_of_pos (by grind) (by grind)
  grind

/-- Hypothesis 2: phi, varphi in H[1, 1] and phi(z) * varphi(z) != 0 for all z in U. -/
theorem phi_varphi_valid :
    phiFun (0 : Complex R) = 1 ∧
    varphiFun (0 : Complex R) = 1 ∧
    ∀ z : Complex R, UnitDisk z →
      1 + aC * z ≠ 0 ∧ 1 + bC * z ≠ 0 ∧ phiFun z * varphiFun z ≠ 0 := by
  refine ⟨?_, rfl, ?_⟩
  · unfold phiFun
    have h0 : (1 : Complex R) + aC * 0 = 1 := by
      rw [ext_iff]; change (1 + ((7 / 10 : R) * 0 - 0 * 0) = 1) ∧ (0 + ((7 / 10) * 0 + 0 * 0) = 0)
      constructor <;> grind
    have h1 : (1 : Complex R) + bC * 0 = 1 := by
      rw [ext_iff]; change (1 + ((9 / 10 : R) * 0 - (1 / 5) * 0) = 1) ∧ (0 + ((9 / 10) * 0 + (1 / 5) * 0) = 0)
      constructor <;> grind
    rw [h0, h1, ext_iff]
    change (1 * (1 / (1 * 1 + 0 * 0)) - 0 * ((-0) / (1 * 1 + 0 * 0)) = (1 : R)) ∧
           (1 * ((-0) / (1 * 1 + 0 * 0)) + 0 * (1 / (1 * 1 + 0 * 0)) = 0)
    constructor <;> grind
  · intro z hz
    have ha := normSq_one_add_a_pos hz
    have hb := normSq_one_add_b_pos hz
    refine ⟨ne_zero_of_normSq_pos ha, ne_zero_of_normSq_pos hb, ?_⟩
    have hnsq : (0 : R) < normSq (phiFun z * varphiFun z) := by
      unfold phiFun varphiFun
      rw [normSq_mul, normSq_div (by grind)]
      have h1 : normSq (1 : Complex R) = 1 := by change (1 : R) * 1 + 0 * 0 = 1; grind
      rw [h1]
      have hdiv := div_pos_of_pos hb ha
      grind
    exact ne_zero_of_normSq_pos hnsq

/-- Hypothesis 3: f is in Q (injective on all of C with nonzero constant derivative 13/10),
    and both g(z)/z = 1 and f(z)/z = 13/10 are nonzero everywhere. -/
theorem f_in_Q_and_nonzero_quotients :
    (∀ z1 z2 : Complex R, fFun z1 = fFun z2 → z1 = z2) ∧
    (mC (R := R) ≠ 0) ∧
    ((1 : Complex R) ≠ 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro z1 z2 h
    unfold fFun mC ofR mReal at h
    rw [ext_iff] at h ⊢
    change ((13 / 10 : R) * z1.re - 0 * z1.im = (13 / 10) * z2.re - 0 * z2.im) ∧
           ((13 / 10) * z1.im + 0 * z1.re = (13 / 10) * z2.im + 0 * z2.re) at h
    have h13 : (13 / 10 : R) ≠ 0 := by
      have hp : (0 : R) < 13 / 10 := div_pos_of_pos (by grind) (by grind)
      grind
    constructor <;> grind
  · intro h
    rw [ext_iff] at h
    change (13 / 10 : R) = 0 ∧ (0 : R) = 0 at h
    have hp : (0 : R) < 13 / 10 := div_pos_of_pos (by grind) (by grind)
    grind
  · intro h
    rw [ext_iff] at h
    change (1 : R) = 0 ∧ (0 : R) = 0 at h
    have h01 : (0 : R) < 1 := Lean.Grind.OrderedRing.zero_lt_one
    grind

/-- Algebraic identity for z*phi'(z)/phi(z) = b*z/(1+b*z) - a*z/(1+a*z). -/
theorem z_phiDeriv_div_phi_eq {z : Complex R} (hz : UnitDisk z) :
    z * phiDeriv z / phiFun z = zPhiLogDeriv z := by
  have ha := normSq_one_add_a_pos hz
  have hb := normSq_one_add_b_pos hz
  have hphi_nsq : normSq (phiFun z) ≠ 0 := by
    unfold phiFun
    rw [normSq_div (by grind)]
    have hpos := div_pos_of_pos hb ha
    grind
  rw [div_eq_iff hphi_nsq]
  -- Multiply both sides by (1 + a*z)^2 * (1 + b*z) via exact componentwise field algebra
  have ha_ne : normSq (1 + aC * z) ≠ 0 := by grind
  have hb_ne : normSq (1 + bC * z) ≠ 0 := by grind
  -- Show both sides equal (z * (b - a)) / ((1 + a*z) * (1 + a*z))
  have hlhs : z * phiDeriv z = (z * (bC - aC)) / ((1 + aC * z) * (1 + aC * z)) := by
    unfold phiDeriv
    have hden : normSq ((1 + aC * z) * (1 + aC * z)) ≠ 0 := by
      rw [normSq_mul]; have hm := mul_pos_of_pos ha ha; grind
    symm
    rw [div_eq_iff hden]
    -- z * ((b - a) / d) * d = z * (b - a)
    have h1 : ((bC - aC) / ((1 + aC * z) * (1 + aC * z))) * ((1 + aC * z) * (1 + aC * z)) = bC - aC := by
      exact ((div_eq_iff hden).mp rfl).symm
    -- Associativity of Complex.mul
    have hassoc : ∀ p q r : Complex R, (p * q) * r = p * (q * r) := by
      intro p q r; rw [ext_iff]
      change ((p.re * q.re - p.im * q.im) * r.re - (p.re * q.im + p.im * q.re) * r.im =
              p.re * (q.re * r.re - q.im * r.im) - p.im * (q.re * r.im + q.im * r.re)) ∧
             ((p.re * q.re - p.im * q.im) * r.im + (p.re * q.im + p.im * q.re) * r.re =
              p.re * (q.re * r.im + q.im * r.re) + p.im * (q.re * r.re - q.im * r.im))
      constructor <;> grind
    rw [hassoc, h1]
  -- Now prove zPhiLogDeriv z * phiFun z = (z * (b - a)) / ((1 + a*z) * (1 + a*z))
  have hrhs : zPhiLogDeriv z * phiFun z = (z * (bC - aC)) / ((1 + aC * z) * (1 + aC * z)) := by
    have hden : normSq ((1 + aC * z) * (1 + aC * z)) ≠ 0 := by
      rw [normSq_mul]; have hm := mul_pos_of_pos ha ha; grind
    symm
    rw [div_eq_iff hden]
    -- Need: z * (bC - aC) = (zPhiLogDeriv z * phiFun z) * ((1 + aC * z) * (1 + aC * z))
    -- Simplify using w1 = (bC*z)/(1+bC*z), w2 = (aC*z)/(1+aC*z), w3 = (1+bC*z)/(1+aC*z)
    let da := (1 : Complex R) + aC * z
    let db := (1 : Complex R) + bC * z
    have hw1 : ((bC * z) / db) * db = bC * z := ((div_eq_iff hb_ne).mp rfl).symm
    have hw2 : ((aC * z) / da) * da = aC * z := ((div_eq_iff ha_ne).mp rfl).symm
    have hw3 : (db / da) * da = db := ((div_eq_iff ha_ne).mp rfl).symm
    -- Expand in coordinates of (w1, w2, w3, da, db, z, aC, bC)
    let w1 := (bC * z) / db
    let w2 := (aC * z) / da
    let w3 := db / da
    change z * (bC - aC) = ((w1 - w2) * w3) * (da * da)
    -- Using w3 * da = db, ((w1 - w2) * w3) * (da * da) = (w1 * db) * da - (w2 * da) * db = (b*z)*da - (a*z)*db
    have hstep1 : ((w1 - w2) * w3) * (da * da) = (w1 * (w3 * da)) * da - (w2 * da) * (w3 * da) := by
      rw [ext_iff]
      change (((w1.re - w2.re) * w3.re - (w1.im - w2.im) * w3.im) * (da.re * da.re - da.im * da.im) -
              ((w1.re - w2.re) * w3.im + (w1.im - w2.im) * w3.re) * (da.re * da.im + da.im * da.re) =
              ((w1.re * (w3.re * da.re - w3.im * da.im) - w1.im * (w3.re * da.im + w3.im * da.re)) * da.re -
               (w1.re * (w3.re * da.im + w3.im * da.re) + w1.im * (w3.re * da.re - w3.im * da.im)) * da.im) -
              ((w2.re * da.re - w2.im * da.im) * (w3.re * da.re - w3.im * da.im) -
               (w2.re * da.im + w2.im * da.re) * (w3.re * da.im + w3.im * da.re))) ∧
             (((w1.re - w2.re) * w3.re - (w1.im - w2.im) * w3.im) * (da.re * da.im + da.im * da.re) +
              ((w1.re - w2.re) * w3.im + (w1.im - w2.im) * w3.re) * (da.re * da.re - da.im * da.im) =
              ((w1.re * (w3.re * da.re - w3.im * da.im) - w1.im * (w3.re * da.im + w3.im * da.re)) * da.im +
               (w1.re * (w3.re * da.im + w3.im * da.re) + w1.im * (w3.re * da.re - w3.im * da.im)) * da.re) -
              ((w2.re * da.re - w2.im * da.im) * (w3.re * da.im + w3.im * da.re) +
               (w2.re * da.im + w2.im * da.re) * (w3.re * da.re - w3.im * da.im)))
      constructor <;> grind
    rw [hstep1, hw3, hw1, hw2]
    -- Now prove z * (bC - aC) = (bC * z) * (1 + aC * z) - (aC * z) * (1 + bC * z)
    rw [ext_iff]
    change (z.re * (bC.re - aC.re) - z.im * (bC.im - aC.im) =
            ((bC.re * z.re - bC.im * z.im) * (1 + (aC.re * z.re - aC.im * z.im)) -
             (bC.re * z.im + bC.im * z.re) * (0 + (aC.re * z.im + aC.im * z.re))) -
            ((aC.re * z.re - aC.im * z.im) * (1 + (bC.re * z.re - bC.im * z.im)) -
             (aC.re * z.im + aC.im * z.re) * (0 + (bC.re * z.im + bC.im * z.re)))) ∧
           (z.re * (bC.im - aC.im) + z.im * (bC.re - aC.re) =
            ((bC.re * z.re - bC.im * z.im) * (0 + (aC.re * z.im + aC.im * z.re)) +
             (bC.re * z.im + bC.im * z.re) * (1 + (aC.re * z.re - aC.im * z.im))) -
            ((aC.re * z.re - aC.im * z.im) * (0 + (bC.re * z.im + bC.im * z.re)) +
             (aC.re * z.im + aC.im * z.re) * (1 + (bC.re * z.re - bC.im * z.im))))
    constructor <;> grind
  rw [hlhs, hrhs]

/-- Hypothesis 4 (Characterizing differential equation (6) of Siregar-Darus-Bulboaca 2011, p. 45):
    ((1 - 1/c)*phi(z) + (1/c)*z*phi'(z)) * U(z) + (1/c)*phi(z)*z*U'(z) = u(z),
    and identically for (V, v). This confirms U = A_{1,1,30}^{phi,1}[g] and V = A_{1,1,30}^{phi,1}[f]. -/
theorem operator_differential_eq {z : Complex R} (hz : UnitDisk z) :
    ((1 - (1 : Complex R) / cParam) * phiFun z + ((1 : Complex R) / cParam) * z * phiDeriv z) * UFun z +
      ((1 : Complex R) / cParam) * phiFun z * z * UFunDeriv z = uFun z ∧
    ((1 - (1 : Complex R) / cParam) * phiFun z + ((1 : Complex R) / cParam) * z * phiDeriv z) * VFun z +
      ((1 : Complex R) / cParam) * phiFun z * z * VFunDeriv z = vFun z := by
  have ha := normSq_one_add_a_pos hz
  have hb := normSq_one_add_b_pos hz
  have ha_ne : normSq (1 + aC * z) ≠ 0 := by grind
  have hb_ne : normSq (1 + bC * z) ≠ 0 := by grind
  -- First show phi(z) * U(z) = z
  have hphiU : phiFun z * UFun z = z := by
    unfold phiFun UFun
    let da := (1 : Complex R) + aC * z
    let db := (1 : Complex R) + bC * z
    have h1 : (db / da) * da = db := ((div_eq_iff ha_ne).mp rfl).symm
    have h2 : ((z + aC * z * z) / db) * db = z + aC * z * z := ((div_eq_iff hb_ne).mp rfl).symm
    have hnum : z + aC * z * z = z * da := by
      rw [ext_iff]
      change (z.re + ((aC.re * z.re - aC.im * z.im) * z.re - (aC.re * z.im + aC.im * z.re) * z.im) =
              z.re * (1 + (aC.re * z.re - aC.im * z.im)) - z.im * (0 + (aC.re * z.im + aC.im * z.re))) ∧
             (z.im + ((aC.re * z.re - aC.im * z.im) * z.im + (aC.re * z.im + aC.im * z.re) * z.re) =
              z.re * (0 + (aC.re * z.im + aC.im * z.re)) + z.im * (1 + (aC.re * z.re - aC.im * z.im)))
      constructor <;> grind
    -- Multiply (db/da) * ((z+a*z^2)/db) by da * db:
    let w1 := db / da
    let w2 := (z + aC * z * z) / db
    have hmul : (w1 * w2) * (da * db) = z * (da * db) := by
      have hstep : (w1 * w2) * (da * db) = (w1 * da) * (w2 * db) := by
        rw [ext_iff]
        change ((w1.re * w2.re - w1.im * w2.im) * (da.re * db.re - da.im * db.im) -
                (w1.re * w2.im + w1.im * w2.re) * (da.re * db.im + da.im * db.re) =
                (w1.re * da.re - w1.im * da.im) * (w2.re * db.re - w2.im * db.im) -
                (w1.re * da.im + w1.im * da.re) * (w2.re * db.im + w2.im * db.re)) ∧
               ((w1.re * w2.re - w1.im * w2.im) * (da.re * db.im + da.im * db.re) +
                (w1.re * w2.im + w1.im * w2.re) * (da.re * db.re - da.im * db.im) =
                (w1.re * da.re - w1.im * da.im) * (w2.re * db.im + w2.im * db.re) +
                (w1.re * da.im + w1.im * da.re) * (w2.re * db.re - w2.im * db.im))
        constructor <;> grind
      rw [hstep, h1, h2, hnum]
      rw [ext_iff]
      change (db.re * (z.re * da.re - z.im * da.im) - db.im * (z.re * da.im + z.im * da.re) =
              z.re * (da.re * db.re - da.im * db.im) - z.im * (da.re * db.im + da.im * db.re)) ∧
             (db.re * (z.re * da.im + z.im * da.re) + db.im * (z.re * da.re - z.im * da.im) =
              z.re * (da.re * db.im + da.im * db.re) + z.im * (da.re * db.re - da.im * db.im))
      constructor <;> grind
    have hdab : normSq (da * db) ≠ 0 := by
      rw [normSq_mul]; have hm := mul_pos_of_pos ha hb; grind
    have hcancel : ∀ p q r : Complex R, normSq r ≠ 0 → p * r = q * r → p = q := by
      intro p q r hr hpq
      have h1' : (p * r) / r = p := (div_eq_iff hr).mpr rfl
      have h2' : (q * r) / r = q := (div_eq_iff hr).mpr rfl
      rw [← h1', ← h2', hpq]
    exact hcancel (w1 * w2) z (da * db) hdab hmul
  -- Next show phi'(z) * U(z) + phi(z) * U'(z) = 1 (product rule for phi(z)*U(z) = z)
  have hprod : phiDeriv z * UFun z + phiFun z * UFunDeriv z = 1 := by
    unfold phiDeriv UFun phiFun UFunDeriv
    let da := (1 : Complex R) + aC * z
    let db := (1 : Complex R) + bC * z
    let d := (da * da) * (db * db)
    have hd : normSq d ≠ 0 := by
      rw [normSq_mul, normSq_mul, normSq_mul]
      have hm := mul_pos_of_pos (mul_pos_of_pos ha ha) (mul_pos_of_pos hb hb); grind
    have hcancel : ∀ p q r : Complex R, normSq r ≠ 0 → p * r = q * r → p = q := by
      intro p q r hr hpq
      have h1' : (p * r) / r = p := (div_eq_iff hr).mpr rfl
      have h2' : (q * r) / r = q := (div_eq_iff hr).mpr rfl
      rw [← h1', ← h2', hpq]
    apply hcancel _ _ d hd
    have hda2 : normSq (da * da) ≠ 0 := by rw [normSq_mul]; have hm := mul_pos_of_pos ha ha; grind
    have hdb2 : normSq (db * db) ≠ 0 := by rw [normSq_mul]; have hm := mul_pos_of_pos hb hb; grind
    let p1 := (bC - aC) / (da * da)
    let p2 := (z + aC * z * z) / db
    let p3 := db / da
    let p4 := (1 + ofR 2 * aC * z + aC * bC * z * z) / (db * db)
    have hp1 : p1 * (da * da) = bC - aC := ((div_eq_iff hda2).mp rfl).symm
    have hp2 : p2 * db = z + aC * z * z := ((div_eq_iff hb_ne).mp rfl).symm
    have hp3 : p3 * da = db := ((div_eq_iff ha_ne).mp rfl).symm
    have hp4 : p4 * (db * db) = 1 + ofR 2 * aC * z + aC * bC * z * z := ((div_eq_iff hdb2).mp rfl).symm
    have hdist : (p1 * p2 + p3 * p4) * ((da * da) * (db * db)) =
        (p1 * (da * da)) * ((p2 * db) * db) + ((p3 * da) * da) * (p4 * (db * db)) := by
      rw [ext_iff]
      change (((p1.re * p2.re - p1.im * p2.im) + (p3.re * p4.re - p3.im * p4.im)) *
              ((da.re * da.re - da.im * da.im) * (db.re * db.re - db.im * db.im) -
               (da.re * da.im + da.im * da.re) * (db.re * db.im + db.im * db.re)) -
              ((p1.re * p2.im + p1.im * p2.re) + (p3.re * p4.im + p3.im * p4.re)) *
              ((da.re * da.re - da.im * da.im) * (db.re * db.im + db.im * db.re) +
               (da.re * da.im + da.im * da.re) * (db.re * db.re - db.im * db.im)) =
              ((p1.re * (da.re * da.re - da.im * da.im) - p1.im * (da.re * da.im + da.im * da.re)) *
               ((p2.re * db.re - p2.im * db.im) * db.re - (p2.re * db.im + p2.im * db.re) * db.im) -
               (p1.re * (da.re * da.im + da.im * da.re) + p1.im * (da.re * da.re - da.im * da.im)) *
               ((p2.re * db.re - p2.im * db.im) * db.im + (p2.re * db.im + p2.im * db.re) * db.re)) +
              (((p3.re * da.re - p3.im * da.im) * da.re - (p3.re * da.im + p3.im * da.re) * da.im) *
               (p4.re * (db.re * db.re - db.im * db.im) - p4.im * (db.re * db.im + db.im * db.re)) -
               ((p3.re * da.re - p3.im * da.im) * da.im + (p3.re * da.im + p3.im * da.re) * da.re) *
               (p4.re * (db.re * db.im + db.im * db.re) + p4.im * (db.re * db.re - db.im * db.im)))) ∧
             (((p1.re * p2.re - p1.im * p2.im) + (p3.re * p4.re - p3.im * p4.im)) *
              ((da.re * da.re - da.im * da.im) * (db.re * db.im + db.im * db.re) +
               (da.re * da.im + da.im * da.re) * (db.re * db.re - db.im * db.im)) +
              ((p1.re * p2.im + p1.im * p2.re) + (p3.re * p4.im + p3.im * p4.re)) *
              ((da.re * da.re - da.im * da.im) * (db.re * db.re - db.im * db.im) -
               (da.re * da.im + da.im * da.re) * (db.re * db.im + db.im * db.re)) =
              ((p1.re * (da.re * da.re - da.im * da.im) - p1.im * (da.re * da.im + da.im * da.re)) *
               ((p2.re * db.re - p2.im * db.im) * db.im + (p2.re * db.im + p2.im * db.re) * db.re) +
               (p1.re * (da.re * da.im + da.im * da.re) + p1.im * (da.re * da.re - da.im * da.im)) *
               ((p2.re * db.re - p2.im * db.im) * db.re - (p2.re * db.im + p2.im * db.re) * db.im)) +
              (((p3.re * da.re - p3.im * da.im) * da.re - (p3.re * da.im + p3.im * da.re) * da.im) *
               (p4.re * (db.re * db.im + db.im * db.re) + p4.im * (db.re * db.re - db.im * db.im)) +
               ((p3.re * da.re - p3.im * da.im) * da.im + (p3.re * da.im + p3.im * da.re) * da.re) *
               (p4.re * (db.re * db.re - db.im * db.im) - p4.im * (db.re * db.im + db.im * db.re))))
      constructor <;> grind
    rw [hdist, hp1, hp2, hp3, hp4]
    -- Now (b - a)*(z*(1+a*z))*(1+b*z) + (1+b*z)*(1+a*z)*(1 + 2*a*z + a*b*z^2) = 1 * ((1+a*z)^2 * (1+b*z)^2)
    -- Factor out da * db! Both sides equal (da * db) * (da * db):
    have hnum_id : (bC - aC) * ((z + aC * z * z) * db) + (db * da) * (1 + ofR 2 * aC * z + aC * bC * z * z) =
        1 * ((da * da) * (db * db)) := by
      have hfactor : z + aC * z * z = z * da := by
        rw [ext_iff]
        change (z.re + ((aC.re * z.re - aC.im * z.im) * z.re - (aC.re * z.im + aC.im * z.re) * z.im) =
                z.re * (1 + (aC.re * z.re - aC.im * z.im)) - z.im * (0 + (aC.re * z.im + aC.im * z.re))) ∧
               (z.im + ((aC.re * z.re - aC.im * z.im) * z.im + (aC.re * z.im + aC.im * z.re) * z.re) =
                z.re * (0 + (aC.re * z.im + aC.im * z.re)) + z.im * (1 + (aC.re * z.re - aC.im * z.im)))
        constructor <;> grind
      rw [hfactor]
      have hinner : (bC - aC) * z + (1 + ofR 2 * aC * z + aC * bC * z * z) = da * db := by
        rw [ext_iff]
        change (((bC.re - aC.re) * z.re - (bC.im - aC.im) * z.im) +
                (1 + ((2 * aC.re - 0 * aC.im) * z.re - (2 * aC.im + 0 * aC.re) * z.im) +
                 (((aC.re * bC.re - aC.im * bC.im) * z.re - (aC.re * bC.im + aC.im * bC.re) * z.im) * z.re -
                  ((aC.re * bC.re - aC.im * bC.im) * z.im + (aC.re * bC.im + aC.im * bC.re) * z.re) * z.im)) =
                (1 + (aC.re * z.re - aC.im * z.im)) * (1 + (bC.re * z.re - bC.im * z.im)) -
                (0 + (aC.re * z.im + aC.im * z.re)) * (0 + (bC.re * z.im + bC.im * z.re))) ∧
               (((bC.re - aC.re) * z.im + (bC.im - aC.im) * z.re) +
                (0 + ((2 * aC.re - 0 * aC.im) * z.im + (2 * aC.im + 0 * aC.re) * z.re) +
                 (((aC.re * bC.re - aC.im * bC.im) * z.re - (aC.re * bC.im + aC.im * bC.re) * z.im) * z.im +
                  ((aC.re * bC.re - aC.im * bC.im) * z.im + (aC.re * bC.im + aC.im * bC.re) * z.re) * z.re)) =
                (1 + (aC.re * z.re - aC.im * z.im)) * (0 + (bC.re * z.im + bC.im * z.re)) +
                (0 + (aC.re * z.im + aC.im * z.re)) * (1 + (bC.re * z.re - bC.im * z.im)))
        constructor <;> grind
      let s := (1 : Complex R) + ofR 2 * aC * z + aC * bC * z * z
      -- (b-a)*(z*da*db) + (db*da)*s = (da*db)*((b-a)*z + s) = (da*db)*(da*db) = 1*((da*da)*(db*db))
      have hcomm : (bC - aC) * ((z * da) * db) + (db * da) * s = (da * db) * ((bC - aC) * z + s) := by
        let d0 : Complex R := bC - aC
        rw [ext_iff]
        change ((d0.re * ((z.re * da.re - z.im * da.im) * db.re - (z.re * da.im + z.im * da.re) * db.im) -
                 d0.im * ((z.re * da.re - z.im * da.im) * db.im + (z.re * da.im + z.im * da.re) * db.re)) +
                ((db.re * da.re - db.im * da.im) * s.re - (db.re * da.im + db.im * da.re) * s.im) =
                (da.re * db.re - da.im * db.im) * ((d0.re * z.re - d0.im * z.im) + s.re) -
                (da.re * db.im + da.im * db.re) * ((d0.re * z.im + d0.im * z.re) + s.im)) ∧
               ((d0.re * ((z.re * da.re - z.im * da.im) * db.im + (z.re * da.im + z.im * da.re) * db.re) +
                 d0.im * ((z.re * da.re - z.im * da.im) * db.re - (z.re * da.im + z.im * da.re) * db.im)) +
                ((db.re * da.re - db.im * da.im) * s.im + (db.re * da.im + db.im * da.re) * s.re) =
                (da.re * db.re - da.im * db.im) * ((d0.re * z.im + d0.im * z.re) + s.im) +
                (da.re * db.im + da.im * db.re) * ((d0.re * z.re - d0.im * z.im) + s.re))
        constructor <;> grind
      rw [hcomm, hinner]
      rw [ext_iff]
      change ((da.re * db.re - da.im * db.im) * (da.re * db.re - da.im * db.im) -
              (da.re * db.im + da.im * db.re) * (da.re * db.im + da.im * db.re) =
              1 * ((da.re * da.re - da.im * da.im) * (db.re * db.re - db.im * db.im) -
                   (da.re * da.im + da.im * da.re) * (db.re * db.im + db.im * db.re)) -
              0 * ((da.re * da.re - da.im * da.im) * (db.re * db.im + db.im * db.re) +
                   (da.re * da.im + da.im * da.re) * (db.re * db.re - db.im * db.im))) ∧
             ((da.re * db.re - da.im * db.im) * (da.re * db.im + da.im * db.re) +
              (da.re * db.im + da.im * db.re) * (da.re * db.re - da.im * db.im) =
              1 * ((da.re * da.re - da.im * da.im) * (db.re * db.im + db.im * db.re) +
                   (da.re * da.im + da.im * da.re) * (db.re * db.re - db.im * db.im)) +
              0 * ((da.re * da.re - da.im * da.im) * (db.re * db.re - db.im * db.im) -
                   (da.re * da.im + da.im * da.re) * (db.re * db.im + db.im * db.re)))
      constructor <;> grind
    exact hnum_id
  -- Combine hphiU and hprod to obtain both differential equations!
  let k := (1 : Complex R) / cParam
  have h1eq : ((1 - k) * phiFun z + k * z * phiDeriv z) * UFun z + k * phiFun z * z * UFunDeriv z =
      (1 - k) * (phiFun z * UFun z) + k * z * (phiDeriv z * UFun z + phiFun z * UFunDeriv z) := by
    let ph := phiFun z; let ph' := phiDeriv z; let Uv := UFun z; let Uv' := UFunDeriv z
    rw [ext_iff]
    change (((1 - k.re) * ph.re - (0 - k.im) * ph.im + ((k.re * z.re - k.im * z.im) * ph'.re - (k.re * z.im + k.im * z.re) * ph'.im)) * Uv.re -
            ((1 - k.re) * ph.im + (0 - k.im) * ph.re + ((k.re * z.re - k.im * z.im) * ph'.im + (k.re * z.im + k.im * z.re) * ph'.re)) * Uv.im +
            (((k.re * ph.re - k.im * ph.im) * z.re - (k.re * ph.im + k.im * ph.re) * z.im) * Uv'.re -
             ((k.re * ph.re - k.im * ph.im) * z.im + (k.re * ph.im + k.im * ph.re) * z.re) * Uv'.im) =
            ((1 - k.re) * (ph.re * Uv.re - ph.im * Uv.im) - (0 - k.im) * (ph.re * Uv.im + ph.im * Uv.re)) +
            ((k.re * z.re - k.im * z.im) * ((ph'.re * Uv.re - ph'.im * Uv.im) + (ph.re * Uv'.re - ph.im * Uv'.im)) -
             (k.re * z.im + k.im * z.re) * ((ph'.re * Uv.im + ph'.im * Uv.re) + (ph.re * Uv'.im + ph.im * Uv'.re)))) ∧
           (((1 - k.re) * ph.re - (0 - k.im) * ph.im + ((k.re * z.re - k.im * z.im) * ph'.re - (k.re * z.im + k.im * z.re) * ph'.im)) * Uv.im +
            ((1 - k.re) * ph.im + (0 - k.im) * ph.re + ((k.re * z.re - k.im * z.im) * ph'.im + (k.re * z.im + k.im * z.re) * ph'.re)) * Uv.re +
            (((k.re * ph.re - k.im * ph.im) * z.re - (k.re * ph.im + k.im * ph.re) * z.im) * Uv'.im +
             ((k.re * ph.re - k.im * ph.im) * z.im + (k.re * ph.im + k.im * ph.re) * z.re) * Uv'.re) =
            ((1 - k.re) * (ph.re * Uv.im + ph.im * Uv.re) + (0 - k.im) * (ph.re * Uv.re - ph.im * Uv.im)) +
            ((k.re * z.re - k.im * z.im) * ((ph'.re * Uv.im + ph'.im * Uv.re) + (ph.re * Uv'.im + ph.im * Uv'.re)) +
             (k.re * z.im + k.im * z.re) * ((ph'.re * Uv.re - ph'.im * Uv.im) + (ph.re * Uv'.re - ph.im * Uv'.im))))
    constructor <;> grind
  have hmainU : ((1 - k) * phiFun z + k * z * phiDeriv z) * UFun z + k * phiFun z * z * UFunDeriv z = uFun z := by
    rw [h1eq, hphiU, hprod]
    unfold uFun
    rw [ext_iff]
    change (((1 - k.re) * z.re - (0 - k.im) * z.im) + ((k.re * z.re - k.im * z.im) * 1 - (k.re * z.im + k.im * z.re) * 0) = z.re) ∧
           (((1 - k.re) * z.im + (0 - k.im) * z.re) + ((k.re * z.re - k.im * z.im) * 0 + (k.re * z.im + k.im * z.re) * 1) = z.im)
    constructor <;> grind
  refine ⟨hmainU, ?_⟩
  unfold VFun VFunDeriv vFun
  have hscale : ((1 - k) * phiFun z + k * z * phiDeriv z) * (mC * UFun z) +
      k * phiFun z * z * (mC * UFunDeriv z) =
      mC * (((1 - k) * phiFun z + k * z * phiDeriv z) * UFun z + k * phiFun z * z * UFunDeriv z) := by
    let A1 := (1 - k) * phiFun z + k * z * phiDeriv z
    let A2 := k * phiFun z * z
    let Uv := UFun z; let Uv' := UFunDeriv z
    rw [ext_iff]
    change ((A1.re * (mC.re * Uv.re - mC.im * Uv.im) - A1.im * (mC.re * Uv.im + mC.im * Uv.re)) +
            (A2.re * (mC.re * Uv'.re - mC.im * Uv'.im) - A2.im * (mC.re * Uv'.im + mC.im * Uv'.re)) =
            mC.re * ((A1.re * Uv.re - A1.im * Uv.im) + (A2.re * Uv'.re - A2.im * Uv'.im)) -
            mC.im * ((A1.re * Uv.im + A1.im * Uv.re) + (A2.re * Uv'.im + A2.im * Uv'.re))) ∧
           ((A1.re * (mC.re * Uv.im + mC.im * Uv.re) + A1.im * (mC.re * Uv.re - mC.im * Uv.im)) +
            (A2.re * (mC.re * Uv'.im + mC.im * Uv'.re) + A2.im * (mC.re * Uv'.re - mC.im * Uv'.im)) =
            mC.re * ((A1.re * Uv.im + A1.im * Uv.re) + (A2.re * Uv'.im + A2.im * Uv'.re)) +
            mC.im * ((A1.re * Uv.re - A1.im * Uv.im) + (A2.re * Uv'.re - A2.im * Uv'.im)))
    constructor <;> grind
  rw [hscale, hmainU]
  rfl

/-- Hypothesis 5 (Condition (4) of Theorem 3.2, p. 44):
    Re(1 + z*u''(z)/u'(z) + z*phi'(z)/phi(z)) > (1 - (beta + gamma))/2 = -15 for all z in U. -/
theorem condition_4_holds {z : Complex R} (hz : UnitDisk z) :
    (1 - (betaP (R := R) + gammaP).re) / 2 < (1 + 0 + z * phiDeriv z / phiFun z).re := by
  rw [z_phiDeriv_div_phi_eq hz]
  unfold zPhiLogDeriv
  have ha := normSq_one_add_a_gt hz
  have hb := normSq_one_add_b_gt hz
  have ha_pos := normSq_one_add_a_pos hz
  have hb_pos := normSq_one_add_b_pos hz
  -- Bound |b*z / (1+b*z)|^2 < 144 = 12^2
  have h1 : normSq ((bC * z) / (1 + bC * z)) < 12 * 12 := by
    rw [normSq_div (by grind)]
    have hnum : normSq (bC * z) < 17 / 20 := by
      rw [normSq_mul, normSq_bC]
      have hpos : (0 : R) < 17 / 20 := div_pos_of_pos (by grind) (by grind)
      have hm := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_left hz hpos
      grind
    apply div_lt_of_lt_mul hb_pos
    have h144 : (12 * 12 : R) * (1 / 168) < (12 * 12) * normSq (1 + bC * z) :=
      Lean.Grind.OrderedRing.mul_lt_mul_of_pos_left hb (by grind)
    have hcmp : (17 / 20 : R) < (12 * 12) * (1 / 168) := by
      have hsub : (12 * 12 : R) * (1 / 168) - 17 / 20 = 1 / 140 := by grind
      have hpos : (0 : R) < 1 / 140 := div_pos_of_pos (by grind) (by grind)
      grind
    grind
  -- Bound |-a*z / (1+a*z)|^2 < 9 = 3^2
  have h2 : normSq (-((aC * z) / (1 + aC * z))) < 3 * 3 := by
    rw [normSq_neg, normSq_div (by grind)]
    have hnum : normSq (aC * z) < 49 / 100 := by
      rw [normSq_mul, normSq_aC]
      have hpos : (0 : R) < 49 / 100 := div_pos_of_pos (by grind) (by grind)
      have hm := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_left hz hpos
      grind
    apply div_lt_of_lt_mul ha_pos
    have h9 : (3 * 3 : R) * (9 / 100) < (3 * 3) * normSq (1 + aC * z) :=
      Lean.Grind.OrderedRing.mul_lt_mul_of_pos_left ha (by grind)
    have hcmp : (49 / 100 : R) < (3 * 3) * (9 / 100) := by
      have hsub : (3 * 3 : R) * (9 / 100) - 49 / 100 = 32 / 100 := by grind
      have hpos : (0 : R) < 32 / 100 := div_pos_of_pos (by grind) (by grind)
      grind
    grind
  have hre1 : -(12 : R) < ((bC * z) / (1 + bC * z)).re :=
    re_gt_neg_of_normSq_lt (by grind) h1
  have hre2 : -(3 : R) < (-((aC * z) / (1 + aC * z))).re :=
    re_gt_neg_of_normSq_lt (by grind) h2
  change (1 - (1 + 30 : R)) / 2 < (1 + 0) + (((bC * z) / (1 + bC * z)).re - ((aC * z) / (1 + aC * z)).re)
  change -(3 : R) < -(((aC * z) / (1 + aC * z)).re) at hre2
  have hbound : (1 - (1 + 30 : R)) / 2 = -15 := by grind
  grind

/-- Exact SOS certificate for univalence of U and V:
    |1 + a*z|^2 - |a|^2 * |1 + b*z|^2 > 0 for all z in U. -/
theorem univalence_sos {z : Complex R} (hz : UnitDisk z) :
    normSq aC * normSq (1 + bC * z) < normSq (1 + aC * z) := by
  have h1 : (0 : R) < 1 - (z.re * z.re + z.im * z.im) := by
    unfold UnitDisk normSq at hz; grind
  have hp1 : (0 : R) < (13 / 100 : R) * (1 - (z.re * z.re + z.im * z.im)) :=
    mul_pos_of_pos (div_pos_of_pos (by grind) (by grind)) h1
  have hp2 : (0 : R) ≤ (407 / 2000 : R) * ((z.re + 14 / 11) * (z.re + 14 / 11)) :=
    mul_nonneg_of_nonneg (by have h := div_pos_of_pos (R := R) (a := 407) (b := 2000) (by grind) (by grind); grind)
      (sq_nonneg _)
  have hp3 : (0 : R) ≤ (407 / 2000 : R) * ((z.im + 196 / 407) * (z.im + 196 / 407)) :=
    mul_nonneg_of_nonneg (by have h := div_pos_of_pos (R := R) (a := 407) (b := 2000) (by grind) (by grind); grind)
      (sq_nonneg _)
  have hp4 : (0 : R) < (129 / 40700 : R) := div_pos_of_pos (by grind) (by grind)
  have hid : normSq (1 + aC * z) - normSq aC * normSq (1 + bC * z) =
      (13 / 100 : R) * (1 - (z.re * z.re + z.im * z.im)) +
      (407 / 2000) * ((z.re + 14 / 11) * (z.re + 14 / 11)) +
      (407 / 2000) * ((z.im + 196 / 407) * (z.im + 196 / 407)) +
      (129 / 40700) := by
    change ((1 + ((7 / 10 : R) * z.re - 0 * z.im)) * (1 + ((7 / 10) * z.re - 0 * z.im)) +
            (0 + ((7 / 10) * z.im + 0 * z.re)) * (0 + ((7 / 10) * z.im + 0 * z.re))) -
           ((7 / 10) * (7 / 10) + 0 * 0) *
           ((1 + ((9 / 10) * z.re - (1 / 5) * z.im)) * (1 + ((9 / 10) * z.re - (1 / 5) * z.im)) +
            (0 + ((9 / 10) * z.im + (1 / 5) * z.re)) * (0 + ((9 / 10) * z.im + (1 / 5) * z.re))) =
           (13 / 100) * (1 - (z.re * z.re + z.im * z.im)) +
           (407 / 2000) * ((z.re + 14 / 11) * (z.re + 14 / 11)) +
           (407 / 2000) * ((z.im + 196 / 407) * (z.im + 196 / 407)) +
           (129 / 40700)
    grind
  grind

/-- Hypothesis 6: Both v(z) and V(z) are univalent (injective) on U. -/
theorem v_univalent : Univalent (vFun (R := R)) := by
  intro z1 z2 _ _ h
  exact (f_in_Q_and_nonzero_quotients.1) z1 z2 h

theorem U_univalent : Univalent (UFun (R := R)) := by
  intro z1 z2 hz1 hz2 hU
  unfold UFun at hU
  have hb1 := normSq_one_add_b_pos hz1
  have hb2 := normSq_one_add_b_pos hz2
  have hb1_ne : normSq (1 + bC * z1) ≠ 0 := by grind
  have hb2_ne : normSq (1 + bC * z2) ≠ 0 := by grind
  -- Cross-multiply U(z1) = U(z2):
  have h1 := ((div_eq_iff hb1_ne).mp hU)
  -- (z1 + a*z1^2) = ((z2 + a*z2^2)/(1+b*z2)) * (1+b*z1)
  have hcross : (z1 + aC * z1 * z1) * (1 + bC * z2) = (z2 + aC * z2 * z2) * (1 + bC * z1) := by
    let w := (z2 + aC * z2 * z2) / (1 + bC * z2)
    have hw : w * (1 + bC * z2) = z2 + aC * z2 * z2 := ((div_eq_iff hb2_ne).mp rfl).symm
    rw [h1]
    have hcomm : (w * (1 + bC * z1)) * (1 + bC * z2) = (w * (1 + bC * z2)) * (1 + bC * z1) := by
      let d1 := (1 : Complex R) + bC * z1; let d2 := (1 : Complex R) + bC * z2
      rw [ext_iff]
      change ((w.re * d1.re - w.im * d1.im) * d2.re - (w.re * d1.im + w.im * d1.re) * d2.im =
              (w.re * d2.re - w.im * d2.im) * d1.re - (w.re * d2.im + w.im * d2.re) * d1.im) ∧
             ((w.re * d1.re - w.im * d1.im) * d2.im + (w.re * d1.im + w.im * d1.re) * d2.re =
              (w.re * d2.re - w.im * d2.im) * d1.im + (w.re * d2.im + w.im * d2.re) * d1.re)
      constructor <;> grind
    rw [hcomm, hw]
  -- Factor: (z1 - z2) * (1 + a*(z1 + z2) + a*b*z1*z2) = 0
  have hfac : (z1 - z2) * (1 + aC * (z1 + z2) + aC * bC * z1 * z2) = 0 := by
    rw [ext_iff] at hcross ⊢
    change ((z1.re - z2.re) *
            (1 + (aC.re * (z1.re + z2.re) - aC.im * (z1.im + z2.im)) +
             (((aC.re * bC.re - aC.im * bC.im) * z1.re - (aC.re * bC.im + aC.im * bC.re) * z1.im) * z2.re -
              ((aC.re * bC.re - aC.im * bC.im) * z1.im + (aC.re * bC.im + aC.im * bC.re) * z1.re) * z2.im)) -
            (z1.im - z2.im) *
            (0 + (aC.re * (z1.im + z2.im) + aC.im * (z1.re + z2.re)) +
             (((aC.re * bC.re - aC.im * bC.im) * z1.re - (aC.re * bC.im + aC.im * bC.re) * z1.im) * z2.im +
              ((aC.re * bC.re - aC.im * bC.im) * z1.im + (aC.re * bC.im + aC.im * bC.re) * z1.re) * z2.re)) = 0) ∧
           ((z1.re - z2.re) *
            (0 + (aC.re * (z1.im + z2.im) + aC.im * (z1.re + z2.re)) +
             (((aC.re * bC.re - aC.im * bC.im) * z1.re - (aC.re * bC.im + aC.im * bC.re) * z1.im) * z2.im +
              ((aC.re * bC.re - aC.im * bC.im) * z1.im + (aC.re * bC.im + aC.im * bC.re) * z1.re) * z2.re)) +
            (z1.im - z2.im) *
            (1 + (aC.re * (z1.re + z2.re) - aC.im * (z1.im + z2.im)) +
             (((aC.re * bC.re - aC.im * bC.im) * z1.re - (aC.re * bC.im + aC.im * bC.re) * z1.im) * z2.re -
              ((aC.re * bC.re - aC.im * bC.im) * z1.im + (aC.re * bC.im + aC.im * bC.re) * z1.re) * z2.im)) = 0)
    change ((z1.re + ((aC.re * z1.re - aC.im * z1.im) * z1.re - (aC.re * z1.im + aC.im * z1.re) * z1.im)) *
            (1 + (bC.re * z2.re - bC.im * z2.im)) -
            (z1.im + ((aC.re * z1.re - aC.im * z1.im) * z1.im + (aC.re * z1.im + aC.im * z1.re) * z1.re)) *
            (0 + (bC.re * z2.im + bC.im * z2.re)) =
            (z2.re + ((aC.re * z2.re - aC.im * z2.im) * z2.re - (aC.re * z2.im + aC.im * z2.re) * z2.im)) *
            (1 + (bC.re * z1.re - bC.im * z1.im)) -
            (z2.im + ((aC.re * z2.re - aC.im * z2.im) * z2.im + (aC.re * z2.im + aC.im * z2.re) * z2.re)) *
            (0 + (bC.re * z1.im + bC.im * z1.re))) ∧
           ((z1.re + ((aC.re * z1.re - aC.im * z1.im) * z1.re - (aC.re * z1.im + aC.im * z1.re) * z1.im)) *
            (0 + (bC.re * z2.im + bC.im * z2.re)) +
            (z1.im + ((aC.re * z1.re - aC.im * z1.im) * z1.im + (aC.re * z1.im + aC.im * z1.re) * z1.re)) *
            (1 + (bC.re * z2.re - bC.im * z2.im)) =
            (z2.re + ((aC.re * z2.re - aC.im * z2.im) * z2.re - (aC.re * z2.im + aC.im * z2.re) * z2.im)) *
            (0 + (bC.re * z1.im + bC.im * z1.re)) +
            (z2.im + ((aC.re * z2.re - aC.im * z2.im) * z2.im + (aC.re * z2.im + aC.im * z2.re) * z2.re)) *
            (1 + (bC.re * z1.re - bC.im * z1.im))) at hcross
    constructor <;> grind
  -- Show the second factor is nonzero via univalence_sos!
  have hsec_ne : normSq (1 + aC * (z1 + z2) + aC * bC * z1 * z2) ≠ 0 := by
    intro h0
    have hzero : 1 + aC * (z1 + z2) + aC * bC * z1 * z2 = 0 := by
      let q := 1 + aC * (z1 + z2) + aC * bC * z1 * z2
      have hre := sq_nonneg q.re
      have him := sq_nonneg q.im
      unfold normSq at h0
      have hr0 : q.re * q.re = 0 := by grind
      have hi0 : q.im * q.im = 0 := by grind
      have hreq : q.re = 0 := by grind
      have hieq : q.im = 0 := by grind
      rw [ext_iff]; exact ⟨hreq, hieq⟩
    -- From 1 + a*(z1+z2) + a*b*z1*z2 = 0, we get 1 + a*z1 = -(a * z2 * (1 + b*z1))
    have heq : 1 + aC * z1 = -(aC * z2 * (1 + bC * z1)) := by
      rw [ext_iff] at hzero ⊢
      change (1 + (aC.re * (z1.re + z2.re) - aC.im * (z1.im + z2.im)) +
              (((aC.re * bC.re - aC.im * bC.im) * z1.re - (aC.re * bC.im + aC.im * bC.re) * z1.im) * z2.re -
               ((aC.re * bC.re - aC.im * bC.im) * z1.im + (aC.re * bC.im + aC.im * bC.re) * z1.re) * z2.im) = 0) ∧
             (0 + (aC.re * (z1.im + z2.im) + aC.im * (z1.re + z2.re)) +
              (((aC.re * bC.re - aC.im * bC.im) * z1.re - (aC.re * bC.im + aC.im * bC.re) * z1.im) * z2.im +
               ((aC.re * bC.re - aC.im * bC.im) * z1.im + (aC.re * bC.im + aC.im * bC.re) * z1.re) * z2.re) = 0) at hzero
      change (1 + (aC.re * z1.re - aC.im * z1.im) =
              -((aC.re * z2.re - aC.im * z2.im) * (1 + (bC.re * z1.re - bC.im * z1.im)) -
                (aC.re * z2.im + aC.im * z2.re) * (0 + (bC.re * z1.im + bC.im * z1.re)))) ∧
             (0 + (aC.re * z1.im + aC.im * z1.re) =
              -((aC.re * z2.re - aC.im * z2.im) * (0 + (bC.re * z1.im + bC.im * z1.re)) +
                (aC.re * z2.im + aC.im * z2.re) * (1 + (bC.re * z1.re - bC.im * z1.im))))
      constructor <;> grind
    have hnsq := congrArg normSq heq
    rw [normSq_neg, normSq_mul, normSq_mul] at hnsq
    have hsos := univalence_sos hz1
    have hprod_le : normSq aC * normSq z2 * normSq (1 + bC * z1) ≤
        normSq aC * normSq (1 + bC * z1) := by
      have ha_nn := normSq_nonneg (aC (R := R))
      have h1_lt : normSq z2 ≤ 1 := by unfold UnitDisk at hz2; grind
      have hstep1 : normSq aC * normSq z2 ≤ normSq aC * 1 := by
        have hdiff : (0 : R) ≤ normSq aC * (1 - normSq z2) := mul_nonneg_of_nonneg ha_nn (by grind)
        grind
      have hstep2 : (0 : R) ≤ (normSq aC - normSq aC * normSq z2) * normSq (1 + bC * z1) :=
        mul_nonneg_of_nonneg (by grind) (by grind)
      grind
    grind
  -- Hence normSq (z1 - z2) = 0, so z1 = z2
  have hfac_nsq := congrArg normSq hfac
  rw [normSq_mul] at hfac_nsq
  change normSq (z1 - z2) * normSq (1 + aC * (z1 + z2) + aC * bC * z1 * z2) = 0 * 0 + 0 * 0 at hfac_nsq
  have hz12_nsq : normSq (z1 - z2) = 0 := by grind
  have hre := sq_nonneg (z1.re - z2.re)
  have him := sq_nonneg (z1.im - z2.im)
  change (z1.re - z2.re) * (z1.re - z2.re) + (z1.im - z2.im) * (z1.im - z2.im) = 0 at hz12_nsq
  have hr0 : (z1.re - z2.re) * (z1.re - z2.re) = 0 := by grind
  have hi0 : (z1.im - z2.im) * (z1.im - z2.im) = 0 := by grind
  rw [ext_iff]
  constructor <;> grind

theorem V_univalent : Univalent (VFun (R := R)) := by
  intro z1 z2 hz1 hz2 hV
  unfold VFun at hV
  have hU : UFun z1 = UFun z2 := (f_in_Q_and_nonzero_quotients.1) (UFun z1) (UFun z2) hV
  exact U_univalent z1 z2 hz1 hz2 hU

/-- Hypothesis 7: Subordination u(z) < v(z) holds on U. -/
theorem u_subordinate_v : Subordinate (uFun (R := R)) (vFun (R := R)) := by
  constructor
  · unfold uFun vFun mC ofR mReal
    rw [ext_iff]
    change (0 = (13 / 10 : R) * 0 - 0 * 0) ∧ (0 = (13 / 10) * 0 + 0 * 0)
    constructor <;> grind
  · intro z hz
    refine ⟨ofR (10 / 13) * z, ?_, ?_⟩
    · unfold UnitDisk at hz ⊢
      rw [normSq_mul]
      have hnsq : normSq (ofR (10 / 13 : R)) = 100 / 169 := by
        change (10 / 13 : R) * (10 / 13) + 0 * 0 = 100 / 169; grind
      rw [hnsq]
      have hpos : (0 : R) < 100 / 169 := div_pos_of_pos (by grind) (by grind)
      have hlt1 : (100 / 169 : R) < 1 := div_lt_of_lt_mul (by grind) (by grind)
      have hm := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_left hz hpos
      grind
    · unfold uFun vFun mC ofR mReal
      rw [ext_iff]
      change (z.re = (13 / 10 : R) * ((10 / 13) * z.re - 0 * z.im) - 0 * ((10 / 13) * z.im + 0 * z.re)) ∧
             (z.im = (13 / 10) * ((10 / 13) * z.im + 0 * z.re) + 0 * ((10 / 13) * z.re - 0 * z.im))
      constructor <;> grind

/-- Exact target value w0 = (10/13) * U(z0) = -2013/4394 - (1370/2197)*i. -/
def w0C : Complex R := ⟨-(2013 / 4394), -(1370 / 2197)⟩

theorem UFun_z0_eq : UFun (z0C (R := R)) = mC * w0C := by
  unfold UFun
  have hb0 := normSq_one_add_b_pos (z0_in_disk (R := R))
  rw [div_eq_iff (by grind)]
  unfold z0C aC bC mC ofR mReal w0C
  rw [ext_iff]
  change ((-(19 / 20) : R) +
          (((7 / 10) * (-(19 / 20)) - 0 * (-(1 / 10))) * (-(19 / 20)) -
           ((7 / 10) * (-(1 / 10)) + 0 * (-(19 / 20))) * (-(1 / 10))) =
          ((13 / 10) * (-(2013 / 4394)) - 0 * (-(1370 / 2197))) *
          (1 + ((9 / 10) * (-(19 / 20)) - (1 / 5) * (-(1 / 10)))) -
          ((13 / 10) * (-(1370 / 2197)) + 0 * (-(2013 / 4394))) *
          (0 + ((9 / 10) * (-(1 / 10)) + (1 / 5) * (-(19 / 20))))) ∧
         ((-(1 / 10) : R) +
          (((7 / 10) * (-(19 / 20)) - 0 * (-(1 / 10))) * (-(1 / 10)) +
           ((7 / 10) * (-(1 / 10)) + 0 * (-(19 / 20))) * (-(19 / 20))) =
          ((13 / 10) * (-(2013 / 4394)) - 0 * (-(1370 / 2197))) *
          (0 + ((9 / 10) * (-(1 / 10)) + (1 / 5) * (-(19 / 20)))) +
          ((13 / 10) * (-(1370 / 2197)) + 0 * (-(2013 / 4394))) *
          (1 + ((9 / 10) * (-(19 / 20)) - (1 / 5) * (-(1 / 10)))))
  constructor <;> grind

/-- Rational root approximations for P(z) = a*z^2 + (1 - b*w0)*z - w0 = 0. -/
def r1q : Complex R := ⟨-(8301 / 10000), -(6509 / 10000)⟩
def r2q : Complex R := ⟨-(10093 / 10000), -(2817 / 10000)⟩

/-- Core disproof lemma: For every z in U, V(z) != U(z0). -/
theorem V_ne_U_z0 {z : Complex R} (hz : UnitDisk z) :
    VFun z ≠ UFun (z0C (R := R)) := by
  intro hEq
  rw [UFun_z0_eq] at hEq
  unfold VFun at hEq
  have hUw0 : UFun z = w0C := (f_in_Q_and_nonzero_quotients.1) (UFun z) w0C hEq
  unfold UFun at hUw0
  have hbz := normSq_one_add_b_pos hz
  have hpoly : aC * z * z + (1 - bC * w0C) * z - w0C = 0 := by
    have hmul := (div_eq_iff (by grind : normSq (1 + bC * z) ≠ 0)).mp hUw0
    rw [ext_iff] at hmul ⊢
    change (z.re + ((aC.re * z.re - aC.im * z.im) * z.re - (aC.re * z.im + aC.im * z.re) * z.im) =
            w0C.re * (1 + (bC.re * z.re - bC.im * z.im)) - w0C.im * (0 + (bC.re * z.im + bC.im * z.re))) ∧
           (z.im + ((aC.re * z.re - aC.im * z.im) * z.im + (aC.re * z.im + aC.im * z.re) * z.re) =
            w0C.re * (0 + (bC.re * z.im + bC.im * z.re)) + w0C.im * (1 + (bC.re * z.re - bC.im * z.im))) at hmul
    change (((aC.re * z.re - aC.im * z.im) * z.re - (aC.re * z.im + aC.im * z.re) * z.im) +
            ((1 - (bC.re * w0C.re - bC.im * w0C.im)) * z.re - (0 - (bC.re * w0C.im + bC.im * w0C.re)) * z.im) -
            w0C.re = 0) ∧
           (((aC.re * z.re - aC.im * z.im) * z.im + (aC.re * z.im + aC.im * z.re) * z.re) +
            ((1 - (bC.re * w0C.re - bC.im * w0C.im)) * z.im + (0 - (bC.re * w0C.im + bC.im * w0C.re)) * z.re) -
            w0C.im = 0)
    constructor <;> grind
  -- Write P(z) = a*(z - r1q)*(z - r2q) + (e1*z + e0) = 0
  let e1 : Complex R := (1 - bC * w0C) + aC * (r1q + r2q)
  let e0 : Complex R := -w0C - aC * (r1q * r2q)
  have hsplit : aC * (z - r1q) * (z - r2q) = -(e1 * z + e0) := by
    rw [ext_iff] at hpoly ⊢
    change (((aC.re * z.re - aC.im * z.im) * z.re - (aC.re * z.im + aC.im * z.re) * z.im) +
            ((1 - (bC.re * w0C.re - bC.im * w0C.im)) * z.re - (0 - (bC.re * w0C.im + bC.im * w0C.re)) * z.im) -
            w0C.re = 0) ∧
           (((aC.re * z.re - aC.im * z.im) * z.im + (aC.re * z.im + aC.im * z.re) * z.re) +
            ((1 - (bC.re * w0C.re - bC.im * w0C.im)) * z.im + (0 - (bC.re * w0C.im + bC.im * w0C.re)) * z.re) -
            w0C.im = 0) at hpoly
    change ((aC.re * (z.re - r1q.re) - aC.im * (z.im - r1q.im)) * (z.re - r2q.re) -
            (aC.re * (z.im - r1q.im) + aC.im * (z.re - r1q.re)) * (z.im - r2q.im) =
            -(((1 - (bC.re * w0C.re - bC.im * w0C.im) + (aC.re * (r1q.re + r2q.re) - aC.im * (r1q.im + r2q.im))) * z.re -
               (0 - (bC.re * w0C.im + bC.im * w0C.re) + (aC.re * (r1q.im + r2q.im) + aC.im * (r1q.re + r2q.re))) * z.im) +
              (-w0C.re - (aC.re * (r1q.re * r2q.re - r1q.im * r2q.im) - aC.im * (r1q.re * r2q.im + r1q.im * r2q.re))))) ∧
           ((aC.re * (z.re - r1q.re) - aC.im * (z.im - r1q.im)) * (z.im - r2q.im) +
            (aC.re * (z.im - r1q.im) + aC.im * (z.re - r1q.re)) * (z.re - r2q.re) =
            -(((1 - (bC.re * w0C.re - bC.im * w0C.im) + (aC.re * (r1q.re + r2q.re) - aC.im * (r1q.im + r2q.im))) * z.im +
               (0 - (bC.re * w0C.im + bC.im * w0C.re) + (aC.re * (r1q.im + r2q.im) + aC.im * (r1q.re + r2q.re))) * z.re) +
              (-w0C.im - (aC.re * (r1q.re * r2q.im + r1q.im * r2q.re) + aC.im * (r1q.re * r2q.re - r1q.im * r2q.im)))))
    constructor <;> grind
  -- Lower bound on normSq (a * (z - r1q) * (z - r2q)):
  have hr1_gt : (21 / 20 : R) * (21 / 20) < normSq (r1q (R := R)) := by
    change (21 / 20 : R) * (21 / 20) < (-(8301 / 10000)) * (-(8301 / 10000)) + (-(6509 / 10000)) * (-(6509 / 10000))
    have hdiff : (-(8301 / 10000) : R) * (-(8301 / 10000)) + (-(6509 / 10000)) * (-(6509 / 10000)) -
        (21 / 20) * (21 / 20) = 511841 / 50000000 := by grind
    have hpos : (0 : R) < 511841 / 50000000 := div_pos_of_pos (by grind) (by grind)
    grind
  have hr2_gt : (26 / 25 : R) * (26 / 25) < normSq (r2q (R := R)) := by
    change (26 / 25 : R) * (26 / 25) < (-(10093 / 10000)) * (-(10093 / 10000)) + (-(2817 / 10000)) * (-(2817 / 10000))
    have hdiff : (-(10093 / 10000) : R) * (-(10093 / 10000)) + (-(2817 / 10000)) * (-(2817 / 10000)) -
        (26 / 25) * (26 / 25) = 822069 / 50000000 := by grind
    have hpos : (0 : R) < 822069 / 50000000 := div_pos_of_pos (by grind) (by grind)
    grind
  have ht1 : (1 : R) < 21 / 20 := by
    have hsub : (21 / 20 : R) - 1 = 1 / 20 := by grind
    have hpos : (0 : R) < 1 / 20 := div_pos_of_pos (by grind) (by grind)
    grind
  have ht2 : (1 : R) < 26 / 25 := by
    have hsub : (26 / 25 : R) - 1 = 1 / 25 := by grind
    have hpos : (0 : R) < 1 / 25 := div_pos_of_pos (by grind) (by grind)
    grind
  have hzr1 : (1 / 400 : R) < normSq (z - r1q) := by
    have h := normSq_sub_gt ht1 hz hr1_gt
    have heq : ((21 / 20 : R) - 1) * ((21 / 20) - 1) = 1 / 400 := by grind
    grind
  have hzr2 : (1 / 625 : R) < normSq (z - r2q) := by
    have h := normSq_sub_gt ht2 hz hr2_gt
    have heq : ((26 / 25 : R) - 1) * ((26 / 25) - 1) = 1 / 625 := by grind
    grind
  have hlhs_gt : (49 / 25000000 : R) < normSq (aC * (z - r1q) * (z - r2q)) := by
    rw [normSq_mul, normSq_mul, normSq_aC]
    have hp1 : (0 : R) < 49 / 100 := div_pos_of_pos (by grind) (by grind)
    have hp2 : (0 : R) < 1 / 400 := div_pos_of_pos (by grind) (by grind)
    have hp3 : (0 : R) < 1 / 625 := div_pos_of_pos (by grind) (by grind)
    have hm1 : (49 / 100 : R) * (1 / 400) < (49 / 100) * normSq (z - r1q) :=
      Lean.Grind.OrderedRing.mul_lt_mul_of_pos_left hzr1 hp1
    have hm2 : ((49 / 100 : R) * (1 / 400)) * (1 / 625) <
        ((49 / 100) * normSq (z - r1q)) * normSq (z - r2q) := by
      have ha1 : ((49 / 100 : R) * (1 / 400)) * (1 / 625) <
          ((49 / 100) * normSq (z - r1q)) * (1 / 625) :=
        Lean.Grind.OrderedRing.mul_lt_mul_of_pos_right hm1 hp3
      have ha2 : ((49 / 100 : R) * normSq (z - r1q)) * (1 / 625) <
          ((49 / 100) * normSq (z - r1q)) * normSq (z - r2q) :=
        Lean.Grind.OrderedRing.mul_lt_mul_of_pos_left hzr2 (mul_pos_of_pos hp1 (by grind))
      grind
    have heq : ((49 / 100 : R) * (1 / 400)) * (1 / 625) = 49 / 25000000 := by grind
    grind
  -- Upper bound on normSq (-(e1*z + e0)) <= 2*(normSq e1 + normSq e0) < 49/25000000:
  have hrhs_le : normSq (-(e1 * z + e0)) ≤ 2 * (normSq e1 + normSq e0) := by
    rw [normSq_neg]
    have h1 := normSq_add_le_two (e1 * z) e0
    rw [normSq_mul] at h1
    have he1_nn := normSq_nonneg e1
    have hstep : normSq e1 * normSq z ≤ normSq e1 := by
      have hd : (0 : R) ≤ normSq e1 * (1 - normSq z) := mul_nonneg_of_nonneg he1_nn (by unfold UnitDisk at hz; grind)
      grind
    grind
  -- Exact rational bound: 2 * (normSq e1 + normSq e0) < 49 / 25000000
  have herr_lt : 2 * (normSq e1 + normSq e0) < (49 / 25000000 : R) := by
    have hsq_pos_lt : ∀ x : R, (0 : R) < x → x < 1 / 10000 → x * x < (1 / 10000) * (1 / 10000) := by
      intro x hx1 hx2
      have ha1 := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_left hx2 hx1
      have ha2 := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_right hx2
        (div_pos_of_pos (R := R) (a := 1) (b := 10000) (by grind) (by grind))
      grind
    have hsum_lt : (1 / 10000 : R) * (1 / 10000) + (1 / 10000) * (1 / 10000) < 1 / 10000000 := by
      have hd : (1 / 10000000 : R) - ((1 / 10000) * (1 / 10000) + (1 / 10000) * (1 / 10000)) = 8 / 100000000 := by
        have hm : (100000000 : R) * ((1 / 10000000 : R) - ((1 / 10000) * (1 / 10000) + (1 / 10000) * (1 / 10000))) = 8 := by grind
        grind
      have hp : (0 : R) < 8 / 100000000 := div_pos_of_pos (by grind) (by grind)
      grind
    have he1_tight : normSq e1 < (1 / 10000000 : R) := by
      have hre_eq : e1.re = 7348 / 439400000 := by
        have hmul : (439400000 : R) * e1.re = 7348 := by
          change (439400000 : R) *
                 ((1 - ((9 / 10 : R) * (-(2013 / 4394)) - (1 / 5) * (-(1370 / 2197)))) +
                  ((7 / 10) * (-(8301 / 10000) + -(10093 / 10000)) - 0 * (-(6509 / 10000) + -(2817 / 10000)))) =
                 7348
          have h1 : (439400000 : R) * (9 / 10 * -(2013 / 4394)) = -(9 * 2013 * 10000) := by grind
          have h2 : (439400000 : R) * (1 / 5 * -(1370 / 2197)) = -(1370 * 40000) := by grind
          have h3 : (439400000 : R) * (7 / 10 * (-(8301 / 10000) + -(10093 / 10000))) = -(7 * (8301 + 10093) * 4394) := by grind
          grind
        grind
      have him_eq : e1.im = 54460 / 2197000000 := by
        have hmul : (2197000000 : R) * e1.im = 54460 := by
          change (2197000000 : R) *
                 ((0 - ((9 / 10 : R) * (-(1370 / 2197)) + (1 / 5) * (-(2013 / 4394)))) +
                  ((7 / 10) * (-(6509 / 10000) + -(2817 / 10000)) + 0 * (-(8301 / 10000) + -(10093 / 10000)))) =
                 54460
          have h1 : (2197000000 : R) * (9 / 10 * -(1370 / 2197)) = -(9 * 1370 * 100000) := by grind
          have h2 : (2197000000 : R) * (1 / 5 * -(2013 / 4394)) = -(2013 * 100000) := by grind
          have h3 : (2197000000 : R) * (7 / 10 * (-(6509 / 10000) + -(2817 / 10000))) = -(7 * (6509 + 2817) * 21970) := by grind
          grind
        grind
      have h1 : (7348 / 439400000 : R) < 1 / 10000 := by
        have hd : (1 / 10000 : R) - 7348 / 439400000 = 36592 / 439400000 := by
          have hm : (439400000 : R) * ((1 / 10000 : R) - 7348 / 439400000) = 36592 := by grind
          grind
        have hp : (0 : R) < 36592 / 439400000 := div_pos_of_pos (by grind) (by grind)
        grind
      have h2 : (54460 / 2197000000 : R) < 1 / 10000 := by
        have hd : (1 / 10000 : R) - 54460 / 2197000000 = 165240 / 2197000000 := by
          have hm : (2197000000 : R) * ((1 / 10000 : R) - 54460 / 2197000000) = 165240 := by grind
          grind
        have hp : (0 : R) < 165240 / 2197000000 := div_pos_of_pos (by grind) (by grind)
        grind
      unfold normSq
      rw [hre_eq, him_eq]
      have h1sq := hsq_pos_lt _ (div_pos_of_pos (by grind) (by grind)) h1
      have h2sq := hsq_pos_lt _ (div_pos_of_pos (by grind) (by grind)) h2
      grind
    have he0_tight : normSq e0 < (1 / 10000000 : R) := by
      have hre_eq : e0.re = 3812940 / 2197000000000 := by
        have hmul : (2197000000000 : R) * e0.re = 3812940 := by
          change (2197000000000 : R) *
                 (-(-(2013 / 4394) : R) -
                  ((7 / 10) * ((-(8301 / 10000)) * (-(10093 / 10000)) - (-(6509 / 10000)) * (-(2817 / 10000))) -
                   0 * ((-(8301 / 10000)) * (-(2817 / 10000)) + (-(6509 / 10000)) * (-(10093 / 10000))))) =
                 3812940
          have h1 : (2197000000000 : R) * (2013 / 4394) = 2013 * 500000000 := by grind
          have h2 : (2197000000000 : R) * ((7 / 10) * ((-(8301 / 10000)) * (-(10093 / 10000)) - (-(6509 / 10000)) * (-(2817 / 10000)))) =
              7 * (8301 * 10093 - 6509 * 2817) * 2197 := by grind
          grind
        grind
      have him_eq : e0.im = 50152734 / 2197000000000 := by
        have hmul : (2197000000000 : R) * e0.im = 50152734 := by
          change (2197000000000 : R) *
                 (-(-(1370 / 2197) : R) -
                  ((7 / 10) * ((-(8301 / 10000)) * (-(2817 / 10000)) + (-(6509 / 10000)) * (-(10093 / 10000))) +
                   0 * ((-(8301 / 10000)) * (-(10093 / 10000)) - (-(6509 / 10000)) * (-(2817 / 10000))))) =
                 50152734
          have h1 : (2197000000000 : R) * (1370 / 2197) = 1370 * 1000000000 := by grind
          have h2 : (2197000000000 : R) * ((7 / 10) * ((-(8301 / 10000)) * (-(2817 / 10000)) + (-(6509 / 10000)) * (-(10093 / 10000)))) =
              7 * (8301 * 2817 + 6509 * 10093) * 2197 := by grind
          grind
        grind
      have h1 : (3812940 / 2197000000000 : R) < 1 / 10000 := by
        have hd : (1 / 10000 : R) - 3812940 / 2197000000000 = 215887060 / 2197000000000 := by
          have hm : (2197000000000 : R) * ((1 / 10000 : R) - 3812940 / 2197000000000) = 215887060 := by grind
          grind
        have hp : (0 : R) < 215887060 / 2197000000000 := div_pos_of_pos (by grind) (by grind)
        grind
      have h2 : (50152734 / 2197000000000 : R) < 1 / 10000 := by
        have hd : (1 / 10000 : R) - 50152734 / 2197000000000 = 169547266 / 2197000000000 := by
          have hm : (2197000000000 : R) * ((1 / 10000 : R) - 50152734 / 2197000000000) = 169547266 := by grind
          grind
        have hp : (0 : R) < 169547266 / 2197000000000 := div_pos_of_pos (by grind) (by grind)
        grind
      unfold normSq
      rw [hre_eq, him_eq]
      have h1sq := hsq_pos_lt _ (div_pos_of_pos (by grind) (by grind)) h1
      have h2sq := hsq_pos_lt _ (div_pos_of_pos (by grind) (by grind)) h2
      grind
    have hfin : (2 : R) * (1 / 10000000 + 1 / 10000000) < 49 / 25000000 := by
      have hd : (49 / 25000000 : R) - 2 * (1 / 10000000 + 1 / 10000000) = 39 / 25000000 := by
        have hm : (50000000 : R) * ((49 / 25000000 : R) - 2 * (1 / 10000000 + 1 / 10000000)) = 78 := by grind
        grind
      have hp : (0 : R) < 39 / 25000000 := div_pos_of_pos (by grind) (by grind)
      grind
    grind
  -- Contradiction via normSq of hsplit:
  have hnsq_eq := congrArg normSq hsplit
  grind

/-- Negation of the conclusion of Theorem 3.2: U(z) is NOT subordinate to V(z) on U. -/
theorem not_U_subordinate_V : ¬ Subordinate (UFun (R := R)) (VFun (R := R)) := by
  intro ⟨_, hsub⟩
  rcases hsub z0C z0_in_disk with ⟨w, hw, hEq⟩
  exact V_ne_U_z0 hw hEq.symm

/-- MASTER THEOREM (Part 1): Complete Disproof of the Intended (Unnormalized) Theorem 3.2
    of Siregar, Darus, and Bulboaca (JQMA 7(2), 2011, pp. 44-45) over every linearly
    ordered field R (in particular R = Real, Complex R = Complex numbers). -/
theorem theorem_3_2_unnormalized_disproved :
    -- (1) Parameter conditions: beta != 0, Re(beta + gamma) > 1, alpha + delta = beta + gamma
    ((betaP (R := R)) ≠ 0 ∧ (1 : R) < (betaP (R := R) + gammaP).re ∧
      alphaP (R := R) + deltaP = betaP + gammaP) ∧
    -- (2) phi, varphi in H[1, 1] and phi(z)*varphi(z) != 0 on U
    (phiFun (0 : Complex R) = 1 ∧ varphiFun (0 : Complex R) = 1 ∧
      ∀ z : Complex R, UnitDisk z →
        1 + aC * z ≠ 0 ∧ 1 + bC * z ≠ 0 ∧ phiFun z * varphiFun z ≠ 0) ∧
    -- (3) f in Q and nonzero quotients f(z)/z, g(z)/z
    ((∀ z1 z2 : Complex R, fFun z1 = fFun z2 → z1 = z2) ∧ mC (R := R) ≠ 0 ∧ (1 : Complex R) ≠ 0) ∧
    -- (4) Integral operator differential equation (6) holds for both (U, u) and (V, v) on U
    (∀ z : Complex R, UnitDisk z →
      ((1 - (1 : Complex R) / cParam) * phiFun z + ((1 : Complex R) / cParam) * z * phiDeriv z) * UFun z +
        ((1 : Complex R) / cParam) * phiFun z * z * UFunDeriv z = uFun z ∧
      ((1 - (1 : Complex R) / cParam) * phiFun z + ((1 : Complex R) / cParam) * z * phiDeriv z) * VFun z +
        ((1 : Complex R) / cParam) * phiFun z * z * VFunDeriv z = vFun z) ∧
    -- (5) Condition (4) of Theorem 3.2 holds everywhere on U
    (∀ z : Complex R, UnitDisk z →
      (1 - (betaP (R := R) + gammaP).re) / 2 < (1 + 0 + z * phiDeriv z / phiFun z).re) ∧
    -- (6) Both v and V are univalent on U
    (Univalent (vFun (R := R)) ∧ Univalent (VFun (R := R))) ∧
    -- (7) Premise u < v holds on U
    Subordinate (uFun (R := R)) (vFun (R := R)) ∧
    -- (8) Conclusion U < V FAILS on U
    ¬ Subordinate (UFun (R := R)) (VFun (R := R)) :=
  ⟨params_valid,
   phi_varphi_valid,
   f_in_Q_and_nonzero_quotients,
   fun _ hz => operator_differential_eq hz,
   fun _ hz => condition_4_holds hz,
   ⟨v_univalent, V_univalent⟩,
   u_subordinate_v,
   not_U_subordinate_V⟩

end Counterexample

/-!
  ==========================================================================
  PART 2: DEGENERACY OF THE LITERAL NORMALIZED STATEMENT (f, g in A)
  ==========================================================================
-/

section NormalizedDegeneracy

variable {R : Type} [Lean.Grind.Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]

open Complex

/-- MASTER THEOREM (Part 2): Under the literal normalization f, g in A (so f'(0) = g'(0) = 1)
    and varphi(0) = 1, we have u'(0) = v'(0) = 1. For any subordination u = v o omega where
    omega satisfies the chain rule u'(0) = v'(0) * omega'(0) and the equality case of the
    Schwarz Lemma (omega'(0) = 1 implies omega(z) = z on U), we necessarily have u(z) = v(z)
    for all z in U. Consequently, any operator T determined by its input on U yields T u = T v
    and trivial subordination Subordinate (T u) (T v). -/
theorem theorem_3_2_literal_normalized_degeneracy
    (u v omega : Complex R → Complex R)
    (u'0 v'0 omega'0 : Complex R)
    (hu'0 : u'0 = 1)
    (hv'0 : v'0 = 1)
    (hchain : u'0 = v'0 * omega'0)
    (hsub : ∀ z, UnitDisk z → u z = v (omega z))
    (hschwarz : omega'0 = 1 → ∀ z, UnitDisk z → omega z = z)
    (T : (Complex R → Complex R) → (Complex R → Complex R))
    (hT_ext : ∀ f1 f2, (∀ z, UnitDisk z → f1 z = f2 z) → ∀ z, UnitDisk z → T f1 z = T f2 z) :
    (∀ z, UnitDisk z → u z = v z) ∧
    (∀ z, UnitDisk z → T u z = T v z) ∧
    Subordinate (T u) (T v) := by
  have homega'0 : omega'0 = 1 := by
    rw [hu'0, hv'0] at hchain
    rw [ext_iff] at hchain ⊢
    change (1 = (1 : R) * omega'0.re - 0 * omega'0.im) ∧
           (0 = 1 * omega'0.im + 0 * omega'0.re) at hchain
    change omega'0.re = 1 ∧ omega'0.im = 0
    constructor <;> grind
  have homega_id : ∀ z, UnitDisk z → omega z = z := hschwarz homega'0
  have huv : ∀ z, UnitDisk z → u z = v z := by
    intro z hz
    rw [hsub z hz, homega_id z hz]
  have hTuv : ∀ z, UnitDisk z → T u z = T v z := hT_ext u v huv
  refine ⟨huv, hTuv, ?_⟩
  constructor
  · exact hTuv 0 (by unfold UnitDisk normSq; change (0 : R) * 0 + 0 * 0 < 1; grind)
  · intro z hz
    exact ⟨z, hz, hTuv z hz⟩

end NormalizedDegeneracy

end FORM21217

#print axioms FORM21217.theorem_3_2_unnormalized_disproved
#print axioms FORM21217.theorem_3_2_literal_normalized_degeneracy
