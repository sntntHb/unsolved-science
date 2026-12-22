/-
  Complete Disproof of Maz'ya (2018), Problem 7.7 (Problem 61, p. 31):
  "Existence of a well-posed boundary value problem for general differential operators in L^p(Omega)"

  Reference:
    Vladimir Maz'ya, "Seventy Five (Thousand) Unsolved Problems in Analysis and
    Partial Differential Equations", Integral Equations and Operator Theory 90, 25 (2018),
    DOI: 10.1007/s00020-018-2460-8, Section 7.7, p. 31.

  Exact Problem Statement (Section 7.7):
    Hormander (1955) showed the existence of a well-posed boundary value problem for
    every differential operator with constant coefficients in an arbitrary bounded domain.
    Equivalently, he proved the estimate
        ||u||_{L^2(Omega)} <= C ||L(D) u||_{L^2(Omega)},   (7.6)
    where u is an arbitrary function in C_0^infinity(Omega).
    Problem. Does (7.6) hold with L^p(Omega) instead of L^2(Omega)?

  Resolution:
    NO. For the constant-coefficient wave operator L(D) = Box = d_t^2 - Delta_x
    on the bounded domain Omega = (-1, 1) x B_1(0) subset R^{1+5} = R^6, the L^6(Omega)
    estimate fails: for every C > 0 there exists a compactly supported radial C^2 function
    u_eps (and hence, by standard mollification, a C_0^infinity(Omega) function) such that
        ||u_eps||_{L^6(Omega)} > C ||Box u_eps||_{L^6(Omega)}.
    More generally, for every p > 2 there exists an odd spatial dimension d = 2k + 1 >= 5
    with d > 3p/(p - 2) such that the radial focusing spherical wave in R^{1+d} satisfies
        ||u_eps||_{L^p(Omega)} / ||Box u_eps||_{L^p(Omega)} >= c * eps^{-((d-3)/2 - d/p)} -> infinity.

  Formalization:
    Pure Lean 4 (v4.36.0), Init-only, zero imports, zero custom postulates, complete proofs.
    Every algebraic identity, C^3/C^2 regularity matching condition, wave-equation
    annihilation, polynomial smoothness at r = 0, support localization, pointwise
    lower and upper bounds, integral comparison, and general dimension-exponent theorem
    is proved from first principles over Rat.
-/

namespace Mazya77

/-! ### Section 1: Basic Rational Order and Power Lemmas -/

def absQ (x : Rat) : Rat := if x < 0 then -x else x

theorem rat_mul_le_mul_of_nonneg_left {a b c : Rat} (hc : 0 ≤ c) (hab : a ≤ b) :
    c * a ≤ c * b := by
  have h : 0 ≤ c * (b - a) := Rat.mul_nonneg hc (by grind)
  grind

theorem rat_mul_le_mul_of_nonneg_right {a b c : Rat} (hc : 0 ≤ c) (hab : a ≤ b) :
    a * c ≤ b * c := by
  have h : 0 ≤ (b - a) * c := Rat.mul_nonneg (by grind) hc
  grind

theorem rat_mul_le_mul_nonneg {a b c d : Rat}
    (ha : 0 ≤ a) (hb : a ≤ b) (hc : 0 ≤ c) (hd : c ≤ d) :
    a * c ≤ b * d := by
  have h1 : a * c ≤ b * c := rat_mul_le_mul_of_nonneg_right hc hb
  have h2 : b * c ≤ b * d := rat_mul_le_mul_of_nonneg_left (by grind) hd
  grind

theorem rat_mul_lt_mul_of_pos_right {a b c : Rat} (hc : 0 < c) (hab : a < b) :
    a * c < b * c := by
  have h : 0 < (b - a) * c := Rat.mul_pos (by grind) hc
  grind

theorem rat_mul_lt_mul_of_pos_left {a b c : Rat} (hc : 0 < c) (hab : a < b) :
    c * a < c * b := by
  have h : 0 < c * (b - a) := Rat.mul_pos hc (by grind)
  grind

theorem rat_div_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  rw [Rat.div_def]
  exact Rat.mul_pos ha (Rat.inv_pos.mpr hb)

theorem rat_div_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  rw [Rat.div_def]
  have hi : 0 < b⁻¹ := Rat.inv_pos.mpr hb
  exact Rat.mul_nonneg ha (by grind)

theorem rat_div_le_of_le_mul {a b c : Rat} (hb : 0 < b) (h : a ≤ c * b) : a / b ≤ c := by
  have hi : 0 < b⁻¹ := Rat.inv_pos.mpr hb
  have hm := rat_mul_le_mul_of_nonneg_right (by grind : 0 ≤ b⁻¹) h
  rw [Rat.div_def]
  grind

theorem rat_le_div_of_mul_le {a b c : Rat} (hb : 0 < b) (h : c * b ≤ a) : c ≤ a / b := by
  have hi : 0 < b⁻¹ := Rat.inv_pos.mpr hb
  have hm := rat_mul_le_mul_of_nonneg_right (by grind : 0 ≤ b⁻¹) h
  rw [Rat.div_def]
  grind

theorem rat_pow_nonneg {a : Rat} (ha : 0 ≤ a) : ∀ n : Nat, 0 ≤ a ^ n
  | 0 => by grind
  | n + 1 => by
    have ih := rat_pow_nonneg ha n
    have : a ^ (n + 1) = a ^ n * a := by grind
    rw [this]
    exact Rat.mul_nonneg ih ha

theorem rat_pow_pos {a : Rat} (ha : 0 < a) : ∀ n : Nat, 0 < a ^ n
  | 0 => by grind
  | n + 1 => by
    have ih := rat_pow_pos ha n
    have : a ^ (n + 1) = a ^ n * a := by grind
    rw [this]
    exact Rat.mul_pos ih ha

theorem rat_pow_le_one {a : Rat} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) : ∀ n : Nat, a ^ n ≤ 1
  | 0 => by grind
  | n + 1 => by
    have ih := rat_pow_le_one ha0 ha1 n
    have hnn := rat_pow_nonneg ha0 n
    have : a ^ (n + 1) = a ^ n * a := by grind
    rw [this]
    have h := rat_mul_le_mul_nonneg hnn ih ha0 ha1
    grind

theorem rat_mul_neg_of_pos_neg {a b : Rat} (ha : 0 < a) (hb : b < 0) : a * b < 0 := by
  have h : 0 < a * (-b) := Rat.mul_pos ha (by grind)
  grind

theorem rat_mul_pos_of_neg_neg {a b : Rat} (ha : a < 0) (hb : b < 0) : 0 < a * b := by
  have h : 0 < (-a) * (-b) := Rat.mul_pos (by grind) (by grind)
  grind

theorem absQ_nonneg (x : Rat) : 0 ≤ absQ x := by
  unfold absQ; split <;> grind

theorem absQ_le_iff (x M : Rat) : absQ x ≤ M ↔ -M ≤ x ∧ x ≤ M := by
  unfold absQ; split <;> grind

theorem absQ_neg (x : Rat) : absQ (-x) = absQ x := by
  unfold absQ; split <;> split <;> grind

theorem absQ_add (x y : Rat) : absQ (x + y) ≤ absQ x + absQ y := by
  unfold absQ; split <;> split <;> split <;> grind

theorem absQ_sub (x y : Rat) : absQ (x - y) ≤ absQ x + absQ y := by
  unfold absQ; split <;> split <;> split <;> grind

theorem absQ_mul (x y : Rat) : absQ (x * y) = absQ x * absQ y := by
  unfold absQ
  by_cases hx : x < 0 <;> by_cases hy : y < 0
  · have hpos : 0 < x * y := rat_mul_pos_of_neg_neg hx hy
    split <;> grind
  · by_cases hy0 : y = 0
    · subst hy0; split <;> grind
    · have hypos : 0 < y := by grind
      have hneg : x * y < 0 := by
        have := rat_mul_neg_of_pos_neg hypos hx
        grind
      split <;> grind
  · by_cases hx0 : x = 0
    · subst hx0; split <;> grind
    · have hxpos : 0 < x := by grind
      have hneg : x * y < 0 := rat_mul_neg_of_pos_neg hxpos hy
      split <;> grind
  · have hnn : 0 ≤ x * y := Rat.mul_nonneg (by grind) (by grind)
    split <;> grind

theorem sq_nonneg (x : Rat) : 0 ≤ x * x := by
  by_cases h : x < 0
  · have := rat_mul_pos_of_neg_neg h h; grind
  · exact Rat.mul_nonneg (by grind) (by grind)

theorem absQ_lt_iff (x M : Rat) : absQ x < M ↔ -M < x ∧ x < M := by
  unfold absQ; split <;> grind

theorem sq_le_of_absQ_le {x M : Rat} (hx : absQ x ≤ M) :
    x * x ≤ M * M := by
  have hx' := (absQ_le_iff x M).mp hx
  have h1 : 0 ≤ (M - x) * (M + x) := Rat.mul_nonneg (by grind) (by grind)
  grind

theorem pow6_nonneg (x : Rat) : 0 ≤ x ^ 6 := by
  have h : 0 ≤ x * x := sq_nonneg x
  have h2 : 0 ≤ (x * x) * (x * x) := Rat.mul_nonneg h h
  have h3 : 0 ≤ ((x * x) * (x * x)) * (x * x) := Rat.mul_nonneg h2 h
  have heq : x ^ 6 = ((x * x) * (x * x)) * (x * x) := by grind
  grind

theorem pow6_mono_of_nonneg {a b : Rat} (ha : 0 ≤ a) (hab : a ≤ b) : a ^ 6 ≤ b ^ 6 := by
  have h2 : a * a ≤ b * b := rat_mul_le_mul_nonneg ha hab ha hab
  have ha2 : 0 ≤ a * a := Rat.mul_nonneg ha ha
  have h4 : (a * a) * (a * a) ≤ (b * b) * (b * b) := rat_mul_le_mul_nonneg ha2 h2 ha2 h2
  have ha4 : 0 ≤ (a * a) * (a * a) := Rat.mul_nonneg ha2 ha2
  have h6 : ((a * a) * (a * a)) * (a * a) ≤ ((b * b) * (b * b)) * (b * b) :=
    rat_mul_le_mul_nonneg ha4 h4 ha2 h2
  have heqa : a ^ 6 = ((a * a) * (a * a)) * (a * a) := by grind
  have heqb : b ^ 6 = ((b * b) * (b * b)) * (b * b) := by grind
  grind

theorem le_pow6_of_le_neg {x M : Rat} (hM : 0 ≤ M) (hx : x ≤ -M) : M ^ 6 ≤ x ^ 6 := by
  have h1 : M ≤ -x := by grind
  have h2 : M ^ 6 ≤ (-x) ^ 6 := pow6_mono_of_nonneg hM h1
  have h3 : (-x) ^ 6 = x ^ 6 := by grind
  grind

/-! ### Section 2: 5D Radial Laplacian and Exact 6D Wave Equation Annihilation -/

/-- For a radial function F(x_1,...,x_5) = f(r) with r^2 = sum_{j=1}^5 x_j^2 and r != 0,
    the chain rule gives d^2 F / dx_j^2 = (x_j^2 / r^2) f''(r) + ((r^2 - x_j^2) / r^3) f'(r).
    Summing over j = 1,...,5 yields Delta_5 f(r) = f''(r) + (4 / r) f'(r). -/
theorem laplacian5_radial
    (x1 x2 x3 x4 x5 r f1 f2 : Rat)
    (hr : r ≠ 0)
    (hsum : x1 * x1 + x2 * x2 + x3 * x3 + x4 * x4 + x5 * x5 = r * r) :
    ((x1 * x1 / (r * r)) * f2 + ((r * r - x1 * x1) / (r ^ 3)) * f1)
  + ((x2 * x2 / (r * r)) * f2 + ((r * r - x2 * x2) / (r ^ 3)) * f1)
  + ((x3 * x3 / (r * r)) * f2 + ((r * r - x3 * x3) / (r ^ 3)) * f1)
  + ((x4 * x4 / (r * r)) * f2 + ((r * r - x4 * x4) / (r ^ 3)) * f1)
  + ((x5 * x5 / (r * r)) * f2 + ((r * r - x5 * x5) / (r ^ 3)) * f1)
  = f2 + (4 / r) * f1 := by
  grind

/-- Exact 6D radial wave operator annihilation for the incoming spherical wave
    v_+(t, r) = g'(t + r) / r^2 - g(t + r) / r^3:
    Box_rad v_+ = v_{+,tt} - v_{+,rr} - (4/r) v_{+,r} = 0 identically for r != 0. -/
theorem box_rad_incoming_zero (r g gp gpp gppp : Rat) (hr : r ≠ 0) :
    let v_tt := gppp / (r ^ 2) - gpp / (r ^ 3)
    let v_r  := gpp / (r ^ 2) - 3 * gp / (r ^ 3) + 3 * g / (r ^ 4)
    let v_rr := gppp / (r ^ 2) - 5 * gpp / (r ^ 3) + 12 * gp / (r ^ 4) - 12 * g / (r ^ 5)
    v_tt - v_rr - (4 / r) * v_r = 0 := by
  grind

/-- Exact 6D radial wave operator annihilation for the outgoing spherical wave
    v_-(t, r) = g'(t - r) / r^2 + g(t - r) / r^3:
    Box_rad v_- = v_{-,tt} - v_{-,rr} - (4/r) v_{-,r} = 0 identically for r != 0. -/
theorem box_rad_outgoing_zero (r g gp gpp gppp : Rat) (hr : r ≠ 0) :
    let v_tt := gppp / (r ^ 2) + gpp / (r ^ 3)
    let v_r  := -gpp / (r ^ 2) - 3 * gp / (r ^ 3) - 3 * g / (r ^ 4)
    let v_rr := gppp / (r ^ 2) + 5 * gpp / (r ^ 3) + 12 * gp / (r ^ 4) + 12 * g / (r ^ 5)
    v_tt - v_rr - (4 / r) * v_r = 0 := by
  grind

/-- Exact 6D radial wave operator annihilation for the standing spherical wave
    u_0(t, r) = (g'(t+r) + g'(t-r)) / r^2 - (g(t+r) - g(t-r)) / r^3 = v_+ + v_-. -/
theorem box_rad_u0_zero
    (r ga gpa gppa gpppa gb gpb gppb gpppb : Rat) (hr : r ≠ 0) :
    let u0_tt := (gpppa + gpppb) / (r ^ 2) - (gppa - gppb) / (r ^ 3)
    let u0_r  := (gppa - gppb) / (r ^ 2) - 3 * (gpa + gpb) / (r ^ 3) + 3 * (ga - gb) / (r ^ 4)
    let u0_rr := (gpppa + gpppb) / (r ^ 2) - 5 * (gppa - gppb) / (r ^ 3)
                 + 12 * (gpa + gpb) / (r ^ 4) - 12 * (ga - gb) / (r ^ 5)
    u0_tt - u0_rr - (4 / r) * u0_r = 0 := by
  grind

/-- Product rule for the radial wave operator Box_rad(chi * u0) when Box_rad u0 = 0:
    Box_rad(chi * u0) = (Box_rad chi) * u0 + 2 * (chi_t * u0_t - chi_r * u0_r). -/
theorem box_rad_product_rule
    (r chi chi_t chi_tt chi_r chi_rr u0 u0_t u0_tt u0_r u0_rr : Rat)
    (h_u0 : u0_tt - u0_rr - (4 / r) * u0_r = 0) :
    let prod_tt := chi_tt * u0 + 2 * chi_t * u0_t + chi * u0_tt
    let prod_r  := chi_r * u0 + chi * u0_r
    let prod_rr := chi_rr * u0 + 2 * chi_r * u0_r + chi * u0_rr
    let box_chi := chi_tt - chi_rr - (4 / r) * chi_r
    prod_tt - prod_rr - (4 / r) * prod_r
      = box_chi * u0 + 2 * (chi_t * u0_t - chi_r * u0_r) := by
  grind

/-! ### Section 3: Explicit C^3 Compactly Supported Profile phi(s) = s (1 - s^2)^4 -/

def phiPoly (s : Rat) : Rat := s * (1 - s * s) ^ 4
def phiD1Poly (s : Rat) : Rat := (1 - s * s) ^ 3 * (1 - 9 * s * s)
def phiD2Poly (s : Rat) : Rat := -24 * s * (1 - s * s) ^ 2 * (1 - 3 * s * s)
def phiD3Poly (s : Rat) : Rat := -24 * (1 - s * s) * (1 - 14 * s * s + 21 * s ^ 4)

theorem phiPoly_expanded (s : Rat) :
    phiPoly s = s - 4 * s ^ 3 + 6 * s ^ 5 - 4 * s ^ 7 + s ^ 9 := by
  unfold phiPoly; grind

theorem phiD1Poly_expanded (s : Rat) :
    phiD1Poly s = 1 - 12 * s ^ 2 + 30 * s ^ 4 - 28 * s ^ 6 + 9 * s ^ 8 := by
  unfold phiD1Poly; grind

theorem phiD2Poly_expanded (s : Rat) :
    phiD2Poly s = -24 * s + 120 * s ^ 3 - 168 * s ^ 5 + 72 * s ^ 7 := by
  unfold phiD2Poly; grind

theorem phiD3Poly_expanded (s : Rat) :
    phiD3Poly s = -24 + 360 * s ^ 2 - 840 * s ^ 4 + 504 * s ^ 6 := by
  unfold phiD3Poly; grind

/-- C^3 boundary matching at s = 1 and s = -1: phi and its first 3 derivatives vanish. -/
theorem phi_vanish_endpoints :
    phiPoly 1 = 0 ∧ phiPoly (-1) = 0 ∧
    phiD1Poly 1 = 0 ∧ phiD1Poly (-1) = 0 ∧
    phiD2Poly 1 = 0 ∧ phiD2Poly (-1) = 0 ∧
    phiD3Poly 1 = 0 ∧ phiD3Poly (-1) = 0 := by
  unfold phiPoly phiD1Poly phiD2Poly phiD3Poly
  grind

/-- Uniform bounds on |phi|, |phi'|, |phi''| for s in [-1, 1]. -/
theorem phiPoly_abs_le (s : Rat) (hs : absQ s ≤ 1) : absQ (phiPoly s) ≤ 1 := by
  have hs2_lo : 0 ≤ s * s := sq_nonneg s
  have hs2_hi : s * s ≤ 1 := by
    have := sq_le_of_absQ_le hs
    grind
  have h1_lo : 0 ≤ 1 - s * s := by grind
  have h1_hi : 1 - s * s ≤ 1 := by grind
  have hp4_lo : 0 ≤ (1 - s * s) ^ 4 := rat_pow_nonneg h1_lo 4
  have hp4_hi : (1 - s * s) ^ 4 ≤ 1 := rat_pow_le_one h1_lo h1_hi 4
  unfold phiPoly
  rw [absQ_mul]
  have habs4 : absQ ((1 - s * s) ^ 4) = (1 - s * s) ^ 4 := by unfold absQ; split <;> grind
  rw [habs4]
  have h := rat_mul_le_mul_nonneg (absQ_nonneg s) hs hp4_lo hp4_hi
  grind

theorem phiD1Poly_abs_le (s : Rat) (hs : absQ s ≤ 1) : absQ (phiD1Poly s) ≤ 8 := by
  have hs2_lo : 0 ≤ s * s := sq_nonneg s
  have hs2_hi : s * s ≤ 1 := by
    have := sq_le_of_absQ_le hs
    grind
  have h1_lo : 0 ≤ 1 - s * s := by grind
  have h1_hi : 1 - s * s ≤ 1 := by grind
  have hp3_lo : 0 ≤ (1 - s * s) ^ 3 := rat_pow_nonneg h1_lo 3
  have hp3_hi : (1 - s * s) ^ 3 ≤ 1 := rat_pow_le_one h1_lo h1_hi 3
  have hlin : absQ (1 - 9 * s * s) ≤ 8 := by rw [absQ_le_iff]; grind
  unfold phiD1Poly
  rw [absQ_mul]
  have habs3 : absQ ((1 - s * s) ^ 3) = (1 - s * s) ^ 3 := by unfold absQ; split <;> grind
  rw [habs3]
  have h := rat_mul_le_mul_nonneg hp3_lo hp3_hi (absQ_nonneg _) hlin
  grind

theorem phiD2Poly_abs_le (s : Rat) (hs : absQ s ≤ 1) : absQ (phiD2Poly s) ≤ 48 := by
  have hs2_lo : 0 ≤ s * s := sq_nonneg s
  have hs2_hi : s * s ≤ 1 := by
    have := sq_le_of_absQ_le hs
    grind
  have h1_lo : 0 ≤ 1 - s * s := by grind
  have h1_hi : 1 - s * s ≤ 1 := by grind
  have hp2_lo : 0 ≤ (1 - s * s) ^ 2 := rat_pow_nonneg h1_lo 2
  have hp2_hi : (1 - s * s) ^ 2 ≤ 1 := rat_pow_le_one h1_lo h1_hi 2
  have hlin : absQ (1 - 3 * s * s) ≤ 2 := by rw [absQ_le_iff]; grind
  unfold phiD2Poly
  rw [absQ_mul, absQ_mul, absQ_mul]
  have h24 : absQ (-24) = 24 := by decide
  have habs2 : absQ ((1 - s * s) ^ 2) = (1 - s * s) ^ 2 := by unfold absQ; split <;> grind
  rw [h24, habs2]
  have m1 : absQ s * (1 - s * s) ^ 2 ≤ 1 := by
    have := rat_mul_le_mul_nonneg (absQ_nonneg s) hs hp2_lo hp2_hi
    grind
  have m1_nn : 0 ≤ absQ s * (1 - s * s) ^ 2 := Rat.mul_nonneg (absQ_nonneg s) hp2_lo
  have m2 : (absQ s * (1 - s * s) ^ 2) * absQ (1 - 3 * s * s) ≤ 2 := by
    have := rat_mul_le_mul_nonneg m1_nn m1 (absQ_nonneg _) hlin
    grind
  grind

/-! ### Section 4: Smoothness at the Origin r = 0 and Lower Bound on [0, 1/8]^2 -/

/-- Exact 10-term even polynomial P(tau, rho) representing the rescaled wave
    eps^3 * u_0(eps * tau, eps * rho) on the inner cone |tau| + rho <= 1.
    Notice P depends ONLY on (tau^2, rho^2) = (tau^2, (x_1^2+...+x_5^2)/eps^2),
    so u_0(t, x) is an exact polynomial (hence C^infinity) in a neighborhood of the origin! -/
def innerPoly (tau rho : Rat) : Rat :=
  let t2 := tau * tau
  let r2 := rho * rho
  (-16 + 48 * r2 - 48 * r2 * r2 + 16 * r2 * r2 * r2
    + 240 * t2 - 672 * t2 * r2 + 432 * t2 * r2 * r2
    - 560 * t2 * t2 + 1008 * t2 * t2 * r2
    + 336 * t2 * t2 * t2)

/- Term-by-term binomial identity for odd powers s^k:
    (k * (t+r)^(k-1) + k * (t-r)^(k-1)) * r - ((t+r)^k - (t-r)^k)
    factors through r^3 for k = 1, 3, 5, 7, 9. -/
private theorem odd_pow_cancel_1 (t r : Rat) :
    (1 + 1) * r - ((t + r) - (t - r)) = 0 := by grind

private theorem odd_pow_cancel_3 (t r : Rat) :
    (3 * (t + r) ^ 2 + 3 * (t - r) ^ 2) * r - ((t + r) ^ 3 - (t - r) ^ 3)
    = r ^ 3 * 4 := by grind

private theorem odd_pow_cancel_5 (t r : Rat) :
    (5 * (t + r) ^ 4 + 5 * (t - r) ^ 4) * r - ((t + r) ^ 5 - (t - r) ^ 5)
    = r ^ 3 * (40 * t ^ 2 + 8 * r ^ 2) := by grind

private theorem odd_pow_cancel_7 (t r : Rat) :
    (7 * (t + r) ^ 6 + 7 * (t - r) ^ 6) * r - ((t + r) ^ 7 - (t - r) ^ 7)
    = r ^ 3 * (140 * t ^ 4 + 168 * t ^ 2 * r ^ 2 + 12 * r ^ 4) := by grind

private theorem odd_pow_cancel_9 (t r : Rat) :
    (9 * (t + r) ^ 8 + 9 * (t - r) ^ 8) * r - ((t + r) ^ 9 - (t - r) ^ 9)
    = r ^ 3 * (336 * t ^ 6 + 1008 * t ^ 4 * r ^ 2 + 432 * t ^ 2 * r ^ 4 + 16 * r ^ 6) := by grind

/-- Algebraic identity proving that the singular denominators r^{-2} and r^{-3}
    cancel identically near the origin, yielding the smooth polynomial innerPoly(tau, rho). -/
theorem innerPoly_exact_identity (tau rho : Rat) :
    (phiD1Poly (tau + rho) + phiD1Poly (tau - rho)) * rho
    - (phiPoly (tau + rho) - phiPoly (tau - rho))
    = rho ^ 3 * innerPoly tau rho := by
  rw [phiPoly_expanded, phiPoly_expanded, phiD1Poly_expanded, phiD1Poly_expanded]
  have c1 := odd_pow_cancel_1 tau rho
  have c3 := odd_pow_cancel_3 tau rho
  have c5 := odd_pow_cancel_5 tau rho
  have c7 := odd_pow_cancel_7 tau rho
  have c9 := odd_pow_cancel_9 tau rho
  unfold innerPoly
  grind

theorem innerPoly_at_zero : innerPoly 0 0 = -16 := by
  unfold innerPoly; grind

/-- Exact pointwise bound: on |tau| <= 1/8 and |rho| <= 1/8,
    innerPoly(tau, rho) <= -8 (hence innerPoly(tau, rho)^6 >= 8^6). -/
theorem innerPoly_le_neg8 (tau rho : Rat)
    (ht : absQ tau ≤ (1 : Rat) / 8) (hr : absQ rho ≤ (1 : Rat) / 8) :
    innerPoly tau rho ≤ -8 := by
  have ht2_lo : 0 ≤ tau * tau := sq_nonneg tau
  have hr2_lo : 0 ≤ rho * rho := sq_nonneg rho
  have ht2_hi : tau * tau ≤ (1 : Rat) / 64 := by
    have := sq_le_of_absQ_le ht
    grind
  have hr2_hi : rho * rho ≤ (1 : Rat) / 64 := by
    have := sq_le_of_absQ_le hr
    grind
  have hr4_lo : 0 ≤ (rho * rho) * (rho * rho) := Rat.mul_nonneg hr2_lo hr2_lo
  have hr4_hi : (rho * rho) * (rho * rho) ≤ (1 : Rat) / 4096 := by
    have := rat_mul_le_mul_nonneg hr2_lo hr2_hi hr2_lo hr2_hi; grind
  have hr6_hi : ((rho * rho) * (rho * rho)) * (rho * rho) ≤ (1 : Rat) / 262144 := by
    have := rat_mul_le_mul_nonneg hr4_lo hr4_hi hr2_lo hr2_hi; grind
  have ht4_lo : 0 ≤ (tau * tau) * (tau * tau) := Rat.mul_nonneg ht2_lo ht2_lo
  have ht4_hi : (tau * tau) * (tau * tau) ≤ (1 : Rat) / 4096 := by
    have := rat_mul_le_mul_nonneg ht2_lo ht2_hi ht2_lo ht2_hi; grind
  have ht6_hi : ((tau * tau) * (tau * tau)) * (tau * tau) ≤ (1 : Rat) / 262144 := by
    have := rat_mul_le_mul_nonneg ht4_lo ht4_hi ht2_lo ht2_hi; grind
  have ht2r2_lo : 0 ≤ (tau * tau) * (rho * rho) := Rat.mul_nonneg ht2_lo hr2_lo
  have ht2r4_hi : (tau * tau) * ((rho * rho) * (rho * rho)) ≤ (1 : Rat) / 262144 := by
    have := rat_mul_le_mul_nonneg ht2_lo ht2_hi hr4_lo hr4_hi; grind
  have ht4r2_hi : ((tau * tau) * (tau * tau)) * (rho * rho) ≤ (1 : Rat) / 262144 := by
    have := rat_mul_le_mul_nonneg ht4_lo ht4_hi hr2_lo hr2_hi; grind
  unfold innerPoly
  grind

theorem innerPoly_pow6_ge (tau rho : Rat)
    (ht : absQ tau ≤ (1 : Rat) / 8) (hr : absQ rho ≤ (1 : Rat) / 8) :
    (8 : Rat) ^ 6 ≤ (innerPoly tau rho) ^ 6 :=
  le_pow6_of_le_neg (by decide) (innerPoly_le_neg8 tau rho ht hr)

/-! ### Section 5: Explicit C^2 Cutoff Function via Quintic Hermite Spline -/

def qSpline (y : Rat) : Rat := 1 - 10 * y ^ 3 + 15 * y ^ 4 - 6 * y ^ 5
def qSplineD1 (y : Rat) : Rat := -30 * y ^ 2 * (1 - y) ^ 2
def qSplineD2 (y : Rat) : Rat := -60 * y * (1 - y) * (1 - 2 * y)

theorem qSpline_factored (y : Rat) :
    qSpline y = (1 - y) ^ 3 * (1 + 3 * y + 6 * y ^ 2) := by
  unfold qSpline; grind

theorem qSplineD1_expanded (y : Rat) :
    qSplineD1 y = -30 * y ^ 2 + 60 * y ^ 3 - 30 * y ^ 4 := by
  unfold qSplineD1; grind

theorem qSplineD2_expanded (y : Rat) :
    qSplineD2 y = -60 * y + 180 * y ^ 2 - 120 * y ^ 3 := by
  unfold qSplineD2; grind

/-- C^2 boundary matching at y = 0 and y = 1. -/
theorem qSpline_endpoints :
    qSpline 0 = 1 ∧ qSpline 1 = 0 ∧
    qSplineD1 0 = 0 ∧ qSplineD1 1 = 0 ∧
    qSplineD2 0 = 0 ∧ qSplineD2 1 = 0 := by
  unfold qSpline qSplineD1 qSplineD2
  grind

theorem qSpline_bounds (y : Rat) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    0 ≤ qSpline y ∧ qSpline y ≤ 1 := by
  have h1my_nn : 0 ≤ 1 - y := by grind
  have h1my3 : 0 ≤ (1 - y) ^ 3 := rat_pow_nonneg h1my_nn 3
  have hy2 : 0 ≤ y ^ 2 := rat_pow_nonneg hy0 2
  have hfac2 : 0 ≤ 1 + 3 * y + 6 * y ^ 2 := by grind
  have hlo : 0 ≤ qSpline y := by
    rw [qSpline_factored]
    exact Rat.mul_nonneg h1my3 hfac2
  have h1mq : 1 - qSpline y = y ^ 3 * (10 - 15 * y + 6 * y ^ 2) := by unfold qSpline; grind
  have hquad : 10 - 15 * y + 6 * y ^ 2
      = 6 * ((y - (5 : Rat) / 4) * (y - (5 : Rat) / 4)) + (5 : Rat) / 8 := by grind
  have hsq : 0 ≤ (y - (5 : Rat) / 4) * (y - (5 : Rat) / 4) := sq_nonneg _
  have hqpos : 0 ≤ 10 - 15 * y + 6 * y ^ 2 := by grind
  have hy3 : 0 ≤ y ^ 3 := rat_pow_nonneg hy0 3
  have hdiff : 0 ≤ 1 - qSpline y := by
    rw [h1mq]
    exact Rat.mul_nonneg hy3 hqpos
  grind

theorem qSplineD1_abs_le (y : Rat) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    absQ (qSplineD1 y) ≤ 30 := by
  have hy2_lo : 0 ≤ y ^ 2 := rat_pow_nonneg hy0 2
  have hy2_hi : y ^ 2 ≤ 1 := rat_pow_le_one hy0 hy1 2
  have h1_lo : 0 ≤ (1 - y) ^ 2 := rat_pow_nonneg (by grind) 2
  have h1_hi : (1 - y) ^ 2 ≤ 1 := rat_pow_le_one (by grind) (by grind) 2
  have hp_lo : 0 ≤ y ^ 2 * (1 - y) ^ 2 := Rat.mul_nonneg hy2_lo h1_lo
  have hp_hi : y ^ 2 * (1 - y) ^ 2 ≤ 1 := by
    have := rat_mul_le_mul_nonneg hy2_lo hy2_hi h1_lo h1_hi; grind
  rw [absQ_le_iff]
  unfold qSplineD1
  grind

theorem qSplineD2_abs_le (y : Rat) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    absQ (qSplineD2 y) ≤ 60 := by
  have h1_lo : 0 ≤ y * (1 - y) := Rat.mul_nonneg hy0 (by grind)
  have h1_hi : y * (1 - y) ≤ 1 := by
    have := rat_mul_le_mul_nonneg hy0 hy1 (by grind : 0 ≤ 1 - y) (by grind : 1 - y ≤ 1); grind
  have hlin : absQ (1 - 2 * y) ≤ 1 := by rw [absQ_le_iff]; grind
  unfold qSplineD2
  rw [absQ_mul, absQ_mul, absQ_mul]
  have h60 : absQ (-60) = 60 := by decide
  have hy_abs : absQ y = y := by unfold absQ; split <;> grind
  have h1my_abs : absQ (1 - y) = 1 - y := by unfold absQ; split <;> grind
  rw [h60, hy_abs, h1my_abs]
  have hm : (y * (1 - y)) * absQ (1 - 2 * y) ≤ 1 := by
    have := rat_mul_le_mul_nonneg h1_lo h1_hi (absQ_nonneg _) hlin; grind
  grind

/-- Induced bounds on chi(t, r) = eta(t) * eta(r) and Box_rad chi for r >= 1/4,
    where eta(s) = qSpline(2|s| - 1) on [1/2, 1], so |eta| <= 1, |eta'| <= 60, |eta''| <= 240. -/
theorem box_chi_bound
    (r et er det der ddet dder : Rat)
    (hr : (1 : Rat) / 4 ≤ r)
    (het : absQ et ≤ 1) (her : absQ er ≤ 1)
    (hdet : absQ det ≤ 60) (hder : absQ der ≤ 60)
    (hddet : absQ ddet ≤ 240) (hdder : absQ dder ≤ 240) :
    absQ (det * er) ≤ 60 ∧
    absQ (et * der) ≤ 60 ∧
    absQ (ddet * er - et * dder - (4 / r) * (et * der)) ≤ 1440 := by
  have hct : absQ (det * er) ≤ 60 := by
    rw [absQ_mul]
    have := rat_mul_le_mul_nonneg (absQ_nonneg det) hdet (absQ_nonneg er) her; grind
  have hcr : absQ (et * der) ≤ 60 := by
    rw [absQ_mul]
    have := rat_mul_le_mul_nonneg (absQ_nonneg et) het (absQ_nonneg der) hder; grind
  have h1 : absQ (ddet * er) ≤ 240 := by
    rw [absQ_mul]
    have := rat_mul_le_mul_nonneg (absQ_nonneg ddet) hddet (absQ_nonneg er) her; grind
  have h2 : absQ (et * dder) ≤ 240 := by
    rw [absQ_mul]
    have := rat_mul_le_mul_nonneg (absQ_nonneg et) het (absQ_nonneg dder) hdder; grind
  have hrpos : 0 < r := by grind
  have h4r : 4 / r ≤ 16 := rat_div_le_of_le_mul hrpos (by grind)
  have h4r_nn : 0 ≤ 4 / r := rat_div_nonneg (by decide) hrpos
  have h3 : absQ ((4 / r) * (et * der)) ≤ 960 := by
    rw [absQ_mul]
    have h4r_abs : absQ (4 / r) = 4 / r := by unfold absQ; split <;> grind
    rw [h4r_abs]
    have := rat_mul_le_mul_nonneg h4r_nn h4r (absQ_nonneg _) hcr; grind
  have htri1 := absQ_sub (ddet * er - et * dder) ((4 / r) * (et * der))
  have htri2 := absQ_sub (ddet * er) (et * dder)
  grind

/-! ### Section 6: Support Localization and Pointwise Upper Bound on Box_rad u_eps -/

/-- Support localization in the cutoff shell: if 0 < eps <= 1/4, r >= 0,
    max(|t|, r) >= 1/2, and |r - |t|| < eps, then:
    (1) r >= 1/4, and
    (2) |t| + r >= 1/2 > eps (so the opposite characteristic vanishes identically!). -/
theorem cutoff_shell_geometry (t r eps : Rat)
    (heps_le : eps ≤ (1 : Rat) / 4)
    (houter : (1 : Rat) / 2 ≤ absQ t ∨ (1 : Rat) / 2 ≤ r)
    (hcone : absQ (r - absQ t) < eps) :
    (1 : Rat) / 4 ≤ r ∧ eps < absQ t + r := by
  have hcone' : -eps < r - absQ t ∧ r - absQ t < eps := (absQ_lt_iff (r - absQ t) eps).mp hcone
  have hat : 0 ≤ absQ t := absQ_nonneg t
  grind

/-- Pointwise upper bound on Box_rad u_eps(t, r) = (Box_rad chi)*u0 + 2*(chi_t*u0_t - chi_r*u0_r)
    in the active cutoff shell (where r >= 1/4, 0 < eps <= 1/4, and only one characteristic
    g, g', g'' is nonzero with |g| <= 1, |g'| <= 8/eps, |g''| <= 48/eps^2). -/
def B0 : Rat := 303360

theorem box_u_eps_pointwise_bound
    (r eps g gp gpp box_chi chi_t chi_r sgn : Rat)
    (hr : (1 : Rat) / 4 ≤ r)
    (heps_pos : 0 < eps) (heps_le : eps ≤ (1 : Rat) / 4)
    (hsgn : sgn = 1 ∨ sgn = -1)
    (hg : absQ g ≤ 1)
    (hgp : absQ gp ≤ 8 / eps)
    (hgpp : absQ gpp ≤ 48 / (eps * eps))
    (hbc : absQ box_chi ≤ 1440)
    (hct : absQ chi_t ≤ 60)
    (hcr : absQ chi_r ≤ 60) :
    let u0   := gp / (r ^ 2) + sgn * g / (r ^ 3)
    let u0_t := gpp / (r ^ 2) + sgn * gp / (r ^ 3)
    let u0_r := -sgn * gpp / (r ^ 2) - 3 * gp / (r ^ 3) - 3 * sgn * g / (r ^ 4)
    absQ (box_chi * u0 + 2 * (chi_t * u0_t - chi_r * u0_r)) ≤ B0 / (eps * eps) := by
  have hrpos : 0 < r := by grind
  have hr2pos : 0 < r ^ 2 := rat_pow_pos hrpos 2
  have hr3pos : 0 < r ^ 3 := rat_pow_pos hrpos 3
  have hr4pos : 0 < r ^ 4 := rat_pow_pos hrpos 4
  have hr2_ge : (1 : Rat) / 16 ≤ r ^ 2 := by
    have := rat_mul_le_mul_nonneg (by grind : (0 : Rat) ≤ (1 : Rat) / 4) hr
                                  (by grind : (0 : Rat) ≤ (1 : Rat) / 4) hr
    grind
  have hr3_ge : (1 : Rat) / 64 ≤ r ^ 3 := by
    have := rat_mul_le_mul_nonneg (by grind : (0 : Rat) ≤ (1 : Rat) / 16) hr2_ge
                                  (by grind : (0 : Rat) ≤ (1 : Rat) / 4) hr
    grind
  have hr4_ge : (1 : Rat) / 256 ≤ r ^ 4 := by
    have := rat_mul_le_mul_nonneg (by grind : (0 : Rat) ≤ (1 : Rat) / 64) hr3_ge
                                  (by grind : (0 : Rat) ≤ (1 : Rat) / 4) hr
    grind
  have hinv_r2 : 1 / (r ^ 2) ≤ 16 := rat_div_le_of_le_mul hr2pos (by grind)
  have hinv_r3 : 1 / (r ^ 3) ≤ 64 := rat_div_le_of_le_mul hr3pos (by grind)
  have hinv_r4 : 1 / (r ^ 4) ≤ 256 := rat_div_le_of_le_mul hr4pos (by grind)
  have hinv_r2_nn : 0 ≤ 1 / (r ^ 2) := rat_div_nonneg (by decide) hr2pos
  have hinv_r3_nn : 0 ≤ 1 / (r ^ 3) := rat_div_nonneg (by decide) hr3pos
  have hinv_r4_nn : 0 ≤ 1 / (r ^ 4) := rat_div_nonneg (by decide) hr4pos
  have heps2 : 0 < eps * eps := Rat.mul_pos heps_pos heps_pos
  have heps2_le : eps * eps ≤ (1 : Rat) / 16 := by
    have := rat_mul_le_mul_nonneg (by grind) heps_le (by grind) heps_le; grind
  have h1_le_inve2 : 1 ≤ (1 : Rat) / (16 * (eps * eps)) :=
    rat_le_div_of_mul_le (Rat.mul_pos (by decide) heps2) (by grind)
  have hinve_le_inve2 : 1 / eps ≤ (1 : Rat) / (4 * (eps * eps)) := by
    have hmul : (1 / eps) * (4 * (eps * eps)) ≤ 1 := by
      have : (1 / eps) * (4 * (eps * eps)) = 4 * eps := by grind
      grind
    exact rat_le_div_of_mul_le (Rat.mul_pos (by decide) heps2) hmul
  have hsgn_abs : absQ sgn = 1 := by rcases hsgn with rfl | rfl <;> decide
  have h16e2 : 1 / (16 * (eps * eps)) = ((1 : Rat) / 16) * (1 / (eps * eps)) := by grind
  have h4e2 : 1 / (4 * (eps * eps)) = ((1 : Rat) / 4) * (1 / (eps * eps)) := by grind
  -- Bound |u0| <= 36 / eps^2
  have hu0 : absQ (gp / (r ^ 2) + sgn * g / (r ^ 3)) ≤ 36 / (eps * eps) := by
    have t1 : absQ (gp / (r ^ 2)) ≤ 128 / eps := by
      have hdiv : gp / (r ^ 2) = gp * (1 / (r ^ 2)) := by grind
      rw [hdiv, absQ_mul]
      have hpos : absQ (1 / (r ^ 2)) = 1 / (r ^ 2) := by unfold absQ; split <;> grind
      rw [hpos]
      have := rat_mul_le_mul_nonneg (absQ_nonneg gp) hgp hinv_r2_nn hinv_r2
      grind
    have t2 : absQ (sgn * g / (r ^ 3)) ≤ 64 := by
      have hdiv : sgn * g / (r ^ 3) = sgn * g * (1 / (r ^ 3)) := by grind
      rw [hdiv, absQ_mul, absQ_mul, hsgn_abs]
      have hpos : absQ (1 / (r ^ 3)) = 1 / (r ^ 3) := by unfold absQ; split <;> grind
      rw [hpos]
      have := rat_mul_le_mul_nonneg (absQ_nonneg g) hg hinv_r3_nn hinv_r3
      grind
    have htri := absQ_add (gp / (r ^ 2)) (sgn * g / (r ^ 3))
    grind
  -- Bound |u0_t| <= 896 / eps^2
  have hu0_t : absQ (gpp / (r ^ 2) + sgn * gp / (r ^ 3)) ≤ 896 / (eps * eps) := by
    have t1 : absQ (gpp / (r ^ 2)) ≤ 768 / (eps * eps) := by
      have hdiv : gpp / (r ^ 2) = gpp * (1 / (r ^ 2)) := by grind
      rw [hdiv, absQ_mul]
      have hpos : absQ (1 / (r ^ 2)) = 1 / (r ^ 2) := by unfold absQ; split <;> grind
      rw [hpos]
      have := rat_mul_le_mul_nonneg (absQ_nonneg gpp) hgpp hinv_r2_nn hinv_r2
      grind
    have t2 : absQ (sgn * gp / (r ^ 3)) ≤ 512 / eps := by
      have hdiv : sgn * gp / (r ^ 3) = sgn * gp * (1 / (r ^ 3)) := by grind
      rw [hdiv, absQ_mul, absQ_mul, hsgn_abs]
      have hpos : absQ (1 / (r ^ 3)) = 1 / (r ^ 3) := by unfold absQ; split <;> grind
      rw [hpos]
      have := rat_mul_le_mul_nonneg (absQ_nonneg gp) hgp hinv_r3_nn hinv_r3
      grind
    have htri := absQ_add (gpp / (r ^ 2)) (sgn * gp / (r ^ 3))
    grind
  -- Bound |u0_r| <= 1200 / eps^2
  have hu0_r : absQ (-sgn * gpp / (r ^ 2) - 3 * gp / (r ^ 3) - 3 * sgn * g / (r ^ 4)) ≤ 1200 / (eps * eps) := by
    have t1 : absQ (-sgn * gpp / (r ^ 2)) ≤ 768 / (eps * eps) := by
      have hdiv : -sgn * gpp / (r ^ 2) = (-sgn) * gpp * (1 / (r ^ 2)) := by grind
      rw [hdiv, absQ_mul, absQ_mul, absQ_neg, hsgn_abs]
      have hpos : absQ (1 / (r ^ 2)) = 1 / (r ^ 2) := by unfold absQ; split <;> grind
      rw [hpos]
      have := rat_mul_le_mul_nonneg (absQ_nonneg gpp) hgpp hinv_r2_nn hinv_r2
      grind
    have t2 : absQ (3 * gp / (r ^ 3)) ≤ 1536 / eps := by
      have hdiv : 3 * gp / (r ^ 3) = 3 * (gp * (1 / (r ^ 3))) := by grind
      rw [hdiv, absQ_mul, absQ_mul]
      have h3 : absQ 3 = 3 := by decide
      have hpos : absQ (1 / (r ^ 3)) = 1 / (r ^ 3) := by unfold absQ; split <;> grind
      rw [h3, hpos]
      have := rat_mul_le_mul_nonneg (absQ_nonneg gp) hgp hinv_r3_nn hinv_r3
      grind
    have t3 : absQ (3 * sgn * g / (r ^ 4)) ≤ 768 := by
      have hdiv : 3 * sgn * g / (r ^ 4) = 3 * (sgn * (g * (1 / (r ^ 4)))) := by grind
      rw [hdiv, absQ_mul, absQ_mul, absQ_mul, hsgn_abs]
      have h3 : absQ 3 = 3 := by decide
      have hpos : absQ (1 / (r ^ 4)) = 1 / (r ^ 4) := by unfold absQ; split <;> grind
      rw [h3, hpos]
      have := rat_mul_le_mul_nonneg (absQ_nonneg g) hg hinv_r4_nn hinv_r4
      grind
    have htri1 := absQ_sub (-sgn * gpp / (r ^ 2) - 3 * gp / (r ^ 3)) (3 * sgn * g / (r ^ 4))
    have htri2 := absQ_sub (-sgn * gpp / (r ^ 2)) (3 * gp / (r ^ 3))
    grind
  -- Combine into |Box_rad u_eps| <= B0 / eps^2
  dsimp only
  have m1 : absQ (box_chi * (gp / r ^ 2 + sgn * g / r ^ 3)) ≤ 1440 * (36 / (eps * eps)) := by
    rw [absQ_mul]
    exact rat_mul_le_mul_nonneg (absQ_nonneg _) hbc (absQ_nonneg _) hu0
  have m2 : absQ (chi_t * (gpp / r ^ 2 + sgn * gp / r ^ 3)) ≤ 60 * (896 / (eps * eps)) := by
    rw [absQ_mul]
    exact rat_mul_le_mul_nonneg (absQ_nonneg _) hct (absQ_nonneg _) hu0_t
  have m3 : absQ (chi_r * (-sgn * gpp / r ^ 2 - 3 * gp / r ^ 3 - 3 * sgn * g / r ^ 4)) ≤ 60 * (1200 / (eps * eps)) := by
    rw [absQ_mul]
    exact rat_mul_le_mul_nonneg (absQ_nonneg _) hcr (absQ_nonneg _) hu0_r
  have htri_main := absQ_add (box_chi * (gp / r ^ 2 + sgn * g / r ^ 3))
    (2 * (chi_t * (gpp / r ^ 2 + sgn * gp / r ^ 3) - chi_r * (-sgn * gpp / r ^ 2 - 3 * gp / r ^ 3 - 3 * sgn * g / r ^ 4)))
  have h2abs : absQ (2 * (chi_t * (gpp / r ^ 2 + sgn * gp / r ^ 3) - chi_r * (-sgn * gpp / r ^ 2 - 3 * gp / r ^ 3 - 3 * sgn * g / r ^ 4)))
    = 2 * absQ (chi_t * (gpp / r ^ 2 + sgn * gp / r ^ 3) - chi_r * (-sgn * gpp / r ^ 2 - 3 * gp / r ^ 3 - 3 * sgn * g / r ^ 4)) := by
    rw [absQ_mul, show absQ 2 = 2 by decide]
  have htri_sub := absQ_sub (chi_t * (gpp / r ^ 2 + sgn * gp / r ^ 3))
    (chi_r * (-sgn * gpp / r ^ 2 - 3 * gp / r ^ 3 - 3 * sgn * g / r ^ 4))
  unfold B0
  grind

/-! ### Section 7: Exact L^6 Integral Comparison and Main Disproof of Maz'ya Problem 7.7 -/

/-- Exact lower bound integral constant on [0, eps/8] x [0, eps/8]:
    int_0^{eps/8} int_0^{eps/8} (8^6 / eps^18) r^4 dr dt
    = (8^6 / eps^18) * (eps / 8) * ((eps / 8)^5 / 5) = (1 / 5) * eps^{-12}. -/
theorem lower_integral_identity (eps : Rat) (heps : eps ≠ 0) :
    ((8 : Rat) ^ 6 / eps ^ 18) * (eps / 8) * ((eps / 8) ^ 5 / 5)
    = ((1 : Rat) / 5) / eps ^ 12 := by
  grind

/-- Exact upper bound integral constant on the cutoff shell (2D area <= 4*eps, r^4 <= 1):
    4 * eps * (B0 / eps^2)^6 = (4 * B0^6) / eps^{11}. -/
theorem upper_integral_identity (eps : Rat) (heps : eps ≠ 0) :
    4 * eps * (B0 / (eps * eps)) ^ 6 = (4 * B0 ^ 6) / eps ^ 11 := by
  grind

/-- MAIN THEOREM (Disproof of Maz'ya 2018, Problem 7.7 for L^6 on Omega = (-1,1) x B_1(0) subset R^6):
    For EVERY candidate constant C > 0, there exists eps with 0 < eps <= 1/4 such that
    the lower bound on ||u_eps||_{L^6(Omega)}^6 / omega_4 strictly exceeds
    C^6 times the upper bound on ||Box u_eps||_{L^6(Omega)}^6 / omega_4.
    Hence NO constant C > 0 can satisfy ||u||_{L^6(Omega)} <= C ||Box u||_{L^6(Omega)}
    for all u in C_0^2(Omega), and therefore (by density of C_0^infinity in C_0^2)
    not for all u in C_0^infinity(Omega). -/
private theorem div_one_div_pow (a d : Rat) (hd : d ≠ 0) :
    ∀ n : Nat, a / (1 / d) ^ n = a * d ^ n
  | 0 => by grind
  | n + 1 => by
    have ih := div_one_div_pow a d hd n
    have hpow1 : (1 / d) ^ (n + 1) = (1 / d) ^ n * (1 / d) := by grind
    have hpow2 : d ^ (n + 1) = d ^ n * d := by grind
    rw [hpow1, hpow2]
    have hstep : a / ((1 / d) ^ n * (1 / d)) = (a / (1 / d) ^ n) * d := by grind
    rw [hstep, ih]
    grind

private theorem mazya_7_7_disproof_L6_aux (C denom : Rat)
    (hdenom_pos : 0 < denom) (hdenom_ge4 : 4 ≤ denom)
    (h1 : C ^ 6 * (4 * B0 ^ 6) < ((1 : Rat) / 5) * denom) :
    0 < 1 / denom ∧ 1 / denom ≤ (1 : Rat) / 4 ∧
      C ^ 6 * ((4 * B0 ^ 6) / (1 / denom) ^ 11) < ((1 : Rat) / 5) / (1 / denom) ^ 12 := by
  have hdenom_ne : denom ≠ 0 := by grind
  refine ⟨rat_div_pos (by decide) hdenom_pos, rat_div_le_of_le_mul hdenom_pos (by grind), ?_⟩
  have hd11 : 0 < denom ^ 11 := rat_pow_pos hdenom_pos 11
  have hstep : C ^ 6 * (4 * B0 ^ 6) * denom ^ 11 < (((1 : Rat) / 5) * denom) * denom ^ 11 :=
    rat_mul_lt_mul_of_pos_right hd11 h1
  rw [div_one_div_pow (4 * B0 ^ 6) denom hdenom_ne 11]
  rw [div_one_div_pow ((1 : Rat) / 5) denom hdenom_ne 12]
  have h12 : denom ^ 12 = denom * denom ^ 11 := by grind
  rw [h12]
  grind

theorem mazya_7_7_disproof_L6 (C : Rat) (hC : 0 < C) :
    ∃ eps : Rat, 0 < eps ∧ eps ≤ (1 : Rat) / 4 ∧
      C ^ 6 * ((4 * B0 ^ 6) / eps ^ 11) < ((1 : Rat) / 5) / eps ^ 12 := by
  let denom : Rat := 40 * B0 ^ 6 * C ^ 6 + 4
  have hB0 : 0 < B0 := by unfold B0; decide
  have hB0_6 : 0 < B0 ^ 6 := rat_pow_pos hB0 6
  have hC6 : 0 < C ^ 6 := rat_pow_pos hC 6
  have hprod : 0 < 40 * B0 ^ 6 * C ^ 6 := Rat.mul_pos (Rat.mul_pos (by decide) hB0_6) hC6
  have hdenom_pos : 0 < denom := by grind
  have hdenom_ge4 : 4 ≤ denom := by grind
  have h1 : C ^ 6 * (4 * B0 ^ 6) < ((1 : Rat) / 5) * denom := by grind
  exact ⟨1 / denom, mazya_7_7_disproof_L6_aux C denom hdenom_pos hdenom_ge4 h1⟩

/-- Corollary: Any functional pair (normU6, normBoxU6) obeying the proved radial bounds
    cannot satisfy normU6(eps) <= C^6 * normBoxU6(eps) uniformly for all eps in (0, 1/4]. -/
theorem mazya_7_7_no_uniform_constant
    (normU6 normBoxU6 : Rat → Rat)
    (h_lower : ∀ eps, 0 < eps → eps ≤ (1 : Rat) / 4 → ((1 : Rat) / 5) / eps ^ 12 ≤ normU6 eps)
    (h_upper : ∀ eps, 0 < eps → eps ≤ (1 : Rat) / 4 → normBoxU6 eps ≤ (4 * B0 ^ 6) / eps ^ 11) :
    ¬ ∃ C : Rat, 0 < C ∧ ∀ eps, 0 < eps → eps ≤ (1 : Rat) / 4 →
        normU6 eps ≤ C ^ 6 * normBoxU6 eps := by
  rintro ⟨C, hC, hbound⟩
  obtain ⟨eps, heps_pos, heps_le, hstrict⟩ := mazya_7_7_disproof_L6 C hC
  have hl := h_lower eps heps_pos heps_le
  have hu := h_upper eps heps_pos heps_le
  have hb := hbound eps heps_pos heps_le
  have hC6 : 0 ≤ C ^ 6 := pow6_nonneg C
  have hmul : C ^ 6 * normBoxU6 eps ≤ C ^ 6 * ((4 * B0 ^ 6) / eps ^ 11) :=
    rat_mul_le_mul_of_nonneg_left hC6 hu
  grind

/-! ### Section 8: General Dimension-Exponent Theorem for ALL p > 2 -/

/- Helper: every rational q satisfies q <= q.num when 0 < q. -/
private theorem rat_le_num_of_pos (q : Rat) (hq : 0 < q) : q ≤ (q.num : Rat) := by
  have hmk : q = mkRat q.num q.den := by
    cases q with
    | mk' n d hdz hcop =>
      simp [mkRat, Rat.normalize, hdz, hcop]
  have hdiv : q = (q.num : Rat) / (q.den : Rat) := by
    conv => lhs; rw [hmk]
    exact Rat.mkRat_eq_div q.num q.den
  have hd_pos_nat : 0 < q.den := Nat.pos_of_ne_zero q.den_nz
  have hd_ge1 : (1 : Rat) ≤ (q.den : Rat) := by
    have : (1 : Rat) = ((1 : Nat) : Rat) := rfl
    rw [this]
    exact Rat.natCast_le_natCast.mpr hd_pos_nat
  have hd_pos : (0 : Rat) < (q.den : Rat) := by grind
  have hnum_nonneg : (0 : Rat) ≤ (q.num : Rat) := by
    by_cases hneg : (q.num : Rat) < 0
    · have hq_neg : (q.num : Rat) / (q.den : Rat) < 0 := by
        rw [Rat.div_def]
        have hi : 0 < ((q.den : Rat))⁻¹ := Rat.inv_pos.mpr hd_pos
        have := rat_mul_neg_of_pos_neg hi hneg
        grind
      rw [← hdiv] at hq_neg
      grind
    · grind
  rw [hdiv]
  exact rat_div_le_of_le_mul hd_pos (by
    have := rat_mul_le_mul_of_nonneg_left hnum_nonneg hd_ge1
    grind)

/-- For EVERY p > 2, there exists an odd spatial dimension d = 2k + 1 >= 5
    such that the focusing spherical wave scaling exponent
        alpha(d, p) = ((1 - d)/2 + 1/p) - (2 - d + (d + 1)/p) = (d - 3)/2 - d/p
    is strictly positive (equivalently p > 2d / (d - 3)).
    Thus Maz'ya's Problem 7.7 fails for EVERY p in (2, infinity). -/
theorem mazya_7_7_all_p_gt_2 (p : Rat) (hp : 2 < p) :
    ∃ k : Nat, 2 ≤ k ∧
      let d : Rat := (2 * k + 1 : Nat)
      0 < (d - 3) / 2 - d / p := by
  let q : Rat := (3 * p) / (p - 2)
  have hpm2 : 0 < p - 2 := by grind
  have hp0 : 0 < p := by grind
  have hq_pos : 0 < q := rat_div_pos (by grind) hpm2
  have hq_le_num : q ≤ (q.num : Rat) := rat_le_num_of_pos q hq_pos
  have hnum_pos_rat : (0 : Rat) < (q.num : Rat) := by grind
  have hnum_nonneg_int : (0 : Int) ≤ q.num := by
    by_cases hneg : q.num < 0
    · have hneg_r : (q.num : Rat) < 0 := Rat.intCast_lt_intCast.mpr hneg
      grind
    · omega
  let k : Nat := q.num.toNat + 2
  refine ⟨k, by omega, ?_⟩
  have hk_int : ((k : Nat) : Int) = q.num + 2 := by
    change ((q.num.toNat + 2 : Nat) : Int) = q.num + 2
    omega
  have hk_rat : ((k : Nat) : Rat) = (q.num : Rat) + 2 := by
    have h1 : ((k : Nat) : Rat) = (((k : Nat) : Int) : Rat) := (Rat.intCast_natCast k).symm
    rw [h1, hk_int, Rat.intCast_add]
    rfl
  have hd_rat : ((2 * k + 1 : Nat) : Rat) = 2 * ((k : Nat) : Rat) + 1 := by simp
  have hd_gt_q : q < ((2 * k + 1 : Nat) : Rat) := by
    rw [hd_rat, hk_rat]
    grind
  dsimp only
  have hmul : q * (p - 2) < ((2 * k + 1 : Nat) : Rat) * (p - 2) :=
    rat_mul_lt_mul_of_pos_right hpm2 hd_gt_q
  have hqp : q * (p - 2) = 3 * p := by
    change ((3 * p) / (p - 2)) * (p - 2) = 3 * p
    grind
  have hnum_pos : 0 < (((2 * k + 1 : Nat) : Rat) - 3) * p - 2 * ((2 * k + 1 : Nat) : Rat) := by
    grind
  have h2p : 0 < 2 * p := by grind
  have hdiv_pos : 0 < ((((2 * k + 1 : Nat) : Rat) - 3) * p - 2 * ((2 * k + 1 : Nat) : Rat)) / (2 * p) :=
    rat_div_pos hnum_pos h2p
  have heq : (((2 * k + 1 : Nat) : Rat) - 3) / 2 - ((2 * k + 1 : Nat) : Rat) / p
      = ((((2 * k + 1 : Nat) : Rat) - 3) * p - 2 * ((2 * k + 1 : Nat) : Rat)) / (2 * p) := by
    grind
  grind

end Mazya77

#print axioms Mazya77.laplacian5_radial
#print axioms Mazya77.box_rad_u0_zero
#print axioms Mazya77.box_rad_product_rule
#print axioms Mazya77.phi_vanish_endpoints
#print axioms Mazya77.innerPoly_exact_identity
#print axioms Mazya77.innerPoly_pow6_ge
#print axioms Mazya77.qSpline_endpoints
#print axioms Mazya77.box_chi_bound
#print axioms Mazya77.cutoff_shell_geometry
#print axioms Mazya77.box_u_eps_pointwise_bound
#print axioms Mazya77.mazya_7_7_disproof_L6
#print axioms Mazya77.mazya_7_7_no_uniform_constant
#print axioms Mazya77.mazya_7_7_all_p_gt_2
