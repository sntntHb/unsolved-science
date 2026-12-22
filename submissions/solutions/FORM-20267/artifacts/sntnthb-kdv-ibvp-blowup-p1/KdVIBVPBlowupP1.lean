/-!
# Complete Resolution of Open Problem 1 in Capistrano-Filho, Sun, and Zhang (2019 / arXiv:1810.02698)

**Paper**: Roberto A. Capistrano-Filho, Shu-Ming Sun, and Bing-Yu Zhang,
*"Initial boundary value problem for Korteweg-de Vries equation: a review and open problems"*,
São Paulo Journal of Mathematical Sciences 13 (2019), 402–417 (arXiv:1810.02698).

**Open Problem 1** (Section 4, eq. (4.1)–(4.2)):
> *Is the IBVP (4.1) globally well-posed in the space $H^s(0,L)$ for some $s \ge 0$ or equivalently,
> does any solution of the IBVP (4.1) blow up in some space $H^s(0,L)$ in finite time?*

**Resolution (NEGATIVE for global well-posedness / POSITIVE for finite-time blow-up)**:
For every domain length $L > 0$ and every finite blow-up time $T > 0$, we exhibit an explicit
real-valued $C^\infty([0,L] \times [0,T))$ classical solution
$$u(x,t) = \frac{x - L/2}{t - T} - 1$$
of the nonlinear KdV equation
$$u_t + u_x + u_{xxx} + u u_x = 0, \qquad (x,t) \in [0,L] \times [0,T),$$
satisfying the **homogeneous** boundary condition $\mathcal{B}_4 u = (0, 0, 0)$:
$$u_{xx}(0,t) = 0, \qquad u_{xx}(L,t) = 0, \qquad u_x(L,t) + \frac{1}{L} u(0,t) - \frac{1}{L} u(L,t) = 0,$$
whose coefficients satisfy hypotheses (A2), (B2), and (C) of Theorem H (Capistrano-Filho, Sun,
and Zhang 2018), and whose $L^2(0,L)$ squared norm is exactly
$$\|u(\cdot, t)\|_{L^2(0,L)}^2 = \frac{L^3}{12(T - t)^2} + L \xrightarrow[t \to T^-]{} +\infty.$$
Hence the global a priori $L^2(0,L)$ bound (4.2) fails, and the IBVP (4.1) is **not** globally
well-posed in $H^s(0,L)$ for any $s \ge 0$, even for homogeneous boundary data $\vec{h} \equiv 0$
and $C^\infty$ compatible initial data.

This file is 100% standalone pure Lean 4 (`Init`-only, zero external imports, zero custom axioms).
-/

namespace KdVIBVPBlowup

/-! ## Section 1: Ordered Field Axiomatization and Basic Algebra/Order Lemmas -/

class OrderedField (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  inv : R → R
  lt : R → R → Prop
  le : R → R → Prop
  add_assoc : ∀ a b c : R, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : R, add a b = add b a
  zero_add : ∀ a : R, add zero a = a
  add_left_neg : ∀ a : R, add (neg a) a = zero
  mul_assoc : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : R, mul a b = mul b a
  one_mul : ∀ a : R, mul one a = a
  left_distrib : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv_cancel : ∀ a : R, a ≠ zero → mul a (inv a) = one
  zero_ne_one : zero ≠ one
  le_iff_lt_or_eq : ∀ a b : R, le a b ↔ lt a b ∨ a = b
  lt_irrefl : ∀ a : R, ¬ lt a a
  lt_trans : ∀ a b c : R, lt a b → lt b c → lt a c
  lt_trichotomy : ∀ a b : R, lt a b ∨ a = b ∨ lt b a
  add_lt_add_left : ∀ a b c : R, lt a b → lt (add c a) (add c b)
  mul_pos : ∀ a b : R, lt zero a → lt zero b → lt zero (mul a b)

section FieldLemmas

variable {R : Type} [F : OrderedField R]

local notation "fzero" => OrderedField.zero
local notation "fone" => OrderedField.one
local notation "finv" => OrderedField.inv
local infixl:65 " +f " => OrderedField.add
local infixl:65 " -f " => fun a b => OrderedField.add a (OrderedField.neg b)
local infixl:70 " *f " => OrderedField.mul
local infixl:70 " /f " => fun a b => OrderedField.mul a (OrderedField.inv b)
local prefix:75 "-f" => OrderedField.neg
local infix:50 " <f " => OrderedField.lt
local infix:50 " ≤f " => OrderedField.le

def ftwo : R := fone +f fone
def fthree : R := ftwo +f fone
def fsix : R := ftwo *f fthree
def ftwelve : R := ftwo *f fsix
def fsq (a : R) : R := a *f a
def fcube (a : R) : R := (a *f a) *f a

theorem add_zero (a : R) : a +f fzero = a := by
  rw [show a +f fzero = fzero +f a from F.add_comm a fzero]
  exact F.zero_add a

theorem add_right_neg (a : R) : a +f (-fa) = fzero := by
  rw [show a +f (-fa) = (-fa) +f a from F.add_comm a (-fa)]
  exact F.add_left_neg a

theorem sub_self (a : R) : a -f a = fzero := add_right_neg a

theorem add_left_cancel {a b c : R} (h : a +f b = a +f c) : b = c := by
  have h1 : (-fa) +f (a +f b) = (-fa) +f (a +f c) := congrArg (OrderedField.add (-fa)) h
  rw [← F.add_assoc, ← F.add_assoc, F.add_left_neg, F.zero_add, F.zero_add] at h1
  exact h1

theorem add_right_cancel {a b c : R} (h : a +f c = b +f c) : a = b := by
  apply add_left_cancel (a := c)
  rw [F.add_comm c a, F.add_comm c b]
  exact h

theorem neg_eq_of_add_eq_zero {a b : R} (h : a +f b = fzero) : -fa = b := by
  apply add_left_cancel (a := a)
  rw [add_right_neg, h]

theorem neg_zero : -f(fzero : R) = fzero :=
  neg_eq_of_add_eq_zero (F.zero_add fzero)

theorem neg_neg (a : R) : -f(-fa) = a :=
  neg_eq_of_add_eq_zero (F.add_left_neg a)

theorem neg_add (a b : R) : -f(a +f b) = (-fa) +f (-fb) := by
  apply neg_eq_of_add_eq_zero
  calc (a +f b) +f ((-fa) +f (-fb))
      = a +f (b +f ((-fb) +f (-fa))) := by rw [F.add_assoc, F.add_comm (-fa) (-fb)]
    _ = a +f ((b +f (-fb)) +f (-fa)) := by rw [← F.add_assoc b (-fb) (-fa)]
    _ = a +f (fzero +f (-fa)) := by rw [add_right_neg]
    _ = a +f (-fa) := by rw [F.zero_add]
    _ = fzero := add_right_neg a

theorem neg_sub (a b : R) : -f(a -f b) = b -f a := by
  show -f(a +f (-fb)) = b +f (-fa)
  rw [neg_add, neg_neg, F.add_comm]

theorem sub_zero (a : R) : a -f fzero = a := by
  show a +f (-ffzero) = a
  rw [neg_zero, add_zero]

theorem zero_sub (a : R) : fzero -f a = -fa := F.zero_add (-fa)

theorem add_sub_cancel (a b : R) : (a +f b) -f b = a := by
  show (a +f b) +f (-fb) = a
  rw [F.add_assoc, add_right_neg, add_zero]

theorem sub_add_cancel (a b : R) : (a -f b) +f b = a := by
  show (a +f (-fb)) +f b = a
  rw [F.add_assoc, F.add_left_neg, add_zero]

theorem mul_one (a : R) : a *f fone = a := by
  rw [F.mul_comm]
  exact F.one_mul a

theorem right_distrib (a b c : R) : (a +f b) *f c = a *f c +f b *f c := by
  rw [F.mul_comm, F.left_distrib, F.mul_comm c a, F.mul_comm c b]

theorem mul_zero (a : R) : a *f fzero = fzero := by
  have h : a *f fzero +f a *f fzero = a *f fzero +f fzero := by
    rw [← F.left_distrib, F.zero_add, add_zero]
  exact add_left_cancel h

theorem zero_mul (a : R) : fzero *f a = fzero := by
  rw [F.mul_comm]
  exact mul_zero a

theorem mul_neg (a b : R) : a *f (-fb) = -f(a *f b) := by
  symm
  apply neg_eq_of_add_eq_zero
  rw [← F.left_distrib, add_right_neg, mul_zero]

theorem neg_mul (a b : R) : (-fa) *f b = -f(a *f b) := by
  rw [F.mul_comm, mul_neg, F.mul_comm]

theorem neg_mul_neg (a b : R) : (-fa) *f (-fb) = a *f b := by
  rw [neg_mul, mul_neg, neg_neg]

theorem mul_sub (a b c : R) : a *f (b -f c) = a *f b -f a *f c := by
  show a *f (b +f (-fc)) = a *f b +f (-f(a *f c))
  rw [F.left_distrib, mul_neg]

theorem sub_mul (a b c : R) : (a -f b) *f c = a *f c -f b *f c := by
  rw [F.mul_comm, mul_sub, F.mul_comm c a, F.mul_comm c b]

theorem inv_mul_cancel {a : R} (ha : a ≠ fzero) : finv a *f a = fone := by
  rw [F.mul_comm]
  exact F.mul_inv_cancel a ha

theorem div_self {a : R} (ha : a ≠ fzero) : a /f a = fone :=
  F.mul_inv_cancel a ha

theorem mul_div_cancel {a b : R} (hb : b ≠ fzero) : (a /f b) *f b = a := by
  show (a *f finv b) *f b = a
  rw [F.mul_assoc, inv_mul_cancel hb, mul_one]

theorem div_mul_cancel {a b : R} (hb : b ≠ fzero) : (a *f b) /f b = a := by
  show (a *f b) *f finv b = a
  rw [F.mul_assoc, F.mul_inv_cancel b hb, mul_one]

theorem mul_eq_zero_iff {a b : R} : a *f b = fzero ↔ a = fzero ∨ b = fzero := by
  constructor
  · intro h
    cases F.lt_trichotomy a fzero with
    | inl hlt =>
      right
      have ha : a ≠ fzero := fun he => F.lt_irrefl fzero (he ▸ hlt)
      calc b = fone *f b := (F.one_mul b).symm
        _ = (finv a *f a) *f b := by rw [inv_mul_cancel ha]
        _ = finv a *f (a *f b) := F.mul_assoc _ _ _
        _ = finv a *f fzero := by rw [h]
        _ = fzero := mul_zero _
    | inr h2 =>
      cases h2 with
      | inl heq => left; exact heq
      | inr hgt =>
        right
        have ha : a ≠ fzero := fun he => F.lt_irrefl fzero (he ▸ hgt)
        calc b = fone *f b := (F.one_mul b).symm
          _ = (finv a *f a) *f b := by rw [inv_mul_cancel ha]
          _ = finv a *f (a *f b) := F.mul_assoc _ _ _
          _ = finv a *f fzero := by rw [h]
          _ = fzero := mul_zero _
  · intro h
    cases h with
    | inl ha => rw [ha]; exact zero_mul b
    | inr hb => rw [hb]; exact mul_zero a

theorem mul_ne_zero {a b : R} (ha : a ≠ fzero) (hb : b ≠ fzero) : a *f b ≠ fzero := by
  intro h
  rcases mul_eq_zero_iff.mp h with rfl | rfl
  · exact ha rfl
  · exact hb rfl

theorem inv_mul_rev {a b : R} (ha : a ≠ fzero) (hb : b ≠ fzero) :
    finv (a *f b) = finv b *f finv a := by
  have hab : a *f b ≠ fzero := mul_ne_zero ha hb
  calc finv (a *f b)
      = fone *f finv (a *f b) := (F.one_mul _).symm
    _ = ((finv b *f finv a) *f (a *f b)) *f finv (a *f b) := by
        have h1 : (finv b *f finv a) *f (a *f b) = fone := by
          calc (finv b *f finv a) *f (a *f b)
              = finv b *f ((finv a *f a) *f b) := by rw [F.mul_assoc, ← F.mul_assoc (finv a) a b]
            _ = finv b *f (fone *f b) := by rw [inv_mul_cancel ha]
            _ = finv b *f b := by rw [F.one_mul]
            _ = fone := inv_mul_cancel hb
        rw [h1]
    _ = (finv b *f finv a) *f ((a *f b) *f finv (a *f b)) := F.mul_assoc _ _ _
    _ = (finv b *f finv a) *f fone := by rw [F.mul_inv_cancel (a *f b) hab]
    _ = finv b *f finv a := mul_one _

theorem inv_neg {a : R} (ha : a ≠ fzero) : finv (-fa) = -f(finv a) := by
  have hna : -fa ≠ fzero := by
    intro h
    have : a = fzero := by rw [← neg_neg a, h, neg_zero]
    exact ha this
  calc finv (-fa)
      = fone *f finv (-fa) := (F.one_mul _).symm
    _ = ((-f(finv a)) *f (-fa)) *f finv (-fa) := by
        rw [neg_mul_neg, inv_mul_cancel ha]
    _ = (-f(finv a)) *f ((-fa) *f finv (-fa)) := F.mul_assoc _ _ _
    _ = (-f(finv a)) *f fone := by rw [F.mul_inv_cancel (-fa) hna]
    _ = -f(finv a) := mul_one _

theorem div_add_div {a b c d : R} (hb : b ≠ fzero) (hd : d ≠ fzero) :
    (a /f b) +f (c /f d) = (a *f d +f c *f b) /f (b *f d) := by
  show (a *f finv b) +f (c *f finv d) = (a *f d +f c *f b) *f finv (b *f d)
  rw [inv_mul_rev hb hd, right_distrib]
  have h1 : (a *f d) *f (finv d *f finv b) = a *f finv b := by
    calc (a *f d) *f (finv d *f finv b)
        = a *f ((d *f finv d) *f finv b) := by rw [F.mul_assoc, ← F.mul_assoc d (finv d)]
      _ = a *f (fone *f finv b) := by rw [F.mul_inv_cancel d hd]
      _ = a *f finv b := by rw [F.one_mul]
  have h2 : (c *f b) *f (finv d *f finv b) = c *f finv d := by
    calc (c *f b) *f (finv d *f finv b)
        = (c *f b) *f (finv b *f finv d) := by rw [F.mul_comm (finv d) (finv b)]
      _ = c *f ((b *f finv b) *f finv d) := by rw [F.mul_assoc, ← F.mul_assoc b (finv b)]
      _ = c *f (fone *f finv d) := by rw [F.mul_inv_cancel b hb]
      _ = c *f finv d := by rw [F.one_mul]
  rw [h1, h2]

theorem div_sub_div {a b c d : R} (hb : b ≠ fzero) (hd : d ≠ fzero) :
    (a /f b) -f (c /f d) = (a *f d -f c *f b) /f (b *f d) := by
  have h1 : -f(c /f d) = (-fc) /f d := by
    show -f(c *f finv d) = (-fc) *f finv d
    exact (neg_mul c (finv d)).symm
  show (a /f b) +f (-f(c /f d)) = (a *f d +f (-f(c *f b))) /f (b *f d)
  rw [h1, div_add_div hb hd, neg_mul]

theorem div_mul_div {a b c d : R} (hb : b ≠ fzero) (hd : d ≠ fzero) :
    (a /f b) *f (c /f d) = (a *f c) /f (b *f d) := by
  show (a *f finv b) *f (c *f finv d) = (a *f c) *f finv (b *f d)
  rw [inv_mul_rev hb hd, F.mul_comm (finv d) (finv b)]
  calc (a *f finv b) *f (c *f finv d)
      = a *f (finv b *f (c *f finv d)) := F.mul_assoc _ _ _
    _ = a *f ((c *f finv b) *f finv d) := by rw [← F.mul_assoc (finv b) c, F.mul_comm (finv b) c]
    _ = a *f (c *f (finv b *f finv d)) := by rw [F.mul_assoc c (finv b)]
    _ = (a *f c) *f (finv b *f finv d) := (F.mul_assoc _ _ _).symm

theorem div_neg_denom {a b : R} (hb : b ≠ fzero) : a /f (-fb) = -f(a /f b) := by
  show a *f finv (-fb) = -f(a *f finv b)
  rw [inv_neg hb, mul_neg]

theorem neg_div {a b : R} : (-fa) /f b = -f(a /f b) := neg_mul a (finv b)

theorem zero_div (a : R) : fzero /f a = fzero := zero_mul (finv a)

theorem div_add_same {a b c : R} : (a /f c) +f (b /f c) = (a +f b) /f c :=
  (right_distrib a b (finv c)).symm

theorem div_sub_same {a b c : R} : (a /f c) -f (b /f c) = (a -f b) /f c :=
  (sub_mul a b (finv c)).symm

/-! ### Order Lemmas -/

theorem add_lt_add_right {a b : R} (h : a <f b) (c : R) : a +f c <f b +f c := by
  rw [F.add_comm a c, F.add_comm b c]
  exact F.add_lt_add_left a b c h

theorem add_lt_add {a b c d : R} (h1 : a <f b) (h2 : c <f d) : a +f c <f b +f d :=
  F.lt_trans _ _ _ (add_lt_add_right h1 c) (F.add_lt_add_left c d b h2)

theorem add_pos {a b : R} (ha : fzero <f a) (hb : fzero <f b) : fzero <f a +f b := by
  have h := add_lt_add ha hb
  rw [F.zero_add] at h
  exact h

theorem lt_asymm {a b : R} (h : a <f b) : ¬ (b <f a) :=
  fun h2 => F.lt_irrefl a (F.lt_trans a b a h h2)

theorem ne_of_lt {a b : R} (h : a <f b) : a ≠ b :=
  fun he => F.lt_irrefl a (he ▸ h)

theorem ne_of_gt {a b : R} (h : b <f a) : a ≠ b :=
  fun he => F.lt_irrefl a (he ▸ h)

theorem sub_pos_iff {a b : R} : fzero <f a -f b ↔ b <f a := by
  constructor
  · intro h
    have h1 := add_lt_add_right h b
    rw [F.zero_add, sub_add_cancel] at h1
    exact h1
  · intro h
    have h1 := add_lt_add_right h (-fb)
    rw [add_right_neg] at h1
    exact h1

theorem neg_lt_neg {a b : R} (h : a <f b) : -fb <f -fa := by
  have h1 : fzero <f b -f a := sub_pos_iff.mpr h
  have h2 : -fa +f fzero <f -fa +f (b -f a) := F.add_lt_add_left _ _ (-fa) h1
  rw [add_zero] at h2
  have h3 : -fa +f (b +f (-fa)) = (-fa) +f (b -f a) := rfl
  have h4 : fzero <f (-fa) -f (-fb) := by
    show fzero <f (-fa) +f (-f(-fb))
    rw [neg_neg, F.add_comm]
    exact h1
  exact sub_pos_iff.mp h4

theorem neg_pos_of_neg {a : R} (h : a <f fzero) : fzero <f -fa := by
  have h1 := neg_lt_neg h
  rw [neg_zero] at h1
  exact h1

theorem neg_neg_of_pos {a : R} (h : fzero <f a) : -fa <f fzero := by
  have h1 := neg_lt_neg h
  rw [neg_zero] at h1
  exact h1

theorem le_refl (a : R) : a ≤f a := (F.le_iff_lt_or_eq a a).mpr (Or.inr rfl)

theorem le_of_lt {a b : R} (h : a <f b) : a ≤f b := (F.le_iff_lt_or_eq a b).mpr (Or.inl h)

theorem lt_of_le_of_lt {a b c : R} (h1 : a ≤f b) (h2 : b <f c) : a <f c := by
  rcases (F.le_iff_lt_or_eq a b).mp h1 with hlt | rfl
  · exact F.lt_trans a b c hlt h2
  · exact h2

theorem lt_of_lt_of_le {a b c : R} (h1 : a <f b) (h2 : b ≤f c) : a <f c := by
  rcases (F.le_iff_lt_or_eq b c).mp h2 with hlt | rfl
  · exact F.lt_trans a b c h1 hlt
  · exact h1

theorem not_le_of_gt {a b : R} (h : b <f a) : ¬ (a ≤f b) := by
  intro hle
  rcases (F.le_iff_lt_or_eq a b).mp hle with hlt | rfl
  · exact lt_asymm h hlt
  · exact F.lt_irrefl a h

theorem sq_pos {a : R} (ha : a ≠ fzero) : fzero <f a *f a := by
  rcases F.lt_trichotomy a fzero with hlt | rfl | hgt
  · have hna : fzero <f -fa := neg_pos_of_neg hlt
    have hp := F.mul_pos (-fa) (-fa) hna hna
    rw [neg_mul_neg] at hp
    exact hp
  · exact absurd rfl ha
  · exact F.mul_pos a a hgt hgt

theorem zero_lt_one : (fzero : R) <f fone := by
  have h := sq_pos (F.zero_ne_one.symm)
  rw [F.one_mul] at h
  exact h

theorem zero_lt_two : (fzero : R) <f ftwo := add_pos zero_lt_one zero_lt_one
theorem zero_lt_three : (fzero : R) <f fthree := add_pos zero_lt_two zero_lt_one
theorem zero_lt_six : (fzero : R) <f fsix := F.mul_pos ftwo fthree zero_lt_two zero_lt_three
theorem zero_lt_twelve : (fzero : R) <f ftwelve := F.mul_pos ftwo fsix zero_lt_two zero_lt_six

theorem two_ne_zero : (ftwo : R) ≠ fzero := ne_of_gt zero_lt_two
theorem three_ne_zero : (fthree : R) ≠ fzero := ne_of_gt zero_lt_three
theorem twelve_ne_zero : (ftwelve : R) ≠ fzero := ne_of_gt zero_lt_twelve

theorem mul_lt_mul_of_pos_left {a b c : R} (h : a <f b) (hc : fzero <f c) : c *f a <f c *f b := by
  apply sub_pos_iff.mp
  rw [← mul_sub]
  exact F.mul_pos c (b -f a) hc (sub_pos_iff.mpr h)

theorem mul_lt_mul_of_pos_right {a b c : R} (h : a <f b) (hc : fzero <f c) : a *f c <f b *f c := by
  rw [F.mul_comm a c, F.mul_comm b c]
  exact mul_lt_mul_of_pos_left h hc

theorem mul_le_mul_of_pos_left {a b c : R} (h : a ≤f b) (hc : fzero <f c) : c *f a ≤f c *f b := by
  rcases (F.le_iff_lt_or_eq a b).mp h with hlt | rfl
  · exact le_of_lt (mul_lt_mul_of_pos_left hlt hc)
  · exact le_refl _

theorem inv_pos {a : R} (ha : fzero <f a) : fzero <f finv a := by
  have hne : a ≠ fzero := ne_of_gt ha
  rcases F.lt_trichotomy (finv a) fzero with hlt | heq | hgt
  · have h1 : fzero <f (-f(finv a)) *f a := F.mul_pos _ _ (neg_pos_of_neg hlt) ha
    rw [neg_mul, inv_mul_cancel hne] at h1
    exact absurd (F.lt_trans fzero (-ffone) fzero h1 (neg_neg_of_pos zero_lt_one)) (F.lt_irrefl fzero)
  · have h1 : finv a *f a = fzero := by rw [heq, zero_mul]
    rw [inv_mul_cancel hne] at h1
    exact absurd h1.symm F.zero_ne_one
  · exact hgt

theorem div_pos {a b : R} (ha : fzero <f a) (hb : fzero <f b) : fzero <f a /f b :=
  F.mul_pos a (finv b) ha (inv_pos hb)

theorem div_lt_div_of_pos_right {a b c : R} (h : a <f b) (hc : fzero <f c) : a /f c <f b /f c :=
  mul_lt_mul_of_pos_right h (inv_pos hc)

theorem div_lt_of_lt_mul {a b c : R} (hc : fzero <f c) (h : a <f b *f c) : a /f c <f b := by
  have h1 := div_lt_div_of_pos_right h hc
  rw [div_mul_cancel (ne_of_gt hc)] at h1
  exact h1

theorem lt_div_of_mul_lt {a b c : R} (hc : fzero <f c) (h : a *f c <f b) : a <f b /f c := by
  have h1 := div_lt_div_of_pos_right h hc
  rw [div_mul_cancel (ne_of_gt hc)] at h1
  exact h1

theorem exists_pos_le_both {a b : R} (ha : fzero <f a) (hb : fzero <f b) :
    ∃ δ : R, fzero <f δ ∧ δ ≤f a ∧ δ ≤f b := by
  rcases F.lt_trichotomy a b with hlt | rfl | hgt
  · exact ⟨a, ha, le_refl a, le_of_lt hlt⟩
  · exact ⟨a, ha, le_refl a, le_refl a⟩
  · exact ⟨b, hb, le_of_lt hgt, le_refl b⟩

theorem exists_pos_bound (x : R) : ∃ B : R, fzero <f B ∧ (-fB) <f x ∧ x <f B := by
  rcases F.lt_trichotomy x fzero with hlt | rfl | hgt
  · refine ⟨(-fx) +f fone, add_pos (neg_pos_of_neg hlt) zero_lt_one, ?_, ?_⟩
    · rw [neg_add, neg_neg]
      have h1 : x +f (-ffone) <f x +f fzero := F.add_lt_add_left _ _ x (neg_neg_of_pos zero_lt_one)
      rw [add_zero] at h1
      exact h1
    · exact F.lt_trans x fzero _ hlt (add_pos (neg_pos_of_neg hlt) zero_lt_one)
  · exact ⟨fone, zero_lt_one, neg_neg_of_pos zero_lt_one, zero_lt_one⟩
  · refine ⟨x +f fone, add_pos hgt zero_lt_one, ?_, ?_⟩
    · exact F.lt_trans _ fzero x (neg_neg_of_pos (add_pos hgt zero_lt_one)) hgt
    · have h1 : x +f fzero <f x +f fone := F.add_lt_add_left fzero fone x zero_lt_one
      rw [add_zero] at h1
      exact h1

theorem mul_bound_lt {x y B C : R}
    (hx1 : -fB <f x) (hx2 : x <f B)
    (hy1 : -fC <f y) (hy2 : y <f C)
    (hB : fzero <f B) (hC : fzero <f C) :
    -f(B *f C) <f x *f y ∧ x *f y <f B *f C := by
  rcases F.lt_trichotomy x fzero with hxlt | rfl | hxgt
  · have hnx : fzero <f -fx := neg_pos_of_neg hxlt
    have hnxB : -fx <f B := by
      have := neg_lt_neg hx1; rw [neg_neg] at this; exact this
    constructor
    · have h1 : (-fx) *f y <f B *f C := by
        rcases F.lt_trichotomy y fzero with hylt | rfl | hygt
        · exact F.lt_trans _ fzero _ (by
            have := F.mul_pos (-fx) (-fy) hnx (neg_pos_of_neg hylt)
            rw [mul_neg] at this
            have := neg_lt_neg this; rw [neg_zero, neg_neg] at this; exact this) (F.mul_pos B C hB hC)
        · rw [mul_zero]; exact F.mul_pos B C hB hC
        · exact F.lt_trans _ (B *f y) _
            (mul_lt_mul_of_pos_right hnxB hygt)
            (mul_lt_mul_of_pos_left hy2 hB)
      rw [neg_mul] at h1
      have h2 := neg_lt_neg h1
      rw [neg_neg] at h2
      exact h2
    · have h1 : (-fx) *f (-fy) <f B *f C := by
        rcases F.lt_trichotomy (-fy) fzero with hnylt | heq | hnygt
        · exact F.lt_trans _ fzero _ (by
            have := F.mul_pos (-fx) (-f(-fy)) hnx (neg_pos_of_neg hnylt)
            rw [mul_neg] at this
            have := neg_lt_neg this; rw [neg_zero, neg_neg] at this; exact this) (F.mul_pos B C hB hC)
        · rw [heq, mul_zero]; exact F.mul_pos B C hB hC
        · have hnyC : -fy <f C := by
            have := neg_lt_neg hy1; rw [neg_neg] at this; exact this
          exact F.lt_trans _ (B *f (-fy)) _
            (mul_lt_mul_of_pos_right hnxB hnygt)
            (mul_lt_mul_of_pos_left hnyC hB)
      rw [neg_mul_neg] at h1
      exact h1
  · rw [zero_mul]
    exact ⟨neg_neg_of_pos (F.mul_pos B C hB hC), F.mul_pos B C hB hC⟩
  · constructor
    · have h1 : x *f (-fy) <f B *f C := by
        rcases F.lt_trichotomy (-fy) fzero with hnylt | heq | hnygt
        · exact F.lt_trans _ fzero _ (by
            have := F.mul_pos x (-f(-fy)) hxgt (neg_pos_of_neg hnylt)
            rw [mul_neg] at this
            have := neg_lt_neg this; rw [neg_zero, neg_neg] at this; exact this) (F.mul_pos B C hB hC)
        · rw [heq, mul_zero]; exact F.mul_pos B C hB hC
        · have hnyC : -fy <f C := by
            have := neg_lt_neg hy1; rw [neg_neg] at this; exact this
          exact F.lt_trans _ (B *f (-fy)) _
            (mul_lt_mul_of_pos_right hx2 hnygt)
            (mul_lt_mul_of_pos_left hnyC hB)
      rw [mul_neg] at h1
      have h2 := neg_lt_neg h1
      rw [neg_neg] at h2
      exact h2
    · rcases F.lt_trichotomy y fzero with hylt | rfl | hygt
      · exact F.lt_trans _ fzero _ (by
          have := F.mul_pos x (-fy) hxgt (neg_pos_of_neg hylt)
          rw [mul_neg] at this
          have := neg_lt_neg this; rw [neg_zero, neg_neg] at this; exact this) (F.mul_pos B C hB hC)
      · rw [mul_zero]; exact F.mul_pos B C hB hC
      · exact F.lt_trans _ (B *f y) _
          (mul_lt_mul_of_pos_right hx2 hygt)
          (mul_lt_mul_of_pos_left hy2 hB)

theorem inv_bound_lt {d D : R} (hD : fzero <f D) (hd : D <f d) :
    fzero <f finv d ∧ finv d <f finv D := by
  have hdpos : fzero <f d := F.lt_trans fzero D d hD hd
  constructor
  · exact inv_pos hdpos
  · have h1 : finv d *f D <f finv d *f d := mul_lt_mul_of_pos_left hd (inv_pos hdpos)
    rw [inv_mul_cancel (ne_of_gt hdpos)] at h1
    have h2 : (finv d *f D) *f finv D <f fone *f finv D := mul_lt_mul_of_pos_right h1 (inv_pos hD)
    rw [F.mul_assoc, F.mul_inv_cancel D (ne_of_gt hD), mul_one, F.one_mul] at h2
    exact h2

/-! ## Section 2: Epsilon-Delta Calculus (Derivatives and Exact FTC Integrals) -/

/-- Exact ε-δ derivative of `f : R → R` at `x` with value `f'`. -/
def HasDerivAt (f : R → R) (f' x : R) : Prop :=
  ∀ ε : R, fzero <f ε → ∃ δ : R, fzero <f δ ∧
    ∀ h : R, h ≠ fzero → -fδ <f h → h <f δ →
      -fε <f ((f (x +f h) -f f x) /f h) -f f' ∧
      ((f (x +f h) -f f x) /f h) -f f' <f ε

/-- Constant function has derivative 0. -/
theorem hasDerivAt_const (c x : R) : HasDerivAt (fun _ => c) fzero x := by
  intro ε hε
  refine ⟨fone, zero_lt_one, fun h _ _ _ => ?_⟩
  rw [sub_self, zero_div, sub_zero]
  exact ⟨neg_neg_of_pos hε, hε⟩

/-- Affine function `y ↦ m * y + c` has derivative `m`. -/
theorem hasDerivAt_affine (m c x : R) : HasDerivAt (fun y => m *f y +f c) m x := by
  intro ε hε
  refine ⟨fone, zero_lt_one, fun h hh _ _ => ?_⟩
  have hdiff : ((m *f (x +f h) +f c) -f (m *f x +f c)) /f h -f m = fzero := by
    have hnum : (m *f (x +f h) +f c) -f (m *f x +f c) = m *f h := by
      show (m *f (x +f h) +f c) +f (-f(m *f x +f c)) = m *f h
      rw [F.left_distrib, neg_add]
      calc ((m *f x +f m *f h) +f c) +f ((-f(m *f x)) +f (-fc))
          = (m *f x +f m *f h) +f (c +f ((-fc) +f (-f(m *f x)))) := by
              rw [F.add_assoc, F.add_comm (-f(m *f x)) (-fc)]
        _ = (m *f x +f m *f h) +f ((c +f (-fc)) +f (-f(m *f x))) := by rw [← F.add_assoc c (-fc)]
        _ = (m *f x +f m *f h) +f (-f(m *f x)) := by rw [add_right_neg, F.zero_add]
        _ = m *f h +f (m *f x +f (-f(m *f x))) := by rw [F.add_comm (m *f x) (m *f h), F.add_assoc]
        _ = m *f h := by rw [add_right_neg, add_zero]
    rw [hnum, div_mul_cancel hh, sub_self]
  rw [hdiff]
  exact ⟨neg_neg_of_pos hε, hε⟩

/-- Exact ε-δ derivative of `s ↦ c / (s - T) + d` at `t` (for `t < T`) is `-c / (t - T)^2`. -/
theorem hasDerivAt_inv_shift (c d T t : R) (ht : t <f T) :
    HasDerivAt (fun s => c /f (s -f T) +f d) (-f(c /f fsq (t -f T))) t := by
  intro ε hε
  have hTt : fzero <f T -f t := sub_pos_iff.mpr ht
  have hTt2 : fzero <f (T -f t) /f ftwo := div_pos hTt zero_lt_two
  obtain ⟨B, hBpos, hBc1, hBc2⟩ := exists_pos_bound c
  have hTt_sq : fzero <f fsq (T -f t) := F.mul_pos _ _ hTt hTt
  have hTt_cube : fzero <f fsq (T -f t) *f (T -f t) := F.mul_pos _ _ hTt_sq hTt
  have hdenom : fzero <f ftwo *f B := F.mul_pos ftwo B zero_lt_two hBpos
  have hδ2pos : fzero <f (ε *f (fsq (T -f t) *f (T -f t))) /f (ftwo *f B) :=
    div_pos (F.mul_pos ε _ hε hTt_cube) hdenom
  obtain ⟨δ, hδpos, hδ1, hδ2⟩ := exists_pos_le_both hTt2 hδ2pos
  refine ⟨δ, hδpos, fun h hh h1 h2 => ?_⟩
  have htmT_ne : t -f T ≠ fzero := ne_of_lt (by
    have := neg_neg_of_pos hTt; rw [neg_sub] at this; exact this)
  -- Show (T - t)/2 < T - (t + h), so t + h - T < 0 and t + h - T ≠ 0
  have hTth_gt : (T -f t) /f ftwo <f T -f (t +f h) := by
    have hlt : h <f (T -f t) /f ftwo := lt_of_lt_of_le h2 hδ1
    have hsub : fzero <f (T -f t) /f ftwo -f h := sub_pos_iff.mpr hlt
    have heq : T -f (t +f h) = ((T -f t) /f ftwo) +f ((T -f t) /f ftwo -f h) := by
      have hhalf : (T -f t) /f ftwo +f (T -f t) /f ftwo = T -f t := by
        rw [div_add_same]
        have h2x : (T -f t) +f (T -f t) = (T -f t) *f ftwo := by
          unfold ftwo; rw [F.left_distrib, mul_one]
        rw [h2x, div_mul_cancel two_ne_zero]
      show T +f (-f(t +f h)) = (T -f t) /f ftwo +f ((T -f t) /f ftwo +f (-fh))
      rw [← F.add_assoc, hhalf, neg_add]
      show T +f ((-ft) +f (-fh)) = (T +f (-ft)) +f (-fh)
      exact (F.add_assoc T (-ft) (-fh)).symm
    rw [heq]
    have := F.add_lt_add_left fzero ((T -f t) /f ftwo -f h) ((T -f t) /f ftwo) hsub
    rw [add_zero] at this
    exact this
  have hTth_pos : fzero <f T -f (t +f h) := F.lt_trans _ _ _ hTt2 hTth_gt
  have hthT_ne : (t +f h) -f T ≠ fzero := ne_of_lt (by
    have := neg_neg_of_pos hTth_pos; rw [neg_sub] at this; exact this)
  -- Algebraic simplification of the difference quotient error:
  -- ((c/(t+h-T) + d) - (c/(t-T) + d)) / h - (-c/(t-T)^2) = (c * h) / ((t-T)^2 * (t+h-T))
  have herr : (((c /f ((t +f h) -f T) +f d) -f (c /f (t -f T) +f d)) /f h) -f
      (-f(c /f fsq (t -f T))) =
      (-f(c *f h)) /f (fsq (T -f t) *f (T -f (t +f h))) := by
    -- Cancel +d
    have hcd : (c /f ((t +f h) -f T) +f d) -f (c /f (t -f T) +f d) =
        c /f ((t +f h) -f T) -f c /f (t -f T) := by
      show (c /f ((t +f h) -f T) +f d) +f (-f(c /f (t -f T) +f d)) =
        c /f ((t +f h) -f T) +f (-f(c /f (t -f T)))
      rw [neg_add]
      calc (c /f ((t +f h) -f T) +f d) +f ((-f(c /f (t -f T))) +f (-fd))
          = c /f ((t +f h) -f T) +f (d +f ((-fd) +f (-f(c /f (t -f T))))) := by
              rw [F.add_assoc, F.add_comm (-f(c /f (t -f T))) (-fd)]
        _ = c /f ((t +f h) -f T) +f ((d +f (-fd)) +f (-f(c /f (t -f T)))) := by
              rw [← F.add_assoc d (-fd)]
        _ = c /f ((t +f h) -f T) +f (-f(c /f (t -f T))) := by rw [add_right_neg, F.zero_add]
    rw [hcd, div_sub_div hthT_ne htmT_ne]
    -- Numerator: c*(t-T) - c*(t+h-T) = -c*h
    have hnum : c *f (t -f T) -f c *f ((t +f h) -f T) = (-fc) *f h := by
      rw [← mul_sub]
      have hs : (t -f T) -f ((t +f h) -f T) = -fh := by
        show (t +f (-fT)) +f (-f((t +f h) +f (-fT))) = -fh
        rw [neg_add, neg_add, neg_neg]
        calc (t +f (-fT)) +f (((-ft) +f (-fh)) +f T)
            = (t +f (-fT)) +f (T +f ((-ft) +f (-fh))) := by rw [F.add_comm ((-ft) +f (-fh)) T]
          _ = t +f (((-fT) +f T) +f ((-ft) +f (-fh))) := by rw [F.add_assoc, ← F.add_assoc (-fT) T]
          _ = t +f ((-ft) +f (-fh)) := by rw [F.add_left_neg, F.zero_add]
          _ = (t +f (-ft)) +f (-fh) := (F.add_assoc t (-ft) (-fh)).symm
          _ = -fh := by rw [add_right_neg, F.zero_add]
      rw [hs, mul_neg, neg_mul]
    rw [hnum]
    -- Divide by h: (((-c)*h) / ((t+h-T)*(t-T))) / h = (-c) / ((t+h-T)*(t-T))
    have hdivh : (((-fc) *f h) /f (((t +f h) -f T) *f (t -f T))) /f h =
        (-fc) /f (((t +f h) -f T) *f (t -f T)) := by
      show (((-fc) *f h) *f finv (((t +f h) -f T) *f (t -f T))) *f finv h =
        (-fc) *f finv (((t +f h) -f T) *f (t -f T))
      calc (((-fc) *f h) *f finv (((t +f h) -f T) *f (t -f T))) *f finv h
          = ((-fc) *f (h *f finv h)) *f finv (((t +f h) -f T) *f (t -f T)) := by
              rw [F.mul_assoc (-fc) h, F.mul_assoc (-fc), F.mul_assoc h,
                  F.mul_comm (finv (((t +f h) -f T) *f (t -f T))) (finv h),
                  ← F.mul_assoc h (finv h), ← F.mul_assoc (-fc)]
        _ = (-fc) *f finv (((t +f h) -f T) *f (t -f T)) := by
              rw [F.mul_inv_cancel h hh, mul_one]
    rw [hdivh]
    -- Subtract -c/(t-T)^2 = add c/(t-T)^2
    show ((-fc) /f (((t +f h) -f T) *f (t -f T))) +f (-f(-f(c /f fsq (t -f T)))) =
      (-f(c *f h)) /f (fsq (T -f t) *f (T -f (t +f h)))
    rw [neg_neg]
    -- Rewrite (t-T)^2 = (T-t)^2 and ((t+h)-T)*(t-T) = (T-(t+h))*(T-t)
    have hsq_eq : fsq (t -f T) = fsq (T -f t) := by
      unfold fsq
      rw [← neg_sub (T) (t), neg_mul_neg]
    have hprod_eq : ((t +f h) -f T) *f (t -f T) = (T -f (t +f h)) *f (T -f t) := by
      rw [← neg_sub T (t +f h), ← neg_sub T t, neg_mul_neg]
    rw [hsq_eq, hprod_eq]
    have hTt_ne : T -f t ≠ fzero := ne_of_gt hTt
    have hTth_ne : T -f (t +f h) ≠ fzero := ne_of_gt hTth_pos
    have hp_ne : (T -f (t +f h)) *f (T -f t) ≠ fzero := mul_ne_zero hTth_ne hTt_ne
    have hsq_ne : fsq (T -f t) ≠ fzero := mul_ne_zero hTt_ne hTt_ne
    -- Common denominator: (T-t)^2 * (T-(t+h))
    have h1 : (-fc) /f ((T -f (t +f h)) *f (T -f t)) =
        ((-fc) *f (T -f t)) /f (fsq (T -f t) *f (T -f (t +f h))) := by
      show (-fc) *f finv ((T -f (t +f h)) *f (T -f t)) =
        ((-fc) *f (T -f t)) *f finv (fsq (T -f t) *f (T -f (t +f h)))
      unfold fsq
      rw [inv_mul_rev hTth_ne hTt_ne, inv_mul_rev (mul_ne_zero hTt_ne hTt_ne) hTth_ne,
          inv_mul_rev hTt_ne hTt_ne]
      calc (-fc) *f (finv (T -f t) *f finv (T -f (t +f h)))
          = ((-fc) *f ((T -f t) *f finv (T -f t))) *f (finv (T -f t) *f finv (T -f (t +f h))) := by
              rw [F.mul_inv_cancel (T -f t) hTt_ne, mul_one]
        _ = ((-fc) *f (T -f t)) *f (finv (T -f t) *f (finv (T -f t) *f finv (T -f (t +f h)))) := by
              rw [← F.mul_assoc (-fc) (T -f t), F.mul_assoc ((-fc) *f (T -f t))]
        _ = ((-fc) *f (T -f t)) *f (finv (T -f (t +f h)) *f (finv (T -f t) *f finv (T -f t))) := by
              rw [F.mul_comm (finv (T -f (t +f h))), F.mul_assoc (finv (T -f t))]
    have h2 : c /f fsq (T -f t) =
        (c *f (T -f (t +f h))) /f (fsq (T -f t) *f (T -f (t +f h))) := by
      show c *f finv (fsq (T -f t)) =
        (c *f (T -f (t +f h))) *f finv (fsq (T -f t) *f (T -f (t +f h)))
      rw [inv_mul_rev hsq_ne hTth_ne]
      calc c *f finv (fsq (T -f t))
          = (c *f ((T -f (t +f h)) *f finv (T -f (t +f h)))) *f finv (fsq (T -f t)) := by
              rw [F.mul_inv_cancel _ hTth_ne, mul_one]
        _ = (c *f (T -f (t +f h))) *f (finv (T -f (t +f h)) *f finv (fsq (T -f t))) := by
              rw [← F.mul_assoc c (T -f (t +f h)), F.mul_assoc (c *f (T -f (t +f h)))]
    rw [h1, h2, div_add_same]
    -- Numerator: (-c)*(T-t) + c*(T-(t+h)) = -(c*h)
    have hnum2 : (-fc) *f (T -f t) +f c *f (T -f (t +f h)) = -f(c *f h) := by
      rw [neg_mul, F.add_comm]
      show c *f (T -f (t +f h)) -f c *f (T -f t) = -f(c *f h)
      rw [← mul_sub]
      have hs2 : (T -f (t +f h)) -f (T -f t) = -fh := by
        show (T +f (-f(t +f h))) +f (-f(T +f (-ft))) = -fh
        rw [neg_add, neg_add, neg_neg]
        calc (T +f ((-ft) +f (-fh))) +f ((-fT) +f t)
            = (T +f (-fT)) +f (((-ft) +f (-fh)) +f t) := by
                rw [F.add_assoc T, ← F.add_assoc ((-ft) +f (-fh)), F.add_comm ((-ft) +f (-fh)) (-fT),
                    F.add_assoc (-fT), ← F.add_assoc T (-fT)]
          _ = ((-ft) +f t) +f (-fh) := by
                rw [add_right_neg, F.zero_add, F.add_assoc (-ft), F.add_comm (-fh) t, ← F.add_assoc (-ft) t]
          _ = -fh := by rw [F.add_left_neg, F.zero_add]
      rw [hs2, mul_neg]
    rw [hnum2]
  rw [herr]
  -- Bound |-(c*h) / ((T-t)^2 * (T-(t+h)))| < ε
  have hch := mul_bound_lt hBc1 hBc2 h1 h2 hBpos hδpos
  have hDpos : fzero <f fsq (T -f t) *f ((T -f t) /f ftwo) := F.mul_pos _ _ hTt_sq hTt2
  have hDlt : fsq (T -f t) *f ((T -f t) /f ftwo) <f fsq (T -f t) *f (T -f (t +f h)) :=
    mul_lt_mul_of_pos_left hTth_gt hTt_sq
  have hinv := inv_bound_lt hDpos hDlt
  have hBδ_le : B *f δ ≤f ε *f (fsq (T -f t) *f ((T -f t) /f ftwo)) := by
    have hmul := mul_le_mul_of_pos_left hδ2 hBpos
    have hrhs : B *f ((ε *f (fsq (T -f t) *f (T -f t))) /f (ftwo *f B)) =
        ε *f (fsq (T -f t) *f ((T -f t) /f ftwo)) := by
      show B *f ((ε *f (fsq (T -f t) *f (T -f t))) *f finv (ftwo *f B)) =
        ε *f (fsq (T -f t) *f ((T -f t) *f finv ftwo))
      rw [inv_mul_rev two_ne_zero (ne_of_gt hBpos)]
      calc B *f ((ε *f (fsq (T -f t) *f (T -f t))) *f (finv B *f finv ftwo))
          = (B *f finv B) *f ((ε *f (fsq (T -f t) *f (T -f t))) *f finv ftwo) := by
              rw [← F.mul_assoc B, F.mul_comm B (ε *f (fsq (T -f t) *f (T -f t))),
                  F.mul_assoc (ε *f (fsq (T -f t) *f (T -f t))) B,
                  ← F.mul_assoc B (finv B) (finv ftwo),
                  F.mul_comm (ε *f (fsq (T -f t) *f (T -f t))) ((B *f finv B) *f finv ftwo),
                  F.mul_assoc (B *f finv B) (finv ftwo),
                  F.mul_comm (finv ftwo)]
        _ = (ε *f (fsq (T -f t) *f (T -f t))) *f finv ftwo := by
              rw [F.mul_inv_cancel B (ne_of_gt hBpos), F.one_mul]
        _ = ε *f (fsq (T -f t) *f ((T -f t) *f finv ftwo)) := by
              rw [F.mul_assoc ε, F.mul_assoc (fsq (T -f t))]
    rw [hrhs] at hmul
    exact hmul
  have hden_pos : fzero <f fsq (T -f t) *f (T -f (t +f h)) := F.lt_trans _ _ _ hDpos hDlt
  have hBδ_lt_εden : B *f δ <f ε *f (fsq (T -f t) *f (T -f (t +f h))) :=
    lt_of_le_of_lt hBδ_le (mul_lt_mul_of_pos_left hDlt hε)
  have h1' : -f(ε *f (fsq (T -f t) *f (T -f (t +f h)))) <f -f(c *f h) := by
    have := neg_lt_neg (F.lt_trans _ _ _ hch.2 hBδ_lt_εden)
    exact this
  have h2' : -f(c *f h) <f ε *f (fsq (T -f t) *f (T -f (t +f h))) := by
    have hneg_lt : -f(c *f h) <f B *f δ := by
      have := neg_lt_neg hch.1; rw [neg_neg] at this; exact this
    exact F.lt_trans _ _ _ hneg_lt hBδ_lt_εden
  constructor
  · have hdiv := div_lt_div_of_pos_right h1' hden_pos
    rw [neg_div, div_mul_cancel (ne_of_gt hden_pos)] at hdiv
    exact hdiv
  · exact div_lt_of_lt_mul hden_pos h2'

/-- Sum rule for ε-δ derivatives. -/
theorem hasDerivAt_add {f g : R → R} {f' g' x : R}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun y => f y +f g y) (f' +f g') x := by
  intro ε hε
  have hε2 : fzero <f ε /f ftwo := div_pos hε zero_lt_two
  obtain ⟨δ1, hδ1pos, hδ1⟩ := hf (ε /f ftwo) hε2
  obtain ⟨δ2, hδ2pos, hδ2⟩ := hg (ε /f ftwo) hε2
  obtain ⟨δ, hδpos, hδle1, hδle2⟩ := exists_pos_le_both hδ1pos hδ2pos
  refine ⟨δ, hδpos, fun h hh h1 h2 => ?_⟩
  have h1_1 : -fδ1 <f h := lt_of_le_of_lt (by
    rcases (F.le_iff_lt_or_eq δ δ1).mp hδle1 with hlt | rfl
    · exact le_of_lt (neg_lt_neg hlt)
    · exact le_refl _) h1
  have h2_1 : h <f δ1 := lt_of_lt_of_le h2 hδle1
  have h1_2 : -fδ2 <f h := lt_of_le_of_lt (by
    rcases (F.le_iff_lt_or_eq δ δ2).mp hδle2 with hlt | rfl
    · exact le_of_lt (neg_lt_neg hlt)
    · exact le_refl _) h1
  have h2_2 : h <f δ2 := lt_of_lt_of_le h2 hδle2
  have hf' := hδ1 h hh h1_1 h2_1
  have hg' := hδ2 h hh h1_2 h2_2
  have hsplit : (((f (x +f h) +f g (x +f h)) -f (f x +f g x)) /f h) -f (f' +f g') =
      (((f (x +f h) -f f x) /f h) -f f') +f (((g (x +f h) -f g x) /f h) -f g') := by
    have hnum : (f (x +f h) +f g (x +f h)) -f (f x +f g x) =
        (f (x +f h) -f f x) +f (g (x +f h) -f g x) := by
      show (f (x +f h) +f g (x +f h)) +f (-f(f x +f g x)) =
        (f (x +f h) +f (-f(f x))) +f (g (x +f h) +f (-f(g x)))
      rw [neg_add]
      calc (f (x +f h) +f g (x +f h)) +f ((-f(f x)) +f (-f(g x)))
          = f (x +f h) +f (g (x +f h) +f ((-f(f x)) +f (-f(g x)))) := F.add_assoc _ _ _
        _ = f (x +f h) +f (((-f(f x)) +f g (x +f h)) +f (-f(g x))) := by
              rw [← F.add_assoc (g (x +f h)), F.add_comm (g (x +f h)) (-f(f x))]
        _ = f (x +f h) +f ((-f(f x)) +f (g (x +f h) +f (-f(g x)))) := by
              rw [F.add_assoc (-f(f x))]
        _ = (f (x +f h) +f (-f(f x))) +f (g (x +f h) +f (-f(g x))) := (F.add_assoc _ _ _).symm
    rw [hnum, ← div_add_same]
    show (((f (x +f h) -f f x) /f h) +f ((g (x +f h) -f g x) /f h)) +f (-f(f' +f g')) =
      (((f (x +f h) -f f x) /f h) +f (-ff')) +f (((g (x +f h) -f g x) /f h) +f (-fg'))
    rw [neg_add]
    calc (((f (x +f h) -f f x) /f h) +f ((g (x +f h) -f g x) /f h)) +f ((-ff') +f (-fg'))
        = ((f (x +f h) -f f x) /f h) +f (((g (x +f h) -f g x) /f h) +f ((-ff') +f (-fg'))) := F.add_assoc _ _ _
      _ = ((f (x +f h) -f f x) /f h) +f (((-ff') +f ((g (x +f h) -f g x) /f h)) +f (-fg')) := by
            rw [← F.add_assoc ((g (x +f h) -f g x) /f h), F.add_comm ((g (x +f h) -f g x) /f h) (-ff')]
      _ = ((f (x +f h) -f f x) /f h) +f ((-ff') +f (((g (x +f h) -f g x) /f h) +f (-fg'))) := by
            rw [F.add_assoc (-ff')]
      _ = (((f (x +f h) -f f x) /f h) +f (-ff')) +f (((g (x +f h) -f g x) /f h) +f (-fg')) := (F.add_assoc _ _ _).symm
  have hhalf : ε /f ftwo +f ε /f ftwo = ε := by
    rw [div_add_same]
    have h2 : ε +f ε = ε *f ftwo := by unfold ftwo; rw [F.left_distrib, mul_one]
    rw [h2, div_mul_cancel two_ne_zero]
  rw [hsplit]
  constructor
  · have := add_lt_add hf'.1 hg'.1
    rw [← neg_add, hhalf] at this
    exact this
  · have := add_lt_add hf'.2 hg'.2
    rw [hhalf] at this
    exact this

/-- Constant scalar multiple rule for ε-δ derivatives. -/
theorem hasDerivAt_const_mul (c : R) {f : R → R} {f' x : R}
    (hf : HasDerivAt f f' x) :
    HasDerivAt (fun y => c *f f y) (c *f f') x := by
  intro ε hε
  obtain ⟨B, hBpos, hBc1, hBc2⟩ := exists_pos_bound c
  obtain ⟨δ, hδpos, hδ⟩ := hf (ε /f B) (div_pos hε hBpos)
  refine ⟨δ, hδpos, fun h hh h1 h2 => ?_⟩
  have hfe := hδ h hh h1 h2
  have hfac : (((c *f f (x +f h)) -f (c *f f x)) /f h) -f (c *f f') =
      c *f (((f (x +f h) -f f x) /f h) -f f') := by
    rw [← mul_sub]
    show ((c *f (f (x +f h) -f f x)) *f finv h) -f (c *f f') =
      c *f (((f (x +f h) -f f x) *f finv h) -f f')
    rw [F.mul_assoc c, mul_sub]
  rw [hfac]
  have hmb := mul_bound_lt hBc1 hBc2 hfe.1 hfe.2 hBpos (div_pos hε hBpos)
  have hBcancel : B *f (ε /f B) = ε := by
    rw [F.mul_comm, mul_div_cancel (ne_of_gt hBpos)]
  rw [hBcancel] at hmb
  exact hmb

/-- Derivative of `y ↦ (y - y0)^2` at `x` is `2 * (x - y0)`. -/
theorem hasDerivAt_sq_shift (y0 x : R) :
    HasDerivAt (fun y => fsq (y -f y0)) (ftwo *f (x -f y0)) x := by
  intro ε hε
  refine ⟨ε, hε, fun h hh h1 h2 => ?_⟩
  have herr : ((fsq ((x +f h) -f y0) -f fsq (x -f y0)) /f h) -f (ftwo *f (x -f y0)) = h := by
    have hshift : (x +f h) -f y0 = (x -f y0) +f h := by
      show (x +f h) +f (-fy0) = (x +f (-fy0)) +f h
      rw [F.add_assoc, F.add_comm h (-fy0), ← F.add_assoc]
    rw [hshift]
    have hexp : ∀ z : R, fsq (z +f h) -f fsq z = (ftwo *f z +f h) *f h := by
      intro z
      unfold fsq ftwo
      rw [F.left_distrib, right_distrib, right_distrib, right_distrib, right_distrib,
          F.one_mul, F.mul_comm h z]
      have hcancel : ((z *f z +f z *f h) +f (z *f h +f h *f h)) -f (z *f z) =
          (z *f h +f z *f h) +f h *f h := by
        show ((z *f z +f z *f h) +f (z *f h +f h *f h)) +f (-f(z *f z)) =
          (z *f h +f z *f h) +f h *f h
        rw [F.add_assoc (z *f z), F.add_comm (z *f z), F.add_assoc, add_right_neg, add_zero, ← F.add_assoc]
      rw [hcancel, right_distrib]
    rw [hexp (x -f y0), div_mul_cancel hh, F.add_comm, add_sub_cancel]
  rw [herr]
  exact ⟨h1, h2⟩

/-- Derivative of `y ↦ (y - y0)^3` at `x` is `3 * (x - y0)^2`. -/
theorem hasDerivAt_cube_shift (y0 x : R) :
    HasDerivAt (fun y => fcube (y -f y0)) (fthree *f fsq (x -f y0)) x := by
  intro ε hε
  obtain ⟨B, hBpos, hB1, hB2⟩ := exists_pos_bound (fthree *f (x -f y0))
  have hB1pos : fzero <f B +f fone := add_pos hBpos zero_lt_one
  obtain ⟨δ, hδpos, hδle1, hδle2⟩ := exists_pos_le_both zero_lt_one (div_pos hε hB1pos)
  refine ⟨δ, hδpos, fun h hh h1 h2 => ?_⟩
  have herr : ((fcube ((x +f h) -f y0) -f fcube (x -f y0)) /f h) -f (fthree *f fsq (x -f y0)) =
      (fthree *f (x -f y0) +f h) *f h := by
    have hshift : (x +f h) -f y0 = (x -f y0) +f h := by
      show (x +f h) +f (-fy0) = (x +f (-fy0)) +f h
      rw [F.add_assoc, F.add_comm h (-fy0), ← F.add_assoc]
    rw [hshift]
    have hexp : ∀ z : R, fcube (z +f h) -f fcube z = (fthree *f fsq z +f (fthree *f z +f h) *f h) *f h := by
      intro z
      have hsq_zh : (z +f h) *f (z +f h) = z *f z +f (ftwo *f (z *f h) +f h *f h) := by
        rw [F.left_distrib, right_distrib, right_distrib, F.mul_comm h z, F.add_assoc (z *f z)]
        have h2zh : z *f h +f z *f h = ftwo *f (z *f h) := by
          unfold ftwo; rw [right_distrib, F.one_mul]
        rw [← F.add_assoc (z *f h) (z *f h), h2zh]
      have hcube_zh : fcube (z +f h) =
          fcube z +f (fthree *f (z *f z) +f (fthree *f z +f h) *f h) *f h := by
        unfold fcube
        rw [hsq_zh, F.left_distrib, right_distrib, right_distrib, right_distrib,
            right_distrib, right_distrib, right_distrib]
        have h3a : z *f z *f h +f ftwo *f (z *f h) *f z = fthree *f (z *f z) *f h := by
          unfold fthree ftwo
          rw [right_distrib, right_distrib, F.one_mul, right_distrib, right_distrib, F.one_mul,
              right_distrib, F.one_mul]
          have hzhz : z *f h *f z = z *f z *f h := by
            rw [F.mul_comm (z *f h) z, ← F.mul_assoc]
          rw [hzhz, ← F.add_assoc, right_distrib]
        have h3b : h *f h *f z +f ftwo *f (z *f h) *f h = fthree *f z *f h *f h := by
          unfold fthree ftwo
          rw [right_distrib, right_distrib, F.one_mul, right_distrib, right_distrib, F.one_mul,
              right_distrib, right_distrib, right_distrib, F.one_mul]
          have hhhz : h *f h *f z = z *f h *f h := by
            rw [F.mul_comm (h *f h) z, F.mul_assoc]
          rw [hhhz, ← F.add_assoc, right_distrib]
        calc z *f z *f z +f (ftwo *f (z *f h) *f z +f h *f h *f z) +f
              (z *f z *f h +f (ftwo *f (z *f h) *f h +f h *f h *f h))
            = z *f z *f z +f
              ((z *f z *f h +f ftwo *f (z *f h) *f z) +f
               ((h *f h *f z +f ftwo *f (z *f h) *f h) +f h *f h *f h)) := by
              rw [F.add_assoc (z *f z *f z)]
              congr 1
              let t1 := ftwo *f (z *f h) *f z
              let t2 := h *f h *f z
              let t3 := z *f z *f h
              let t4 := ftwo *f (z *f h) *f h
              let t5 := h *f h *f h
              show (t1 +f t2) +f (t3 +f (t4 +f t5)) = (t3 +f t1) +f ((t2 +f t4) +f t5)
              calc (t1 +f t2) +f (t3 +f (t4 +f t5))
                  = t1 +f (t2 +f (t3 +f (t4 +f t5))) := F.add_assoc _ _ _
                _ = t1 +f (t3 +f (t2 +f (t4 +f t5))) := by
                      rw [← F.add_assoc t2 t3, F.add_comm t2 t3, F.add_assoc t3 t2]
                _ = (t1 +f t3) +f (t2 +f (t4 +f t5)) := (F.add_assoc _ _ _).symm
                _ = (t3 +f t1) +f ((t2 +f t4) +f t5) := by
                      rw [F.add_comm t1 t3, ← F.add_assoc t2 t4 t5]
          _ = z *f z *f z +f (fthree *f (z *f z) *f h +f (fthree *f z *f h *f h +f h *f h *f h)) := by
              rw [h3a, h3b]
          _ = z *f z *f z +f (fthree *f (z *f z) *f h +f (fthree *f z *f h +f h *f h) *f h) := by
              rw [right_distrib]
      rw [hcube_zh, F.add_comm (fcube z), add_sub_cancel]
      rfl
    rw [hexp (x -f y0), div_mul_cancel hh, F.add_comm, add_sub_cancel]
  rw [herr]
  have h1_one : -ffone <f h := lt_of_le_of_lt (by
    rcases (F.le_iff_lt_or_eq δ fone).mp hδle1 with hlt | rfl
    · exact le_of_lt (neg_lt_neg hlt)
    · exact le_refl _) h1
  have h2_one : h <f fone := lt_of_lt_of_le h2 hδle1
  have hsum1 : -f(B +f fone) <f fthree *f (x -f y0) +f h := by
    rw [neg_add]; exact add_lt_add hB1 h1_one
  have hsum2 : fthree *f (x -f y0) +f h <f B +f fone := add_lt_add hB2 h2_one
  have hmb := mul_bound_lt hsum1 hsum2 h1 h2 hB1pos hδpos
  have hprod_le : (B +f fone) *f δ ≤f ε := by
    have hmul := mul_le_mul_of_pos_left hδle2 hB1pos
    rw [F.mul_comm (B +f fone) (ε /f (B +f fone)), mul_div_cancel (ne_of_gt hB1pos)] at hmul
    exact hmul
  constructor
  · exact lt_of_le_of_lt (by
      rcases (F.le_iff_lt_or_eq ((B +f fone) *f δ) ε).mp hprod_le with hlt | rfl
      · exact le_of_lt (neg_lt_neg hlt)
      · exact le_refl _) hmb.1
  · exact lt_of_lt_of_le hmb.2 hprod_le

/-- Exact Fundamental Theorem of Calculus integral on `[a, b]`:
    `I` is the exact integral of `f` on `[a, b]` witnessed by a differentiable antiderivative `F`. -/
def HasExactIntegralOn (a b : R) (f : R → R) (I : R) : Prop :=
  ∃ F : R → R, (∀ x : R, a ≤f x → x ≤f b → HasDerivAt F (f x) x) ∧ F b -f F a = I

/-! ## Section 3: Exact Formalization of the KdV IBVP (4.1) and Boundary Conditions (1.2) -/

/-- General linear boundary operator coefficients `a_{ij}, b_{ij}` (`i ∈ {1,2,3}, j ∈ {0,1,2}`)
    matching eq. (1.2) of Capistrano-Filho, Sun, and Zhang (2019 / arXiv:1810.02698):
    `B_i u(t) = ∑_{j=0}^2 (a_{ij} ∂_x^j u(0,t) + b_{ij} ∂_x^j u(L,t))`. -/
structure BoundaryCoeffs (R : Type) where
  a10 : R
  a11 : R
  a12 : R
  b10 : R
  b11 : R
  b12 : R
  a20 : R
  a21 : R
  a22 : R
  b20 : R
  b21 : R
  b22 : R
  a30 : R
  a31 : R
  a32 : R
  b30 : R
  b31 : R
  b32 : R

/-- Hypothesis (A1): `a12 = a11 = 0, a10 ≠ 0, b12 = b11 = b10 = 0`. -/
def SatisfiesA1 (bc : BoundaryCoeffs R) : Prop :=
  bc.a12 = fzero ∧ bc.a11 = fzero ∧ bc.a10 ≠ fzero ∧
  bc.b12 = fzero ∧ bc.b11 = fzero ∧ bc.b10 = fzero

/-- Hypothesis (A2): `a12 ≠ 0, b12 = 0`. -/
def SatisfiesA2 (bc : BoundaryCoeffs R) : Prop :=
  bc.a12 ≠ fzero ∧ bc.b12 = fzero

/-- Hypothesis (B1): `b22 = b21 = 0, b20 ≠ 0, a22 = a21 = a20 = 0`. -/
def SatisfiesB1 (bc : BoundaryCoeffs R) : Prop :=
  bc.b22 = fzero ∧ bc.b21 = fzero ∧ bc.b20 ≠ fzero ∧
  bc.a22 = fzero ∧ bc.a21 = fzero ∧ bc.a20 = fzero

/-- Hypothesis (B2): `b22 ≠ 0, a22 = 0`. -/
def SatisfiesB2 (bc : BoundaryCoeffs R) : Prop :=
  bc.b22 ≠ fzero ∧ bc.a22 = fzero

/-- Hypothesis (C): `b32 = 0, b31 ≠ 0, a32 = a31 = 0`. -/
def SatisfiesC (bc : BoundaryCoeffs R) : Prop :=
  bc.b32 = fzero ∧ bc.b31 ≠ fzero ∧ bc.a32 = fzero ∧ bc.a31 = fzero

/-- Class `B_4` of Theorem H (iv) in arXiv:1810.02698: `(A2), (B2), and (C)`. -/
def IsClassB4 (bc : BoundaryCoeffs R) : Prop :=
  SatisfiesA2 bc ∧ SatisfiesB2 bc ∧ SatisfiesC bc

/-- Class `B_2` of Theorem H (ii) in arXiv:1810.02698: `(A1), (B2), and (C)`. -/
def IsClassB2 (bc : BoundaryCoeffs R) : Prop :=
  SatisfiesA1 bc ∧ SatisfiesB2 bc ∧ SatisfiesC bc

/-- Class `B_3` of Theorem H (iii) in arXiv:1810.02698: `(A2), (B1), and (C)`. -/
def IsClassB3 (bc : BoundaryCoeffs R) : Prop :=
  SatisfiesA2 bc ∧ SatisfiesB1 bc ∧ SatisfiesC bc

/-- Evaluation of the three linear boundary operators `(B_1 u, B_2 u, B_3 u)` at time `t`. -/
def evalB1 (bc : BoundaryCoeffs R) (L : R) (u ux uxx : R → R → R) (t : R) : R :=
  (bc.a10 *f u fzero t +f bc.b10 *f u L t) +f
  (bc.a11 *f ux fzero t +f bc.b11 *f ux L t) +f
  (bc.a12 *f uxx fzero t +f bc.b12 *f uxx L t)

def evalB2 (bc : BoundaryCoeffs R) (L : R) (u ux uxx : R → R → R) (t : R) : R :=
  (bc.a20 *f u fzero t +f bc.b20 *f u L t) +f
  (bc.a21 *f ux fzero t +f bc.b21 *f ux L t) +f
  (bc.a22 *f uxx fzero t +f bc.b22 *f uxx L t)

def evalB3 (bc : BoundaryCoeffs R) (L : R) (u ux uxx : R → R → R) (t : R) : R :=
  (bc.a30 *f u fzero t +f bc.b30 *f u L t) +f
  (bc.a31 *f ux fzero t +f bc.b31 *f ux L t) +f
  (bc.a32 *f uxx fzero t +f bc.b32 *f uxx L t)

/-- A classical solution of the KdV PDE `u_t + u_x + u_{xxx} + u * u_x = 0` on `[0, L] × [0, T)`,
    with all partial derivatives verified via exact ε-δ limits. -/
def IsClassicalKdVSolution (L T : R) (u ut ux uxx uxxx : R → R → R) : Prop :=
  ∀ x t : R, fzero ≤f x → x ≤f L → fzero ≤f t → t <f T →
    HasDerivAt (fun s => u x s) (ut x t) t ∧
    HasDerivAt (fun y => u y t) (ux x t) x ∧
    HasDerivAt (fun y => ux y t) (uxx x t) x ∧
    HasDerivAt (fun y => uxx y t) (uxxx x t) x ∧
    ut x t +f ux x t +f uxxx x t +f u x t *f ux x t = fzero

/-! ## Section 4: Explicit Finite-Time Blow-Up Solution for Homogeneous `B_4` IBVP (4.1) -/

/-- Explicit affine blow-up family `u(x, t) = (x - a) / (t - T) - 1`. -/
def blowupU (a T : R) (x t : R) : R := (x -f a) /f (t -f T) -f fone
def blowupUt (a T : R) (x t : R) : R := -f((x -f a) /f fsq (t -f T))
def blowupUx (T : R) (_x t : R) : R := fone /f (t -f T)
def blowupUxx (_x _t : R) : R := fzero
def blowupUxxx (_x _t : R) : R := fzero

/-- The PDE `u_t + u_x + u_{xxx} + u * u_x = 0` holds classically on `[0, L] × [0, T)`. -/
theorem kdv_pde_exact (a L T : R) :
    IsClassicalKdVSolution L T (blowupU a T) (blowupUt a T) (blowupUx T) blowupUxx blowupUxxx := by
  intro x t _hx0 _hxL _ht0 htT
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- ∂_t u = -(x - a) / (t - T)^2
    exact hasDerivAt_inv_shift (x -f a) (-ffone) T t htT
  · -- ∂_x u = 1 / (t - T)
    have hfun : (fun y => blowupU a T y t) =
        (fun y => (fone /f (t -f T)) *f y +f ((-fa) /f (t -f T) -f fone)) := by
      funext y
      unfold blowupU
      show (y +f (-fa)) *f finv (t -f T) +f (-ffone) =
        (fone *f finv (t -f T)) *f y +f ((-fa) *f finv (t -f T) +f (-ffone))
      rw [right_distrib, F.one_mul, F.mul_comm (finv (t -f T)) y, F.add_assoc]
    rw [hfun]
    exact hasDerivAt_affine (fone /f (t -f T)) ((-fa) /f (t -f T) -f fone) x
  · -- ∂_{xx} u = 0
    exact hasDerivAt_const (fone /f (t -f T)) x
  · -- ∂_{xxx} u = 0
    exact hasDerivAt_const fzero x
  · -- Exact PDE identity: u_t + u_x + u_{xxx} + u * u_x = 0
    unfold blowupU blowupUt blowupUx blowupUxxx fsq
    have htmT_ne : t -f T ≠ fzero := ne_of_lt (by
      have := neg_neg_of_pos (sub_pos_iff.mpr htT); rw [neg_sub] at this; exact this)
    rw [add_zero]
    -- u * u_x = ((x-a)/(t-T) - 1) * (1/(t-T)) = (x-a)/(t-T)^2 - 1/(t-T)
    have hprod : ((x -f a) /f (t -f T) -f fone) *f (fone /f (t -f T)) =
        (x -f a) /f ((t -f T) *f (t -f T)) -f (fone /f (t -f T)) := by
      rw [sub_mul, F.one_mul, div_mul_div htmT_ne htmT_ne, mul_one]
    rw [hprod]
    -- (-A + B) + (A - B) = 0
    let A := (x -f a) /f ((t -f T) *f (t -f T))
    let B := fone /f (t -f T)
    show ((-fA) +f B) +f (A +f (-fB)) = fzero
    calc ((-fA) +f B) +f (A +f (-fB))
        = (-fA) +f (B +f ((-fB) +f A)) := by rw [F.add_assoc, F.add_comm A (-fB)]
      _ = (-fA) +f ((B +f (-fB)) +f A) := by rw [← F.add_assoc B (-fB)]
      _ = (-fA) +f A := by rw [add_right_neg, F.zero_add]
      _ = fzero := F.add_left_neg A

/-- Homogeneous `B_4` boundary coefficients for domain length `L > 0`:
    `B_1 u = u_{xx}(0, t)`, `B_2 u = u_{xx}(L, t)`, `B_3 u = u_x(L, t) + (1/L) u(0, t) - (1/L) u(L, t)`. -/
def b4BlowupCoeffs (L : R) : BoundaryCoeffs R where
  a10 := fzero
  a11 := fzero
  a12 := fone
  b10 := fzero
  b11 := fzero
  b12 := fzero
  a20 := fzero
  a21 := fzero
  a22 := fzero
  b20 := fzero
  b21 := fzero
  b22 := fone
  a30 := fone /f L
  a31 := fzero
  a32 := fzero
  b30 := -f(fone /f L)
  b31 := fone
  b32 := fzero

/-- The boundary operator `b4BlowupCoeffs L` satisfies (A2), (B2), and (C) (class `B_4`). -/
theorem b4_hypotheses_satisfied (L : R) : IsClassB4 (b4BlowupCoeffs L) := by
  refine ⟨⟨F.zero_ne_one.symm, rfl⟩, ⟨F.zero_ne_one.symm, rfl⟩, ⟨rfl, F.zero_ne_one.symm, rfl, rfl⟩⟩

/-- Homogeneous boundary condition `B_4 u = (0, 0, 0)` holds identically for all `t < T`. -/
theorem b4_homogeneous_bc_satisfied (a L T : R) (hL : fzero <f L) (t : R) (_ht : t <f T) :
    evalB1 (b4BlowupCoeffs L) L (blowupU a T) (blowupUx T) blowupUxx t = fzero ∧
    evalB2 (b4BlowupCoeffs L) L (blowupU a T) (blowupUx T) blowupUxx t = fzero ∧
    evalB3 (b4BlowupCoeffs L) L (blowupU a T) (blowupUx T) blowupUxx t = fzero := by
  refine ⟨?_, ?_, ?_⟩
  · unfold evalB1 b4BlowupCoeffs blowupUxx
    simp only [zero_mul, mul_zero, F.zero_add]
  · unfold evalB2 b4BlowupCoeffs blowupUxx
    simp only [zero_mul, mul_zero, F.zero_add]
  · unfold evalB3 b4BlowupCoeffs blowupU blowupUx blowupUxx
    have hL_ne : L ≠ fzero := ne_of_gt hL
    simp only [zero_mul, mul_zero, F.zero_add, add_zero, F.one_mul]
    rw [neg_mul (finv L)]
    -- finv L * ((-a)*finv(t-T) + -1) + -(finv L * ((L + -a)*finv(t-T) + -1)) + finv(t-T) = 0
    have hsub : finv L *f ((-fa) *f finv (t +f (-fT)) +f (-ffone)) +f
        (-f(finv L *f ((L +f (-fa)) *f finv (t +f (-fT)) +f (-ffone)))) =
        finv L *f (((-fa) *f finv (t +f (-fT)) +f (-ffone)) +f
          (-f((L +f (-fa)) *f finv (t +f (-fT)) +f (-ffone)))) := by
      rw [← mul_neg, ← F.left_distrib]
    rw [hsub]
    have hinner : ((-fa) *f finv (t +f (-fT)) +f (-ffone)) +f
        (-f((L +f (-fa)) *f finv (t +f (-fT)) +f (-ffone))) =
        (-fL) *f finv (t +f (-fT)) := by
      rw [neg_add, neg_neg, right_distrib, neg_add, neg_mul, neg_mul, neg_neg]
      let u1 := -f(a *f finv (t +f (-fT)))
      let u2 := -f(L *f finv (t +f (-fT)))
      show (u1 +f (-ffone)) +f ((u2 +f (a *f finv (t +f (-fT)))) +f fone) = u2
      calc (u1 +f (-ffone)) +f ((u2 +f (a *f finv (t +f (-fT)))) +f fone)
          = u1 +f ((-ffone) +f (fone +f (u2 +f (a *f finv (t +f (-fT)))))) := by
              rw [F.add_assoc, F.add_comm (u2 +f (a *f finv (t +f (-fT)))) fone]
        _ = u1 +f (((-ffone) +f fone) +f (u2 +f (a *f finv (t +f (-fT))))) := by
              rw [← F.add_assoc (-ffone) fone]
        _ = u1 +f ((a *f finv (t +f (-fT))) +f u2) := by
              rw [F.add_left_neg, F.zero_add, F.add_comm u2]
        _ = (u1 +f (a *f finv (t +f (-fT)))) +f u2 := (F.add_assoc _ _ _).symm
        _ = u2 := by rw [F.add_left_neg, F.zero_add]
    rw [hinner, neg_mul, mul_neg, ← F.mul_assoc (finv L) L, inv_mul_cancel hL_ne, F.one_mul,
        F.add_left_neg]

/-- Exact `L^2(0,L)` squared norm of `u(x,t) = (x - L/2)/(t - T) - 1` is `L^3 / (12 (T - t)^2) + L`. -/
theorem l2_norm_sq_exact (L T t : R) (ht : t <f T) :
    HasExactIntegralOn fzero L
      (fun x => fsq (blowupU (L /f ftwo) T x t))
      (fcube L /f (ftwelve *f fsq (T -f t)) +f L) := by
  let y0 := L /f ftwo
  let m := fone /f (t -f T)
  have htmT_ne : t -f T ≠ fzero := ne_of_lt (by
    have := neg_neg_of_pos (sub_pos_iff.mpr ht); rw [neg_sub] at this; exact this)
  have hTt_ne : T -f t ≠ fzero := ne_of_gt (sub_pos_iff.mpr ht)
  -- Antiderivative: F(x) = (m^2 / 3) * (x - y0)^3 + (-m) * (x - y0)^2 + x
  refine ⟨fun x => ((fsq m /f fthree) *f fcube (x -f y0) +f (-fm) *f fsq (x -f y0)) +f x, ?_, ?_⟩
  · intro x _ _
    have hd1 : HasDerivAt (fun y => (fsq m /f fthree) *f fcube (y -f y0))
        ((fsq m /f fthree) *f (fthree *f fsq (x -f y0))) x :=
      hasDerivAt_const_mul (fsq m /f fthree) (hasDerivAt_cube_shift y0 x)
    have hd2 : HasDerivAt (fun y => (-fm) *f fsq (y -f y0))
        ((-fm) *f (ftwo *f (x -f y0))) x :=
      hasDerivAt_const_mul (-fm) (hasDerivAt_sq_shift y0 x)
    have hd3 : HasDerivAt (fun y : R => y) fone x := by
      have h : (fun y : R => y) = (fun y : R => fone *f y +f fzero) := by
        funext y; rw [F.one_mul, add_zero]
      rw [h]
      exact hasDerivAt_affine fone fzero x
    have hsum := hasDerivAt_add (hasDerivAt_add hd1 hd2) hd3
    have hval : ((fsq m /f fthree) *f (fthree *f fsq (x -f y0)) +f (-fm) *f (ftwo *f (x -f y0))) +f fone =
        fsq (blowupU y0 T x t) := by
      unfold blowupU fsq
      have h3c : (m *f m /f fthree) *f (fthree *f ((x -f y0) *f (x -f y0))) =
          (m *f (x -f y0)) *f (m *f (x -f y0)) := by
        rw [← F.mul_assoc (m *f m /f fthree) fthree, mul_div_cancel three_ne_zero]
        calc (m *f m) *f ((x -f y0) *f (x -f y0))
            = m *f (m *f ((x -f y0) *f (x -f y0))) := F.mul_assoc _ _ _
          _ = m *f (((x -f y0) *f m) *f (x -f y0)) := by
                rw [← F.mul_assoc m (x -f y0), F.mul_comm m (x -f y0)]
          _ = (m *f (x -f y0)) *f (m *f (x -f y0)) := by
                rw [F.mul_assoc (x -f y0) m, ← F.mul_assoc m (x -f y0)]
      have hu_eq : (x -f y0) /f (t -f T) = m *f (x -f y0) := by
        show (x -f y0) *f finv (t -f T) = (fone *f finv (t -f T)) *f (x -f y0)
        rw [F.one_mul, F.mul_comm]
      rw [h3c, hu_eq]
      let w := m *f (x -f y0)
      have h2w : (-fm) *f (ftwo *f (x -f y0)) = (-fw) +f (-fw) := by
        unfold ftwo
        rw [right_distrib, F.one_mul, F.left_distrib, neg_mul]
      rw [h2w]
      -- (w*w + (-w + -w)) + 1 = (w - 1) * (w - 1)
      show (w *f w +f ((-fw) +f (-fw))) +f fone = (w +f (-ffone)) *f (w +f (-ffone))
      rw [F.left_distrib, right_distrib, right_distrib, mul_neg, neg_mul, mul_one, F.one_mul,
          neg_mul_neg, F.one_mul]
      calc (w *f w +f ((-fw) +f (-fw))) +f fone
          = w *f w +f (((-fw) +f (-fw)) +f fone) := F.add_assoc _ _ _
        _ = (w *f w +f (-fw)) +f ((-fw) +f fone) := by
              rw [F.add_assoc (-fw) (-fw) fone, ← F.add_assoc (w *f w)]
    rw [hval] at hsum
    exact hsum
  · -- Evaluate F(L) - F(0) = L^3 / (12 * (T - t)^2) + L
    dsimp only
    have hLhalf : L +f (-fy0) = y0 := by
      have h2y : y0 +f y0 = L := by
        unfold y0
        rw [div_add_same]
        have : L +f L = L *f ftwo := by unfold ftwo; rw [F.left_distrib, mul_one]
        rw [this, div_mul_cancel two_ne_zero]
      rw [← h2y]; exact add_sub_cancel y0 y0
    have h0half : fzero +f (-fy0) = -fy0 := F.zero_add (-fy0)
    rw [hLhalf, h0half]
    have hsq_neg : fsq (-fy0) = fsq y0 := neg_mul_neg y0 y0
    have hcube_neg : fcube (-fy0) = -f(fcube y0) := by
      unfold fcube
      rw [neg_mul_neg, mul_neg]
    rw [hsq_neg, hcube_neg, mul_neg, add_zero]
    -- ((A + B) + L) - (-A + B) = (A + A) + L
    let A := (fsq m /f fthree) *f fcube y0
    let B := (-fm) *f fsq y0
    have hcancel : ((A +f B) +f L) +f (-f((-fA) +f B)) = (A +f A) +f L := by
      rw [neg_add, neg_neg]
      calc ((A +f B) +f L) +f (A +f (-fB))
          = (A +f B) +f (L +f ((-fB) +f A)) := by rw [F.add_assoc, F.add_comm A (-fB)]
        _ = (A +f B) +f (((-fB) +f A) +f L) := by rw [F.add_comm L ((-fB) +f A)]
        _ = ((A +f B) +f ((-fB) +f A)) +f L := (F.add_assoc _ _ _).symm
        _ = (A +f ((B +f (-fB)) +f A)) +f L := by rw [F.add_assoc A B, ← F.add_assoc B (-fB)]
        _ = (A +f A) +f L := by rw [add_right_neg, F.zero_add]
    change ((A +f B) +f L) +f (-f((-fA) +f B)) = fcube L *f finv ((ftwelve : R) *f fsq (T +f (-ft))) +f L
    rw [hcancel]
    congr 1
    -- Show A + A = L^3 / (12 * (T - t)^2)
    have hAA : A +f A = ftwo *f A := by unfold ftwo; rw [right_distrib, F.one_mul]
    rw [hAA]
    -- A = (m^2 / 3) * (L/2)^3, so 2 * A = 2 * (1/(T-t)^2 / 3) * (L^3 / 8) = L^3 / (12 * (T-t)^2)
    have hm_sq : fsq m = fone /f fsq (T -f t) := by
      unfold fsq m
      rw [div_mul_div htmT_ne htmT_ne, F.one_mul, ← neg_sub T t, neg_mul_neg]
    have hcube_y0 : fcube y0 = fcube L /f (ftwo *f (ftwo *f ftwo)) := by
      unfold fcube y0
      rw [div_mul_div two_ne_zero two_ne_zero, div_mul_div (mul_ne_zero two_ne_zero two_ne_zero) two_ne_zero,
          F.mul_assoc ftwo ftwo ftwo]
    have h12 : (ftwelve : R) = fthree *f (ftwo *f ftwo) := by
      unfold ftwelve fsix
      calc ftwo *f (ftwo *f fthree)
          = (ftwo *f ftwo) *f fthree := (F.mul_assoc _ _ _).symm
        _ = fthree *f (ftwo *f ftwo) := F.mul_comm _ _
    have hTt_sq_ne : fsq (T -f t) ≠ fzero := mul_ne_zero hTt_ne hTt_ne
    have h22_ne : (ftwo : R) *f ftwo ≠ fzero := mul_ne_zero two_ne_zero two_ne_zero
    show ftwo *f ((fsq m /f fthree) *f fcube y0) = fcube L /f (ftwelve *f fsq (T -f t))
    rw [hm_sq, hcube_y0, h12]
    show ftwo *f (((fone *f finv (fsq (T -f t))) *f finv fthree) *f
        (fcube L *f finv (ftwo *f (ftwo *f ftwo)))) =
        fcube L *f finv ((fthree *f (ftwo *f ftwo)) *f fsq (T -f t))
    rw [F.one_mul, inv_mul_rev two_ne_zero h22_ne,
        inv_mul_rev (mul_ne_zero three_ne_zero h22_ne) hTt_sq_ne,
        inv_mul_rev three_ne_zero h22_ne]
    calc ftwo *f ((finv (fsq (T -f t)) *f finv fthree) *f (fcube L *f (finv (ftwo *f ftwo) *f finv ftwo)))
        = (ftwo *f finv ftwo) *f
          (fcube L *f (finv (fsq (T -f t)) *f (finv (ftwo *f ftwo) *f finv fthree))) := by
            rw [F.mul_comm (finv (ftwo *f ftwo)) (finv ftwo),
                ← F.mul_assoc (fcube L) (finv ftwo),
                F.mul_comm (fcube L) (finv ftwo),
                F.mul_assoc (finv ftwo) (fcube L),
                ← F.mul_assoc (finv (fsq (T -f t)) *f finv fthree) (finv ftwo),
                F.mul_comm (finv (fsq (T -f t)) *f finv fthree) (finv ftwo),
                F.mul_assoc (finv ftwo),
                ← F.mul_assoc ftwo (finv ftwo)]
            congr 1
            calc (finv (fsq (T -f t)) *f finv fthree) *f (fcube L *f finv (ftwo *f ftwo))
                = fcube L *f ((finv (fsq (T -f t)) *f finv fthree) *f finv (ftwo *f ftwo)) := by
                    rw [F.mul_comm (fcube L), ← F.mul_assoc, F.mul_comm _ (fcube L)]
              _ = fcube L *f (finv (fsq (T -f t)) *f (finv (ftwo *f ftwo) *f finv fthree)) := by
                    rw [F.mul_assoc (finv (fsq (T -f t))), F.mul_comm (finv fthree)]
      _ = fcube L *f (finv (fsq (T -f t)) *f (finv (ftwo *f ftwo) *f finv fthree)) := by
            rw [F.mul_inv_cancel ftwo two_ne_zero, F.one_mul]

/-- Exact `H^1(0,L)` seminorm squared: `∫_0^L u_x(x,t)^2 dx = L / (T - t)^2`. -/
theorem h1_seminorm_sq_exact (L T t : R) (ht : t <f T) :
    HasExactIntegralOn fzero L
      (fun x => fsq (blowupUx T x t))
      (L /f fsq (T -f t)) := by
  have htmT_ne : t -f T ≠ fzero := ne_of_lt (by
    have := neg_neg_of_pos (sub_pos_iff.mpr ht); rw [neg_sub] at this; exact this)
  have hc : fsq (fone /f (t -f T)) = fone /f fsq (T -f t) := by
    unfold fsq
    rw [div_mul_div htmT_ne htmT_ne, F.one_mul, ← neg_sub T t, neg_mul_neg]
  refine ⟨fun x => (fone /f fsq (T -f t)) *f x, ?_, ?_⟩
  · intro x _ _
    have hfun : (fun y => (fone /f fsq (T -f t)) *f y) =
        (fun y => (fone /f fsq (T -f t)) *f y +f fzero) := by
      funext y; rw [add_zero]
    rw [hfun]
    unfold blowupUx
    rw [hc]
    exact hasDerivAt_affine (fone /f fsq (T -f t)) fzero x
  · dsimp only
    rw [mul_zero, neg_zero, add_zero, F.one_mul, F.mul_comm]

/-- Finite-time `L^2(0,L)` blow-up: `lim_{t → T^-} (L^3 / (12 (T - t)^2) + L) = +∞`. -/
theorem l2_norm_blowup (L T : R) (hL : fzero <f L) :
    ∀ M : R, ∃ δ : R, fzero <f δ ∧
      ∀ t : R, fzero ≤f t → t <f T → T -f t <f δ →
        M <f fcube L /f (ftwelve *f fsq (T -f t)) +f L := by
  intro M
  obtain ⟨B, hBpos, _hB1, hB2⟩ := exists_pos_bound M
  have hL3 : fzero <f fcube L := F.mul_pos _ _ (F.mul_pos L L hL hL) hL
  have hden : fzero <f ftwelve *f B := F.mul_pos ftwelve B zero_lt_twelve hBpos
  obtain ⟨δ, hδpos, hδle1, hδle2⟩ := exists_pos_le_both zero_lt_one (div_pos hL3 hden)
  refine ⟨δ, hδpos, fun t _ht0 htT hTt_lt => ?_⟩
  have hTt_pos : fzero <f T -f t := sub_pos_iff.mpr htT
  have hTt_lt_one : T -f t <f fone := lt_of_lt_of_le hTt_lt hδle1
  have hTt_sq_lt : fsq (T -f t) <f T -f t := by
    unfold fsq
    have h := mul_lt_mul_of_pos_left hTt_lt_one hTt_pos
    rw [mul_one] at h
    exact h
  have hTt_sq_lt_δ : fsq (T -f t) <f δ := F.lt_trans _ _ _ hTt_sq_lt hTt_lt
  have hTt_sq_lt_bound : fsq (T -f t) <f fcube L /f (ftwelve *f B) :=
    lt_of_lt_of_le hTt_sq_lt_δ hδle2
  have h12sq_pos : fzero <f ftwelve *f fsq (T -f t) :=
    F.mul_pos ftwelve (fsq (T -f t)) zero_lt_twelve (F.mul_pos _ _ hTt_pos hTt_pos)
  have hB_lt : B <f fcube L /f (ftwelve *f fsq (T -f t)) := by
    apply lt_div_of_mul_lt h12sq_pos
    have hmul := mul_lt_mul_of_pos_left hTt_sq_lt_bound hden
    rw [F.mul_comm (ftwelve *f B) (fcube L /f (ftwelve *f B)), mul_div_cancel (ne_of_gt hden)] at hmul
    have hrearr : B *f (ftwelve *f fsq (T -f t)) = (ftwelve *f B) *f fsq (T -f t) := by
      rw [← F.mul_assoc B ftwelve, F.mul_comm B ftwelve]
    rw [hrearr]
    exact hmul
  have hM_lt : M <f fcube L /f (ftwelve *f fsq (T -f t)) := F.lt_trans M B _ hB2 hB_lt
  have haddL : fcube L /f (ftwelve *f fsq (T -f t)) <f
      fcube L /f (ftwelve *f fsq (T -f t)) +f L := by
    have h := F.add_lt_add_left fzero L (fcube L /f (ftwelve *f fsq (T -f t))) hL
    rw [add_zero] at h
    exact h
  exact F.lt_trans _ _ _ hM_lt haddL

/-- Refutation of the global a priori `L^2(0,L)` bound eq. (4.2) in arXiv:1810.02698. -/
theorem no_global_l2_apriori_bound (L T : R) (hL : fzero <f L) (hT : fzero <f T) :
    ¬ ∃ C : R, ∀ t : R, fzero ≤f t → t <f T →
      fcube L /f (ftwelve *f fsq (T -f t)) +f L ≤f C := by
  rintro ⟨C, hC⟩
  obtain ⟨δ, hδpos, hδ⟩ := l2_norm_blowup L T hL C
  obtain ⟨η, hηpos, hηleT, hηleδ⟩ := exists_pos_le_both hT hδpos
  have hη2pos : fzero <f η /f ftwo := div_pos hηpos zero_lt_two
  have hη2ltη : η /f ftwo <f η := by
    apply div_lt_of_lt_mul zero_lt_two
    unfold ftwo
    rw [F.left_distrib, mul_one]
    have h := F.add_lt_add_left fzero η η hηpos
    rw [add_zero] at h
    exact h
  let t := T -f (η /f ftwo)
  have ht0 : fzero ≤f t := by
    apply le_of_lt
    apply sub_pos_iff.mpr
    exact lt_of_lt_of_le hη2ltη hηleT
  have htT : t <f T := by
    apply sub_pos_iff.mp
    have heq : T -f (T -f (η /f ftwo)) = η /f ftwo := by
      show T +f (-f(T +f (-f(η /f ftwo)))) = η /f ftwo
      rw [neg_add, neg_neg, ← F.add_assoc, add_right_neg, F.zero_add]
    rw [heq]
    exact hη2pos
  have hTt_lt : T -f t <f δ := by
    have heq : T -f (T -f (η /f ftwo)) = η /f ftwo := by
      show T +f (-f(T +f (-f(η /f ftwo)))) = η /f ftwo
      rw [neg_add, neg_neg, ← F.add_assoc, add_right_neg, F.zero_add]
    rw [heq]
    exact lt_of_lt_of_le hη2ltη hηleδ
  exact not_le_of_gt (hδ t ht0 htT hTt_lt) (hC t ht0 htT)

/-- **MAIN THEOREM (Complete Resolution of Open Problem 1, arXiv:1810.02698)**:
    For every ordered field `R` (in particular `ℝ`), every domain length `L > 0`, and every
    finite time `T > 0`, there exist linear boundary coefficients `bc` satisfying hypotheses
    `(A2), (B2), (C)` (class `B_4` of Theorem H / eq. (4.1)) and an explicit classical solution
    `u(x,t)` of the nonlinear KdV IBVP (4.1) on `[0, L] × [0, T)` with **homogeneous** boundary
    data `h ≡ (0, 0, 0)` such that:
    1. `u` satisfies `u_t + u_x + u_{xxx} + u u_x = 0` classically on `[0, L] × [0, T)`;
    2. `bc` belongs to class `B_4` (satisfies `(A2), (B2), (C)`);
    3. `B_4 u(t) = (0, 0, 0)` identically for all `t ∈ [0, T)`;
    4. The exact `L^2(0, L)` squared norm of `u(·, t)` is `L^3 / (12 (T - t)^2) + L`;
    5. The exact `H^1(0, L)` seminorm squared of `u(·, t)` is `L / (T - t)^2` (with `∂_x^k u ≡ 0` for `k ≥ 2`);
    6. `lim_{t → T^-} ‖u(·, t)‖_{L^2(0, L)}^2 = +∞`;
    7. No global a priori `L^2(0, L)` bound (4.2) holds. -/
theorem main_resolution_open_problem_1 (L T : R) (hL : fzero <f L) (hT : fzero <f T) :
    ∃ (bc : BoundaryCoeffs R) (u ut ux uxx uxxx : R → R → R) (l2Sq : R → R),
      IsClassB4 bc ∧
      IsClassicalKdVSolution L T u ut ux uxx uxxx ∧
      (∀ t : R, t <f T →
        evalB1 bc L u ux uxx t = fzero ∧
        evalB2 bc L u ux uxx t = fzero ∧
        evalB3 bc L u ux uxx t = fzero) ∧
      (∀ t : R, t <f T →
        HasExactIntegralOn fzero L (fun x => fsq (u x t)) (l2Sq t) ∧
        HasExactIntegralOn fzero L (fun x => fsq (ux x t)) (L /f fsq (T -f t))) ∧
      (∀ M : R, ∃ δ : R, fzero <f δ ∧
        ∀ t : R, fzero ≤f t → t <f T → T -f t <f δ → M <f l2Sq t) ∧
      (¬ ∃ C : R, ∀ t : R, fzero ≤f t → t <f T → l2Sq t ≤f C) := by
  refine ⟨b4BlowupCoeffs L, blowupU (L /f ftwo) T, blowupUt (L /f ftwo) T,
    blowupUx T, blowupUxx, blowupUxxx,
    fun t => fcube L /f (ftwelve *f fsq (T -f t)) +f L,
    b4_hypotheses_satisfied L,
    kdv_pde_exact (L /f ftwo) L T,
    b4_homogeneous_bc_satisfied (L /f ftwo) L T hL,
    fun t ht => ⟨l2_norm_sq_exact L T t ht, h1_seminorm_sq_exact L T t ht⟩,
    l2_norm_blowup L T hL,
    no_global_l2_apriori_bound L T hL hT⟩

/-! ## Section 5: Bonus — Separated (Uncoupled) `B_2` and `B_3` Blow-Up with Constant Data -/

/-- Separated (uncoupled) `B_2` boundary coefficients:
    `B_1 u = u(0, t)`, `B_2 u = u_{xx}(L, t)`, `B_3 u = u_x(L, t) - (1/L) u(L, t)`. -/
def b2SeparatedCoeffs (L : R) : BoundaryCoeffs R where
  a10 := fone
  a11 := fzero
  a12 := fzero
  b10 := fzero
  b11 := fzero
  b12 := fzero
  a20 := fzero
  a21 := fzero
  a22 := fzero
  b20 := fzero
  b21 := fzero
  b22 := fone
  a30 := fzero
  a31 := fzero
  a32 := fzero
  b30 := -f(fone /f L)
  b31 := fone
  b32 := fzero

theorem b2_separated_blowup (L T : R) (hL : fzero <f L) :
    IsClassB2 (b2SeparatedCoeffs L) ∧
    IsClassicalKdVSolution L T (blowupU fzero T) (blowupUt fzero T) (blowupUx T) blowupUxx blowupUxxx ∧
    (∀ t : R, t <f T →
      evalB1 (b2SeparatedCoeffs L) L (blowupU fzero T) (blowupUx T) blowupUxx t = -ffone ∧
      evalB2 (b2SeparatedCoeffs L) L (blowupU fzero T) (blowupUx T) blowupUxx t = fzero ∧
      evalB3 (b2SeparatedCoeffs L) L (blowupU fzero T) (blowupUx T) blowupUxx t = fone /f L) := by
  refine ⟨⟨⟨rfl, rfl, F.zero_ne_one.symm, rfl, rfl, rfl⟩,
           ⟨F.zero_ne_one.symm, rfl⟩,
           ⟨rfl, F.zero_ne_one.symm, rfl, rfl⟩⟩,
          kdv_pde_exact fzero L T,
          fun t _ht => ⟨?_, ?_, ?_⟩⟩
  · unfold evalB1 b2SeparatedCoeffs blowupU blowupUxx
    simp only [zero_mul, mul_zero, F.zero_add, add_zero, F.one_mul, neg_zero]
  · unfold evalB2 b2SeparatedCoeffs blowupUxx
    simp only [zero_mul, mul_zero, F.zero_add]
  · unfold evalB3 b2SeparatedCoeffs blowupU blowupUx blowupUxx
    have hL_ne : L ≠ fzero := ne_of_gt hL
    simp only [zero_mul, mul_zero, F.zero_add, add_zero, F.one_mul, neg_zero]
    rw [neg_mul, F.left_distrib, mul_neg, mul_one, neg_add, neg_neg]
    have h1 : finv L *f (L *f finv (t +f (-fT))) = finv (t +f (-fT)) := by
      rw [← F.mul_assoc (finv L) L, inv_mul_cancel hL_ne, F.one_mul]
    rw [h1, F.add_assoc, F.add_comm (finv L) (finv (t +f (-fT))), ← F.add_assoc,
        F.add_left_neg, F.zero_add]

end FieldLemmas

/-! ## Section 6: Concrete Non-Vacuous Instantiation on Exact Rationals (`ExactRat`) -/

/-- Exact rational numbers constructed from `Int × {d : Nat // d > 0}` modulo cross-multiplication. -/
structure PreRat where
  num : Int
  den : Nat
  den_pos : 0 < den

def PreRat.equiv (a b : PreRat) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

theorem PreRat.equiv_refl (a : PreRat) : PreRat.equiv a a := rfl

theorem PreRat.equiv_symm {a b : PreRat} (h : PreRat.equiv a b) : PreRat.equiv b a := h.symm

theorem PreRat.equiv_trans {a b c : PreRat} (h1 : PreRat.equiv a b) (h2 : PreRat.equiv b c) :
    PreRat.equiv a c := by
  unfold PreRat.equiv at *
  have hb : (b.den : Int) ≠ 0 := Int.ofNat_ne_zero.mpr (Nat.ne_of_gt b.den_pos)
  have hmul : a.num * (c.den : Int) * (b.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by
    calc a.num * (c.den : Int) * (b.den : Int)
        = (a.num * (b.den : Int)) * (c.den : Int) := by
            rw [Int.mul_assoc, Int.mul_comm (c.den : Int) (b.den : Int), ← Int.mul_assoc]
      _ = (b.num * (a.den : Int)) * (c.den : Int) := by rw [h1]
      _ = (b.num * (c.den : Int)) * (a.den : Int) := by
            rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (c.den : Int), ← Int.mul_assoc]
      _ = (c.num * (b.den : Int)) * (a.den : Int) := by rw [h2]
      _ = c.num * (a.den : Int) * (b.den : Int) := by
            rw [Int.mul_assoc, Int.mul_comm (b.den : Int) (a.den : Int), ← Int.mul_assoc]
  exact Int.eq_of_mul_eq_mul_right hb hmul

instance preRatSetoid : Setoid PreRat where
  r := PreRat.equiv
  iseqv := ⟨PreRat.equiv_refl, PreRat.equiv_symm, PreRat.equiv_trans⟩

def ExactRat : Type := Quotient preRatSetoid

def ExactRat.mk (n : Int) (d : Nat) (hd : 0 < d) : ExactRat :=
  Quotient.mk preRatSetoid ⟨n, d, hd⟩

def ExactRat.zero : ExactRat := ExactRat.mk 0 1 (by decide)
def ExactRat.one : ExactRat := ExactRat.mk 1 1 (by decide)

def PreRat.add (a b : PreRat) : PreRat :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def PreRat.neg (a : PreRat) : PreRat :=
  ⟨-a.num, a.den, a.den_pos⟩

def PreRat.mul (a b : PreRat) : PreRat :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def PreRat.inv (a : PreRat) : PreRat :=
  if h : a.num > 0 then
    ⟨(a.den : Int), a.num.natAbs, by omega⟩
  else if h2 : a.num < 0 then
    ⟨-(a.den : Int), a.num.natAbs, by omega⟩
  else
    ⟨0, 1, by decide⟩

def PreRat.lt (a b : PreRat) : Prop :=
  a.num * (b.den : Int) < b.num * (a.den : Int)

def PreRat.le (a b : PreRat) : Prop :=
  a.num * (b.den : Int) ≤ b.num * (a.den : Int)

theorem PreRat.add_resp {a1 a2 b1 b2 : PreRat}
    (ha : PreRat.equiv a1 a2) (hb : PreRat.equiv b1 b2) :
    PreRat.equiv (PreRat.add a1 b1) (PreRat.add a2 b2) := by
  unfold PreRat.equiv PreRat.add at *
  simp only [Int.natCast_mul]
  have h1 : a1.num * ↑b1.den * (↑a2.den * ↑b2.den) = (a1.num * ↑a2.den) * (↑b1.den * ↑b2.den) := by
    grind
  have h2 : b1.num * ↑a1.den * (↑a2.den * ↑b2.den) = (b1.num * ↑b2.den) * (↑a1.den * ↑a2.den) := by
    grind
  have h3 : a2.num * ↑b2.den * (↑a1.den * ↑b1.den) = (a2.num * ↑a1.den) * (↑b1.den * ↑b2.den) := by
    grind
  have h4 : b2.num * ↑a2.den * (↑a1.den * ↑b1.den) = (b2.num * ↑b1.den) * (↑a1.den * ↑a2.den) := by
    grind
  rw [Int.add_mul, Int.add_mul, h1, h2, h3, h4, ha, hb]

theorem PreRat.neg_resp {a1 a2 : PreRat} (ha : PreRat.equiv a1 a2) :
    PreRat.equiv (PreRat.neg a1) (PreRat.neg a2) := by
  unfold PreRat.equiv PreRat.neg at *
  rw [Int.neg_mul, Int.neg_mul, ha]

theorem PreRat.mul_resp {a1 a2 b1 b2 : PreRat}
    (ha : PreRat.equiv a1 a2) (hb : PreRat.equiv b1 b2) :
    PreRat.equiv (PreRat.mul a1 b1) (PreRat.mul a2 b2) := by
  unfold PreRat.equiv PreRat.mul at *
  simp only [Int.natCast_mul]
  have hL : a1.num * b1.num * (↑a2.den * ↑b2.den) = (a1.num * ↑a2.den) * (b1.num * ↑b2.den) := by
    grind
  have hR : a2.num * b2.num * (↑a1.den * ↑b1.den) = (a2.num * ↑a1.den) * (b2.num * ↑b1.den) := by
    grind
  rw [hL, hR, ha, hb]

theorem PreRat.inv_resp {a1 a2 : PreRat} (ha : PreRat.equiv a1 a2) :
    PreRat.equiv (PreRat.inv a1) (PreRat.inv a2) := by
  unfold PreRat.equiv PreRat.inv at *
  have hd1 : (0 : Int) < (a1.den : Int) := by have := a1.den_pos; omega
  have hd2 : (0 : Int) < (a2.den : Int) := by have := a2.den_pos; omega
  cases Decidable.em (a1.num > 0) with
  | inl h1 =>
    have h2 : a2.num > 0 := by
      have hp : a1.num * (a2.den : Int) > 0 := Int.mul_pos h1 hd2
      rw [ha] at hp
      cases Decidable.em (a2.num > 0) with
      | inl hpos => exact hpos
      | inr hle =>
        have hle' : a2.num ≤ 0 := by omega
        have hnp : a2.num * (a1.den : Int) ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg hle' (by omega)
        omega
    simp only [h1, h2, ↓reduceDIte]
    have hn1 : (a1.num.natAbs : Int) = a1.num := by omega
    have hn2 : (a2.num.natAbs : Int) = a2.num := by omega
    rw [hn1, hn2, Int.mul_comm (↑a1.den) a2.num, Int.mul_comm (↑a2.den) a1.num, ha]
  | inr h1 =>
    cases Decidable.em (a1.num < 0) with
    | inl h1n =>
      have h2 : ¬ (a2.num > 0) := by
        intro hp2
        have hpos : a2.num * (a1.den : Int) > 0 := Int.mul_pos hp2 hd1
        rw [← ha] at hpos
        have hneg : a1.num * (a2.den : Int) ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
        omega
      have h2n : a2.num < 0 := by
        have hneg : a1.num * (a2.den : Int) < 0 := Int.mul_neg_of_neg_of_pos h1n hd2
        rw [ha] at hneg
        cases Decidable.em (a2.num < 0) with
        | inl hn => exact hn
        | inr hge =>
          have hnn : 0 ≤ a2.num * (a1.den : Int) := Int.mul_nonneg (by omega) (by omega)
          omega
      simp only [h1, h1n, h2, h2n, ↓reduceDIte]
      have hn1 : (a1.num.natAbs : Int) = -a1.num := by omega
      have hn2 : (a2.num.natAbs : Int) = -a2.num := by omega
      rw [hn1, hn2, Int.neg_mul, Int.mul_neg, Int.neg_neg,
          Int.neg_mul, Int.mul_neg, Int.neg_neg,
          Int.mul_comm (↑a1.den) a2.num, Int.mul_comm (↑a2.den) a1.num, ha]
    | inr h1n =>
      have h1z : a1.num = 0 := by omega
      have h2z : a2.num = 0 := by
        rw [h1z, Int.zero_mul] at ha
        rcases Int.mul_eq_zero.mp ha.symm with hz | hd
        · exact hz
        · omega
      have h2p : ¬ (a2.num > 0) := by omega
      have h2n : ¬ (a2.num < 0) := by omega
      simp only [h1, h1n, h2p, h2n, ↓reduceDIte]

theorem PreRat.lt_resp {a1 a2 b1 b2 : PreRat}
    (ha : PreRat.equiv a1 a2) (hb : PreRat.equiv b1 b2) :
    PreRat.lt a1 b1 ↔ PreRat.lt a2 b2 := by
  unfold PreRat.equiv PreRat.lt at *
  have ha1 : (0 : Int) < ↑a1.den := by have := a1.den_pos; omega
  have ha2 : (0 : Int) < ↑a2.den := by have := a2.den_pos; omega
  have hb1 : (0 : Int) < ↑b1.den := by have := b1.den_pos; omega
  have hb2 : (0 : Int) < ↑b2.den := by have := b2.den_pos; omega
  have h12 : (0 : Int) < ↑a2.den * ↑b2.den := Int.mul_pos ha2 hb2
  have h34 : (0 : Int) < ↑a1.den * ↑b1.den := Int.mul_pos ha1 hb1
  constructor
  · intro hlt
    have hm : (a1.num * ↑b1.den) * (↑a2.den * ↑b2.den) < (b1.num * ↑a1.den) * (↑a2.den * ↑b2.den) :=
      Int.mul_lt_mul_of_pos_right hlt h12
    have hL : (a1.num * ↑b1.den) * (↑a2.den * ↑b2.den) = (a2.num * ↑b2.den) * (↑a1.den * ↑b1.den) := by
      grind
    have hR : (b1.num * ↑a1.den) * (↑a2.den * ↑b2.den) = (b2.num * ↑a2.den) * (↑a1.den * ↑b1.den) := by
      grind
    rw [hL, hR] at hm
    exact Int.lt_of_mul_lt_mul_right hm (Int.le_of_lt h34)
  · intro hlt
    have hm : (a2.num * ↑b2.den) * (↑a1.den * ↑b1.den) < (b2.num * ↑a2.den) * (↑a1.den * ↑b1.den) :=
      Int.mul_lt_mul_of_pos_right hlt h34
    have hL : (a2.num * ↑b2.den) * (↑a1.den * ↑b1.den) = (a1.num * ↑b1.den) * (↑a2.den * ↑b2.den) := by
      grind
    have hR : (b2.num * ↑a2.den) * (↑a1.den * ↑b1.den) = (b1.num * ↑a1.den) * (↑a2.den * ↑b2.den) := by
      grind
    rw [hL, hR] at hm
    exact Int.lt_of_mul_lt_mul_right hm (Int.le_of_lt h12)

def ExactRat.add : ExactRat → ExactRat → ExactRat :=
  Quotient.lift₂ (fun a b => Quotient.mk preRatSetoid (PreRat.add a b))
    (fun _ _ _ _ ha hb => Quotient.sound (PreRat.add_resp ha hb))

def ExactRat.neg : ExactRat → ExactRat :=
  Quotient.lift (fun a => Quotient.mk preRatSetoid (PreRat.neg a))
    (fun _ _ ha => Quotient.sound (PreRat.neg_resp ha))

def ExactRat.mul : ExactRat → ExactRat → ExactRat :=
  Quotient.lift₂ (fun a b => Quotient.mk preRatSetoid (PreRat.mul a b))
    (fun _ _ _ _ ha hb => Quotient.sound (PreRat.mul_resp ha hb))

def ExactRat.inv : ExactRat → ExactRat :=
  Quotient.lift (fun a => Quotient.mk preRatSetoid (PreRat.inv a))
    (fun _ _ ha => Quotient.sound (PreRat.inv_resp ha))

def ExactRat.lt : ExactRat → ExactRat → Prop :=
  Quotient.lift₂ PreRat.lt (fun _ _ _ _ ha hb => propext (PreRat.lt_resp ha hb))

def ExactRat.le (a b : ExactRat) : Prop := ExactRat.lt a b ∨ a = b

instance exactRatOrderedField : OrderedField ExactRat where
  zero := ExactRat.zero
  one := ExactRat.one
  add := ExactRat.add
  neg := ExactRat.neg
  mul := ExactRat.mul
  inv := ExactRat.inv
  lt := ExactRat.lt
  le := ExactRat.le
  add_assoc := fun a b c => Quotient.inductionOn₃ a b c fun x y z => by
    apply Quotient.sound
    show PreRat.equiv (PreRat.add (PreRat.add x y) z) (PreRat.add x (PreRat.add y z))
    unfold PreRat.equiv PreRat.add
    simp only [Int.natCast_mul]
    grind
  add_comm := fun a b => Quotient.inductionOn₂ a b fun x y => by
    apply Quotient.sound
    show PreRat.equiv (PreRat.add x y) (PreRat.add y x)
    unfold PreRat.equiv PreRat.add
    simp only [Int.natCast_mul]
    grind
  zero_add := fun a => Quotient.inductionOn a fun x => by
    apply Quotient.sound
    show PreRat.equiv (PreRat.add ⟨0, 1, by decide⟩ x) x
    unfold PreRat.equiv PreRat.add
    simp
  add_left_neg := fun a => Quotient.inductionOn a fun x => by
    apply Quotient.sound
    show PreRat.equiv (PreRat.add (PreRat.neg x) x) ⟨0, 1, by decide⟩
    unfold PreRat.equiv PreRat.add PreRat.neg
    simp only [Int.natCast_mul, Int.neg_mul, Int.zero_mul]
    grind
  mul_assoc := fun a b c => Quotient.inductionOn₃ a b c fun x y z => by
    apply Quotient.sound
    show PreRat.equiv (PreRat.mul (PreRat.mul x y) z) (PreRat.mul x (PreRat.mul y z))
    unfold PreRat.equiv PreRat.mul
    simp only [Int.natCast_mul, Int.mul_assoc]
  mul_comm := fun a b => Quotient.inductionOn₂ a b fun x y => by
    apply Quotient.sound
    show PreRat.equiv (PreRat.mul x y) (PreRat.mul y x)
    unfold PreRat.equiv PreRat.mul
    simp only [Int.natCast_mul]
    grind
  one_mul := fun a => Quotient.inductionOn a fun x => by
    apply Quotient.sound
    show PreRat.equiv (PreRat.mul ⟨1, 1, by decide⟩ x) x
    unfold PreRat.equiv PreRat.mul
    simp
  left_distrib := fun a b c => Quotient.inductionOn₃ a b c fun x y z => by
    apply Quotient.sound
    show PreRat.equiv (PreRat.mul x (PreRat.add y z)) (PreRat.add (PreRat.mul x y) (PreRat.mul x z))
    unfold PreRat.equiv PreRat.mul PreRat.add
    simp only [Int.natCast_mul]
    grind
  mul_inv_cancel := fun a ha => Quotient.inductionOn a (fun x hx => by
    apply Quotient.sound
    show PreRat.equiv (PreRat.mul x (PreRat.inv x)) ⟨1, 1, by decide⟩
    unfold PreRat.equiv PreRat.mul PreRat.inv
    have hnz : x.num ≠ 0 := by
      intro hz
      apply hx
      apply Quotient.sound
      show PreRat.equiv x ⟨0, 1, by decide⟩
      unfold PreRat.equiv
      simp [hz]
    cases Decidable.em (x.num > 0) with
    | inl hp =>
      simp only [hp, ↓reduceDIte, Int.natCast_mul]
      have hn : (x.num.natAbs : Int) = x.num := by omega
      rw [hn]; grind
    | inr hp =>
      have hneg : x.num < 0 := by omega
      simp only [hp, hneg, ↓reduceDIte, Int.natCast_mul]
      have hn : (x.num.natAbs : Int) = -x.num := by omega
      rw [hn]; grind) ha
  zero_ne_one := by
    intro h
    have heq : PreRat.equiv ⟨0, 1, by decide⟩ ⟨1, 1, by decide⟩ := Quotient.exact h
    unfold PreRat.equiv at heq
    simp at heq
  le_iff_lt_or_eq := fun _ _ => Iff.rfl
  lt_irrefl := fun a => Quotient.inductionOn a fun x h => by
    change PreRat.lt x x at h
    unfold PreRat.lt at h; omega
  lt_trans := fun a b c => Quotient.inductionOn₃ a b c fun x y z h1 h2 => by
    show PreRat.lt x z
    unfold PreRat.lt at *
    have hx : (0 : Int) < ↑x.den := by have := x.den_pos; omega
    have hy : (0 : Int) < ↑y.den := by have := y.den_pos; omega
    have hz : (0 : Int) < ↑z.den := by have := z.den_pos; omega
    have hm1 : x.num * ↑y.den * ↑z.den < y.num * ↑x.den * ↑z.den := Int.mul_lt_mul_of_pos_right h1 hz
    have hm2 : y.num * ↑z.den * ↑x.den < z.num * ↑y.den * ↑x.den := Int.mul_lt_mul_of_pos_right h2 hx
    have hmid : y.num * ↑x.den * ↑z.den = y.num * ↑z.den * ↑x.den := by grind
    have htr : x.num * ↑y.den * ↑z.den < z.num * ↑y.den * ↑x.den := Int.lt_trans hm1 (hmid ▸ hm2)
    have hL : x.num * ↑y.den * ↑z.den = (x.num * ↑z.den) * ↑y.den := by grind
    have hR : z.num * ↑y.den * ↑x.den = (z.num * ↑x.den) * ↑y.den := by grind
    rw [hL, hR] at htr
    exact Int.lt_of_mul_lt_mul_right htr (Int.le_of_lt hy)
  lt_trichotomy := fun a b => Quotient.inductionOn₂ a b fun x y => by
    show PreRat.lt x y ∨ Quotient.mk preRatSetoid x = Quotient.mk preRatSetoid y ∨ PreRat.lt y x
    unfold PreRat.lt
    rcases Int.lt_trichotomy (x.num * ↑y.den) (y.num * ↑x.den) with hlt | heq | hgt
    · exact Or.inl hlt
    · exact Or.inr (Or.inl (Quotient.sound heq))
    · exact Or.inr (Or.inr hgt)
  add_lt_add_left := fun a b c => Quotient.inductionOn₃ a b c fun x y z hlt => by
    show PreRat.lt (PreRat.add z x) (PreRat.add z y)
    unfold PreRat.lt PreRat.add at *
    simp only [Int.natCast_mul]
    have hz : (0 : Int) < ↑z.den := by have := z.den_pos; omega
    have hzz : (0 : Int) < ↑z.den * ↑z.den := Int.mul_pos hz hz
    have hm : (x.num * ↑y.den) * (↑z.den * ↑z.den) < (y.num * ↑x.den) * (↑z.den * ↑z.den) :=
      Int.mul_lt_mul_of_pos_right hlt hzz
    have hL : (z.num * ↑x.den + x.num * ↑z.den) * (↑z.den * ↑y.den) =
        z.num * ↑x.den * (↑z.den * ↑y.den) + (x.num * ↑y.den) * (↑z.den * ↑z.den) := by grind
    have hR : (z.num * ↑y.den + y.num * ↑z.den) * (↑z.den * ↑x.den) =
        z.num * ↑x.den * (↑z.den * ↑y.den) + (y.num * ↑x.den) * (↑z.den * ↑z.den) := by grind
    rw [hL, hR]
    exact Int.add_lt_add_left hm _
  mul_pos := fun a b => Quotient.inductionOn₂ a b fun x y hx hy => by
    change PreRat.lt ⟨0, 1, by decide⟩ x at hx
    change PreRat.lt ⟨0, 1, by decide⟩ y at hy
    show PreRat.lt ⟨0, 1, by decide⟩ (PreRat.mul x y)
    unfold PreRat.lt PreRat.mul at *
    simp only [Int.zero_mul, Int.natCast_mul] at *
    have hx' : 0 < x.num := by omega
    have hy' : 0 < y.num := by omega
    have hp : 0 < x.num * y.num := Int.mul_pos hx' hy'
    omega

/-- Concrete instantiation of the main theorem on `ExactRat` with `L = 1`, `T = 1`. -/
theorem exactRat_unit_blowup :
    ∃ (bc : BoundaryCoeffs ExactRat) (u ut ux uxx uxxx : ExactRat → ExactRat → ExactRat)
      (l2Sq : ExactRat → ExactRat),
      IsClassB4 bc ∧
      IsClassicalKdVSolution ExactRat.one ExactRat.one u ut ux uxx uxxx ∧
      (∀ t : ExactRat, OrderedField.lt t ExactRat.one →
        evalB1 bc ExactRat.one u ux uxx t = ExactRat.zero ∧
        evalB2 bc ExactRat.one u ux uxx t = ExactRat.zero ∧
        evalB3 bc ExactRat.one u ux uxx t = ExactRat.zero) ∧
      (¬ ∃ C : ExactRat, ∀ t : ExactRat, OrderedField.le ExactRat.zero t →
        OrderedField.lt t ExactRat.one → OrderedField.le (l2Sq t) C) := by
  obtain ⟨bc, u, ut, ux, uxx, uxxx, l2Sq, hB4, hPDE, hBC, _hInt, _hBlow, hNoBound⟩ :=
    main_resolution_open_problem_1 (R := ExactRat) ExactRat.one ExactRat.one zero_lt_one zero_lt_one
  exact ⟨bc, u, ut, ux, uxx, uxxx, l2Sq, hB4, hPDE, hBC, hNoBound⟩

end KdVIBVPBlowup

#print axioms KdVIBVPBlowup.main_resolution_open_problem_1
#print axioms KdVIBVPBlowup.b2_separated_blowup
#print axioms KdVIBVPBlowup.exactRat_unit_blowup

