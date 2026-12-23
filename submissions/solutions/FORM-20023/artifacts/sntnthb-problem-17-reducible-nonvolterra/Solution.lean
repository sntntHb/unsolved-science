/-
  Resolution of Problem 17 from:
  R. N. Ganikhodzhaev, F. M. Mukhamedov, and U. A. Rozikov,
  "Quadratic Stochastic Operators and Processes: Results and Open Problems",
  arXiv:0902.4207 (IDA-QP 14(2):279-335, 2011).

  Problem 17:
  "Describe the set of all non-Volterra QSOs which are reducible to several
  Volterra QSOs."

  Self-contained pure Lean 4 (v4.36.0, Init-only, zero external imports).
-/

namespace Form20023Part4

/-! ## Section 1: Ordered Field Abstraction and Finite Sums -/

class OrderedField (K : Type) where
  zero : K
  one : K
  add : K → K → K
  neg : K → K
  mul : K → K → K
  inv : K → K
  le : K → K → Prop
  add_assoc : ∀ a b c : K, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : K, add a b = add b a
  zero_add : ∀ a : K, add zero a = a
  add_left_neg : ∀ a : K, add (neg a) a = zero
  mul_assoc : ∀ a b c : K, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : K, mul a b = mul b a
  one_mul : ∀ a : K, mul one a = a
  left_distrib : ∀ a b c : K, mul a (add b c) = add (mul a b) (mul a c)
  zero_ne_one : zero ≠ one
  mul_inv_cancel : ∀ a : K, a ≠ zero → mul a (inv a) = one
  le_refl : ∀ a : K, le a a
  le_trans : ∀ a b c : K, le a b → le b c → le a c
  le_antisymm : ∀ a b : K, le a b → le b a → a = b
  le_total : ∀ a b : K, le a b ∨ le b a
  add_le_add_left : ∀ a b c : K, le a b → le (add c a) (add c b)
  mul_nonneg : ∀ a b : K, le zero a → le zero b → le zero (mul a b)

section FieldLemmas

variable {K : Type} [OrderedField K]

local notation "𝟎" => (OrderedField.zero : K)
local notation "𝟏" => (OrderedField.one : K)
local infixl:65 " +ₖ " => OrderedField.add
local prefix:75 "⊖" => OrderedField.neg
local infixl:70 " *ₖ " => OrderedField.mul
local infix:50 " ≼ " => OrderedField.le

def sub (a b : K) : K := a +ₖ (⊖b)
local infixl:65 " -ₖ " => sub

def lt (a b : K) : Prop := (a ≼ b) ∧ a ≠ b
local infix:50 " ≺ " => lt

theorem add_zero (a : K) : a +ₖ 𝟎 = a := by
  rw [OrderedField.add_comm, OrderedField.zero_add]

theorem add_right_neg (a : K) : a +ₖ (⊖a) = 𝟎 := by
  rw [OrderedField.add_comm, OrderedField.add_left_neg]

theorem mul_one (a : K) : a *ₖ 𝟏 = a := by
  rw [OrderedField.mul_comm, OrderedField.one_mul]

theorem right_distrib (a b c : K) : (a +ₖ b) *ₖ c = (a *ₖ c) +ₖ (b *ₖ c) := by
  rw [OrderedField.mul_comm, OrderedField.left_distrib,
      OrderedField.mul_comm c a, OrderedField.mul_comm c b]

theorem add_left_cancel {a b c : K} (h : a +ₖ b = a +ₖ c) : b = c := by
  have h1 := congrArg (fun x => (⊖a) +ₖ x) h
  rw [← OrderedField.add_assoc, ← OrderedField.add_assoc,
      OrderedField.add_left_neg, OrderedField.zero_add, OrderedField.zero_add] at h1
  exact h1

theorem add_right_cancel {a b c : K} (h : b +ₖ a = c +ₖ a) : b = c := by
  apply add_left_cancel (a := a)
  rw [OrderedField.add_comm a b, OrderedField.add_comm a c]
  exact h

theorem zero_mul (a : K) : 𝟎 *ₖ a = 𝟎 := by
  have h : (𝟎 *ₖ a) +ₖ (𝟎 *ₖ a) = 𝟎 +ₖ (𝟎 *ₖ a) := by
    rw [← right_distrib, OrderedField.zero_add, OrderedField.zero_add]
  exact add_right_cancel h

theorem mul_zero (a : K) : a *ₖ 𝟎 = 𝟎 := by
  rw [OrderedField.mul_comm, zero_mul]

theorem neg_eq_of_add_eq_zero {a b : K} (h : a +ₖ b = 𝟎) : ⊖a = b := by
  have h1 : a +ₖ (⊖a) = a +ₖ b := by rw [add_right_neg, h]
  exact add_left_cancel h1

theorem neg_zero : (⊖(𝟎 : K)) = 𝟎 :=
  neg_eq_of_add_eq_zero (OrderedField.zero_add 𝟎)

theorem neg_neg (a : K) : ⊖(⊖a) = a :=
  neg_eq_of_add_eq_zero (OrderedField.add_left_neg a)

theorem neg_add (a b : K) : ⊖(a +ₖ b) = (⊖a) +ₖ (⊖b) := by
  apply neg_eq_of_add_eq_zero
  calc (a +ₖ b) +ₖ ((⊖a) +ₖ (⊖b))
      = a +ₖ (b +ₖ ((⊖a) +ₖ (⊖b))) := OrderedField.add_assoc _ _ _
    _ = a +ₖ ((⊖a) +ₖ (b +ₖ (⊖b))) := by
        congr 1
        rw [← OrderedField.add_assoc, OrderedField.add_comm b (⊖a), OrderedField.add_assoc]
    _ = (a +ₖ (⊖a)) +ₖ (b +ₖ (⊖b)) := (OrderedField.add_assoc _ _ _).symm
    _ = 𝟎 +ₖ 𝟎 := by rw [add_right_neg, add_right_neg]
    _ = 𝟎 := OrderedField.zero_add 𝟎

theorem neg_mul (a b : K) : (⊖a) *ₖ b = ⊖(a *ₖ b) := by
  symm
  apply neg_eq_of_add_eq_zero
  rw [← right_distrib, add_right_neg, zero_mul]

theorem mul_neg (a b : K) : a *ₖ (⊖b) = ⊖(a *ₖ b) := by
  rw [OrderedField.mul_comm, neg_mul, OrderedField.mul_comm]

theorem neg_mul_neg (a b : K) : (⊖a) *ₖ (⊖b) = a *ₖ b := by
  rw [neg_mul, mul_neg, neg_neg]

theorem sub_self (a : K) : a -ₖ a = 𝟎 := add_right_neg a

theorem sub_zero (a : K) : a -ₖ 𝟎 = a := by
  unfold sub; rw [neg_zero, add_zero]

theorem add_sub_cancel (a b : K) : (a +ₖ b) -ₖ b = a := by
  unfold sub; rw [OrderedField.add_assoc, add_right_neg, add_zero]

theorem sub_add_cancel (a b : K) : (a -ₖ b) +ₖ b = a := by
  unfold sub; rw [OrderedField.add_assoc, OrderedField.add_left_neg, add_zero]

theorem sub_eq_zero_iff (a b : K) : a -ₖ b = 𝟎 ↔ a = b := by
  constructor
  · intro h
    have h1 := congrArg (fun x => x +ₖ b) h
    rw [sub_add_cancel, OrderedField.zero_add] at h1
    exact h1
  · intro h; subst h; exact sub_self a

theorem add_le_add_right {a b : K} (c : K) (h : a ≼ b) : (a +ₖ c) ≼ (b +ₖ c) := by
  rw [OrderedField.add_comm a c, OrderedField.add_comm b c]
  exact OrderedField.add_le_add_left a b c h

theorem add_le_add {a b c d : K} (h1 : a ≼ b) (h2 : c ≼ d) : (a +ₖ c) ≼ (b +ₖ d) :=
  OrderedField.le_trans _ (b +ₖ c) _ (add_le_add_right c h1) (OrderedField.add_le_add_left c d b h2)

theorem add_nonneg {a b : K} (ha : 𝟎 ≼ a) (hb : 𝟎 ≼ b) : 𝟎 ≼ (a +ₖ b) := by
  have h := add_le_add ha hb
  rw [OrderedField.zero_add] at h
  exact h

theorem neg_le_neg {a b : K} (h : a ≼ b) : (⊖b) ≼ (⊖a) := by
  have h1 := OrderedField.add_le_add_left a b ((⊖a) +ₖ (⊖b)) h
  have hl : ((⊖a) +ₖ (⊖b)) +ₖ a = ⊖b := by
    rw [OrderedField.add_comm (⊖a) (⊖b), OrderedField.add_assoc,
        OrderedField.add_left_neg, add_zero]
  have hr : ((⊖a) +ₖ (⊖b)) +ₖ b = ⊖a := by
    rw [OrderedField.add_assoc, OrderedField.add_left_neg, add_zero]
  rw [hl, hr] at h1
  exact h1

theorem nonneg_of_neg_nonpos {a : K} (h : (⊖a) ≼ 𝟎) : 𝟎 ≼ a := by
  have h1 := neg_le_neg h
  rw [neg_zero, neg_neg] at h1
  exact h1

theorem sub_nonneg_iff (a b : K) : 𝟎 ≼ (a -ₖ b) ↔ b ≼ a := by
  constructor
  · intro h
    have h1 := add_le_add_right b h
    rw [OrderedField.zero_add, sub_add_cancel] at h1
    exact h1
  · intro h
    have h1 := add_le_add_right (⊖b) h
    rw [add_right_neg] at h1
    exact h1

theorem zero_le_one : (𝟎 : K) ≼ 𝟏 := by
  rcases OrderedField.le_total (𝟎 : K) 𝟏 with h | h
  · exact h
  · have hneg : (𝟎 : K) ≼ (⊖(𝟏 : K)) := by
      have h1 := add_le_add_right (⊖(𝟏 : K)) h
      rw [add_right_neg, OrderedField.zero_add] at h1
      exact h1
    have hsq := OrderedField.mul_nonneg _ _ hneg hneg
    rw [neg_mul_neg, OrderedField.one_mul] at hsq
    exact hsq

theorem zero_lt_one : (𝟎 : K) ≺ 𝟏 := ⟨zero_le_one, OrderedField.zero_ne_one⟩

def two : K := 𝟏 +ₖ 𝟏

theorem zero_lt_two : (𝟎 : K) ≺ (two : K) := by
  constructor
  · exact add_nonneg zero_le_one zero_le_one
  · intro h
    have h1 : (𝟏 : K) ≼ 𝟎 := by
      have h2 := OrderedField.add_le_add_left (𝟎 : K) 𝟏 𝟏 zero_le_one
      rw [add_zero] at h2
      unfold two at h
      rw [← h] at h2
      exact h2
    exact OrderedField.zero_ne_one (OrderedField.le_antisymm 𝟎 𝟏 zero_le_one h1)

theorem two_ne_zero : (two : K) ≠ 𝟎 := fun h => zero_lt_two.2 h.symm

def half : K := OrderedField.inv (two : K)

theorem two_mul_half : (two : K) *ₖ half = 𝟏 :=
  OrderedField.mul_inv_cancel two two_ne_zero

theorem half_mul_two : half *ₖ (two : K) = 𝟏 := by
  rw [OrderedField.mul_comm, two_mul_half]

theorem half_add_half : (half : K) +ₖ half = 𝟏 := by
  calc (half : K) +ₖ half
      = (𝟏 *ₖ half) +ₖ (𝟏 *ₖ half) := by rw [OrderedField.one_mul]
    _ = (𝟏 +ₖ 𝟏) *ₖ half := (right_distrib 𝟏 𝟏 half).symm
    _ = 𝟏 := two_mul_half

theorem zero_le_half : (𝟎 : K) ≼ half := by
  rcases OrderedField.le_total (𝟎 : K) half with h | h
  · exact h
  · have hneg : (𝟎 : K) ≼ (⊖(half : K)) := by
      have h1 := add_le_add_right (⊖(half : K)) h
      rw [add_right_neg, OrderedField.zero_add] at h1
      exact h1
    have h2 : (𝟎 : K) ≼ (two : K) *ₖ (⊖(half : K)) :=
      OrderedField.mul_nonneg _ _ zero_lt_two.1 hneg
    rw [mul_neg, two_mul_half] at h2
    have h10 : (𝟏 : K) ≼ 𝟎 := by
      have h3 := add_le_add_right (𝟏 : K) h2
      rw [OrderedField.zero_add, OrderedField.add_left_neg] at h3
      exact h3
    exact False.elim (OrderedField.zero_ne_one (OrderedField.le_antisymm 𝟎 𝟏 zero_le_one h10))

theorem half_le_one : (half : K) ≼ 𝟏 := by
  have h := OrderedField.add_le_add_left (𝟎 : K) half half zero_le_half
  rw [add_zero, half_add_half] at h
  exact h

theorem eq_zero_of_add_self_eq_zero {a : K} (h : a +ₖ a = 𝟎) : a = 𝟎 := by
  have h1 : (two : K) *ₖ a = 𝟎 := by
    unfold two
    rw [right_distrib, OrderedField.one_mul]
    exact h
  have h2 := congrArg (fun x => half *ₖ x) h1
  rw [← OrderedField.mul_assoc, half_mul_two, OrderedField.one_mul, mul_zero] at h2
  exact h2

theorem mul_left_cancel_of_ne_zero {a b c : K} (ha : a ≠ 𝟎) (h : a *ₖ b = a *ₖ c) : b = c := by
  have h1 := congrArg (fun x => (OrderedField.inv a) *ₖ x) h
  rw [← OrderedField.mul_assoc, ← OrderedField.mul_assoc,
      OrderedField.mul_comm (OrderedField.inv a) a,
      OrderedField.mul_inv_cancel a ha,
      OrderedField.one_mul, OrderedField.one_mul] at h1
  exact h1

theorem mul_le_mul_of_nonneg_left {a b c : K} (hc : 𝟎 ≼ c) (h : a ≼ b) : (c *ₖ a) ≼ (c *ₖ b) := by
  rw [← sub_nonneg_iff] at h ⊢
  have h1 := OrderedField.mul_nonneg c (b -ₖ a) hc h
  unfold sub at h1 ⊢
  rw [OrderedField.left_distrib, mul_neg] at h1
  exact h1

theorem mul_le_mul_of_nonneg_right {a b c : K} (hc : 𝟎 ≼ c) (h : a ≼ b) : (a *ₖ c) ≼ (b *ₖ c) := by
  rw [OrderedField.mul_comm a c, OrderedField.mul_comm b c]
  exact mul_le_mul_of_nonneg_left hc h

theorem add_eq_zero_of_nonneg {a b : K} (ha : 𝟎 ≼ a) (hb : 𝟎 ≼ b) (h : a +ₖ b = 𝟎) :
    a = 𝟎 ∧ b = 𝟎 := by
  have ha0 : a ≼ 𝟎 := by
    have h1 := OrderedField.add_le_add_left 𝟎 b a hb
    rw [add_zero, h] at h1
    exact h1
  have ha_eq : a = 𝟎 := OrderedField.le_antisymm a 𝟎 ha0 ha
  rw [ha_eq, OrderedField.zero_add] at h
  exact ⟨ha_eq, h⟩

theorem half_one_add_add_half_one_sub (a : K) :
    (half *ₖ (𝟏 +ₖ a)) +ₖ (half *ₖ (𝟏 -ₖ a)) = 𝟏 := by
  rw [← OrderedField.left_distrib]
  have h : (𝟏 +ₖ a) +ₖ (𝟏 -ₖ a) = (two : K) := by
    unfold sub two
    calc (𝟏 +ₖ a) +ₖ (𝟏 +ₖ (⊖a))
        = 𝟏 +ₖ (a +ₖ (𝟏 +ₖ (⊖a))) := OrderedField.add_assoc _ _ _
      _ = 𝟏 +ₖ (𝟏 +ₖ (a +ₖ (⊖a))) := by
          congr 1
          rw [← OrderedField.add_assoc, OrderedField.add_comm a 𝟏, OrderedField.add_assoc]
      _ = (𝟏 +ₖ 𝟏) +ₖ (a +ₖ (⊖a)) := (OrderedField.add_assoc _ _ _).symm
      _ = (𝟏 +ₖ 𝟏) +ₖ 𝟎 := by rw [add_right_neg]
      _ = 𝟏 +ₖ 𝟏 := add_zero _
  rw [h, half_mul_two]

theorem half_one_add_nonneg {a : K} (ha : (⊖(𝟏 : K)) ≼ a) : 𝟎 ≼ (half *ₖ (𝟏 +ₖ a)) := by
  apply OrderedField.mul_nonneg _ _ zero_le_half
  have h := OrderedField.add_le_add_left (⊖(𝟏 : K)) a 𝟏 ha
  rw [add_right_neg] at h
  exact h

theorem half_one_sub_nonneg {a : K} (ha : a ≼ 𝟏) : 𝟎 ≼ (half *ₖ (𝟏 -ₖ a)) := by
  apply OrderedField.mul_nonneg _ _ zero_le_half
  exact (sub_nonneg_iff 𝟏 a).2 ha

/-! ### Finite Sums over `Fin n` -/

def finSum : {n : Nat} → (Fin n → K) → K
  | 0, _ => 𝟎
  | n + 1, f => finSum (fun i : Fin n => f i.castSucc) +ₖ f (Fin.last n)

theorem finSum_congr {n : Nat} {f g : Fin n → K} (h : ∀ i, f i = g i) :
    finSum f = finSum g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => h i.castSucc), h (Fin.last n)]

theorem finSum_zero {n : Nat} : finSum (fun _ : Fin n => (𝟎 : K)) = 𝟎 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum]
    rw [ih, OrderedField.zero_add]

theorem finSum_add {n : Nat} (f g : Fin n → K) :
    finSum (fun i => f i +ₖ g i) = finSum f +ₖ finSum g := by
  induction n with
  | zero =>
    simp only [finSum]
    exact (OrderedField.zero_add 𝟎).symm
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    calc (finSum (fun i : Fin n => f i.castSucc) +ₖ finSum (fun i : Fin n => g i.castSucc))
           +ₖ (f (Fin.last n) +ₖ g (Fin.last n))
        = finSum (fun i : Fin n => f i.castSucc) +ₖ
            (finSum (fun i : Fin n => g i.castSucc) +ₖ (f (Fin.last n) +ₖ g (Fin.last n))) :=
          OrderedField.add_assoc _ _ _
      _ = finSum (fun i : Fin n => f i.castSucc) +ₖ
            (f (Fin.last n) +ₖ (finSum (fun i : Fin n => g i.castSucc) +ₖ g (Fin.last n))) := by
          congr 1
          rw [← OrderedField.add_assoc,
              OrderedField.add_comm (finSum (fun i : Fin n => g i.castSucc)) (f (Fin.last n)),
              OrderedField.add_assoc]
      _ = (finSum (fun i : Fin n => f i.castSucc) +ₖ f (Fin.last n)) +ₖ
            (finSum (fun i : Fin n => g i.castSucc) +ₖ g (Fin.last n)) :=
          (OrderedField.add_assoc _ _ _).symm

theorem finSum_mul_left {n : Nat} (c : K) (f : Fin n → K) :
    finSum (fun i => c *ₖ f i) = c *ₖ finSum f := by
  induction n with
  | zero =>
    simp only [finSum]
    exact (mul_zero c).symm
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc), OrderedField.left_distrib]

theorem finSum_mul_right {n : Nat} (f : Fin n → K) (c : K) :
    finSum (fun i => f i *ₖ c) = finSum f *ₖ c := by
  induction n with
  | zero =>
    simp only [finSum]
    exact (zero_mul c).symm
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc), right_distrib]

theorem finSum_nonneg {n : Nat} {f : Fin n → K} (h : ∀ i, 𝟎 ≼ f i) :
    𝟎 ≼ finSum f := by
  induction n with
  | zero => exact OrderedField.le_refl 𝟎
  | succ n ih =>
    simp only [finSum]
    exact add_nonneg (ih (fun i => h i.castSucc)) (h (Fin.last n))

theorem finSum_eq_zero_iff {n : Nat} {f : Fin n → K} (h : ∀ i, 𝟎 ≼ f i) :
    finSum f = 𝟎 ↔ ∀ i, f i = 𝟎 := by
  constructor
  · induction n with
    | zero => intro _ i; exact Fin.elim0 i
    | succ n ih =>
      intro hsum i
      simp only [finSum] at hsum
      have hboth := add_eq_zero_of_nonneg (finSum_nonneg (fun j => h j.castSucc)) (h (Fin.last n)) hsum
      refine Fin.lastCases ?_ ?_ i
      · exact hboth.2
      · intro j; exact ih (fun k => h k.castSucc) hboth.1 j
  · intro hall
    rw [finSum_congr hall]
    exact finSum_zero

theorem finSum_swap {m n : Nat} (f : Fin m → Fin n → K) :
    finSum (fun i => finSum (fun j => f i j)) =
      finSum (fun j => finSum (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [finSum]
    exact finSum_zero.symm
  | succ m ih =>
    simp only [finSum]
    rw [ih (fun i j => f i.castSucc j)]
    rw [← finSum_add]

theorem finSum_ite_eq {n : Nat} (a : Fin n) (c : K) :
    finSum (fun i : Fin n => if i = a then c else 𝟎) = c := by
  induction n with
  | zero => exact Fin.elim0 a
  | succ n ih =>
    simp only [finSum]
    refine Fin.lastCases ?_ ?_ a
    · have h1 : finSum (fun i : Fin n => if i.castSucc = Fin.last n then c else 𝟎) = 𝟎 := by
        have hc : finSum (fun i : Fin n => if i.castSucc = Fin.last n then c else 𝟎) =
            finSum (fun _ : Fin n => (𝟎 : K)) := by
          apply finSum_congr; intro i
          have hne : i.castSucc ≠ Fin.last n := fun h => Nat.ne_of_lt i.isLt (congrArg Fin.val h)
          simp [hne]
        rw [hc]
        exact finSum_zero
      rw [h1, OrderedField.zero_add]
      simp
    · intro j
      have h1 : (if Fin.last n = j.castSucc then c else 𝟎) = 𝟎 := by
        have hne : Fin.last n ≠ j.castSucc := fun h => Nat.ne_of_lt j.isLt (congrArg Fin.val h).symm
        simp [hne]
      rw [h1, add_zero]
      have h2 : finSum (fun i : Fin n => if i.castSucc = j.castSucc then c else 𝟎) =
          finSum (fun i : Fin n => if i = j then c else 𝟎) := by
        apply finSum_congr
        intro i
        by_cases hij : i = j
        · subst hij; simp
        · have hne : i.castSucc ≠ j.castSucc := fun h => hij (Fin.castSucc_inj.mp h)
          simp [hij, hne]
      rw [h2, ih j]

theorem finSum_ite_eq_apply {n : Nat} (a : Fin n) (f : Fin n → K) :
    finSum (fun i : Fin n => if i = a then f i else 𝟎) = f a := by
  have h : finSum (fun i : Fin n => if i = a then f i else 𝟎) =
      finSum (fun i : Fin n => if i = a then f a else 𝟎) := by
    apply finSum_congr
    intro i
    by_cases hi : i = a
    · subst hi; simp
    · simp [hi]
  rw [h, finSum_ite_eq]

theorem finSum_fiber_partition {n m : Nat} (π : Fin n → Fin m) (f : Fin n → K) :
    finSum (fun ω : Fin m => finSum (fun σ : Fin n => if π σ = ω then f σ else 𝟎)) = finSum f := by
  rw [finSum_swap]
  apply finSum_congr
  intro σ
  have h : finSum (fun ω : Fin m => if π σ = ω then f σ else 𝟎) =
      finSum (fun ω : Fin m => if ω = π σ then f σ else 𝟎) := by
    apply finSum_congr
    intro ω
    by_cases h1 : ω = π σ
    · subst h1; simp
    · have h2 : π σ ≠ ω := fun h => h1 h.symm
      simp [h1, h2]
  rw [h, finSum_ite_eq (π σ) (f σ)]

theorem finSum_ite_two {n : Nat} {a b : Fin n} (hab : a ≠ b) (ca cb : K) :
    finSum (fun i : Fin n => if i = a then ca else if i = b then cb else 𝟎) = ca +ₖ cb := by
  have hsplit : ∀ i : Fin n,
      (if i = a then ca else if i = b then cb else 𝟎) =
        (if i = a then ca else 𝟎) +ₖ (if i = b then cb else 𝟎) := by
    intro i
    by_cases ha : i = a
    · subst ha
      simp [hab, add_zero]
    · by_cases hb : i = b
      · subst hb
        simp [ha, OrderedField.zero_add]
      · simp [ha, hb, OrderedField.zero_add]
  rw [finSum_congr hsplit, finSum_add, finSum_ite_eq, finSum_ite_eq]

/-! ## Section 2: Quadratic Stochastic Operators, Volterra QSOs, and Reducibility -/

def IsSimplex {n : Nat} (x : Fin n → K) : Prop :=
  (∀ i, 𝟎 ≼ x i) ∧ finSum x = 𝟏

def basisVec {n : Nat} (a : Fin n) : Fin n → K :=
  fun i => if i = a then 𝟏 else 𝟎

theorem basisVec_isSimplex {n : Nat} (a : Fin n) : IsSimplex (basisVec (K := K) a) := by
  constructor
  · intro i
    unfold basisVec
    by_cases h : i = a
    · simp [h, zero_le_one]
    · simp [h, OrderedField.le_refl]
  · unfold basisVec
    exact finSum_ite_eq a 𝟏

def midpointVec {n : Nat} (a b : Fin n) : Fin n → K :=
  fun i => half *ₖ (basisVec a i +ₖ basisVec b i)

theorem midpointVec_isSimplex {n : Nat} (a b : Fin n) :
    IsSimplex (midpointVec (K := K) a b) := by
  have ha := basisVec_isSimplex (K := K) a
  have hb := basisVec_isSimplex (K := K) b
  constructor
  · intro i
    unfold midpointVec
    exact OrderedField.mul_nonneg _ _ zero_le_half (add_nonneg (ha.1 i) (hb.1 i))
  · unfold midpointVec
    rw [finSum_mul_left, finSum_add, ha.2, hb.2]
    exact half_mul_two

def IsQSO {n : Nat} (P : Fin n → Fin n → Fin n → K) : Prop :=
  (∀ i j k, 𝟎 ≼ P i j k) ∧
  (∀ i j k, P i j k = P j i k) ∧
  (∀ i j, finSum (P i j) = 𝟏)

def IsVolterra {n : Nat} (P : Fin n → Fin n → Fin n → K) : Prop :=
  ∀ i j k, k ≠ i → k ≠ j → P i j k = 𝟎

def IsSkewBound {m : Nat} (A : Fin m → Fin m → K) : Prop :=
  (∀ a b, A a b = ⊖(A b a)) ∧
  (∀ a b, (⊖(𝟏 : K)) ≼ A a b ∧ A a b ≼ 𝟏)

theorem skew_diag_zero {m : Nat} {A : Fin m → Fin m → K} (hA : IsSkewBound A) (a : Fin m) :
    A a a = 𝟎 := by
  apply eq_zero_of_add_self_eq_zero
  have h := hA.1 a a
  calc A a a +ₖ A a a = A a a +ₖ (⊖(A a a)) := by conv => lhs; rhs; rw [h]
    _ = 𝟎 := add_right_neg _

def applyQSO {n : Nat} (P : Fin n → Fin n → Fin n → K) (x : Fin n → K) : Fin n → K :=
  fun k => finSum (fun i => finSum (fun j => P i j k *ₖ (x i *ₖ x j)))

theorem applyQSO_isSimplex {n : Nat} {P : Fin n → Fin n → Fin n → K} (hP : IsQSO P)
    {x : Fin n → K} (hx : IsSimplex x) : IsSimplex (applyQSO P x) := by
  constructor
  · intro k
    unfold applyQSO
    apply finSum_nonneg
    intro i
    apply finSum_nonneg
    intro j
    exact OrderedField.mul_nonneg _ _ (hP.1 i j k) (OrderedField.mul_nonneg _ _ (hx.1 i) (hx.1 j))
  · unfold applyQSO
    rw [finSum_swap]
    have h1 : finSum (fun i => finSum (fun k => finSum (fun j => P i j k *ₖ (x i *ₖ x j)))) =
        finSum (fun i => finSum (fun j => finSum (fun k => P i j k *ₖ (x i *ₖ x j)))) := by
      apply finSum_congr; intro i; exact finSum_swap _
    rw [h1]
    have h2 : finSum (fun i => finSum (fun j => finSum (fun k => P i j k *ₖ (x i *ₖ x j)))) =
        finSum (fun i => finSum (fun j => x i *ₖ x j)) := by
      apply finSum_congr; intro i
      apply finSum_congr; intro j
      rw [finSum_mul_right, hP.2.2 i j, OrderedField.one_mul]
    rw [h2]
    have h3 : finSum (fun i => finSum (fun j => x i *ₖ x j)) =
        finSum (fun i => x i *ₖ finSum x) := by
      apply finSum_congr; intro i; exact finSum_mul_left (x i) x
    rw [h3, hx.2]
    rw [finSum_congr (fun i => mul_one (x i)), hx.2]

def marginal {n m : Nat} (π : Fin n → Fin m) (x : Fin n → K) : Fin m → K :=
  fun ω => finSum (fun σ => if π σ = ω then x σ else 𝟎)

theorem marginal_isSimplex {n m : Nat} (π : Fin n → Fin m) {x : Fin n → K} (hx : IsSimplex x) :
    IsSimplex (marginal π x) := by
  constructor
  · intro ω
    unfold marginal
    apply finSum_nonneg
    intro σ
    by_cases h : π σ = ω
    · simp [h, hx.1 σ]
    · simp [h, OrderedField.le_refl]
  · unfold marginal
    rw [finSum_fiber_partition, hx.2]

def volterraTensor {m : Nat} (A : Fin m → Fin m → K) : Fin m → Fin m → Fin m → K :=
  fun a b ω =>
    if a = b then
      (if ω = a then 𝟏 else 𝟎)
    else
      if ω = a then half *ₖ (𝟏 +ₖ A a b)
      else if ω = b then half *ₖ (𝟏 -ₖ A a b)
      else 𝟎

theorem volterraTensor_isQSO {m : Nat} {A : Fin m → Fin m → K} (hA : IsSkewBound A) :
    IsQSO (volterraTensor A) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b ω
    unfold volterraTensor
    by_cases hab : a = b
    · simp only [hab, ↓reduceIte]
      by_cases hω : ω = b
      · simp [hω, zero_le_one]
      · simp [hω, OrderedField.le_refl]
    · simp only [hab, ↓reduceIte]
      by_cases hωa : ω = a
      · simp only [hωa, ↓reduceIte]
        exact half_one_add_nonneg (hA.2 a b).1
      · simp only [hωa, ↓reduceIte]
        by_cases hωb : ω = b
        · simp only [hωb, ↓reduceIte]
          exact half_one_sub_nonneg (hA.2 a b).2
        · simp [hωb, OrderedField.le_refl]
  · intro a b ω
    unfold volterraTensor
    by_cases hab : a = b
    · subst hab; simp
    · have hba : b ≠ a := fun h => hab h.symm
      simp only [hab, hba, ↓reduceIte]
      by_cases hωa : ω = a
      · rw [hωa]
        simp only [hab, ↓reduceIte]
        unfold sub
        rw [hA.1 a b]
      · simp only [hωa, ↓reduceIte]
        by_cases hωb : ω = b
        · rw [hωb]
          simp only [↓reduceIte]
          unfold sub
          rw [hA.1 b a]
        · simp [hωb]
  · intro a b
    unfold volterraTensor
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte]
      exact finSum_ite_eq a 𝟏
    · simp only [hab, ↓reduceIte]
      rw [finSum_ite_two hab]
      exact half_one_add_add_half_one_sub (A a b)

theorem volterraTensor_isVolterra {m : Nat} (A : Fin m → Fin m → K) :
    IsVolterra (volterraTensor A) := by
  intro a b ω hωa hωb
  unfold volterraTensor
  by_cases hab : a = b
  · subst hab; simp [hωa]
  · simp [hab, hωa, hωb]

def IsSurjective {n m : Nat} (π : Fin n → Fin m) : Prop :=
  ∀ ω : Fin m, ∃ σ : Fin n, π σ = ω

def IsReducibleToVolterra {n q : Nat} {m : Fin q → Nat}
    (P : Fin n → Fin n → Fin n → K) (π : ∀ r : Fin q, Fin n → Fin (m r)) : Prop :=
  ∀ r : Fin q, ∃ R : Fin (m r) → Fin (m r) → Fin (m r) → K,
    IsQSO R ∧ IsVolterra R ∧
    ∀ x : Fin n → K, IsSimplex x →
      ∀ ω : Fin (m r), marginal (π r) (applyQSO P x) ω = applyQSO R (marginal (π r) x) ω

def SatisfiesVolterraReductionCriteria {n q : Nat} {m : Fin q → Nat}
    (P : Fin n → Fin n → Fin n → K) (π : ∀ r : Fin q, Fin n → Fin (m r)) : Prop :=
  (∀ r φ ψ σ, π r σ ≠ π r φ → π r σ ≠ π r ψ → P φ ψ σ = 𝟎) ∧
  (∀ r, ∃ A : Fin (m r) → Fin (m r) → K,
    IsSkewBound A ∧
    ∀ φ ψ, π r φ ≠ π r ψ →
      finSum (fun σ => if π r σ = π r φ then P φ ψ σ else 𝟎) =
        half *ₖ (𝟏 +ₖ A (π r φ) (π r ψ)))

/-! ## Section 3: Theorem A — Exact Characterization & Uniqueness -/

theorem applyQSO_basisVec {n : Nat} (P : Fin n → Fin n → Fin n → K) (φ k : Fin n) :
    applyQSO P (basisVec (K := K) φ) k = P φ φ k := by
  unfold applyQSO basisVec
  have h1 : finSum (fun i => finSum (fun j => P i j k *ₖ ((if i = φ then 𝟏 else 𝟎) *ₖ (if j = φ then 𝟏 else 𝟎)))) =
      finSum (fun i => if i = φ then finSum (fun j => if j = φ then P i j k else 𝟎) else 𝟎) := by
    apply finSum_congr
    intro i
    by_cases hi : i = φ
    · simp only [hi, ↓reduceIte, OrderedField.one_mul]
      apply finSum_congr
      intro j
      by_cases hj : j = φ
      · simp [hj, mul_one]
      · simp [hj, mul_zero]
    · simp only [hi, ↓reduceIte, zero_mul, mul_zero]
      exact finSum_zero
  rw [h1]
  rw [finSum_ite_eq_apply φ (fun i => finSum (fun j => if j = φ then P i j k else 𝟎))]
  exact finSum_ite_eq_apply φ (fun j => P φ j k)

theorem marginal_basisVec {n m : Nat} (π : Fin n → Fin m) (φ : Fin n) (ω : Fin m) :
    marginal π (basisVec (K := K) φ) ω = basisVec (π φ) ω := by
  unfold marginal basisVec
  have h : finSum (fun σ => if π σ = ω then (if σ = φ then 𝟏 else 𝟎) else 𝟎) =
      finSum (fun σ => if σ = φ then (if π φ = ω then 𝟏 else 𝟎) else 𝟎) := by
    apply finSum_congr
    intro σ
    by_cases hσ : σ = φ
    · subst hσ; simp
    · simp [hσ]
  rw [h, finSum_ite_eq]
  by_cases h1 : ω = π φ
  · subst h1; simp
  · have h2 : π φ ≠ ω := fun h => h1 h.symm
    simp [h1, h2]

theorem applyQSO_midpoint_symm {n : Nat} {P : Fin n → Fin n → Fin n → K} (hP : IsQSO P)
    (φ ψ k : Fin n) :
    applyQSO P (midpointVec (K := K) φ ψ) k =
      (half *ₖ half) *ₖ ((P φ φ k +ₖ P ψ ψ k) +ₖ (two *ₖ P φ ψ k)) := by
  unfold applyQSO midpointVec
  have hterm : ∀ i j : Fin n,
      P i j k *ₖ ((half *ₖ (basisVec φ i +ₖ basisVec ψ i)) *ₖ (half *ₖ (basisVec φ j +ₖ basisVec ψ j))) =
        (half *ₖ half) *ₖ (P i j k *ₖ ((basisVec φ i +ₖ basisVec ψ i) *ₖ (basisVec φ j +ₖ basisVec ψ j))) := by
    intro i j
    let bi := basisVec (K := K) φ i +ₖ basisVec ψ i
    let bj := basisVec (K := K) φ j +ₖ basisVec ψ j
    change P i j k *ₖ ((half *ₖ bi) *ₖ (half *ₖ bj)) = (half *ₖ half) *ₖ (P i j k *ₖ (bi *ₖ bj))
    calc P i j k *ₖ ((half *ₖ bi) *ₖ (half *ₖ bj))
        = P i j k *ₖ ((half *ₖ half) *ₖ (bi *ₖ bj)) := by
            congr 1
            rw [OrderedField.mul_assoc half bi (half *ₖ bj),
                ← OrderedField.mul_assoc bi half bj,
                OrderedField.mul_comm bi half,
                OrderedField.mul_assoc half bi bj,
                ← OrderedField.mul_assoc half half (bi *ₖ bj)]
      _ = (P i j k *ₖ (half *ₖ half)) *ₖ (bi *ₖ bj) := (OrderedField.mul_assoc _ _ _).symm
      _ = ((half *ₖ half) *ₖ P i j k) *ₖ (bi *ₖ bj) := by rw [OrderedField.mul_comm (P i j k)]
      _ = (half *ₖ half) *ₖ (P i j k *ₖ (bi *ₖ bj)) := OrderedField.mul_assoc _ _ _
  rw [finSum_congr (fun i => finSum_congr (fun j => hterm i j))]
  rw [finSum_congr (fun i => finSum_mul_left (half *ₖ half) _), finSum_mul_left]
  congr 1
  have hexpand : ∀ i j : Fin n,
      P i j k *ₖ ((basisVec φ i +ₖ basisVec ψ i) *ₖ (basisVec φ j +ₖ basisVec ψ j)) =
        (P i j k *ₖ (basisVec φ i *ₖ basisVec φ j) +ₖ P i j k *ₖ (basisVec ψ i *ₖ basisVec ψ j)) +ₖ
        (P i j k *ₖ (basisVec φ i *ₖ basisVec ψ j) +ₖ P i j k *ₖ (basisVec ψ i *ₖ basisVec φ j)) := by
    intro i j
    let a := basisVec (K := K) φ i
    let b := basisVec (K := K) ψ i
    let c := basisVec (K := K) φ j
    let d := basisVec (K := K) ψ j
    change P i j k *ₖ ((a +ₖ b) *ₖ (c +ₖ d)) =
      (P i j k *ₖ (a *ₖ c) +ₖ P i j k *ₖ (b *ₖ d)) +ₖ (P i j k *ₖ (a *ₖ d) +ₖ P i j k *ₖ (b *ₖ c))
    have h1 : (a +ₖ b) *ₖ (c +ₖ d) = ((a *ₖ c) +ₖ (b *ₖ d)) +ₖ ((a *ₖ d) +ₖ (b *ₖ c)) := by
      rw [right_distrib, OrderedField.left_distrib, OrderedField.left_distrib]
      calc ((a *ₖ c) +ₖ (a *ₖ d)) +ₖ ((b *ₖ c) +ₖ (b *ₖ d))
          = (a *ₖ c) +ₖ ((a *ₖ d) +ₖ ((b *ₖ c) +ₖ (b *ₖ d))) := OrderedField.add_assoc _ _ _
        _ = (a *ₖ c) +ₖ ((b *ₖ d) +ₖ ((a *ₖ d) +ₖ (b *ₖ c))) := by
            congr 1
            rw [← OrderedField.add_assoc (a *ₖ d) (b *ₖ c) (b *ₖ d),
                OrderedField.add_comm ((a *ₖ d) +ₖ (b *ₖ c)) (b *ₖ d)]
        _ = ((a *ₖ c) +ₖ (b *ₖ d)) +ₖ ((a *ₖ d) +ₖ (b *ₖ c)) := (OrderedField.add_assoc _ _ _).symm
    rw [h1, OrderedField.left_distrib, OrderedField.left_distrib, OrderedField.left_distrib]
  rw [finSum_congr (fun i => finSum_congr (fun j => hexpand i j))]
  have hsplit : ∀ f1 f2 f3 f4 : Fin n → Fin n → K,
      finSum (fun i => finSum (fun j => (f1 i j +ₖ f2 i j) +ₖ (f3 i j +ₖ f4 i j))) =
        (finSum (fun i => finSum (fun j => f1 i j)) +ₖ finSum (fun i => finSum (fun j => f2 i j))) +ₖ
        (finSum (fun i => finSum (fun j => f3 i j)) +ₖ finSum (fun i => finSum (fun j => f4 i j))) := by
    intro f1 f2 f3 f4
    rw [finSum_congr (fun i => by rw [finSum_add, finSum_add, finSum_add]),
        finSum_add, finSum_add, finSum_add]
  rw [hsplit]
  have hsingle : ∀ u v : Fin n,
      finSum (fun i => finSum (fun j => P i j k *ₖ (basisVec u i *ₖ basisVec v j))) = P u v k := by
    intro u v
    have h1 : finSum (fun i => finSum (fun j => P i j k *ₖ (basisVec u i *ₖ basisVec v j))) =
        finSum (fun i => if i = u then finSum (fun j => if j = v then P i j k else 𝟎) else 𝟎) := by
      apply finSum_congr
      intro i
      unfold basisVec
      by_cases hi : i = u
      · simp only [hi, ↓reduceIte, OrderedField.one_mul]
        apply finSum_congr
        intro j
        by_cases hj : j = v
        · simp [hj, mul_one]
        · simp [hj, mul_zero]
      · simp only [hi, ↓reduceIte, zero_mul, mul_zero]
        exact finSum_zero
    rw [h1]
    rw [finSum_ite_eq_apply u (fun i => finSum (fun j => if j = v then P i j k else 𝟎))]
    exact finSum_ite_eq_apply v (fun j => P u j k)
  rw [hsingle φ φ, hsingle ψ ψ, hsingle φ ψ, hsingle ψ φ, hP.2.1 ψ φ k]
  congr 1
  unfold two
  rw [right_distrib, OrderedField.one_mul]

theorem marginal_midpointVec {n m : Nat} (π : Fin n → Fin m) (φ ψ : Fin n) (ω : Fin m) :
    marginal π (midpointVec (K := K) φ ψ) ω = midpointVec (π φ) (π ψ) ω := by
  unfold marginal midpointVec
  have h : finSum (fun σ => if π σ = ω then half *ₖ (basisVec φ σ +ₖ basisVec ψ σ) else 𝟎) =
      half *ₖ (finSum (fun σ => if π σ = ω then basisVec φ σ else 𝟎) +ₖ
              finSum (fun σ => if π σ = ω then basisVec ψ σ else 𝟎)) := by
    rw [← finSum_add, ← finSum_mul_left]
    apply finSum_congr
    intro σ
    by_cases h1 : π σ = ω
    · simp [h1]
    · simp [h1, OrderedField.zero_add, mul_zero]
  rw [h]
  have hφ : finSum (fun σ => if π σ = ω then basisVec (K := K) φ σ else 𝟎) = basisVec (π φ) ω :=
    marginal_basisVec π φ ω
  have hψ : finSum (fun σ => if π σ = ω then basisVec (K := K) ψ σ else 𝟎) = basisVec (π ψ) ω :=
    marginal_basisVec π ψ ω
  rw [hφ, hψ]

theorem lumped_coeff_eq_of_semiconj {n m : Nat}
    {P : Fin n → Fin n → Fin n → K} {R : Fin m → Fin m → Fin m → K}
    (hP : IsQSO P) (hR : IsQSO R) (π : Fin n → Fin m)
    (hsemi : ∀ x : Fin n → K, IsSimplex x → ∀ ω : Fin m,
      marginal π (applyQSO P x) ω = applyQSO R (marginal π x) ω)
    (φ ψ : Fin n) (ω : Fin m) :
    finSum (fun σ => if π σ = ω then P φ ψ σ else 𝟎) = R (π φ) (π ψ) ω := by
  have hdiag : ∀ u : Fin n,
      finSum (fun σ => if π σ = ω then P u u σ else 𝟎) = R (π u) (π u) ω := by
    intro u
    have h := hsemi (basisVec u) (basisVec_isSimplex u) ω
    have hL : marginal π (applyQSO P (basisVec u)) ω =
        finSum (fun σ => if π σ = ω then P u u σ else 𝟎) := by
      unfold marginal
      apply finSum_congr
      intro σ
      rw [applyQSO_basisVec]
    have hR' : applyQSO R (marginal π (basisVec u)) ω = R (π u) (π u) ω := by
      have hm : marginal π (basisVec (K := K) u) = basisVec (π u) :=
        funext (marginal_basisVec π u)
      rw [hm, applyQSO_basisVec]
    rw [hL, hR'] at h
    exact h
  have hmid := hsemi (midpointVec φ ψ) (midpointVec_isSimplex φ ψ) ω
  have hL : marginal π (applyQSO P (midpointVec φ ψ)) ω =
      (half *ₖ half) *ₖ
        ((finSum (fun σ => if π σ = ω then P φ φ σ else 𝟎) +ₖ
          finSum (fun σ => if π σ = ω then P ψ ψ σ else 𝟎)) +ₖ
         (two *ₖ finSum (fun σ => if π σ = ω then P φ ψ σ else 𝟎))) := by
    unfold marginal
    have h1 : finSum (fun σ => if π σ = ω then applyQSO P (midpointVec φ ψ) σ else 𝟎) =
        finSum (fun σ => (half *ₖ half) *ₖ
          (((if π σ = ω then P φ φ σ else 𝟎) +ₖ (if π σ = ω then P ψ ψ σ else 𝟎)) +ₖ
           (two *ₖ (if π σ = ω then P φ ψ σ else 𝟎)))) := by
      apply finSum_congr
      intro σ
      by_cases hσ : π σ = ω
      · simp only [hσ, ↓reduceIte]
        exact applyQSO_midpoint_symm hP φ ψ σ
      · simp only [hσ, ↓reduceIte, OrderedField.zero_add, mul_zero]
    rw [h1, finSum_mul_left, finSum_add, finSum_add, finSum_mul_left]
  have hR' : applyQSO R (marginal π (midpointVec φ ψ)) ω =
      (half *ₖ half) *ₖ ((R (π φ) (π φ) ω +ₖ R (π ψ) (π ψ) ω) +ₖ (two *ₖ R (π φ) (π ψ) ω)) := by
    have hm : marginal π (midpointVec (K := K) φ ψ) = midpointVec (π φ) (π ψ) :=
      funext (marginal_midpointVec π φ ψ)
    rw [hm]
    exact applyQSO_midpoint_symm hR (π φ) (π ψ) ω
  rw [hL, hR', hdiag φ, hdiag ψ] at hmid
  have hhh : (half : K) *ₖ half ≠ 𝟎 := by
    intro h0
    have h1 := congrArg (fun x => (two *ₖ two) *ₖ x) h0
    rw [mul_zero] at h1
    have h2 : (two *ₖ two) *ₖ (half *ₖ half) = (𝟏 : K) := by
      calc (two *ₖ two) *ₖ (half *ₖ half)
          = ((two *ₖ two) *ₖ half) *ₖ half := (OrderedField.mul_assoc _ _ _).symm
        _ = (two *ₖ (two *ₖ half)) *ₖ half := by rw [OrderedField.mul_assoc two two half]
        _ = (two *ₖ 𝟏) *ₖ half := by rw [two_mul_half]
        _ = two *ₖ half := by rw [mul_one]
        _ = 𝟏 := two_mul_half
    rw [h2] at h1
    exact OrderedField.zero_ne_one h1.symm
  have h2 := mul_left_cancel_of_ne_zero hhh hmid
  have h3 := add_left_cancel h2
  exact mul_left_cancel_of_ne_zero two_ne_zero h3

theorem semiconj_of_lumped_coeff_eq {n m : Nat}
    {P : Fin n → Fin n → Fin n → K} {R : Fin m → Fin m → Fin m → K}
    (π : Fin n → Fin m)
    (hlump : ∀ φ ψ ω, finSum (fun σ => if π σ = ω then P φ ψ σ else 𝟎) = R (π φ) (π ψ) ω)
    (x : Fin n → K) (ω : Fin m) :
    marginal π (applyQSO P x) ω = applyQSO R (marginal π x) ω := by
  unfold marginal applyQSO
  have hL : finSum (fun σ => if π σ = ω then finSum (fun i => finSum (fun j => P i j σ *ₖ (x i *ₖ x j))) else 𝟎) =
      finSum (fun i => finSum (fun j => R (π i) (π j) ω *ₖ (x i *ₖ x j))) := by
    have h1 : finSum (fun σ => if π σ = ω then finSum (fun i => finSum (fun j => P i j σ *ₖ (x i *ₖ x j))) else 𝟎) =
        finSum (fun σ => finSum (fun i => finSum (fun j => (if π σ = ω then P i j σ else 𝟎) *ₖ (x i *ₖ x j)))) := by
      apply finSum_congr
      intro σ
      by_cases hσ : π σ = ω
      · simp [hσ]
      · simp only [hσ, ↓reduceIte, zero_mul]
        rw [finSum_congr (fun _ => finSum_zero), finSum_zero]
    rw [h1, finSum_swap]
    apply finSum_congr
    intro i
    rw [finSum_swap]
    apply finSum_congr
    intro j
    rw [finSum_mul_right, hlump i j ω]
  rw [hL]
  symm
  have hR1 : finSum (fun a => finSum (fun b =>
      R a b ω *ₖ (finSum (fun i => if π i = a then x i else 𝟎) *ₖ
                 finSum (fun j => if π j = b then x j else 𝟎)))) =
      finSum (fun a => finSum (fun b =>
        finSum (fun i => finSum (fun j =>
          R a b ω *ₖ ((if π i = a then x i else 𝟎) *ₖ (if π j = b then x j else 𝟎)))))) := by
    apply finSum_congr; intro a
    apply finSum_congr; intro b
    rw [← finSum_mul_right]
    have hinner : ∀ i : Fin n,
        (if π i = a then x i else 𝟎) *ₖ finSum (fun j => if π j = b then x j else 𝟎) =
          finSum (fun j => (if π i = a then x i else 𝟎) *ₖ (if π j = b then x j else 𝟎)) := by
      intro i; exact (finSum_mul_left _ _).symm
    rw [finSum_congr hinner]
    rw [← finSum_mul_left]
    apply finSum_congr; intro i
    exact (finSum_mul_left _ _).symm
  rw [hR1]
  -- Swap sums to bring i, j outside and collapse a = π i, b = π j
  have hswap1 : finSum (fun a => finSum (fun b =>
      finSum (fun i => finSum (fun j =>
        R a b ω *ₖ ((if π i = a then x i else 𝟎) *ₖ (if π j = b then x j else 𝟎)))))) =
      finSum (fun a => finSum (fun i => finSum (fun b => finSum (fun j =>
        R a b ω *ₖ ((if π i = a then x i else 𝟎) *ₖ (if π j = b then x j else 𝟎)))))) := by
    apply finSum_congr; intro a; exact finSum_swap _
  rw [hswap1, finSum_swap]
  apply finSum_congr; intro i
  have hswap2 : finSum (fun a => finSum (fun b => finSum (fun j =>
      R a b ω *ₖ ((if π i = a then x i else 𝟎) *ₖ (if π j = b then x j else 𝟎))))) =
      finSum (fun a => finSum (fun j => finSum (fun b =>
        R a b ω *ₖ ((if π i = a then x i else 𝟎) *ₖ (if π j = b then x j else 𝟎))))) := by
    apply finSum_congr; intro a; exact finSum_swap _
  rw [hswap2, finSum_swap]
  apply finSum_congr; intro j
  have hcollapse : ∀ a : Fin m,
      finSum (fun b => R a b ω *ₖ ((if π i = a then x i else 𝟎) *ₖ (if π j = b then x j else 𝟎))) =
        if a = π i then R a (π j) ω *ₖ (x i *ₖ x j) else 𝟎 := by
    intro a
    by_cases ha : a = π i
    · subst ha
      simp only [↓reduceIte]
      have hjb : finSum (fun b => R (π i) b ω *ₖ (x i *ₖ (if π j = b then x j else 𝟎))) =
          finSum (fun b => if b = π j then R (π i) b ω *ₖ (x i *ₖ x j) else 𝟎) := by
        apply finSum_congr; intro b
        by_cases hb : b = π j
        · subst hb; simp
        · have hb' : π j ≠ b := fun h => hb h.symm
          simp [hb, hb', mul_zero]
      rw [hjb, finSum_ite_eq_apply (π j) (fun b => R (π i) b ω *ₖ (x i *ₖ x j))]
    · have ha' : π i ≠ a := fun h => ha h.symm
      simp only [ha, ha', ↓reduceIte, zero_mul, mul_zero]
      exact finSum_zero
  rw [finSum_congr hcollapse, finSum_ite_eq_apply (π i) (fun a => R a (π j) ω *ₖ (x i *ₖ x j))]

/-- Theorem A (Part 1): Exact Necessary and Sufficient Characterization of Reducibility
    to `q` Volterra QSOs along arbitrary surjections `π : ∀ r, Fin n → Fin (m r)`. -/
theorem theorem_A_reducible_iff {n q : Nat} {m : Fin q → Nat}
    {P : Fin n → Fin n → Fin n → K} (hP : IsQSO P)
    (π : ∀ r : Fin q, Fin n → Fin (m r)) :
    IsReducibleToVolterra P π ↔ SatisfiesVolterraReductionCriteria P π := by
  constructor
  · intro hred
    constructor
    · intro r φ ψ σ hσφ hσψ
      obtain ⟨R, hRQSO, hRVol, hsemi⟩ := hred r
      have hlump := lumped_coeff_eq_of_semiconj hP hRQSO (π r) hsemi φ ψ (π r σ)
      have hR0 : R (π r φ) (π r ψ) (π r σ) = 𝟎 := hRVol (π r φ) (π r ψ) (π r σ) hσφ hσψ
      rw [hR0] at hlump
      have hnn : ∀ τ : Fin n, 𝟎 ≼ (if π r τ = π r σ then P φ ψ τ else 𝟎) := by
        intro τ
        by_cases h : π r τ = π r σ
        · simp [h, hP.1 φ ψ τ]
        · simp [h, OrderedField.le_refl]
      have hall := (finSum_eq_zero_iff hnn).mp hlump σ
      simp at hall
      exact hall
    · intro r
      obtain ⟨R, hRQSO, hRVol, hsemi⟩ := hred r
      let A : Fin (m r) → Fin (m r) → K :=
        fun a b => if a = b then 𝟎 else (two *ₖ R a b a) -ₖ 𝟏
      refine ⟨A, ?_, ?_⟩
      · constructor
        · intro a b
          dsimp only [A]
          by_cases hab : a = b
          · subst hab; simp [neg_zero]
          · have hba : b ≠ a := fun h => hab h.symm
            simp only [hab, hba, ↓reduceIte]
            have hsum1 : R a b a +ₖ R a b b = 𝟏 := by
              have hs := hRQSO.2.2 a b
              have hcongr : finSum (R a b) =
                  finSum (fun ω => if ω = a then R a b a else if ω = b then R a b b else 𝟎) := by
                apply finSum_congr; intro ω
                by_cases hωa : ω = a
                · subst hωa; simp
                · by_cases hωb : ω = b
                  · subst hωb; simp [hωa]
                  · simp [hωa, hωb, hRVol a b ω hωa hωb]
              rw [hcongr, finSum_ite_two hab] at hs
              exact hs
            have hsym : R b a b = R a b b := hRQSO.2.1 b a b
            rw [hsym]
            symm
            apply neg_eq_of_add_eq_zero
            -- Show ((2*R a b b - 1) + (2*R a b a - 1)) = 0
            rw [OrderedField.add_comm]
            unfold sub
            have h2 : (two *ₖ R a b a +ₖ ⊖𝟏) +ₖ (two *ₖ R a b b +ₖ ⊖𝟏) =
                (two *ₖ (R a b a +ₖ R a b b)) +ₖ ⊖(𝟏 +ₖ 𝟏) := by
              rw [OrderedField.left_distrib, neg_add]
              calc (two *ₖ R a b a +ₖ ⊖𝟏) +ₖ (two *ₖ R a b b +ₖ ⊖𝟏)
                  = two *ₖ R a b a +ₖ ((⊖𝟏) +ₖ (two *ₖ R a b b +ₖ ⊖𝟏)) := OrderedField.add_assoc _ _ _
                _ = two *ₖ R a b a +ₖ (two *ₖ R a b b +ₖ ((⊖𝟏) +ₖ (⊖𝟏))) := by
                    congr 1
                    rw [← OrderedField.add_assoc, OrderedField.add_comm (⊖𝟏) (two *ₖ R a b b),
                        OrderedField.add_assoc]
                _ = (two *ₖ R a b a +ₖ two *ₖ R a b b) +ₖ ((⊖𝟏) +ₖ (⊖𝟏)) :=
                    (OrderedField.add_assoc _ _ _).symm
            rw [h2, hsum1, mul_one]
            exact add_right_neg two
        · intro a b
          dsimp only [A]
          by_cases hab : a = b
          · simp only [hab, ↓reduceIte]
            refine ⟨?_, zero_le_one⟩
            have h := neg_le_neg (zero_le_one (K := K))
            rw [neg_zero] at h
            exact h
          · simp only [hab, ↓reduceIte]
            have h0 : 𝟎 ≼ R a b a := hRQSO.1 a b a
            have h1 : R a b a ≼ 𝟏 := by
              have hs := hRQSO.2.2 a b
              have hcongr : finSum (R a b) =
                  finSum (fun ω => if ω = a then R a b a else if ω = b then R a b b else 𝟎) := by
                apply finSum_congr; intro ω
                by_cases hωa : ω = a
                · subst hωa; simp
                · by_cases hωb : ω = b
                  · subst hωb; simp [hωa]
                  · simp [hωa, hωb, hRVol a b ω hωa hωb]
              rw [hcongr, finSum_ite_two hab] at hs
              have hle := OrderedField.add_le_add_left 𝟎 (R a b b) (R a b a) (hRQSO.1 a b b)
              rw [add_zero, hs] at hle
              exact hle
            constructor
            · have h20 : 𝟎 ≼ two *ₖ R a b a := OrderedField.mul_nonneg _ _ zero_lt_two.1 h0
              have h3 := add_le_add_right (⊖(𝟏 : K)) h20
              rw [OrderedField.zero_add] at h3
              exact h3
            · have h21 : two *ₖ R a b a ≼ two := by
                have h := mul_le_mul_of_nonneg_left zero_lt_two.1 h1
                rw [mul_one] at h; exact h
              have h3 := add_le_add_right (⊖(𝟏 : K)) h21
              have h2sub1 : (two : K) +ₖ (⊖𝟏) = 𝟏 := by
                unfold two; rw [OrderedField.add_assoc, add_right_neg, add_zero]
              rw [h2sub1] at h3
              exact h3
      · intro φ ψ hne
        have hlump := lumped_coeff_eq_of_semiconj hP hRQSO (π r) hsemi φ ψ (π r φ)
        rw [hlump]
        dsimp only [A]
        simp only [hne, ↓reduceIte]
        have h : (𝟏 : K) +ₖ ((two *ₖ R (π r φ) (π r ψ) (π r φ)) -ₖ 𝟏) =
            two *ₖ R (π r φ) (π r ψ) (π r φ) := by
          rw [OrderedField.add_comm, sub_add_cancel]
        rw [h, ← OrderedField.mul_assoc, half_mul_two, OrderedField.one_mul]
  · intro ⟨hsupp, hlump⟩ r
    obtain ⟨A, hA, hAlump⟩ := hlump r
    refine ⟨volterraTensor A, volterraTensor_isQSO hA, volterraTensor_isVolterra A, ?_⟩
    intro x _ ω
    apply semiconj_of_lumped_coeff_eq (π r)
    intro φ ψ ω'
    unfold volterraTensor
    by_cases hφψ : π r φ = π r ψ
    · simp only [hφψ, ↓reduceIte]
      by_cases hω' : ω' = π r ψ
      · subst hω'
        simp only [↓reduceIte]
        have htot := hP.2.2 φ ψ
        have hcongr : finSum (P φ ψ) =
            finSum (fun σ => if π r σ = π r ψ then P φ ψ σ else 𝟎) := by
          apply finSum_congr; intro σ
          by_cases hσ : π r σ = π r ψ
          · simp [hσ]
          · have hσφ : π r σ ≠ π r φ := by rw [hφψ]; exact hσ
            simp [hσ, hsupp r φ ψ σ hσφ hσ]
        rw [← hcongr, htot]
      · simp only [hω', ↓reduceIte]
        have hcongr : ∀ σ : Fin n, (if π r σ = ω' then P φ ψ σ else 𝟎) = 𝟎 := by
          intro σ
          by_cases hσ : π r σ = ω'
          · have hσψ : π r σ ≠ π r ψ := by rw [hσ]; exact hω'
            have hσφ : π r σ ≠ π r φ := by rw [hφψ]; exact hσψ
            simp [hσ, hsupp r φ ψ σ hσφ hσψ]
          · simp [hσ]
        rw [finSum_congr hcongr, finSum_zero]
    · simp only [hφψ, ↓reduceIte]
      by_cases hωφ : ω' = π r φ
      · subst hωφ
        simp only [↓reduceIte]
        exact hAlump φ ψ hφψ
      · simp only [hωφ, ↓reduceIte]
        by_cases hωψ : ω' = π r ψ
        · subst hωψ
          simp only [↓reduceIte]
          have hψφ : π r ψ ≠ π r φ := fun h => hφψ h.symm
          have h1 := hAlump ψ φ hψφ
          have hsym : finSum (fun σ => if π r σ = π r ψ then P φ ψ σ else 𝟎) =
              finSum (fun σ => if π r σ = π r ψ then P ψ φ σ else 𝟎) := by
            apply finSum_congr; intro σ
            by_cases hσ : π r σ = π r ψ
            · simp [hσ, hP.2.1 φ ψ σ]
            · simp [hσ]
          rw [hsym, h1]
          unfold sub
          rw [hA.1 (π r ψ) (π r φ)]
        · simp only [hωψ, ↓reduceIte]
          have hcongr : ∀ σ : Fin n, (if π r σ = ω' then P φ ψ σ else 𝟎) = 𝟎 := by
            intro σ
            by_cases hσ : π r σ = ω'
            · have hσφ : π r σ ≠ π r φ := by rw [hσ]; exact hωφ
              have hσψ : π r σ ≠ π r ψ := by rw [hσ]; exact hωψ
              simp [hσ, hsupp r φ ψ σ hσφ hσψ]
            · simp [hσ]
          rw [finSum_congr hcongr, finSum_zero]

/-- Theorem A (Part 2): Uniqueness of the reduced Volterra QSO along any surjection `π_r`. -/
theorem theorem_A_reduced_volterra_unique {n m : Nat}
    {P : Fin n → Fin n → Fin n → K} (hP : IsQSO P)
    (π : Fin n → Fin m) (hsurj : IsSurjective π)
    {R₁ R₂ : Fin m → Fin m → Fin m → K}
    (hR₁ : IsQSO R₁) (hR₂ : IsQSO R₂)
    (hsemi₁ : ∀ x, IsSimplex x → ∀ ω, marginal π (applyQSO P x) ω = applyQSO R₁ (marginal π x) ω)
    (hsemi₂ : ∀ x, IsSimplex x → ∀ ω, marginal π (applyQSO P x) ω = applyQSO R₂ (marginal π x) ω) :
    ∀ a b ω, R₁ a b ω = R₂ a b ω := by
  intro a b ω
  obtain ⟨φ, hφ⟩ := hsurj a
  obtain ⟨ψ, hψ⟩ := hsurj b
  have h1 := lumped_coeff_eq_of_semiconj hP hR₁ π hsemi₁ φ ψ ω
  have h2 := lumped_coeff_eq_of_semiconj hP hR₂ π hsemi₂ φ ψ ω
  rw [hφ, hψ] at h1 h2
  rw [← h1, h2]

/-! ## Section 4: Theorem B — Volterra Rigidity & Exact Non-Volterra Dichotomy -/

def IsProductProjection {n q : Nat} {m : Fin q → Nat}
    (π : ∀ r : Fin q, Fin n → Fin (m r)) : Prop :=
  ∀ f : (∀ r : Fin q, Fin (m r)),
    ∃ σ : Fin n, (∀ r, π r σ = f r) ∧ ∀ τ : Fin n, (∀ r, π r τ = f r) → τ = σ

theorem productProjection_surjective {n q : Nat} {m : Fin q → Nat}
    {π : ∀ r : Fin q, Fin n → Fin (m r)}
    (hprod : IsProductProjection π)
    (hne : ∀ r : Fin q, 0 < m r) (r : Fin q) :
    IsSurjective (π r) := by
  intro ω
  let f : ∀ s : Fin q, Fin (m s) :=
    fun s => if h : s = r then h ▸ ω else ⟨0, hne s⟩
  obtain ⟨σ, hσ, _⟩ := hprod f
  refine ⟨σ, ?_⟩
  have h := hσ r
  dsimp only [f] at h
  simp at h
  exact h

def idQSO {n : Nat} : Fin n → Fin n → Fin n → K :=
  fun i j k =>
    if i = j then (if k = i then 𝟏 else 𝟎)
    else if k = i then half
    else if k = j then half
    else 𝟎

theorem idQSO_isQSO {n : Nat} : IsQSO (idQSO (K := K) (n := n)) := by
  have hzero : IsSkewBound (fun _ _ : Fin n => (𝟎 : K)) := by
    refine ⟨fun _ _ => neg_zero.symm, fun _ _ => ⟨?_, zero_le_one⟩⟩
    have h := neg_le_neg (zero_le_one (K := K))
    rw [neg_zero] at h
    exact h
  have heq : idQSO (K := K) (n := n) = volterraTensor (fun _ _ : Fin n => (𝟎 : K)) := by
    funext i j k
    unfold idQSO volterraTensor
    by_cases hij : i = j
    · simp [hij]
    · simp only [hij, ↓reduceIte, add_zero, sub_zero, mul_one]
  rw [heq]
  exact volterraTensor_isQSO hzero

theorem idQSO_isVolterra {n : Nat} : IsVolterra (idQSO (K := K) (n := n)) := by
  intro i j k hki hkj
  unfold idQSO
  by_cases hij : i = j
  · subst hij; simp [hki]
  · simp [hij, hki, hkj]

theorem idQSO_apply {n : Nat} {x : Fin n → K} (hx : IsSimplex x) (k : Fin n) :
    applyQSO (idQSO (K := K)) x k = x k := by
  unfold applyQSO idQSO
  have hterm : ∀ i j : Fin n,
      (if i = j then (if k = i then 𝟏 else 𝟎)
       else if k = i then half
       else if k = j then half
       else 𝟎) *ₖ (x i *ₖ x j) =
      (if i = k then half *ₖ (x i *ₖ x j) else 𝟎) +ₖ (if j = k then half *ₖ (x i *ₖ x j) else 𝟎) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      by_cases hki : k = i
      · subst hki
        simp only [↓reduceIte, OrderedField.one_mul]
        rw [← right_distrib, half_add_half, OrderedField.one_mul]
      · have hik : i ≠ k := fun h => hki h.symm
        simp [hki, hik, zero_mul, OrderedField.zero_add]
    · by_cases hki : k = i
      · subst hki
        have hjk : j ≠ k := fun h => hij h.symm
        simp [hij, hjk, add_zero]
      · have hik : i ≠ k := fun h => hki h.symm
        by_cases hkj : k = j
        · subst hkj
          simp [hij, hki, OrderedField.zero_add]
        · have hjk : j ≠ k := fun h => hkj h.symm
          simp [hij, hki, hik, hkj, hjk, zero_mul, OrderedField.zero_add]
  rw [finSum_congr (fun i => finSum_congr (fun j => hterm i j))]
  rw [finSum_congr (fun i => finSum_add _ _), finSum_add]
  have h1 : finSum (fun i => finSum (fun j => if i = k then half *ₖ (x i *ₖ x j) else 𝟎)) =
      half *ₖ x k := by
    have hcongr : ∀ i : Fin n,
        finSum (fun j => if i = k then half *ₖ (x i *ₖ x j) else 𝟎) =
          if i = k then half *ₖ x i else 𝟎 := by
      intro i
      by_cases hi : i = k
      · simp only [hi, ↓reduceIte]
        rw [finSum_mul_left, finSum_mul_left, hx.2, mul_one]
      · simp only [hi, ↓reduceIte]
        exact finSum_zero
    rw [finSum_congr hcongr, finSum_ite_eq_apply k (fun i => half *ₖ x i)]
  have h2 : finSum (fun i => finSum (fun j => if j = k then half *ₖ (x i *ₖ x j) else 𝟎)) =
      half *ₖ x k := by
    rw [finSum_swap]
    have hcongr : ∀ j : Fin n,
        finSum (fun i => if j = k then half *ₖ (x i *ₖ x j) else 𝟎) =
          if j = k then half *ₖ x j else 𝟎 := by
      intro j
      by_cases hj : j = k
      · simp only [hj, ↓reduceIte]
        rw [finSum_mul_left, finSum_mul_right, hx.2, OrderedField.one_mul]
      · simp only [hj, ↓reduceIte]
        exact finSum_zero
    rw [finSum_congr hcongr, finSum_ite_eq_apply k (fun j => half *ₖ x j)]
  rw [h1, h2, ← right_distrib, half_add_half, OrderedField.one_mul]

/-- Theorem B (Part 1 — Volterra Rigidity):
    On any product space `E ≅ ∏ r, Ω_r` with at least two nontrivial factors (`|Ω_{r₁}| ≥ 2`,
    `|Ω_{r₂}| ≥ 2`, `r₁ ≠ r₂`), the ONLY Volterra QSO reducible to `q` Volterra QSOs along
    the coordinate projections is the identity QSO `idQSO`. -/
theorem theorem_B_volterra_rigidity {n q : Nat} {m : Fin q → Nat}
    {P : Fin n → Fin n → Fin n → K}
    (hP : IsQSO P) (hVol : IsVolterra P)
    (π : ∀ r : Fin q, Fin n → Fin (m r))
    (hprod : IsProductProjection π)
    (hne : ∀ r : Fin q, 0 < m r)
    (r₁ r₂ : Fin q) (hr12 : r₁ ≠ r₂)
    (hm1 : 2 ≤ m r₁) (hm2 : 2 ≤ m r₂)
    (hred : IsReducibleToVolterra P π) :
    ∀ φ ψ σ, P φ ψ σ = idQSO φ ψ σ := by
  have hcrit := (theorem_A_reducible_iff hP π).mp hred
  -- Helper: if P is Volterra and π r φ ≠ π r ψ, then P φ ψ φ = (1 + A_r(π r φ, π r ψ)) / 2.
  have hvol_marginal : ∀ (r : Fin q) (A : Fin (m r) → Fin (m r) → K),
      (∀ φ ψ, π r φ ≠ π r ψ →
        finSum (fun σ => if π r σ = π r φ then P φ ψ σ else 𝟎) =
          half *ₖ (𝟏 +ₖ A (π r φ) (π r ψ))) →
      ∀ φ ψ, π r φ ≠ π r ψ → P φ ψ φ = half *ₖ (𝟏 +ₖ A (π r φ) (π r ψ)) := by
    intro r A hAlump φ ψ hneφψ
    have h1 := hAlump φ ψ hneφψ
    have hcongr : finSum (fun σ => if π r σ = π r φ then P φ ψ σ else 𝟎) = P φ ψ φ := by
      have h2 : ∀ σ : Fin n,
          (if π r σ = π r φ then P φ ψ σ else 𝟎) = (if σ = φ then P φ ψ σ else 𝟎) := by
        intro σ
        by_cases hσφ : σ = φ
        · subst hσφ; simp
        · by_cases hσψ : σ = ψ
          · rw [hσψ]
            have hne' : π r ψ ≠ π r φ := fun h => hneφψ h.symm
            have hψφ : ψ ≠ φ := fun h => hne' (congrArg (π r) h)
            simp [hne', hψφ]
          · simp [hσφ, hVol φ ψ σ hσφ hσψ]
      rw [finSum_congr h2, finSum_ite_eq_apply φ (P φ ψ)]
    rw [hcongr] at h1
    exact h1
  -- Helper: for any two distinct factors s ≠ t with distinct values a1 ≠ a2 in Ω_s and b1 ≠ b2 in Ω_t,
  -- the corresponding skew entries vanish.
  have hpair_zero : ∀ (s t : Fin q) (hst : s ≠ t)
      (As : Fin (m s) → Fin (m s) → K) (At : Fin (m t) → Fin (m t) → K),
      IsSkewBound As →
      (∀ φ ψ, π s φ ≠ π s ψ →
        finSum (fun σ => if π s σ = π s φ then P φ ψ σ else 𝟎) =
          half *ₖ (𝟏 +ₖ As (π s φ) (π s ψ))) →
      (∀ φ ψ, π t φ ≠ π t ψ →
        finSum (fun σ => if π t σ = π t φ then P φ ψ σ else 𝟎) =
          half *ₖ (𝟏 +ₖ At (π t φ) (π t ψ))) →
      ∀ (a₁ a₂ : Fin (m s)) (b₁ b₂ : Fin (m t)),
        a₁ ≠ a₂ → b₁ ≠ b₂ → As a₁ a₂ = 𝟎 ∧ At b₁ b₂ = 𝟎 := by
    intro s t hst As At hAs hAslump hAtlump a₁ a₂ b₁ b₂ ha hb
    -- Construct φ = (a₁, b₁, 0...), ψ = (a₂, b₂, 0...)
    let fφ : ∀ r : Fin q, Fin (m r) :=
      fun r => if h1 : r = s then h1 ▸ a₁ else if h2 : r = t then h2 ▸ b₁ else ⟨0, hne r⟩
    let fψ : ∀ r : Fin q, Fin (m r) :=
      fun r => if h1 : r = s then h1 ▸ a₂ else if h2 : r = t then h2 ▸ b₂ else ⟨0, hne r⟩
    -- Construct φ' = (a₂, b₁, 0...), ψ' = (a₁, b₂, 0...)
    let fφ' : ∀ r : Fin q, Fin (m r) :=
      fun r => if h1 : r = s then h1 ▸ a₂ else if h2 : r = t then h2 ▸ b₁ else ⟨0, hne r⟩
    let fψ' : ∀ r : Fin q, Fin (m r) :=
      fun r => if h1 : r = s then h1 ▸ a₁ else if h2 : r = t then h2 ▸ b₂ else ⟨0, hne r⟩
    obtain ⟨φ, hφ, _⟩ := hprod fφ
    obtain ⟨ψ, hψ, _⟩ := hprod fψ
    obtain ⟨φ', hφ', _⟩ := hprod fφ'
    obtain ⟨ψ', hψ', _⟩ := hprod fψ'
    have hts : t ≠ s := fun h => hst h.symm
    have hφs : π s φ = a₁ := by have h := hφ s; dsimp [fφ] at h; simp at h; exact h
    have hψs : π s ψ = a₂ := by have h := hψ s; dsimp [fψ] at h; simp at h; exact h
    have hφt : π t φ = b₁ := by have h := hφ t; dsimp [fφ] at h; simp [hts] at h; exact h
    have hψt : π t ψ = b₂ := by have h := hψ t; dsimp [fψ] at h; simp [hts] at h; exact h
    have hφ's : π s φ' = a₂ := by have h := hφ' s; dsimp [fφ'] at h; simp at h; exact h
    have hψ's : π s ψ' = a₁ := by have h := hψ' s; dsimp [fψ'] at h; simp at h; exact h
    have hφ't : π t φ' = b₁ := by have h := hφ' t; dsimp [fφ'] at h; simp [hts] at h; exact h
    have hψ't : π t ψ' = b₂ := by have h := hψ' t; dsimp [fψ'] at h; simp [hts] at h; exact h
    have h1 := hvol_marginal s As hAslump φ ψ (by rw [hφs, hψs]; exact ha)
    have h2 := hvol_marginal t At hAtlump φ ψ (by rw [hφt, hψt]; exact hb)
    rw [hφs, hψs] at h1
    rw [hφt, hψt] at h2
    have heq1 : As a₁ a₂ = At b₁ b₂ := by
      have hh : (half : K) ≠ 𝟎 := by
        intro h0
        have := congrArg (fun x => two *ₖ x) h0
        simp only [two_mul_half, mul_zero] at this
        exact OrderedField.zero_ne_one this.symm
      exact add_left_cancel (mul_left_cancel_of_ne_zero hh (h1.symm.trans h2))
    have h3 := hvol_marginal s As hAslump φ' ψ' (by rw [hφ's, hψ's]; exact fun h => ha h.symm)
    have h4 := hvol_marginal t At hAtlump φ' ψ' (by rw [hφ't, hψ't]; exact hb)
    rw [hφ's, hψ's] at h3
    rw [hφ't, hψ't] at h4
    have heq2 : As a₂ a₁ = At b₁ b₂ := by
      have hh : (half : K) ≠ 𝟎 := by
        intro h0
        have := congrArg (fun x => two *ₖ x) h0
        simp only [two_mul_half, mul_zero] at this
        exact OrderedField.zero_ne_one this.symm
      exact add_left_cancel (mul_left_cancel_of_ne_zero hh (h3.symm.trans h4))
    have hsum0 : As a₁ a₂ +ₖ As a₁ a₂ = 𝟎 := by
      have hneg := hAs.1 a₁ a₂
      have hsame : As a₁ a₂ = As a₂ a₁ := heq1.trans heq2.symm
      calc As a₁ a₂ +ₖ As a₁ a₂
          = As a₁ a₂ +ₖ As a₂ a₁ := by conv => lhs; rhs; rw [hsame]
        _ = (⊖(As a₂ a₁)) +ₖ As a₂ a₁ := by rw [← hneg]
        _ = 𝟎 := OrderedField.add_left_neg _
    have ha0 : As a₁ a₂ = 𝟎 := eq_zero_of_add_self_eq_zero hsum0
    exact ⟨ha0, heq1.symm.trans ha0⟩
  -- Deduce P φ ψ σ = idQSO φ ψ σ for all φ, ψ, σ
  intro φ ψ σ
  unfold idQSO
  by_cases hφψ : φ = ψ
  · subst hφψ
    simp only [↓reduceIte]
    by_cases hσφ : σ = φ
    · rw [hσφ]
      simp only [↓reduceIte]
      have htot := hP.2.2 φ φ
      have hcongr : finSum (P φ φ) = P φ φ φ := by
        have h1 : ∀ τ : Fin n, P φ φ τ = if τ = φ then P φ φ τ else 𝟎 := by
          intro τ
          by_cases h : τ = φ
          · simp [h]
          · simp [h, hVol φ φ τ h h]
        rw [finSum_congr h1, finSum_ite_eq_apply φ (P φ φ)]
      rw [← hcongr, htot]
    · simp only [hσφ, ↓reduceIte]
      exact hVol φ φ σ hσφ hσφ
  · simp only [hφψ, ↓reduceIte]
    -- Since φ ≠ ψ and π is a product projection, there exists r with π r φ ≠ π r ψ.
    have hexr : ∃ r : Fin q, π r φ ≠ π r ψ := by
      have hall : ¬ (∀ r : Fin q, π r φ = π r ψ) := by
        intro hall
        obtain ⟨τ, hτ, huniq⟩ := hprod (fun r => π r φ)
        have hφeq : φ = τ := huniq φ (fun _ => rfl)
        have hψeq : ψ = τ := huniq ψ (fun r => (hall r).symm)
        exact hφψ (hφeq.trans hψeq.symm)
      -- Classical extraction of witnessing r
      exact Classical.byContradiction fun hne' => hall (fun r =>
        Classical.byContradiction fun hr => hne' ⟨r, hr⟩)
    obtain ⟨r, hrne⟩ := hexr
    obtain ⟨Ar, hAr, hArlump⟩ := hcrit.2 r
    -- Show Ar (π r φ) (π r ψ) = 0 by pairing r with either r₁ or r₂
    have hAr0 : Ar (π r φ) (π r ψ) = 𝟎 := by
      by_cases hrr1 : r = r₁
      · subst hrr1
        obtain ⟨Ar2, _, hAr2lump⟩ := hcrit.2 r₂
        have hb01 : (⟨0, Nat.lt_of_lt_of_le (by decide) hm2⟩ : Fin (m r₂)) ≠
                    ⟨1, Nat.lt_of_lt_of_le (by decide) hm2⟩ := by
          intro h; exact Nat.zero_ne_one (congrArg Fin.val h)
        exact (hpair_zero r r₂ hr12 Ar Ar2 hAr hArlump hAr2lump
          (π r φ) (π r ψ) ⟨0, Nat.lt_of_lt_of_le (by decide) hm2⟩
          ⟨1, Nat.lt_of_lt_of_le (by decide) hm2⟩ hrne hb01).1
      · obtain ⟨Ar1, _, hAr1lump⟩ := hcrit.2 r₁
        have hb01 : (⟨0, Nat.lt_of_lt_of_le (by decide) hm1⟩ : Fin (m r₁)) ≠
                    ⟨1, Nat.lt_of_lt_of_le (by decide) hm1⟩ := by
          intro h; exact Nat.zero_ne_one (congrArg Fin.val h)
        exact (hpair_zero r r₁ hrr1 Ar Ar1 hAr hArlump hAr1lump
          (π r φ) (π r ψ) ⟨0, Nat.lt_of_lt_of_le (by decide) hm1⟩
          ⟨1, Nat.lt_of_lt_of_le (by decide) hm1⟩ hrne hb01).1
    by_cases hσφ : σ = φ
    · rw [hσφ]
      simp only [↓reduceIte]
      have h := hvol_marginal r Ar hArlump φ ψ hrne
      rw [hAr0, add_zero, mul_one] at h
      exact h
    · simp only [hσφ, ↓reduceIte]
      by_cases hσψ : σ = ψ
      · rw [hσψ]
        simp only [↓reduceIte]
        have h := hvol_marginal r Ar hArlump ψ φ (fun h => hrne h.symm)
        have hAr0' : Ar (π r ψ) (π r φ) = 𝟎 := by
          rw [hAr.1 (π r ψ) (π r φ), hAr0, neg_zero]
        rw [hAr0', add_zero, mul_one] at h
        rw [hP.2.1 φ ψ ψ]
        exact h
      · simp only [hσψ, ↓reduceIte]
        exact hVol φ ψ σ hσφ hσψ

/-- Theorem B (Part 2 — Exact Non-Volterra Dichotomy):
    On any product space with at least two nontrivial factors, a QSO `P` is NON-VOLTERRA
    and reducible to `q` Volterra QSOs along `π` if and only if it satisfies the exact
    Theorem A criteria AND is distinct from `idQSO`. -/
theorem theorem_B_nonVolterra_reducible_iff {n q : Nat} {m : Fin q → Nat}
    {P : Fin n → Fin n → Fin n → K} (hP : IsQSO P)
    (π : ∀ r : Fin q, Fin n → Fin (m r))
    (hprod : IsProductProjection π)
    (hne : ∀ r : Fin q, 0 < m r)
    (r₁ r₂ : Fin q) (hr12 : r₁ ≠ r₂)
    (hm1 : 2 ≤ m r₁) (hm2 : 2 ≤ m r₂) :
    (¬ IsVolterra P ∧ IsReducibleToVolterra P π) ↔
      (SatisfiesVolterraReductionCriteria P π ∧ ∃ φ ψ σ, P φ ψ σ ≠ idQSO φ ψ σ) := by
  have hA := theorem_A_reducible_iff hP π
  constructor
  · intro ⟨hnotVol, hred⟩
    refine ⟨hA.mp hred, ?_⟩
    apply Classical.byContradiction
    intro hno
    have hall : ∀ φ ψ σ, P φ ψ σ = idQSO φ ψ σ := fun φ ψ σ =>
      Classical.byContradiction fun hne' => hno ⟨φ, ψ, σ, hne'⟩
    apply hnotVol
    intro i j k hki hkj
    rw [hall i j k]
    exact idQSO_isVolterra i j k hki hkj
  · intro ⟨hcrit, ⟨φ, ψ, σ, hne'⟩⟩
    have hred := hA.mpr hcrit
    refine ⟨?_, hred⟩
    intro hVol
    exact hne' (theorem_B_volterra_rigidity hP hVol π hprod hne r₁ r₂ hr12 hm1 hm2 hred φ ψ σ)

/-! ## Section 5: Theorem C — Convex Polytope, Fréchet-Hoeffding Bounds, and Independent Coupling -/

def convexCombQSO {n : Nat} (t : K)
    (P₁ P₂ : Fin n → Fin n → Fin n → K) : Fin n → Fin n → Fin n → K :=
  fun i j k => (t *ₖ P₁ i j k) +ₖ ((𝟏 -ₖ t) *ₖ P₂ i j k)

/-- Theorem C (Part 1 — Convexity of the Reducible QSO Polytope):
    For fixed projections `π`, the set of QSOs reducible to Volterra QSOs along `π`
    is convex. -/
theorem theorem_C_reducible_convex {n q : Nat} {m : Fin q → Nat}
    {P₁ P₂ : Fin n → Fin n → Fin n → K}
    (hP₁ : IsQSO P₁) (hP₂ : IsQSO P₂)
    (π : ∀ r : Fin q, Fin n → Fin (m r))
    (hred₁ : IsReducibleToVolterra P₁ π)
    (hred₂ : IsReducibleToVolterra P₂ π)
    {t : K} (ht0 : 𝟎 ≼ t) (ht1 : t ≼ 𝟏) :
    IsQSO (convexCombQSO t P₁ P₂) ∧ IsReducibleToVolterra (convexCombQSO t P₁ P₂) π := by
  have h1mt : 𝟎 ≼ (𝟏 -ₖ t) := (sub_nonneg_iff 𝟏 t).2 ht1
  have hQSO : IsQSO (convexCombQSO t P₁ P₂) := by
    refine ⟨?_, ?_, ?_⟩
    · intro i j k
      unfold convexCombQSO
      exact add_nonneg
        (OrderedField.mul_nonneg _ _ ht0 (hP₁.1 i j k))
        (OrderedField.mul_nonneg _ _ h1mt (hP₂.1 i j k))
    · intro i j k
      unfold convexCombQSO
      rw [hP₁.2.1 i j k, hP₂.2.1 i j k]
    · intro i j
      unfold convexCombQSO
      rw [finSum_add, finSum_mul_left, finSum_mul_left, hP₁.2.2 i j, hP₂.2.2 i j, mul_one, mul_one]
      rw [OrderedField.add_comm, sub_add_cancel]
  refine ⟨hQSO, ?_⟩
  rw [theorem_A_reducible_iff hQSO π]
  have hc₁ := (theorem_A_reducible_iff hP₁ π).mp hred₁
  have hc₂ := (theorem_A_reducible_iff hP₂ π).mp hred₂
  constructor
  · intro r φ ψ σ hσφ hσψ
    unfold convexCombQSO
    rw [hc₁.1 r φ ψ σ hσφ hσψ, hc₂.1 r φ ψ σ hσφ hσψ, mul_zero, mul_zero, OrderedField.zero_add]
  · intro r
    obtain ⟨A₁, hA₁, hA₁lump⟩ := hc₁.2 r
    obtain ⟨A₂, hA₂, hA₂lump⟩ := hc₂.2 r
    let A : Fin (m r) → Fin (m r) → K := fun a b => (t *ₖ A₁ a b) +ₖ ((𝟏 -ₖ t) *ₖ A₂ a b)
    refine ⟨A, ?_, ?_⟩
    · constructor
      · intro a b
        dsimp only [A]
        rw [hA₁.1 a b, hA₂.1 a b, mul_neg, mul_neg, neg_add]
      · intro a b
        dsimp only [A]
        have hlo1 := mul_le_mul_of_nonneg_left ht0 (hA₁.2 a b).1
        have hlo2 := mul_le_mul_of_nonneg_left h1mt (hA₂.2 a b).1
        have hhi1 := mul_le_mul_of_nonneg_left ht0 (hA₁.2 a b).2
        have hhi2 := mul_le_mul_of_nonneg_left h1mt (hA₂.2 a b).2
        have hlo := add_le_add hlo1 hlo2
        have hhi := add_le_add hhi1 hhi2
        rw [mul_neg, mul_neg, mul_one, mul_one, ← neg_add, OrderedField.add_comm t, sub_add_cancel] at hlo
        rw [mul_one, mul_one, OrderedField.add_comm t, sub_add_cancel] at hhi
        exact ⟨hlo, hhi⟩
    · intro φ ψ hne
      have hsplit : finSum (fun σ => if π r σ = π r φ then convexCombQSO t P₁ P₂ φ ψ σ else 𝟎) =
          (t *ₖ finSum (fun σ => if π r σ = π r φ then P₁ φ ψ σ else 𝟎)) +ₖ
          ((𝟏 -ₖ t) *ₖ finSum (fun σ => if π r σ = π r φ then P₂ φ ψ σ else 𝟎)) := by
        rw [← finSum_mul_left, ← finSum_mul_left, ← finSum_add]
        apply finSum_congr; intro σ
        unfold convexCombQSO
        by_cases hσ : π r σ = π r φ
        · simp [hσ]
        · simp [hσ, mul_zero, OrderedField.zero_add]
      rw [hsplit, hA₁lump φ ψ hne, hA₂lump φ ψ hne]
      dsimp only [A]
      -- t * (half * (1 + A1)) + (1 - t) * (half * (1 + A2)) = half * (1 + (t * A1 + (1 - t) * A2))
      have hrearr : ∀ u v : K, (u *ₖ (half *ₖ v)) = half *ₖ (u *ₖ v) := by
        intro u v
        rw [← OrderedField.mul_assoc, OrderedField.mul_comm u half, OrderedField.mul_assoc]
      rw [hrearr, hrearr, ← OrderedField.left_distrib]
      congr 1
      rw [OrderedField.left_distrib, OrderedField.left_distrib, mul_one, mul_one]
      calc (t +ₖ (t *ₖ A₁ (π r φ) (π r ψ))) +ₖ ((𝟏 -ₖ t) +ₖ ((𝟏 -ₖ t) *ₖ A₂ (π r φ) (π r ψ)))
          = t +ₖ ((t *ₖ A₁ (π r φ) (π r ψ)) +ₖ ((𝟏 -ₖ t) +ₖ ((𝟏 -ₖ t) *ₖ A₂ (π r φ) (π r ψ)))) :=
            OrderedField.add_assoc _ _ _
        _ = t +ₖ ((𝟏 -ₖ t) +ₖ ((t *ₖ A₁ (π r φ) (π r ψ)) +ₖ ((𝟏 -ₖ t) *ₖ A₂ (π r φ) (π r ψ)))) := by
            congr 1
            rw [← OrderedField.add_assoc, OrderedField.add_comm (t *ₖ A₁ (π r φ) (π r ψ)) (𝟏 -ₖ t),
                OrderedField.add_assoc]
        _ = (t +ₖ (𝟏 -ₖ t)) +ₖ ((t *ₖ A₁ (π r φ) (π r ψ)) +ₖ ((𝟏 -ₖ t) *ₖ A₂ (π r φ) (π r ψ))) :=
            (OrderedField.add_assoc _ _ _).symm
        _ = 𝟏 +ₖ ((t *ₖ A₁ (π r φ) (π r ψ)) +ₖ ((𝟏 -ₖ t) *ₖ A₂ (π r φ) (π r ψ))) := by
            rw [OrderedField.add_comm t, sub_add_cancel]

/-- Theorem C (Part 2 — Exact Fréchet-Hoeffding Coupling Interval for 2-Factor Reductions):
    For marginal probabilities `p₁, p₂` and joint weight `u = P_{φψ,(φ₁,φ₂)}`, the four
    hypercube weights `(u, p₁ - u, p₂ - u, 1 - p₁ - p₂ + u)` are all nonnegative if and only
    if `u` lies in the exact Fréchet-Hoeffding interval `[max(0, p₁ + p₂ - 1), min(p₁, p₂)]`. -/
theorem theorem_C_frechet_hoeffding_iff (p₁ p₂ u : K) :
    (𝟎 ≼ u ∧ 𝟎 ≼ (p₁ -ₖ u) ∧ 𝟎 ≼ (p₂ -ₖ u) ∧ 𝟎 ≼ (((𝟏 -ₖ p₁) -ₖ p₂) +ₖ u)) ↔
      (𝟎 ≼ u ∧ ((p₁ +ₖ p₂) -ₖ 𝟏) ≼ u ∧ u ≼ p₁ ∧ u ≼ p₂) := by
  have h4 : 𝟎 ≼ (((𝟏 -ₖ p₁) -ₖ p₂) +ₖ u) ↔ ((p₁ +ₖ p₂) -ₖ 𝟏) ≼ u := by
    have heq : (((𝟏 -ₖ p₁) -ₖ p₂) +ₖ u) = u -ₖ ((p₁ +ₖ p₂) -ₖ 𝟏) := by
      unfold sub
      rw [neg_add, neg_add, neg_neg, OrderedField.add_comm _ u]
      calc u +ₖ ((𝟏 +ₖ ⊖p₁) +ₖ ⊖p₂)
          = u +ₖ (𝟏 +ₖ (⊖p₁ +ₖ ⊖p₂)) := by rw [OrderedField.add_assoc]
        _ = u +ₖ ((⊖p₁ +ₖ ⊖p₂) +ₖ 𝟏) := by rw [OrderedField.add_comm 𝟏]
    rw [heq, sub_nonneg_iff]
  rw [sub_nonneg_iff, sub_nonneg_iff, h4]
  constructor
  · intro ⟨h1, h2, h3, h4'⟩; exact ⟨h1, h4', h2, h3⟩
  · intro ⟨h1, h4', h2, h3⟩; exact ⟨h1, h2, h3, h4'⟩

/-! ### Independent Product Coupling on 2-Factor Product Spaces -/

def IsProductProjection2 {n m₁ m₂ : Nat}
    (π₁ : Fin n → Fin m₁) (π₂ : Fin n → Fin m₂) : Prop :=
  ∀ (a : Fin m₁) (b : Fin m₂),
    ∃ σ : Fin n, (π₁ σ = a ∧ π₂ σ = b) ∧ ∀ τ : Fin n, π₁ τ = a → π₂ τ = b → τ = σ

theorem finSum_prod2 {n m₁ m₂ : Nat}
    (π₁ : Fin n → Fin m₁) (π₂ : Fin n → Fin m₂)
    (hprod : IsProductProjection2 π₁ π₂)
    (f : Fin m₁ → Fin m₂ → K) :
    finSum (fun σ : Fin n => f (π₁ σ) (π₂ σ)) =
      finSum (fun a : Fin m₁ => finSum (fun b : Fin m₂ => f a b)) := by
  rw [← finSum_fiber_partition π₁]
  apply finSum_congr; intro a
  rw [← finSum_fiber_partition π₂]
  apply finSum_congr; intro b
  obtain ⟨σ₀, ⟨hσ₁, hσ₂⟩, huniq⟩ := hprod a b
  have hcongr : ∀ σ : Fin n,
      (if π₂ σ = b then (if π₁ σ = a then f (π₁ σ) (π₂ σ) else 𝟎) else 𝟎) =
        if σ = σ₀ then f a b else 𝟎 := by
    intro σ
    by_cases hσ : σ = σ₀
    · rw [hσ, hσ₁, hσ₂]; simp
    · simp only [hσ, ↓reduceIte]
      by_cases h2 : π₂ σ = b
      · by_cases h1 : π₁ σ = a
        · exact False.elim (hσ (huniq σ h1 h2))
        · simp [h2, h1]
      · simp [h2]
  rw [finSum_congr hcongr, finSum_ite_eq]

def indProd2 {n m₁ m₂ : Nat}
    (R₁ : Fin m₁ → Fin m₁ → Fin m₁ → K)
    (R₂ : Fin m₂ → Fin m₂ → Fin m₂ → K)
    (π₁ : Fin n → Fin m₁) (π₂ : Fin n → Fin m₂) :
    Fin n → Fin n → Fin n → K :=
  fun φ ψ σ => R₁ (π₁ φ) (π₁ ψ) (π₁ σ) *ₖ R₂ (π₂ φ) (π₂ ψ) (π₂ σ)

theorem indProd2_isQSO {n m₁ m₂ : Nat}
    {R₁ : Fin m₁ → Fin m₁ → Fin m₁ → K} {R₂ : Fin m₂ → Fin m₂ → Fin m₂ → K}
    (hR₁ : IsQSO R₁) (hR₂ : IsQSO R₂)
    (π₁ : Fin n → Fin m₁) (π₂ : Fin n → Fin m₂)
    (hprod : IsProductProjection2 π₁ π₂) :
    IsQSO (indProd2 R₁ R₂ π₁ π₂) := by
  refine ⟨?_, ?_, ?_⟩
  · intro φ ψ σ
    unfold indProd2
    exact OrderedField.mul_nonneg _ _ (hR₁.1 _ _ _) (hR₂.1 _ _ _)
  · intro φ ψ σ
    unfold indProd2
    rw [hR₁.2.1, hR₂.2.1]
  · intro φ ψ
    unfold indProd2
    rw [finSum_prod2 π₁ π₂ hprod (fun a b => R₁ (π₁ φ) (π₁ ψ) a *ₖ R₂ (π₂ φ) (π₂ ψ) b)]
    have h1 : ∀ a : Fin m₁,
        finSum (fun b : Fin m₂ => R₁ (π₁ φ) (π₁ ψ) a *ₖ R₂ (π₂ φ) (π₂ ψ) b) =
          R₁ (π₁ φ) (π₁ ψ) a := by
      intro a
      rw [finSum_mul_left, hR₂.2.2, mul_one]
    rw [finSum_congr h1, hR₁.2.2]

theorem indProd2_lumped1 {n m₁ m₂ : Nat}
    {R₁ : Fin m₁ → Fin m₁ → Fin m₁ → K} {R₂ : Fin m₂ → Fin m₂ → Fin m₂ → K}
    (hR₂ : IsQSO R₂)
    (π₁ : Fin n → Fin m₁) (π₂ : Fin n → Fin m₂)
    (hprod : IsProductProjection2 π₁ π₂)
    (φ ψ : Fin n) (ω : Fin m₁) :
    finSum (fun σ => if π₁ σ = ω then indProd2 R₁ R₂ π₁ π₂ φ ψ σ else 𝟎) =
      R₁ (π₁ φ) (π₁ ψ) ω := by
  unfold indProd2
  rw [finSum_prod2 π₁ π₂ hprod (fun a b => if a = ω then R₁ (π₁ φ) (π₁ ψ) a *ₖ R₂ (π₂ φ) (π₂ ψ) b else 𝟎)]
  have h1 : ∀ a : Fin m₁,
      finSum (fun b : Fin m₂ => if a = ω then R₁ (π₁ φ) (π₁ ψ) a *ₖ R₂ (π₂ φ) (π₂ ψ) b else 𝟎) =
        if a = ω then R₁ (π₁ φ) (π₁ ψ) a else 𝟎 := by
    intro a
    by_cases ha : a = ω
    · simp only [ha, ↓reduceIte]
      rw [finSum_mul_left, hR₂.2.2, mul_one]
    · simp only [ha, ↓reduceIte]
      exact finSum_zero
  rw [finSum_congr h1, finSum_ite_eq_apply ω (R₁ (π₁ φ) (π₁ ψ))]

theorem indProd2_lumped2 {n m₁ m₂ : Nat}
    {R₁ : Fin m₁ → Fin m₁ → Fin m₁ → K} {R₂ : Fin m₂ → Fin m₂ → Fin m₂ → K}
    (hR₁ : IsQSO R₁)
    (π₁ : Fin n → Fin m₁) (π₂ : Fin n → Fin m₂)
    (hprod : IsProductProjection2 π₁ π₂)
    (φ ψ : Fin n) (ω : Fin m₂) :
    finSum (fun σ => if π₂ σ = ω then indProd2 R₁ R₂ π₁ π₂ φ ψ σ else 𝟎) =
      R₂ (π₂ φ) (π₂ ψ) ω := by
  unfold indProd2
  rw [finSum_prod2 π₁ π₂ hprod (fun a b => if b = ω then R₁ (π₁ φ) (π₁ ψ) a *ₖ R₂ (π₂ φ) (π₂ ψ) b else 𝟎)]
  rw [finSum_swap]
  have h1 : ∀ b : Fin m₂,
      finSum (fun a : Fin m₁ => if b = ω then R₁ (π₁ φ) (π₁ ψ) a *ₖ R₂ (π₂ φ) (π₂ ψ) b else 𝟎) =
        if b = ω then R₂ (π₂ φ) (π₂ ψ) b else 𝟎 := by
    intro b
    by_cases hb : b = ω
    · simp only [hb, ↓reduceIte]
      rw [finSum_mul_right, hR₁.2.2, OrderedField.one_mul]
    · simp only [hb, ↓reduceIte]
      exact finSum_zero
  rw [finSum_congr h1, finSum_ite_eq_apply ω (R₂ (π₂ φ) (π₂ ψ))]

def dims2 (m₁ m₂ : Nat) : Fin 2 → Nat
  | ⟨0, _⟩ => m₁
  | ⟨1, _⟩ => m₂

def proj2 {n m₁ m₂ : Nat} (π₁ : Fin n → Fin m₁) (π₂ : Fin n → Fin m₂) :
    ∀ r : Fin 2, Fin n → Fin (dims2 m₁ m₂ r)
  | ⟨0, _⟩ => π₁
  | ⟨1, _⟩ => π₂

/-- Theorem C (Part 3 — Fiber Nonemptiness via Independent Product Coupling):
    For ANY two bounded skew-symmetric matrices `A₁, A₂` (including cyclic/non-ergodic ones),
    the independent product coupling `indProd2 (volterraTensor A₁) (volterraTensor A₂) π₁ π₂`
    is a valid QSO reducible to `(volterraTensor A₁, volterraTensor A₂)`. -/
theorem theorem_C_independent_coupling_reducible {n m₁ m₂ : Nat}
    {A₁ : Fin m₁ → Fin m₁ → K} {A₂ : Fin m₂ → Fin m₂ → K}
    (hA₁ : IsSkewBound A₁) (hA₂ : IsSkewBound A₂)
    (π₁ : Fin n → Fin m₁) (π₂ : Fin n → Fin m₂)
    (hprod : IsProductProjection2 π₁ π₂) :
    IsQSO (indProd2 (volterraTensor A₁) (volterraTensor A₂) π₁ π₂) ∧
    IsReducibleToVolterra (indProd2 (volterraTensor A₁) (volterraTensor A₂) π₁ π₂) (proj2 π₁ π₂) := by
  have hR₁ := volterraTensor_isQSO hA₁
  have hR₂ := volterraTensor_isQSO hA₂
  refine ⟨indProd2_isQSO hR₁ hR₂ π₁ π₂ hprod, ?_⟩
  intro r
  match r with
  | ⟨0, _⟩ =>
    refine ⟨volterraTensor A₁, hR₁, volterraTensor_isVolterra A₁, ?_⟩
    intro x _ ω
    exact semiconj_of_lumped_coeff_eq π₁ (indProd2_lumped1 hR₂ π₁ π₂ hprod) x ω
  | ⟨1, _⟩ =>
    refine ⟨volterraTensor A₂, hR₂, volterraTensor_isVolterra A₂, ?_⟩
    intro x _ ω
    exact semiconj_of_lumped_coeff_eq π₂ (indProd2_lumped2 hR₁ π₁ π₂ hprod) x ω

/-! ## Section 6: Theorem D — Strict Separation from Rozikov-Shamsiddinov's Product-Measure Family -/

/-- A QSO is Gibbs-positive on the hypercube `H(φ, ψ)` (a necessary condition for
    Ganikhodzhaev's Gibbs-graph construction (17) with strictly positive measure `μ > 0`)
    if `P φ ψ σ ≠ 0` whenever `σ ∈ H(φ, ψ)`. -/
def IsGibbsPositiveOnHypercube {n q : Nat} {m : Fin q → Nat}
    (P : Fin n → Fin n → Fin n → K) (π : ∀ r : Fin q, Fin n → Fin (m r)) : Prop :=
  ∀ φ ψ σ, (∀ r, π r σ = π r φ ∨ π r σ = π r ψ) → P φ ψ σ ≠ 𝟎

/-- A skew-symmetric matrix `A` is of Bradley-Terry (product-measure) form if there exists
    a strictly positive measure `μ > 0` with `A a b * (μ a + μ b) = μ a - μ b` for all `a, b`. -/
def IsBradleyTerry {m : Nat} (A : Fin m → Fin m → K) : Prop :=
  ∃ μ : Fin m → K, (∀ a, 𝟎 ≺ μ a) ∧ ∀ a b, A a b *ₖ (μ a +ₖ μ b) = μ a -ₖ μ b

/-! ### Witness 1: 2×2 Anti-Comonotonic Non-Gibbs Reducible QSO on `Fin 4` -/

def π22_1 (σ : Fin 4) : Fin 2 := ⟨σ.val / 2, Nat.div_lt_of_lt_mul σ.isLt⟩
def π22_2 (σ : Fin 4) : Fin 2 := ⟨σ.val % 2, Nat.mod_lt σ.val (by decide)⟩

theorem prod22 : IsProductProjection2 π22_1 π22_2 := by
  intro a b
  have hlt : 2 * a.val + b.val < 4 := by
    have ha := a.isLt
    have hb := b.isLt
    omega
  refine ⟨⟨2 * a.val + b.val, hlt⟩, ⟨?_, ?_⟩, ?_⟩
  · apply Fin.ext; dsimp [π22_1]; have hb := b.isLt; omega
  · apply Fin.ext; dsimp [π22_2]; have hb := b.isLt; omega
  · intro τ h1 h2
    apply Fin.ext
    have h1v := congrArg Fin.val h1
    have h2v := congrArg Fin.val h2
    dsimp [π22_1] at h1v
    dsimp [π22_2] at h2v
    dsimp only
    omega

/-- Exact integer code (in units of `half`) for the 2×2 anti-comonotonic QSO on `Fin 4`:
    `2` represents `1`, `1` represents `half`, `0` represents `0`. -/
def pAntiCode (i j k : Fin 4) : Nat :=
  if i = j then (if k = i then 2 else 0)
  else if π22_1 i = π22_1 j then (if k = i ∨ k = j then 1 else 0)
  else if π22_2 i = π22_2 j then (if k = i ∨ k = j then 1 else 0)
  else
    if (π22_1 k = π22_1 i ∧ π22_2 k = π22_2 j) ∨ (π22_1 k = π22_1 j ∧ π22_2 k = π22_2 i)
    then 1 else 0

def codeVal : Nat → K
  | 2 => 𝟏
  | 1 => half
  | _ => 𝟎

theorem codeVal_nonneg (c : Nat) : 𝟎 ≼ (codeVal (K := K) c) := by
  match c with
  | 0 => exact OrderedField.le_refl 𝟎
  | 1 => exact zero_le_half
  | 2 => exact zero_le_one
  | _ + 3 => exact OrderedField.le_refl 𝟎

theorem codeVal_add_codeVal_of_sum_two {a b c d : Nat}
    (ha : a ≤ 2) (hb : b ≤ 2) (hc : c ≤ 2) (hd : d ≤ 2)
    (hsum : a + b + c + d = 2) :
    ((codeVal (K := K) a +ₖ codeVal b) +ₖ codeVal c) +ₖ codeVal d = 𝟏 := by
  have ha' : a = 0 ∨ a = 1 ∨ a = 2 := by omega
  have hb' : b = 0 ∨ b = 1 ∨ b = 2 := by omega
  have hc' : c = 0 ∨ c = 1 ∨ c = 2 := by omega
  have hd' : d = 0 ∨ d = 1 ∨ d = 2 := by omega
  rcases ha' with rfl | rfl | rfl <;>
    rcases hb' with rfl | rfl | rfl <;>
    rcases hc' with rfl | rfl | rfl <;>
    rcases hd' with rfl | rfl | rfl <;>
    first
    | omega
    | simp only [codeVal, add_zero, OrderedField.zero_add, half_add_half]

theorem codeVal_add_codeVal_of_sum_one {a b c d : Nat}
    (hsum : a + b + c + d = 1) :
    ((codeVal (K := K) a +ₖ codeVal b) +ₖ codeVal c) +ₖ codeVal d = half := by
  have ha' : a = 0 ∨ a = 1 := by omega
  have hb' : b = 0 ∨ b = 1 := by omega
  have hc' : c = 0 ∨ c = 1 := by omega
  have hd' : d = 0 ∨ d = 1 := by omega
  rcases ha' with rfl | rfl <;>
    rcases hb' with rfl | rfl <;>
    rcases hc' with rfl | rfl <;>
    rcases hd' with rfl | rfl <;>
    first
    | omega
    | simp only [codeVal, add_zero, OrderedField.zero_add]

/-- Anti-comonotonic (recombination-only) 2×2 coupling with `A₁ = A₂ = 0` and `u = 0`. -/
def P_anti : Fin 4 → Fin 4 → Fin 4 → K :=
  fun i j k => codeVal (pAntiCode i j k)

theorem finSum4_eq (f : Fin 4 → K) :
    finSum f = ((f ⟨0, by decide⟩ +ₖ f ⟨1, by decide⟩) +ₖ f ⟨2, by decide⟩) +ₖ f ⟨3, by decide⟩ := by
  simp only [finSum, OrderedField.zero_add]
  rfl

/-- Theorem D (Part 1 — Non-Product Coupling Obstruction):
    `P_anti` on `Fin 4` is a valid non-Volterra QSO reducible to two Volterra QSOs
    along `(π22_1, π22_2)`, yet it CANNOT arise from any strictly positive Gibbs-graph
    construction (17) (since `P_anti 0 3 0 = 0` while `0 ∈ H(0, 3)`). -/
theorem theorem_D_anti_comonotonic_non_gibbs :
    IsQSO (P_anti (K := K)) ∧
    ¬ IsVolterra (P_anti (K := K)) ∧
    IsReducibleToVolterra (P_anti (K := K)) (proj2 π22_1 π22_2) ∧
    ¬ IsGibbsPositiveOnHypercube (P_anti (K := K)) (proj2 π22_1 π22_2) := by
  have hQSO : IsQSO (P_anti (K := K)) := by
    refine ⟨?_, ?_, ?_⟩
    · intro i j k; exact codeVal_nonneg _
    · intro i j k
      have hsym : ∀ a b c : Fin 4, pAntiCode a b c = pAntiCode b a c := by decide
      unfold P_anti
      rw [hsym i j k]
    · intro i j
      rw [finSum4_eq]
      have hle : ∀ a b c : Fin 4, pAntiCode a b c ≤ 2 := by decide
      have hsum : ∀ a b : Fin 4,
          pAntiCode a b ⟨0, by decide⟩ + pAntiCode a b ⟨1, by decide⟩ +
          pAntiCode a b ⟨2, by decide⟩ + pAntiCode a b ⟨3, by decide⟩ = 2 := by decide
      exact codeVal_add_codeVal_of_sum_two (hle i j _) (hle i j _) (hle i j _) (hle i j _) (hsum i j)
  have hnotVol : ¬ IsVolterra (P_anti (K := K)) := by
    intro hVol
    have h0 : P_anti (K := K) ⟨0, by decide⟩ ⟨3, by decide⟩ ⟨1, by decide⟩ = 𝟎 :=
      hVol ⟨0, by decide⟩ ⟨3, by decide⟩ ⟨1, by decide⟩ (by decide) (by decide)
    have hcode : pAntiCode ⟨0, by decide⟩ ⟨3, by decide⟩ ⟨1, by decide⟩ = 1 := by decide
    have hval : P_anti (K := K) ⟨0, by decide⟩ ⟨3, by decide⟩ ⟨1, by decide⟩ = half := by
      unfold P_anti; rw [hcode]; rfl
    rw [hval] at h0
    have h1 := congrArg (fun x => two *ₖ x) h0
    rw [two_mul_half, mul_zero] at h1
    exact OrderedField.zero_ne_one h1.symm
  have hred : IsReducibleToVolterra (P_anti (K := K)) (proj2 π22_1 π22_2) := by
    rw [theorem_A_reducible_iff hQSO]
    constructor
    · intro r φ ψ σ hσφ hσψ
      have hzero1 : ∀ a b c : Fin 4, π22_1 c ≠ π22_1 a → π22_1 c ≠ π22_1 b → pAntiCode a b c = 0 := by decide
      have hzero2 : ∀ a b c : Fin 4, π22_2 c ≠ π22_2 a → π22_2 c ≠ π22_2 b → pAntiCode a b c = 0 := by decide
      match r with
      | ⟨0, _⟩ => unfold P_anti; rw [hzero1 φ ψ σ hσφ hσψ]; rfl
      | ⟨1, _⟩ => unfold P_anti; rw [hzero2 φ ψ σ hσφ hσψ]; rfl
    · intro r
      have hzero : IsSkewBound (fun _ _ : Fin (dims2 2 2 r) => (𝟎 : K)) := by
        refine ⟨fun _ _ => neg_zero.symm, fun _ _ => ⟨?_, zero_le_one⟩⟩
        have h := neg_le_neg (zero_le_one (K := K))
        rw [neg_zero] at h
        exact h
      refine ⟨fun _ _ => 𝟎, hzero, ?_⟩
      intro φ ψ hne
      rw [add_zero, mul_one, finSum4_eq]
      match r with
      | ⟨0, _⟩ =>
        have hsum1 : ∀ a b : Fin 4, π22_1 a ≠ π22_1 b →
            (if π22_1 ⟨0, by decide⟩ = π22_1 a then pAntiCode a b ⟨0, by decide⟩ else 0) +
            (if π22_1 ⟨1, by decide⟩ = π22_1 a then pAntiCode a b ⟨1, by decide⟩ else 0) +
            (if π22_1 ⟨2, by decide⟩ = π22_1 a then pAntiCode a b ⟨2, by decide⟩ else 0) +
            (if π22_1 ⟨3, by decide⟩ = π22_1 a then pAntiCode a b ⟨3, by decide⟩ else 0) = 1 := by decide
        have hstep : ∀ k : Fin 4,
            (if proj2 π22_1 π22_2 ⟨0, by decide⟩ k = proj2 π22_1 π22_2 ⟨0, by decide⟩ φ
             then P_anti (K := K) φ ψ k else 𝟎) =
            codeVal (if π22_1 k = π22_1 φ then pAntiCode φ ψ k else 0) := by
          intro k
          split
          · rename_i hk1; split
            · rfl
            · rename_i hk2; exact absurd hk1 hk2
          · rename_i hk1; split
            · rename_i hk2; exact absurd hk2 hk1
            · rfl
        rw [hstep ⟨0, by decide⟩, hstep ⟨1, by decide⟩, hstep ⟨2, by decide⟩, hstep ⟨3, by decide⟩]
        exact codeVal_add_codeVal_of_sum_one (hsum1 φ ψ hne)
      | ⟨1, _⟩ =>
        have hsum2 : ∀ a b : Fin 4, π22_2 a ≠ π22_2 b →
            (if π22_2 ⟨0, by decide⟩ = π22_2 a then pAntiCode a b ⟨0, by decide⟩ else 0) +
            (if π22_2 ⟨1, by decide⟩ = π22_2 a then pAntiCode a b ⟨1, by decide⟩ else 0) +
            (if π22_2 ⟨2, by decide⟩ = π22_2 a then pAntiCode a b ⟨2, by decide⟩ else 0) +
            (if π22_2 ⟨3, by decide⟩ = π22_2 a then pAntiCode a b ⟨3, by decide⟩ else 0) = 1 := by decide
        have hstep : ∀ k : Fin 4,
            (if proj2 π22_1 π22_2 ⟨1, by decide⟩ k = proj2 π22_1 π22_2 ⟨1, by decide⟩ φ
             then P_anti (K := K) φ ψ k else 𝟎) =
            codeVal (if π22_2 k = π22_2 φ then pAntiCode φ ψ k else 0) := by
          intro k
          split
          · rename_i hk1; split
            · rfl
            · rename_i hk2; exact absurd hk1 hk2
          · rename_i hk1; split
            · rename_i hk2; exact absurd hk2 hk1
            · rfl
        rw [hstep ⟨0, by decide⟩, hstep ⟨1, by decide⟩, hstep ⟨2, by decide⟩, hstep ⟨3, by decide⟩]
        exact codeVal_add_codeVal_of_sum_one (hsum2 φ ψ hne)
  have hnotGibbs : ¬ IsGibbsPositiveOnHypercube (P_anti (K := K)) (proj2 π22_1 π22_2) := by
    intro hG
    have hne0 := hG ⟨0, by decide⟩ ⟨3, by decide⟩ ⟨0, by decide⟩ (fun _ => Or.inl rfl)
    have hcode : pAntiCode ⟨0, by decide⟩ ⟨3, by decide⟩ ⟨0, by decide⟩ = 0 := by decide
    have hval : P_anti (K := K) ⟨0, by decide⟩ ⟨3, by decide⟩ ⟨0, by decide⟩ = 𝟎 := by
      unfold P_anti; rw [hcode]; rfl
    exact hne0 hval
  exact ⟨hQSO, hnotVol, hred, hnotGibbs⟩

/-! ### Witness 2: 3×2 Cyclic Zakharevich Non-Product-Measure Reducible QSO on `Fin 6` -/

def π32_1 (σ : Fin 6) : Fin 3 := ⟨σ.val / 2, Nat.div_lt_of_lt_mul σ.isLt⟩
def π32_2 (σ : Fin 6) : Fin 2 := ⟨σ.val % 2, Nat.mod_lt σ.val (by decide)⟩

theorem prod32 : IsProductProjection2 π32_1 π32_2 := by
  intro a b
  have hlt : 2 * a.val + b.val < 6 := by
    have ha := a.isLt
    have hb := b.isLt
    omega
  refine ⟨⟨2 * a.val + b.val, hlt⟩, ⟨?_, ?_⟩, ?_⟩
  · apply Fin.ext; dsimp [π32_1]; have hb := b.isLt; omega
  · apply Fin.ext; dsimp [π32_2]; have hb := b.isLt; omega
  · intro τ h1 h2
    apply Fin.ext
    have h1v := congrArg Fin.val h1
    have h2v := congrArg Fin.val h2
    dsimp [π32_1] at h1v
    dsimp [π32_2] at h2v
    dsimp only
    omega

def A_zakh : Fin 3 → Fin 3 → K
  | ⟨0, _⟩, ⟨1, _⟩ => 𝟏
  | ⟨1, _⟩, ⟨2, _⟩ => 𝟏
  | ⟨2, _⟩, ⟨0, _⟩ => 𝟏
  | ⟨1, _⟩, ⟨0, _⟩ => ⊖𝟏
  | ⟨2, _⟩, ⟨1, _⟩ => ⊖𝟏
  | ⟨0, _⟩, ⟨2, _⟩ => ⊖𝟏
  | _, _ => 𝟎

theorem A_zakh_isSkewBound : IsSkewBound (A_zakh (K := K)) := by
  have hm10 : (⊖(𝟏 : K)) ≼ 𝟎 := by
    have h := neg_le_neg (zero_le_one (K := K))
    rw [neg_zero] at h; exact h
  have hm11 : (⊖(𝟏 : K)) ≼ 𝟏 := OrderedField.le_trans _ 𝟎 _ hm10 zero_le_one
  constructor
  · intro a b
    match a, b with
    | ⟨0, _⟩, ⟨0, _⟩ => exact neg_zero.symm
    | ⟨0, _⟩, ⟨1, _⟩ => exact (neg_neg 𝟏).symm
    | ⟨0, _⟩, ⟨2, _⟩ => rfl
    | ⟨1, _⟩, ⟨0, _⟩ => rfl
    | ⟨1, _⟩, ⟨1, _⟩ => exact neg_zero.symm
    | ⟨1, _⟩, ⟨2, _⟩ => exact (neg_neg 𝟏).symm
    | ⟨2, _⟩, ⟨0, _⟩ => exact (neg_neg 𝟏).symm
    | ⟨2, _⟩, ⟨1, _⟩ => rfl
    | ⟨2, _⟩, ⟨2, _⟩ => exact neg_zero.symm
  · intro a b
    match a, b with
    | ⟨0, _⟩, ⟨0, _⟩ => exact ⟨hm10, zero_le_one⟩
    | ⟨0, _⟩, ⟨1, _⟩ => exact ⟨hm11, OrderedField.le_refl 𝟏⟩
    | ⟨0, _⟩, ⟨2, _⟩ => exact ⟨OrderedField.le_refl (⊖𝟏), hm11⟩
    | ⟨1, _⟩, ⟨0, _⟩ => exact ⟨OrderedField.le_refl (⊖𝟏), hm11⟩
    | ⟨1, _⟩, ⟨1, _⟩ => exact ⟨hm10, zero_le_one⟩
    | ⟨1, _⟩, ⟨2, _⟩ => exact ⟨hm11, OrderedField.le_refl 𝟏⟩
    | ⟨2, _⟩, ⟨0, _⟩ => exact ⟨hm11, OrderedField.le_refl 𝟏⟩
    | ⟨2, _⟩, ⟨1, _⟩ => exact ⟨OrderedField.le_refl (⊖𝟏), hm11⟩
    | ⟨2, _⟩, ⟨2, _⟩ => exact ⟨hm10, zero_le_one⟩

def P_zakh : Fin 6 → Fin 6 → Fin 6 → K :=
  indProd2 (volterraTensor (A_zakh (K := K))) (volterraTensor (fun _ _ : Fin 2 => (𝟎 : K))) π32_1 π32_2

/-- Theorem D (Part 2 — Non-Bradley-Terry Cyclic Marginal Obstruction):
    `P_zakh` on `Fin 6` is a valid non-Volterra QSO reducible to `(V_zakh, id)`,
    yet its first marginal `A_zakh` is NOT Bradley-Terry for ANY strictly positive measure `μ₁`,
    proving that `P_zakh` cannot arise from Rozikov-Shamsiddinov's product-measure construction. -/
theorem theorem_D_cyclic_zakharevich_non_product_measure :
    IsQSO (P_zakh (K := K)) ∧
    ¬ IsVolterra (P_zakh (K := K)) ∧
    IsReducibleToVolterra (P_zakh (K := K)) (proj2 π32_1 π32_2) ∧
    ¬ IsBradleyTerry (A_zakh (K := K)) := by
  have hA2 : IsSkewBound (fun _ _ : Fin 2 => (𝟎 : K)) := by
    refine ⟨fun _ _ => neg_zero.symm, fun _ _ => ⟨?_, zero_le_one⟩⟩
    have h := neg_le_neg (zero_le_one (K := K))
    rw [neg_zero] at h; exact h
  have hC := theorem_C_independent_coupling_reducible A_zakh_isSkewBound hA2 π32_1 π32_2 prod32
  have hnotVol : ¬ IsVolterra (P_zakh (K := K)) := by
    intro hVol
    -- State 0 = (0,0), State 3 = (1,1), State 1 = (0,1).
    -- P_zakh 0 3 1 = R₁ 0 1 0 * R₂ 0 1 1 = 1 * half = half ≠ 0!
    have h0 : P_zakh (K := K) ⟨0, by decide⟩ ⟨3, by decide⟩ ⟨1, by decide⟩ = 𝟎 :=
      hVol ⟨0, by decide⟩ ⟨3, by decide⟩ ⟨1, by decide⟩ (by decide) (by decide)
    have hval : P_zakh (K := K) ⟨0, by decide⟩ ⟨3, by decide⟩ ⟨1, by decide⟩ = half := by
      unfold P_zakh indProd2 volterraTensor
      simp only [π32_1, π32_2]
      have h01 : (⟨0, by decide⟩ : Fin 3) ≠ ⟨1, by decide⟩ := by decide
      have h01' : (⟨0, by decide⟩ : Fin 2) ≠ ⟨1, by decide⟩ := by decide
      have h10' : (⟨1, by decide⟩ : Fin 2) ≠ ⟨0, by decide⟩ := by decide
      simp only [h01, h01', h10', ↓reduceIte, A_zakh, sub_zero, mul_one]
      rw [← two, half_mul_two, OrderedField.one_mul]
    rw [hval] at h0
    have h1 := congrArg (fun x => two *ₖ x) h0
    rw [two_mul_half, mul_zero] at h1
    exact OrderedField.zero_ne_one h1.symm
  have hnotBT : ¬ IsBradleyTerry (A_zakh (K := K)) := by
    intro ⟨μ, hμpos, hBT⟩
    -- A_zakh 0 1 = 1 gives μ 0 + μ 1 = μ 0 - μ 1, hence μ 1 + μ 1 = 0, hence μ 1 = 0, contradicting 0 < μ 1!
    have h01 := hBT ⟨0, by decide⟩ ⟨1, by decide⟩
    simp only [A_zakh, OrderedField.one_mul] at h01
    unfold sub at h01
    have hneg := add_left_cancel h01
    have hsum0 : μ ⟨1, by decide⟩ +ₖ μ ⟨1, by decide⟩ = 𝟎 := by
      calc μ ⟨1, by decide⟩ +ₖ μ ⟨1, by decide⟩
          = μ ⟨1, by decide⟩ +ₖ ⊖(μ ⟨1, by decide⟩) := by conv => lhs; rhs; rw [hneg]
        _ = 𝟎 := add_right_neg _
    have hμ10 : μ ⟨1, by decide⟩ = 𝟎 := eq_zero_of_add_self_eq_zero hsum0
    exact (hμpos ⟨1, by decide⟩).2 hμ10.symm
  exact ⟨hC.1, hnotVol, hC.2, hnotBT⟩

/-! ## Section 7: Theorem E — Dynamical Iteration Semiconjugacy & Product-Manifold Invariance -/

def iterQSO {n : Nat} (P : Fin n → Fin n → Fin n → K) : Nat → (Fin n → K) → (Fin n → K)
  | 0, x => x
  | k + 1, x => applyQSO P (iterQSO P k x)

theorem iterQSO_isSimplex {n : Nat} {P : Fin n → Fin n → Fin n → K} (hP : IsQSO P)
    (k : Nat) {x : Fin n → K} (hx : IsSimplex x) : IsSimplex (iterQSO P k x) := by
  induction k with
  | zero => exact hx
  | succ k ih => exact applyQSO_isSimplex hP ih

/-- Theorem E (Part 1 — Exact `n`-Step Dynamical Semiconjugacy):
    If `P` reduces to `R` along `π`, then the `n`-th iterate of `P` projects to the
    `n`-th iterate of `R` for every `n : Nat` and every simplex point `x`. -/
theorem theorem_E_iter_semiconjugacy {n m : Nat}
    {P : Fin n → Fin n → Fin n → K} {R : Fin m → Fin m → Fin m → K}
    (hP : IsQSO P) (π : Fin n → Fin m)
    (hsemi : ∀ x, IsSimplex x → ∀ ω, marginal π (applyQSO P x) ω = applyQSO R (marginal π x) ω)
    (k : Nat) {x : Fin n → K} (hx : IsSimplex x) :
    ∀ ω : Fin m, marginal π (iterQSO P k x) ω = iterQSO R k (marginal π x) ω := by
  induction k with
  | zero => intro ω; rfl
  | succ k ih =>
    intro ω
    simp only [iterQSO]
    rw [hsemi (iterQSO P k x) (iterQSO_isSimplex hP k hx) ω]
    have hfun : marginal π (iterQSO P k x) = iterQSO R k (marginal π x) := funext ih
    rw [hfun]

/-- Theorem E (Part 2 — Product-Manifold Invariance for Independent Couplings):
    For any 2-factor independent product coupling `indProd2 R₁ R₂ π₁ π₂`, the operator
    maps product distributions `x₁ ⊗ x₂` to `(R₁ x₁) ⊗ (R₂ x₂)`. -/
theorem theorem_E_product_manifold_invariant {n m₁ m₂ : Nat}
    (R₁ : Fin m₁ → Fin m₁ → Fin m₁ → K)
    (R₂ : Fin m₂ → Fin m₂ → Fin m₂ → K)
    (π₁ : Fin n → Fin m₁) (π₂ : Fin n → Fin m₂)
    (hprod : IsProductProjection2 π₁ π₂)
    (x₁ : Fin m₁ → K) (x₂ : Fin m₂ → K) (σ : Fin n) :
    applyQSO (indProd2 R₁ R₂ π₁ π₂) (fun τ => x₁ (π₁ τ) *ₖ x₂ (π₂ τ)) σ =
      applyQSO R₁ x₁ (π₁ σ) *ₖ applyQSO R₂ x₂ (π₂ σ) := by
  unfold applyQSO indProd2
  -- Expand outer sum over i ∈ Fin n into a₁ ∈ Fin m₁, b₁ ∈ Fin m₂
  have houter : ∀ i : Fin n,
      finSum (fun j : Fin n =>
        (R₁ (π₁ i) (π₁ j) (π₁ σ) *ₖ R₂ (π₂ i) (π₂ j) (π₂ σ)) *ₖ
        ((x₁ (π₁ i) *ₖ x₂ (π₂ i)) *ₖ (x₁ (π₁ j) *ₖ x₂ (π₂ j)))) =
      finSum (fun a₂ : Fin m₁ => finSum (fun b₂ : Fin m₂ =>
        (R₁ (π₁ i) a₂ (π₁ σ) *ₖ (x₁ (π₁ i) *ₖ x₁ a₂)) *ₖ
        (R₂ (π₂ i) b₂ (π₂ σ) *ₖ (x₂ (π₂ i) *ₖ x₂ b₂)))) := by
    intro i
    have hrearr : ∀ j : Fin n,
        (R₁ (π₁ i) (π₁ j) (π₁ σ) *ₖ R₂ (π₂ i) (π₂ j) (π₂ σ)) *ₖ
        ((x₁ (π₁ i) *ₖ x₂ (π₂ i)) *ₖ (x₁ (π₁ j) *ₖ x₂ (π₂ j))) =
        (R₁ (π₁ i) (π₁ j) (π₁ σ) *ₖ (x₁ (π₁ i) *ₖ x₁ (π₁ j))) *ₖ
        (R₂ (π₂ i) (π₂ j) (π₂ σ) *ₖ (x₂ (π₂ i) *ₖ x₂ (π₂ j))) := by
      intro j
      let r1 := R₁ (π₁ i) (π₁ j) (π₁ σ)
      let r2 := R₂ (π₂ i) (π₂ j) (π₂ σ)
      let u1 := x₁ (π₁ i)
      let u2 := x₂ (π₂ i)
      let v1 := x₁ (π₁ j)
      let v2 := x₂ (π₂ j)
      change (r1 *ₖ r2) *ₖ ((u1 *ₖ u2) *ₖ (v1 *ₖ v2)) = (r1 *ₖ (u1 *ₖ v1)) *ₖ (r2 *ₖ (u2 *ₖ v2))
      have h1 : (u1 *ₖ u2) *ₖ (v1 *ₖ v2) = (u1 *ₖ v1) *ₖ (u2 *ₖ v2) := by
        rw [OrderedField.mul_assoc u1 u2 (v1 *ₖ v2),
            ← OrderedField.mul_assoc u2 v1 v2,
            OrderedField.mul_comm u2 v1,
            OrderedField.mul_assoc v1 u2 v2,
            ← OrderedField.mul_assoc u1 v1 (u2 *ₖ v2)]
      rw [h1]
      rw [OrderedField.mul_assoc r1 r2 ((u1 *ₖ v1) *ₖ (u2 *ₖ v2)),
          ← OrderedField.mul_assoc r2 (u1 *ₖ v1) (u2 *ₖ v2),
          OrderedField.mul_comm r2 (u1 *ₖ v1),
          OrderedField.mul_assoc (u1 *ₖ v1) r2 (u2 *ₖ v2),
          ← OrderedField.mul_assoc r1 (u1 *ₖ v1) (r2 *ₖ (u2 *ₖ v2))]
    rw [finSum_congr hrearr]
    exact finSum_prod2 π₁ π₂ hprod (fun a₂ b₂ =>
      (R₁ (π₁ i) a₂ (π₁ σ) *ₖ (x₁ (π₁ i) *ₖ x₁ a₂)) *ₖ
      (R₂ (π₂ i) b₂ (π₂ σ) *ₖ (x₂ (π₂ i) *ₖ x₂ b₂)))
  rw [finSum_congr houter]
  rw [finSum_prod2 π₁ π₂ hprod (fun a₁ b₁ =>
    finSum (fun a₂ : Fin m₁ => finSum (fun b₂ : Fin m₂ =>
      (R₁ a₁ a₂ (π₁ σ) *ₖ (x₁ a₁ *ₖ x₁ a₂)) *ₖ
      (R₂ b₁ b₂ (π₂ σ) *ₖ (x₂ b₁ *ₖ x₂ b₂)))))]
  -- Factor the quadruple sum into product of two double sums
  have hfactor : ∀ a₁ : Fin m₁, ∀ b₁ : Fin m₂,
      finSum (fun a₂ : Fin m₁ => finSum (fun b₂ : Fin m₂ =>
        (R₁ a₁ a₂ (π₁ σ) *ₖ (x₁ a₁ *ₖ x₁ a₂)) *ₖ
        (R₂ b₁ b₂ (π₂ σ) *ₖ (x₂ b₁ *ₖ x₂ b₂)))) =
      finSum (fun a₂ : Fin m₁ => R₁ a₁ a₂ (π₁ σ) *ₖ (x₁ a₁ *ₖ x₁ a₂)) *ₖ
      finSum (fun b₂ : Fin m₂ => R₂ b₁ b₂ (π₂ σ) *ₖ (x₂ b₁ *ₖ x₂ b₂)) := by
    intro a₁ b₁
    rw [finSum_congr (fun a₂ => finSum_mul_left _ _), finSum_mul_right]
  rw [finSum_congr (fun a₁ => finSum_congr (fun b₁ => hfactor a₁ b₁))]
  rw [finSum_congr (fun a₁ => finSum_mul_left _ _), finSum_mul_right]

end FieldLemmas

/-! ## Section 8: Standard-Axiom Audit -/

#print axioms theorem_A_reducible_iff
#print axioms theorem_A_reduced_volterra_unique
#print axioms theorem_B_volterra_rigidity
#print axioms theorem_B_nonVolterra_reducible_iff
#print axioms theorem_C_reducible_convex
#print axioms theorem_C_frechet_hoeffding_iff
#print axioms theorem_C_independent_coupling_reducible
#print axioms theorem_D_anti_comonotonic_non_gibbs
#print axioms theorem_D_cyclic_zakharevich_non_product_measure
#print axioms theorem_E_iter_semiconjugacy
#print axioms theorem_E_product_manifold_invariant

end Form20023Part4
