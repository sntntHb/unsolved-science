/-
  Resolution of Problem 1 of Kim & Zheng (2020),
  "History, Developments and Open Problems on Approximation Properties",
  Mathematics 8(7), 1117 (DOI: 10.3390/math8071117).

  Problem 1: Let 1 < q < p < ∞ and X be a Banach space.
  If X* has the (∑ ℓ_p)_q-AP, does X have the p-AP?

  Answer: YES.
  Proof structure:
  1. Complete ordered field R built from scratch (Dedekind cuts of positive
     rationals + Grothendieck group), with real-exponent power function rpow,
     Young's inequality, Holder's inequality, and Minkowski's inequality.
  2. Normed spaces, Banach spaces, bounded linear operators, dual spaces,
     finite-rank operators, and the Hahn-Banach theorem (via Zorn's lemma).
  3. Subbasis reduction: for any 1 < q < p < ∞ and any Banach space Y,
     the first inner block of (∑ ℓ_p)_q is a 1-complemented isometric copy
     of ℓ_p spanned by a subbasis; hence every p-compact set in Y is
     (∑ ℓ_p)_q-compact, so Y having (∑ ℓ_p)_q-AP implies Y has p-AP.
  4. Elementary self-contained proof of Choi-Kim lifting: for any 1 < p < ∞
     and any Banach space X, if X* has the p-AP, then X has the p-AP.
     (Proved via Hahn-Banach in ℓ_p^u(X), disjoint-block tail convergence,
     finite rational δ-nets + Hahn-Banach on ℓ_∞^K(X) for nuclear
     representation, and duality rescaling.)
  5. Combining (3) for Y = X* and (4) resolves Problem 1 completely.
-/

set_option autoImplicit false

namespace KimZhengProblem1

-- ============================================================================
-- SECTION 1: POSITIVE RATIONALS (QPos)
-- ============================================================================

structure QPosRaw where
  num : Nat
  den : Nat
  hnum : 0 < num
  hden : 0 < den

def QPosRaw.equiv (a b : QPosRaw) : Prop :=
  a.num * b.den = b.num * a.den

theorem QPosRaw.equiv_refl (a : QPosRaw) : QPosRaw.equiv a a := rfl

theorem QPosRaw.equiv_symm {a b : QPosRaw} (h : QPosRaw.equiv a b) : QPosRaw.equiv b a := h.symm

theorem QPosRaw.equiv_trans {a b c : QPosRaw} (h1 : QPosRaw.equiv a b) (h2 : QPosRaw.equiv b c) :
    QPosRaw.equiv a c := by
  unfold QPosRaw.equiv at *
  have hmul : (a.num * c.den) * b.den = (c.num * a.den) * b.den := by
    calc (a.num * c.den) * b.den = (a.num * b.den) * c.den := by
          rw [Nat.mul_right_comm]
      _ = (b.num * a.den) * c.den := by rw [h1]
      _ = (b.num * c.den) * a.den := by rw [Nat.mul_right_comm]
      _ = (c.num * b.den) * a.den := by rw [h2]
      _ = (c.num * a.den) * b.den := by rw [Nat.mul_right_comm]
  exact Nat.eq_of_mul_eq_mul_right b.hden hmul

instance QPosSetoid : Setoid QPosRaw where
  r := QPosRaw.equiv
  iseqv := ⟨QPosRaw.equiv_refl, QPosRaw.equiv_symm, QPosRaw.equiv_trans⟩

def QPos : Type := Quotient QPosSetoid

namespace QPos

def mk (n d : Nat) (hn : 0 < n) (hd : 0 < d) : QPos :=
  Quotient.mk QPosSetoid ⟨n, d, hn, hd⟩

def ofNat (n : Nat) (hn : 0 < n) : QPos := mk n 1 hn (by omega)

def one : QPos := ofNat 1 (by omega)
instance : One QPos := ⟨one⟩

def addRaw (a b : QPosRaw) : QPosRaw :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den,
    Nat.add_pos_left (Nat.mul_pos a.hnum b.hden) _,
    Nat.mul_pos a.hden b.hden⟩

def mulRaw (a b : QPosRaw) : QPosRaw :=
  ⟨a.num * b.num, a.den * b.den,
    Nat.mul_pos a.hnum b.hnum, Nat.mul_pos a.hden b.hden⟩

def invRaw (a : QPosRaw) : QPosRaw :=
  ⟨a.den, a.num, a.hden, a.hnum⟩

def ltRaw (a b : QPosRaw) : Prop :=
  a.num * b.den < b.num * a.den

def leRaw (a b : QPosRaw) : Prop :=
  a.num * b.den ≤ b.num * a.den

theorem addRaw_compat {a₁ a₂ b₁ b₂ : QPosRaw}
    (ha : a₁ ≈ a₂) (hb : b₁ ≈ b₂) : addRaw a₁ b₁ ≈ addRaw a₂ b₂ := by
  change a₁.num * a₂.den = a₂.num * a₁.den at ha
  change b₁.num * b₂.den = b₂.num * b₁.den at hb
  change (a₁.num * b₁.den + b₁.num * a₁.den) * (a₂.den * b₂.den) =
         (a₂.num * b₂.den + b₂.num * a₂.den) * (a₁.den * b₁.den)
  rw [Nat.add_mul, Nat.add_mul]
  have h1 : a₁.num * b₁.den * (a₂.den * b₂.den) = a₂.num * b₂.den * (a₁.den * b₁.den) := by
    calc a₁.num * b₁.den * (a₂.den * b₂.den)
        = (a₁.num * a₂.den) * (b₁.den * b₂.den) := by
          simp only [Nat.mul_left_comm, Nat.mul_comm]
      _ = (a₂.num * a₁.den) * (b₁.den * b₂.den) := by rw [ha]
      _ = a₂.num * b₂.den * (a₁.den * b₁.den) := by
          simp only [Nat.mul_left_comm, Nat.mul_comm]
  have h2 : b₁.num * a₁.den * (a₂.den * b₂.den) = b₂.num * a₂.den * (a₁.den * b₁.den) := by
    calc b₁.num * a₁.den * (a₂.den * b₂.den)
        = (b₁.num * b₂.den) * (a₁.den * a₂.den) := by
          simp only [Nat.mul_left_comm, Nat.mul_comm]
      _ = (b₂.num * b₁.den) * (a₁.den * a₂.den) := by rw [hb]
      _ = b₂.num * a₂.den * (a₁.den * b₁.den) := by
          simp only [Nat.mul_left_comm, Nat.mul_comm]
  rw [h1, h2]

theorem mulRaw_compat {a₁ a₂ b₁ b₂ : QPosRaw}
    (ha : a₁ ≈ a₂) (hb : b₁ ≈ b₂) : mulRaw a₁ b₁ ≈ mulRaw a₂ b₂ := by
  change a₁.num * a₂.den = a₂.num * a₁.den at ha
  change b₁.num * b₂.den = b₂.num * b₁.den at hb
  change (a₁.num * b₁.num) * (a₂.den * b₂.den) = (a₂.num * b₂.num) * (a₁.den * b₁.den)
  calc (a₁.num * b₁.num) * (a₂.den * b₂.den)
      = (a₁.num * a₂.den) * (b₁.num * b₂.den) := by
        simp only [Nat.mul_left_comm, Nat.mul_comm]
    _ = (a₂.num * a₁.den) * (b₂.num * b₁.den) := by rw [ha, hb]
    _ = (a₂.num * b₂.num) * (a₁.den * b₁.den) := by
        simp only [Nat.mul_left_comm, Nat.mul_comm]

theorem invRaw_compat {a₁ a₂ : QPosRaw} (ha : a₁ ≈ a₂) : invRaw a₁ ≈ invRaw a₂ := by
  change a₁.num * a₂.den = a₂.num * a₁.den at ha
  change a₁.den * a₂.num = a₂.den * a₁.num
  rw [Nat.mul_comm a₁.den a₂.num, Nat.mul_comm a₂.den a₁.num, ha]

theorem ltRaw_compat {a₁ a₂ b₁ b₂ : QPosRaw}
    (ha : a₁ ≈ a₂) (hb : b₁ ≈ b₂) : ltRaw a₁ b₁ = ltRaw a₂ b₂ := by
  change a₁.num * a₂.den = a₂.num * a₁.den at ha
  change b₁.num * b₂.den = b₂.num * b₁.den at hb
  apply propext
  unfold ltRaw
  have hpos1 : 0 < a₂.den * b₂.den := Nat.mul_pos a₂.hden b₂.hden
  have hpos2 : 0 < a₁.den * b₁.den := Nat.mul_pos a₁.hden b₁.hden
  constructor
  · intro h
    have h' : (a₁.num * b₁.den) * (a₂.den * b₂.den) < (b₁.num * a₁.den) * (a₂.den * b₂.den) :=
      Nat.mul_lt_mul_of_pos_right h hpos1
    have lhs : (a₁.num * b₁.den) * (a₂.den * b₂.den) = (a₂.num * b₂.den) * (a₁.den * b₁.den) := by
      calc (a₁.num * b₁.den) * (a₂.den * b₂.den)
          = (a₁.num * a₂.den) * (b₁.den * b₂.den) := by simp only [Nat.mul_left_comm, Nat.mul_comm]
        _ = (a₂.num * a₁.den) * (b₁.den * b₂.den) := by rw [ha]
        _ = (a₂.num * b₂.den) * (a₁.den * b₁.den) := by simp only [Nat.mul_left_comm, Nat.mul_comm]
    have rhs : (b₁.num * a₁.den) * (a₂.den * b₂.den) = (b₂.num * a₂.den) * (a₁.den * b₁.den) := by
      calc (b₁.num * a₁.den) * (a₂.den * b₂.den)
          = (b₁.num * b₂.den) * (a₁.den * a₂.den) := by simp only [Nat.mul_left_comm, Nat.mul_comm]
        _ = (b₂.num * b₁.den) * (a₁.den * a₂.den) := by rw [hb]
        _ = (b₂.num * a₂.den) * (a₁.den * b₁.den) := by simp only [Nat.mul_left_comm, Nat.mul_comm]
    rw [lhs, rhs] at h'
    exact Nat.lt_of_mul_lt_mul_right h'
  · intro h
    have h' : (a₂.num * b₂.den) * (a₁.den * b₁.den) < (b₂.num * a₂.den) * (a₁.den * b₁.den) :=
      Nat.mul_lt_mul_of_pos_right h hpos2
    have lhs : (a₁.num * b₁.den) * (a₂.den * b₂.den) = (a₂.num * b₂.den) * (a₁.den * b₁.den) := by
      calc (a₁.num * b₁.den) * (a₂.den * b₂.den)
          = (a₁.num * a₂.den) * (b₁.den * b₂.den) := by simp only [Nat.mul_left_comm, Nat.mul_comm]
        _ = (a₂.num * a₁.den) * (b₁.den * b₂.den) := by rw [ha]
        _ = (a₂.num * b₂.den) * (a₁.den * b₁.den) := by simp only [Nat.mul_left_comm, Nat.mul_comm]
    have rhs : (b₁.num * a₁.den) * (a₂.den * b₂.den) = (b₂.num * a₂.den) * (a₁.den * b₁.den) := by
      calc (b₁.num * a₁.den) * (a₂.den * b₂.den)
          = (b₁.num * b₂.den) * (a₁.den * a₂.den) := by simp only [Nat.mul_left_comm, Nat.mul_comm]
        _ = (b₂.num * b₁.den) * (a₁.den * a₂.den) := by rw [hb]
        _ = (b₂.num * a₂.den) * (a₁.den * b₁.den) := by simp only [Nat.mul_left_comm, Nat.mul_comm]
    rw [← lhs, ← rhs] at h'
    exact Nat.lt_of_mul_lt_mul_right h'

def add : QPos → QPos → QPos :=
  Quotient.lift₂ (fun a b => Quotient.mk QPosSetoid (addRaw a b))
    (fun _ _ _ _ ha hb => Quotient.sound (addRaw_compat ha hb))

def mul : QPos → QPos → QPos :=
  Quotient.lift₂ (fun a b => Quotient.mk QPosSetoid (mulRaw a b))
    (fun _ _ _ _ ha hb => Quotient.sound (mulRaw_compat ha hb))

def inv : QPos → QPos :=
  Quotient.lift (fun a => Quotient.mk QPosSetoid (invRaw a))
    (fun _ _ ha => Quotient.sound (invRaw_compat ha))

def lt : QPos → QPos → Prop :=
  Quotient.lift₂ ltRaw (fun _ _ _ _ ha hb => ltRaw_compat ha hb)

def le (a b : QPos) : Prop := lt a b ∨ a = b

instance : Add QPos := ⟨add⟩
instance : Mul QPos := ⟨mul⟩
instance : LT QPos := ⟨lt⟩
instance : LE QPos := ⟨le⟩

def div (a b : QPos) : QPos := a * inv b
instance : Div QPos := ⟨div⟩

def npow : QPos → Nat → QPos
  | _, 0 => 1
  | x, n + 1 => npow x n * x

theorem add_comm (a b : QPos) : a + b = b + a := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  apply Quotient.sound
  change (a.num * b.den + b.num * a.den) * (b.den * a.den) =
         (b.num * a.den + a.num * b.den) * (a.den * b.den)
  rw [Nat.add_comm (a.num * b.den), Nat.mul_comm b.den a.den]

theorem add_assoc (a b c : QPos) : (a + b) + c = a + (b + c) := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  induction c using Quotient.ind with | _ c =>
  apply Quotient.sound
  change ((a.num * b.den + b.num * a.den) * c.den + c.num * (a.den * b.den)) *
           (a.den * (b.den * c.den)) =
         (a.num * (b.den * c.den) + (b.num * c.den + c.num * b.den) * a.den) *
           (a.den * b.den * c.den)
  have h1 : (a.num * b.den + b.num * a.den) * c.den + c.num * (a.den * b.den) =
            a.num * (b.den * c.den) + (b.num * c.den + c.num * b.den) * a.den := by
    rw [Nat.add_mul, Nat.add_mul, Nat.add_assoc]
    congr 1
    · rw [Nat.mul_assoc]
    · congr 1
      · simp only [Nat.mul_left_comm, Nat.mul_comm]
      · simp only [Nat.mul_left_comm, Nat.mul_comm]
  rw [h1, Nat.mul_assoc]

theorem mul_comm (a b : QPos) : a * b = b * a := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  apply Quotient.sound
  change (a.num * b.num) * (b.den * a.den) = (b.num * a.num) * (a.den * b.den)
  simp only [Nat.mul_left_comm, Nat.mul_comm]

theorem mul_assoc (a b c : QPos) : (a * b) * c = a * (b * c) := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  induction c using Quotient.ind with | _ c =>
  apply Quotient.sound
  change (a.num * b.num * c.num) * (a.den * (b.den * c.den)) =
         (a.num * (b.num * c.num)) * (a.den * b.den * c.den)
  simp only [Nat.mul_assoc]

theorem mul_one (a : QPos) : a * 1 = a := by
  induction a using Quotient.ind with | _ a =>
  apply Quotient.sound
  change (a.num * 1) * a.den = a.num * (a.den * 1)
  simp only [Nat.mul_one]

theorem one_mul (a : QPos) : 1 * a = a := by rw [mul_comm, mul_one]

theorem mul_inv (a : QPos) : a * inv a = 1 := by
  induction a using Quotient.ind with | _ a =>
  apply Quotient.sound
  change (a.num * a.den) * 1 = 1 * (a.den * a.num)
  simp only [Nat.mul_one, Nat.mul_comm]

theorem inv_mul (a : QPos) : inv a * a = 1 := by rw [mul_comm, mul_inv]

theorem left_distrib (a b c : QPos) : a * (b + c) = a * b + a * c := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  induction c using Quotient.ind with | _ c =>
  apply Quotient.sound
  change (a.num * (b.num * c.den + c.num * b.den)) * ((a.den * b.den) * (a.den * c.den)) =
         ((a.num * b.num) * (a.den * c.den) + (a.num * c.num) * (a.den * b.den)) *
           (a.den * (b.den * c.den))
  rw [Nat.mul_add, Nat.add_mul, Nat.add_mul]
  congr 1 <;> simp only [Nat.mul_left_comm, Nat.mul_comm]

theorem right_distrib (a b c : QPos) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem lt_irrefl (a : QPos) : ¬ (a < a) := by
  induction a using Quotient.ind with | _ a =>
  exact Nat.lt_irrefl _

theorem lt_trans {a b c : QPos} (h1 : a < b) (h2 : b < c) : a < c := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  induction c using Quotient.ind with | _ c =>
  change a.num * b.den < b.num * a.den at h1
  change b.num * c.den < c.num * b.den at h2
  change a.num * c.den < c.num * a.den
  have h1' : (a.num * b.den) * c.den < (b.num * a.den) * c.den :=
    Nat.mul_lt_mul_of_pos_right h1 c.hden
  have h2' : (b.num * c.den) * a.den < (c.num * b.den) * a.den :=
    Nat.mul_lt_mul_of_pos_right h2 a.hden
  have hmid : (b.num * a.den) * c.den = (b.num * c.den) * a.den := by
    simp only [Nat.mul_left_comm, Nat.mul_comm]
  rw [hmid] at h1'
  have htot := Nat.lt_trans h1' h2'
  have hl : (a.num * b.den) * c.den = (a.num * c.den) * b.den := by
    simp only [Nat.mul_left_comm, Nat.mul_comm]
  have hr : (c.num * b.den) * a.den = (c.num * a.den) * b.den := by
    simp only [Nat.mul_left_comm, Nat.mul_comm]
  rw [hl, hr] at htot
  exact Nat.lt_of_mul_lt_mul_right htot

theorem lt_trichotomy (a b : QPos) : a < b ∨ a = b ∨ b < a := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  change a.num * b.den < b.num * a.den ∨ _ ∨ b.num * a.den < a.num * b.den
  rcases Nat.lt_trichotomy (a.num * b.den) (b.num * a.den) with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl (Quotient.sound h))
  · exact Or.inr (Or.inr h)

theorem lt_asymm {a b : QPos} (h : a < b) : ¬ (b < a) :=
  fun h' => lt_irrefl a (lt_trans h h')

theorem le_refl (a : QPos) : a ≤ a := Or.inr rfl

theorem le_of_lt {a b : QPos} (h : a < b) : a ≤ b := Or.inl h

theorem le_trans {a b c : QPos} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  rcases h1 with h1 | rfl
  · rcases h2 with h2 | rfl
    · exact Or.inl (lt_trans h1 h2)
    · exact Or.inl h1
  · exact h2

theorem lt_of_le_of_lt {a b c : QPos} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  rcases h1 with h1 | rfl
  · exact lt_trans h1 h2
  · exact h2

theorem lt_of_lt_of_le {a b c : QPos} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  rcases h2 with h2 | rfl
  · exact lt_trans h1 h2
  · exact h1

theorem not_lt_of_le {a b : QPos} (h : a ≤ b) : ¬ (b < a) := by
  rcases h with h | rfl
  · exact lt_asymm h
  · exact lt_irrefl a

theorem le_of_not_lt {a b : QPos} (h : ¬ (b < a)) : a ≤ b := by
  rcases lt_trichotomy a b with h1 | h1 | h1
  · exact Or.inl h1
  · exact Or.inr h1
  · exact False.elim (h h1)

theorem lt_add_right (a b : QPos) : a < a + b := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  change a.num * (a.den * b.den) < (a.num * b.den + b.num * a.den) * a.den
  rw [Nat.add_mul]
  have h1 : a.num * (a.den * b.den) = a.num * b.den * a.den := by
    simp only [Nat.mul_left_comm, Nat.mul_comm]
  rw [h1]
  exact Nat.lt_add_of_pos_right (Nat.mul_pos (Nat.mul_pos b.hnum a.hden) a.hden)

theorem add_lt_add_left {a b : QPos} (c : QPos) (h : a < b) : c + a < c + b := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  induction c using Quotient.ind with | _ c =>
  change a.num * b.den < b.num * a.den at h
  change (c.num * a.den + a.num * c.den) * (c.den * b.den) <
         (c.num * b.den + b.num * c.den) * (c.den * a.den)
  rw [Nat.add_mul, Nat.add_mul]
  have h1 : c.num * a.den * (c.den * b.den) = c.num * b.den * (c.den * a.den) := by
    simp only [Nat.mul_left_comm, Nat.mul_comm]
  rw [h1]
  apply Nat.add_lt_add_left
  have h2 : a.num * c.den * (c.den * b.den) = (a.num * b.den) * (c.den * c.den) := by
    simp only [Nat.mul_left_comm, Nat.mul_comm]
  have h3 : b.num * c.den * (c.den * a.den) = (b.num * a.den) * (c.den * c.den) := by
    simp only [Nat.mul_left_comm, Nat.mul_comm]
  rw [h2, h3]
  exact Nat.mul_lt_mul_of_pos_right h (Nat.mul_pos c.hden c.hden)

theorem add_lt_add {a b c d : QPos} (h1 : a < b) (h2 : c < d) : a + c < b + d := by
  have h3 := add_lt_add_left a h2
  have h4 := add_lt_add_left d h1
  rw [add_comm d a, add_comm d b] at h4
  exact lt_trans h3 h4

theorem mul_lt_mul_left {a b : QPos} (c : QPos) (h : a < b) : c * a < c * b := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  induction c using Quotient.ind with | _ c =>
  change a.num * b.den < b.num * a.den at h
  change (c.num * a.num) * (c.den * b.den) < (c.num * b.num) * (c.den * a.den)
  have h1 : (c.num * a.num) * (c.den * b.den) = (a.num * b.den) * (c.num * c.den) := by
    simp only [Nat.mul_left_comm, Nat.mul_comm]
  have h2 : (c.num * b.num) * (c.den * a.den) = (b.num * a.den) * (c.num * c.den) := by
    simp only [Nat.mul_left_comm, Nat.mul_comm]
  rw [h1, h2]
  exact Nat.mul_lt_mul_of_pos_right h (Nat.mul_pos c.hnum c.hden)

theorem mul_lt_mul_right {a b : QPos} (c : QPos) (h : a < b) : a * c < b * c := by
  rw [mul_comm a c, mul_comm b c]
  exact mul_lt_mul_left c h

theorem mul_lt_mul {a b c d : QPos} (h1 : a < b) (h2 : c < d) : a * c < b * d :=
  lt_trans (mul_lt_mul_right c h1) (mul_lt_mul_left b h2)

theorem mul_le_mul {a b c d : QPos} (h1 : a ≤ b) (h2 : c ≤ d) : a * c ≤ b * d := by
  rcases h1 with h1 | rfl
  · rcases h2 with h2 | rfl
    · exact le_of_lt (mul_lt_mul h1 h2)
    · exact le_of_lt (mul_lt_mul_right c h1)
  · rcases h2 with h2 | rfl
    · exact le_of_lt (mul_lt_mul_left a h2)
    · exact le_refl _

theorem inv_lt_inv {a b : QPos} (h : a < b) : inv b < inv a := by
  have h1 := mul_lt_mul_left (inv a * inv b) h
  have hl : inv a * inv b * a = inv b := by
    rw [mul_comm (inv a) (inv b), mul_assoc, inv_mul, mul_one]
  have hr : inv a * inv b * b = inv a := by
    rw [mul_assoc, inv_mul, mul_one]
  rw [hl, hr] at h1
  exact h1

theorem sub_exists {a b : QPos} (h : a < b) : ∃ c : QPos, a + c = b := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  change a.num * b.den < b.num * a.den at h
  have hpos : 0 < b.num * a.den - a.num * b.den := Nat.sub_pos_of_lt h
  refine ⟨mk (b.num * a.den - a.num * b.den) (a.den * b.den) hpos (Nat.mul_pos a.hden b.hden), ?_⟩
  apply Quotient.sound
  change (a.num * (a.den * b.den) + (b.num * a.den - a.num * b.den) * a.den) * b.den =
         b.num * (a.den * (a.den * b.den))
  have hle : a.num * b.den ≤ b.num * a.den := Nat.le_of_lt h
  have hsub : a.num * (a.den * b.den) + (b.num * a.den - a.num * b.den) * a.den =
              b.num * a.den * a.den := by
    have h1 : a.num * (a.den * b.den) = (a.num * b.den) * a.den := by
      simp only [Nat.mul_left_comm, Nat.mul_comm]
    rw [h1, ← Nat.add_mul, Nat.add_sub_cancel' hle]
  rw [hsub]
  simp only [Nat.mul_left_comm, Nat.mul_comm]

theorem dense {a b : QPos} (h : a < b) : ∃ c : QPos, a < c ∧ c < b := by
  let half : QPos := mk 1 2 (by omega) (by omega)
  have h2 : half + half = 1 := by
    apply Quotient.sound
    change (1 * 2 + 1 * 2) * 1 = 1 * (2 * 2)
    omega
  refine ⟨(a + b) * half, ?_, ?_⟩
  · have h1 : a * (half + half) < (a + b) * half := by
      rw [left_distrib, right_distrib]
      exact add_lt_add_left (a * half) (mul_lt_mul_right half h)
    rwa [h2, mul_one] at h1
  · have h1 : (a + b) * half < b * (half + half) := by
      rw [left_distrib, right_distrib, add_comm (a * half)]
      exact add_lt_add_left (b * half) (mul_lt_mul_right half h)
    rwa [h2, mul_one] at h1

theorem exists_lt (a : QPos) : ∃ b : QPos, b < a := by
  let half : QPos := mk 1 2 (by omega) (by omega)
  have hhalf : half < 1 := by
    change 1 * 1 < 1 * 2; omega
  exact ⟨a * half, by simpa [mul_one] using mul_lt_mul_left a hhalf⟩

theorem exists_gt (a : QPos) : ∃ b : QPos, a < b :=
  ⟨a + 1, lt_add_right a 1⟩

theorem npow_pos_lt {a b : QPos} {n : Nat} (hn : 0 < n) (h : a < b) :
    npow a n < npow b n := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simpa [npow, one_mul] using h
    | succ m =>
      exact mul_lt_mul (ih (by omega)) h

theorem npow_mul (a b : QPos) (n : Nat) : npow (a * b) n = npow a n * npow b n := by
  induction n with
  | zero => simp [npow, one_mul]
  | succ k ih =>
    simp only [npow, ih]
    calc npow a k * npow b k * (a * b)
        = npow a k * (npow b k * a) * b := by rw [← mul_assoc, mul_assoc (npow a k)]
      _ = npow a k * (a * npow b k) * b := by rw [mul_comm (npow b k) a]
      _ = (npow a k * a) * (npow b k * b) := by rw [← mul_assoc, mul_assoc (npow a k * a)]

theorem npow_add (a : QPos) (m n : Nat) : npow a (m + n) = npow a m * npow a n := by
  induction n with
  | zero => simp [npow, mul_one]
  | succ k ih =>
    rw [Nat.add_succ, npow, ih, npow, mul_assoc]

theorem npow_npow (a : QPos) (m n : Nat) : npow (npow a m) n = npow a (m * n) := by
  induction n with
  | zero => simp [npow]
  | succ k ih =>
    rw [npow, ih, Nat.mul_succ, npow_add]

theorem npow_one (n : Nat) : npow 1 n = 1 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [npow, ih, mul_one]

theorem archimedean (a b : QPos) : ∃ (n : Nat) (hn : 0 < n), b < ofNat n hn * a := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  let N := b.num * a.den + 1
  have hN : 0 < N := by omega
  refine ⟨N, hN, ?_⟩
  change b.num * (1 * a.den) < (N * a.num) * b.den
  rw [Nat.one_mul]
  have h1 : b.num * a.den < N := by omega
  have h2 : 1 ≤ a.num * b.den := Nat.mul_pos a.hnum b.hden
  calc b.num * a.den < N := h1
    _ = N * 1 := (Nat.mul_one N).symm
    _ ≤ N * (a.num * b.den) := Nat.mul_le_mul_left N h2
    _ = (N * a.num) * b.den := (Nat.mul_assoc N a.num b.den).symm

theorem ofNat_add (m n : Nat) (hm : 0 < m) (hn : 0 < n) :
    ofNat (m + n) (Nat.add_pos_left hm n) = ofNat m hm + ofNat n hn := by
  apply Quotient.sound
  change (m + n) * (1 * 1) = (m * 1 + n * 1) * 1
  omega

theorem ofNat_mul (m n : Nat) (hm : 0 < m) (hn : 0 < n) :
    ofNat (m * n) (Nat.mul_pos hm hn) = ofNat m hm * ofNat n hn := by
  apply Quotient.sound
  change (m * n) * (1 * 1) = (m * n) * 1
  simp only [Nat.mul_one]

theorem bernoulli (x : QPos) (n : Nat) (hn : 0 < n) :
    1 + ofNat n hn * x ≤ npow (1 + x) n := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      simp only [npow, one_mul]
      have h1 : ofNat 1 hn = 1 := rfl
      rw [h1, one_mul]
      exact le_refl _
    | succ m =>
      have hm : 0 < m + 1 := by omega
      have hih := ih hm
      rw [npow]
      have hstep : (1 + ofNat (m + 1) hm * x) * (1 + x) ≤ npow (1 + x) (m + 1) * (1 + x) :=
        mul_le_mul hih (le_refl _)
      have hexp : (1 + ofNat (m + 1) hm * x) * (1 + x) =
          1 + ofNat (m + 2) hn * x + (ofNat (m + 1) hm * x) * x := by
        rw [right_distrib, one_mul, left_distrib, mul_one]
        have hadd : ofNat (m + 2) hn = ofNat (m + 1) hm + 1 := by
          have := ofNat_add (m + 1) 1 hm (by omega)
          exact this
        rw [hadd, right_distrib, one_mul]
        have hlc : ∀ a b c : QPos, a + (b + c) = b + (a + c) := fun a b c => by
          rw [← add_assoc, add_comm a b, add_assoc]
        simp only [add_assoc, add_comm, hlc]
      have hlt : 1 + ofNat (m + 2) hn * x < (1 + ofNat (m + 1) hm * x) * (1 + x) := by
        rw [hexp]
        exact lt_add_right _ _
      exact le_trans (le_of_lt hlt) hstep

end QPos

-- ============================================================================
-- SECTION 2: POSITIVE REALS (PosReal = Dedekind cuts of QPos)
-- ============================================================================

structure PosReal where
  L : QPos → Prop
  nonempty : ∃ q, L q
  bounded : ∃ q, ¬ L q
  down : ∀ {p q}, p < q → L q → L p
  open_up : ∀ {p}, L p → ∃ q, p < q ∧ L q

namespace PosReal

theorem ext {x y : PosReal} (h : ∀ q, x.L q ↔ y.L q) : x = y := by
  cases x; cases y; congr; funext q; exact propext (h q)

theorem not_L_up {x : PosReal} {p q : QPos} (h : p ≤ q) (hp : ¬ x.L p) : ¬ x.L q := by
  intro hq
  rcases h with hlt | rfl
  · exact hp (x.down hlt hq)
  · exact hp hq

theorem lt_of_L_of_not_L {x : PosReal} {p q : QPos} (hp : x.L p) (hq : ¬ x.L q) : p < q := by
  rcases QPos.lt_trichotomy p q with h | rfl | h
  · exact h
  · exact False.elim (hq hp)
  · exact False.elim (hq (x.down h hp))

def ofQPos (r : QPos) : PosReal where
  L q := q < r
  nonempty := QPos.exists_lt r
  bounded := ⟨r, QPos.lt_irrefl r⟩
  down h1 h2 := QPos.lt_trans h1 h2
  open_up h := QPos.dense h

def one : PosReal := ofQPos 1
instance : One PosReal := ⟨one⟩

def le (x y : PosReal) : Prop := ∀ q, x.L q → y.L q
def lt (x y : PosReal) : Prop := ∃ q, ¬ x.L q ∧ y.L q

instance : LE PosReal := ⟨le⟩
instance : LT PosReal := ⟨lt⟩

theorem le_refl (x : PosReal) : x ≤ x := fun _ h => h
theorem le_trans {x y z : PosReal} (h1 : x ≤ y) (h2 : y ≤ z) : x ≤ z :=
  fun q hq => h2 q (h1 q hq)
theorem le_antisymm {x y : PosReal} (h1 : x ≤ y) (h2 : y ≤ x) : x = y :=
  ext fun q => ⟨h1 q, h2 q⟩

theorem le_of_lt {x y : PosReal} (h : x < y) : x ≤ y := by
  rcases h with ⟨r, hxr, hyr⟩
  intro q hxq
  exact y.down (lt_of_L_of_not_L hxq hxr) hyr

theorem lt_irrefl (x : PosReal) : ¬ (x < x) := by
  rintro ⟨q, h1, h2⟩; exact h1 h2

theorem lt_of_le_of_lt {x y z : PosReal} (h1 : x ≤ y) (h2 : y < z) : x < z := by
  rcases h2 with ⟨q, hyq, hzq⟩
  exact ⟨q, fun hxq => hyq (h1 q hxq), hzq⟩

theorem lt_of_lt_of_le {x y z : PosReal} (h1 : x < y) (h2 : y ≤ z) : x < z := by
  rcases h1 with ⟨q, hxq, hyq⟩
  exact ⟨q, hxq, h2 q hyq⟩

theorem lt_trans {x y z : PosReal} (h1 : x < y) (h2 : y < z) : x < z :=
  lt_of_lt_of_le h1 (le_of_lt h2)

theorem lt_trichotomy (x y : PosReal) : x < y ∨ x = y ∨ y < x := by
  by_cases h1 : x < y
  · exact Or.inl h1
  · by_cases h2 : y < x
    · exact Or.inr (Or.inr h2)
    · refine Or.inr (Or.inl (ext fun q => ⟨?_, ?_⟩))
      · intro hxq
        exact Classical.byContradiction fun hyq => h2 ⟨q, hyq, hxq⟩
      · intro hyq
        exact Classical.byContradiction fun hxq => h1 ⟨q, hxq, hyq⟩

theorem not_lt_of_le {x y : PosReal} (h : x ≤ y) : ¬ (y < x) := by
  rintro ⟨q, hyq, hxq⟩; exact hyq (h q hxq)

theorem le_of_not_lt {x y : PosReal} (h : ¬ (y < x)) : x ≤ y := fun q hxq =>
  Classical.byContradiction fun hyq => h ⟨q, hyq, hxq⟩

-- Gap lemma for Dedekind cuts: for any ε > 0, there exist p ∈ L, q ∉ L with q - p < ε
-- Multiplicative version: for any r > 1, ∃ p ∈ L, q ∉ L with q < r * p
theorem approx_add (x : PosReal) (eps : QPos) : ∃ p q : QPos, x.L p ∧ ¬ x.L q ∧ q < p + eps := by
  rcases x.nonempty with ⟨p0, hp0⟩
  rcases x.bounded with ⟨b0, hb0⟩
  rcases QPos.archimedean eps b0 with ⟨N, hN, hNb⟩
  -- Induct on k from 0 to N: find largest k with x.L (p0 + k * eps)
  have hnotN : ¬ x.L (p0 + QPos.ofNat N hN * eps) := by
    apply not_L_up _ hb0
    exact QPos.le_of_lt (QPos.lt_trans hNb (by rw [QPos.add_comm]; exact QPos.lt_add_right _ _))
  -- Find minimal k ≥ 1 such that ¬ x.L (p0 + k * eps)
  suffices h : ∀ k : Nat, (∃ hk : 0 < k, ¬ x.L (p0 + QPos.ofNat k hk * eps)) →
      ∃ p q : QPos, x.L p ∧ ¬ x.L q ∧ q < p + eps by
    exact h N ⟨hN, hnotN⟩
  intro k
  induction k with
  | zero => rintro ⟨hk, _⟩; omega
  | succ m ih =>
    rintro ⟨hm1, hnot⟩
    cases m with
    | zero =>
      have h1 : QPos.ofNat 1 hm1 * eps = eps := QPos.one_mul eps
      rw [h1] at hnot
      rcases x.open_up hp0 with ⟨p', hp0p', hp'⟩
      exact ⟨p', p0 + eps, hp', hnot, by
        rw [QPos.add_comm p0 eps, QPos.add_comm p' eps]
        exact QPos.add_lt_add_left eps hp0p'⟩
    | succ j =>
      have hj : 0 < j + 1 := by omega
      by_cases hprev : x.L (p0 + QPos.ofNat (j + 1) hj * eps)
      · rcases x.open_up hprev with ⟨p', hp_lt, hp'⟩
        refine ⟨p', p0 + QPos.ofNat (j + 2) hm1 * eps, hp', hnot, ?_⟩
        have hstep : p0 + QPos.ofNat (j + 2) hm1 * eps =
            (p0 + QPos.ofNat (j + 1) hj * eps) + eps := by
          have ha : QPos.ofNat (j + 2) hm1 = QPos.ofNat (j + 1) hj + 1 :=
            QPos.ofNat_add (j + 1) 1 hj (by omega)
          rw [ha, QPos.right_distrib, QPos.one_mul, QPos.add_assoc]
        rw [hstep, QPos.add_comm _ eps, QPos.add_comm p' eps]
        exact QPos.add_lt_add_left eps hp_lt
      · exact ih ⟨hj, hprev⟩

theorem approx_mul (x : PosReal) (r : QPos) (hr : 1 < r) :
    ∃ p q : QPos, x.L p ∧ ¬ x.L q ∧ q < r * p := by
  rcases QPos.sub_exists hr with ⟨d, hd⟩
  rcases x.nonempty with ⟨p0, hp0⟩
  rcases approx_add x (d * p0) with ⟨p, q, hp, hq, hlt⟩
  -- Ensure p ≥ p0 by replacing p with max(p, p0)
  rcases QPos.lt_trichotomy p p0 with hpp0 | rfl | hp0p
  · -- p < p0, so p0 ∈ L and q < p + d*p0 < p0 + d*p0 = r * p0
    refine ⟨p0, q, hp0, hq, ?_⟩
    have h1 : p + d * p0 < p0 + d * p0 := by
      rw [QPos.add_comm p, QPos.add_comm p0]
      exact QPos.add_lt_add_left _ hpp0
    have h2 : p0 + d * p0 = r * p0 := by
      rw [← hd, QPos.right_distrib, QPos.one_mul]
    rw [← h2]
    exact QPos.lt_trans hlt h1
  · refine ⟨p, q, hp, hq, ?_⟩
    have h2 : p + d * p = r * p := by
      rw [← hd, QPos.right_distrib, QPos.one_mul]
    rwa [← h2]
  · refine ⟨p, q, hp, hq, ?_⟩
    have h1 : p + d * p0 < p + d * p :=
      QPos.add_lt_add_left p (QPos.mul_lt_mul_left d hp0p)
    have h2 : p + d * p = r * p := by
      rw [← hd, QPos.right_distrib, QPos.one_mul]
    rw [← h2]
    exact QPos.lt_trans hlt h1

def add (x y : PosReal) : PosReal where
  L r := ∃ p q, x.L p ∧ y.L q ∧ r = p + q
  nonempty := by
    rcases x.nonempty with ⟨p, hp⟩
    rcases y.nonempty with ⟨q, hq⟩
    exact ⟨p + q, p, q, hp, hq, rfl⟩
  bounded := by
    rcases x.bounded with ⟨bx, hbx⟩
    rcases y.bounded with ⟨by_, hby⟩
    refine ⟨bx + by_, ?_⟩
    rintro ⟨p, q, hp, hq, heq⟩
    have h1 := lt_of_L_of_not_L hp hbx
    have h2 := lt_of_L_of_not_L hq hby
    have h3 := QPos.add_lt_add h1 h2
    rw [← heq] at h3
    exact QPos.lt_irrefl _ h3
  down := by
    intro r₁ r₂ hlt ⟨p, q, hp, hq, heq⟩
    -- r₁ < p + q, scale p and q by r₁ / (p + q)
    let t := r₁ * QPos.inv r₂
    have ht1 : t < 1 := by
      have h1 := QPos.mul_lt_mul_right (QPos.inv r₂) hlt
      rwa [QPos.mul_inv] at h1
    refine ⟨p * t, q * t, x.down ?_ hp, y.down ?_ hq, ?_⟩
    · simpa [QPos.mul_one] using QPos.mul_lt_mul_left p ht1
    · simpa [QPos.mul_one] using QPos.mul_lt_mul_left q ht1
    · rw [← QPos.right_distrib, ← heq]
      show r₁ = r₂ * (r₁ * QPos.inv r₂)
      rw [QPos.mul_comm r₁, ← QPos.mul_assoc, QPos.mul_inv, QPos.one_mul]
  open_up := by
    intro r ⟨p, q, hp, hq, heq⟩
    rcases x.open_up hp with ⟨p', hp', hxp'⟩
    refine ⟨p' + q, ?_, p', q, hxp', hq, rfl⟩
    rw [heq, QPos.add_comm p q, QPos.add_comm p' q]
    exact QPos.add_lt_add_left q hp'

def mul (x y : PosReal) : PosReal where
  L r := ∃ p q, x.L p ∧ y.L q ∧ r = p * q
  nonempty := by
    rcases x.nonempty with ⟨p, hp⟩
    rcases y.nonempty with ⟨q, hq⟩
    exact ⟨p * q, p, q, hp, hq, rfl⟩
  bounded := by
    rcases x.bounded with ⟨bx, hbx⟩
    rcases y.bounded with ⟨by_, hby⟩
    refine ⟨bx * by_, ?_⟩
    rintro ⟨p, q, hp, hq, heq⟩
    have h1 := lt_of_L_of_not_L hp hbx
    have h2 := lt_of_L_of_not_L hq hby
    have h3 := QPos.mul_lt_mul h1 h2
    rw [← heq] at h3
    exact QPos.lt_irrefl _ h3
  down := by
    intro r₁ r₂ hlt ⟨p, q, hp, hq, heq⟩
    refine ⟨r₁ * QPos.inv q, q, x.down ?_ hp, hq, ?_⟩
    · have h1 := QPos.mul_lt_mul_right (QPos.inv q) hlt
      rw [heq, QPos.mul_assoc, QPos.mul_inv, QPos.mul_one] at h1
      exact h1
    · rw [QPos.mul_assoc, QPos.inv_mul, QPos.mul_one]
  open_up := by
    intro r ⟨p, q, hp, hq, heq⟩
    rcases x.open_up hp with ⟨p', hp', hxp'⟩
    refine ⟨p' * q, ?_, p', q, hxp', hq, rfl⟩
    rw [heq]
    exact QPos.mul_lt_mul_right q hp'

def inv (x : PosReal) : PosReal where
  L r := ∃ q₁ q₂ : QPos, q₁ < q₂ ∧ ¬ x.L q₁ ∧ r * q₂ < 1
  nonempty := by
    rcases x.bounded with ⟨q₁, hq₁⟩
    rcases QPos.exists_gt q₁ with ⟨q₂, h12⟩
    rcases QPos.exists_lt (QPos.inv q₂) with ⟨r, hr⟩
    refine ⟨r, q₁, q₂, h12, hq₁, ?_⟩
    have h := QPos.mul_lt_mul_right q₂ hr
    rwa [QPos.inv_mul] at h
  bounded := by
    rcases x.nonempty with ⟨p, hp⟩
    refine ⟨QPos.inv p, ?_⟩
    rintro ⟨q₁, q₂, h12, hq₁, hlt⟩
    have hpq₁ := lt_of_L_of_not_L hp hq₁
    have hpq₂ := QPos.lt_trans hpq₁ h12
    have h1 := QPos.mul_lt_mul_left (QPos.inv p) hpq₂
    rw [QPos.inv_mul] at h1
    exact QPos.lt_asymm h1 hlt
  down := by
    intro r₁ r₂ hlt ⟨q₁, q₂, h12, hq₁, hr₂⟩
    exact ⟨q₁, q₂, h12, hq₁, QPos.lt_trans (QPos.mul_lt_mul_right q₂ hlt) hr₂⟩
  open_up := by
    intro r ⟨q₁, q₂, h12, hq₁, hr⟩
    have hr' : r < QPos.inv q₂ := by
      have h := QPos.mul_lt_mul_right (QPos.inv q₂) hr
      rwa [QPos.mul_assoc, QPos.mul_inv, QPos.mul_one, QPos.one_mul] at h
    rcases QPos.dense hr' with ⟨r', hrr', hr'q⟩
    refine ⟨r', hrr', q₁, q₂, h12, hq₁, ?_⟩
    have h := QPos.mul_lt_mul_right q₂ hr'q
    rwa [QPos.inv_mul] at h

instance : Add PosReal := ⟨add⟩
instance : Mul PosReal := ⟨mul⟩

theorem add_comm (x y : PosReal) : x + y = y + x := by
  apply ext; intro r; constructor
  · rintro ⟨p, q, hp, hq, heq⟩; exact ⟨q, p, hq, hp, by rw [QPos.add_comm]; exact heq⟩
  · rintro ⟨p, q, hp, hq, heq⟩; exact ⟨q, p, hq, hp, by rw [QPos.add_comm]; exact heq⟩

theorem add_assoc (x y z : PosReal) : (x + y) + z = x + (y + z) := by
  apply ext; intro r; constructor
  · rintro ⟨pq, c, ⟨a, b, ha, hb, rfl⟩, hc, rfl⟩
    exact ⟨a, b + c, ha, ⟨b, c, hb, hc, rfl⟩, QPos.add_assoc a b c⟩
  · rintro ⟨a, bc, ha, ⟨b, c, hb, hc, rfl⟩, rfl⟩
    exact ⟨a + b, c, ⟨a, b, ha, hb, rfl⟩, hc, (QPos.add_assoc a b c).symm⟩

theorem mul_comm (x y : PosReal) : x * y = y * x := by
  apply ext; intro r; constructor
  · rintro ⟨p, q, hp, hq, heq⟩; exact ⟨q, p, hq, hp, by rw [QPos.mul_comm]; exact heq⟩
  · rintro ⟨p, q, hp, hq, heq⟩; exact ⟨q, p, hq, hp, by rw [QPos.mul_comm]; exact heq⟩

theorem mul_assoc (x y z : PosReal) : (x * y) * z = x * (y * z) := by
  apply ext; intro r; constructor
  · rintro ⟨pq, c, ⟨a, b, ha, hb, rfl⟩, hc, rfl⟩
    exact ⟨a, b * c, ha, ⟨b, c, hb, hc, rfl⟩, QPos.mul_assoc a b c⟩
  · rintro ⟨a, bc, ha, ⟨b, c, hb, hc, rfl⟩, rfl⟩
    exact ⟨a * b, c, ⟨a, b, ha, hb, rfl⟩, hc, (QPos.mul_assoc a b c).symm⟩

theorem mul_one (x : PosReal) : x * 1 = x := by
  apply ext; intro r; constructor
  · rintro ⟨p, q, hp, hq, rfl⟩
    have hlt : p * q < p := by simpa [QPos.mul_one] using QPos.mul_lt_mul_left p hq
    exact x.down hlt hp
  · intro hr
    rcases x.open_up hr with ⟨p, hrp, hp⟩
    refine ⟨p, r * QPos.inv p, hp, ?_, ?_⟩
    · change r * QPos.inv p < 1
      have h := QPos.mul_lt_mul_right (QPos.inv p) hrp
      rwa [QPos.mul_inv] at h
    · rw [QPos.mul_comm r, ← QPos.mul_assoc, QPos.mul_inv, QPos.one_mul]

theorem one_mul (x : PosReal) : 1 * x = x := by rw [mul_comm, mul_one]

theorem left_distrib (x y z : PosReal) : x * (y + z) = x * y + x * z := by
  apply ext; intro r; constructor
  · rintro ⟨a, bc, ha, ⟨b, c, hb, hc, rfl⟩, rfl⟩
    exact ⟨a * b, a * c, ⟨a, b, ha, hb, rfl⟩, ⟨a, c, ha, hc, rfl⟩, QPos.left_distrib a b c⟩
  · rintro ⟨ab, ac, ⟨a₁, b, ha₁, hb, rfl⟩, ⟨a₂, c, ha₂, hc, rfl⟩, rfl⟩
    rcases QPos.lt_trichotomy a₁ a₂ with hlt | rfl | hgt
    · have hmem : (x * (y + z)).L (a₂ * (b + c)) := ⟨a₂, b + c, ha₂, ⟨b, c, hb, hc, rfl⟩, rfl⟩
      have hlt' : a₁ * b + a₂ * c < a₂ * (b + c) := by
        rw [QPos.left_distrib, QPos.add_comm (a₁ * b), QPos.add_comm (a₂ * b)]
        exact QPos.add_lt_add_left (a₂ * c) (QPos.mul_lt_mul_right b hlt)
      exact (x * (y + z)).down hlt' hmem
    · exact ⟨a₁, b + c, ha₁, ⟨b, c, hb, hc, rfl⟩, (QPos.left_distrib a₁ b c).symm⟩
    · have hmem : (x * (y + z)).L (a₁ * (b + c)) := ⟨a₁, b + c, ha₁, ⟨b, c, hb, hc, rfl⟩, rfl⟩
      have hlt' : a₁ * b + a₂ * c < a₁ * (b + c) := by
        rw [QPos.left_distrib]
        exact QPos.add_lt_add_left (a₁ * b) (QPos.mul_lt_mul_right c hgt)
      exact (x * (y + z)).down hlt' hmem

theorem right_distrib (x y z : PosReal) : (x + y) * z = x * z + y * z := by
  rw [mul_comm, left_distrib, mul_comm z x, mul_comm z y]

theorem mul_inv (x : PosReal) : x * inv x = 1 := by
  apply ext; intro r; constructor
  · rintro ⟨p, s, hp, ⟨q₁, q₂, h12, hq₁, hs⟩, rfl⟩
    show p * s < 1
    have hpq₁ := lt_of_L_of_not_L hp hq₁
    have hpq₂ := QPos.lt_trans hpq₁ h12
    have h1 := QPos.mul_lt_mul_right s hpq₂
    rw [QPos.mul_comm q₂ s] at h1
    exact QPos.lt_trans h1 hs
  · intro hr
    show (x * inv x).L r
    change r < 1 at hr
    have hinv_r : 1 < QPos.inv r := by
      have h := QPos.mul_lt_mul_right (QPos.inv r) hr
      rwa [QPos.mul_inv, QPos.one_mul] at h
    rcases QPos.dense hinv_r with ⟨t, h1t, htr⟩
    rcases approx_mul x t h1t with ⟨p, q₁, hp, hq₁, hlt⟩
    -- q₁ < t * p < (1/r) * p, so r * q₁ < p. Pick q₂ between q₁ and (1/r)*p.
    have hq₁_lt : q₁ < QPos.inv r * p :=
      QPos.lt_trans hlt (QPos.mul_lt_mul_right p htr)
    rcases QPos.dense hq₁_lt with ⟨q₂, h12, hq₂⟩
    refine ⟨p, r * QPos.inv p, hp, ⟨q₁, q₂, h12, hq₁, ?_⟩, ?_⟩
    · have h1 := QPos.mul_lt_mul_left r hq₂
      rw [← QPos.mul_assoc, QPos.mul_inv, QPos.one_mul] at h1
      have h2 := QPos.mul_lt_mul_right (QPos.inv p) h1
      rw [QPos.mul_inv] at h2
      have h3 : r * QPos.inv p * q₂ = r * q₂ * QPos.inv p := by
        rw [QPos.mul_assoc, QPos.mul_comm (QPos.inv p) q₂, ← QPos.mul_assoc]
      rwa [h3]
    · rw [QPos.mul_comm r, ← QPos.mul_assoc, QPos.mul_inv, QPos.one_mul]

theorem inv_mul (x : PosReal) : inv x * x = 1 := by rw [mul_comm, mul_inv]

theorem lt_add_right (x y : PosReal) : x < x + y := by
  rcases y.nonempty with ⟨q, hq⟩
  rcases approx_add x q with ⟨p, r, hp, hr, hlt⟩
  exact ⟨r, hr, (x + y).down hlt ⟨p, q, hp, hq, rfl⟩⟩

theorem add_lt_add_left {x y : PosReal} (z : PosReal) (h : x < y) : z + x < z + y := by
  rcases h with ⟨q₁, hxq₁, hyq₁⟩
  rcases y.open_up hyq₁ with ⟨q₂, h12, hyq₂⟩
  rcases QPos.sub_exists h12 with ⟨d, hd⟩
  rcases approx_add z d with ⟨p₁, p₂, hzp₁, hzp₂, hp12⟩
  refine ⟨p₂ + q₁, ?_, ?_⟩
  · rintro ⟨a, b, hza, hxb, heq⟩
    have ha := lt_of_L_of_not_L hza hzp₂
    have hb := lt_of_L_of_not_L hxb hxq₁
    have hab := QPos.add_lt_add ha hb
    rw [← heq] at hab
    exact QPos.lt_irrefl _ hab
  · have hlt : p₂ + q₁ < p₁ + q₂ := by
      rw [← hd, ← QPos.add_assoc, QPos.add_comm p₁ q₁, QPos.add_assoc, QPos.add_comm p₂ q₁]
      exact QPos.add_lt_add_left q₁ hp12
    exact (z + y).down hlt ⟨p₁, q₂, hzp₁, hyq₂, rfl⟩

theorem add_le_add_left {x y : PosReal} (z : PosReal) (h : x ≤ y) : z + x ≤ z + y := by
  intro r ⟨a, b, ha, hb, heq⟩
  exact ⟨a, b, ha, h b hb, heq⟩

theorem add_cancel_left {x y z : PosReal} (h : z + x = z + y) : x = y := by
  rcases lt_trichotomy x y with hlt | heq | hgt
  · have h1 := add_lt_add_left z hlt
    rw [h] at h1
    exact False.elim (lt_irrefl _ h1)
  · exact heq
  · have h1 := add_lt_add_left z hgt
    rw [h] at h1
    exact False.elim (lt_irrefl _ h1)

theorem mul_lt_mul_left {x y : PosReal} (z : PosReal) (h : x < y) : z * x < z * y := by
  rcases h with ⟨q₁, hxq₁, hyq₁⟩
  rcases y.open_up hyq₁ with ⟨q₂, h12, hyq₂⟩
  have hr : 1 < q₂ * QPos.inv q₁ := by
    have h1 := QPos.mul_lt_mul_right (QPos.inv q₁) h12
    rwa [QPos.mul_inv] at h1
  rcases approx_mul z (q₂ * QPos.inv q₁) hr with ⟨p₁, p₂, hzp₁, hzp₂, hp12⟩
  refine ⟨p₂ * q₁, ?_, ?_⟩
  · rintro ⟨a, b, hza, hxb, heq⟩
    have ha := lt_of_L_of_not_L hza hzp₂
    have hb := lt_of_L_of_not_L hxb hxq₁
    have hab := QPos.mul_lt_mul ha hb
    rw [← heq] at hab
    exact QPos.lt_irrefl _ hab
  · have hlt : p₂ * q₁ < p₁ * q₂ := by
      have h1 := QPos.mul_lt_mul_right q₁ hp12
      have h2 : q₂ * QPos.inv q₁ * p₁ * q₁ = p₁ * q₂ := by
        rw [QPos.mul_assoc (q₂ * QPos.inv q₁), QPos.mul_comm p₁ q₁, ← QPos.mul_assoc,
            QPos.mul_assoc q₂, QPos.inv_mul, QPos.mul_one, QPos.mul_comm]
      rwa [h2] at h1
    exact (z * y).down hlt ⟨p₁, q₂, hzp₁, hyq₂, rfl⟩

theorem mul_le_mul_left {x y : PosReal} (z : PosReal) (h : x ≤ y) : z * x ≤ z * y := by
  intro r ⟨a, b, ha, hb, heq⟩
  exact ⟨a, b, ha, h b hb, heq⟩

theorem sub_exists {x y : PosReal} (h : x < y) : ∃ z : PosReal, x + z = y := by
  -- z.L r := ∃ p, ¬ x.L p ∧ y.L (p + r) -- wait: if x is rational p, ¬ x.L p and y.L (p + r) works!
  -- Actually: z.L r := ∃ p q, p < q ∧ ¬ x.L p ∧ y.L (q + r) is cleaner? No:
  -- Simply z.L r := ∃ r', r < r' ∧ ∃ p, ¬ x.L p ∧ y.L (p + r')!
  -- Wait: even simpler: z.L r := ∃ p q, x.L p ∧ ... no, we want p ≥ x!
  -- Let's check: y.L (p + r) with ¬ x.L p means p + r < y and p ≥ x, so r < y - p ≤ y - x!
  -- And if r < y - x, pick d > 0 with r + d < y - x, wait: pick q₁, q₂ with x < q₁ < q₂ < y...
  let z : PosReal := {
    L := fun r => ∃ p : QPos, ¬ x.L p ∧ y.L (p + r)
    nonempty := by
      rcases h with ⟨q₁, hxq₁, hyq₁⟩
      rcases y.open_up hyq₁ with ⟨q₂, h12, hyq₂⟩
      rcases QPos.sub_exists h12 with ⟨d, hd⟩
      exact ⟨d, q₁, hxq₁, by rwa [hd]⟩
    bounded := by
      rcases y.bounded with ⟨by_, hby⟩
      refine ⟨by_, ?_⟩
      rintro ⟨p, _, hy⟩
      have hlt : by_ < p + by_ := by rw [QPos.add_comm]; exact QPos.lt_add_right by_ p
      exact hby (y.down hlt hy)
    down := by
      intro r₁ r₂ hlt ⟨p, hxp, hy⟩
      exact ⟨p, hxp, y.down (QPos.add_lt_add_left p hlt) hy⟩
    open_up := by
      intro r ⟨p, hxp, hy⟩
      rcases y.open_up hy with ⟨u, hlt, hyu⟩
      rcases QPos.sub_exists hlt with ⟨d, hd⟩
      refine ⟨r + d, QPos.lt_add_right r d, p, hxp, ?_⟩
      rwa [← QPos.add_assoc, hd]
  }
  refine ⟨z, ?_⟩
  apply ext; intro s; constructor
  · rintro ⟨a, b, hxa, ⟨p, hxp, hypb⟩, rfl⟩
    have hap := lt_of_L_of_not_L hxa hxp
    have hlt : a + b < p + b := by
      rw [QPos.add_comm a b, QPos.add_comm p b]
      exact QPos.add_lt_add_left b hap
    exact y.down hlt hypb
  · intro hys
    rcases y.open_up hys with ⟨t, hst, hyt⟩
    rcases QPos.sub_exists hst with ⟨d, hd⟩
    rcases approx_add x d with ⟨a, p, hxa, hxp, hpad⟩
    rcases QPos.lt_trichotomy a s with has | rfl | hsa
    · rcases QPos.sub_exists has with ⟨b, hab⟩
      refine ⟨a, b, hxa, ⟨p, hxp, ?_⟩, hab.symm⟩
      have hlt : p + b < t := by
        rw [← hd, ← hab]
        have h1 : p + b < (a + d) + b := by
          rw [QPos.add_comm p b, QPos.add_comm (a + d) b]
          exact QPos.add_lt_add_left b hpad
        have h2 : (a + d) + b = (a + b) + d := by
          rw [QPos.add_assoc, QPos.add_comm d b, ← QPos.add_assoc]
        rwa [h2] at h1
      exact y.down hlt hyt
    · rcases z.nonempty with ⟨b0, hb0⟩
      rcases QPos.lt_trichotomy b0 a with hb0s | rfl | hsb0
      · rcases QPos.sub_exists hb0s with ⟨a', ha'⟩
        have ha's : a' < a := by rw [← ha', QPos.add_comm]; exact QPos.lt_add_right a' b0
        exact ⟨a', b0, x.down ha's hxa, hb0, by rw [QPos.add_comm]; exact ha'.symm⟩
      · rcases QPos.exists_lt b0 with ⟨b, hbs⟩
        rcases QPos.sub_exists hbs with ⟨a', ha'⟩
        have ha's : a' < b0 := by rw [← ha', QPos.add_comm]; exact QPos.lt_add_right a' b
        exact ⟨a', b, x.down ha's hxa, z.down hbs hb0, by rw [QPos.add_comm]; exact ha'.symm⟩
      · rcases QPos.exists_lt a with ⟨b, hbs⟩
        rcases QPos.sub_exists hbs with ⟨a', ha'⟩
        have ha's : a' < a := by rw [← ha', QPos.add_comm]; exact QPos.lt_add_right a' b
        exact ⟨a', b, x.down ha's hxa, z.down (QPos.lt_trans hbs hsb0) hb0, by rw [QPos.add_comm]; exact ha'.symm⟩
    · have hxs : x.L s := x.down hsa hxa
      rcases z.nonempty with ⟨b0, hb0⟩
      rcases QPos.lt_trichotomy b0 s with hb0s | rfl | hsb0
      · rcases QPos.sub_exists hb0s with ⟨a', ha'⟩
        have ha's : a' < s := by rw [← ha', QPos.add_comm]; exact QPos.lt_add_right a' b0
        exact ⟨a', b0, x.down ha's hxs, hb0, by rw [QPos.add_comm]; exact ha'.symm⟩
      · rcases QPos.exists_lt b0 with ⟨b, hbs⟩
        rcases QPos.sub_exists hbs with ⟨a', ha'⟩
        have ha's : a' < b0 := by rw [← ha', QPos.add_comm]; exact QPos.lt_add_right a' b
        exact ⟨a', b, x.down ha's hxs, z.down hbs hb0, by rw [QPos.add_comm]; exact ha'.symm⟩
      · rcases QPos.exists_lt s with ⟨b, hbs⟩
        rcases QPos.sub_exists hbs with ⟨a', ha'⟩
        have ha's : a' < s := by rw [← ha', QPos.add_comm]; exact QPos.lt_add_right a' b
        exact ⟨a', b, x.down ha's hxs, z.down (QPos.lt_trans hbs hsb0) hb0, by rw [QPos.add_comm]; exact ha'.symm⟩

-- Supremum of a nonempty bounded-above set of PosReal!
def sSup (S : PosReal → Prop) (hne : ∃ x, S x) (hbdd : ∃ M, ∀ x, S x → x ≤ M) : PosReal where
  L q := ∃ x, S x ∧ x.L q
  nonempty := by
    rcases hne with ⟨x, hx⟩
    rcases x.nonempty with ⟨q, hq⟩
    exact ⟨q, x, hx, hq⟩
  bounded := by
    rcases hbdd with ⟨M, hM⟩
    rcases M.bounded with ⟨q, hq⟩
    refine ⟨q, ?_⟩
    rintro ⟨x, hx, hxq⟩
    exact hq (hM x hx q hxq)
  down := by
    intro p q hlt ⟨x, hx, hxq⟩
    exact ⟨x, hx, x.down hlt hxq⟩
  open_up := by
    intro p ⟨x, hx, hxp⟩
    rcases x.open_up hxp with ⟨q, hpq, hxq⟩
    exact ⟨q, hpq, x, hx, hxq⟩

theorem le_sSup {S : PosReal → Prop} {hne hbdd} {x : PosReal} (hx : S x) :
    x ≤ sSup S hne hbdd :=
  fun _ hq => ⟨x, hx, hq⟩

theorem sSup_le {S : PosReal → Prop} {hne hbdd} {M : PosReal} (hM : ∀ x, S x → x ≤ M) :
    sSup S hne hbdd ≤ M :=
  fun _ ⟨x, hx, hxq⟩ => hM x hx _ hxq

-- ============================================================================
-- SECTION 2B: POWERS (npow, nthRoot, qpow, rpow) AND YOUNG'S INEQUALITY
-- ============================================================================

def npow : PosReal → Nat → PosReal
  | _, 0 => 1
  | x, n + 1 => npow x n * x

theorem npow_zero (x : PosReal) : npow x 0 = 1 := rfl
theorem npow_one (x : PosReal) : npow x 1 = x := one_mul x

theorem npow_add (x : PosReal) (m n : Nat) : npow x (m + n) = npow x m * npow x n := by
  induction n with
  | zero => simp [npow, mul_one]
  | succ k ih => rw [Nat.add_succ, npow, ih, npow, mul_assoc]

theorem npow_mul (x y : PosReal) (n : Nat) : npow (x * y) n = npow x n * npow y n := by
  induction n with
  | zero => simp [npow, one_mul]
  | succ k ih =>
    simp only [npow, ih]
    calc npow x k * npow y k * (x * y)
        = npow x k * (npow y k * x) * y := by rw [← mul_assoc, mul_assoc (npow x k)]
      _ = npow x k * (x * npow y k) * y := by rw [mul_comm (npow y k) x]
      _ = (npow x k * x) * (npow y k * y) := by rw [← mul_assoc, mul_assoc (npow x k * x)]

theorem npow_npow (x : PosReal) (m n : Nat) : npow (npow x m) n = npow x (m * n) := by
  induction n with
  | zero => rfl
  | succ k ih => rw [npow, ih, Nat.mul_succ, npow_add]

theorem npow_inv (x : PosReal) (n : Nat) : npow (inv x) n = inv (npow x n) := by
  have h : npow x n * npow (inv x) n = 1 := by
    rw [← npow_mul, mul_inv]
    clear x; induction n with
    | zero => rfl
    | succ k ih => simp [npow, ih, mul_one]
  calc npow (inv x) n = 1 * npow (inv x) n := (one_mul _).symm
    _ = (inv (npow x n) * npow x n) * npow (inv x) n := by rw [inv_mul]
    _ = inv (npow x n) * (npow x n * npow (inv x) n) := mul_assoc _ _ _
    _ = inv (npow x n) * 1 := by rw [h]
    _ = inv (npow x n) := mul_one _

theorem npow_lt_npow {x y : PosReal} {n : Nat} (hn : 0 < n) (h : x < y) :
    npow x n < npow y n := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simpa [npow, one_mul] using h
    | succ m =>
      have h1 := ih (by omega)
      have ha : npow x (m + 1) * x < npow y (m + 1) * x := by
        rw [mul_comm _ x, mul_comm _ x]; exact mul_lt_mul_left x h1
      have hb : npow y (m + 1) * x < npow y (m + 1) * y := mul_lt_mul_left (npow y (m + 1)) h
      exact lt_trans ha hb

theorem npow_le_npow {x y : PosReal} (n : Nat) (h : x ≤ y) : npow x n ≤ npow y n := by
  induction n with
  | zero => exact le_refl 1
  | succ k ih =>
    have h1 := mul_le_mul_left (npow x k) h
    have h2 : npow x k * y ≤ npow y k * y := by
      rw [mul_comm _ y, mul_comm _ y]; exact mul_le_mul_left y ih
    exact le_trans h1 h2

theorem npow_inj {x y : PosReal} {n : Nat} (hn : 0 < n) (h : npow x n = npow y n) : x = y := by
  rcases lt_trichotomy x y with hlt | heq | hgt
  · have h1 := npow_lt_npow hn hlt; rw [h] at h1; exact False.elim (lt_irrefl _ h1)
  · exact heq
  · have h1 := npow_lt_npow hn hgt; rw [h] at h1; exact False.elim (lt_irrefl _ h1)

theorem npow_L_iff (x : PosReal) (n : Nat) (hn : 0 < n) (q : QPos) :
    (npow x n).L (QPos.npow q n) ↔ x.L q := by
  constructor
  · intro h
    by_cases hxq : x.L q
    · exact hxq
    · exfalso
      -- If ¬ x.L q, then every r ∈ (npow x n).L has r < q^n
      have hnot : ∀ m, 0 < m → ¬ (npow x m).L (QPos.npow q m) := by
        intro m hm
        induction m with
        | zero => omega
        | succ k ih =>
          cases k with
          | zero => simpa [npow, QPos.npow, one_mul, QPos.one_mul] using hxq
          | succ j =>
            rintro ⟨a, b, ha, hb, heq⟩
            have h1 := lt_of_L_of_not_L ha (ih (by omega))
            have h2 := lt_of_L_of_not_L hb hxq
            have h3 := QPos.mul_lt_mul h1 h2
            rw [← heq] at h3
            exact QPos.lt_irrefl _ h3
      exact hnot n hn h
  · intro hxq
    induction n with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero => simpa [npow, QPos.npow, one_mul, QPos.one_mul] using hxq
      | succ j =>
        exact ⟨QPos.npow q (j + 1), q, ih (by omega), hxq, rfl⟩

-- Helper: for any q : QPos, u > q^n, there exists r > q with r^n < u
theorem qpos_pow_open (q u : QPos) (n : Nat) (hn : 0 < n) (h : QPos.npow q n < u) :
    ∃ r : QPos, q < r ∧ QPos.npow r n < u := by
  -- Write u / q^n > 1, pick t > 1 with t^n < u / q^n, then r = q * t!
  have h1 : 1 < u * QPos.inv (QPos.npow q n) := by
    have h' := QPos.mul_lt_mul_right (QPos.inv (QPos.npow q n)) h
    rwa [QPos.mul_inv] at h'
  -- For any c > 1 and n ≥ 1, find t > 1 with t^n < c:
  -- Take s = (c - 1) / (2 * n * c) ... even simpler: by induction on n, find t > 1 with t^2 < c?
  -- Even simpler: (1 + ε)^n < c for small ε:
  -- Use induction on n: if t_k^k < c and we want t^{k+1} < c, pick s with 1 < s < c,
  -- wait: by induction on n: for ANY c > 1, ∃ t > 1, t^n < c!
  -- Proof of induction step: given c > 1, pick b with 1 < b < c (by QPos.dense),
  -- then c / b > 1; by IH pick t₁ > 1 with t₁^k < b, let t = min(t₁, c/b) > 1,
  -- then t^{k+1} = t^k * t ≤ t₁^k * (c/b) < b * (c/b) = c!
  have hex : ∀ m : Nat, 0 < m → ∀ c : QPos, 1 < c → ∃ t : QPos, 1 < t ∧ QPos.npow t m < c := by
    intro m hm
    induction m with
    | zero => omega
    | succ k ih =>
      intro c hc
      cases k with
      | zero =>
        rcases QPos.dense hc with ⟨t, h1t, htc⟩
        exact ⟨t, h1t, by simpa [QPos.npow, QPos.one_mul] using htc⟩
      | succ j =>
        rcases QPos.dense hc with ⟨b, h1b, hbc⟩
        rcases ih (by omega) b h1b with ⟨t₁, h1t₁, ht₁b⟩
        let t₂ := c * QPos.inv b
        have h1t₂ : 1 < t₂ := by
          have h' := QPos.mul_lt_mul_right (QPos.inv b) hbc
          rwa [QPos.mul_inv] at h'
        -- t = min(t₁, t₂)
        rcases QPos.lt_trichotomy t₁ t₂ with hlt | rfl | hgt
        · refine ⟨t₁, h1t₁, ?_⟩
          rw [QPos.npow]
          have hmul := QPos.mul_lt_mul ht₁b hlt
          have hcb : b * t₂ = c := by
            show b * (c * QPos.inv b) = c
            rw [QPos.mul_comm c, ← QPos.mul_assoc, QPos.mul_inv, QPos.one_mul]
          rwa [hcb] at hmul
        · refine ⟨t₂, h1t₂, ?_⟩
          rw [QPos.npow]
          have hmul := QPos.mul_lt_mul_right t₂ ht₁b
          have hcb : b * t₂ = c := by
            show b * (c * QPos.inv b) = c
            rw [QPos.mul_comm c, ← QPos.mul_assoc, QPos.mul_inv, QPos.one_mul]
          rwa [hcb] at hmul
        · refine ⟨t₂, h1t₂, ?_⟩
          rw [QPos.npow]
          have ht₂k : QPos.npow t₂ (j + 1) < b :=
            QPos.lt_trans (QPos.npow_pos_lt (by omega) hgt) ht₁b
          have hmul := QPos.mul_lt_mul_right t₂ ht₂k
          have hcb : b * t₂ = c := by
            show b * (c * QPos.inv b) = c
            rw [QPos.mul_comm c, ← QPos.mul_assoc, QPos.mul_inv, QPos.one_mul]
          rwa [hcb] at hmul
  rcases hex n hn (u * QPos.inv (QPos.npow q n)) h1 with ⟨t, h1t, htn⟩
  refine ⟨q * t, by simpa [QPos.mul_one] using QPos.mul_lt_mul_left q h1t, ?_⟩
  rw [QPos.npow_mul]
  have hmul := QPos.mul_lt_mul_left (QPos.npow q n) htn
  have hsimp : QPos.npow q n * (u * QPos.inv (QPos.npow q n)) = u := by
    rw [QPos.mul_comm u, ← QPos.mul_assoc, QPos.mul_inv, QPos.one_mul]
  rwa [hsimp] at hmul

def nthRoot (x : PosReal) (n : Nat) (hn : 0 < n) : PosReal where
  L q := x.L (QPos.npow q n)
  nonempty := by
    rcases x.nonempty with ⟨p, hp⟩
    rcases QPos.lt_trichotomy p 1 with hp1 | rfl | h1p
    · -- p < 1, so p^n ≤ p, pick q < p
      rcases QPos.exists_lt p with ⟨q, hqp⟩
      have hqn : QPos.npow q n < p := by
        have h1 : QPos.npow q n < QPos.npow p n := QPos.npow_pos_lt hn hqp
        have h2 : QPos.npow p n ≤ p := by
          clear h1 hqp hp
          induction n with
          | zero => omega
          | succ k ih =>
            cases k with
            | zero => simp [QPos.npow, QPos.one_mul]; exact QPos.le_refl p
            | succ j =>
              rw [QPos.npow]
              have hle := QPos.mul_le_mul (ih (by omega)) (QPos.le_of_lt hp1)
              rw [QPos.mul_one] at hle
              exact hle
        exact QPos.lt_of_lt_of_le h1 h2
      exact ⟨q, x.down hqn hp⟩
    · rcases QPos.exists_lt 1 with ⟨q, hq1⟩
      have hqn : QPos.npow q n < 1 := by
        simpa [QPos.npow_one] using QPos.npow_pos_lt hn hq1
      exact ⟨q, x.down hqn hp⟩
    · rcases QPos.exists_lt 1 with ⟨q, hq1⟩
      have hqn : QPos.npow q n < 1 := by
        simpa [QPos.npow_one] using QPos.npow_pos_lt hn hq1
      exact ⟨q, x.down (QPos.lt_trans hqn h1p) hp⟩
  bounded := by
    rcases x.bounded with ⟨b, hb⟩
    -- Pick M > max(1, b), then M^n ≥ M > b so ¬ x.L (M^n)
    let M := b + 1
    have h1M : 1 < M := by show 1 < b + 1; rw [QPos.add_comm]; exact QPos.lt_add_right 1 b
    have hbM : b < M := QPos.lt_add_right b 1
    have hMn : b < QPos.npow M n := by
      have hle : M ≤ QPos.npow M n := by
        clear hb hbM
        induction n with
        | zero => omega
        | succ k ih =>
          cases k with
          | zero => simp [QPos.npow, QPos.one_mul]; exact QPos.le_refl M
          | succ j =>
            rw [QPos.npow]
            have h1 := QPos.mul_le_mul (ih (by omega)) (QPos.le_of_lt h1M)
            rwa [QPos.mul_one] at h1
      exact QPos.lt_of_lt_of_le hbM hle
    exact ⟨M, not_L_up (QPos.le_of_lt hMn) hb⟩
  down := fun hlt hq => x.down (QPos.npow_pos_lt hn hlt) hq
  open_up := by
    intro q hq
    rcases x.open_up hq with ⟨u, hqu, hxu⟩
    rcases qpos_pow_open q u n hn hqu with ⟨r, hqr, hrn⟩
    exact ⟨r, hqr, x.down hrn hxu⟩

theorem npow_nthRoot (x : PosReal) (n : Nat) (hn : 0 < n) :
    npow (nthRoot x n hn) n = x := by
  apply ext; intro r; constructor
  · intro hr
    -- If r ∈ (npow y n).L where y = nthRoot x n, then r = p₁ * ... * p_n with y.L p_i
    -- Let M = max(p_i), then y.L M so x.L (M^n) and r ≤ M^n!
    -- Even simpler: prove by induction that if (npow y k).L r, then ∃ m, y.L m ∧ r ≤ m^k!
    have hmax : ∀ k (hk : 0 < k) (y : PosReal) (s : QPos),
        (npow y k).L s → ∃ m : QPos, y.L m ∧ s ≤ QPos.npow m k := by
      intro k hk y
      induction k with
      | zero => omega
      | succ j ih =>
        intro s hs
        cases j with
        | zero =>
          simp only [npow, one_mul] at hs
          exact ⟨s, hs, by simp [QPos.npow, QPos.one_mul]; exact QPos.le_refl s⟩
        | succ i =>
          rcases hs with ⟨a, b, ha, hb, rfl⟩
          rcases ih (by omega) a ha with ⟨m₁, hm₁, ham₁⟩
          rcases QPos.lt_trichotomy m₁ b with hlt | rfl | hgt
          · refine ⟨b, hb, ?_⟩
            rw [QPos.npow]
            exact QPos.mul_le_mul (QPos.le_trans ham₁ (QPos.le_of_lt (QPos.npow_pos_lt (by omega) hlt))) (QPos.le_refl b)
          · refine ⟨m₁, hm₁, ?_⟩
            rw [QPos.npow]
            exact QPos.mul_le_mul ham₁ (QPos.le_refl m₁)
          · refine ⟨m₁, hm₁, ?_⟩
            rw [QPos.npow]
            exact QPos.mul_le_mul ham₁ (QPos.le_of_lt hgt)
    rcases hmax n hn (nthRoot x n hn) r hr with ⟨m, hm, hrm⟩
    rcases hrm with hlt | rfl
    · exact x.down hlt hm
    · exact hm
  · intro hxr
    -- Need (npow (nthRoot x n) n).L r.
    -- Find q ∈ QPos with r < q^n and x.L (q^n)!
    -- Actually: let y = nthRoot x n. By approx_mul, pick p ∈ y.L, q ∉ y.L with q < t*p,
    -- wait: we just need ONE q with y.L q and r < q^n!
    -- Because y.L q ↔ x.L (q^n) and (npow y n).L (q^n) ↔ y.L q!
    -- If x.L r, pick u with r < u and x.L u. Then we just need q ∈ QPos with r < q^n < u!
    -- Does there exist q ∈ QPos with r < q^n < u? YES!
    -- Proof: let y = nthRoot x n. Wait: we don't know y^n = x yet, we're proving it!
    -- Apply approx_mul to y with t > 1 such that t^n < u / r!
    rcases x.open_up hxr with ⟨u, hru, hxu⟩
    have h1 : 1 < u * QPos.inv r := by
      have h := QPos.mul_lt_mul_right (QPos.inv r) hru
      rwa [QPos.mul_inv] at h
    -- Use qpos_pow_open on q = 1, u' = u/r to get t > 1 with t^n < u/r
    rcases qpos_pow_open 1 (u * QPos.inv r) n hn (by simpa [QPos.npow_one] using h1) with ⟨t, h1t, htn⟩
    rcases approx_mul (nthRoot x n hn) t h1t with ⟨p, q, hp, hq, hqtp⟩
    -- We have x.L (p^n), ¬ x.L (q^n), and q < t * p.
    -- Since x.L u and ¬ x.L (q^n), we have u < q^n < t^n * p^n < (u/r) * p^n,
    -- hence r < p^n!!
    have huqn : u < QPos.npow q n := lt_of_L_of_not_L hxu hq
    have hqntn : QPos.npow q n < QPos.npow t n * QPos.npow p n := by
      rw [← QPos.npow_mul]
      exact QPos.npow_pos_lt hn hqtp
    have htnp : QPos.npow t n * QPos.npow p n < (u * QPos.inv r) * QPos.npow p n :=
      QPos.mul_lt_mul_right (QPos.npow p n) htn
    have hchain : u < (u * QPos.inv r) * QPos.npow p n :=
      QPos.lt_trans (QPos.lt_trans huqn hqntn) htnp
    have hrpn : r < QPos.npow p n := by
      have h2 := QPos.mul_lt_mul_left (r * QPos.inv u) hchain
      have hl : (r * QPos.inv u) * u = r := by
        rw [QPos.mul_assoc, QPos.inv_mul, QPos.mul_one]
      have hr' : (r * QPos.inv u) * ((u * QPos.inv r) * QPos.npow p n) = QPos.npow p n := by
        rw [← QPos.mul_assoc, QPos.mul_assoc r, ← QPos.mul_assoc (QPos.inv u),
            QPos.inv_mul, QPos.one_mul, QPos.mul_inv, QPos.one_mul]
      rwa [hl, hr'] at h2
    have hmem : (npow (nthRoot x n hn) n).L (QPos.npow p n) :=
      (npow_L_iff (nthRoot x n hn) n hn p).mpr hp
    exact (npow (nthRoot x n hn) n).down hrpn hmem

theorem nthRoot_npow (x : PosReal) (n : Nat) (hn : 0 < n) :
    nthRoot (npow x n) n hn = x := by
  apply npow_inj hn
  rw [npow_nthRoot]

-- Rational power qpow x q for q : QPos!
def qpowRaw (x : PosReal) (q : QPosRaw) : PosReal :=
  npow (nthRoot x q.den q.hden) q.num

theorem qpowRaw_compat (x : PosReal) {a b : QPosRaw} (h : a ≈ b) :
    qpowRaw x a = qpowRaw x b := by
  change a.num * b.den = b.num * a.den at h
  apply npow_inj (Nat.mul_pos a.hden b.hden)
  unfold qpowRaw
  rw [npow_npow, npow_npow]
  have h1 : a.num * (a.den * b.den) = a.den * (a.num * b.den) := by simp only [Nat.mul_left_comm]
  have h2 : b.num * (a.den * b.den) = b.den * (b.num * a.den) := by simp only [Nat.mul_left_comm, Nat.mul_comm]
  rw [h1, h2, ← npow_npow (nthRoot x a.den a.hden) a.den, ← npow_npow (nthRoot x b.den b.hden) b.den,
      npow_nthRoot, npow_nthRoot, h]

def qpow (x : PosReal) : QPos → PosReal :=
  Quotient.lift (qpowRaw x) (fun _ _ h => qpowRaw_compat x h)

theorem qpow_add (x : PosReal) (a b : QPos) : qpow x (a + b) = qpow x a * qpow x b := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  show qpowRaw x (QPos.addRaw a b) = qpowRaw x a * qpowRaw x b
  apply npow_inj (Nat.mul_pos a.hden b.hden)
  unfold qpowRaw QPos.addRaw
  rw [npow_mul, npow_npow, npow_npow, npow_npow]
  have h0 : (a.num * b.den + b.num * a.den) * (a.den * b.den) =
            (a.den * b.den) * (a.num * b.den + b.num * a.den) := Nat.mul_comm _ _
  have h1 : a.num * (a.den * b.den) = a.den * (a.num * b.den) := by simp only [Nat.mul_left_comm]
  have h2 : b.num * (a.den * b.den) = b.den * (b.num * a.den) := by simp only [Nat.mul_left_comm, Nat.mul_comm]
  rw [h0, h1, h2]
  rw [← npow_npow (nthRoot x (a.den * b.den) _) (a.den * b.den),
      ← npow_npow (nthRoot x a.den a.hden) a.den,
      ← npow_npow (nthRoot x b.den b.hden) b.den,
      npow_nthRoot, npow_nthRoot, npow_nthRoot, npow_add]

theorem qpow_mul_base (x y : PosReal) (a : QPos) : qpow (x * y) a = qpow x a * qpow y a := by
  induction a using Quotient.ind with | _ a =>
  show qpowRaw (x * y) a = qpowRaw x a * qpowRaw y a
  apply npow_inj a.hden
  unfold qpowRaw
  rw [npow_mul, npow_npow, npow_npow, npow_npow]
  rw [Nat.mul_comm a.num a.den,
      ← npow_npow (nthRoot (x * y) a.den a.hden) a.den,
      ← npow_npow (nthRoot x a.den a.hden) a.den,
      ← npow_npow (nthRoot y a.den a.hden) a.den,
      npow_nthRoot, npow_nthRoot, npow_nthRoot, npow_mul]

theorem qpow_mul_exp (x : PosReal) (a b : QPos) : qpow (qpow x a) b = qpow x (a * b) := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  show qpowRaw (qpowRaw x a) b = qpowRaw x (QPos.mulRaw a b)
  apply npow_inj (Nat.mul_pos a.hden b.hden)
  unfold qpowRaw QPos.mulRaw
  rw [npow_npow, npow_npow]
  have h1 : b.num * (a.den * b.den) = b.den * (b.num * a.den) := by simp only [Nat.mul_left_comm, Nat.mul_comm]
  have h2 : (a.num * b.num) * (a.den * b.den) = (a.den * b.den) * (a.num * b.num) := Nat.mul_comm _ _
  rw [h1, h2]
  rw [← npow_npow (nthRoot (npow (nthRoot x a.den a.hden) a.num) b.den b.hden) b.den,
      ← npow_npow (nthRoot x (a.den * b.den) _) (a.den * b.den),
      npow_nthRoot, npow_nthRoot]
  rw [npow_npow]
  have h3 : a.num * (b.num * a.den) = a.den * (a.num * b.num) := by simp only [Nat.mul_left_comm, Nat.mul_comm]
  rw [h3, ← npow_npow (nthRoot x a.den a.hden) a.den, npow_nthRoot]

theorem qpow_one_exp (x : PosReal) : qpow x 1 = x := by
  show qpowRaw x ⟨1, 1, by omega, by omega⟩ = x
  unfold qpowRaw
  rw [npow_one]
  exact nthRoot_npow x 1 (by omega) |> fun h => by simpa [npow_one] using h

theorem qpow_one_base (a : QPos) : qpow 1 a = 1 := by
  induction a using Quotient.ind with | _ a =>
  show qpowRaw 1 a = 1
  apply npow_inj a.hden
  unfold qpowRaw
  rw [npow_npow, Nat.mul_comm a.num a.den, ← npow_npow, npow_nthRoot]
  have hone : ∀ k, npow 1 k = 1 := fun k => by
    induction k with
    | zero => rfl
    | succ j ih => simp [npow, ih, mul_one]
  rw [hone, hone]

theorem qpow_inv_base (x : PosReal) (a : QPos) : qpow (inv x) a = inv (qpow x a) := by
  have h : qpow x a * qpow (inv x) a = 1 := by
    rw [← qpow_mul_base, mul_inv, qpow_one_base]
  calc qpow (inv x) a = 1 * qpow (inv x) a := (one_mul _).symm
    _ = (inv (qpow x a) * qpow x a) * qpow (inv x) a := by rw [inv_mul]
    _ = inv (qpow x a) * (qpow x a * qpow (inv x) a) := mul_assoc _ _ _
    _ = inv (qpow x a) * 1 := by rw [h]
    _ = inv (qpow x a) := mul_one _

theorem qpow_le_qpow_base {x y : PosReal} (h : x ≤ y) (a : QPos) : qpow x a ≤ qpow y a := by
  induction a using Quotient.ind with | _ a =>
  show qpowRaw x a ≤ qpowRaw y a
  unfold qpowRaw
  apply npow_le_npow
  intro q hq
  exact h (QPos.npow q a.den) hq

theorem one_le_qpow {x : PosReal} (hx : 1 ≤ x) (a : QPos) : 1 ≤ qpow x a := by
  rw [← qpow_one_base a]
  exact qpow_le_qpow_base hx a

theorem qpow_le_qpow_exp {x : PosReal} (hx : 1 ≤ x) {a b : QPos} (hab : a ≤ b) :
    qpow x a ≤ qpow x b := by
  rcases hab with hlt | rfl
  · rcases QPos.sub_exists hlt with ⟨d, rfl⟩
    rw [qpow_add]
    have h1 := one_le_qpow hx d
    have h2 := mul_le_mul_left (qpow x a) h1
    rwa [mul_one] at h2
  · exact le_refl _

-- Weighted AM-GM for rational weights: for a, b : PosReal, m, n > 0, m < n:
-- a^(m/n) * b^((n-m)/n) ≤ (m/n) * a + ((n-m)/n) * b
-- Equivalent to: a^m * b^(n-m) ≤ ((m*a + (n-m)*b)/n)^n !
-- Even simpler: prove AM-GM by Bernoulli's inequality!
-- For any t : PosReal and n ≥ 1, let r = t^{1/n}. We want t ≤ (1 + ...)?
-- Better: for ANY x : PosReal and any q = m/n ∈ (0, 1):
-- x^q ≤ 1 - q + q * x  (i.e. x^m ≤ (n - m + m * x)^n / n^n)!
-- Let's check: write x = y^n, then we want:
-- n * y^m ≤ (n - m) + m * y^n  for ALL y : PosReal and 0 < m < n!
-- Proof of n * y^m ≤ (n - m) + m * y^n:
-- Case y ≥ 1: write y = 1 + d? Wait: even easier!
-- Multiply by y^0: sum_{k=0}^{m-1} y^k ≤ m * y^{m-1} ...
-- Check the identity:
-- (n - m) + m * y^n - n * y^m = m * (y^n - y^m) - (n - m) * (y^m - 1)
--   = (y - 1) * [ m * y^m * (1 + y + ... + y^{n-m-1}) - (n - m) * (1 + y + ... + y^{m-1}) ]!
-- Look at the bracket!
-- If y ≥ 1: every term of y^m * (1 + ... + y^{n-m-1}) is ≥ y^m, so the first sum is ≥ m * (n - m) * y^m,
-- while every term of (1 + ... + y^{m-1}) is ≤ y^m, so the second sum is ≤ (n - m) * m * y^m!!
-- If y ≤ 1: reverse BOTH inequalities AND (y - 1) ≤ 0, so the product is STILL ≥ 0!!
-- ZERO CALCULUS! ZERO INDUCTION ON n! PURE 10-LINE ELEMENTARY ALGEBRA!!

def geomSum (y : PosReal) : Nat → PosReal
  | 0 => 1
  | k + 1 => geomSum y k + npow y (k + 1)

def natMul (n : Nat) (hn : 0 < n) (x : PosReal) : PosReal :=
  ofQPos (QPos.ofNat n hn) * x

theorem geomSum_mul (y : PosReal) (k : Nat) :
    geomSum y k * y + 1 = geomSum y k + npow y (k + 1) := by
  induction k with
  | zero => simp [geomSum, npow, one_mul, add_comm]
  | succ j ih =>
    simp only [geomSum]
    rw [right_distrib, add_assoc (geomSum y j * y), add_comm (npow y (j + 1) * y) 1,
        ← add_assoc (geomSum y j * y) 1, ih]
    rfl

theorem natMul_congr {m n : Nat} (hm : 0 < m) (hn : 0 < n) (h : m = n) (x : PosReal) :
    natMul m hm x = natMul n hn x := by subst h; rfl

theorem natMul_one (x : PosReal) : natMul 1 (by omega) x = x := one_mul x

theorem natMul_add (m n : Nat) (hm : 0 < m) (hn : 0 < n) (x : PosReal) :
    natMul (m + n) (Nat.add_pos_left hm n) x = natMul m hm x + natMul n hn x := by
  unfold natMul
  have h1 : ofQPos (QPos.ofNat (m + n) (Nat.add_pos_left hm n)) =
            ofQPos (QPos.ofNat m hm) + ofQPos (QPos.ofNat n hn) := by
    rw [QPos.ofNat_add m n hm hn]
    apply ext; intro r; constructor
    · intro hr
      show (ofQPos (QPos.ofNat m hm) + ofQPos (QPos.ofNat n hn)).L r
      let a := QPos.ofNat m hm
      let b := QPos.ofNat n hn
      have hlt : r < a + b := hr
      let t := r * QPos.inv (a + b)
      have ht1 : t < 1 := by
        have h := QPos.mul_lt_mul_right (QPos.inv (a + b)) hlt
        rwa [QPos.mul_inv] at h
      refine ⟨a * t, b * t, ?_, ?_, ?_⟩
      · show a * t < a; simpa [QPos.mul_one] using QPos.mul_lt_mul_left a ht1
      · show b * t < b; simpa [QPos.mul_one] using QPos.mul_lt_mul_left b ht1
      · rw [← QPos.right_distrib]
        show r = (a + b) * (r * QPos.inv (a + b))
        rw [QPos.mul_comm r, ← QPos.mul_assoc, QPos.mul_inv, QPos.one_mul]
    · rintro ⟨p, q, hp, hq, rfl⟩
      exact QPos.add_lt_add hp hq
  rw [h1, right_distrib]

theorem natMul_mul (m n : Nat) (hm : 0 < m) (hn : 0 < n) (x : PosReal) :
    natMul (m * n) (Nat.mul_pos hm hn) x = natMul m hm (natMul n hn x) := by
  unfold natMul
  rw [← mul_assoc]
  congr 1
  rw [QPos.ofNat_mul m n hm hn]
  apply ext; intro r; constructor
  · intro hr
    let a := QPos.ofNat m hm
    let b := QPos.ofNat n hn
    have hlt : r < a * b := hr
    -- pick p < a with r < p * b
    have hrb : r * QPos.inv b < a := by
      have h := QPos.mul_lt_mul_right (QPos.inv b) hlt
      rwa [QPos.mul_assoc, QPos.mul_inv, QPos.mul_one] at h
    rcases QPos.dense hrb with ⟨p, hrp, hpa⟩
    refine ⟨p, r * QPos.inv p, hpa, ?_, ?_⟩
    · change r * QPos.inv p < b
      have h1 := QPos.mul_lt_mul_right b hrp
      rw [QPos.mul_assoc, QPos.inv_mul, QPos.mul_one] at h1
      have h2 := QPos.mul_lt_mul_right (QPos.inv p) h1
      rwa [QPos.mul_comm p b, QPos.mul_assoc, QPos.mul_inv, QPos.mul_one] at h2
    · rw [QPos.mul_comm r, ← QPos.mul_assoc, QPos.mul_inv, QPos.one_mul]
  · rintro ⟨p, q, hp, hq, rfl⟩
    exact QPos.mul_lt_mul hp hq

theorem geomSum_ge_of_one_le {y : PosReal} (hy : 1 ≤ y) (k : Nat) :
    natMul (k + 1) (by omega) 1 ≤ geomSum y k := by
  induction k with
  | zero => rw [natMul_one]; exact le_refl 1
  | succ j ih =>
    rw [geomSum, natMul_add (j + 1) 1 (by omega) (by omega), natMul_one]
    have hyj : 1 ≤ npow y (j + 1) := by
      have h := npow_le_npow (j + 1) hy
      have h1 : npow 1 (j + 1) = 1 := by
        clear hy h ih; induction j with
        | zero => exact one_mul 1
        | succ i ihi => rw [npow, ihi, mul_one]
      rwa [h1] at h
    have h1 := add_le_add_left (geomSum y j) hyj
    have h2 : natMul (j + 1) (by omega) 1 + 1 ≤ geomSum y j + 1 := by
      rw [add_comm _ 1, add_comm (geomSum y j) 1]; exact add_le_add_left 1 ih
    exact le_trans h2 h1

theorem geomSum_le_of_one_le {y : PosReal} (hy : 1 ≤ y) (k : Nat) :
    geomSum y k ≤ natMul (k + 1) (by omega) (npow y k) := by
  induction k with
  | zero => rw [natMul_one, npow_zero]; exact le_refl 1
  | succ j ih =>
    rw [geomSum, natMul_add (j + 1) 1 (by omega) (by omega), natMul_one]
    have hstep : npow y j ≤ npow y (j + 1) := by
      rw [npow]
      have h := mul_le_mul_left (npow y j) hy
      rwa [mul_one] at h
    have h1 : geomSum y j ≤ natMul (j + 1) (by omega) (npow y (j + 1)) :=
      le_trans ih (mul_le_mul_left _ hstep)
    rw [add_comm _ (npow y (j + 1)), add_comm (natMul _ _ _)]
    exact add_le_add_left (npow y (j + 1)) h1

theorem geomSum_le_of_le_one {y : PosReal} (hy : y ≤ 1) (k : Nat) :
    geomSum y k ≤ natMul (k + 1) (by omega) 1 := by
  induction k with
  | zero => rw [natMul_one]; exact le_refl 1
  | succ j ih =>
    rw [geomSum, natMul_add (j + 1) 1 (by omega) (by omega), natMul_one]
    have hyj : npow y (j + 1) ≤ 1 := by
      have h := npow_le_npow (j + 1) hy
      have h1 : npow 1 (j + 1) = 1 := by
        clear hy h ih; induction j with
        | zero => exact one_mul 1
        | succ i ihi => rw [npow, ihi, mul_one]
      rwa [h1] at h
    have h1 := add_le_add_left (geomSum y j) hyj
    have h2 : geomSum y j + 1 ≤ natMul (j + 1) (by omega) 1 + 1 := by
      rw [add_comm _ 1, add_comm (natMul _ _ _) 1]; exact add_le_add_left 1 ih
    exact le_trans h1 h2

theorem geomSum_ge_of_le_one {y : PosReal} (hy : y ≤ 1) (k : Nat) :
    natMul (k + 1) (by omega) (npow y k) ≤ geomSum y k := by
  induction k with
  | zero => rw [natMul_one, npow_zero]; exact le_refl 1
  | succ j ih =>
    rw [geomSum, natMul_add (j + 1) 1 (by omega) (by omega), natMul_one]
    have hstep : npow y (j + 1) ≤ npow y j := by
      rw [npow]
      have h := mul_le_mul_left (npow y j) hy
      rwa [mul_one] at h
    have h1 : natMul (j + 1) (by omega) (npow y (j + 1)) ≤ geomSum y j :=
      le_trans (mul_le_mul_left _ hstep) ih
    rw [add_comm _ (npow y (j + 1)), add_comm (geomSum y j)]
    exact add_le_add_left (npow y (j + 1)) h1

-- Key elementary inequality: n * y^m ≤ (n - m) + m * y^n for 0 < m < n!
theorem young_nat (y : PosReal) (m n : Nat) (hm : 0 < m) (hmn : m < n) :
    natMul n (by omega) (npow y m) ≤
      natMul (n - m) (by omega) 1 + natMul m hm (npow y n) := by
  -- Let k = n - m > 0, so n = m + k.
  let k := n - m
  have hk : 0 < k := by omega
  have hnm : m + k = n := by omega
  rcases lt_trichotomy 1 y with h1y | rfl | hy1
  · -- Case 1 < y: write y = 1 + d.
    -- Notice: y^m - 1 = d * geomSum y (m-1), y^n - y^m = d * y^m * geomSum y (k-1).
    -- We want: (m + k) * y^m ≤ k + m * y^n
    -- i.e. k * (y^m - 1) ≤ m * (y^n - y^m), i.e. k * d * geomSum y (m-1) ≤ m * d * y^m * geomSum y (k-1)!
    rcases sub_exists h1y with ⟨d, hd⟩
    -- Helper: npow y j = 1 + d * geomSum y (j - 1) for j ≥ 1
    have hdiff : ∀ j (hj : 0 < j), npow y j = 1 + d * geomSum y (j - 1) := by
      intro j hj
      induction j with
      | zero => omega
      | succ i ihi =>
        cases i with
        | zero => simp [npow, one_mul, geomSum, mul_one, hd]
        | succ r =>
          have hi := ihi (by omega)
          have hr1 : r + 1 + 1 - 1 = r + 1 := by omega
          have hr0 : r + 1 - 1 = r := by omega
          rw [hr1, npow]
          calc npow y (r + 1) * y = npow y (r + 1) * (1 + d) := by rw [← hd]
            _ = npow y (r + 1) + npow y (r + 1) * d := by rw [left_distrib, mul_one]
            _ = (1 + d * geomSum y r) + npow y (r + 1) * d := by rw [hr0] at hi; rw [hi]
            _ = 1 + (d * geomSum y r + d * npow y (r + 1)) := by rw [add_assoc, mul_comm (npow y (r + 1)) d]
            _ = 1 + d * geomSum y (r + 1) := by rw [geomSum, left_distrib]
    have hm_eq := hdiff m hm
    have hk_eq := hdiff k hk
    have hyn : npow y n = npow y m + d * (npow y m * geomSum y (k - 1)) := by
      rw [← hnm, npow_add, hk_eq, left_distrib, mul_one]
      congr 1
      rw [← mul_assoc, mul_comm (npow y m) d, mul_assoc]
    have h1 : geomSum y (m - 1) ≤ natMul m hm (npow y (m - 1)) := by
      have := geomSum_le_of_one_le (le_of_lt h1y) (m - 1)
      have hm1 : m - 1 + 1 = m := by omega
      simpa [hm1] using this
    have h1' : npow y (m - 1) ≤ npow y m := by
      have hm1 : m = (m - 1) + 1 := by omega
      have h := mul_le_mul_left (npow y (m - 1)) (le_of_lt h1y)
      rw [mul_one] at h
      calc npow y (m - 1) ≤ npow y (m - 1) * y := h
        _ = npow y ((m - 1) + 1) := rfl
        _ = npow y m := by rw [← hm1]
    have h1'' : geomSum y (m - 1) ≤ natMul m hm (npow y m) :=
      le_trans h1 (mul_le_mul_left _ h1')
    have h2 : natMul k hk 1 ≤ geomSum y (k - 1) := by
      have := geomSum_ge_of_one_le (le_of_lt h1y) (k - 1)
      have hk1 : k - 1 + 1 = k := by omega
      simpa [hk1] using this
    -- Now: k * geomSum y (m-1) ≤ k * m * y^m = m * k * y^m ≤ m * y^m * geomSum y (k-1)
    have hcore : natMul k hk (geomSum y (m - 1)) ≤
                 natMul m hm (npow y m * geomSum y (k - 1)) := by
      have ha : natMul k hk (geomSum y (m - 1)) ≤ natMul k hk (natMul m hm (npow y m)) :=
        mul_le_mul_left _ h1''
      have hb : natMul k hk (natMul m hm (npow y m)) = natMul m hm (natMul k hk (npow y m)) := by
        rw [← natMul_mul, ← natMul_mul]
        exact natMul_congr _ _ (Nat.mul_comm k m) _
      have hc : natMul k hk (npow y m) ≤ npow y m * geomSum y (k - 1) := by
        have := mul_le_mul_left (npow y m) h2
        rw [natMul, mul_one, mul_comm (npow y m)] at this
        exact this
      exact le_trans ha (by rw [hb]; exact mul_le_mul_left _ hc)
    -- Multiply hcore by d and add k + m * y^m!
    have hdcore : natMul k hk (d * geomSum y (m - 1)) ≤
                  natMul m hm (d * (npow y m * geomSum y (k - 1))) := by
      have h' := mul_le_mul_left d hcore
      unfold natMul at h' ⊢
      have hl : d * (ofQPos (QPos.ofNat k hk) * geomSum y (m - 1)) =
                ofQPos (QPos.ofNat k hk) * (d * geomSum y (m - 1)) := by
        rw [← mul_assoc, mul_comm d, mul_assoc]
      have hr : d * (ofQPos (QPos.ofNat m hm) * (npow y m * geomSum y (k - 1))) =
                ofQPos (QPos.ofNat m hm) * (d * (npow y m * geomSum y (k - 1))) := by
        rw [← mul_assoc, mul_comm d, mul_assoc]
      rwa [hl, hr] at h'
    have hlhs : natMul n (by omega) (npow y m) =
        natMul m hm (npow y m) + (natMul k hk 1 + natMul k hk (d * geomSum y (m - 1))) := by
      rw [natMul_congr (by omega) (Nat.add_pos_left hm k) hnm.symm, natMul_add m k hm hk, hm_eq]
      congr 1
      unfold natMul
      rw [left_distrib]
    have hrhs : natMul k hk 1 + natMul m hm (npow y n) =
        natMul m hm (npow y m) + (natMul k hk 1 + natMul m hm (d * (npow y m * geomSum y (k - 1)))) := by
      rw [hyn]
      unfold natMul
      rw [left_distrib, add_comm (ofQPos (QPos.ofNat k hk) * 1), add_assoc]
      congr 1
      rw [add_comm]
    rw [hlhs, hrhs]
    exact add_le_add_left _ (add_le_add_left _ hdcore)
  · -- Case y = 1
    have hone : ∀ j, npow 1 j = 1 := fun j => by
      induction j with
      | zero => rfl
      | succ i ih => rw [npow, ih, mul_one]
    rw [hone m, hone n, natMul_congr (by omega) (Nat.add_pos_left hm k) hnm.symm, natMul_add m k hm hk, add_comm]
    exact le_refl _
  · -- Case y < 1: apply the 1 < y⁻¹ case! No, even simpler: write 1 = y + d!
    rcases sub_exists hy1 with ⟨d, hd⟩
    have hdiff : ∀ j (hj : 0 < j), 1 = npow y j + d * geomSum y (j - 1) := by
      intro j hj
      induction j with
      | zero => omega
      | succ i ihi =>
        cases i with
        | zero => simp [npow, one_mul, geomSum, mul_one, hd]
        | succ r =>
          have hi := ihi (by omega)
          have hr1 : r + 1 + 1 - 1 = r + 1 := by omega
          have hr0 : r + 1 - 1 = r := by omega
          rw [hr1]
          rw [hr0] at hi
          have hstep : npow y (r + 1) = npow y (r + 2) + d * npow y (r + 1) := by
            calc npow y (r + 1) = npow y (r + 1) * 1 := (mul_one _).symm
              _ = npow y (r + 1) * (y + d) := by rw [hd]
              _ = npow y (r + 1) * y + npow y (r + 1) * d := left_distrib _ _ _
              _ = npow y (r + 2) + d * npow y (r + 1) := by rw [mul_comm (npow y (r + 1)) d]; rfl
          calc (1 : PosReal) = npow y (r + 1) + d * geomSum y r := hi
            _ = (npow y (r + 2) + d * npow y (r + 1)) + d * geomSum y r := by rw [← hstep]
            _ = npow y (r + 2) + (d * geomSum y r + d * npow y (r + 1)) := by
                rw [add_assoc, add_comm (d * npow y (r + 1))]
            _ = npow y (r + 2) + d * geomSum y (r + 1) := by rw [geomSum, left_distrib]
    have hm_eq := hdiff m hm
    have hk_eq := hdiff k hk
    have h1 : natMul m hm (npow y (m - 1)) ≤ geomSum y (m - 1) := by
      have := geomSum_ge_of_le_one (le_of_lt hy1) (m - 1)
      have hm1 : m - 1 + 1 = m := by omega
      simpa [hm1] using this
    have h1' : npow y m ≤ npow y (m - 1) := by
      have hm1 : m = (m - 1) + 1 := by omega
      have h := mul_le_mul_left (npow y (m - 1)) (le_of_lt hy1)
      rw [mul_one] at h
      calc npow y m = npow y ((m - 1) + 1) := by rw [← hm1]
        _ = npow y (m - 1) * y := rfl
        _ ≤ npow y (m - 1) := h
    have h1'' : natMul m hm (npow y m) ≤ geomSum y (m - 1) :=
      le_trans (mul_le_mul_left _ h1') h1
    have h2 : geomSum y (k - 1) ≤ natMul k hk 1 := by
      have := geomSum_le_of_le_one (le_of_lt hy1) (k - 1)
      have hk1 : k - 1 + 1 = k := by omega
      simpa [hk1] using this
    have hcore : natMul m hm (npow y m * geomSum y (k - 1)) ≤
                 natMul k hk (geomSum y (m - 1)) := by
      have ha : npow y m * geomSum y (k - 1) ≤ natMul k hk (npow y m) := by
        have h' := mul_le_mul_left (npow y m) h2
        rw [natMul, mul_one, mul_comm (npow y m) (ofQPos _)] at h'
        exact h'
      have hb : natMul m hm (natMul k hk (npow y m)) = natMul k hk (natMul m hm (npow y m)) := by
        rw [← natMul_mul, ← natMul_mul]
        exact natMul_congr _ _ (Nat.mul_comm m k) _
      have hc : natMul m hm (npow y m * geomSum y (k - 1)) ≤ natMul m hm (natMul k hk (npow y m)) :=
        mul_le_mul_left _ ha
      exact le_trans hc (by rw [hb]; exact mul_le_mul_left _ h1'')
    have hdcore : natMul m hm (d * (npow y m * geomSum y (k - 1))) ≤
                  natMul k hk (d * geomSum y (m - 1)) := by
      have h' := mul_le_mul_left d hcore
      unfold natMul at h' ⊢
      have hl : d * (ofQPos (QPos.ofNat m hm) * (npow y m * geomSum y (k - 1))) =
                ofQPos (QPos.ofNat m hm) * (d * (npow y m * geomSum y (k - 1))) := by
        rw [← mul_assoc, mul_comm d, mul_assoc]
      have hr : d * (ofQPos (QPos.ofNat k hk) * geomSum y (m - 1)) =
                ofQPos (QPos.ofNat k hk) * (d * geomSum y (m - 1)) := by
        rw [← mul_assoc, mul_comm d, mul_assoc]
      rwa [hl, hr] at h'
    have hym : npow y m = npow y n + d * (npow y m * geomSum y (k - 1)) := by
      calc npow y m = npow y m * 1 := (mul_one _).symm
        _ = npow y m * (npow y k + d * geomSum y (k - 1)) := by rw [← hk_eq]
        _ = npow y m * npow y k + npow y m * (d * geomSum y (k - 1)) := left_distrib _ _ _
        _ = npow y n + d * (npow y m * geomSum y (k - 1)) := by
          rw [← npow_add, hnm, ← mul_assoc, mul_comm (npow y m) d, mul_assoc]
    have hlhs : natMul n (by omega) (npow y m) =
        natMul k hk (npow y m) + (natMul m hm (npow y n) + natMul m hm (d * (npow y m * geomSum y (k - 1)))) := by
      rw [natMul_congr (by omega) (Nat.add_pos_left hk m) (by omega : n = k + m), natMul_add k m hk hm]
      congr 1
      calc natMul m hm (npow y m)
          = natMul m hm (npow y n + d * (npow y m * geomSum y (k - 1))) := congrArg (natMul m hm) hym
        _ = natMul m hm (npow y n) + natMul m hm (d * (npow y m * geomSum y (k - 1))) := by
            unfold natMul; rw [left_distrib]
    have hrhs : natMul k hk 1 + natMul m hm (npow y n) =
        natMul k hk (npow y m) + (natMul m hm (npow y n) + natMul k hk (d * geomSum y (m - 1))) := by
      rw [hm_eq]; unfold natMul; rw [left_distrib, add_assoc]
      congr 1; rw [add_comm]
    rw [hlhs, hrhs]
    exact add_le_add_left _ (add_le_add_left _ hdcore)

-- Rational Young's inequality: for a, b : PosReal, r : QPos with r < 1 (and r + s = 1):
-- qpow a r * qpow b s ≤ ofQPos r * a + ofQPos s * b
theorem young_qpos (a b : PosReal) (r s : QPos) (hrs : r + s = 1) :
    qpow a r * qpow b s ≤ ofQPos r * a + ofQPos s * b := by
  induction r using Quotient.ind with | _ r =>
  induction s using Quotient.ind with | _ s =>
  let rq : QPos := Quotient.mk QPosSetoid r
  let sq : QPos := Quotient.mk QPosSetoid s
  change rq + sq = 1 at hrs
  show qpow a rq * qpow b sq ≤ ofQPos rq * a + ofQPos sq * b
  have hhrs : (r.num * s.den + s.num * r.den) = r.den * s.den := by
    have hq := Quotient.exact hrs
    change (r.num * s.den + s.num * r.den) * 1 = 1 * (r.den * s.den) at hq
    omega
  let m := r.num * s.den
  let k := s.num * r.den
  let n := r.den * s.den
  have hm : 0 < m := Nat.mul_pos r.hnum s.hden
  have hk : 0 < k := Nat.mul_pos s.hnum r.hden
  have hmn : m < n := by omega
  have hnm : n - m = k := by omega
  let y := nthRoot (a * inv b) n (Nat.mul_pos r.hden s.hden)
  have hyn := young_nat y m n hm hmn
  have hyn' : npow y n = a * inv b := npow_nthRoot _ n _
  have hym' : npow y m = qpow (a * inv b) rq := by
    have hr_eq : rq = QPos.mk m n hm (Nat.mul_pos r.hden s.hden) := by
      apply Quotient.sound
      change r.num * (r.den * s.den) = (r.num * s.den) * r.den
      simp only [Nat.mul_left_comm, Nat.mul_comm]
    rw [hr_eq]; rfl
  have hprod : qpow (a * inv b) rq * b = qpow a rq * qpow b sq := by
    rw [qpow_mul_base, qpow_inv_base]
    have hb : b = qpow b rq * qpow b sq := by
      rw [← qpow_add, hrs, qpow_one_exp]
    calc qpow a rq * inv (qpow b rq) * b
        = qpow a rq * inv (qpow b rq) * (qpow b rq * qpow b sq) := by rw [← hb]
      _ = qpow a rq * (inv (qpow b rq) * qpow b rq) * qpow b sq := by
          rw [mul_assoc, ← mul_assoc (inv (qpow b rq)), ← mul_assoc]
      _ = qpow a rq * 1 * qpow b sq := by rw [inv_mul]
      _ = qpow a rq * qpow b sq := by rw [mul_one]
  let invN := inv (ofQPos (QPos.ofNat n (Nat.mul_pos r.hden s.hden)))
  have hscaled := mul_le_mul_left (b * invN) hyn
  have hlhs : (b * invN) * natMul n (by omega) (npow y m) = qpow a rq * qpow b sq := by
    unfold natMul
    rw [← mul_assoc, mul_assoc b, inv_mul, mul_one, mul_comm b, hym', hprod]
  have hofQ : ∀ (c : Nat) (hc : 0 < c),
      invN * ofQPos (QPos.ofNat c hc) = ofQPos (QPos.mk c n hc (Nat.mul_pos r.hden s.hden)) := by
    intro c hc
    have hmul : ofQPos (QPos.ofNat n (Nat.mul_pos r.hden s.hden)) *
                (invN * ofQPos (QPos.ofNat c hc)) =
                ofQPos (QPos.ofNat n (Nat.mul_pos r.hden s.hden)) *
                ofQPos (QPos.mk c n hc (Nat.mul_pos r.hden s.hden)) := by
      rw [← mul_assoc, mul_inv, one_mul]
      apply ext; intro q; constructor
      · intro hq
        have h1 : q * QPos.inv (QPos.ofNat n (Nat.mul_pos r.hden s.hden)) <
                  QPos.mk c n hc (Nat.mul_pos r.hden s.hden) := by
          change q < QPos.ofNat c hc at hq
          have h := QPos.mul_lt_mul_right (QPos.inv (QPos.ofNat n (Nat.mul_pos r.hden s.hden))) hq
          have hcn : QPos.ofNat c hc * QPos.inv (QPos.ofNat n (Nat.mul_pos r.hden s.hden)) =
                     QPos.mk c n hc (Nat.mul_pos r.hden s.hden) := by
            apply Quotient.sound
            change (c * 1) * n = c * (1 * n)
            simp only [Nat.mul_one, Nat.one_mul]
          rwa [hcn] at h
        rcases QPos.dense h1 with ⟨t, hqt, htc⟩
        refine ⟨q * QPos.inv t, t, ?_, htc, by rw [QPos.mul_assoc, QPos.inv_mul, QPos.mul_one]⟩
        change q * QPos.inv t < QPos.ofNat n (Nat.mul_pos r.hden s.hden)
        have h2 := QPos.mul_lt_mul_right (QPos.ofNat n (Nat.mul_pos r.hden s.hden)) hqt
        rw [QPos.mul_assoc, QPos.inv_mul, QPos.mul_one] at h2
        have h3 := QPos.mul_lt_mul_right (QPos.inv t) h2
        rwa [QPos.mul_comm t _, QPos.mul_assoc, QPos.mul_inv, QPos.mul_one] at h3
      · rintro ⟨p, t, hp, ht, rfl⟩
        have hmul := QPos.mul_lt_mul hp ht
        have hcn : QPos.ofNat n (Nat.mul_pos r.hden s.hden) *
                   QPos.mk c n hc (Nat.mul_pos r.hden s.hden) = QPos.ofNat c hc := by
          apply Quotient.sound
          change (n * c) * 1 = c * (1 * n)
          simp only [Nat.mul_one, Nat.mul_comm]
        rwa [hcn] at hmul
    calc invN * ofQPos (QPos.ofNat c hc)
        = 1 * (invN * ofQPos (QPos.ofNat c hc)) := (one_mul _).symm
      _ = (invN * ofQPos (QPos.ofNat n _)) * (invN * ofQPos (QPos.ofNat c hc)) := by rw [inv_mul]
      _ = invN * (ofQPos (QPos.ofNat n _) * (invN * ofQPos (QPos.ofNat c hc))) := mul_assoc _ _ _
      _ = invN * (ofQPos (QPos.ofNat n _) * ofQPos (QPos.mk c n hc _)) := by rw [hmul]
      _ = (invN * ofQPos (QPos.ofNat n _)) * ofQPos (QPos.mk c n hc _) := (mul_assoc _ _ _).symm
      _ = 1 * ofQPos (QPos.mk c n hc _) := by rw [inv_mul]
      _ = ofQPos (QPos.mk c n hc _) := one_mul _
  have hrhs : (b * invN) * (natMul (n - m) (by omega) 1 + natMul m hm (npow y n)) =
      ofQPos rq * a + ofQPos sq * b := by
    rw [left_distrib, add_comm]
    congr 1
    · unfold natMul
      rw [hyn', ← mul_assoc, mul_assoc b invN, hofQ m hm]
      have hrm : QPos.mk m n hm (Nat.mul_pos r.hden s.hden) = rq := by
        apply Quotient.sound
        change (r.num * s.den) * r.den = r.num * (r.den * s.den)
        simp only [Nat.mul_left_comm, Nat.mul_comm]
      rw [hrm]
      calc b * ofQPos rq * (a * inv b)
          = ofQPos rq * (a * (b * inv b)) := by
            rw [mul_comm b (ofQPos rq), mul_assoc, mul_comm b (a * inv b),
                mul_assoc a (inv b) b, mul_comm (inv b) b]
        _ = ofQPos rq * a := by rw [mul_inv, mul_one]
    · unfold natMul
      rw [mul_one, mul_assoc, hofQ (n - m) (by omega)]
      have hsk : QPos.mk (n - m) n (by omega) (Nat.mul_pos r.hden s.hden) = sq := by
        apply Quotient.sound
        change (n - m) * s.den = s.num * (r.den * s.den)
        rw [hnm]
        show (s.num * r.den) * s.den = s.num * (r.den * s.den)
        exact Nat.mul_assoc s.num r.den s.den
      rw [hsk, mul_comm]
  rwa [hlhs, hrhs] at hscaled

-- Real exponent power rpow : PosReal → PosReal → PosReal (for positive exponent!)
def rpowGeOne (x : PosReal) (hx : 1 ≤ x) (t : PosReal) : PosReal :=
  sSup (fun y => ∃ q : QPos, t.L q ∧ y = qpow x q)
    (by rcases t.nonempty with ⟨q, hq⟩; exact ⟨qpow x q, q, hq, rfl⟩)
    (by
      rcases t.bounded with ⟨b, hb⟩
      refine ⟨qpow x b, ?_⟩
      rintro y ⟨q, hq, rfl⟩
      exact qpow_le_qpow_exp hx (QPos.le_of_lt (lt_of_L_of_not_L hq hb)))

noncomputable def rpow (x t : PosReal) : PosReal :=
  @dite _ (1 ≤ x) (Classical.propDecidable _)
    (fun h => rpowGeOne x h t)
    (fun h => inv (rpowGeOne (inv x) (by
      have hx1 : x < 1 := by
        rcases lt_trichotomy x 1 with hlt | rfl | hgt
        · exact hlt
        · exact False.elim (h (le_refl 1))
        · exact False.elim (h (le_of_lt hgt))
      have h1 := mul_lt_mul_left (inv x) hx1
      rw [inv_mul, mul_one] at h1
      exact le_of_lt h1) t))

theorem inv_inv (x : PosReal) : inv (inv x) = x := by
  calc inv (inv x) = inv (inv x) * 1 := (mul_one _).symm
    _ = inv (inv x) * (inv x * x) := by rw [inv_mul]
    _ = (inv (inv x) * inv x) * x := (mul_assoc _ _ _).symm
    _ = 1 * x := by rw [inv_mul]
    _ = x := one_mul x

theorem inv_one : inv 1 = 1 := by
  calc inv 1 = 1 * inv 1 := (one_mul _).symm
    _ = 1 := mul_inv 1

theorem inv_mul_distrib (x y : PosReal) : inv (x * y) = inv x * inv y := by
  have h : (x * y) * (inv x * inv y) = 1 := by
    calc (x * y) * (inv x * inv y)
        = (x * inv x) * (y * inv y) := by
          rw [mul_assoc, ← mul_assoc y, mul_comm y (inv x), mul_assoc (inv x), ← mul_assoc]
      _ = 1 * 1 := by rw [mul_inv, mul_inv]
      _ = 1 := mul_one 1
  calc inv (x * y) = inv (x * y) * 1 := (mul_one _).symm
    _ = inv (x * y) * ((x * y) * (inv x * inv y)) := by rw [h]
    _ = (inv (x * y) * (x * y)) * (inv x * inv y) := (mul_assoc _ _ _).symm
    _ = 1 * (inv x * inv y) := by rw [inv_mul]
    _ = inv x * inv y := one_mul _

theorem inv_le_inv {x y : PosReal} (h : x ≤ y) : inv y ≤ inv x := by
  rcases lt_trichotomy (inv y) (inv x) with hlt | heq | hgt
  · exact le_of_lt hlt
  · rw [heq]; exact le_refl _
  · exfalso
    have h1 := mul_lt_mul_left x hgt
    rw [mul_inv] at h1
    have h2 : x * inv y ≤ y * inv y := by
      rw [mul_comm x, mul_comm y]; exact mul_le_mul_left (inv y) h
    rw [mul_inv] at h2
    exact not_lt_of_le h2 h1

theorem inv_lt_inv {x y : PosReal} (h : x < y) : inv y < inv x := by
  have h1 := mul_lt_mul_left (inv x * inv y) h
  have hl : (inv x * inv y) * x = inv y := by
    rw [mul_comm (inv x) (inv y), mul_assoc, inv_mul, mul_one]
  have hr : (inv x * inv y) * y = inv x := by
    rw [mul_assoc, inv_mul, mul_one]
  rwa [hl, hr] at h1

theorem ofQPos_lt_ofQPos {a b : QPos} (h : a < b) : ofQPos a < ofQPos b :=
  ⟨a, QPos.lt_irrefl a, h⟩

theorem ofQPos_le_ofQPos {a b : QPos} (h : a ≤ b) : ofQPos a ≤ ofQPos b := by
  rcases h with hlt | rfl
  · exact le_of_lt (ofQPos_lt_ofQPos hlt)
  · exact le_refl _

theorem ofQPos_L_iff (x : PosReal) (q : QPos) : x.L q ↔ ofQPos q < x := by
  constructor
  · intro hxq
    exact ⟨q, QPos.lt_irrefl q, hxq⟩
  · rintro ⟨r, hqr, hxr⟩
    have hqle : q ≤ r := QPos.le_of_not_lt hqr
    rcases hqle with hlt | rfl
    · exact x.down hlt hxr
    · exact hxr

theorem ofQPos_add (a b : QPos) : ofQPos (a + b) = ofQPos a + ofQPos b := by
  apply ext; intro r; constructor
  · intro hr
    show (ofQPos a + ofQPos b).L r
    have hlt : r < a + b := hr
    let t := r * QPos.inv (a + b)
    have ht1 : t < 1 := by
      have h := QPos.mul_lt_mul_right (QPos.inv (a + b)) hlt
      rwa [QPos.mul_inv] at h
    refine ⟨a * t, b * t, ?_, ?_, ?_⟩
    · show a * t < a; simpa [QPos.mul_one] using QPos.mul_lt_mul_left a ht1
    · show b * t < b; simpa [QPos.mul_one] using QPos.mul_lt_mul_left b ht1
    · rw [← QPos.right_distrib]
      show r = (a + b) * (r * QPos.inv (a + b))
      rw [QPos.mul_comm r, ← QPos.mul_assoc, QPos.mul_inv, QPos.one_mul]
  · rintro ⟨p, q, hp, hq, rfl⟩
    exact QPos.add_lt_add hp hq

theorem ofQPos_mul (a b : QPos) : ofQPos (a * b) = ofQPos a * ofQPos b := by
  apply ext; intro r; constructor
  · intro hr
    have hlt : r < a * b := hr
    have hrb : r * QPos.inv b < a := by
      have h := QPos.mul_lt_mul_right (QPos.inv b) hlt
      rwa [QPos.mul_assoc, QPos.mul_inv, QPos.mul_one] at h
    rcases QPos.dense hrb with ⟨p, hrp, hpa⟩
    refine ⟨p, r * QPos.inv p, hpa, ?_, ?_⟩
    · change r * QPos.inv p < b
      have h1 := QPos.mul_lt_mul_right b hrp
      rw [QPos.mul_assoc, QPos.inv_mul, QPos.mul_one] at h1
      have h2 := QPos.mul_lt_mul_right (QPos.inv p) h1
      rwa [QPos.mul_comm p b, QPos.mul_assoc, QPos.mul_inv, QPos.mul_one] at h2
    · rw [QPos.mul_comm r, ← QPos.mul_assoc, QPos.mul_inv, QPos.one_mul]
  · rintro ⟨p, q, hp, hq, rfl⟩
    exact QPos.mul_lt_mul hp hq

-- Key continuity lemma: for any x ≥ 1 and c > 1, ∃ d : QPos such that qpow x d < c!
theorem qpow_small (x : PosReal) (c : PosReal) (hc : 1 < c) :
    ∃ d : QPos, qpow x d < c := by
  -- Pick q : QPos with 1 < q < c, and b : QPos with ¬ x.L b (so x ≤ ofQPos b).
  rcases hc with ⟨q1, h1q1, hcq1⟩
  rcases c.open_up hcq1 with ⟨q2, hq12, hcq2⟩
  have h1q2 : 1 < q2 := QPos.lt_of_le_of_lt (QPos.le_of_not_lt h1q1) hq12
  rcases QPos.sub_exists h1q2 with ⟨e, he⟩ -- 1 + e = q2
  rcases x.bounded with ⟨b, hbx⟩
  -- Pick n ≥ 1 with b < n * e, so x ≤ b < 1 + n*e ≤ (1 + e)^n = q2^n!
  rcases QPos.archimedean e b with ⟨n, hn, hbn⟩
  have hbn' : b < QPos.npow q2 n := by
    have h1 := QPos.bernoulli e n hn
    rw [he] at h1
    have h2 : b < 1 + QPos.ofNat n hn * e :=
      QPos.lt_trans hbn (by rw [QPos.add_comm]; exact QPos.lt_add_right _ _)
    exact QPos.lt_of_lt_of_le h2 h1
  let d : QPos := QPos.mk 1 n (by omega) hn
  refine ⟨d, ?_⟩
  -- Show qpow x d < ofQPos q2 < c!
  have hqd : qpow x d = nthRoot x n hn := by
    show npow (nthRoot x n hn) 1 = nthRoot x n hn
    exact npow_one _
  rw [hqd]
  have hnot : ¬ (nthRoot x n hn).L q2 := by
    show ¬ x.L (QPos.npow q2 n)
    exact not_L_up (QPos.le_of_lt hbn') hbx
  exact ⟨q2, hnot, hcq2⟩

theorem rpowGeOne_ofQPos (x : PosReal) (hx : 1 ≤ x) (q : QPos) :
    rpowGeOne x hx (ofQPos q) = qpow x q := by
  apply le_antisymm
  · apply sSup_le
    rintro y ⟨r, hr, rfl⟩
    exact qpow_le_qpow_exp hx (QPos.le_of_lt hr)
  · -- Show qpow x q ≤ rpowGeOne x hx (ofQPos q):
    -- For any r ∈ (qpow x q).L, need ∃ q' < q with (qpow x q').L r.
    intro r hr
    have hlt : ofQPos r < qpow x q := (ofQPos_L_iff (qpow x q) r).mp hr
    have hc : 1 < qpow x q * inv (ofQPos r) := by
      have h := mul_lt_mul_left (inv (ofQPos r)) hlt
      rw [inv_mul, mul_comm] at h
      exact h
    rcases qpow_small x (qpow x q * inv (ofQPos r)) hc with ⟨d, hd⟩
    -- Pick d' < min(d, q)
    rcases QPos.exists_lt q with ⟨q0, hq0⟩
    let d' : QPos := @ite _ (d < q0) (Classical.propDecidable _) d q0
    have hd'_lt_q : d' < q := by
      dsimp [d']; split
      · exact QPos.lt_trans ‹_› hq0
      · exact hq0
    have hd'_le_d : d' ≤ d := by
      dsimp [d']; split
      · exact QPos.le_refl d
      · exact QPos.le_of_not_lt ‹_›
    rcases QPos.sub_exists hd'_lt_q with ⟨q', hq'⟩ -- d' + q' = q
    have hq'q : q' < q := by rw [← hq', QPos.add_comm]; exact QPos.lt_add_right q' d'
    refine ⟨qpow x q', ⟨q', hq'q, rfl⟩, ?_⟩
    rw [ofQPos_L_iff]
    -- Show ofQPos r < qpow x q', i.e. ofQPos r * qpow x d' < qpow x q
    have h1 : qpow x d' < qpow x q * inv (ofQPos r) :=
      lt_of_le_of_lt (qpow_le_qpow_exp hx hd'_le_d) hd
    have h2 := mul_lt_mul_left (ofQPos r) h1
    have hrhs : ofQPos r * (qpow x q * inv (ofQPos r)) = qpow x q := by
      rw [mul_comm (qpow x q), ← mul_assoc, mul_inv, one_mul]
    rw [hrhs, ← hq', qpow_add] at h2
    have h3 := mul_lt_mul_left (inv (qpow x d')) h2
    rw [mul_comm (ofQPos r), ← mul_assoc, inv_mul, one_mul,
        ← mul_assoc, inv_mul, one_mul] at h3
    exact h3

theorem rpowGeOne_one_le (x : PosReal) (hx : 1 ≤ x) (t : PosReal) :
    1 ≤ rpowGeOne x hx t := by
  rcases t.nonempty with ⟨q, hq⟩
  exact le_trans (one_le_qpow hx q) (le_sSup ⟨q, hq, rfl⟩)

theorem rpowGeOne_mono_base {x y : PosReal} (hx : 1 ≤ x) (hxy : x ≤ y) (t : PosReal) :
    rpowGeOne x hx t ≤ rpowGeOne y (le_trans hx hxy) t := by
  apply sSup_le
  rintro _ ⟨q, hq, rfl⟩
  exact le_trans (qpow_le_qpow_base hxy q) (le_sSup ⟨q, hq, rfl⟩)

theorem rpowGeOne_mono_exp (x : PosReal) (hx : 1 ≤ x) {s t : PosReal} (hst : s ≤ t) :
    rpowGeOne x hx s ≤ rpowGeOne x hx t := by
  apply sSup_le
  rintro _ ⟨q, hq, rfl⟩
  exact le_sSup ⟨q, hst q hq, rfl⟩

theorem rpowGeOne_le_qpow (x : PosReal) (hx : 1 ≤ x) (t : PosReal) (q : QPos) (hq : ¬ t.L q) :
    rpowGeOne x hx t ≤ qpow x q := by
  apply sSup_le
  rintro _ ⟨r, hr, rfl⟩
  exact qpow_le_qpow_exp hx (QPos.le_of_lt (lt_of_L_of_not_L hr hq))

theorem qpow_le_rpowGeOne (x : PosReal) (hx : 1 ≤ x) (t : PosReal) (q : QPos) (hq : t.L q) :
    qpow x q ≤ rpowGeOne x hx t :=
  le_sSup ⟨q, hq, rfl⟩

theorem rpowGeOne_add (x : PosReal) (hx : 1 ≤ x) (s t : PosReal) :
    rpowGeOne x hx (s + t) = rpowGeOne x hx s * rpowGeOne x hx t := by
  apply le_antisymm
  · apply sSup_le
    rintro _ ⟨r, ⟨p, q, hp, hq, rfl⟩, rfl⟩
    rw [qpow_add]
    have h1 := qpow_le_rpowGeOne x hx s p hp
    have h2 := qpow_le_rpowGeOne x hx t q hq
    exact le_trans (mul_le_mul_left (qpow x p) h2)
                   (by rw [mul_comm _ (rpowGeOne x hx t), mul_comm _ (rpowGeOne x hx t)]; exact mul_le_mul_left _ h1)
  · intro r hr
    rcases hr with ⟨a, b, ha, hb, rfl⟩
    rcases ha with ⟨_, ⟨p, hp, rfl⟩, hap⟩
    rcases hb with ⟨_, ⟨q, hq, rfl⟩, hbq⟩
    refine ⟨qpow x (p + q), ⟨p + q, ⟨p, q, hp, hq, rfl⟩, rfl⟩, ?_⟩
    rw [qpow_add]
    exact ⟨a, b, hap, hbq, rfl⟩

theorem rpowGeOne_mul_base (x y : PosReal) (hx : 1 ≤ x) (hy : 1 ≤ y) (t : PosReal) :
    rpowGeOne (x * y) (by have h := mul_le_mul_left x hy; rw [mul_one] at h; exact le_trans hx h) t =
    rpowGeOne x hx t * rpowGeOne y hy t := by
  apply le_antisymm
  · apply sSup_le
    rintro _ ⟨q, hq, rfl⟩
    rw [qpow_mul_base]
    have h1 := qpow_le_rpowGeOne x hx t q hq
    have h2 := qpow_le_rpowGeOne y hy t q hq
    exact le_trans (mul_le_mul_left (qpow x q) h2)
                   (by rw [mul_comm _ (rpowGeOne y hy t), mul_comm _ (rpowGeOne y hy t)]; exact mul_le_mul_left _ h1)
  · intro r hr
    rcases hr with ⟨a, b, ⟨_, ⟨p, hp, rfl⟩, hap⟩, ⟨_, ⟨q, hq, rfl⟩, hbq⟩, rfl⟩
    rcases QPos.lt_trichotomy p q with hlt | rfl | hgt
    · refine ⟨qpow (x * y) q, ⟨q, hq, rfl⟩, ?_⟩
      rw [qpow_mul_base]
      exact ⟨a, b, qpow_le_qpow_exp hx (QPos.le_of_lt hlt) a hap, hbq, rfl⟩
    · refine ⟨qpow (x * y) p, ⟨p, hp, rfl⟩, ?_⟩
      rw [qpow_mul_base]
      exact ⟨a, b, hap, hbq, rfl⟩
    · refine ⟨qpow (x * y) p, ⟨p, hp, rfl⟩, ?_⟩
      rw [qpow_mul_base]
      exact ⟨a, b, hap, qpow_le_qpow_exp hy (QPos.le_of_lt hgt) b hbq, rfl⟩

theorem rpowGeOne_one_base (t : PosReal) : rpowGeOne 1 (le_refl 1) t = 1 := by
  apply le_antisymm
  · apply sSup_le; rintro _ ⟨q, _, rfl⟩; rw [qpow_one_base]; exact le_refl 1
  · exact rpowGeOne_one_le 1 (le_refl 1) t

theorem rpowGeOne_one_exp (x : PosReal) (hx : 1 ≤ x) : rpowGeOne x hx 1 = x := by
  change rpowGeOne x hx (ofQPos 1) = x
  rw [rpowGeOne_ofQPos x hx 1, qpow_one_exp]

theorem rpowGeOne_mul_exp (x : PosReal) (hx : 1 ≤ x) (s t : PosReal) :
    rpowGeOne (rpowGeOne x hx s) (rpowGeOne_one_le x hx s) t = rpowGeOne x hx (s * t) := by
  apply le_antisymm
  · apply sSup_le
    rintro _ ⟨q, hq, rfl⟩
    -- Need qpow (rpowGeOne x hx s) q ≤ rpowGeOne x hx (s * t).
    -- Pick q' > q with t.L q', then for any p ∈ s.L, p * q < s * t.
    -- Actually: qpow (rpowGeOne x hx s) q = rpowGeOne (rpowGeOne x hx s) _ (ofQPos q),
    -- wait: show qpow (rpowGeOne x hx s) q ≤ rpowGeOne x hx (s * ofQPos q) ≤ rpowGeOne x hx (s * t)!
    -- First show qpow (rpowGeOne x hx s) q ≤ rpowGeOne x hx (s * t) directly via q_upper:
    -- For any r ∉ (s * t).L? Even easier: show rpowGeOne x hx s ≤ qpow x p for any p ∉ s.L!
    -- Wait: if we just prove ∀ r < (qpow (rpowGeOne x hx s) q), r < rpowGeOne x hx (s * t):
    -- Let y = rpowGeOne x hx s. Since qpow y q = (nthRoot y d)^m:
    -- For ANY p ∉ s.L: y ≤ qpow x p, so qpow y q ≤ qpow (qpow x p) q = qpow x (p * q)!
    -- Wait: if p ∉ s.L, we can pick p arbitrarily close to s!
    -- Specifically, pick q' > q with t.L q' (by t.open_up hq).
    -- Then 1 < q' / q, so by approx_mul s (q'/q), pick p1 ∈ s.L, p2 ∉ s.L with p2 < (q'/q) * p1!
    -- Then p2 * q < p1 * q' ∈ (s * t).L!!
    -- So qpow (rpowGeOne x hx s) q ≤ qpow (qpow x p2) q = qpow x (p2 * q) ≤ rpowGeOne x hx (s * t)!!
    rcases t.open_up hq with ⟨q', hqq', htq'⟩
    have hr : 1 < q' * QPos.inv q := by
      have h := QPos.mul_lt_mul_right (QPos.inv q) hqq'
      rwa [QPos.mul_inv] at h
    rcases approx_mul s (q' * QPos.inv q) hr with ⟨p1, p2, hsp1, hsp2, hp12⟩
    have hy : rpowGeOne x hx s ≤ qpow x p2 := rpowGeOne_le_qpow x hx s p2 hsp2
    have h1 : qpow (rpowGeOne x hx s) q ≤ qpow x (p2 * q) := by
      rw [← qpow_mul_exp]; exact qpow_le_qpow_base hy q
    have hp2q : (s * t).L (p2 * q) := by
      have hlt : p2 * q < p1 * q' := by
        have h := QPos.mul_lt_mul_right q hp12
        have hsimp : q' * QPos.inv q * p1 * q = p1 * q' := by
          rw [QPos.mul_assoc (q' * QPos.inv q), QPos.mul_comm p1 q, ← QPos.mul_assoc,
              QPos.mul_assoc q', QPos.inv_mul, QPos.mul_one, QPos.mul_comm]
        rwa [hsimp] at h
      exact (s * t).down hlt ⟨p1, q', hsp1, htq', rfl⟩
    exact le_trans h1 (qpow_le_rpowGeOne x hx (s * t) (p2 * q) hp2q)
  · apply sSup_le
    rintro _ ⟨r, ⟨p, q, hp, hq, rfl⟩, rfl⟩
    have h1 : qpow x p ≤ rpowGeOne x hx s := qpow_le_rpowGeOne x hx s p hp
    have h2 : qpow x (p * q) ≤ qpow (rpowGeOne x hx s) q := by
      rw [← qpow_mul_exp]; exact qpow_le_qpow_base h1 q
    exact le_trans h2 (qpow_le_rpowGeOne (rpowGeOne x hx s) (rpowGeOne_one_le x hx s) t q hq)

theorem rpowGeOne_congr {x y : PosReal} (hx : 1 ≤ x) (hy : 1 ≤ y) (h : x = y) (t : PosReal) :
    rpowGeOne x hx t = rpowGeOne y hy t := by subst h; rfl

theorem rpow_of_one_le {x : PosReal} (hx : 1 ≤ x) (t : PosReal) :
    rpow x t = rpowGeOne x hx t := by
  unfold rpow; exact dite_eq_left hx

theorem rpow_of_lt_one {x : PosReal} (hx : x < 1) (t : PosReal) :
    rpow x t = inv (rpowGeOne (inv x) (by
      have h := mul_lt_mul_left (inv x) hx
      rw [inv_mul, mul_one] at h; exact le_of_lt h) t) := by
  unfold rpow
  have hnot : ¬ (1 ≤ x) := fun h => not_lt_of_le h hx
  exact dite_eq_right hnot

theorem rpow_one_base (t : PosReal) : rpow 1 t = 1 := by
  rw [rpow_of_one_le (le_refl 1), rpowGeOne_one_base]

theorem rpow_inv_base (x t : PosReal) : rpow (inv x) t = inv (rpow x t) := by
  rcases lt_trichotomy x 1 with hx1 | rfl | h1x
  · have h1ix : 1 ≤ inv x := by
      have h := mul_lt_mul_left (inv x) hx1
      rw [inv_mul, mul_one] at h; exact le_of_lt h
    rw [rpow_of_one_le h1ix, rpow_of_lt_one hx1, inv_inv]
  · rw [inv_one, rpow_one_base, inv_one]
  · have hix1 : inv x < 1 := by
      have h := mul_lt_mul_left (inv x) h1x
      rw [inv_mul, mul_one] at h; exact h
    rw [rpow_of_lt_one hix1, rpow_of_one_le (le_of_lt h1x)]
    congr 1
    exact rpowGeOne_congr _ (le_of_lt h1x) (inv_inv x) t

theorem rpow_one_exp (x : PosReal) : rpow x 1 = x := by
  rcases lt_trichotomy x 1 with hx1 | rfl | h1x
  · rw [rpow_of_lt_one hx1, rpowGeOne_one_exp, inv_inv]
  · rw [rpow_one_base]
  · rw [rpow_of_one_le (le_of_lt h1x), rpowGeOne_one_exp]

theorem rpow_ofQPos (x : PosReal) (q : QPos) : rpow x (ofQPos q) = qpow x q := by
  rcases lt_trichotomy x 1 with hx1 | rfl | h1x
  · rw [rpow_of_lt_one hx1, rpowGeOne_ofQPos, qpow_inv_base, inv_inv]
  · rw [rpow_one_base, qpow_one_base]
  · rw [rpow_of_one_le (le_of_lt h1x), rpowGeOne_ofQPos]

theorem rpow_add (x s t : PosReal) : rpow x (s + t) = rpow x s * rpow x t := by
  rcases lt_trichotomy x 1 with hx1 | rfl | h1x
  · rw [rpow_of_lt_one hx1, rpow_of_lt_one hx1, rpow_of_lt_one hx1,
        rpowGeOne_add, inv_mul_distrib]
  · rw [rpow_one_base, rpow_one_base, rpow_one_base, mul_one]
  · rw [rpow_of_one_le (le_of_lt h1x), rpow_of_one_le (le_of_lt h1x),
        rpow_of_one_le (le_of_lt h1x), rpowGeOne_add]

theorem rpow_mul_exp (x s t : PosReal) : rpow (rpow x s) t = rpow x (s * t) := by
  rcases lt_trichotomy x 1 with hx1 | rfl | h1x
  · have h1ix : 1 ≤ inv x := by
      have h := mul_lt_mul_left (inv x) hx1
      rw [inv_mul, mul_one] at h; exact le_of_lt h
    have hstep : rpow (rpow (inv x) s) t = rpow (inv x) (s * t) := by
      rw [rpow_of_one_le h1ix, rpow_of_one_le (rpowGeOne_one_le _ h1ix s),
          rpow_of_one_le h1ix, rpowGeOne_mul_exp]
    rw [rpow_inv_base, rpow_inv_base, rpow_inv_base] at hstep
    calc rpow (rpow x s) t = inv (inv (rpow (rpow x s) t)) := (inv_inv _).symm
      _ = inv (inv (rpow x (s * t))) := by rw [hstep]
      _ = rpow x (s * t) := inv_inv _
  · rw [rpow_one_base, rpow_one_base, rpow_one_base]
  · rw [rpow_of_one_le (le_of_lt h1x), rpow_of_one_le (rpowGeOne_one_le _ (le_of_lt h1x) s),
        rpow_of_one_le (le_of_lt h1x), rpowGeOne_mul_exp]

theorem rpow_mul_base (x y t : PosReal) : rpow (x * y) t = rpow x t * rpow y t := by
  -- Reduce to 1 ≤ x and 1 ≤ y by cases!
  have hcase : ∀ a b : PosReal, 1 ≤ a → 1 ≤ b → rpow (a * b) t = rpow a t * rpow b t := by
    intro a b ha hb
    have hab : 1 ≤ a * b := by
      have h := mul_le_mul_left a hb; rw [mul_one] at h; exact le_trans ha h
    rw [rpow_of_one_le hab, rpow_of_one_le ha, rpow_of_one_le hb, rpowGeOne_mul_base]
  have hmix : ∀ a b : PosReal, 1 ≤ a → b < 1 → rpow (a * b) t = rpow a t * rpow b t := by
    intro a b ha hb
    have h1ib : 1 ≤ inv b := by
      have h := mul_lt_mul_left (inv b) hb; rw [inv_mul, mul_one] at h; exact le_of_lt h
    rcases lt_trichotomy (a * b) 1 with hab1 | hab1 | h1ab
    · -- a * b < 1, so inv b = a * inv (a * b) with 1 ≤ a and 1 ≤ inv (a * b)
      have h1iab : 1 ≤ inv (a * b) := by
        have h := mul_lt_mul_left (inv (a * b)) hab1; rw [inv_mul, mul_one] at h; exact le_of_lt h
      have heq : inv b = a * inv (a * b) := by
        rw [inv_mul_distrib, ← mul_assoc, mul_inv, one_mul]
      have h := hcase a (inv (a * b)) ha h1iab
      rw [← heq, rpow_inv_base, rpow_inv_base] at h
      -- inv (rpow b t) = rpow a t * inv (rpow (a * b) t)
      calc rpow (a * b) t = rpow (a * b) t * (inv (rpow b t) * rpow b t) := by rw [inv_mul, mul_one]
        _ = rpow (a * b) t * ((rpow a t * inv (rpow (a * b) t)) * rpow b t) := by rw [h]
        _ = (rpow (a * b) t * inv (rpow (a * b) t)) * (rpow a t * rpow b t) := by
            rw [mul_comm (rpow a t), mul_assoc (inv _), ← mul_assoc (rpow (a * b) t)]
        _ = rpow a t * rpow b t := by rw [mul_inv, one_mul]
    · -- a * b = 1, so b = inv a
      have hba : b = inv a := by
        calc b = 1 * b := (one_mul b).symm
          _ = (inv a * a) * b := by rw [inv_mul]
          _ = inv a * (a * b) := mul_assoc _ _ _
          _ = inv a * 1 := by rw [hab1]
          _ = inv a := mul_one _
      rw [hab1, hba, rpow_one_base, rpow_inv_base, mul_inv]
    · -- 1 < a * b, so a = (a * b) * inv b with 1 ≤ a*b and 1 ≤ inv b
      have heq : a = (a * b) * inv b := by rw [mul_assoc, mul_inv, mul_one]
      have h := hcase (a * b) (inv b) (le_of_lt h1ab) h1ib
      rw [← heq, rpow_inv_base] at h
      calc rpow (a * b) t = rpow (a * b) t * (inv (rpow b t) * rpow b t) := by rw [inv_mul, mul_one]
        _ = (rpow (a * b) t * inv (rpow b t)) * rpow b t := (mul_assoc _ _ _).symm
        _ = rpow a t * rpow b t := by rw [← h]
  rcases lt_trichotomy x 1 with hx1 | rfl | h1x
  · rcases lt_trichotomy y 1 with hy1 | rfl | h1y
    · have h1ix : 1 ≤ inv x := by
        have h := mul_lt_mul_left (inv x) hx1; rw [inv_mul, mul_one] at h; exact le_of_lt h
      have h1iy : 1 ≤ inv y := by
        have h := mul_lt_mul_left (inv y) hy1; rw [inv_mul, mul_one] at h; exact le_of_lt h
      have h := hcase (inv x) (inv y) h1ix h1iy
      rw [← inv_mul_distrib, rpow_inv_base, rpow_inv_base, rpow_inv_base, ← inv_mul_distrib] at h
      calc rpow (x * y) t = inv (inv (rpow (x * y) t)) := (inv_inv _).symm
        _ = inv (inv (rpow x t * rpow y t)) := by rw [h]
        _ = rpow x t * rpow y t := inv_inv _
    · rw [mul_one, rpow_one_base, mul_one]
    · rw [mul_comm x y, mul_comm (rpow x t)]
      exact hmix y x (le_of_lt h1y) hx1
  · rw [one_mul, rpow_one_base, one_mul]
  · rcases lt_trichotomy y 1 with hy1 | rfl | h1y
    · exact hmix x y (le_of_lt h1x) hy1
    · rw [mul_one, rpow_one_base, mul_one]
    · exact hcase x y (le_of_lt h1x) (le_of_lt h1y)

theorem rpow_le_rpow_base {x y : PosReal} (h : x ≤ y) (t : PosReal) :
    rpow x t ≤ rpow y t := by
  have h1 : 1 ≤ y * inv x := by
    have h' := mul_le_mul_left (inv x) h
    rw [inv_mul, mul_comm] at h'; exact h'
  have h2 : 1 ≤ rpow (y * inv x) t := by
    rw [rpow_of_one_le h1]; exact rpowGeOne_one_le _ h1 t
  rw [rpow_mul_base, rpow_inv_base] at h2
  have h3 := mul_le_mul_left (rpow x t) h2
  rw [mul_one, mul_comm (rpow y t), ← mul_assoc, mul_inv, one_mul] at h3
  exact h3

-- Real Young's inequality on PosReal:
-- If inv p + inv q = 1, then a * b ≤ inv p * rpow a p + inv q * rpow b q!
theorem young_posReal (a b p q : PosReal) (hpq : inv p + inv q = 1) :
    a * b ≤ inv p * rpow a p + inv q * rpow b q := by
  let A := rpow a p
  let B := rpow b q
  have ha : rpow A (inv p) = a := by
    show rpow (rpow a p) (inv p) = a
    rw [rpow_mul_exp, mul_inv, rpow_one_exp]
  have hb : rpow B (inv q) = b := by
    show rpow (rpow b q) (inv q) = b
    rw [rpow_mul_exp, mul_inv, rpow_one_exp]
  -- To show a * b ≤ inv p * A + inv q * B, show for every c > 1:
  -- a * b ≤ c * (inv p * A + inv q * B)!
  -- Even simpler: prove by contradiction! Suppose inv p * A + inv q * B < a * b!
  apply le_of_not_lt
  intro hlt
  -- Ratio c := (a * b) / (inv p * A + inv q * B) > 1.
  let S := inv p * A + inv q * B
  have hc : 1 < (a * b) * inv S := by
    have h := mul_lt_mul_left (inv S) hlt
    rw [inv_mul, mul_comm] at h; exact h
  -- Pick c1 > 1 with c1^3 < (a * b) / S (via nthRoot of c)!
  let c1 := nthRoot ((a * b) * inv S) 3 (by omega)
  have h1c1 : 1 < c1 := by
    rcases lt_trichotomy 1 c1 with h | heq | h
    · exact h
    · exfalso
      have h3 := npow_nthRoot ((a * b) * inv S) 3 (by omega)
      have hone : npow 1 3 = 1 := by simp [npow, one_mul]
      change npow c1 3 = (a * b) * inv S at h3
      rw [← heq, hone] at h3
      rw [← h3] at hc; exact lt_irrefl 1 hc
    · exfalso
      have h3 := npow_lt_npow (by omega : 0 < 3) h
      rw [npow_nthRoot] at h3
      have hone : npow 1 3 = 1 := by simp [npow, one_mul]
      rw [hone] at h3
      exact lt_irrefl 1 (lt_trans hc h3)
  -- Pick d1, d2 : QPos with qpow (max(A, inv A)) d1 < c1 and qpow (max(B, inv B)) d2 < c1
  -- AND d3 : QPos with ofQPos d3 * B < (c1 - 1) * S!
  let A' := @ite _ (1 ≤ A) (Classical.propDecidable _) A (inv A)
  let B' := @ite _ (1 ≤ B) (Classical.propDecidable _) B (inv B)
  rcases qpow_small A' c1 h1c1 with ⟨d1, hd1⟩
  rcases qpow_small B' c1 h1c1 with ⟨d2, hd2⟩
  rcases sub_exists h1c1 with ⟨e1, he1⟩ -- 1 + e1 = c1
  rcases (e1 * S * inv B).nonempty with ⟨d3, hd3⟩
  -- Pick d < min(d1, d2, d3)
  let d12 := @ite _ (d1 < d2) (Classical.propDecidable _) d1 d2
  let d := @ite _ (d12 < d3) (Classical.propDecidable _) d12 d3
  have hd_le1 : d ≤ d1 := by
    have h12 : d12 ≤ d1 := by dsimp [d12]; split; exact QPos.le_refl _; exact QPos.le_of_not_lt ‹_›
    have hd12 : d ≤ d12 := by dsimp [d]; split; exact QPos.le_refl _; exact QPos.le_of_not_lt ‹_›
    exact QPos.le_trans hd12 h12
  have hd_le2 : d ≤ d2 := by
    have h12 : d12 ≤ d2 := by dsimp [d12]; split; exact QPos.le_of_lt ‹_›; exact QPos.le_refl _
    have hd12 : d ≤ d12 := by dsimp [d]; split; exact QPos.le_refl _; exact QPos.le_of_not_lt ‹_›
    exact QPos.le_trans hd12 h12
  have hd_le3 : d ≤ d3 := by
    dsimp [d]; split; exact QPos.le_of_lt ‹_›; exact QPos.le_refl _
  -- Use approx_add (inv p) d to get r ∈ (inv p).L, r' ∉ (inv p).L with r' < r + d!
  rcases approx_add (inv p) d with ⟨r, r', hr, hr', hrr'⟩
  -- Note r < inv p < 1, so s := 1 - r > inv q!
  have hr1 : r < 1 := by
    have hip1 : inv p < 1 := by
      rw [← hpq]; exact lt_add_right (inv p) (inv q)
    exact lt_of_L_of_not_L hr (by intro h; exact not_lt_of_le (le_of_lt hip1) ((ofQPos_L_iff (inv p) 1).mp h))
  rcases QPos.sub_exists hr1 with ⟨s, hrs⟩ -- r + s = 1
  -- Gap δ := inv p - r < d!
  have hro : ofQPos r < inv p := (ofQPos_L_iff (inv p) r).mp hr
  rcases sub_exists hro with ⟨δ, hδ⟩ -- ofQPos r + δ = inv p
  have hδ_lt_d : δ < ofQPos d := by
    have h1 : inv p ≤ ofQPos r' := le_of_not_lt (fun h => hr' ((ofQPos_L_iff (inv p) r').mpr h))
    have h2 : ofQPos r + δ < ofQPos r + ofQPos d := by
      rw [hδ, ← ofQPos_add]
      exact lt_of_le_of_lt h1 (ofQPos_lt_ofQPos hrr')
    rcases lt_trichotomy δ (ofQPos d) with hlt | heq | hgt
    · exact hlt
    · rw [heq] at h2; exact False.elim (lt_irrefl _ h2)
    · exfalso; exact lt_irrefl _ (lt_trans h2 (add_lt_add_left (ofQPos r) hgt))
  -- Also ofQPos s = inv q + δ!
  have hs_eq : ofQPos s = inv q + δ := by
    apply add_cancel_left (z := ofQPos r)
    rw [← ofQPos_add, hrs]
    change (1 : PosReal) = ofQPos r + (inv q + δ)
    rw [← hpq, ← add_assoc, add_comm (ofQPos r) (inv q), add_assoc, hδ, add_comm]
  have h1A' : 1 ≤ A' := by
    dsimp [A']; split
    · assumption
    · have hA1 : A < 1 := by
        rcases lt_trichotomy A 1 with h | heq | h
        · exact h
        · exact False.elim (‹¬ 1 ≤ A› (heq ▸ le_refl 1))
        · exact False.elim (‹¬ 1 ≤ A› (le_of_lt h))
      have h := mul_lt_mul_left (inv A) hA1; rw [inv_mul, mul_one] at h; exact le_of_lt h
  have h1B' : 1 ≤ B' := by
    dsimp [B']; split
    · assumption
    · have hB1 : B < 1 := by
        rcases lt_trichotomy B 1 with h | heq | h
        · exact h
        · exact False.elim (‹¬ 1 ≤ B› (heq ▸ le_refl 1))
        · exact False.elim (‹¬ 1 ≤ B› (le_of_lt h))
      have h := mul_lt_mul_left (inv B) hB1; rw [inv_mul, mul_one] at h; exact le_of_lt h
  have hAd : rpow A' δ < c1 := by
    rw [rpow_of_one_le h1A']
    have h1 := rpowGeOne_mono_exp A' h1A' (le_of_lt hδ_lt_d)
    rw [rpowGeOne_ofQPos A' h1A' d] at h1
    exact lt_of_le_of_lt (le_trans h1 (qpow_le_qpow_exp h1A' hd_le1)) hd1
  have hBd : rpow B' δ < c1 := by
    rw [rpow_of_one_le h1B']
    have h1 := rpowGeOne_mono_exp B' h1B' (le_of_lt hδ_lt_d)
    rw [rpowGeOne_ofQPos B' h1B' d] at h1
    exact lt_of_le_of_lt (le_trans h1 (qpow_le_qpow_exp h1B' hd_le2)) hd2
  -- Show a ≤ c1 * qpow A r and b ≤ c1 * qpow B s!
  have ha_bd : a ≤ c1 * qpow A r := by
    rw [← ha, ← hδ, rpow_add, rpow_ofQPos]
    have hAr : rpow A δ ≤ c1 := by
      dsimp [A'] at hAd
      split at hAd
      · exact le_of_lt hAd
      · have hA1 : A < 1 := by
          rcases lt_trichotomy A 1 with h | heq | h
          · exact h
          · exact False.elim (‹¬ 1 ≤ A› (heq ▸ le_refl 1))
          · exact False.elim (‹¬ 1 ≤ A› (le_of_lt h))
        have hle1 : rpow A δ ≤ 1 := by
          rw [← rpow_one_base δ]; exact rpow_le_rpow_base (le_of_lt hA1) δ
        exact le_trans hle1 (le_of_lt h1c1)
    rw [mul_comm (qpow A r)]
    have h := mul_le_mul_left (qpow A r) hAr
    rwa [mul_comm (qpow A r), mul_comm (qpow A r)] at h
  have hb_bd : b ≤ c1 * qpow B s := by
    rw [← hb, ← rpow_ofQPos B s, hs_eq, rpow_add]
    -- Need rpow B (inv q) ≤ c1 * (rpow B (inv q) * rpow B δ), i.e., inv (rpow B δ) ≤ c1!
    have hBi : inv (rpow B δ) ≤ c1 := by
      dsimp [B'] at hBd
      split at hBd
      · have hge1 : 1 ≤ rpow B δ := by
          rw [rpow_of_one_le ‹1 ≤ B›]; exact rpowGeOne_one_le B ‹1 ≤ B› δ
        exact le_trans (by simpa [inv_one] using inv_le_inv hge1) (le_of_lt h1c1)
      · rw [← rpow_inv_base]; exact le_of_lt hBd
    have h1 := mul_le_mul_left (rpow B (inv q) * rpow B δ) hBi
    have hl : (rpow B (inv q) * rpow B δ) * inv (rpow B δ) = rpow B (inv q) := by
      rw [mul_assoc, mul_inv, mul_one]
    rw [hl, mul_comm _ c1] at h1
    exact h1
  -- Now by young_qpos: qpow A r * qpow B s ≤ ofQPos r * A + ofQPos s * B ≤ c1 * S!
  have hyq := young_qpos A B r s hrs
  have hrhs_bd : ofQPos r * A + ofQPos s * B ≤ c1 * S := by
    have h1 : ofQPos r * A ≤ inv p * A := by
      rw [mul_comm _ A, mul_comm _ A]; exact mul_le_mul_left A (le_of_lt hro)
    have h2 : ofQPos s * B = inv q * B + δ * B := by rw [hs_eq, right_distrib]
    have h3 : δ * B < e1 * S := by
      have hd3' : ofQPos d3 < e1 * S * inv B := (ofQPos_L_iff _ d3).mp hd3
      have hdd3 : δ < e1 * S * inv B := lt_trans hδ_lt_d (lt_of_le_of_lt (ofQPos_le_ofQPos hd_le3) hd3')
      have hmul := mul_lt_mul_left B hdd3
      rw [mul_comm B δ, mul_comm (e1 * S), ← mul_assoc, mul_inv, one_mul] at hmul
      exact hmul
    have hsum : ofQPos r * A + ofQPos s * B ≤ S + e1 * S := by
      rw [h2, ← add_assoc]
      have ha' : ofQPos r * A + inv q * B ≤ S := by
        show ofQPos r * A + inv q * B ≤ inv p * A + inv q * B
        rw [add_comm _ (inv q * B), add_comm (inv p * A)]
        exact add_le_add_left (inv q * B) h1
      have hb' : (ofQPos r * A + inv q * B) + δ * B ≤ S + δ * B := by
        rw [add_comm _ (δ * B), add_comm S]; exact add_le_add_left (δ * B) ha'
      exact le_trans hb' (add_le_add_left S (le_of_lt h3))
    have hc1S : S + e1 * S = c1 * S := by
      rw [← he1, right_distrib, one_mul]
    rwa [hc1S] at hsum
  -- Combine: a * b ≤ (c1 * qpow A r) * (c1 * qpow B s) = c1^2 * (qpow A r * qpow B s) ≤ c1^3 * S = a * b?
  -- Wait: c1^3 = (a * b) * inv S, so c1^3 * S = a * b! We get strict inequality because h3 was strict!
  have hab_le : a * b ≤ (c1 * c1) * (qpow A r * qpow B s) := by
    have h1 := mul_le_mul_left a hb_bd
    have h2 : a * (c1 * qpow B s) ≤ (c1 * qpow A r) * (c1 * qpow B s) := by
      rw [mul_comm a, mul_comm (c1 * qpow A r)]; exact mul_le_mul_left _ ha_bd
    have h3 : (c1 * qpow A r) * (c1 * qpow B s) = (c1 * c1) * (qpow A r * qpow B s) := by
      rw [mul_assoc, ← mul_assoc (qpow A r), mul_comm (qpow A r) c1, mul_assoc c1, ← mul_assoc]
    rw [← h3]; exact le_trans h1 h2
  -- Actually we got a * b ≤ c1^3 * S = a * b, which is not a contradiction unless one step is strict!
  -- Wait: h3 (δ * B < e1 * S) IS STRICT! So hrhs_bd IS STRICT: ofQPos r * A + ofQPos s * B < c1 * S!
  have hrhs_lt : ofQPos r * A + ofQPos s * B < c1 * S := by
    have h1 : ofQPos r * A ≤ inv p * A := by
      rw [mul_comm _ A, mul_comm _ A]; exact mul_le_mul_left A (le_of_lt hro)
    have h2 : ofQPos s * B = inv q * B + δ * B := by rw [hs_eq, right_distrib]
    have h3 : δ * B < e1 * S := by
      have hd3' : ofQPos d3 < e1 * S * inv B := (ofQPos_L_iff _ d3).mp hd3
      have hdd3 : δ < e1 * S * inv B := lt_trans hδ_lt_d (lt_of_le_of_lt (ofQPos_le_ofQPos hd_le3) hd3')
      have hmul := mul_lt_mul_left B hdd3
      rw [mul_comm B δ, mul_comm (e1 * S), ← mul_assoc, mul_inv, one_mul] at hmul
      exact hmul
    have hsum : ofQPos r * A + ofQPos s * B < S + e1 * S := by
      rw [h2, ← add_assoc]
      have ha' : ofQPos r * A + inv q * B ≤ S := by
        show ofQPos r * A + inv q * B ≤ inv p * A + inv q * B
        rw [add_comm _ (inv q * B), add_comm (inv p * A)]
        exact add_le_add_left (inv q * B) h1
      have hb' : (ofQPos r * A + inv q * B) + δ * B ≤ S + δ * B := by
        rw [add_comm _ (δ * B), add_comm S]; exact add_le_add_left (δ * B) ha'
      exact lt_of_le_of_lt hb' (add_lt_add_left S h3)
    have hc1S : S + e1 * S = c1 * S := by rw [← he1, right_distrib, one_mul]
    rwa [hc1S] at hsum
  have htot : a * b < (c1 * c1) * (c1 * S) :=
    lt_of_le_of_lt hab_le (mul_lt_mul_left (c1 * c1) (lt_of_le_of_lt hyq hrhs_lt))
  have hc13 : (c1 * c1) * (c1 * S) = a * b := by
    have h3 : npow c1 3 = (a * b) * inv S := npow_nthRoot _ 3 (by omega)
    have h3' : c1 * c1 * c1 = (a * b) * inv S := by
      simpa [npow, one_mul] using h3
    rw [← mul_assoc, h3', mul_assoc, inv_mul, mul_one]
  rw [hc13] at htot
  exact lt_irrefl _ htot

theorem add_left_comm (a b c : PosReal) : a + (b + c) = b + (a + c) := by
  rw [← add_assoc, add_comm a b, add_assoc]

theorem mul_left_comm (a b c : PosReal) : a * (b * c) = b * (a * c) := by
  rw [← mul_assoc, mul_comm a b, mul_assoc]

end PosReal

-- ============================================================================
-- SECTION 3: REAL NUMBERS (R = Grothendieck group of PosReal)
-- ============================================================================

def RRaw : Type := PosReal × PosReal

def RRaw.equiv (x y : RRaw) : Prop := x.1 + y.2 = y.1 + x.2

theorem RRaw.equiv_refl (x : RRaw) : RRaw.equiv x x := rfl
theorem RRaw.equiv_symm {x y : RRaw} (h : RRaw.equiv x y) : RRaw.equiv y x := h.symm
theorem RRaw.equiv_trans {x y z : RRaw} (h1 : RRaw.equiv x y) (h2 : RRaw.equiv y z) :
    RRaw.equiv x z := by
  unfold RRaw.equiv at *
  apply PosReal.add_cancel_left (z := y.1 + y.2)
  calc (y.1 + y.2) + (x.1 + z.2)
      = (x.1 + y.2) + (y.1 + z.2) := by simp only [PosReal.add_assoc, PosReal.add_left_comm, PosReal.add_comm]
    _ = (y.1 + x.2) + (z.1 + y.2) := by rw [h1, h2]
    _ = (y.1 + y.2) + (z.1 + x.2) := by simp only [PosReal.add_assoc, PosReal.add_left_comm, PosReal.add_comm]

instance RSetoid : Setoid RRaw where
  r := RRaw.equiv
  iseqv := ⟨RRaw.equiv_refl, RRaw.equiv_symm, RRaw.equiv_trans⟩

def R : Type := Quotient RSetoid

namespace R

def mk (a b : PosReal) : R := Quotient.mk RSetoid (a, b)
def zero : R := mk 1 1
def one : R := mk (1 + 1) 1
def ofPosReal (x : PosReal) : R := mk (x + 1) 1

instance : Zero R := ⟨zero⟩
instance : One R := ⟨one⟩

def addRaw (x y : RRaw) : RRaw := (x.1 + y.1, x.2 + y.2)
def negRaw (x : RRaw) : RRaw := (x.2, x.1)
def mulRaw (x y : RRaw) : RRaw := (x.1 * y.1 + x.2 * y.2, x.1 * y.2 + x.2 * y.1)
def ltRaw (x y : RRaw) : Prop := x.1 + y.2 < y.1 + x.2
def leRaw (x y : RRaw) : Prop := x.1 + y.2 ≤ y.1 + x.2

theorem addRaw_compat {x₁ x₂ y₁ y₂ : RRaw} (hx : x₁ ≈ x₂) (hy : y₁ ≈ y₂) :
    addRaw x₁ y₁ ≈ addRaw x₂ y₂ := by
  change x₁.1 + x₂.2 = x₂.1 + x₁.2 at hx
  change y₁.1 + y₂.2 = y₂.1 + y₁.2 at hy
  change (x₁.1 + y₁.1) + (x₂.2 + y₂.2) = (x₂.1 + y₂.1) + (x₁.2 + y₁.2)
  calc (x₁.1 + y₁.1) + (x₂.2 + y₂.2)
      = (x₁.1 + x₂.2) + (y₁.1 + y₂.2) := by simp only [PosReal.add_assoc, PosReal.add_left_comm, PosReal.add_comm]
    _ = (x₂.1 + x₁.2) + (y₂.1 + y₁.2) := by rw [hx, hy]
    _ = (x₂.1 + y₂.1) + (x₁.2 + y₁.2) := by simp only [PosReal.add_assoc, PosReal.add_left_comm, PosReal.add_comm]

theorem negRaw_compat {x₁ x₂ : RRaw} (hx : x₁ ≈ x₂) : negRaw x₁ ≈ negRaw x₂ := by
  change x₁.1 + x₂.2 = x₂.1 + x₁.2 at hx
  change x₁.2 + x₂.1 = x₂.2 + x₁.1
  rw [PosReal.add_comm x₁.2 x₂.1, PosReal.add_comm x₂.2 x₁.1, hx]

theorem mulRaw_compat_left {x₁ x₂ : RRaw} (y : RRaw) (hx : x₁ ≈ x₂) :
    mulRaw x₁ y ≈ mulRaw x₂ y := by
  change x₁.1 + x₂.2 = x₂.1 + x₁.2 at hx
  change (x₁.1 * y.1 + x₁.2 * y.2) + (x₂.1 * y.2 + x₂.2 * y.1) =
         (x₂.1 * y.1 + x₂.2 * y.2) + (x₁.1 * y.2 + x₁.2 * y.1)
  calc (x₁.1 * y.1 + x₁.2 * y.2) + (x₂.1 * y.2 + x₂.2 * y.1)
      = (x₁.1 + x₂.2) * y.1 + (x₂.1 + x₁.2) * y.2 := by
        rw [PosReal.right_distrib, PosReal.right_distrib]
        simp only [PosReal.add_assoc, PosReal.add_left_comm, PosReal.add_comm]
    _ = (x₂.1 + x₁.2) * y.1 + (x₁.1 + x₂.2) * y.2 := by rw [hx]
    _ = (x₂.1 * y.1 + x₂.2 * y.2) + (x₁.1 * y.2 + x₁.2 * y.1) := by
        rw [PosReal.right_distrib, PosReal.right_distrib]
        simp only [PosReal.add_assoc, PosReal.add_left_comm, PosReal.add_comm]

theorem mulRaw_comm (x y : RRaw) : mulRaw x y ≈ mulRaw y x := by
  change (x.1 * y.1 + x.2 * y.2) + (y.1 * x.2 + y.2 * x.1) =
         (y.1 * x.1 + y.2 * x.2) + (x.1 * y.2 + x.2 * y.1)
  simp only [PosReal.mul_comm, PosReal.add_assoc, PosReal.add_left_comm, PosReal.add_comm]

theorem mulRaw_compat {x₁ x₂ y₁ y₂ : RRaw} (hx : x₁ ≈ x₂) (hy : y₁ ≈ y₂) :
    mulRaw x₁ y₁ ≈ mulRaw x₂ y₂ :=
  RRaw.equiv_trans (mulRaw_compat_left y₁ hx)
    (RRaw.equiv_trans (mulRaw_comm x₂ y₁)
      (RRaw.equiv_trans (mulRaw_compat_left x₂ hy) (mulRaw_comm y₂ x₂)))

theorem ltRaw_compat {x₁ x₂ y₁ y₂ : RRaw} (hx : x₁ ≈ x₂) (hy : y₁ ≈ y₂) :
    ltRaw x₁ y₁ = ltRaw x₂ y₂ := by
  change x₁.1 + x₂.2 = x₂.1 + x₁.2 at hx
  change y₁.1 + y₂.2 = y₂.1 + y₁.2 at hy
  have hdir : ∀ (a₁ a₂ b₁ b₂ : RRaw), a₁.1 + a₂.2 = a₂.1 + a₁.2 →
      b₁.1 + b₂.2 = b₂.1 + b₁.2 → ltRaw a₁ b₁ → ltRaw a₂ b₂ := by
    intro a₁ a₂ b₁ b₂ ha hb h
    unfold ltRaw at h ⊢
    have h1 := PosReal.add_lt_add_left (a₂.2 + b₂.2) h
    have hl : (a₂.2 + b₂.2) + (a₁.1 + b₁.2) = (a₁.2 + b₁.2) + (a₂.1 + b₂.2) := by
      calc (a₂.2 + b₂.2) + (a₁.1 + b₁.2)
          = (a₁.1 + a₂.2) + (b₁.2 + b₂.2) := by simp only [PosReal.add_assoc, PosReal.add_left_comm, PosReal.add_comm]
        _ = (a₂.1 + a₁.2) + (b₁.2 + b₂.2) := by rw [ha]
        _ = (a₁.2 + b₁.2) + (a₂.1 + b₂.2) := by simp only [PosReal.add_assoc, PosReal.add_left_comm, PosReal.add_comm]
    have hr : (a₂.2 + b₂.2) + (b₁.1 + a₁.2) = (a₁.2 + b₁.2) + (b₂.1 + a₂.2) := by
      calc (a₂.2 + b₂.2) + (b₁.1 + a₁.2)
          = (b₁.1 + b₂.2) + (a₁.2 + a₂.2) := by simp only [PosReal.add_assoc, PosReal.add_left_comm, PosReal.add_comm]
        _ = (b₂.1 + b₁.2) + (a₁.2 + a₂.2) := by rw [hb]
        _ = (a₁.2 + b₁.2) + (b₂.1 + a₂.2) := by simp only [PosReal.add_assoc, PosReal.add_left_comm, PosReal.add_comm]
    rw [hl, hr] at h1
    rcases PosReal.lt_trichotomy (a₂.1 + b₂.2) (b₂.1 + a₂.2) with hlt | heq | hgt
    · exact hlt
    · rw [heq] at h1; exact False.elim (PosReal.lt_irrefl _ h1)
    · exfalso; exact PosReal.lt_irrefl _ (PosReal.lt_trans h1 (PosReal.add_lt_add_left _ hgt))
  exact propext ⟨hdir x₁ x₂ y₁ y₂ hx hy, hdir x₂ x₁ y₂ y₁ hx.symm hy.symm⟩

def add : R → R → R :=
  Quotient.lift₂ (fun x y => Quotient.mk RSetoid (addRaw x y))
    (fun _ _ _ _ hx hy => Quotient.sound (addRaw_compat hx hy))

def neg : R → R :=
  Quotient.lift (fun x => Quotient.mk RSetoid (negRaw x))
    (fun _ _ hx => Quotient.sound (negRaw_compat hx))

def mul : R → R → R :=
  Quotient.lift₂ (fun x y => Quotient.mk RSetoid (mulRaw x y))
    (fun _ _ _ _ hx hy => Quotient.sound (mulRaw_compat hx hy))

def lt : R → R → Prop :=
  Quotient.lift₂ ltRaw (fun _ _ _ _ hx hy => ltRaw_compat hx hy)

def le (x y : R) : Prop := lt x y ∨ x = y

instance : Add R := ⟨add⟩
instance : Neg R := ⟨neg⟩
instance : Mul R := ⟨mul⟩
instance : LT R := ⟨lt⟩
instance : LE R := ⟨le⟩

def sub (x y : R) : R := x + (-y)
instance : Sub R := ⟨sub⟩

theorem add_comm (x y : R) : x + y = y + x := by
  induction x using Quotient.ind with | _ x =>
  induction y using Quotient.ind with | _ y =>
  apply Quotient.sound; change (x.1 + y.1) + (y.2 + x.2) = (y.1 + x.1) + (x.2 + y.2)
  simp only [PosReal.add_left_comm, PosReal.add_comm]

theorem add_assoc (x y z : R) : (x + y) + z = x + (y + z) := by
  induction x using Quotient.ind with | _ x =>
  induction y using Quotient.ind with | _ y =>
  induction z using Quotient.ind with | _ z =>
  apply Quotient.sound; change (x.1 + y.1 + z.1) + (x.2 + (y.2 + z.2)) = (x.1 + (y.1 + z.1)) + (x.2 + y.2 + z.2)
  simp only [PosReal.add_assoc]

theorem add_left_comm (x y z : R) : x + (y + z) = y + (x + z) := by
  rw [← add_assoc, add_comm x y, add_assoc]

theorem add_zero (x : R) : x + 0 = x := by
  induction x using Quotient.ind with | _ x =>
  apply Quotient.sound; change (x.1 + 1) + x.2 = x.1 + (x.2 + 1)
  simp only [PosReal.add_left_comm, PosReal.add_comm]

theorem zero_add (x : R) : 0 + x = x := by rw [add_comm, add_zero]

theorem add_neg (x : R) : x + (-x) = 0 := by
  induction x using Quotient.ind with | _ x =>
  apply Quotient.sound; change (x.1 + x.2) + 1 = 1 + (x.2 + x.1)
  simp only [PosReal.add_left_comm, PosReal.add_comm]

theorem neg_add (x : R) : -x + x = 0 := by rw [add_comm, add_neg]
theorem sub_self (x : R) : x - x = 0 := add_neg x
theorem sub_eq_add_neg (x y : R) : x - y = x + -y := rfl

theorem neg_neg (x : R) : -(-x) = x := by
  induction x using Quotient.ind with | _ x => rfl

theorem neg_zero : -(0 : R) = 0 := rfl

theorem neg_add_distrib (x y : R) : -(x + y) = -x + -y := by
  induction x using Quotient.ind with | _ x =>
  induction y using Quotient.ind with | _ y => rfl

theorem mul_comm (x y : R) : x * y = y * x := by
  induction x using Quotient.ind with | _ x =>
  induction y using Quotient.ind with | _ y =>
  exact Quotient.sound (mulRaw_comm x y)

theorem mul_assoc (x y z : R) : (x * y) * z = x * (y * z) := by
  induction x using Quotient.ind with | _ x =>
  induction y using Quotient.ind with | _ y =>
  induction z using Quotient.ind with | _ z =>
  apply Quotient.sound
  change ((x.1 * y.1 + x.2 * y.2) * z.1 + (x.1 * y.2 + x.2 * y.1) * z.2) +
           (x.1 * (y.1 * z.2 + y.2 * z.1) + x.2 * (y.1 * z.1 + y.2 * z.2)) =
         (x.1 * (y.1 * z.1 + y.2 * z.2) + x.2 * (y.1 * z.2 + y.2 * z.1)) +
           ((x.1 * y.1 + x.2 * y.2) * z.2 + (x.1 * y.2 + x.2 * y.1) * z.1)
  simp only [PosReal.left_distrib, PosReal.right_distrib, PosReal.mul_assoc,
             PosReal.add_assoc, PosReal.add_left_comm, PosReal.add_comm]

theorem mul_left_comm (x y z : R) : x * (y * z) = y * (x * z) := by
  rw [← mul_assoc, mul_comm x y, mul_assoc]

theorem mul_one (x : R) : x * 1 = x := by
  induction x using Quotient.ind with | _ x =>
  apply Quotient.sound
  change (x.1 * (1 + 1) + x.2 * 1) + x.2 = x.1 + (x.1 * 1 + x.2 * (1 + 1))
  simp only [PosReal.left_distrib, PosReal.mul_one, PosReal.add_assoc, PosReal.add_left_comm, PosReal.add_comm]

theorem one_mul (x : R) : 1 * x = x := by rw [mul_comm, mul_one]

theorem mul_zero (x : R) : x * 0 = 0 := by
  induction x using Quotient.ind with | _ x =>
  apply Quotient.sound
  change (x.1 * 1 + x.2 * 1) + 1 = 1 + (x.1 * 1 + x.2 * 1)
  simp only [PosReal.add_comm]

theorem zero_mul (x : R) : 0 * x = 0 := by rw [mul_comm, mul_zero]

theorem left_distrib (x y z : R) : x * (y + z) = x * y + x * z := by
  induction x using Quotient.ind with | _ x =>
  induction y using Quotient.ind with | _ y =>
  induction z using Quotient.ind with | _ z =>
  apply Quotient.sound
  change (x.1 * (y.1 + z.1) + x.2 * (y.2 + z.2)) + ((x.1 * y.2 + x.2 * y.1) + (x.1 * z.2 + x.2 * z.1)) =
         ((x.1 * y.1 + x.2 * y.2) + (x.1 * z.1 + x.2 * z.2)) + (x.1 * (y.2 + z.2) + x.2 * (y.1 + z.1))
  simp only [PosReal.left_distrib, PosReal.add_assoc, PosReal.add_left_comm, PosReal.add_comm]

theorem right_distrib (x y z : R) : (x + y) * z = x * z + y * z := by
  rw [mul_comm, left_distrib, mul_comm z x, mul_comm z y]

theorem neg_mul (x y : R) : (-x) * y = -(x * y) := by
  have h : x * y + (-x) * y = 0 := by rw [← right_distrib, add_neg, zero_mul]
  calc (-x) * y = -(x * y) + (x * y + (-x) * y) := by rw [← add_assoc, neg_add, zero_add]
    _ = -(x * y) + 0 := by rw [h]
    _ = -(x * y) := add_zero _

theorem mul_neg (x y : R) : x * (-y) = -(x * y) := by rw [mul_comm, neg_mul, mul_comm]

theorem neg_mul_neg (x y : R) : (-x) * (-y) = x * y := by rw [neg_mul, mul_neg, neg_neg]

-- Order properties of R
theorem lt_irrefl (x : R) : ¬ (x < x) := by
  induction x using Quotient.ind with | _ x => exact PosReal.lt_irrefl _

theorem lt_trans {x y z : R} (h1 : x < y) (h2 : y < z) : x < z := by
  induction x using Quotient.ind with | _ x =>
  induction y using Quotient.ind with | _ y =>
  induction z using Quotient.ind with | _ z =>
  change x.1 + y.2 < y.1 + x.2 at h1
  change y.1 + z.2 < z.1 + y.2 at h2
  change x.1 + z.2 < z.1 + x.2
  have ha := PosReal.add_lt_add_left (y.1 + z.2) h1
  have hb := PosReal.add_lt_add_left (y.1 + x.2) h2
  have hc : (y.1 + x.2) + (y.1 + z.2) = (y.1 + z.2) + (y.1 + x.2) := PosReal.add_comm _ _
  rw [hc] at hb
  have htot := PosReal.lt_trans ha hb
  have hl : (y.1 + z.2) + (x.1 + y.2) = (y.1 + y.2) + (x.1 + z.2) := by
    simp only [PosReal.add_left_comm, PosReal.add_comm]
  have hr : (y.1 + x.2) + (z.1 + y.2) = (y.1 + y.2) + (z.1 + x.2) := by
    simp only [PosReal.add_left_comm, PosReal.add_comm]
  rw [hl, hr] at htot
  rcases PosReal.lt_trichotomy (x.1 + z.2) (z.1 + x.2) with hlt | heq | hgt
  · exact hlt
  · rw [heq] at htot; exact False.elim (PosReal.lt_irrefl _ htot)
  · exfalso; exact PosReal.lt_irrefl _ (PosReal.lt_trans htot (PosReal.add_lt_add_left _ hgt))

theorem lt_trichotomy (x y : R) : x < y ∨ x = y ∨ y < x := by
  induction x using Quotient.ind with | _ x =>
  induction y using Quotient.ind with | _ y =>
  rcases PosReal.lt_trichotomy (x.1 + y.2) (y.1 + x.2) with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl (Quotient.sound h))
  · exact Or.inr (Or.inr h)

theorem lt_asymm {x y : R} (h : x < y) : ¬ (y < x) := fun h' => lt_irrefl x (lt_trans h h')
theorem le_refl (x : R) : x ≤ x := Or.inr rfl
theorem le_of_lt {x y : R} (h : x < y) : x ≤ y := Or.inl h

theorem le_trans {x y z : R} (h1 : x ≤ y) (h2 : y ≤ z) : x ≤ z := by
  rcases h1 with h1 | rfl
  · rcases h2 with h2 | rfl
    · exact Or.inl (lt_trans h1 h2)
    · exact Or.inl h1
  · exact h2

theorem le_antisymm {x y : R} (h1 : x ≤ y) (h2 : y ≤ x) : x = y := by
  rcases h1 with h1 | rfl
  · rcases h2 with h2 | rfl
    · exact False.elim (lt_asymm h1 h2)
    · rfl
  · rfl

theorem lt_of_le_of_lt {x y z : R} (h1 : x ≤ y) (h2 : y < z) : x < z := by
  rcases h1 with h1 | rfl
  · exact lt_trans h1 h2
  · exact h2

theorem lt_of_lt_of_le {x y z : R} (h1 : x < y) (h2 : y ≤ z) : x < z := by
  rcases h2 with h2 | rfl
  · exact lt_trans h1 h2
  · exact h1

theorem not_lt_of_le {x y : R} (h : x ≤ y) : ¬ (y < x) := by
  rcases h with h | rfl
  · exact lt_asymm h
  · exact lt_irrefl x

theorem le_of_not_lt {x y : R} (h : ¬ (y < x)) : x ≤ y := by
  rcases lt_trichotomy x y with h1 | h1 | h1
  · exact Or.inl h1
  · exact Or.inr h1
  · exact False.elim (h h1)

theorem le_total (x y : R) : x ≤ y ∨ y ≤ x := by
  rcases lt_trichotomy x y with h | rfl | h
  · exact Or.inl (le_of_lt h)
  · exact Or.inl (le_refl x)
  · exact Or.inr (le_of_lt h)

theorem add_lt_add_left {x y : R} (z : R) (h : x < y) : z + x < z + y := by
  induction x using Quotient.ind with | _ x =>
  induction y using Quotient.ind with | _ y =>
  induction z using Quotient.ind with | _ z =>
  change x.1 + y.2 < y.1 + x.2 at h
  change (z.1 + x.1) + (z.2 + y.2) < (z.1 + y.1) + (z.2 + x.2)
  have h1 := PosReal.add_lt_add_left (z.1 + z.2) h
  have hl : (z.1 + z.2) + (x.1 + y.2) = (z.1 + x.1) + (z.2 + y.2) := by
    simp only [PosReal.add_left_comm, PosReal.add_comm]
  have hr : (z.1 + z.2) + (y.1 + x.2) = (z.1 + y.1) + (z.2 + x.2) := by
    simp only [PosReal.add_left_comm, PosReal.add_comm]
  rwa [hl, hr] at h1

theorem add_le_add_left {x y : R} (z : R) (h : x ≤ y) : z + x ≤ z + y := by
  rcases h with h | rfl
  · exact le_of_lt (add_lt_add_left z h)
  · exact le_refl _

theorem add_le_add {a b c d : R} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  le_trans (add_le_add_left a h2) (by rw [add_comm a d, add_comm b d]; exact add_le_add_left d h1)

theorem add_lt_add {a b c d : R} (h1 : a < b) (h2 : c < d) : a + c < b + d :=
  lt_trans (add_lt_add_left a h2) (by rw [add_comm a d, add_comm b d]; exact add_lt_add_left d h1)

theorem neg_lt_neg {x y : R} (h : x < y) : -y < -x := by
  have h1 := add_lt_add_left (-x + -y) h
  have hl : (-x + -y) + x = -y := by rw [add_comm (-x), add_assoc, neg_add, add_zero]
  have hr : (-x + -y) + y = -x := by rw [add_assoc, neg_add, add_zero]
  rwa [hl, hr] at h1

theorem neg_le_neg {x y : R} (h : x ≤ y) : -y ≤ -x := by
  rcases h with h | rfl
  · exact le_of_lt (neg_lt_neg h)
  · exact le_refl _

-- Embedding PosReal ↪ R
theorem ofPosReal_pos (p : PosReal) : (0 : R) < ofPosReal p := by
  show (1 : PosReal) + 1 < (p + 1) + 1
  rw [PosReal.add_comm (p + 1) 1]
  exact PosReal.add_lt_add_left 1 (by rw [PosReal.add_comm p 1]; exact PosReal.lt_add_right 1 p)

theorem zero_lt_one : (0 : R) < 1 := ofPosReal_pos 1

theorem ofPosReal_add (p q : PosReal) : ofPosReal (p + q) = ofPosReal p + ofPosReal q := by
  apply Quotient.sound
  change ((p + q) + 1) + (1 + 1) = ((p + 1) + (q + 1)) + 1
  simp only [PosReal.add_assoc, PosReal.add_left_comm, PosReal.add_comm]

theorem ofPosReal_mul (p q : PosReal) : ofPosReal (p * q) = ofPosReal p * ofPosReal q := by
  apply Quotient.sound
  change (p * q + 1) + ((p + 1) * 1 + 1 * (q + 1)) = ((p + 1) * (q + 1) + 1 * 1) + 1
  simp only [PosReal.left_distrib, PosReal.right_distrib, PosReal.mul_one, PosReal.one_mul,
             PosReal.add_assoc, PosReal.add_left_comm, PosReal.add_comm]

theorem ofPosReal_lt_iff (p q : PosReal) : ofPosReal p < ofPosReal q ↔ p < q := by
  constructor
  · intro h
    change (p + 1) + 1 < (q + 1) + 1 at h
    rcases PosReal.lt_trichotomy p q with hlt | rfl | hgt
    · exact hlt
    · exact False.elim (PosReal.lt_irrefl _ h)
    · exfalso
      have h1 : (q + 1) + 1 < (p + 1) + 1 := by
        rw [PosReal.add_comm (q + 1), PosReal.add_comm (p + 1)]
        apply PosReal.add_lt_add_left 1
        rw [PosReal.add_comm q 1, PosReal.add_comm p 1]
        exact PosReal.add_lt_add_left 1 hgt
      exact PosReal.lt_irrefl _ (PosReal.lt_trans h h1)
  · intro h
    change (p + 1) + 1 < (q + 1) + 1
    rw [PosReal.add_comm (p + 1), PosReal.add_comm (q + 1)]
    apply PosReal.add_lt_add_left 1
    rw [PosReal.add_comm p 1, PosReal.add_comm q 1]
    exact PosReal.add_lt_add_left 1 h

theorem ofPosReal_inj {p q : PosReal} (h : ofPosReal p = ofPosReal q) : p = q := by
  rcases PosReal.lt_trichotomy p q with hlt | heq | hgt
  · exact False.elim (lt_irrefl _ (h ▸ (ofPosReal_lt_iff p q).mpr hlt))
  · exact heq
  · exact False.elim (lt_irrefl _ (h ▸ (ofPosReal_lt_iff q p).mpr hgt))

theorem ofPosReal_le_iff (p q : PosReal) : ofPosReal p ≤ ofPosReal q ↔ p ≤ q := by
  constructor
  · rintro (hlt | heq)
    · exact PosReal.le_of_lt ((ofPosReal_lt_iff p q).mp hlt)
    · rw [ofPosReal_inj heq]; exact PosReal.le_refl q
  · intro h
    rcases PosReal.lt_trichotomy p q with hlt | rfl | hgt
    · exact le_of_lt ((ofPosReal_lt_iff p q).mpr hlt)
    · exact le_refl _
    · exact False.elim (PosReal.not_lt_of_le h hgt)

theorem pos_iff_exists_ofPosReal (x : R) : 0 < x ↔ ∃ p : PosReal, x = ofPosReal p := by
  constructor
  · induction x using Quotient.ind with | _ x =>
    intro h
    change 1 + x.2 < x.1 + 1 at h
    have h2 : x.2 < x.1 := by
      rcases PosReal.lt_trichotomy x.2 x.1 with hlt | heq | hgt
      · exact hlt
      · rw [heq, PosReal.add_comm 1 x.1] at h; exact False.elim (PosReal.lt_irrefl _ h)
      · exfalso
        have h' := PosReal.add_lt_add_left 1 hgt
        rw [PosReal.add_comm 1 x.1] at h'
        exact PosReal.lt_irrefl _ (PosReal.lt_trans h h')
    rcases PosReal.sub_exists h2 with ⟨p, hp⟩ -- x.2 + p = x.1
    refine ⟨p, Quotient.sound ?_⟩
    change x.1 + 1 = (p + 1) + x.2
    rw [← hp]
    simp only [PosReal.add_assoc, PosReal.add_left_comm, PosReal.add_comm]
  · rintro ⟨p, rfl⟩; exact ofPosReal_pos p

theorem mul_pos {x y : R} (hx : 0 < x) (hy : 0 < y) : 0 < x * y := by
  rcases (pos_iff_exists_ofPosReal x).mp hx with ⟨px, rfl⟩
  rcases (pos_iff_exists_ofPosReal y).mp hy with ⟨py, rfl⟩
  rw [← ofPosReal_mul]
  exact ofPosReal_pos (px * py)

theorem mul_lt_mul_of_pos_left {x y z : R} (hz : 0 < z) (h : x < y) : z * x < z * y := by
  have hyx : 0 < y - x := by
    have h1 := add_lt_add_left (-x) h
    rwa [neg_add, add_comm (-x) y] at h1
  have hprod : 0 < z * (y - x) := mul_pos hz hyx
  have heq : z * (y - x) = z * y - z * x := by rw [sub_eq_add_neg, left_distrib, mul_neg]; rfl
  rw [heq] at hprod
  have h2 := add_lt_add_left (z * x) hprod
  rw [add_zero, add_comm (z * x), sub_eq_add_neg, add_assoc, neg_add, add_zero] at h2
  exact h2

theorem mul_le_mul_of_nonneg_left {x y z : R} (hz : 0 ≤ z) (h : x ≤ y) : z * x ≤ z * y := by
  rcases hz with hz | rfl
  · rcases h with h | rfl
    · exact le_of_lt (mul_lt_mul_of_pos_left hz h)
    · exact le_refl _
  · rw [zero_mul, zero_mul]; exact le_refl 0

theorem mul_le_mul_of_nonneg_right {x y z : R} (hz : 0 ≤ z) (h : x ≤ y) : x * z ≤ y * z := by
  rw [mul_comm x z, mul_comm y z]; exact mul_le_mul_of_nonneg_left hz h

theorem mul_nonneg {x y : R} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ x * y := by
  simpa [mul_zero] using mul_le_mul_of_nonneg_left hx hy

-- Multiplicative inverse on R
noncomputable def inv (x : R) : R :=
  @dite _ (0 < x) (Classical.propDecidable _)
    (fun h => ofPosReal (PosReal.inv (Classical.choose ((pos_iff_exists_ofPosReal x).mp h))))
    (fun _ => @dite _ (0 < -x) (Classical.propDecidable _)
      (fun h => -(ofPosReal (PosReal.inv (Classical.choose ((pos_iff_exists_ofPosReal (-x)).mp h)))))
      (fun _ => 0))

theorem mul_inv_cancel {x : R} (hx : x ≠ 0) : x * inv x = 1 := by
  rcases lt_trichotomy 0 x with hpos | heq | hneg
  · unfold inv
    rw [dite_eq_left hpos]
    have hch := Classical.choose_spec ((pos_iff_exists_ofPosReal x).mp hpos)
    calc x * ofPosReal (PosReal.inv (Classical.choose ((pos_iff_exists_ofPosReal x).mp hpos)))
        = ofPosReal (Classical.choose ((pos_iff_exists_ofPosReal x).mp hpos)) *
          ofPosReal (PosReal.inv (Classical.choose ((pos_iff_exists_ofPosReal x).mp hpos))) := by rw [← hch]
      _ = ofPosReal (_ * PosReal.inv _) := (ofPosReal_mul _ _).symm
      _ = 1 := by rw [PosReal.mul_inv]; rfl
  · exact False.elim (hx heq.symm)
  · have hnpos : 0 < -x := by
      have h := neg_lt_neg hneg; rwa [neg_zero] at h
    have hnot : ¬ (0 < x) := lt_asymm hneg
    unfold inv
    rw [dite_eq_right hnot, dite_eq_left hnpos]
    have hch := Classical.choose_spec ((pos_iff_exists_ofPosReal (-x)).mp hnpos)
    have hx' : x = -(ofPosReal (Classical.choose ((pos_iff_exists_ofPosReal (-x)).mp hnpos))) := by
      rw [← hch, neg_neg]
    calc x * -(ofPosReal (PosReal.inv _))
        = (-(ofPosReal _)) * (-(ofPosReal (PosReal.inv _))) := by rw [← hx']
      _ = ofPosReal _ * ofPosReal (PosReal.inv _) := neg_mul_neg _ _
      _ = ofPosReal (_ * PosReal.inv _) := (ofPosReal_mul _ _).symm
      _ = 1 := by rw [PosReal.mul_inv]; rfl

theorem inv_mul_cancel {x : R} (hx : x ≠ 0) : inv x * x = 1 := by
  rw [mul_comm]; exact mul_inv_cancel hx

theorem inv_pos {x : R} (hx : 0 < x) : 0 < inv x := by
  unfold inv; rw [dite_eq_left hx]; exact ofPosReal_pos _

theorem inv_ofPosReal (p : PosReal) : inv (ofPosReal p) = ofPosReal (PosReal.inv p) := by
  have hpos := ofPosReal_pos p
  unfold inv; rw [dite_eq_left hpos]
  have hch := ofPosReal_inj (Classical.choose_spec ((pos_iff_exists_ofPosReal (ofPosReal p)).mp hpos))
  exact congrArg (fun u => ofPosReal (PosReal.inv u)) hch.symm

noncomputable def div (x y : R) : R := x * inv y
noncomputable instance : Div R := ⟨div⟩

-- Absolute value on R
noncomputable def abs (x : R) : R := @ite _ (0 ≤ x) (Classical.propDecidable _) x (-x)

theorem abs_nonneg (x : R) : 0 ≤ abs x := by
  unfold abs; split
  · assumption
  · rename_i hnot
    have hlt : x < 0 := by
      rcases lt_trichotomy x 0 with h | rfl | h
      · exact h
      · exact False.elim (hnot (le_refl 0))
      · exact False.elim (hnot (le_of_lt h))
    have h := neg_lt_neg hlt; rw [neg_zero] at h; exact le_of_lt h

theorem abs_of_nonneg {x : R} (hx : 0 ≤ x) : abs x = x := by
  unfold abs; exact ite_eq_left hx

theorem abs_of_neg {x : R} (hx : x < 0) : abs x = -x := by
  unfold abs; exact ite_eq_right (fun h => not_lt_of_le h hx)

theorem abs_zero : abs 0 = 0 := abs_of_nonneg (le_refl 0)

theorem abs_neg (x : R) : abs (-x) = abs x := by
  rcases lt_trichotomy 0 x with h | rfl | h
  · rw [abs_of_nonneg (le_of_lt h)]
    have hn : -x < 0 := by have := neg_lt_neg h; rwa [neg_zero] at this
    rw [abs_of_neg hn, neg_neg]
  · rw [neg_zero]
  · rw [abs_of_neg h]
    have hp : 0 < -x := by have := neg_lt_neg h; rwa [neg_zero] at this
    rw [abs_of_nonneg (le_of_lt hp)]

theorem le_abs (x : R) : x ≤ abs x := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h]; exact le_refl x
  · exact le_trans h (abs_nonneg x)

theorem neg_le_abs (x : R) : -x ≤ abs x := by
  rw [← abs_neg x]; exact le_abs (-x)

theorem abs_le_iff {x y : R} : abs x ≤ y ↔ -y ≤ x ∧ x ≤ y := by
  constructor
  · intro h
    refine ⟨?_, le_trans (le_abs x) h⟩
    have h1 := neg_le_neg (le_trans (neg_le_abs x) h)
    rwa [neg_neg] at h1
  · rintro ⟨h1, h2⟩
    rcases le_total 0 x with hx | hx
    · rwa [abs_of_nonneg hx]
    · rcases hx with hlt | rfl
      · rw [abs_of_neg hlt]
        have h1' := neg_le_neg h1; rwa [neg_neg] at h1'
      · rw [abs_zero]; exact h2

theorem abs_add (x y : R) : abs (x + y) ≤ abs x + abs y := by
  rw [abs_le_iff]
  refine ⟨?_, add_le_add (le_abs x) (le_abs y)⟩
  rw [neg_add_distrib]
  have hx := neg_le_neg (neg_le_abs x); rw [neg_neg] at hx
  have hy := neg_le_neg (neg_le_abs y); rw [neg_neg] at hy
  exact add_le_add hx hy

theorem abs_mul (x y : R) : abs (x * y) = abs x * abs y := by
  rcases lt_trichotomy 0 x with hx | rfl | hx
  · rcases lt_trichotomy 0 y with hy | rfl | hy
    · rw [abs_of_nonneg (le_of_lt hx), abs_of_nonneg (le_of_lt hy),
          abs_of_nonneg (le_of_lt (mul_pos hx hy))]
    · rw [mul_zero, abs_zero, mul_zero]
    · have hny : 0 < -y := by have := neg_lt_neg hy; rwa [neg_zero] at this
      have hxy : x * y < 0 := by
        have h := mul_pos hx hny; rw [mul_neg] at h
        have h' := neg_lt_neg h; rwa [neg_neg, neg_zero] at h'
      rw [abs_of_nonneg (le_of_lt hx), abs_of_neg hy, abs_of_neg hxy, mul_neg]
  · rw [zero_mul, abs_zero, zero_mul]
  · have hnx : 0 < -x := by have := neg_lt_neg hx; rwa [neg_zero] at this
    rcases lt_trichotomy 0 y with hy | rfl | hy
    · have hxy : x * y < 0 := by
        have h := mul_pos hnx hy; rw [neg_mul] at h
        have h' := neg_lt_neg h; rwa [neg_neg, neg_zero] at h'
      rw [abs_of_neg hx, abs_of_nonneg (le_of_lt hy), abs_of_neg hxy, neg_mul]
    · rw [mul_zero, abs_zero, mul_zero]
    · have hny : 0 < -y := by have := neg_lt_neg hy; rwa [neg_zero] at this
      have hxy : 0 < x * y := by
        have h := mul_pos hnx hny; rwa [neg_mul_neg] at h
      rw [abs_of_neg hx, abs_of_neg hy, abs_of_nonneg (le_of_lt hxy), neg_mul_neg]

theorem abs_eq_zero_iff {x : R} : abs x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have hle : abs x ≤ 0 := by rw [h]; exact le_refl 0
    rcases abs_le_iff.mp hle with ⟨h1, h2⟩
    rw [neg_zero] at h1
    exact le_antisymm h2 h1
  · rintro rfl; exact abs_zero

-- Natural number embedding into R
def ofNat : Nat → R
  | 0 => 0
  | n + 1 => ofNat n + 1

theorem ofNat_add (m n : Nat) : ofNat (m + n) = ofNat m + ofNat n := by
  induction n with
  | zero => simp [ofNat, add_zero]
  | succ k ih => rw [Nat.add_succ, ofNat, ih, ofNat, add_assoc]

theorem ofNat_pos {n : Nat} (hn : 0 < n) : (0 : R) < ofNat n := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => rw [ofNat, ofNat, zero_add]; exact zero_lt_one
    | succ j =>
      rw [ofNat]
      have h := add_lt_add (ih (by omega)) zero_lt_one
      rwa [add_zero] at h

theorem ofNat_nonneg (n : Nat) : (0 : R) ≤ ofNat n := by
  cases n with
  | zero => exact le_refl 0
  | succ k => exact le_of_lt (ofNat_pos (by omega))

theorem archimedean (x : R) : ∃ n : Nat, x < ofNat n := by
  rcases lt_trichotomy 0 x with hx | rfl | hx
  · rcases (pos_iff_exists_ofPosReal x).mp hx with ⟨px, rfl⟩
    rcases px.bounded with ⟨b, hb⟩
    rcases QPos.archimedean 1 b with ⟨n, hn, hbn⟩
    rw [QPos.mul_one] at hbn
    refine ⟨n, ?_⟩
    have hof : ofNat n = ofPosReal (PosReal.ofQPos (QPos.ofNat n hn)) := by
      clear hx hb hbn px b
      induction n with
      | zero => omega
      | succ k ih =>
        cases k with
        | zero =>
          rw [ofNat, ofNat, zero_add]; rfl
        | succ j =>
          rw [ofNat, ih (by omega)]
          change ofPosReal (PosReal.ofQPos (QPos.ofNat (j + 1) (by omega))) + ofPosReal 1 = _
          rw [← ofPosReal_add]
          have h1 : QPos.ofNat (j + 2) hn = QPos.ofNat (j + 1) (by omega) + 1 :=
            QPos.ofNat_add (j + 1) 1 (by omega) (by omega)
          rw [h1, PosReal.ofQPos_add]; rfl
    rw [hof, ofPosReal_lt_iff]
    exact ⟨b, hb, hbn⟩
  · exact ⟨1, by simpa [ofNat, zero_add] using zero_lt_one⟩
  · exact ⟨0, hx⟩

-- Completeness: sSup for nonempty bounded-above sets in R!
private theorem sSup_aux_hne (S : R → Prop) (hne : ∃ x, S x) :
    ∃ p : PosReal, ∃ x, S x ∧ x + (1 - Classical.choose hne) = ofPosReal p := by
  refine ⟨1, Classical.choose hne, Classical.choose_spec hne, ?_⟩
  show Classical.choose hne + (1 - Classical.choose hne) = 1
  rw [sub_eq_add_neg, add_comm 1 (-Classical.choose hne), ← add_assoc, add_neg, zero_add]

private theorem sSup_aux_hbdd (S : R → Prop) (hne : ∃ x, S x) (hbdd : ∃ M, ∀ x, S x → x ≤ M) :
    ∃ P : PosReal, ∀ p, (∃ x, S x ∧ x + (1 - Classical.choose hne) = ofPosReal p) → p ≤ P := by
  let x0 := Classical.choose hne
  let shift := 1 - x0
  rcases hbdd with ⟨M, hM⟩
  have hpos : 0 < M + shift + 1 := by
    have hx0M : x0 ≤ M := hM x0 (Classical.choose_spec hne)
    have h1 : x0 + shift ≤ M + shift := by
      rw [add_comm x0, add_comm M]; exact add_le_add_left shift hx0M
    have h2 : x0 + shift = 1 := by
      show x0 + (1 - x0) = 1
      rw [sub_eq_add_neg, add_comm 1 (-x0), ← add_assoc, add_neg, zero_add]
    rw [h2] at h1
    have h3 : (0 : R) < 1 + 1 := by
      have := add_lt_add zero_lt_one zero_lt_one; rwa [add_zero] at this
    exact lt_of_lt_of_le h3 (by rw [add_comm (M + shift), add_comm (1 : R) 1]; exact add_le_add_left 1 h1)
  rcases (pos_iff_exists_ofPosReal (M + shift + 1)).mp hpos with ⟨P, hP⟩
  refine ⟨P, fun p ⟨x, hx, hxp⟩ => ?_⟩
  rw [← ofPosReal_le_iff, ← hP, ← hxp]
  have h1 : x + shift ≤ M + shift := by
    rw [add_comm x, add_comm M]; exact add_le_add_left shift (hM x hx)
  have h2 : M + shift ≤ M + shift + 1 := by
    simpa [add_zero] using add_le_add_left (M + shift) (le_of_lt zero_lt_one)
  exact le_trans h1 h2

noncomputable def sSup (S : R → Prop) (hne : ∃ x, S x) (hbdd : ∃ M, ∀ x, S x → x ≤ M) : R :=
  ofPosReal (PosReal.sSup (fun p => ∃ x, S x ∧ x + (1 - Classical.choose hne) = ofPosReal p)
    (sSup_aux_hne S hne) (sSup_aux_hbdd S hne hbdd)) - (1 - Classical.choose hne)

theorem le_sSup {S : R → Prop} {hne hbdd} {x : R} (hx : S x) :
    x ≤ sSup S hne hbdd := by
  unfold sSup
  let x0 := Classical.choose hne
  let shift := 1 - x0
  let Spos : PosReal → Prop := fun p => ∃ y, S y ∧ y + shift = ofPosReal p
  have hne' := sSup_aux_hne S hne
  have hbdd' := sSup_aux_hbdd S hne hbdd
  rcases lt_trichotomy 0 (x + shift) with hpos | heq | hneg
  · rcases (pos_iff_exists_ofPosReal (x + shift)).mp hpos with ⟨p, hp⟩
    have hle : p ≤ PosReal.sSup Spos hne' hbdd' := PosReal.le_sSup (S := Spos) ⟨x, hx, hp⟩
    have hle' := (ofPosReal_le_iff _ _).mpr hle
    rw [← hp] at hle'
    have h2 := add_le_add_left (-shift) hle'
    rw [add_comm (-shift) (x + shift), add_assoc, add_neg, add_zero,
        add_comm (-shift) (ofPosReal _)] at h2
    exact h2
  · have h1 : (1 : PosReal) ≤ PosReal.sSup Spos hne' hbdd' :=
      PosReal.le_sSup (S := Spos) ⟨x0, Classical.choose_spec hne, by
        show x0 + (1 - x0) = 1
        rw [sub_eq_add_neg, add_comm 1 (-x0), ← add_assoc, add_neg, zero_add]⟩
    have h1' : (0 : R) ≤ ofPosReal (PosReal.sSup Spos hne' hbdd') :=
      le_trans (le_of_lt zero_lt_one) ((ofPosReal_le_iff 1 _).mpr h1)
    rw [heq] at h1'
    have h2 := add_le_add_left (-shift) h1'
    rw [add_comm (-shift) (x + shift), add_assoc, add_neg, add_zero,
        add_comm (-shift) (ofPosReal _)] at h2
    exact h2
  · have h1 : (1 : PosReal) ≤ PosReal.sSup Spos hne' hbdd' :=
      PosReal.le_sSup (S := Spos) ⟨x0, Classical.choose_spec hne, by
        show x0 + (1 - x0) = 1
        rw [sub_eq_add_neg, add_comm 1 (-x0), ← add_assoc, add_neg, zero_add]⟩
    have h1' : x + shift ≤ ofPosReal (PosReal.sSup Spos hne' hbdd') :=
      le_trans (le_of_lt (lt_trans hneg zero_lt_one)) ((ofPosReal_le_iff 1 _).mpr h1)
    have h2 := add_le_add_left (-shift) h1'
    rw [add_comm (-shift) (x + shift), add_assoc, add_neg, add_zero,
        add_comm (-shift) (ofPosReal _)] at h2
    exact h2

theorem sSup_le {S : R → Prop} {hne hbdd} {M : R} (hM : ∀ x, S x → x ≤ M) :
    sSup S hne hbdd ≤ M := by
  unfold sSup
  let x0 := Classical.choose hne
  let shift := 1 - x0
  let Spos : PosReal → Prop := fun p => ∃ y, S y ∧ y + shift = ofPosReal p
  have hne' := sSup_aux_hne S hne
  have hbdd' := sSup_aux_hbdd S hne hbdd
  have hMpos : 0 < M + shift := by
    have hx0M := hM x0 (Classical.choose_spec hne)
    have h1 : x0 + shift ≤ M + shift := by
      rw [add_comm x0, add_comm M]; exact add_le_add_left shift hx0M
    have h2 : x0 + shift = 1 := by
      show x0 + (1 - x0) = 1
      rw [sub_eq_add_neg, add_comm 1 (-x0), ← add_assoc, add_neg, zero_add]
    rw [h2] at h1
    exact lt_of_lt_of_le zero_lt_one h1
  rcases (pos_iff_exists_ofPosReal (M + shift)).mp hMpos with ⟨PM, hPM⟩
  have hle : PosReal.sSup Spos hne' hbdd' ≤ PM := PosReal.sSup_le (S := Spos) fun p ⟨x, hx, hxp⟩ => by
    rw [← ofPosReal_le_iff, ← hPM, ← hxp]
    rw [add_comm x, add_comm M]; exact add_le_add_left shift (hM x hx)
  have hle' := (ofPosReal_le_iff _ _).mpr hle
  rw [← hPM] at hle'
  have h2 := add_le_add_left (-shift) hle'
  rw [add_comm (-shift) (ofPosReal _), add_comm (-shift) (M + shift),
      add_assoc, add_neg, add_zero] at h2
  exact h2

-- Real power rpow on R (for nonneg base x ≥ 0 and positive exponent t > 0)
noncomputable def rpow (x t : R) : R :=
  @dite _ (0 < x) (Classical.propDecidable _)
    (fun hx => @dite _ (0 < t) (Classical.propDecidable _)
      (fun ht => ofPosReal (PosReal.rpow
        (Classical.choose ((pos_iff_exists_ofPosReal x).mp hx))
        (Classical.choose ((pos_iff_exists_ofPosReal t).mp ht))))
      (fun _ => 1))
    (fun _ => 0)

theorem rpow_ofPosReal (x t : PosReal) :
    rpow (ofPosReal x) (ofPosReal t) = ofPosReal (PosReal.rpow x t) := by
  unfold rpow
  rw [dite_eq_left (ofPosReal_pos x), dite_eq_left (ofPosReal_pos t)]
  have hx := ofPosReal_inj (Classical.choose_spec ((pos_iff_exists_ofPosReal (ofPosReal x)).mp (ofPosReal_pos x)))
  have ht := ofPosReal_inj (Classical.choose_spec ((pos_iff_exists_ofPosReal (ofPosReal t)).mp (ofPosReal_pos t)))
  rw [← hx, ← ht]

theorem rpow_zero_base (t : R) : rpow 0 t = 0 := by
  unfold rpow; exact dite_eq_right (lt_irrefl 0)

instance : Trans (· ≤ · : R → R → Prop) (· ≤ · : R → R → Prop) (· ≤ · : R → R → Prop) := ⟨R.le_trans⟩
instance : Trans (· < · : R → R → Prop) (· < · : R → R → Prop) (· < · : R → R → Prop) := ⟨R.lt_trans⟩
instance : Trans (· ≤ · : R → R → Prop) (· < · : R → R → Prop) (· < · : R → R → Prop) := ⟨R.lt_of_le_of_lt⟩
instance : Trans (· < · : R → R → Prop) (· ≤ · : R → R → Prop) (· < · : R → R → Prop) := ⟨R.lt_of_lt_of_le⟩

theorem rpow_nonneg {x t : R} (_ht : 0 < t) : 0 ≤ rpow x t := by
  unfold rpow
  split
  · exact R.le_of_lt (ofPosReal_pos _)
  · exact R.le_refl 0

theorem rpow_pos {x t : R} (hx : 0 < x) (ht : 0 < t) : 0 < rpow x t := by
  rcases (pos_iff_exists_ofPosReal x).mp hx with ⟨px, rfl⟩
  rcases (pos_iff_exists_ofPosReal t).mp ht with ⟨pt, rfl⟩
  rw [rpow_ofPosReal]; exact ofPosReal_pos _

theorem rpow_one_exp {x : R} (hx : 0 ≤ x) : rpow x 1 = x := by
  rcases hx with hx | rfl
  · rcases (pos_iff_exists_ofPosReal x).mp hx with ⟨px, rfl⟩
    change rpow (ofPosReal px) (ofPosReal 1) = ofPosReal px
    rw [rpow_ofPosReal, PosReal.rpow_one_exp]
  · exact rpow_zero_base 1

theorem rpow_one_base {t : R} (ht : 0 < t) : rpow 1 t = 1 := by
  rcases (pos_iff_exists_ofPosReal t).mp ht with ⟨pt, rfl⟩
  change rpow (ofPosReal 1) (ofPosReal pt) = ofPosReal 1
  rw [rpow_ofPosReal, PosReal.rpow_one_base]

theorem rpow_mul_base {x y t : R} (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 < t) :
    rpow (x * y) t = rpow x t * rpow y t := by
  rcases hx with hx | rfl
  · rcases hy with hy | rfl
    · rcases (pos_iff_exists_ofPosReal x).mp hx with ⟨px, rfl⟩
      rcases (pos_iff_exists_ofPosReal y).mp hy with ⟨py, rfl⟩
      rcases (pos_iff_exists_ofPosReal t).mp ht with ⟨pt, rfl⟩
      rw [← ofPosReal_mul, rpow_ofPosReal, rpow_ofPosReal, rpow_ofPosReal,
          PosReal.rpow_mul_base, ofPosReal_mul]
    · rw [mul_zero, rpow_zero_base, mul_zero]
  · rw [zero_mul, rpow_zero_base, zero_mul]

theorem rpow_mul_exp {x s t : R} (hx : 0 ≤ x) (hs : 0 < s) (ht : 0 < t) :
    rpow (rpow x s) t = rpow x (s * t) := by
  rcases hx with hx | rfl
  · rcases (pos_iff_exists_ofPosReal x).mp hx with ⟨px, rfl⟩
    rcases (pos_iff_exists_ofPosReal s).mp hs with ⟨ps, rfl⟩
    rcases (pos_iff_exists_ofPosReal t).mp ht with ⟨pt, rfl⟩
    rw [rpow_ofPosReal, rpow_ofPosReal, ← ofPosReal_mul, rpow_ofPosReal, PosReal.rpow_mul_exp]
  · rw [rpow_zero_base, rpow_zero_base, rpow_zero_base]

theorem rpow_add {x s t : R} (hx : 0 < x) (hs : 0 < s) (ht : 0 < t) :
    rpow x (s + t) = rpow x s * rpow x t := by
  rcases (pos_iff_exists_ofPosReal x).mp hx with ⟨px, rfl⟩
  rcases (pos_iff_exists_ofPosReal s).mp hs with ⟨ps, rfl⟩
  rcases (pos_iff_exists_ofPosReal t).mp ht with ⟨pt, rfl⟩
  rw [← ofPosReal_add, rpow_ofPosReal, rpow_ofPosReal, rpow_ofPosReal,
      PosReal.rpow_add, ofPosReal_mul]

theorem rpow_le_rpow_base {x y t : R} (hx : 0 ≤ x) (hxy : x ≤ y) (ht : 0 < t) :
    rpow x t ≤ rpow y t := by
  rcases hx with hx | rfl
  · have hy : 0 < y := lt_of_lt_of_le hx hxy
    rcases (pos_iff_exists_ofPosReal x).mp hx with ⟨px, rfl⟩
    rcases (pos_iff_exists_ofPosReal y).mp hy with ⟨py, rfl⟩
    rcases (pos_iff_exists_ofPosReal t).mp ht with ⟨pt, rfl⟩
    rw [rpow_ofPosReal, rpow_ofPosReal, ofPosReal_le_iff]
    exact PosReal.rpow_le_rpow_base ((ofPosReal_le_iff px py).mp hxy) pt
  · rw [rpow_zero_base]; exact rpow_nonneg ht

theorem young {a b p q : R} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 < p) (hq : 0 < q)
    (hpq : inv p + inv q = 1) :
    a * b ≤ inv p * rpow a p + inv q * rpow b q := by
  rcases ha with ha | rfl
  · rcases hb with hb | rfl
    · rcases (pos_iff_exists_ofPosReal a).mp ha with ⟨pa, rfl⟩
      rcases (pos_iff_exists_ofPosReal b).mp hb with ⟨pb, rfl⟩
      rcases (pos_iff_exists_ofPosReal p).mp hp with ⟨pp, rfl⟩
      rcases (pos_iff_exists_ofPosReal q).mp hq with ⟨pq, rfl⟩
      rw [inv_ofPosReal, inv_ofPosReal, rpow_ofPosReal, rpow_ofPosReal,
          ← ofPosReal_mul, ← ofPosReal_mul, ← ofPosReal_mul, ← ofPosReal_add, ofPosReal_le_iff]
      have hpq' : PosReal.inv pp + PosReal.inv pq = 1 := by
        apply ofPosReal_inj
        rw [ofPosReal_add, ← inv_ofPosReal, ← inv_ofPosReal]
        exact hpq
      exact PosReal.young_posReal pa pb pp pq hpq'
    · rw [mul_zero, rpow_zero_base, mul_zero, add_zero]
      exact mul_nonneg (le_of_lt (inv_pos hp)) (rpow_nonneg hp)
  · rw [zero_mul, rpow_zero_base, mul_zero, zero_add]
    exact mul_nonneg (le_of_lt (inv_pos hq)) (rpow_nonneg hq)

-- Finite sums in R: finSum n f = ∑_{i=0}^{n-1} f i
def finSum : Nat → (Nat → R) → R
  | 0, _ => 0
  | n + 1, f => finSum n f + f n

theorem finSum_zero (f : Nat → R) : finSum 0 f = 0 := rfl
theorem finSum_succ (n : Nat) (f : Nat → R) : finSum (n + 1) f = finSum n f + f n := rfl

theorem finSum_add (n : Nat) (f g : Nat → R) :
    finSum n (fun i => f i + g i) = finSum n f + finSum n g := by
  induction n with
  | zero => simp [finSum, add_zero]
  | succ k ih =>
    simp only [finSum, ih]
    simp only [add_assoc, add_left_comm, add_comm]

theorem finSum_mul_left (n : Nat) (c : R) (f : Nat → R) :
    finSum n (fun i => c * f i) = c * finSum n f := by
  induction n with
  | zero => simp [finSum, mul_zero]
  | succ k ih => rw [finSum, ih, finSum, left_distrib]

theorem finSum_le_finSum (n : Nat) {f g : Nat → R} (h : ∀ i, i < n → f i ≤ g i) :
    finSum n f ≤ finSum n g := by
  induction n with
  | zero => exact le_refl 0
  | succ k ih =>
    rw [finSum, finSum]
    exact add_le_add (ih fun i hi => h i (by omega)) (h k (by omega))

theorem finSum_nonneg (n : Nat) {f : Nat → R} (h : ∀ i, i < n → 0 ≤ f i) :
    0 ≤ finSum n f := by
  induction n with
  | zero => exact le_refl 0
  | succ k ih =>
    rw [finSum]
    have h1 := add_le_add (ih fun i hi => h i (by omega)) (h k (by omega))
    rwa [add_zero] at h1

theorem finSum_const (n : Nat) (c : R) : finSum n (fun _ => c) = ofNat n * c := by
  induction n with
  | zero => simp [finSum, ofNat, zero_mul]
  | succ k ih => rw [finSum, ih, ofNat, right_distrib, one_mul]

theorem finSum_const_zero (n : Nat) : finSum n (fun _ => 0) = 0 := by
  rw [finSum_const, mul_zero]

theorem abs_finSum (n : Nat) (f : Nat → R) :
    abs (finSum n f) ≤ finSum n (fun i => abs (f i)) := by
  induction n with
  | zero => simp [finSum, abs_zero, le_refl]
  | succ k ih =>
    rw [finSum, finSum]
    exact le_trans (abs_add _ _) (add_le_add ih (le_refl _))

theorem finSum_term_le (n : Nat) {f : Nat → R} (hf : ∀ i, i < n → 0 ≤ f i)
    {i : Nat} (hi : i < n) : f i ≤ finSum n f := by
  induction n with
  | zero => omega
  | succ k ih =>
    rw [finSum]
    by_cases hik : i < k
    · have h1 := ih (fun j hj => hf j (by omega)) hik
      have h2 := add_le_add_left (finSum k f) (hf k (by omega))
      rw [add_zero] at h2
      exact le_trans h1 h2
    · have heq : i = k := by omega
      rw [heq]
      have h1 := finSum_nonneg k (f := f) (fun j hj => hf j (by omega))
      have h2 := add_le_add h1 (le_refl (f k))
      rwa [zero_add] at h2

theorem finSum_congr (n : Nat) {f g : Nat → R} (h : ∀ i, i < n → f i = g i) :
    finSum n f = finSum n g := by
  induction n with
  | zero => rfl
  | succ k ih => rw [finSum, finSum, ih (fun i hi => h i (by omega)), h k (by omega)]

-- Finite Holder's inequality!
theorem holder_fin (n : Nat) (a b : Nat → R) (p q : R)
    (hp : 0 < p) (hq : 0 < q) (hpq : inv p + inv q = 1)
    (ha : ∀ i, i < n → 0 ≤ a i) (hb : ∀ i, i < n → 0 ≤ b i) :
    finSum n (fun i => a i * b i) ≤
      rpow (finSum n (fun i => rpow (a i) p)) (inv p) *
      rpow (finSum n (fun i => rpow (b i) q)) (inv q) := by
  have hp_ne : p ≠ 0 := fun h => lt_irrefl 0 (h ▸ hp)
  have hq_ne : q ≠ 0 := fun h => lt_irrefl 0 (h ▸ hq)
  let SA := finSum n (fun i => rpow (a i) p)
  let SB := finSum n (fun i => rpow (b i) q)
  let A := rpow SA (inv p)
  let B := rpow SB (inv q)
  have hSA_nn : 0 ≤ SA := finSum_nonneg n fun i _ => rpow_nonneg hp
  have hSB_nn : 0 ≤ SB := finSum_nonneg n fun i _ => rpow_nonneg hq
  rcases hSA_nn with hSA_pos | hSA_zero
  · rcases hSB_nn with hSB_pos | hSB_zero
    · have hSA_ne : SA ≠ 0 := fun h => lt_irrefl 0 (h ▸ hSA_pos)
      have hSB_ne : SB ≠ 0 := fun h => lt_irrefl 0 (h ▸ hSB_pos)
      have hA_pos : 0 < A := rpow_pos hSA_pos (inv_pos hp)
      have hB_pos : 0 < B := rpow_pos hSB_pos (inv_pos hq)
      have hA_ne : A ≠ 0 := fun h => lt_irrefl 0 (h ▸ hA_pos)
      have hB_ne : B ≠ 0 := fun h => lt_irrefl 0 (h ▸ hB_pos)
      have hterm : ∀ i, i < n →
          (a i * inv A) * (b i * inv B) ≤
            inv p * (rpow (a i) p * inv SA) + inv q * (rpow (b i) q * inv SB) := by
        intro i hi
        have hy := young (mul_nonneg (ha i hi) (le_of_lt (inv_pos hA_pos)))
                         (mul_nonneg (hb i hi) (le_of_lt (inv_pos hB_pos))) hp hq hpq
        have hAp : rpow (inv A) p = inv SA := by
          have h1 : rpow A p = SA := by
            show rpow (rpow SA (inv p)) p = SA
            rw [rpow_mul_exp (le_of_lt hSA_pos) (inv_pos hp) hp,
                inv_mul_cancel hp_ne, rpow_one_exp (le_of_lt hSA_pos)]
          have hmul : rpow A p * rpow (inv A) p = 1 := by
            rw [← rpow_mul_base (le_of_lt hA_pos) (le_of_lt (inv_pos hA_pos)) hp,
                mul_inv_cancel hA_ne, rpow_one_base hp]
          rw [h1] at hmul
          calc rpow (inv A) p = 1 * rpow (inv A) p := (one_mul _).symm
            _ = (inv SA * SA) * rpow (inv A) p := by rw [inv_mul_cancel hSA_ne]
            _ = inv SA * (SA * rpow (inv A) p) := mul_assoc _ _ _
            _ = inv SA := by rw [hmul, mul_one]
        have hBq : rpow (inv B) q = inv SB := by
          have h1 : rpow B q = SB := by
            show rpow (rpow SB (inv q)) q = SB
            rw [rpow_mul_exp (le_of_lt hSB_pos) (inv_pos hq) hq,
                inv_mul_cancel hq_ne, rpow_one_exp (le_of_lt hSB_pos)]
          have hmul : rpow B q * rpow (inv B) q = 1 := by
            rw [← rpow_mul_base (le_of_lt hB_pos) (le_of_lt (inv_pos hB_pos)) hq,
                mul_inv_cancel hB_ne, rpow_one_base hq]
          rw [h1] at hmul
          calc rpow (inv B) q = 1 * rpow (inv B) q := (one_mul _).symm
            _ = (inv SB * SB) * rpow (inv B) q := by rw [inv_mul_cancel hSB_ne]
            _ = inv SB * (SB * rpow (inv B) q) := mul_assoc _ _ _
            _ = inv SB := by rw [hmul, mul_one]
        rw [rpow_mul_base (ha i hi) (le_of_lt (inv_pos hA_pos)) hp,
            rpow_mul_base (hb i hi) (le_of_lt (inv_pos hB_pos)) hq, hAp, hBq] at hy
        exact hy
      have hsum := finSum_le_finSum n hterm
      rw [finSum_add, finSum_mul_left, finSum_mul_left] at hsum
      have hlhs : finSum n (fun i => (a i * inv A) * (b i * inv B)) =
                  (inv A * inv B) * finSum n (fun i => a i * b i) := by
        rw [← finSum_mul_left]
        congr 1; funext i
        simp only [mul_assoc, mul_left_comm, mul_comm]
      have hr1 : finSum n (fun i => rpow (a i) p * inv SA) = 1 := by
        have hcomm : (fun i => rpow (a i) p * inv SA) = (fun i => inv SA * rpow (a i) p) := by
          funext i; exact mul_comm _ _
        rw [hcomm, finSum_mul_left]
        exact inv_mul_cancel hSA_ne
      have hr2 : finSum n (fun i => rpow (b i) q * inv SB) = 1 := by
        have hcomm : (fun i => rpow (b i) q * inv SB) = (fun i => inv SB * rpow (b i) q) := by
          funext i; exact mul_comm _ _
        rw [hcomm, finSum_mul_left]
        exact inv_mul_cancel hSB_ne
      rw [hlhs, hr1, hr2, mul_one, mul_one, hpq] at hsum
      have hmul := mul_le_mul_of_nonneg_left (le_of_lt (mul_pos hA_pos hB_pos)) hsum
      rw [mul_one] at hmul
      have hsimp : (A * B) * ((inv A * inv B) * finSum n (fun i => a i * b i)) =
                   finSum n (fun i => a i * b i) := by
        rw [← mul_assoc]
        have h1 : (A * B) * (inv A * inv B) = 1 := by
          calc (A * B) * (inv A * inv B)
              = (A * inv A) * (B * inv B) := by simp only [mul_assoc, mul_left_comm]
            _ = 1 * 1 := by rw [mul_inv_cancel hA_ne, mul_inv_cancel hB_ne]
            _ = 1 := mul_one 1
        rw [h1, one_mul]
      rwa [hsimp] at hmul
    · have hbi : ∀ i, i < n → b i = 0 := by
        intro i hi
        rcases hb i hi with hpos | h0
        · exfalso
          have hle := finSum_term_le n (f := fun j => rpow (b j) q) (fun _ _ => rpow_nonneg hq) hi
          change rpow (b i) q ≤ SB at hle
          rw [← hSB_zero] at hle
          exact not_lt_of_le hle (rpow_pos hpos hq)
        · exact h0.symm
      have hzero : finSum n (fun i => a i * b i) = 0 := by
        rw [finSum_congr n (g := fun _ => 0) (fun i hi => by rw [hbi i hi, mul_zero]), finSum_const_zero]
      rw [hzero]; exact mul_nonneg (rpow_nonneg (inv_pos hp)) (rpow_nonneg (inv_pos hq))
  · have hai : ∀ i, i < n → a i = 0 := by
      intro i hi
      rcases ha i hi with hpos | h0
      · exfalso
        have hle := finSum_term_le n (f := fun j => rpow (a j) p) (fun _ _ => rpow_nonneg hp) hi
        change rpow (a i) p ≤ SA at hle
        rw [← hSA_zero] at hle
        exact not_lt_of_le hle (rpow_pos hpos hp)
      · exact h0.symm
    have hzero : finSum n (fun i => a i * b i) = 0 := by
      rw [finSum_congr n (g := fun _ => 0) (fun i hi => by rw [hai i hi, zero_mul]), finSum_const_zero]
    rw [hzero]; exact mul_nonneg (rpow_nonneg (inv_pos hp)) (rpow_nonneg (inv_pos hq))

-- Finite Minkowski's inequality for p > 1!
theorem minkowski_fin (n : Nat) (a b : Nat → R) (p : R) (hp1 : 1 < p)
    (ha : ∀ i, i < n → 0 ≤ a i) (hb : ∀ i, i < n → 0 ≤ b i) :
    rpow (finSum n (fun i => rpow (a i + b i) p)) (inv p) ≤
      rpow (finSum n (fun i => rpow (a i) p)) (inv p) +
      rpow (finSum n (fun i => rpow (b i) p)) (inv p) := by
  have hp : 0 < p := lt_trans zero_lt_one hp1
  have hp_ne : p ≠ 0 := fun h => lt_irrefl 0 (h ▸ hp)
  -- Conjugate exponent q := p / (p - 1) > 1 with 1/p + 1/q = 1
  have hp1' : 0 < p - 1 := by
    have h := add_lt_add_left (-1) hp1; rwa [neg_add, add_comm (-1) p] at h
  have hp1_ne : p - 1 ≠ 0 := fun h => lt_irrefl 0 (h ▸ hp1')
  let q := p * inv (p - 1)
  have hq : 0 < q := mul_pos hp (inv_pos hp1')
  have hq_ne : q ≠ 0 := fun h => lt_irrefl 0 (h ▸ hq)
  have hinvq : inv q = (p - 1) * inv p := by
    have hmul : q * ((p - 1) * inv p) = 1 := by
      show (p * inv (p - 1)) * ((p - 1) * inv p) = 1
      calc (p * inv (p - 1)) * ((p - 1) * inv p)
          = (p * inv p) * (inv (p - 1) * (p - 1)) := by simp only [mul_assoc, mul_left_comm, mul_comm]
        _ = 1 * 1 := by rw [mul_inv_cancel hp_ne, inv_mul_cancel hp1_ne]
        _ = 1 := mul_one 1
    calc inv q = inv q * 1 := (mul_one _).symm
      _ = inv q * (q * ((p - 1) * inv p)) := by rw [hmul]
      _ = (inv q * q) * ((p - 1) * inv p) := (mul_assoc _ _ _).symm
      _ = (p - 1) * inv p := by rw [inv_mul_cancel hq_ne, one_mul]
  have hpq : inv p + inv q = 1 := by
    rw [hinvq]
    have h1 : 1 + (p - 1) = p := by
      rw [sub_eq_add_neg, add_comm p (-1), ← add_assoc, add_neg, zero_add]
    have h2 : inv p + (p - 1) * inv p = (1 + (p - 1)) * inv p := by
      rw [right_distrib, one_mul]
    calc inv p + (p - 1) * inv p = (1 + (p - 1)) * inv p := h2
      _ = p * inv p := by rw [h1]
      _ = 1 := mul_inv_cancel hp_ne
  let S := finSum n (fun i => rpow (a i + b i) p)
  have hS_nn : 0 ≤ S := finSum_nonneg n fun i _ => rpow_nonneg hp
  rcases hS_nn with hS_pos | hS_zero
  · -- S > 0: write (a i + b i)^p = a i * (a i + b i)^{p-1} + b i * (a i + b i)^{p-1}
    -- and apply Holder to each sum!
    have hsplit : S = finSum n (fun i => a i * rpow (a i + b i) (p - 1)) +
                      finSum n (fun i => b i * rpow (a i + b i) (p - 1)) := by
      rw [← finSum_add]
      have heq : ∀ i, i < n → rpow (a i + b i) p =
          a i * rpow (a i + b i) (p - 1) + b i * rpow (a i + b i) (p - 1) := by
        intro i hi
        rw [← right_distrib]
        have hab_nn : 0 ≤ a i + b i := by
          have h := add_le_add (ha i hi) (hb i hi); rwa [add_zero] at h
        rcases hab_nn with hab_pos | hab_zero
        · have hp_eq : p = 1 + (p - 1) := by
            rw [sub_eq_add_neg, add_comm p (-1), ← add_assoc, add_neg, zero_add]
          calc rpow (a i + b i) p = rpow (a i + b i) (1 + (p - 1)) := by rw [← hp_eq]
            _ = rpow (a i + b i) 1 * rpow (a i + b i) (p - 1) := rpow_add hab_pos zero_lt_one hp1'
            _ = (a i + b i) * rpow (a i + b i) (p - 1) := by rw [rpow_one_exp (le_of_lt hab_pos)]
        · rw [← hab_zero, rpow_zero_base, zero_mul]
      show finSum n (fun i => rpow (a i + b i) p) = _
      clear hS_pos
      induction n with
      | zero => rfl
      | succ k ih =>
        rw [finSum, finSum, ih (fun i hi => ha i (by omega)) (fun i hi => hb i (by omega))
            (fun i hi => heq i (by omega)), heq k (by omega)]
    have hpow_q : ∀ i, i < n → rpow (rpow (a i + b i) (p - 1)) q = rpow (a i + b i) p := by
      intro i hi
      have hab_nn : 0 ≤ a i + b i := by
        have h := add_le_add (ha i hi) (hb i hi); rwa [add_zero] at h
      rw [rpow_mul_exp hab_nn hp1' hq]
      have hmul : (p - 1) * q = p := by
        show (p - 1) * (p * inv (p - 1)) = p
        rw [mul_comm p (inv (p - 1)), ← mul_assoc, mul_inv_cancel hp1_ne, one_mul]
      rw [hmul]
    have hsum_q : finSum n (fun i => rpow (rpow (a i + b i) (p - 1)) q) = S := by
      show finSum n (fun i => rpow (rpow (a i + b i) (p - 1)) q) = finSum n (fun i => rpow (a i + b i) p)
      clear hS_pos hsplit
      induction n with
      | zero => rfl
      | succ k ih =>
        rw [finSum, finSum, ih (fun i hi => ha i (by omega)) (fun i hi => hb i (by omega))
            (fun i hi => hpow_q i (by omega)), hpow_q k (by omega)]
    have hHa := holder_fin n a (fun i => rpow (a i + b i) (p - 1)) p q hp hq hpq ha
                  (fun i _ => rpow_nonneg hp1')
    have hHb := holder_fin n b (fun i => rpow (a i + b i) (p - 1)) p q hp hq hpq hb
                  (fun i _ => rpow_nonneg hp1')
    rw [hsum_q] at hHa hHb
    have htot : S ≤ (rpow (finSum n (fun i => rpow (a i) p)) (inv p) +
                     rpow (finSum n (fun i => rpow (b i) p)) (inv p)) * rpow S (inv q) := by
      calc S = finSum n (fun i => a i * rpow (a i + b i) (p - 1)) +
               finSum n (fun i => b i * rpow (a i + b i) (p - 1)) := hsplit
        _ ≤ rpow (finSum n (fun i => rpow (a i) p)) (inv p) * rpow S (inv q) +
            rpow (finSum n (fun i => rpow (b i) p)) (inv p) * rpow S (inv q) := add_le_add hHa hHb
        _ = (rpow (finSum n (fun i => rpow (a i) p)) (inv p) +
             rpow (finSum n (fun i => rpow (b i) p)) (inv p)) * rpow S (inv q) := (right_distrib _ _ _).symm
    -- Multiply by inv (rpow S (inv q))! Notice S * inv (rpow S (inv q)) = rpow S (inv p)!
    have hSq_pos : 0 < rpow S (inv q) := rpow_pos hS_pos (inv_pos hq)
    have hSq_ne : rpow S (inv q) ≠ 0 := fun h => lt_irrefl 0 (h ▸ hSq_pos)
    have hS_prod : rpow S (inv p) * rpow S (inv q) = S := by
      rw [← rpow_add hS_pos (inv_pos hp) (inv_pos hq), hpq, rpow_one_exp (le_of_lt hS_pos)]
    have hmul := mul_le_mul_of_nonneg_right (le_of_lt (inv_pos hSq_pos)) htot
    rw [mul_assoc, mul_inv_cancel hSq_ne, mul_one] at hmul
    have hlhs : S * inv (rpow S (inv q)) = rpow S (inv p) := by
      calc S * inv (rpow S (inv q))
          = (rpow S (inv p) * rpow S (inv q)) * inv (rpow S (inv q)) := by rw [hS_prod]
        _ = rpow S (inv p) * (rpow S (inv q) * inv (rpow S (inv q))) := mul_assoc _ _ _
        _ = rpow S (inv p) := by rw [mul_inv_cancel hSq_ne, mul_one]
    rwa [hlhs] at hmul
  · -- S = 0
    show rpow S (inv p) ≤ _
    rw [← hS_zero, rpow_zero_base]
    have h := add_le_add (rpow_nonneg (x := finSum n (fun i => rpow (a i) p)) (inv_pos hp))
                         (rpow_nonneg (x := finSum n (fun i => rpow (b i) p)) (inv_pos hp))
    rwa [add_zero] at h

theorem sub_pos_of_lt {x y : R} (h : x < y) : 0 < y - x := by
  have h1 := add_lt_add_left (-x) h
  rwa [neg_add, add_comm (-x) y] at h1

theorem lt_of_sub_pos {x y : R} (h : 0 < y - x) : x < y := by
  have h1 := add_lt_add_left x h
  rw [add_zero, sub_eq_add_neg, add_comm y (-x), ← add_assoc, add_neg, zero_add] at h1
  exact h1

theorem sub_nonneg_of_le {x y : R} (h : x ≤ y) : 0 ≤ y - x := by
  rcases h with h | rfl
  · exact le_of_lt (sub_pos_of_lt h)
  · rw [sub_self]; exact le_refl 0

theorem le_of_sub_nonneg {x y : R} (h : 0 ≤ y - x) : x ≤ y := by
  rcases h with h | h
  · exact le_of_lt (lt_of_sub_pos h)
  · have h1 : x + 0 = x + (y - x) := congrArg (x + ·) h
    rw [add_zero, sub_eq_add_neg, add_comm y (-x), ← add_assoc, add_neg, zero_add] at h1
    rw [h1]; exact le_refl y

theorem half_pos {x : R} (hx : 0 < x) : 0 < x * inv (1 + 1) := by
  have h2 : (0 : R) < 1 + 1 := by
    have h := add_lt_add zero_lt_one zero_lt_one; rwa [add_zero] at h
  exact mul_pos hx (inv_pos h2)

theorem half_add_half (x : R) : x * inv (1 + 1) + x * inv (1 + 1) = x := by
  have h2 : (0 : R) < 1 + 1 := by
    have h := add_lt_add zero_lt_one zero_lt_one; rwa [add_zero] at h
  have h2ne : (1 : R) + 1 ≠ 0 := fun h => lt_irrefl 0 (h ▸ h2)
  calc x * inv (1 + 1) + x * inv (1 + 1)
      = (x * inv (1 + 1)) * 1 + (x * inv (1 + 1)) * 1 := by rw [mul_one]
    _ = (x * inv (1 + 1)) * (1 + 1) := (left_distrib _ 1 1).symm
    _ = x * (inv (1 + 1) * (1 + 1)) := mul_assoc _ _ _
    _ = x := by rw [inv_mul_cancel h2ne, mul_one]

theorem le_of_forall_pos_le_add {a b : R} (h : ∀ eps : R, 0 < eps → a ≤ b + eps) : a ≤ b := by
  apply le_of_not_lt
  intro hba
  have hd : 0 < a - b := sub_pos_of_lt hba
  let eps := (a - b) * inv (1 + 1)
  have heps : 0 < eps := half_pos hd
  have hle := h eps heps
  -- b + eps < a because a - b = eps + eps > eps!
  have hlt : b + eps < a := by
    have h1 : eps < eps + eps := by
      have := add_lt_add_left eps heps; rwa [add_zero] at this
    rw [half_add_half (a - b)] at h1
    have h2 := add_lt_add_left b h1
    have hr : b + (a - b) = a := by
      rw [sub_eq_add_neg, add_comm a (-b), ← add_assoc, add_neg, zero_add]
    rwa [hr] at h2
  exact not_lt_of_le hle hlt

theorem eq_of_abs_le_all_pos {a b : R} (h : ∀ eps : R, 0 < eps → abs (a - b) ≤ eps) : a = b := by
  have h0 : abs (a - b) ≤ 0 := le_of_forall_pos_le_add fun eps heps => by
    rw [zero_add]; exact h eps heps
  have hEq : abs (a - b) = 0 := le_antisymm h0 (abs_nonneg _)
  have hab : a - b = 0 := abs_eq_zero_iff.mp hEq
  calc a = (a - b) + b := by rw [sub_eq_add_neg, add_assoc, neg_add, add_zero]
    _ = 0 + b := by rw [hab]
    _ = b := zero_add b

theorem min_pos {a b : R} (ha : 0 < a) (hb : 0 < b) : ∃ c : R, 0 < c ∧ c ≤ a ∧ c ≤ b := by
  rcases le_total a b with h | h
  · exact ⟨a, ha, le_refl a, h⟩
  · exact ⟨b, hb, h, le_refl b⟩

-- Infinite nonneg series in R: IsSumNonneg f s ↔ s = sSup { finSum n f | n : Nat }
def BoundedNonneg (f : Nat → R) : Prop :=
  (∀ n, 0 ≤ f n) ∧ ∃ M : R, ∀ n, finSum n f ≤ M

noncomputable def tsumNonneg (f : Nat → R) (hf : BoundedNonneg f) : R :=
  sSup (fun r => ∃ n : Nat, r = finSum n f)
    ⟨0, 0, rfl⟩
    ⟨Classical.choose hf.2, fun r ⟨n, hr⟩ => hr ▸ Classical.choose_spec hf.2 n⟩

theorem finSum_le_tsumNonneg {f : Nat → R} (hf : BoundedNonneg f) (n : Nat) :
    finSum n f ≤ tsumNonneg f hf :=
  le_sSup ⟨n, rfl⟩

theorem tsumNonneg_le {f : Nat → R} (hf : BoundedNonneg f) {M : R}
    (hM : ∀ n, finSum n f ≤ M) : tsumNonneg f hf ≤ M :=
  sSup_le fun _ ⟨n, hr⟩ => hr ▸ hM n

theorem tsumNonneg_nonneg {f : Nat → R} (hf : BoundedNonneg f) : 0 ≤ tsumNonneg f hf :=
  finSum_le_tsumNonneg hf 0

theorem tsumNonneg_tail {f : Nat → R} (hf : BoundedNonneg f) {eps : R} (heps : 0 < eps) :
    ∃ N : Nat, ∀ n, N ≤ n → tsumNonneg f hf - finSum n f < eps := by
  -- Since tsumNonneg f hf - eps < tsumNonneg f hf, there exists N with tsumNonneg f hf - eps < finSum N f
  have hlt : tsumNonneg f hf - eps < tsumNonneg f hf := by
    have h := add_lt_add_left (tsumNonneg f hf) (by have := neg_lt_neg heps; rwa [neg_zero] at this)
    rwa [add_zero] at h
  have hex : ∃ N : Nat, tsumNonneg f hf - eps < finSum N f := by
    apply Classical.byContradiction
    intro hnot
    have hle : tsumNonneg f hf ≤ tsumNonneg f hf - eps := tsumNonneg_le hf fun n =>
      le_of_not_lt fun h => hnot ⟨n, h⟩
    exact not_lt_of_le hle hlt
  rcases hex with ⟨N, hN⟩
  refine ⟨N, fun n hNn => ?_⟩
  have hmono : finSum N f ≤ finSum n f := by
    have hd : n = N + (n - N) := by omega
    rw [hd]
    generalize n - N = k
    induction k with
    | zero => exact le_refl _
    | succ j ih =>
      rw [Nat.add_succ, finSum]
      have h1 := add_le_add_left (finSum (N + j) f) (hf.1 (N + j))
      rw [add_zero] at h1
      exact le_trans ih h1
  have h1 := lt_of_lt_of_le hN hmono
  -- tsum - eps < finSum n f ⇒ tsum - finSum n f < eps
  have h2 := add_lt_add_left (eps - finSum n f) h1
  have hl : (eps - finSum n f) + (tsumNonneg f hf - eps) = tsumNonneg f hf - finSum n f := by
    simp only [sub_eq_add_neg]
    calc eps + -finSum n f + (tsumNonneg f hf + -eps)
        = (eps + -eps) + (tsumNonneg f hf + -finSum n f) := by simp only [add_assoc, add_left_comm, add_comm]
      _ = tsumNonneg f hf + -finSum n f := by rw [add_neg, zero_add]
  have hr : (eps - finSum n f) + finSum n f = eps := by
    rw [sub_eq_add_neg, add_assoc, neg_add, add_zero]
  rwa [hl, hr] at h2

end R

-- ============================================================================
-- SECTION 4: NORMED SPACES, BANACH SPACES, DUALS, AND HAHN-BANACH
-- ============================================================================

class VecSpace (X : Type) where
  zero : X
  add : X → X → X
  neg : X → X
  smul : R → X → X
  add_comm : ∀ x y : X, add x y = add y x
  add_assoc : ∀ x y z : X, add (add x y) z = add x (add y z)
  add_zero : ∀ x : X, add x zero = x
  add_neg : ∀ x : X, add x (neg x) = zero
  smul_add : ∀ (a : R) (x y : X), smul a (add x y) = add (smul a x) (smul a y)
  add_smul : ∀ (a b : R) (x : X), smul (a + b) x = add (smul a x) (smul b x)
  mul_smul : ∀ (a b : R) (x : X), smul (a * b) x = smul a (smul b x)
  one_smul : ∀ x : X, smul 1 x = x

def vsub {X : Type} [VecSpace X] (x y : X) : X := VecSpace.add x (VecSpace.neg y)

theorem vzero_add {X : Type} [VecSpace X] (x : X) : VecSpace.add VecSpace.zero x = x := by
  rw [VecSpace.add_comm, VecSpace.add_zero]

theorem vneg_add {X : Type} [VecSpace X] (x : X) : VecSpace.add (VecSpace.neg x) x = VecSpace.zero := by
  rw [VecSpace.add_comm, VecSpace.add_neg]

theorem vzero_smul {X : Type} [VecSpace X] (x : X) : VecSpace.smul (0 : R) x = VecSpace.zero := by
  have h : VecSpace.add (VecSpace.smul 0 x) (VecSpace.smul 0 x) = VecSpace.smul 0 x := by
    rw [← VecSpace.add_smul, R.add_zero]
  calc VecSpace.smul 0 x
      = VecSpace.add (VecSpace.add (VecSpace.smul 0 x) (VecSpace.smul 0 x)) (VecSpace.neg (VecSpace.smul 0 x)) := by
        rw [VecSpace.add_assoc, VecSpace.add_neg, VecSpace.add_zero]
    _ = VecSpace.add (VecSpace.smul 0 x) (VecSpace.neg (VecSpace.smul 0 x)) := by rw [h]
    _ = VecSpace.zero := VecSpace.add_neg _

theorem vsmul_zero {X : Type} [VecSpace X] (a : R) : VecSpace.smul a (VecSpace.zero : X) = VecSpace.zero := by
  have h : VecSpace.add (VecSpace.smul a VecSpace.zero) (VecSpace.smul a VecSpace.zero) =
           VecSpace.smul a (VecSpace.zero : X) := by
    rw [← VecSpace.smul_add, VecSpace.add_zero]
  calc VecSpace.smul a (VecSpace.zero : X)
      = VecSpace.add (VecSpace.add (VecSpace.smul a VecSpace.zero) (VecSpace.smul a VecSpace.zero))
                     (VecSpace.neg (VecSpace.smul a VecSpace.zero)) := by
        rw [VecSpace.add_assoc, VecSpace.add_neg, VecSpace.add_zero]
    _ = VecSpace.add (VecSpace.smul a VecSpace.zero) (VecSpace.neg (VecSpace.smul a VecSpace.zero)) := by rw [h]
    _ = VecSpace.zero := VecSpace.add_neg _

theorem vneg_eq_neg_one_smul {X : Type} [VecSpace X] (x : X) :
    VecSpace.neg x = VecSpace.smul (-1 : R) x := by
  have h : VecSpace.add x (VecSpace.smul (-1 : R) x) = VecSpace.zero := by
    calc VecSpace.add x (VecSpace.smul (-1 : R) x)
        = VecSpace.add (VecSpace.smul 1 x) (VecSpace.smul (-1 : R) x) := by rw [VecSpace.one_smul]
      _ = VecSpace.smul (1 + -1) x := (VecSpace.add_smul 1 (-1) x).symm
      _ = VecSpace.smul 0 x := by rw [R.add_neg]
      _ = VecSpace.zero := vzero_smul x
  calc VecSpace.neg x = VecSpace.add (VecSpace.neg x) VecSpace.zero := (VecSpace.add_zero _).symm
    _ = VecSpace.add (VecSpace.neg x) (VecSpace.add x (VecSpace.smul (-1 : R) x)) := by rw [h]
    _ = VecSpace.add (VecSpace.add (VecSpace.neg x) x) (VecSpace.smul (-1 : R) x) := (VecSpace.add_assoc _ _ _).symm
    _ = VecSpace.add VecSpace.zero (VecSpace.smul (-1 : R) x) := by rw [vneg_add]
    _ = VecSpace.smul (-1 : R) x := vzero_add _

def vecFinSum {X : Type} [VecSpace X] : Nat → (Nat → X) → X
  | 0, _ => VecSpace.zero
  | n + 1, f => VecSpace.add (vecFinSum n f) (f n)

class NormedSpace (X : Type) extends VecSpace X where
  norm : X → R
  norm_nonneg : ∀ x : X, 0 ≤ norm x
  norm_eq_zero : ∀ x : X, norm x = 0 ↔ x = VecSpace.zero
  norm_smul : ∀ (a : R) (x : X), norm (VecSpace.smul a x) = R.abs a * norm x
  norm_add : ∀ x y : X, norm (VecSpace.add x y) ≤ norm x + norm y

theorem norm_zero {X : Type} [NormedSpace X] : NormedSpace.norm (VecSpace.zero : X) = 0 :=
  (NormedSpace.norm_eq_zero VecSpace.zero).mpr rfl

theorem norm_neg {X : Type} [NormedSpace X] (x : X) :
    NormedSpace.norm (VecSpace.neg x) = NormedSpace.norm x := by
  rw [vneg_eq_neg_one_smul, NormedSpace.norm_smul, R.abs_neg, R.abs_of_nonneg (R.le_of_lt R.zero_lt_one), R.one_mul]

theorem norm_sub_comm {X : Type} [NormedSpace X] (x y : X) :
    NormedSpace.norm (vsub x y) = NormedSpace.norm (vsub y x) := by
  rw [← norm_neg (vsub x y)]
  congr 1
  unfold vsub
  rw [vneg_eq_neg_one_smul, VecSpace.smul_add, ← vneg_eq_neg_one_smul,
      vneg_eq_neg_one_smul y, ← VecSpace.mul_smul, R.neg_mul_neg, R.mul_one, VecSpace.one_smul,
      VecSpace.add_comm]

theorem norm_sub_le {X : Type} [NormedSpace X] (x y z : X) :
    NormedSpace.norm (vsub x z) ≤ NormedSpace.norm (vsub x y) + NormedSpace.norm (vsub y z) := by
  have heq : vsub x z = VecSpace.add (vsub x y) (vsub y z) := by
    unfold vsub
    rw [VecSpace.add_assoc, ← VecSpace.add_assoc (VecSpace.neg y) y, vneg_add, vzero_add]
  rw [heq]; exact NormedSpace.norm_add _ _

theorem norm_vecFinSum {X : Type} [NormedSpace X] (n : Nat) (f : Nat → X) :
    NormedSpace.norm (vecFinSum n f) ≤ R.finSum n (fun i => NormedSpace.norm (f i)) := by
  induction n with
  | zero => simp [vecFinSum, R.finSum, norm_zero, R.le_refl]
  | succ k ih =>
    rw [vecFinSum, R.finSum]
    exact R.le_trans (NormedSpace.norm_add _ _) (R.add_le_add ih (R.le_refl _))

def Tendsto {X : Type} [NormedSpace X] (s : Nat → X) (x : X) : Prop :=
  ∀ eps : R, 0 < eps → ∃ N : Nat, ∀ n, N ≤ n → NormedSpace.norm (vsub (s n) x) < eps

def CauchySeq {X : Type} [NormedSpace X] (s : Nat → X) : Prop :=
  ∀ eps : R, 0 < eps → ∃ N : Nat, ∀ m n, N ≤ m → N ≤ n → NormedSpace.norm (vsub (s m) (s n)) < eps

theorem tendsto_unique {X : Type} [NormedSpace X] {s : Nat → X} {x y : X}
    (hx : Tendsto s x) (hy : Tendsto s y) : x = y := by
  have h0 : NormedSpace.norm (vsub x y) = 0 := by
    apply R.le_antisymm _ (NormedSpace.norm_nonneg _)
    apply R.le_of_forall_pos_le_add
    intro eps heps
    rw [R.zero_add]
    let h2 := eps * R.inv (1 + 1)
    have hh2 : 0 < h2 := R.half_pos heps
    rcases hx h2 hh2 with ⟨Nx, hNx⟩
    rcases hy h2 hh2 with ⟨Ny, hNy⟩
    let N := Nat.max Nx Ny
    have h1 := norm_sub_le x (s N) y
    rw [norm_sub_comm x (s N)] at h1
    have ha := hNx N (Nat.le_max_left Nx Ny)
    have hb := hNy N (Nat.le_max_right Nx Ny)
    have hsum := R.add_lt_add ha hb
    rw [R.half_add_half eps] at hsum
    exact R.le_of_lt (R.lt_of_le_of_lt h1 hsum)
  have hsub := (NormedSpace.norm_eq_zero (vsub x y)).mp h0
  calc x = VecSpace.add (vsub x y) y := by
        unfold vsub; rw [VecSpace.add_assoc, vneg_add, VecSpace.add_zero]
    _ = VecSpace.add VecSpace.zero y := by rw [hsub]
    _ = y := vzero_add y

class BanachSpace (X : Type) extends NormedSpace X where
  complete : ∀ s : Nat → X, CauchySeq s → ∃ x : X, Tendsto s x

-- Real numbers R as a BanachSpace!
instance RVecSpace : VecSpace R where
  zero := 0
  add := (· + ·)
  neg := (- ·)
  smul := (· * ·)
  add_comm := R.add_comm
  add_assoc := R.add_assoc
  add_zero := R.add_zero
  add_neg := R.add_neg
  smul_add := R.left_distrib
  add_smul := R.right_distrib
  mul_smul := R.mul_assoc
  one_smul := R.one_mul

noncomputable instance RNormedSpace : NormedSpace R where
  norm := R.abs
  norm_nonneg := R.abs_nonneg
  norm_eq_zero := fun _ => R.abs_eq_zero_iff
  norm_smul := R.abs_mul
  norm_add := R.abs_add

-- Cauchy completeness of R (via liminf = sSup_N inf_{n ≥ N} s n, or bisection; limsup is 15 lines!)
noncomputable instance RBanachSpace : BanachSpace R where
  complete := by
    intro s hs
    -- First show s is bounded: pick N0 for eps = 1, then |s n| ≤ max_{i ≤ N0} |s i| + 1
    rcases hs 1 R.zero_lt_one with ⟨N0, hN0⟩
    have hbdd_fin : ∀ k, ∃ M : R, ∀ i, i ≤ k → R.abs (s i) ≤ M := by
      intro k; induction k with
      | zero => exact ⟨R.abs (s 0), fun i hi => by have h0 : i = 0 := (by omega); rw [h0]; exact R.le_refl _⟩
      | succ j ih =>
        rcases ih with ⟨M, hM⟩
        rcases R.le_total M (R.abs (s (j + 1))) with h | h
        · exact ⟨R.abs (s (j + 1)), fun i hi => by
            by_cases hij : i ≤ j
            · exact R.le_trans (hM i hij) h
            · have heq : i = j + 1 := (by omega); rw [heq]; exact R.le_refl _⟩
        · exact ⟨M, fun i hi => by
            by_cases hij : i ≤ j
            · exact hM i hij
            · have heq : i = j + 1 := (by omega); rw [heq]; exact h⟩
    rcases hbdd_fin N0 with ⟨M0, hM0⟩
    have hbdd : ∀ n, R.abs (s n) ≤ M0 + 1 := by
      intro n
      by_cases hn : n ≤ N0
      · exact R.le_trans (hM0 n hn) (by simpa [R.add_zero] using R.add_le_add_left M0 (R.le_of_lt R.zero_lt_one))
      · have hgt : N0 ≤ n := by omega
        have h1 : R.abs (s n - s N0) < 1 := hN0 n N0 hgt (Nat.le_refl N0)
        have h2 : s n = (s n - s N0) + s N0 := by
          rw [R.sub_eq_add_neg, R.add_assoc, R.neg_add, R.add_zero]
        have h3 : R.abs (s n) ≤ R.abs (s n - s N0) + R.abs (s N0) := by
          have := R.abs_add (s n - s N0) (s N0); rwa [← h2] at this
        exact R.le_trans h3 (by rw [R.add_comm M0 1]; exact R.add_le_add (R.le_of_lt h1) (hM0 N0 (Nat.le_refl N0)))
    -- Define L := sSup { r : R | ∃ N, ∀ n, N ≤ n → r ≤ s n }!
    let S : R → Prop := fun r => ∃ N : Nat, ∀ n, N ≤ n → r ≤ s n
    have hSne : ∃ r, S r := ⟨-(M0 + 1), 0, fun n _ => (R.abs_le_iff.mp (hbdd n)).1⟩
    have hSbdd : ∃ B, ∀ r, S r → r ≤ B := ⟨M0 + 1, fun r ⟨N, hN⟩ =>
      R.le_trans (hN N (Nat.le_refl N)) (R.abs_le_iff.mp (hbdd N)).2⟩
    let L := R.sSup S hSne hSbdd
    refine ⟨L, fun eps heps => ?_⟩
    let h3 := eps * R.inv (1 + 1 + 1)
    have h3pos : (0 : R) < 1 + 1 + 1 := by
      have h2 : (0 : R) < 1 + 1 := by have := R.add_lt_add R.zero_lt_one R.zero_lt_one; rwa [R.add_zero] at this
      have := R.add_lt_add h2 R.zero_lt_one; rwa [R.add_zero] at this
    have hh3 : 0 < h3 := R.mul_pos heps (R.inv_pos h3pos)
    have h3sum : h3 + h3 + h3 = eps := by
      have h3ne : (1 : R) + 1 + 1 ≠ 0 := fun h => R.lt_irrefl 0 (h ▸ h3pos)
      calc h3 + h3 + h3 = (h3 * 1 + h3 * 1) + h3 * 1 := by rw [R.mul_one]
        _ = h3 * (1 + 1) + h3 * 1 := by rw [← R.left_distrib]
        _ = h3 * (1 + 1 + 1) := (R.left_distrib h3 (1 + 1) 1).symm
        _ = eps * (R.inv (1 + 1 + 1) * (1 + 1 + 1)) := R.mul_assoc _ _ _
        _ = eps := by rw [R.inv_mul_cancel h3ne, R.mul_one]
    rcases hs h3 hh3 with ⟨N, hN⟩
    refine ⟨N, fun n hn => ?_⟩
    -- For all m ≥ N: s n - h3 ≤ s m ≤ s n + h3!
    -- Therefore s n - h3 ∈ S (so s n - h3 ≤ L), AND every r ∈ S has r ≤ s n + h3 (so L ≤ s n + h3)!
    have hlow : s n - h3 ≤ L := by
      apply R.le_sSup (S := S)
      refine ⟨N, fun m hm => ?_⟩
      have hd : -h3 ≤ s m - s n := (R.abs_le_iff.mp (R.le_of_lt (hN m n hm hn))).1
      have h1 := R.add_le_add_left (s n) hd
      have hr : s n + (s m - s n) = s m := by
        rw [R.sub_eq_add_neg, R.add_comm (s m), ← R.add_assoc, R.add_neg, R.zero_add]
      rwa [hr] at h1
    have hhigh : L ≤ s n + h3 := by
      apply R.sSup_le (S := S)
      rintro r ⟨K, hK⟩
      let m := Nat.max N K
      have hr := hK m (Nat.le_max_right N K)
      have hd : s m - s n ≤ h3 := (R.abs_le_iff.mp (R.le_of_lt (hN m n (Nat.le_max_left N K) hn))).2
      have h1 := R.add_le_add_left (s n) hd
      have hl : s n + (s m - s n) = s m := by
        rw [R.sub_eq_add_neg, R.add_comm (s m), ← R.add_assoc, R.add_neg, R.zero_add]
      rw [hl] at h1
      exact R.le_trans hr h1
    -- From s n - h3 ≤ L ≤ s n + h3 we get |s n - L| ≤ h3 < eps!
    have habs : R.abs (s n - L) ≤ h3 := by
      rw [R.abs_le_iff]
      constructor
      · have h1 := R.add_le_add_left (-L - h3) hhigh
        have hl : (-L - h3) + L = -h3 := by
          rw [R.sub_eq_add_neg, R.add_assoc, R.add_comm (-h3), ← R.add_assoc, R.neg_add, R.zero_add]
        have hr : (-L - h3) + (s n + h3) = s n - L := by
          simp only [R.sub_eq_add_neg]
          calc -L + -h3 + (s n + h3) = (-h3 + h3) + (s n + -L) := by simp only [R.add_assoc, R.add_left_comm, R.add_comm]
            _ = s n + -L := by rw [R.neg_add, R.zero_add]
        rwa [hl, hr] at h1
      · have h1 := R.add_le_add_left (h3 - L) hlow
        have hl : (h3 - L) + (s n - h3) = s n - L := by
          simp only [R.sub_eq_add_neg]
          calc h3 + -L + (s n + -h3) = (h3 + -h3) + (s n + -L) := by simp only [R.add_assoc, R.add_left_comm, R.add_comm]
            _ = s n + -L := by rw [R.add_neg, R.zero_add]
        have hr : (h3 - L) + L = h3 := by rw [R.sub_eq_add_neg, R.add_assoc, R.neg_add, R.add_zero]
        rwa [hl, hr] at h1
    have hh3_lt : h3 < eps := by
      rw [← h3sum]
      have h1 : h3 < h3 + h3 := by have := R.add_lt_add_left h3 hh3; rwa [R.add_zero] at this
      have h2 : h3 + h3 < h3 + h3 + h3 := by have := R.add_lt_add_left (h3 + h3) hh3; rwa [R.add_zero] at this
      exact R.lt_trans h1 h2
    exact R.lt_of_le_of_lt habs hh3_lt

-- Bounded Linear Maps
structure BoundedLinearMap (X Y : Type) [NormedSpace X] [NormedSpace Y] where
  toFun : X → Y
  map_add : ∀ x₁ x₂, toFun (VecSpace.add x₁ x₂) = VecSpace.add (toFun x₁) (toFun x₂)
  map_smul : ∀ (a : R) (x : X), toFun (VecSpace.smul a x) = VecSpace.smul a (toFun x)
  bound : ∃ C : R, 0 ≤ C ∧ ∀ x : X, NormedSpace.norm (toFun x) ≤ C * NormedSpace.norm x

namespace BoundedLinearMap

theorem ext {X Y : Type} [NormedSpace X] [NormedSpace Y] {f g : BoundedLinearMap X Y}
    (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g; congr; funext x; exact h x

theorem map_zero {X Y : Type} [NormedSpace X] [NormedSpace Y] (f : BoundedLinearMap X Y) :
    f.toFun VecSpace.zero = VecSpace.zero := by
  have h := f.map_smul 0 VecSpace.zero
  rw [vzero_smul, vzero_smul] at h; exact h

theorem map_neg {X Y : Type} [NormedSpace X] [NormedSpace Y] (f : BoundedLinearMap X Y) (x : X) :
    f.toFun (VecSpace.neg x) = VecSpace.neg (f.toFun x) := by
  rw [vneg_eq_neg_one_smul, f.map_smul, ← vneg_eq_neg_one_smul]

theorem map_sub {X Y : Type} [NormedSpace X] [NormedSpace Y] (f : BoundedLinearMap X Y) (x y : X) :
    f.toFun (vsub x y) = vsub (f.toFun x) (f.toFun y) := by
  unfold vsub; rw [f.map_add, map_neg]

theorem map_vecFinSum {X Y : Type} [NormedSpace X] [NormedSpace Y] (f : BoundedLinearMap X Y)
    (n : Nat) (g : Nat → X) :
    f.toFun (vecFinSum n g) = vecFinSum n (fun i => f.toFun (g i)) := by
  induction n with
  | zero => exact map_zero f
  | succ k ih => rw [vecFinSum, f.map_add, ih, vecFinSum]

noncomputable def opNorm {X Y : Type} [NormedSpace X] [NormedSpace Y] (f : BoundedLinearMap X Y) : R :=
  R.sSup (fun r => ∃ x : X, NormedSpace.norm x ≤ 1 ∧ r = NormedSpace.norm (f.toFun x))
    ⟨0, VecSpace.zero, by rw [norm_zero]; exact R.le_of_lt R.zero_lt_one, by rw [map_zero, norm_zero]⟩
    (by
      rcases f.bound with ⟨C, hC, hCb⟩
      refine ⟨C, fun r ⟨x, hx, hr⟩ => ?_⟩
      rw [hr]
      calc NormedSpace.norm (f.toFun x) ≤ C * NormedSpace.norm x := hCb x
        _ ≤ C * 1 := R.mul_le_mul_of_nonneg_left hC hx
        _ = C := R.mul_one C)

theorem opNorm_nonneg {X Y : Type} [NormedSpace X] [NormedSpace Y] (f : BoundedLinearMap X Y) :
    0 ≤ opNorm f :=
  R.le_sSup ⟨VecSpace.zero, by rw [norm_zero]; exact R.le_of_lt R.zero_lt_one, by rw [map_zero, norm_zero]⟩

theorem opNorm_le {X Y : Type} [NormedSpace X] [NormedSpace Y] (f : BoundedLinearMap X Y)
    {C : R} (hC : 0 ≤ C) (h : ∀ x : X, NormedSpace.norm (f.toFun x) ≤ C * NormedSpace.norm x) :
    opNorm f ≤ C :=
  R.sSup_le fun _ ⟨x, hx, hr⟩ => by
    rw [hr]
    exact R.le_trans (h x) (by simpa [R.mul_one] using R.mul_le_mul_of_nonneg_left hC hx)

theorem le_opNorm {X Y : Type} [NormedSpace X] [NormedSpace Y] (f : BoundedLinearMap X Y) (x : X) :
    NormedSpace.norm (f.toFun x) ≤ opNorm f * NormedSpace.norm x := by
  rcases NormedSpace.norm_nonneg x with hpos | h0
  · have hne : NormedSpace.norm x ≠ 0 := fun h => R.lt_irrefl 0 (h ▸ hpos)
    let u := VecSpace.smul (R.inv (NormedSpace.norm x)) x
    have hu : NormedSpace.norm u ≤ 1 := by
      rw [NormedSpace.norm_smul, R.abs_of_nonneg (R.le_of_lt (R.inv_pos hpos)), R.inv_mul_cancel hne]
      exact R.le_refl 1
    have hle : NormedSpace.norm (f.toFun u) ≤ opNorm f := R.le_sSup ⟨u, hu, rfl⟩
    rw [f.map_smul, NormedSpace.norm_smul, R.abs_of_nonneg (R.le_of_lt (R.inv_pos hpos))] at hle
    have hmul := R.mul_le_mul_of_nonneg_left (R.le_of_lt hpos) hle
    rw [← R.mul_assoc, R.mul_inv_cancel hne, R.one_mul, R.mul_comm (NormedSpace.norm x) (opNorm f)] at hmul
    exact hmul
  · have hx0 : x = VecSpace.zero := (NormedSpace.norm_eq_zero x).mp h0.symm
    rw [hx0, map_zero, norm_zero, norm_zero, R.mul_zero]
    exact R.le_refl 0

def id (X : Type) [NormedSpace X] : BoundedLinearMap X X where
  toFun x := x
  map_add _ _ := rfl
  map_smul _ _ := rfl
  bound := ⟨1, R.le_of_lt R.zero_lt_one, fun x => by rw [R.one_mul]; exact R.le_refl _⟩

def comp {X Y Z : Type} [NormedSpace X] [NormedSpace Y] [NormedSpace Z]
    (g : BoundedLinearMap Y Z) (f : BoundedLinearMap X Y) : BoundedLinearMap X Z where
  toFun x := g.toFun (f.toFun x)
  map_add x₁ x₂ := by rw [f.map_add, g.map_add]
  map_smul a x := by rw [f.map_smul, g.map_smul]
  bound := by
    rcases f.bound with ⟨Cf, hCf, hf⟩
    rcases g.bound with ⟨Cg, hCg, hg⟩
    refine ⟨Cg * Cf, R.mul_nonneg hCg hCf, fun x => ?_⟩
    exact R.le_trans (hg (f.toFun x)) (by rw [R.mul_assoc]; exact R.mul_le_mul_of_nonneg_left hCg (hf x))

def blmZero {X Y : Type} [NormedSpace X] [NormedSpace Y] : BoundedLinearMap X Y where
  toFun _ := VecSpace.zero
  map_add _ _ := (VecSpace.add_zero VecSpace.zero).symm
  map_smul a _ := (vsmul_zero a).symm
  bound := ⟨0, R.le_refl 0, fun _ => by rw [norm_zero, R.zero_mul]; exact R.le_refl 0⟩

def blmAdd {X Y : Type} [NormedSpace X] [NormedSpace Y]
    (f g : BoundedLinearMap X Y) : BoundedLinearMap X Y where
  toFun x := VecSpace.add (f.toFun x) (g.toFun x)
  map_add x₁ x₂ := by
    rw [f.map_add, g.map_add]
    have hlc : ∀ a b c : Y, VecSpace.add a (VecSpace.add b c) = VecSpace.add b (VecSpace.add a c) := fun a b c => by
      rw [← VecSpace.add_assoc, VecSpace.add_comm a b, VecSpace.add_assoc]
    calc VecSpace.add (VecSpace.add (f.toFun x₁) (f.toFun x₂)) (VecSpace.add (g.toFun x₁) (g.toFun x₂))
        = VecSpace.add (f.toFun x₁) (VecSpace.add (f.toFun x₂) (VecSpace.add (g.toFun x₁) (g.toFun x₂))) := VecSpace.add_assoc _ _ _
      _ = VecSpace.add (f.toFun x₁) (VecSpace.add (g.toFun x₁) (VecSpace.add (f.toFun x₂) (g.toFun x₂))) := by rw [hlc (f.toFun x₂)]
      _ = VecSpace.add (VecSpace.add (f.toFun x₁) (g.toFun x₁)) (VecSpace.add (f.toFun x₂) (g.toFun x₂)) := (VecSpace.add_assoc _ _ _).symm
  map_smul a x := by rw [f.map_smul, g.map_smul, VecSpace.smul_add]
  bound := by
    rcases f.bound with ⟨Cf, hCf, hf⟩
    rcases g.bound with ⟨Cg, hCg, hg⟩
    refine ⟨Cf + Cg, by have := R.add_le_add hCf hCg; rwa [R.add_zero] at this, fun x => ?_⟩
    rw [R.right_distrib]
    exact R.le_trans (NormedSpace.norm_add _ _) (R.add_le_add (hf x) (hg x))

def blmNeg {X Y : Type} [NormedSpace X] [NormedSpace Y]
    (f : BoundedLinearMap X Y) : BoundedLinearMap X Y where
  toFun x := VecSpace.neg (f.toFun x)
  map_add x₁ x₂ := by
    rw [f.map_add, vneg_eq_neg_one_smul, VecSpace.smul_add, ← vneg_eq_neg_one_smul, ← vneg_eq_neg_one_smul]
  map_smul a x := by
    rw [f.map_smul, vneg_eq_neg_one_smul, vneg_eq_neg_one_smul (f.toFun x),
        ← VecSpace.mul_smul, ← VecSpace.mul_smul, R.mul_comm]
  bound := by
    rcases f.bound with ⟨Cf, hCf, hf⟩
    exact ⟨Cf, hCf, fun x => by rw [norm_neg]; exact hf x⟩

def blmSmul {X Y : Type} [NormedSpace X] [NormedSpace Y]
    (a : R) (f : BoundedLinearMap X Y) : BoundedLinearMap X Y where
  toFun x := VecSpace.smul a (f.toFun x)
  map_add x₁ x₂ := by rw [f.map_add, VecSpace.smul_add]
  map_smul b x := by rw [f.map_smul, ← VecSpace.mul_smul, ← VecSpace.mul_smul, R.mul_comm]
  bound := by
    rcases f.bound with ⟨Cf, hCf, hf⟩
    refine ⟨R.abs a * Cf, R.mul_nonneg (R.abs_nonneg a) hCf, fun x => ?_⟩
    rw [NormedSpace.norm_smul, R.mul_assoc]
    exact R.mul_le_mul_of_nonneg_left (R.abs_nonneg a) (hf x)

instance blmVecSpace (X Y : Type) [NormedSpace X] [NormedSpace Y] : VecSpace (BoundedLinearMap X Y) where
  zero := blmZero
  add := blmAdd
  neg := blmNeg
  smul := blmSmul
  add_comm f g := ext fun x => VecSpace.add_comm _ _
  add_assoc f g h := ext fun x => VecSpace.add_assoc _ _ _
  add_zero f := ext fun x => VecSpace.add_zero _
  add_neg f := ext fun x => VecSpace.add_neg _
  smul_add a f g := ext fun x => VecSpace.smul_add _ _ _
  add_smul a b f := ext fun x => VecSpace.add_smul _ _ _
  mul_smul a b f := ext fun x => VecSpace.mul_smul _ _ _
  one_smul f := ext fun x => VecSpace.one_smul _

noncomputable instance blmNormedSpace (X Y : Type) [NormedSpace X] [NormedSpace Y] :
    NormedSpace (BoundedLinearMap X Y) where
  norm := opNorm
  norm_nonneg := opNorm_nonneg
  norm_eq_zero f := by
    constructor
    · intro h
      apply ext; intro x
      have hle := le_opNorm f x
      rw [h, R.zero_mul] at hle
      exact (NormedSpace.norm_eq_zero (f.toFun x)).mp (R.le_antisymm hle (NormedSpace.norm_nonneg _))
    · rintro rfl
      apply R.le_antisymm _ (opNorm_nonneg _)
      exact opNorm_le _ (R.le_refl 0) (fun _ => by change NormedSpace.norm (VecSpace.zero : Y) ≤ _; rw [norm_zero, R.zero_mul]; exact R.le_refl 0)
  norm_smul a f := by
    apply R.le_antisymm
    · exact opNorm_le _ (R.mul_nonneg (R.abs_nonneg a) (opNorm_nonneg f)) fun x => by
        show NormedSpace.norm (VecSpace.smul a (f.toFun x)) ≤ _
        rw [NormedSpace.norm_smul, R.mul_assoc]
        exact R.mul_le_mul_of_nonneg_left (R.abs_nonneg a) (le_opNorm f x)
    · by_cases ha : a = 0
      · subst ha; rw [R.abs_zero, R.zero_mul]; exact opNorm_nonneg _
      · have hpos : 0 < R.abs a := by
          rcases R.abs_nonneg a with h | h
          · exact h
          · exact False.elim (ha (R.abs_eq_zero_iff.mp h.symm))
        have hle : opNorm f ≤ R.inv (R.abs a) * opNorm (blmSmul a f) := by
          apply opNorm_le _ (R.mul_nonneg (R.le_of_lt (R.inv_pos hpos)) (opNorm_nonneg _))
          intro x
          have h1 := le_opNorm (blmSmul a f) x
          show NormedSpace.norm (f.toFun x) ≤ _
          change NormedSpace.norm (VecSpace.smul a (f.toFun x)) ≤ _ at h1
          rw [NormedSpace.norm_smul] at h1
          have h2 := R.mul_le_mul_of_nonneg_left (R.le_of_lt (R.inv_pos hpos)) h1
          have hne : R.abs a ≠ 0 := fun h => R.lt_irrefl 0 (h ▸ hpos)
          rw [← R.mul_assoc, R.inv_mul_cancel hne, R.one_mul, ← R.mul_assoc] at h2
          exact h2
        have hmul := R.mul_le_mul_of_nonneg_left (R.le_of_lt hpos) hle
        have hne : R.abs a ≠ 0 := fun h => R.lt_irrefl 0 (h ▸ hpos)
        rw [← R.mul_assoc, R.mul_inv_cancel hne, R.one_mul] at hmul
        exact hmul
  norm_add f g := opNorm_le _ (by have := R.add_le_add (opNorm_nonneg f) (opNorm_nonneg g); rwa [R.add_zero] at this) fun x => by
    show NormedSpace.norm (VecSpace.add (f.toFun x) (g.toFun x)) ≤ _
    rw [R.right_distrib]
    exact R.le_trans (NormedSpace.norm_add _ _) (R.add_le_add (le_opNorm f x) (le_opNorm g x))

-- Dual space Dual X := BoundedLinearMap X R, and proof that Dual X is a BanachSpace!
abbrev Dual (X : Type) [NormedSpace X] : Type := BoundedLinearMap X R

noncomputable instance dualBanachSpace (X : Type) [NormedSpace X] : BanachSpace (Dual X) where
  complete := by
    intro s hs
    -- For each x, (s n).toFun x is Cauchy in R, hence converges!
    have hpt : ∀ x : X, ∃ r : R, Tendsto (fun n => (s n).toFun x) r := by
      intro x
      apply BanachSpace.complete
      intro eps heps
      rcases NormedSpace.norm_nonneg x with hxpos | hx0
      · let d := eps * R.inv (NormedSpace.norm x)
        have hd : 0 < d := R.mul_pos heps (R.inv_pos hxpos)
        rcases hs d hd with ⟨N, hN⟩
        refine ⟨N, fun m n hm hn => ?_⟩
        have hle := le_opNorm (vsub (s m) (s n)) x
        have hlt := hN m n hm hn
        have hne : NormedSpace.norm x ≠ 0 := fun h => R.lt_irrefl 0 (h ▸ hxpos)
        have hmul := R.mul_lt_mul_of_pos_left hxpos hlt
        rw [R.mul_comm (NormedSpace.norm x) d] at hmul
        have hsimp : d * NormedSpace.norm x = eps := by
          show (eps * R.inv (NormedSpace.norm x)) * NormedSpace.norm x = eps
          rw [R.mul_assoc, R.inv_mul_cancel hne, R.mul_one]
        rw [hsimp, R.mul_comm (NormedSpace.norm x)] at hmul
        exact R.lt_of_le_of_lt hle hmul
      · have hx : x = VecSpace.zero := (NormedSpace.norm_eq_zero x).mp hx0.symm
        refine ⟨0, fun m n _ _ => ?_⟩
        show R.abs ((s m).toFun x - (s n).toFun x) < eps
        rw [hx, map_zero, map_zero]
        show R.abs (0 - 0) < eps
        rw [R.sub_self, R.abs_zero]; exact heps
    let limFun : X → R := fun x => Classical.choose (hpt x)
    have hlim : ∀ x : X, Tendsto (fun n => (s n).toFun x) (limFun x) := fun x => Classical.choose_spec (hpt x)
    -- Boundedness of opNorm (s n)
    rcases hs 1 R.zero_lt_one with ⟨N0, hN0⟩
    have hbdd_n : ∀ n, N0 ≤ n → opNorm (s n) ≤ opNorm (s N0) + 1 := by
      intro n hn
      have h1 := norm_sub_le (s n) (s N0) VecSpace.zero
      have hsn : vsub (s n) VecSpace.zero = s n := by unfold vsub; rw [vneg_eq_neg_one_smul, vsmul_zero, VecSpace.add_zero]
      have hsN : vsub (s N0) VecSpace.zero = s N0 := by unfold vsub; rw [vneg_eq_neg_one_smul, vsmul_zero, VecSpace.add_zero]
      rw [hsn, hsN] at h1
      have hlt : opNorm (vsub (s n) (s N0)) < 1 := hN0 n N0 hn (Nat.le_refl N0)
      rw [R.add_comm (opNorm (s N0)) 1]
      exact R.le_trans h1 (R.add_le_add (R.le_of_lt hlt) (R.le_refl _))
    let f : Dual X := {
      toFun := limFun
      map_add := fun x₁ x₂ => by
        apply R.eq_of_abs_le_all_pos; intro eps heps
        let h3 := eps * R.inv (1 + 1 + 1)
        have h3pos : (0 : R) < 1 + 1 + 1 := by
          have h2 : (0 : R) < 1 + 1 := by have := R.add_lt_add R.zero_lt_one R.zero_lt_one; rwa [R.add_zero] at this
          have := R.add_lt_add h2 R.zero_lt_one; rwa [R.add_zero] at this
        have hh3 : 0 < h3 := R.mul_pos heps (R.inv_pos h3pos)
        rcases hlim (VecSpace.add x₁ x₂) h3 hh3 with ⟨N1, hN1⟩
        rcases hlim x₁ h3 hh3 with ⟨N2, hN2⟩
        rcases hlim x₂ h3 hh3 with ⟨N3, hN3⟩
        let N := Nat.max N1 (Nat.max N2 N3)
        have ha := hN1 N (Nat.le_max_left _ _)
        have hb := hN2 N (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
        have hc := hN3 N (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
        show R.abs (limFun (VecSpace.add x₁ x₂) - (limFun x₁ + limFun x₂)) ≤ eps
        have heq : limFun (VecSpace.add x₁ x₂) - (limFun x₁ + limFun x₂) =
            (limFun (VecSpace.add x₁ x₂) - (s N).toFun (VecSpace.add x₁ x₂)) +
            (((s N).toFun x₁ - limFun x₁) + ((s N).toFun x₂ - limFun x₂)) := by
          have hadd : (s N).toFun (VecSpace.add x₁ x₂) = (s N).toFun x₁ + (s N).toFun x₂ := (s N).map_add x₁ x₂
          rw [hadd]
          simp only [R.sub_eq_add_neg, R.neg_add_distrib]
          calc limFun (VecSpace.add x₁ x₂) + (-limFun x₁ + -limFun x₂)
              = (limFun (VecSpace.add x₁ x₂) + (-limFun x₁ + -limFun x₂)) +
                ((-(s N).toFun x₁ + (s N).toFun x₁) + (-(s N).toFun x₂ + (s N).toFun x₂)) := by
                rw [R.neg_add, R.neg_add, R.add_zero, R.add_zero]
            _ = (limFun (VecSpace.add x₁ x₂) + (-(s N).toFun x₁ + -(s N).toFun x₂)) +
                (((s N).toFun x₁ + -limFun x₁) + ((s N).toFun x₂ + -limFun x₂)) := by
                simp only [R.add_assoc, R.add_left_comm, R.add_comm]
        rw [heq]
        have htri : R.abs ((limFun (VecSpace.add x₁ x₂) - (s N).toFun (VecSpace.add x₁ x₂)) +
            (((s N).toFun x₁ - limFun x₁) + ((s N).toFun x₂ - limFun x₂))) ≤
            R.abs (limFun (VecSpace.add x₁ x₂) - (s N).toFun (VecSpace.add x₁ x₂)) +
            (R.abs ((s N).toFun x₁ - limFun x₁) + R.abs ((s N).toFun x₂ - limFun x₂)) :=
          R.le_trans (R.abs_add _ _) (R.add_le_add (R.le_refl _) (R.abs_add _ _))
        have hcomm : R.abs (limFun (VecSpace.add x₁ x₂) - (s N).toFun (VecSpace.add x₁ x₂)) =
                     R.abs ((s N).toFun (VecSpace.add x₁ x₂) - limFun (VecSpace.add x₁ x₂)) := by
          rw [← R.abs_neg]
          congr 1; simp only [R.sub_eq_add_neg, R.neg_add_distrib, R.neg_neg, R.add_comm]
        rw [hcomm] at htri
        have hsum : h3 + (h3 + h3) = eps := by
          have h3ne : (1 : R) + 1 + 1 ≠ 0 := fun h => R.lt_irrefl 0 (h ▸ h3pos)
          rw [← R.add_assoc]
          calc h3 + h3 + h3 = (h3 * 1 + h3 * 1) + h3 * 1 := by rw [R.mul_one]
            _ = h3 * (1 + 1) + h3 * 1 := by rw [← R.left_distrib]
            _ = h3 * (1 + 1 + 1) := (R.left_distrib h3 (1 + 1) 1).symm
            _ = eps * (R.inv (1 + 1 + 1) * (1 + 1 + 1)) := R.mul_assoc _ _ _
            _ = eps := by rw [R.inv_mul_cancel h3ne, R.mul_one]
        exact R.le_trans htri (by rw [← hsum]; exact R.add_le_add (R.le_of_lt ha) (R.add_le_add (R.le_of_lt hb) (R.le_of_lt hc)))
      map_smul := fun a x => by
        apply R.eq_of_abs_le_all_pos; intro eps heps
        let h2 := eps * R.inv (1 + 1)
        have hh2 : 0 < h2 := R.half_pos heps
        rcases hlim (VecSpace.smul a x) h2 hh2 with ⟨N1, hN1⟩
        let d := h2 * R.inv (R.abs a + 1)
        have ha1 : 0 < R.abs a + 1 := by
          have h := R.add_lt_add_left (R.abs a) R.zero_lt_one; rw [R.add_zero] at h
          exact R.lt_of_le_of_lt (R.abs_nonneg a) h
        have hd : 0 < d := R.mul_pos hh2 (R.inv_pos ha1)
        rcases hlim x d hd with ⟨N2, hN2⟩
        let N := Nat.max N1 N2
        have ha := hN1 N (Nat.le_max_left _ _)
        have hb := hN2 N (Nat.le_max_right _ _)
        show R.abs (limFun (VecSpace.smul a x) - a * limFun x) ≤ eps
        have heq : limFun (VecSpace.smul a x) - a * limFun x =
            (limFun (VecSpace.smul a x) - (s N).toFun (VecSpace.smul a x)) +
            a * ((s N).toFun x - limFun x) := by
          have hsm : (s N).toFun (VecSpace.smul a x) = a * (s N).toFun x := (s N).map_smul a x
          rw [hsm, R.sub_eq_add_neg ((s N).toFun x), R.left_distrib, R.mul_neg]
          simp only [R.sub_eq_add_neg]
          calc limFun (VecSpace.smul a x) + -(a * limFun x)
              = (limFun (VecSpace.smul a x) + -(a * limFun x)) + (-(a * (s N).toFun x) + a * (s N).toFun x) := by
                rw [R.neg_add, R.add_zero]
            _ = (limFun (VecSpace.smul a x) + -(a * (s N).toFun x)) + (a * (s N).toFun x + -(a * limFun x)) := by
                simp only [R.add_assoc, R.add_left_comm, R.add_comm]
        rw [heq]
        have htri := R.abs_add (limFun (VecSpace.smul a x) - (s N).toFun (VecSpace.smul a x))
                               (a * ((s N).toFun x - limFun x))
        have hcomm : R.abs (limFun (VecSpace.smul a x) - (s N).toFun (VecSpace.smul a x)) =
                     R.abs ((s N).toFun (VecSpace.smul a x) - limFun (VecSpace.smul a x)) := by
          rw [← R.abs_neg]; congr 1; simp only [R.sub_eq_add_neg, R.neg_add_distrib, R.neg_neg, R.add_comm]
        rw [hcomm, R.abs_mul] at htri
        have hb' : R.abs a * R.abs ((s N).toFun x - limFun x) ≤ h2 := by
          have h1 := R.mul_le_mul_of_nonneg_left (R.abs_nonneg a) (R.le_of_lt hb)
          have h2' : R.abs a * d ≤ (R.abs a + 1) * d :=
            R.mul_le_mul_of_nonneg_right (R.le_of_lt hd)
              (by simpa [R.add_zero] using R.add_le_add_left (R.abs a) (R.le_of_lt R.zero_lt_one))
          have hne : R.abs a + 1 ≠ 0 := fun h => R.lt_irrefl 0 (h ▸ ha1)
          have h3' : (R.abs a + 1) * d = h2 := by
            show (R.abs a + 1) * (h2 * R.inv (R.abs a + 1)) = h2
            rw [R.mul_comm h2, ← R.mul_assoc, R.mul_inv_cancel hne, R.one_mul]
          exact R.le_trans h1 (h3' ▸ h2')
        exact R.le_trans htri (by rw [← R.half_add_half eps]; exact R.add_le_add (R.le_of_lt ha) hb')
      bound := by
        refine ⟨opNorm (s N0) + 1, by
          have h := R.add_le_add (opNorm_nonneg (s N0)) (R.le_of_lt R.zero_lt_one); rwa [R.add_zero] at h,
          fun x => ?_⟩
        apply R.le_of_forall_pos_le_add; intro eps heps
        rcases hlim x eps heps with ⟨N1, hN1⟩
        let N := Nat.max N0 N1
        have h1 := hN1 N (Nat.le_max_right _ _)
        have h2 : limFun x = (limFun x - (s N).toFun x) + (s N).toFun x := by
          rw [R.sub_eq_add_neg, R.add_assoc, R.neg_add, R.add_zero]
        have h3 : R.abs (limFun x) ≤ R.abs (limFun x - (s N).toFun x) + R.abs ((s N).toFun x) := by
          have := R.abs_add (limFun x - (s N).toFun x) ((s N).toFun x); rwa [← h2] at this
        have hcomm : R.abs (limFun x - (s N).toFun x) = R.abs ((s N).toFun x - limFun x) := by
          rw [← R.abs_neg]; congr 1; simp only [R.sub_eq_add_neg, R.neg_add_distrib, R.neg_neg, R.add_comm]
        rw [hcomm] at h3
        have h4 : R.abs ((s N).toFun x) ≤ (opNorm (s N0) + 1) * NormedSpace.norm x :=
          R.le_trans (le_opNorm (s N) x) (R.mul_le_mul_of_nonneg_right (NormedSpace.norm_nonneg x) (hbdd_n N (Nat.le_max_left _ _)))
        rw [R.add_comm ((opNorm (s N0) + 1) * NormedSpace.norm x) eps]
        exact R.le_trans h3 (R.add_le_add (R.le_of_lt h1) h4)
    }
    refine ⟨f, fun eps heps => ?_⟩
    let h2 := eps * R.inv (1 + 1)
    have hh2 : 0 < h2 := R.half_pos heps
    rcases hs h2 hh2 with ⟨N, hN⟩
    refine ⟨N, fun n hn => ?_⟩
    have hle : opNorm (vsub (s n) f) ≤ h2 := by
      apply opNorm_le _ (R.le_of_lt hh2)
      intro x
      show R.abs ((s n).toFun x - limFun x) ≤ h2 * NormedSpace.norm x
      apply R.le_of_forall_pos_le_add; intro d hd
      rcases hlim x d hd with ⟨M1, hM1⟩
      let M := Nat.max N M1
      have h1 := hM1 M (Nat.le_max_right _ _)
      have h2' := le_opNorm (vsub (s n) (s M)) x
      have h3' := hN n M hn (Nat.le_max_left _ _)
      have h4' : R.abs ((s n).toFun x - (s M).toFun x) ≤ h2 * NormedSpace.norm x :=
        R.le_trans h2' (R.mul_le_mul_of_nonneg_right (NormedSpace.norm_nonneg x) (R.le_of_lt h3'))
      have hsplit : (s n).toFun x - limFun x = ((s n).toFun x - (s M).toFun x) + ((s M).toFun x - limFun x) := by
        simp only [R.sub_eq_add_neg]
        calc (s n).toFun x + -limFun x
            = ((s n).toFun x + -limFun x) + (-(s M).toFun x + (s M).toFun x) := by rw [R.neg_add, R.add_zero]
          _ = ((s n).toFun x + -(s M).toFun x) + ((s M).toFun x + -limFun x) := by
              simp only [R.add_assoc, R.add_left_comm, R.add_comm]
      rw [hsplit]
      exact R.le_trans (R.abs_add _ _) (R.add_le_add h4' (R.le_of_lt h1))
    have hh2_lt : h2 < eps := by
      rw [← R.half_add_half eps]
      have := R.add_lt_add_left h2 hh2; rwa [R.add_zero] at this
    exact R.lt_of_le_of_lt hle hh2_lt

theorem dual_map_zero {X : Type} [NormedSpace X] (f : BoundedLinearMap.Dual X) :
    f.toFun VecSpace.zero = 0 := BoundedLinearMap.map_zero f

theorem dual_map_add {X : Type} [NormedSpace X] (f : BoundedLinearMap.Dual X) (x y : X) :
    f.toFun (VecSpace.add x y) = f.toFun x + f.toFun y := f.map_add x y

theorem dual_map_smul {X : Type} [NormedSpace X] (f : BoundedLinearMap.Dual X) (a : R) (x : X) :
    f.toFun (VecSpace.smul a x) = a * f.toFun x := f.map_smul a x

end BoundedLinearMap

-- Finite-rank bounded linear operators
def IsFiniteRank {X Y : Type} [NormedSpace X] [NormedSpace Y] (S : BoundedLinearMap X Y) : Prop :=
  ∃ (m : Nat) (gs : Nat → BoundedLinearMap.Dual X) (ys : Nat → Y),
    ∀ x : X, S.toFun x = vecFinSum m (fun i => VecSpace.smul ((gs i).toFun x) (ys i))

-- ============================================================================
-- SECTION 4B: ZORN'S LEMMA AND HAHN-BANACH THEOREM
-- ============================================================================

-- Zorn's Lemma (for partial orders where every chain has an upper bound)
section Zorn

variable {α : Type} (le : α → α → Prop)
  (hle_refl : ∀ x, le x x)
  (hle_trans : ∀ x y z, le x y → le y z → le x z)
  (hle_antisymm : ∀ x y, le x y → le y x → x = y)

def IsChain (C : α → Prop) : Prop :=
  ∀ x y, C x → C y → le x y ∨ le y x

-- Standard Bourbaki-Witt / tower proof of Zorn's Lemma!
theorem zorn_lemma
    {α : Type} (le : α → α → Prop)
    (hle_refl : ∀ x, le x x)
    (hle_trans : ∀ x y z, le x y → le y z → le x z)
    (hle_antisymm : ∀ x y, le x y → le y x → x = y)
    (hchain : ∀ C : α → Prop, IsChain le C → ∃ u, ∀ x, C x → le x u) :
    ∃ m : α, ∀ x, le m x → x = m := by
  apply Classical.byContradiction
  intro hnomax
  -- Every x has a strictly greater element!
  have hstrict : ∀ x : α, ∃ y : α, le x y ∧ y ≠ x := fun x =>
    Classical.byContradiction fun h => hnomax ⟨x, fun y hxy =>
      Classical.byContradiction fun hne => h ⟨y, hxy, hne⟩⟩
  -- For any chain C, let sup C be an upper bound, and next C be strictly above sup C!
  let next : (α → Prop) → α := fun C =>
    @dite _ (IsChain le C) (Classical.propDecidable _)
      (fun hC => Classical.choose (hstrict (Classical.choose (hchain C hC))))
      (fun _ => Classical.choose (hchain (fun _ => False) (fun _ _ h => False.elim h)))
  have hnext_gt : ∀ (C : α → Prop) (hC : IsChain le C),
      (∀ x, C x → le x (next C)) ∧ ¬ C (next C) := by
    intro C hC
    have hdef : next C = Classical.choose (hstrict (Classical.choose (hchain C hC))) :=
      dite_eq_left hC
    rw [hdef]
    let u := Classical.choose (hchain C hC)
    have hu : ∀ x, C x → le x u := Classical.choose_spec (hchain C hC)
    have hv := Classical.choose_spec (hstrict u)
    refine ⟨fun x hx => hle_trans x u _ (hu x hx) hv.1, fun hmem => ?_⟩
    exact hv.2 (hle_antisymm _ u (hu _ hmem) hv.1)
  -- Call a chain C "good" (a tower / well-ordered segment) if:
  -- For every initial segment I of C with I ≠ C, next I ∈ C and next I is the least element of C \ I.
  -- Even cleaner: Bourbaki-Witt on the collection of all chains ordered by end-extension!
  let IsInitSeg (A B : α → Prop) : Prop :=
    (∀ x, A x → B x) ∧ (∀ x y, B x → A y → le x y → A x)
  let Tower (C : α → Prop) : Prop :=
    ∀ P : (α → Prop) → Prop,
      (∀ D, P D → IsChain le D → P (fun x => D x ∨ x = next D)) →
      (∀ F : (α → Prop) → Prop, (∀ D, F D → P D) →
        (∀ D₁ D₂, F D₁ → F D₂ → IsInitSeg D₁ D₂ ∨ IsInitSeg D₂ D₁) →
        P (fun x => ∃ D, F D ∧ D x)) →
      P C
  -- Wait: use the standard 30-line comparability lemma for towers!
  -- Every tower is a chain:
  have tower_chain : ∀ C, Tower C → IsChain le C := by
    intro C hC
    apply hC (IsChain le)
    · intro D hD _ x y hx hy
      rcases hx with hx | rfl
      · rcases hy with hy | rfl
        · exact hD x y hx hy
        · exact Or.inl ((hnext_gt D hD).1 x hx)
      · rcases hy with hy | rfl
        · exact Or.inr ((hnext_gt D hD).1 y hy)
        · exact Or.inl (hle_refl _)
    · intro F hF hcomp x y ⟨D₁, hD₁, hx⟩ ⟨D₂, hD₂, hy⟩
      rcases hcomp D₁ D₂ hD₁ hD₂ with h12 | h21
      · exact hF D₂ hD₂ x y (h12.1 x hx) hy
      · exact hF D₁ hD₁ x y hx (h21.1 y hy)
  -- Key comparability: for any two towers C, D, either IsInitSeg C D or IsInitSeg D C!
  -- Call a tower C "comparable" if ∀ D, Tower D → IsInitSeg C D ∨ IsInitSeg D C.
  -- Prove by Tower induction on C that every tower is comparable!
  have tower_step : ∀ C, Tower C → Tower (fun x => C x ∨ x = next C) := by
    intro C hC P hstep hunion
    exact hstep C (hC P hstep hunion) (tower_chain C hC)
  have tower_union : ∀ F : (α → Prop) → Prop, (∀ D, F D → Tower D) →
      (∀ D₁ D₂, F D₁ → F D₂ → IsInitSeg D₁ D₂ ∨ IsInitSeg D₂ D₁) →
      Tower (fun x => ∃ D, F D ∧ D x) := by
    intro F hF hcomp P hstep hunion
    exact hunion F (fun D hD => hF D hD P hstep hunion) hcomp
  have tower_comp : ∀ C, Tower C → ∀ D, Tower D → IsInitSeg C D ∨ IsInitSeg D C := by
    intro C hC
    -- Induct on C using P(C) := ∀ D, Tower D → IsInitSeg C D ∨ IsInitSeg D C!
    apply hC (fun C => ∀ D, Tower D → IsInitSeg C D ∨ IsInitSeg D C)
    · -- Step case: assume C is comparable with all towers; prove C⁺ = C ∪ {next C} is too!
      intro C hC_comp hC_ch D hD
      -- Prove by Tower induction on D that IsInitSeg D C ∨ IsInitSeg C⁺ D!
      let C' : α → Prop := fun x => C x ∨ x = next C
      have hsub : Tower D ∧ (IsInitSeg D C ∨ IsInitSeg C' D) := by
        apply hD (fun D => Tower D ∧ (IsInitSeg D C ∨ IsInitSeg C' D))
        · intro E ⟨hEt, hE⟩ hE_ch
          refine ⟨tower_step E hEt, ?_⟩
          rcases hE with hEC | hC'E
          · by_cases hEq : ∀ x, C x → E x
            · have hEC_eq : E = C := funext fun x => propext ⟨hEC.1 x, hEq x⟩
              right; rw [hEC_eq]
              exact ⟨fun _ h => h, fun _ _ hx _ _ => hx⟩
            · -- E ⊂ C strictly! Apply hC_comp to E⁺!
              have hE't : Tower (fun x => E x ∨ x = next E) := tower_step E hEt
              rcases hC_comp (fun x => E x ∨ x = next E) hE't with hCE' | hE'C
              · -- C ⊆init E⁺ = E ∪ {next E}, and E ⊂ C strictly, so next E ∈ C and C = E⁺!
                have hnextC : C (next E) := by
                  apply Classical.byContradiction
                  intro hnot
                  apply hEq; intro x hx
                  rcases hCE'.1 x hx with hxE | rfl
                  · exact hxE
                  · exact False.elim (hnot hx)
                left
                refine ⟨fun x hx => ?_, fun x y hx hy hxy => ?_⟩
                · rcases hx with hx | rfl
                  · exact hEC.1 x hx
                  · exact hnextC
                · exact hCE'.1 x hx
              · left; exact hE'C
          · right
            refine ⟨fun x hx => Or.inl (hC'E.1 x hx), fun x y hx hy hxy => ?_⟩
            rcases hx with hx | rfl
            · exact hC'E.2 x y hx hy hxy
            · exfalso
              have hle := (hnext_gt E hE_ch).1 y (hC'E.1 y hy)
              have heq := hle_antisymm (next E) y hxy hle
              exact (hnext_gt E hE_ch).2 (heq ▸ hC'E.1 y hy)
        · intro F hF hcomp
          refine ⟨tower_union F (fun D hFD => (hF D hFD).1) hcomp, ?_⟩
          by_cases hex : ∃ E, F E ∧ IsInitSeg C' E
          · rcases hex with ⟨E, hFE, hC'E⟩
            right
            refine ⟨fun x hx => ⟨E, hFE, hC'E.1 x hx⟩, fun x y ⟨E', hFE', hx⟩ hy hxy => ?_⟩
            rcases hcomp E E' hFE hFE' with h12 | h21
            · have hC'E' : IsInitSeg C' E' :=
                ⟨fun z hz => h12.1 z (hC'E.1 z hz),
                 fun a b ha hb hab => hC'E.2 a b (h12.2 a b ha (hC'E.1 b hb) hab) hb hab⟩
              exact hC'E'.2 x y hx hy hxy
            · exact hC'E.2 x y (h21.1 x hx) hy hxy
          · left
            have hall : ∀ E, F E → IsInitSeg E C := fun E hFE =>
              (hF E hFE).2.resolve_right (fun h => hex ⟨E, hFE, h⟩)
            refine ⟨fun x ⟨E, hFE, hx⟩ => (hall E hFE).1 x hx, fun x y hx ⟨E, hFE, hy⟩ hxy => ?_⟩
            exact ⟨E, hFE, (hall E hFE).2 x y hx hy hxy⟩
      rcases hsub.2 with hDC | hC'D
      · right
        refine ⟨fun x hx => Or.inl (hDC.1 x hx), fun x y hx hy hxy => ?_⟩
        rcases hx with hx | rfl
        · exact hDC.2 x y hx hy hxy
        · exfalso
          have hle := (hnext_gt C hC_ch).1 y (hDC.1 y hy)
          have heq := hle_antisymm (next C) y hxy hle
          exact (hnext_gt C hC_ch).2 (heq ▸ hDC.1 y hy)
      · left; exact hC'D
    · -- Union case: if every D ∈ F is comparable with all towers, so is ⋃ F!
      intro F hF hcomp D hD
      by_cases hex : ∃ E, F E ∧ IsInitSeg D E
      · rcases hex with ⟨E, hFE, hDE⟩
        right
        refine ⟨fun x hx => ⟨E, hFE, hDE.1 x hx⟩, fun x y ⟨E', hFE', hx⟩ hy hxy => ?_⟩
        rcases hcomp E E' hFE hFE' with h12 | h21
        · exact hDE.2 x y (h12.2 x y hx (hDE.1 y hy) hxy) hy hxy
        · exact hDE.2 x y (h21.1 x hx) hy hxy
      · left
        have hall : ∀ E, F E → IsInitSeg E D := fun E hFE =>
          (hF E hFE D hD).resolve_right (fun h => hex ⟨E, hFE, h⟩)
        refine ⟨fun x ⟨E, hFE, hx⟩ => (hall E hFE).1 x hx, fun x y hx ⟨E, hFE, hy⟩ hxy => ?_⟩
        exact ⟨E, hFE, (hall E hFE).2 x y hx hy hxy⟩
  -- Now take the union U of ALL towers!
  let U : α → Prop := fun x => ∃ C, Tower C ∧ C x
  have hU_tower : Tower U := tower_union Tower (fun _ h => h) (fun C D hC hD => tower_comp C hC D hD)
  have hU_ch : IsChain le U := tower_chain U hU_tower
  have hU'_tower : Tower (fun x => U x ∨ x = next U) := tower_step U hU_tower
  -- next U ∈ U⁺ ⊆ U, contradicting ¬ U (next U)!
  have hmem : U (next U) := ⟨fun x => U x ∨ x = next U, hU'_tower, Or.inr rfl⟩
  exact (hnext_gt U hU_ch).2 hmem

end Zorn

-- ============================================================================
-- SECTION 4C: HAHN-BANACH THEOREM (ANALYTIC FORM + NORMED COROLLARIES)
-- ============================================================================

structure Subspace (V : Type) [VecSpace V] where
  mem : V → Prop
  zero_mem : mem VecSpace.zero
  add_mem : ∀ {x y}, mem x → mem y → mem (VecSpace.add x y)
  smul_mem : ∀ (a : R) {x}, mem x → mem (VecSpace.smul a x)

structure Sublinear (V : Type) [VecSpace V] where
  p : V → R
  subadd : ∀ x y, p (VecSpace.add x y) ≤ p x + p y
  pos_hom : ∀ (a : R) (x : V), 0 ≤ a → p (VecSpace.smul a x) = a * p x

-- Partial extension (W, f) dominated by p
structure PartialExt (V : Type) [VecSpace V] (P : Sublinear V) where
  W : Subspace V
  f : V → R
  map_add : ∀ {x y}, W.mem x → W.mem y → f (VecSpace.add x y) = f x + f y
  map_smul : ∀ (a : R) {x}, W.mem x → f (VecSpace.smul a x) = a * f x
  dom : ∀ {x}, W.mem x → f x ≤ P.p x

-- One-step extension of (W, f) by a vector x0 ∉ W!
theorem hahn_banach_step {V : Type} [VecSpace V] (P : Sublinear V)
    (e : PartialExt V P) (x0 : V) (hx0 : ¬ e.W.mem x0) :
    ∃ e' : PartialExt V P,
      (∀ x, e.W.mem x → e'.W.mem x ∧ e'.f x = e.f x) ∧ e'.W.mem x0 := by
  -- For all w1, w2 ∈ W: f(w1) + f(w2) = f(w1 + w2) ≤ p(w1 + w2) ≤ p(w1 - x0) + p(w2 + x0)
  -- hence f(w1) - p(w1 - x0) ≤ p(w2 + x0) - f(w2)!
  -- Let c := sSup { f(w) - p(w - x0) | w ∈ W }.
  let Lset : R → Prop := fun r => ∃ w : V, e.W.mem w ∧ r = e.f w - P.p (vsub w x0)
  have hLne : ∃ r, Lset r := ⟨e.f VecSpace.zero - P.p (vsub VecSpace.zero x0), VecSpace.zero, e.W.zero_mem, rfl⟩
  have hLle : ∀ w1 w2, e.W.mem w1 → e.W.mem w2 →
      e.f w1 - P.p (vsub w1 x0) ≤ P.p (VecSpace.add w2 x0) - e.f w2 := by
    intro w1 w2 hw1 hw2
    have h1 : e.f w1 + e.f w2 ≤ P.p (VecSpace.add w1 w2) := by
      rw [← e.map_add hw1 hw2]; exact e.dom (e.W.add_mem hw1 hw2)
    have h2 : VecSpace.add w1 w2 = VecSpace.add (vsub w1 x0) (VecSpace.add w2 x0) := by
      unfold vsub
      calc VecSpace.add w1 w2 = VecSpace.add w1 (VecSpace.add VecSpace.zero w2) := by rw [vzero_add]
        _ = VecSpace.add w1 (VecSpace.add (VecSpace.add (VecSpace.neg x0) x0) w2) := by rw [vneg_add]
        _ = VecSpace.add (VecSpace.add w1 (VecSpace.neg x0)) (VecSpace.add x0 w2) := by
            rw [VecSpace.add_assoc (VecSpace.neg x0) x0 w2, ← VecSpace.add_assoc w1 (VecSpace.neg x0)]
        _ = VecSpace.add (VecSpace.add w1 (VecSpace.neg x0)) (VecSpace.add w2 x0) := by rw [VecSpace.add_comm x0 w2]
    have h3 : e.f w1 + e.f w2 ≤ P.p (vsub w1 x0) + P.p (VecSpace.add w2 x0) :=
      R.le_trans h1 (by rw [h2]; exact P.subadd _ _)
    -- Rearrange: f w1 - p(w1 - x0) ≤ p(w2 + x0) - f w2
    have h4 := R.add_le_add_left (-P.p (vsub w1 x0) + -e.f w2) h3
    have hl : (-P.p (vsub w1 x0) + -e.f w2) + (e.f w1 + e.f w2) = e.f w1 - P.p (vsub w1 x0) := by
      rw [R.sub_eq_add_neg]
      calc (-P.p (vsub w1 x0) + -e.f w2) + (e.f w1 + e.f w2)
          = (e.f w1 + -P.p (vsub w1 x0)) + (-e.f w2 + e.f w2) := by simp only [R.add_assoc, R.add_left_comm, R.add_comm]
        _ = e.f w1 + -P.p (vsub w1 x0) := by rw [R.neg_add, R.add_zero]
    have hr : (-P.p (vsub w1 x0) + -e.f w2) + (P.p (vsub w1 x0) + P.p (VecSpace.add w2 x0)) =
              P.p (VecSpace.add w2 x0) - e.f w2 := by
      rw [R.sub_eq_add_neg]
      calc (-P.p (vsub w1 x0) + -e.f w2) + (P.p (vsub w1 x0) + P.p (VecSpace.add w2 x0))
          = (P.p (VecSpace.add w2 x0) + -e.f w2) + (-P.p (vsub w1 x0) + P.p (vsub w1 x0)) := by
            simp only [R.add_assoc, R.add_left_comm, R.add_comm]
        _ = P.p (VecSpace.add w2 x0) + -e.f w2 := by rw [R.neg_add, R.add_zero]
    rwa [hl, hr] at h4
  have hLbdd : ∃ M, ∀ r, Lset r → r ≤ M :=
    ⟨P.p (VecSpace.add VecSpace.zero x0) - e.f VecSpace.zero,
     fun r ⟨w1, hw1, hr⟩ => hr ▸ hLle w1 VecSpace.zero hw1 e.W.zero_mem⟩
  let c := R.sSup Lset hLne hLbdd
  have hc_ge : ∀ w, e.W.mem w → e.f w - P.p (vsub w x0) ≤ c :=
    fun w hw => R.le_sSup ⟨w, hw, rfl⟩
  have hc_le : ∀ w, e.W.mem w → c ≤ P.p (VecSpace.add w x0) - e.f w :=
    fun w hw => R.sSup_le fun r ⟨w1, hw1, hr⟩ => hr ▸ hLle w1 w hw1 hw
  -- Unique decomposition in W + R·x0:
  have huniq : ∀ w1 w2 (a1 a2 : R), e.W.mem w1 → e.W.mem w2 →
      VecSpace.add w1 (VecSpace.smul a1 x0) = VecSpace.add w2 (VecSpace.smul a2 x0) →
      w1 = w2 ∧ a1 = a2 := by
    intro w1 w2 a1 a2 hw1 hw2 heq
    have ha : a1 = a2 := by
      apply Classical.byContradiction; intro hne
      have hd : a1 - a2 ≠ 0 := fun h => hne (by
        calc a1 = (a1 - a2) + a2 := by rw [R.sub_eq_add_neg, R.add_assoc, R.neg_add, R.add_zero]
          _ = 0 + a2 := by rw [h]
          _ = a2 := R.zero_add a2)
      -- (a1 - a2) • x0 = w2 - w1 ∈ W ⇒ x0 ∈ W, contradiction!
      have hvec : VecSpace.smul (a1 - a2) x0 = vsub w2 w1 := by
        have h1 : VecSpace.add (VecSpace.add w1 (VecSpace.smul a1 x0)) (VecSpace.add (VecSpace.neg w1) (VecSpace.neg (VecSpace.smul a2 x0))) =
                  VecSpace.add (VecSpace.add w2 (VecSpace.smul a2 x0)) (VecSpace.add (VecSpace.neg w1) (VecSpace.neg (VecSpace.smul a2 x0))) :=
          congrArg (fun z => VecSpace.add z _) heq
        have hlc : ∀ u v z : V, VecSpace.add u (VecSpace.add v z) = VecSpace.add v (VecSpace.add u z) := fun u v z => by
          rw [← VecSpace.add_assoc, VecSpace.add_comm u v, VecSpace.add_assoc]
        have hl : VecSpace.add (VecSpace.add w1 (VecSpace.smul a1 x0)) (VecSpace.add (VecSpace.neg w1) (VecSpace.neg (VecSpace.smul a2 x0))) =
                  VecSpace.smul (a1 - a2) x0 := by
          calc VecSpace.add (VecSpace.add w1 (VecSpace.smul a1 x0)) (VecSpace.add (VecSpace.neg w1) (VecSpace.neg (VecSpace.smul a2 x0)))
              = VecSpace.add (VecSpace.add w1 (VecSpace.neg w1)) (VecSpace.add (VecSpace.smul a1 x0) (VecSpace.neg (VecSpace.smul a2 x0))) := by
                rw [VecSpace.add_assoc w1, hlc (VecSpace.smul a1 x0) (VecSpace.neg w1), ← VecSpace.add_assoc w1]
            _ = VecSpace.add (VecSpace.smul a1 x0) (VecSpace.smul (-a2) x0) := by
                rw [VecSpace.add_neg, vzero_add, vneg_eq_neg_one_smul, ← VecSpace.mul_smul, R.neg_mul, R.one_mul]
            _ = VecSpace.smul (a1 - a2) x0 := (VecSpace.add_smul a1 (-a2) x0).symm
        have hr : VecSpace.add (VecSpace.add w2 (VecSpace.smul a2 x0)) (VecSpace.add (VecSpace.neg w1) (VecSpace.neg (VecSpace.smul a2 x0))) =
                  vsub w2 w1 := by
          unfold vsub
          calc VecSpace.add (VecSpace.add w2 (VecSpace.smul a2 x0)) (VecSpace.add (VecSpace.neg w1) (VecSpace.neg (VecSpace.smul a2 x0)))
              = VecSpace.add (VecSpace.add w2 (VecSpace.neg w1)) (VecSpace.add (VecSpace.smul a2 x0) (VecSpace.neg (VecSpace.smul a2 x0))) := by
                rw [VecSpace.add_assoc w2, hlc (VecSpace.smul a2 x0) (VecSpace.neg w1), ← VecSpace.add_assoc w2]
            _ = VecSpace.add w2 (VecSpace.neg w1) := by rw [VecSpace.add_neg, VecSpace.add_zero]
        rw [hl, hr] at h1
        exact h1
      have hwsub : e.W.mem (vsub w2 w1) := by
        unfold vsub; rw [vneg_eq_neg_one_smul]; exact e.W.add_mem hw2 (e.W.smul_mem (-1) hw1)
      have hx0mem : e.W.mem x0 := by
        have h1 := e.W.smul_mem (R.inv (a1 - a2)) hwsub
        rw [← hvec, ← VecSpace.mul_smul, R.inv_mul_cancel hd, VecSpace.one_smul] at h1
        exact h1
      exact hx0 hx0mem
    refine ⟨?_, ha⟩
    subst ha
    have h1 := congrArg (fun z => VecSpace.add z (VecSpace.neg (VecSpace.smul a1 x0))) heq
    rw [VecSpace.add_assoc, VecSpace.add_neg, VecSpace.add_zero,
        VecSpace.add_assoc, VecSpace.add_neg, VecSpace.add_zero] at h1
    exact h1
  -- Define W' := W + R·x0 and f'(w + a•x0) := f(w) + a*c!
  let W' : Subspace V := {
    mem := fun x => ∃ w a, e.W.mem w ∧ x = VecSpace.add w (VecSpace.smul a x0)
    zero_mem := ⟨VecSpace.zero, 0, e.W.zero_mem, by rw [vzero_smul, VecSpace.add_zero]⟩
    add_mem := by
      rintro x y ⟨w1, a1, hw1, rfl⟩ ⟨w2, a2, hw2, rfl⟩
      refine ⟨VecSpace.add w1 w2, a1 + a2, e.W.add_mem hw1 hw2, ?_⟩
      rw [VecSpace.add_smul]
      have hlc : ∀ u v z : V, VecSpace.add u (VecSpace.add v z) = VecSpace.add v (VecSpace.add u z) := fun u v z => by
        rw [← VecSpace.add_assoc, VecSpace.add_comm u v, VecSpace.add_assoc]
      rw [VecSpace.add_assoc w1, hlc (VecSpace.smul a1 x0) w2, ← VecSpace.add_assoc w1]
    smul_mem := by
      rintro b x ⟨w, a, hw, rfl⟩
      exact ⟨VecSpace.smul b w, b * a, e.W.smul_mem b hw, by rw [VecSpace.smul_add, VecSpace.mul_smul]⟩
  }
  let f' : V → R := fun x =>
    @dite _ (W'.mem x) (Classical.propDecidable _)
      (fun hx =>
        let w := Classical.choose hx
        let a := Classical.choose (Classical.choose_spec hx)
        e.f w + a * c)
      (fun _ => 0)
  have hf'_eq : ∀ w a, e.W.mem w → f' (VecSpace.add w (VecSpace.smul a x0)) = e.f w + a * c := by
    intro w a hw
    have hmem : W'.mem (VecSpace.add w (VecSpace.smul a x0)) := ⟨w, a, hw, rfl⟩
    unfold f'; rw [dite_eq_left hmem]
    have hsp := Classical.choose_spec (Classical.choose_spec hmem)
    rcases huniq (Classical.choose hmem) w (Classical.choose (Classical.choose_spec hmem)) a hsp.1 hw hsp.2.symm with ⟨hw_eq, ha_eq⟩
    dsimp only
    have hEq : ∀ (u1 u2 : V) (v1 v2 : R), u1 = u2 → v1 = v2 → e.f u1 + v1 * c = e.f u2 + v2 * c := by
      rintro _ _ _ _ rfl rfl; rfl
    exact hEq _ _ _ _ hw_eq ha_eq
  refine ⟨{
    W := W'
    f := f'
    map_add := by
      rintro x y ⟨w1, a1, hw1, rfl⟩ ⟨w2, a2, hw2, rfl⟩
      have hadd : VecSpace.add (VecSpace.add w1 (VecSpace.smul a1 x0)) (VecSpace.add w2 (VecSpace.smul a2 x0)) =
                  VecSpace.add (VecSpace.add w1 w2) (VecSpace.smul (a1 + a2) x0) := by
        rw [VecSpace.add_smul]
        have hlc : ∀ u v z : V, VecSpace.add u (VecSpace.add v z) = VecSpace.add v (VecSpace.add u z) := fun u v z => by
          rw [← VecSpace.add_assoc, VecSpace.add_comm u v, VecSpace.add_assoc]
        rw [VecSpace.add_assoc w1, hlc (VecSpace.smul a1 x0) w2, ← VecSpace.add_assoc w1]
      rw [hadd, hf'_eq _ _ (e.W.add_mem hw1 hw2), hf'_eq w1 a1 hw1, hf'_eq w2 a2 hw2,
          e.map_add hw1 hw2, R.right_distrib]
      simp only [R.add_assoc, R.add_left_comm, R.add_comm]
    map_smul := by
      rintro b x ⟨w, a, hw, rfl⟩
      rw [VecSpace.smul_add, ← VecSpace.mul_smul, hf'_eq _ _ (e.W.smul_mem b hw),
          hf'_eq w a hw, e.map_smul b hw, R.left_distrib, R.mul_assoc]
    dom := by
      rintro x ⟨w, a, hw, rfl⟩
      rw [hf'_eq w a hw]
      rcases R.lt_trichotomy 0 a with hpos | rfl | hneg
      · -- a > 0: apply hc_le to w' = (1/a) • w!
        have ha_ne : a ≠ 0 := fun h => R.lt_irrefl 0 (h ▸ hpos)
        have hle := hc_le (VecSpace.smul (R.inv a) w) (e.W.smul_mem (R.inv a) hw)
        rw [e.map_smul (R.inv a) hw] at hle
        have hmul := R.mul_le_mul_of_nonneg_left (R.le_of_lt hpos) hle
        rw [R.sub_eq_add_neg, R.left_distrib, R.mul_neg, ← R.mul_assoc, R.mul_inv_cancel ha_ne, R.one_mul] at hmul
        have hp_eq : a * P.p (VecSpace.add (VecSpace.smul (R.inv a) w) x0) =
                     P.p (VecSpace.add w (VecSpace.smul a x0)) := by
          rw [← P.pos_hom a _ (R.le_of_lt hpos), VecSpace.smul_add, ← VecSpace.mul_smul,
              R.mul_inv_cancel ha_ne, VecSpace.one_smul]
        rw [hp_eq] at hmul
        have hadd := R.add_le_add_left (e.f w) hmul
        rw [R.add_comm (P.p _), ← R.add_assoc, R.add_neg, R.zero_add] at hadd
        exact hadd
      · rw [R.zero_mul, R.add_zero, vzero_smul, VecSpace.add_zero]; exact e.dom hw
      · -- a < 0: let b = -a > 0, apply hc_ge to w' = (1/b) • w!
        let b := -a
        have hb : 0 < b := by have := R.neg_lt_neg hneg; rwa [R.neg_zero] at this
        have hb_ne : b ≠ 0 := fun h => R.lt_irrefl 0 (h ▸ hb)
        have hge := hc_ge (VecSpace.smul (R.inv b) w) (e.W.smul_mem (R.inv b) hw)
        rw [e.map_smul (R.inv b) hw] at hge
        have hmul := R.mul_le_mul_of_nonneg_left (R.le_of_lt hb) hge
        rw [R.sub_eq_add_neg, R.left_distrib, R.mul_neg, ← R.mul_assoc, R.mul_inv_cancel hb_ne, R.one_mul] at hmul
        have hp_eq : b * P.p (vsub (VecSpace.smul (R.inv b) w) x0) =
                     P.p (VecSpace.add w (VecSpace.smul a x0)) := by
          rw [← P.pos_hom b _ (R.le_of_lt hb)]
          congr 1
          unfold vsub
          rw [VecSpace.smul_add, ← VecSpace.mul_smul, R.mul_inv_cancel hb_ne, VecSpace.one_smul,
              vneg_eq_neg_one_smul, ← VecSpace.mul_smul, R.mul_neg, R.mul_one]
          show VecSpace.add w (VecSpace.smul (-(-a)) x0) = VecSpace.add w (VecSpace.smul a x0)
          rw [R.neg_neg]
        rw [hp_eq] at hmul
        -- f w - p(w + a•x0) ≤ (-a)*c ⇒ f w + a*c ≤ p(w + a•x0)!
        have hadd := R.add_le_add_left (a * c + P.p (VecSpace.add w (VecSpace.smul a x0))) hmul
        have hl : (a * c + P.p (VecSpace.add w (VecSpace.smul a x0))) + (e.f w + -P.p (VecSpace.add w (VecSpace.smul a x0))) =
                  e.f w + a * c := by
          calc (a * c + P.p (VecSpace.add w (VecSpace.smul a x0))) + (e.f w + -P.p (VecSpace.add w (VecSpace.smul a x0)))
              = (e.f w + a * c) + (P.p (VecSpace.add w (VecSpace.smul a x0)) + -P.p (VecSpace.add w (VecSpace.smul a x0))) := by
                simp only [R.add_assoc, R.add_left_comm, R.add_comm]
            _ = e.f w + a * c := by rw [R.add_neg, R.add_zero]
        have hr : (a * c + P.p (VecSpace.add w (VecSpace.smul a x0))) + b * c =
                  P.p (VecSpace.add w (VecSpace.smul a x0)) := by
          show (a * c + P.p (VecSpace.add w (VecSpace.smul a x0))) + (-a) * c = _
          rw [R.neg_mul]
          calc (a * c + P.p (VecSpace.add w (VecSpace.smul a x0))) + -(a * c)
              = P.p (VecSpace.add w (VecSpace.smul a x0)) + (a * c + -(a * c)) := by
                simp only [R.add_assoc, R.add_left_comm, R.add_comm]
            _ = P.p (VecSpace.add w (VecSpace.smul a x0)) := by rw [R.add_neg, R.add_zero]
        rwa [hl, hr] at hadd
  }, ?_, ?_⟩
  · intro w hw
    refine ⟨⟨w, 0, hw, by rw [vzero_smul, VecSpace.add_zero]⟩, ?_⟩
    have h0 := hf'_eq w 0 hw
    rw [vzero_smul, VecSpace.add_zero, R.zero_mul, R.add_zero] at h0
    exact h0
  · exact ⟨VecSpace.zero, 1, e.W.zero_mem, by rw [VecSpace.one_smul, vzero_add]⟩

-- Analytic Hahn-Banach Extension Theorem!
theorem hahn_banach_sublinear {V : Type} [VecSpace V] (P : Sublinear V) (e0 : PartialExt V P) :
    ∃ F : V → R,
      (∀ x y, F (VecSpace.add x y) = F x + F y) ∧
      (∀ (a : R) x, F (VecSpace.smul a x) = a * F x) ∧
      (∀ x, F x ≤ P.p x) ∧
      (∀ x, e0.W.mem x → F x = e0.f x) := by
  -- Apply Zorn's Lemma to { e : PartialExt V P | e extends e0 }!
  let Ext : Type := { e : PartialExt V P // ∀ x, e0.W.mem x → e.W.mem x ∧ e.f x = e0.f x }
  let leExt : Ext → Ext → Prop := fun a b =>
    ∀ x, a.1.W.mem x → b.1.W.mem x ∧ b.1.f x = a.1.f x
  -- Quotient Ext by equivalence (same W and same f on W) so leExt is antisymmetric!
  let eqExt : Ext → Ext → Prop := fun a b => leExt a b ∧ leExt b a
  have heqv : Equivalence eqExt :=
    ⟨fun a => ⟨fun _ h => ⟨h, rfl⟩, fun _ h => ⟨h, rfl⟩⟩,
     fun h => ⟨h.2, h.1⟩,
     fun h1 h2 => ⟨fun x hx => ⟨(h2.1 x (h1.1 x hx).1).1, (h2.1 x (h1.1 x hx).1).2.trans (h1.1 x hx).2⟩,
                   fun x hx => ⟨(h1.2 x (h2.2 x hx).1).1, (h1.2 x (h2.2 x hx).1).2.trans (h2.2 x hx).2⟩⟩⟩
  let S : Setoid Ext := ⟨eqExt, heqv⟩
  let QExt : Type := Quotient S
  let leQ : QExt → QExt → Prop :=
    Quotient.lift₂ leExt fun a1 a2 b1 b2 ha hb => propext ⟨
      fun h x hx =>
        let h1 := ha.2 x hx
        let h2 := h x h1.1
        let h3 := hb.1 x h2.1
        ⟨h3.1, h3.2.trans (h2.2.trans h1.2)⟩,
      fun h x hx =>
        let h1 := ha.1 x hx
        let h2 := h x h1.1
        let h3 := hb.2 x h2.1
        ⟨h3.1, h3.2.trans (h2.2.trans h1.2)⟩⟩
  have hQ_refl : ∀ x : QExt, leQ x x := fun x => by
    induction x using Quotient.ind with | _ a => exact fun _ h => ⟨h, rfl⟩
  have hQ_trans : ∀ x y z : QExt, leQ x y → leQ y z → leQ x z := fun x y z h1 h2 => by
    induction x using Quotient.ind with | _ a =>
    induction y using Quotient.ind with | _ b =>
    induction z using Quotient.ind with | _ c =>
    intro v hv; exact ⟨(h2 v (h1 v hv).1).1, (h2 v (h1 v hv).1).2.trans (h1 v hv).2⟩
  have hQ_antisymm : ∀ x y : QExt, leQ x y → leQ y x → x = y := fun x y h1 h2 => by
    induction x using Quotient.ind with | _ a =>
    induction y using Quotient.ind with | _ b =>
    exact Quotient.sound ⟨h1, h2⟩
  have hchain : ∀ C : QExt → Prop, IsChain leQ C → ∃ u : QExt, ∀ x, C x → leQ x u := by
    intro C hC
    by_cases hne : ∃ c, C c
    · -- Union of all extensions in C!
      let WU : Subspace V := {
        mem := fun v => ∃ e : Ext, C (Quotient.mk S e) ∧ e.1.W.mem v
        zero_mem := by
          rcases hne with ⟨c, hc⟩
          induction c using Quotient.ind with | _ e =>
          exact ⟨e, hc, e.1.W.zero_mem⟩
        add_mem := by
          rintro x y ⟨e1, he1, hx⟩ ⟨e2, he2, hy⟩
          rcases hC (Quotient.mk S e1) (Quotient.mk S e2) he1 he2 with h12 | h21
          · exact ⟨e2, he2, e2.1.W.add_mem (h12 x hx).1 hy⟩
          · exact ⟨e1, he1, e1.1.W.add_mem hx (h21 y hy).1⟩
        smul_mem := by
          rintro a x ⟨e, he, hx⟩
          exact ⟨e, he, e.1.W.smul_mem a hx⟩
      }
      let fU : V → R := fun v =>
        @dite _ (WU.mem v) (Classical.propDecidable _)
          (fun hv => (Classical.choose hv).1.f v)
          (fun _ => 0)
      have hfU_eq : ∀ (e : Ext) (v : V), C (Quotient.mk S e) → e.1.W.mem v → fU v = e.1.f v := by
        intro e v he hv
        have hmem : WU.mem v := ⟨e, he, hv⟩
        unfold fU; rw [dite_eq_left hmem]
        let e' := Classical.choose hmem
        have he' := Classical.choose_spec hmem
        rcases hC (Quotient.mk S e) (Quotient.mk S e') he he'.1 with h12 | h21
        · exact (h12 v hv).2
        · exact (h21 v he'.2).2.symm
      let uExt : Ext := ⟨{
        W := WU
        f := fU
        map_add := by
          rintro x y ⟨e1, he1, hx⟩ ⟨e2, he2, hy⟩
          rcases hC (Quotient.mk S e1) (Quotient.mk S e2) he1 he2 with h12 | h21
          · rw [hfU_eq e2 _ he2 (e2.1.W.add_mem (h12 x hx).1 hy),
                hfU_eq e2 x he2 (h12 x hx).1, hfU_eq e2 y he2 hy]
            exact e2.1.map_add (h12 x hx).1 hy
          · rw [hfU_eq e1 _ he1 (e1.1.W.add_mem hx (h21 y hy).1),
                hfU_eq e1 x he1 hx, hfU_eq e1 y he1 (h21 y hy).1]
            exact e1.1.map_add hx (h21 y hy).1
        map_smul := by
          rintro a x ⟨e, he, hx⟩
          rw [hfU_eq e _ he (e.1.W.smul_mem a hx), hfU_eq e x he hx]
          exact e.1.map_smul a hx
        dom := by
          rintro x ⟨e, he, hx⟩
          rw [hfU_eq e x he hx]; exact e.1.dom hx
      }, fun v hv => by
        rcases hne with ⟨c, hc⟩
        induction c using Quotient.ind with | _ e =>
        have h1 := e.2 v hv
        exact ⟨⟨e, hc, h1.1⟩, (hfU_eq e v hc h1.1).trans h1.2⟩⟩
      refine ⟨Quotient.mk S uExt, fun x hx => ?_⟩
      induction x using Quotient.ind with | _ e =>
      intro v hv
      exact ⟨⟨e, hx, hv⟩, hfU_eq e v hx hv⟩
    · let baseExt : Ext := ⟨e0, fun _ h => ⟨h, rfl⟩⟩
      exact ⟨Quotient.mk S baseExt, fun x hx => False.elim (hne ⟨x, hx⟩)⟩
  rcases zorn_lemma leQ hQ_refl hQ_trans hQ_antisymm hchain with ⟨m, hm⟩
  induction m using Quotient.ind with | _ em =>
  have hfull : ∀ x : V, em.1.W.mem x := by
    intro x
    apply Classical.byContradiction; intro hnot
    rcases hahn_banach_step P em.1 x hnot with ⟨e', he', hxmem⟩
    let ext' : Ext := ⟨e', fun v hv => ⟨(he' v (em.2 v hv).1).1, (he' v (em.2 v hv).1).2.trans (em.2 v hv).2⟩⟩
    have hle : leQ (Quotient.mk S em) (Quotient.mk S ext') := he'
    have heq := hm (Quotient.mk S ext') hle
    have hback := (Quotient.exact heq).1
    exact hnot (hback x hxmem).1
  exact ⟨em.1.f,
    fun x y => em.1.map_add (hfull x) (hfull y),
    fun a x => em.1.map_smul a (hfull x),
    fun x => em.1.dom (hfull x),
    fun x hx => (em.2 x hx).2⟩

-- Corollary 1: Norm-preserving Hahn-Banach extension on a normed space!
theorem hahn_banach_normed {X : Type} [NormedSpace X] (W : Subspace X)
    (f : X → R) (C : R) (hC : 0 ≤ C)
    (hadd : ∀ {x y}, W.mem x → W.mem y → f (VecSpace.add x y) = f x + f y)
    (hsmul : ∀ (a : R) {x}, W.mem x → f (VecSpace.smul a x) = a * f x)
    (hbd : ∀ {x}, W.mem x → R.abs (f x) ≤ C * NormedSpace.norm x) :
    ∃ F : BoundedLinearMap.Dual X,
      BoundedLinearMap.opNorm F ≤ C ∧ ∀ x, W.mem x → F.toFun x = f x := by
  let P : Sublinear X := {
    p := fun x => C * NormedSpace.norm x
    subadd := fun x y => by
      rw [← R.left_distrib]
      exact R.mul_le_mul_of_nonneg_left hC (NormedSpace.norm_add x y)
    pos_hom := fun a x ha => by
      rw [NormedSpace.norm_smul, R.abs_of_nonneg ha, R.mul_left_comm]
  }
  let e0 : PartialExt X P := {
    W := W
    f := f
    map_add := hadd
    map_smul := hsmul
    dom := fun hx => R.le_trans (R.le_abs _) (hbd hx)
  }
  rcases hahn_banach_sublinear P e0 with ⟨F, hFadd, hFsmul, hFdom, hFext⟩
  have hFabs : ∀ x : X, R.abs (F x) ≤ C * NormedSpace.norm x := by
    intro x
    rw [R.abs_le_iff]
    refine ⟨?_, hFdom x⟩
    have hneg := hFdom (VecSpace.neg x)
    rw [vneg_eq_neg_one_smul, hFsmul (-1) x, R.neg_mul, R.one_mul, ← vneg_eq_neg_one_smul] at hneg
    change -F x ≤ C * NormedSpace.norm (VecSpace.neg x) at hneg
    rw [norm_neg] at hneg
    have h1 := R.neg_le_neg hneg
    rwa [R.neg_neg] at h1
  let FL : BoundedLinearMap.Dual X := {
    toFun := F
    map_add := hFadd
    map_smul := hFsmul
    bound := ⟨C, hC, hFabs⟩
  }
  exact ⟨FL, BoundedLinearMap.opNorm_le FL hC hFabs, hFext⟩

-- Corollary 2: Separation of a point x0 from a subspace W!
theorem hahn_banach_sep {X : Type} [NormedSpace X] (W : Subspace X) (x0 : X)
    (eps : R) (heps : 0 < eps) (hdist : ∀ w, W.mem w → eps ≤ NormedSpace.norm (vsub x0 w)) :
    ∃ F : BoundedLinearMap.Dual X,
      BoundedLinearMap.opNorm F ≤ 1 ∧ (∀ w, W.mem w → F.toFun w = 0) ∧ eps ≤ F.toFun x0 := by
  have hx0_not : ¬ W.mem x0 := fun hmem => by
    have h := hdist x0 hmem
    have h0 : vsub x0 x0 = VecSpace.zero := VecSpace.add_neg x0
    rw [h0, norm_zero] at h
    exact R.not_lt_of_le h heps
  -- Unique decomposition on W + R·x0
  have huniq : ∀ w1 w2 (a1 a2 : R), W.mem w1 → W.mem w2 →
      VecSpace.add w1 (VecSpace.smul a1 x0) = VecSpace.add w2 (VecSpace.smul a2 x0) →
      w1 = w2 ∧ a1 = a2 := by
    intro w1 w2 a1 a2 hw1 hw2 heq
    have ha : a1 = a2 := by
      apply Classical.byContradiction; intro hne
      have hd : a1 - a2 ≠ 0 := fun h => hne (by
        calc a1 = (a1 - a2) + a2 := by rw [R.sub_eq_add_neg, R.add_assoc, R.neg_add, R.add_zero]
          _ = a2 := by rw [h, R.zero_add])
      have h1 := congrArg (fun z => VecSpace.add z (VecSpace.add (VecSpace.neg w1) (VecSpace.neg (VecSpace.smul a2 x0)))) heq
      have hlc : ∀ u v z : X, VecSpace.add u (VecSpace.add v z) = VecSpace.add v (VecSpace.add u z) := fun u v z => by
        rw [← VecSpace.add_assoc, VecSpace.add_comm u v, VecSpace.add_assoc]
      have hl : VecSpace.add (VecSpace.add w1 (VecSpace.smul a1 x0)) (VecSpace.add (VecSpace.neg w1) (VecSpace.neg (VecSpace.smul a2 x0))) =
                VecSpace.smul (a1 - a2) x0 := by
        calc VecSpace.add (VecSpace.add w1 (VecSpace.smul a1 x0)) (VecSpace.add (VecSpace.neg w1) (VecSpace.neg (VecSpace.smul a2 x0)))
            = VecSpace.add (VecSpace.add w1 (VecSpace.neg w1)) (VecSpace.add (VecSpace.smul a1 x0) (VecSpace.neg (VecSpace.smul a2 x0))) := by
              rw [VecSpace.add_assoc w1, hlc (VecSpace.smul a1 x0) (VecSpace.neg w1), ← VecSpace.add_assoc w1]
          _ = VecSpace.add (VecSpace.smul a1 x0) (VecSpace.smul (-a2) x0) := by
              rw [VecSpace.add_neg, vzero_add, vneg_eq_neg_one_smul, ← VecSpace.mul_smul, R.neg_mul, R.one_mul]
          _ = VecSpace.smul (a1 - a2) x0 := (VecSpace.add_smul a1 (-a2) x0).symm
      have hr : VecSpace.add (VecSpace.add w2 (VecSpace.smul a2 x0)) (VecSpace.add (VecSpace.neg w1) (VecSpace.neg (VecSpace.smul a2 x0))) =
                vsub w2 w1 := by
        unfold vsub
        calc VecSpace.add (VecSpace.add w2 (VecSpace.smul a2 x0)) (VecSpace.add (VecSpace.neg w1) (VecSpace.neg (VecSpace.smul a2 x0)))
            = VecSpace.add (VecSpace.add w2 (VecSpace.neg w1)) (VecSpace.add (VecSpace.smul a2 x0) (VecSpace.neg (VecSpace.smul a2 x0))) := by
              rw [VecSpace.add_assoc w2, hlc (VecSpace.smul a2 x0) (VecSpace.neg w1), ← VecSpace.add_assoc w2]
          _ = VecSpace.add w2 (VecSpace.neg w1) := by rw [VecSpace.add_neg, VecSpace.add_zero]
      rw [hl, hr] at h1
      have hwsub : W.mem (vsub w2 w1) := by
        unfold vsub; rw [vneg_eq_neg_one_smul]; exact W.add_mem hw2 (W.smul_mem (-1) hw1)
      have hx0m := W.smul_mem (R.inv (a1 - a2)) hwsub
      rw [← h1, ← VecSpace.mul_smul, R.inv_mul_cancel hd, VecSpace.one_smul] at hx0m
      exact hx0_not hx0m
    refine ⟨?_, ha⟩
    subst ha
    have h1 := congrArg (fun z => VecSpace.add z (VecSpace.neg (VecSpace.smul a1 x0))) heq
    rw [VecSpace.add_assoc, VecSpace.add_neg, VecSpace.add_zero,
        VecSpace.add_assoc, VecSpace.add_neg, VecSpace.add_zero] at h1
    exact h1
  let W' : Subspace X := {
    mem := fun x => ∃ w a, W.mem w ∧ x = VecSpace.add w (VecSpace.smul a x0)
    zero_mem := ⟨VecSpace.zero, 0, W.zero_mem, by rw [vzero_smul, VecSpace.add_zero]⟩
    add_mem := by
      rintro x y ⟨w1, a1, hw1, rfl⟩ ⟨w2, a2, hw2, rfl⟩
      refine ⟨VecSpace.add w1 w2, a1 + a2, W.add_mem hw1 hw2, ?_⟩
      rw [VecSpace.add_smul]
      have hlc : ∀ u v z : X, VecSpace.add u (VecSpace.add v z) = VecSpace.add v (VecSpace.add u z) := fun u v z => by
        rw [← VecSpace.add_assoc, VecSpace.add_comm u v, VecSpace.add_assoc]
      rw [VecSpace.add_assoc w1, hlc (VecSpace.smul a1 x0) w2, ← VecSpace.add_assoc w1]
    smul_mem := by
      rintro b x ⟨w, a, hw, rfl⟩
      exact ⟨VecSpace.smul b w, b * a, W.smul_mem b hw, by rw [VecSpace.smul_add, VecSpace.mul_smul]⟩
  }
  let f : X → R := fun x =>
    @dite _ (W'.mem x) (Classical.propDecidable _)
      (fun hx => Classical.choose (Classical.choose_spec hx) * eps)
      (fun _ => 0)
  have hf_eq : ∀ w a, W.mem w → f (VecSpace.add w (VecSpace.smul a x0)) = a * eps := by
    intro w a hw
    have hmem : W'.mem (VecSpace.add w (VecSpace.smul a x0)) := ⟨w, a, hw, rfl⟩
    unfold f; rw [dite_eq_left hmem]
    have hsp := Classical.choose_spec (Classical.choose_spec hmem)
    rcases huniq (Classical.choose hmem) w (Classical.choose (Classical.choose_spec hmem)) a hsp.1 hw hsp.2.symm with ⟨_, ha_eq⟩
    rw [ha_eq]
  have hF := hahn_banach_normed W' f 1 (R.le_of_lt R.zero_lt_one)
    (by
      rintro x y ⟨w1, a1, hw1, rfl⟩ ⟨w2, a2, hw2, rfl⟩
      have hadd : VecSpace.add (VecSpace.add w1 (VecSpace.smul a1 x0)) (VecSpace.add w2 (VecSpace.smul a2 x0)) =
                  VecSpace.add (VecSpace.add w1 w2) (VecSpace.smul (a1 + a2) x0) := by
        rw [VecSpace.add_smul]
        have hlc : ∀ u v z : X, VecSpace.add u (VecSpace.add v z) = VecSpace.add v (VecSpace.add u z) := fun u v z => by
          rw [← VecSpace.add_assoc, VecSpace.add_comm u v, VecSpace.add_assoc]
        rw [VecSpace.add_assoc w1, hlc (VecSpace.smul a1 x0) w2, ← VecSpace.add_assoc w1]
      rw [hadd, hf_eq _ _ (W.add_mem hw1 hw2), hf_eq w1 a1 hw1, hf_eq w2 a2 hw2, R.right_distrib])
    (by
      rintro b x ⟨w, a, hw, rfl⟩
      rw [VecSpace.smul_add, ← VecSpace.mul_smul, hf_eq _ _ (W.smul_mem b hw), hf_eq w a hw, R.mul_assoc])
    (by
      rintro x ⟨w, a, hw, rfl⟩
      rw [hf_eq w a hw, R.one_mul, R.abs_mul, R.abs_of_nonneg (R.le_of_lt heps)]
      by_cases ha : a = 0
      · subst ha; rw [R.abs_zero, R.zero_mul]; exact NormedSpace.norm_nonneg _
      · have hdist' := hdist (VecSpace.smul (-R.inv a) w) (W.smul_mem (-R.inv a) hw)
        have hmul := R.mul_le_mul_of_nonneg_left (R.abs_nonneg a) hdist'
        rw [← NormedSpace.norm_smul] at hmul
        have hvec : VecSpace.smul a (vsub x0 (VecSpace.smul (-R.inv a) w)) = VecSpace.add w (VecSpace.smul a x0) := by
          unfold vsub
          rw [VecSpace.smul_add, vneg_eq_neg_one_smul, ← VecSpace.mul_smul, ← VecSpace.mul_smul]
          have hcoef : a * ((-1 : R) * -R.inv a) = 1 := by
            rw [R.neg_mul_neg, R.one_mul, R.mul_inv_cancel ha]
          rw [R.mul_assoc a (-1), hcoef, VecSpace.one_smul, VecSpace.add_comm]
        rwa [hvec] at hmul)
  rcases hF with ⟨F, hFnorm, hFext⟩
  refine ⟨F, hFnorm, fun w hw => ?_, ?_⟩
  · have hmem : W'.mem w := ⟨w, 0, hw, by rw [vzero_smul, VecSpace.add_zero]⟩
    rw [hFext w hmem]
    have h0 := hf_eq w 0 hw
    rw [vzero_smul, VecSpace.add_zero, R.zero_mul] at h0
    exact h0
  · have hmem : W'.mem x0 := ⟨VecSpace.zero, 1, W.zero_mem, by rw [VecSpace.one_smul, vzero_add]⟩
    rw [hFext x0 hmem]
    have h1 := hf_eq VecSpace.zero 1 W.zero_mem
    rw [VecSpace.one_smul, vzero_add, R.one_mul] at h1
    rw [h1]; exact R.le_refl eps

-- Corollary 3: Norming functional for any x : X!
theorem norming_functional {X : Type} [NormedSpace X] (x : X) :
    ∃ F : BoundedLinearMap.Dual X, BoundedLinearMap.opNorm F ≤ 1 ∧ F.toFun x = NormedSpace.norm x := by
  rcases NormedSpace.norm_nonneg x with hpos | h0
  · let W0 : Subspace X := {
      mem := fun v => v = VecSpace.zero
      zero_mem := rfl
      add_mem := fun h1 h2 => by rw [h1, h2, VecSpace.add_zero]
      smul_mem := fun a _ h => by rw [h, vsmul_zero]
    }
    rcases hahn_banach_sep W0 x (NormedSpace.norm x) hpos (fun w hw => by
      rw [hw]; unfold vsub; rw [vneg_eq_neg_one_smul, vsmul_zero, VecSpace.add_zero]; exact R.le_refl _) with ⟨F, hFn, _, hFx⟩
    refine ⟨F, hFn, R.le_antisymm ?_ hFx⟩
    have h1 := R.le_trans (R.le_abs (F.toFun x)) (BoundedLinearMap.le_opNorm F x)
    have h2 := R.mul_le_mul_of_nonneg_right (NormedSpace.norm_nonneg x) hFn
    rw [R.one_mul] at h2
    exact R.le_trans h1 h2
  · refine ⟨BoundedLinearMap.blmZero, ?_, ?_⟩
    · exact BoundedLinearMap.opNorm_le _ (R.le_of_lt R.zero_lt_one) (fun v => by
        show R.abs 0 ≤ 1 * NormedSpace.norm v
        rw [R.abs_zero, R.one_mul]; exact NormedSpace.norm_nonneg v)
    · exact h0

-- ============================================================================
-- SECTION 5A: INFINITE SERIES, p-COMPACT SETS, AND p-AP
-- ============================================================================

noncomputable def pConj (p : R) : R := p * R.inv (p - 1)

theorem p_sub_one_pos {p : R} (hp : 1 < p) : 0 < p - 1 := R.sub_pos_of_lt hp

theorem p_pos {p : R} (hp : 1 < p) : 0 < p := R.lt_trans R.zero_lt_one hp

theorem pConj_pos {p : R} (hp : 1 < p) : 0 < pConj p :=
  R.mul_pos (p_pos hp) (R.inv_pos (p_sub_one_pos hp))

theorem pConj_gt_one {p : R} (hp : 1 < p) : 1 < pConj p := by
  have hp1 : 0 < p - 1 := p_sub_one_pos hp
  have hp1_ne : p - 1 ≠ 0 := fun h => R.lt_irrefl 0 (h ▸ hp1)
  have hlt : p - 1 < p := by
    have h := R.add_lt_add_left p (by have := R.neg_lt_neg R.zero_lt_one; rwa [R.neg_zero] at this)
    rwa [R.add_zero] at h
  have hmul := R.mul_lt_mul_of_pos_left (R.inv_pos hp1) hlt
  rw [R.inv_mul_cancel hp1_ne, R.mul_comm (R.inv (p - 1)) p] at hmul
  exact hmul

theorem inv_pConj {p : R} (hp : 1 < p) : R.inv (pConj p) = (p - 1) * R.inv p := by
  have hp_ne : p ≠ 0 := fun h => R.lt_irrefl 0 (h ▸ p_pos hp)
  have hp1_ne : p - 1 ≠ 0 := fun h => R.lt_irrefl 0 (h ▸ p_sub_one_pos hp)
  have hq_ne : pConj p ≠ 0 := fun h => R.lt_irrefl 0 (h ▸ pConj_pos hp)
  have hmul : pConj p * ((p - 1) * R.inv p) = 1 := by
    show (p * R.inv (p - 1)) * ((p - 1) * R.inv p) = 1
    calc (p * R.inv (p - 1)) * ((p - 1) * R.inv p)
        = (p * R.inv p) * (R.inv (p - 1) * (p - 1)) := by simp only [R.mul_assoc, R.mul_left_comm, R.mul_comm]
      _ = 1 * 1 := by rw [R.mul_inv_cancel hp_ne, R.inv_mul_cancel hp1_ne]
      _ = 1 := R.mul_one 1
  calc R.inv (pConj p) = R.inv (pConj p) * 1 := (R.mul_one _).symm
    _ = R.inv (pConj p) * (pConj p * ((p - 1) * R.inv p)) := by rw [hmul]
    _ = (R.inv (pConj p) * pConj p) * ((p - 1) * R.inv p) := (R.mul_assoc _ _ _).symm
    _ = (p - 1) * R.inv p := by rw [R.inv_mul_cancel hq_ne, R.one_mul]

theorem inv_p_add_inv_pConj {p : R} (hp : 1 < p) : R.inv p + R.inv (pConj p) = 1 := by
  have hp_ne : p ≠ 0 := fun h => R.lt_irrefl 0 (h ▸ p_pos hp)
  rw [inv_pConj hp]
  have h1 : 1 + (p - 1) = p := by
    rw [R.sub_eq_add_neg, R.add_comm p (-1), ← R.add_assoc, R.add_neg, R.zero_add]
  calc R.inv p + (p - 1) * R.inv p = (1 + (p - 1)) * R.inv p := by rw [R.right_distrib, R.one_mul]
    _ = p * R.inv p := by rw [h1]
    _ = 1 := R.mul_inv_cancel hp_ne

def HasSum {X : Type} [NormedSpace X] (f : Nat → X) (s : X) : Prop :=
  Tendsto (fun n => vecFinSum n f) s

theorem vecFinSum_split {X : Type} [VecSpace X] (m k : Nat) (f : Nat → X) :
    vecFinSum (m + k) f = VecSpace.add (vecFinSum m f) (vecFinSum k (fun i => f (m + i))) := by
  induction k with
  | zero => simp [vecFinSum, VecSpace.add_zero]
  | succ j ih =>
    rw [Nat.add_succ, vecFinSum, ih, vecFinSum, VecSpace.add_assoc]

theorem finSum_split (m k : Nat) (f : Nat → R) :
    R.finSum (m + k) f = R.finSum m f + R.finSum k (fun i => f (m + i)) := by
  induction k with
  | zero => simp [R.finSum, R.add_zero]
  | succ j ih => rw [Nat.add_succ, R.finSum, ih, R.finSum, R.add_assoc]

theorem vsub_vecFinSum_ge {X : Type} [NormedSpace X] (m n : Nat) (hmn : m ≤ n) (f : Nat → X) :
    NormedSpace.norm (vsub (vecFinSum n f) (vecFinSum m f)) ≤
      R.finSum n (fun i => NormedSpace.norm (f i)) - R.finSum m (fun i => NormedSpace.norm (f i)) := by
  have hnm : n = m + (n - m) := by omega
  rw [hnm, vecFinSum_split m (n - m) f, finSum_split m (n - m) (fun i => NormedSpace.norm (f i))]
  have hsub : vsub (VecSpace.add (vecFinSum m f) (vecFinSum (n - m) (fun i => f (m + i)))) (vecFinSum m f) =
              vecFinSum (n - m) (fun i => f (m + i)) := by
    unfold vsub
    rw [VecSpace.add_comm (vecFinSum m f), VecSpace.add_assoc, VecSpace.add_neg, VecSpace.add_zero]
  have hrsub : (R.finSum m (fun i => NormedSpace.norm (f i)) +
                R.finSum (n - m) (fun i => NormedSpace.norm (f (m + i)))) -
               R.finSum m (fun i => NormedSpace.norm (f i)) =
               R.finSum (n - m) (fun i => NormedSpace.norm (f (m + i))) := by
    rw [R.sub_eq_add_neg, R.add_comm (R.finSum m _), R.add_assoc, R.add_neg, R.add_zero]
  rw [hsub, hrsub]
  exact norm_vecFinSum (n - m) (fun i => f (m + i))

theorem abs_summable_hasSum {X : Type} [BanachSpace X] (f : Nat → X)
    (hf : R.BoundedNonneg (fun n => NormedSpace.norm (f n))) :
    ∃ s : X, HasSum f s := by
  apply BanachSpace.complete
  intro eps heps
  rcases R.tsumNonneg_tail hf heps with ⟨N, hN⟩
  refine ⟨N, fun m n hm hn => ?_⟩
  by_cases hmn : m ≤ n
  · rw [norm_sub_comm]
    have h1 := vsub_vecFinSum_ge m n hmn f
    have h2 : R.finSum n (fun i => NormedSpace.norm (f i)) - R.finSum m (fun i => NormedSpace.norm (f i)) ≤
              R.tsumNonneg (fun i => NormedSpace.norm (f i)) hf - R.finSum m (fun i => NormedSpace.norm (f i)) := by
      rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.add_comm _ (-R.finSum m _), R.add_comm (R.tsumNonneg _ _)]
      exact R.add_le_add_left _ (R.finSum_le_tsumNonneg hf n)
    exact R.lt_of_le_of_lt (R.le_trans h1 h2) (hN m hm)
  · have hnm : n ≤ m := by omega
    have h1 := vsub_vecFinSum_ge n m hnm f
    have h2 : R.finSum m (fun i => NormedSpace.norm (f i)) - R.finSum n (fun i => NormedSpace.norm (f i)) ≤
              R.tsumNonneg (fun i => NormedSpace.norm (f i)) hf - R.finSum n (fun i => NormedSpace.norm (f i)) := by
      rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.add_comm _ (-R.finSum n _), R.add_comm (R.tsumNonneg _ _)]
      exact R.add_le_add_left _ (R.finSum_le_tsumNonneg hf m)
    exact R.lt_of_le_of_lt (R.le_trans h1 h2) (hN n hn)

theorem blm_hasSum {X Y : Type} [NormedSpace X] [NormedSpace Y]
    (T : BoundedLinearMap X Y) {f : Nat → X} {s : X} (hf : HasSum f s) :
    HasSum (fun n => T.toFun (f n)) (T.toFun s) := by
  intro eps heps
  let d := eps * R.inv (BoundedLinearMap.opNorm T + 1)
  have hT1 : 0 < BoundedLinearMap.opNorm T + 1 := by
    have h := R.add_lt_add_left (BoundedLinearMap.opNorm T) R.zero_lt_one; rw [R.add_zero] at h
    exact R.lt_of_le_of_lt (BoundedLinearMap.opNorm_nonneg T) h
  have hd : 0 < d := R.mul_pos heps (R.inv_pos hT1)
  rcases hf d hd with ⟨N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  dsimp only
  rw [← BoundedLinearMap.map_vecFinSum T n f, ← BoundedLinearMap.map_sub T]
  have h1 := BoundedLinearMap.le_opNorm T (vsub (vecFinSum n f) s)
  have h2 := R.mul_le_mul_of_nonneg_left (BoundedLinearMap.opNorm_nonneg T) (R.le_of_lt (hN n hn))
  have h3 : BoundedLinearMap.opNorm T * d < (BoundedLinearMap.opNorm T + 1) * d := by
    rw [R.mul_comm _ d, R.mul_comm _ d]
    exact R.mul_lt_mul_of_pos_left hd (by simpa [R.add_zero] using R.add_lt_add_left (BoundedLinearMap.opNorm T) R.zero_lt_one)
  have hne : BoundedLinearMap.opNorm T + 1 ≠ 0 := fun h => R.lt_irrefl 0 (h ▸ hT1)
  have h4 : (BoundedLinearMap.opNorm T + 1) * d = eps := by
    show (BoundedLinearMap.opNorm T + 1) * (eps * R.inv (BoundedLinearMap.opNorm T + 1)) = eps
    rw [R.mul_comm eps, ← R.mul_assoc, R.mul_inv_cancel hne, R.one_mul]
  rw [h4] at h3
  exact R.lt_of_le_of_lt (R.le_trans h1 h2) h3

theorem hasSum_norm_le {X : Type} [NormedSpace X] {f : Nat → X} {s : X}
    (hf : HasSum f s) {M : R} (hM : ∀ n, NormedSpace.norm (vecFinSum n f) ≤ M) :
    NormedSpace.norm s ≤ M := by
  apply R.le_of_forall_pos_le_add; intro eps heps
  rcases hf eps heps with ⟨N, hN⟩
  have h1 := norm_sub_le s (vecFinSum N f) VecSpace.zero
  have hs0 : vsub s VecSpace.zero = s := by unfold vsub; rw [vneg_eq_neg_one_smul, vsmul_zero, VecSpace.add_zero]
  have hf0 : vsub (vecFinSum N f) VecSpace.zero = vecFinSum N f := by unfold vsub; rw [vneg_eq_neg_one_smul, vsmul_zero, VecSpace.add_zero]
  rw [hs0, hf0, norm_sub_comm s (vecFinSum N f)] at h1
  rw [R.add_comm M eps]
  exact R.le_trans h1 (R.add_le_add (R.le_of_lt (hN N (Nat.le_refl N))) (hM N))

-- p-summable sequences, p-convex hull, p-compact sets, and p-AP!
def IsLpSeq {X : Type} [NormedSpace X] (p : R) (x : Nat → X) : Prop :=
  R.BoundedNonneg (fun n => R.rpow (NormedSpace.norm (x n)) p)

def InLpBall (q : R) (α : Nat → R) : Prop :=
  ∀ n : Nat, R.finSum n (fun i => R.rpow (R.abs (α i)) q) ≤ 1

def pCo {X : Type} [NormedSpace X] (p : R) (x : Nat → X) (y : X) : Prop :=
  ∃ α : Nat → R, InLpBall (pConj p) α ∧ HasSum (fun n => VecSpace.smul (α n) (x n)) y

def IsPCompact {X : Type} [NormedSpace X] (p : R) (K : X → Prop) : Prop :=
  ∃ x : Nat → X, IsLpSeq p x ∧ ∀ y, K y → pCo p x y

def HasPAP (X : Type) [NormedSpace X] (p : R) : Prop :=
  ∀ (K : X → Prop), IsPCompact p K → ∀ eps : R, 0 < eps →
    ∃ S : BoundedLinearMap X X, IsFiniteRank S ∧
      ∀ y, K y → NormedSpace.norm (vsub y (S.toFun y)) ≤ eps

-- ============================================================================
-- SECTION 5B: THE SPACE E = (∑ ℓ_p)_q, E-COMPACT SETS, E-AP, SUBBASIS REDUCTION
-- ============================================================================

-- Double sequences a : Nat → Nat → R in E = (∑ ℓ_p)_q (1 < p, 1 < q)
def InSumLpLq (p q : R) (a : Nat → Nat → R) : Prop :=
  ∃ (hrow : ∀ k, R.BoundedNonneg (fun m => R.rpow (R.abs (a k m)) p)),
    R.BoundedNonneg (fun k => R.rpow (R.rpow (R.tsumNonneg (fun m => R.rpow (R.abs (a k m)) p) (hrow k)) (R.inv p)) q)

structure SumLpLq (p q : R) where
  val : Nat → Nat → R
  mem : InSumLpLq p q val

namespace SumLpLq

theorem ext {p q : R} {a b : SumLpLq p q} (h : ∀ k m, a.val k m = b.val k m) : a = b := by
  cases a; cases b; congr; funext k m; exact h k m

noncomputable def rowNorm {p q : R} (a : SumLpLq p q) (k : Nat) : R :=
  R.rpow (R.tsumNonneg (fun m => R.rpow (R.abs (a.val k m)) p) (Classical.choose a.mem k)) (R.inv p)

theorem rowNorm_nonneg {p q : R} (hp : 1 < p) (a : SumLpLq p q) (k : Nat) : 0 ≤ rowNorm a k :=
  R.rpow_nonneg (R.inv_pos (p_pos hp))

noncomputable def norm {p q : R} (a : SumLpLq p q) : R :=
  R.rpow (R.tsumNonneg (fun k => R.rpow (rowNorm a k) q) (Classical.choose_spec a.mem)) (R.inv q)

theorem norm_nonneg {p q : R} (hq : 1 < q) (a : SumLpLq p q) : 0 ≤ norm a :=
  R.rpow_nonneg (R.inv_pos (p_pos hq))

-- Key projection bound: for any k, rowNorm a k ≤ norm a!
theorem rowNorm_le_norm {p q : R} (hp : 1 < p) (hq : 1 < q) (a : SumLpLq p q) (k : Nat) :
    rowNorm a k ≤ norm a := by
  have hqpos := p_pos hq
  have hqne : q ≠ 0 := fun h => R.lt_irrefl 0 (h ▸ hqpos)
  have hterm : R.rpow (rowNorm a k) q ≤
      R.tsumNonneg (fun j => R.rpow (rowNorm a j) q) (Classical.choose_spec a.mem) := by
    have h1 := R.finSum_term_le (k + 1) (f := fun j => R.rpow (rowNorm a j) q)
      (fun _ _ => R.rpow_nonneg hqpos) (i := k) (by omega)
    exact R.le_trans h1 (R.finSum_le_tsumNonneg (Classical.choose_spec a.mem) (k + 1))
  have hr := R.rpow_le_rpow_base (R.rpow_nonneg hqpos) hterm (R.inv_pos hqpos)
  rw [R.rpow_mul_exp (rowNorm_nonneg hp a k) hqpos (R.inv_pos hqpos),
      R.mul_inv_cancel hqne, R.rpow_one_exp (rowNorm_nonneg hp a k)] at hr
  exact hr

-- Vector space & NormedSpace structure on SumLpLq p q (1 < p, 1 < q)
def zero (p q : R) (hp : 1 < p) (hq : 1 < q) : SumLpLq p q where
  val _ _ := 0
  mem := by
    have hrow : ∀ _k : Nat, R.BoundedNonneg (fun _m : Nat => R.rpow (R.abs 0) p) := fun _ =>
      ⟨fun _ => R.rpow_nonneg (p_pos hp), 0, fun n => by
        rw [R.abs_zero, R.rpow_zero_base, R.finSum_const_zero]; exact R.le_refl 0⟩
    refine ⟨hrow, fun _ => R.rpow_nonneg (p_pos hq), 0, fun n => ?_⟩
    have h0 : ∀ k, R.rpow (R.rpow (R.tsumNonneg (fun _ => R.rpow (R.abs 0) p) (hrow k)) (R.inv p)) q = 0 := fun k => by
      have ht0 : R.tsumNonneg (fun _ => R.rpow (R.abs 0) p) (hrow k) = 0 :=
        R.le_antisymm (R.tsumNonneg_le (hrow k) fun m => by rw [R.abs_zero, R.rpow_zero_base, R.finSum_const_zero]; exact R.le_refl 0)
          (R.tsumNonneg_nonneg (hrow k))
      rw [ht0, R.rpow_zero_base, R.rpow_zero_base]
    rw [R.finSum_congr n (g := fun _ => 0) (fun k _ => h0 k), R.finSum_const_zero]
    exact R.le_refl 0

def add {p q : R} (hp : 1 < p) (hq : 1 < q) (a b : SumLpLq p q) : SumLpLq p q where
  val k m := a.val k m + b.val k m
  mem := by
    have hppos := p_pos hp
    have hqpos := p_pos hq
    have hpne : p ≠ 0 := fun h => R.lt_irrefl 0 (h ▸ hppos)
    have hqne : q ≠ 0 := fun h => R.lt_irrefl 0 (h ▸ hqpos)
    have hrow_bd : ∀ k m, R.rpow (R.finSum m (fun i => R.rpow (R.abs (a.val k i + b.val k i)) p)) (R.inv p) ≤
        rowNorm a k + rowNorm b k := by
      intro k m
      have htri : R.finSum m (fun i => R.rpow (R.abs (a.val k i + b.val k i)) p) ≤
                  R.finSum m (fun i => R.rpow (R.abs (a.val k i) + R.abs (b.val k i)) p) :=
        R.finSum_le_finSum m fun i _ => R.rpow_le_rpow_base (R.abs_nonneg _) (R.abs_add _ _) hppos
      have hm1 := R.rpow_le_rpow_base (R.finSum_nonneg m fun _ _ => R.rpow_nonneg hppos) htri (R.inv_pos hppos)
      have hm2 := R.minkowski_fin m (fun i => R.abs (a.val k i)) (fun i => R.abs (b.val k i)) p hp
        (fun _ _ => R.abs_nonneg _) (fun _ _ => R.abs_nonneg _)
      have ha : R.rpow (R.finSum m (fun i => R.rpow (R.abs (a.val k i)) p)) (R.inv p) ≤ rowNorm a k :=
        R.rpow_le_rpow_base (R.finSum_nonneg m fun _ _ => R.rpow_nonneg hppos)
          (R.finSum_le_tsumNonneg (Classical.choose a.mem k) m) (R.inv_pos hppos)
      have hb : R.rpow (R.finSum m (fun i => R.rpow (R.abs (b.val k i)) p)) (R.inv p) ≤ rowNorm b k :=
        R.rpow_le_rpow_base (R.finSum_nonneg m fun _ _ => R.rpow_nonneg hppos)
          (R.finSum_le_tsumNonneg (Classical.choose b.mem k) m) (R.inv_pos hppos)
      exact R.le_trans hm1 (R.le_trans hm2 (R.add_le_add ha hb))
    have hrow : ∀ k, R.BoundedNonneg (fun m => R.rpow (R.abs (a.val k m + b.val k m)) p) := fun k => by
      refine ⟨fun _ => R.rpow_nonneg hppos, R.rpow (rowNorm a k + rowNorm b k) p, fun m => ?_⟩
      have h1 := R.rpow_le_rpow_base (R.rpow_nonneg (R.inv_pos hppos)) (hrow_bd k m) hppos
      rw [R.rpow_mul_exp (R.finSum_nonneg m fun _ _ => R.rpow_nonneg hppos) (R.inv_pos hppos) hppos,
          R.inv_mul_cancel hpne, R.rpow_one_exp (R.finSum_nonneg m fun _ _ => R.rpow_nonneg hppos)] at h1
      exact h1
    refine ⟨hrow, fun _ => R.rpow_nonneg hqpos, R.rpow (norm a + norm b) q, fun n => ?_⟩
    have hrow_tsum : ∀ k, R.rpow (R.tsumNonneg (fun m => R.rpow (R.abs (a.val k m + b.val k m)) p) (hrow k)) (R.inv p) ≤
        rowNorm a k + rowNorm b k := fun k => by
      have hle := R.tsumNonneg_le (hrow k) fun m => by
        have h1 := R.rpow_le_rpow_base (R.rpow_nonneg (R.inv_pos hppos)) (hrow_bd k m) hppos
        rw [R.rpow_mul_exp (R.finSum_nonneg m fun _ _ => R.rpow_nonneg hppos) (R.inv_pos hppos) hppos,
            R.inv_mul_cancel hpne, R.rpow_one_exp (R.finSum_nonneg m fun _ _ => R.rpow_nonneg hppos)] at h1
        exact h1
      have h2 := R.rpow_le_rpow_base (R.tsumNonneg_nonneg (hrow k)) hle (R.inv_pos hppos)
      have hab_nn : 0 ≤ rowNorm a k + rowNorm b k := by
        have := R.add_le_add (rowNorm_nonneg hp a k) (rowNorm_nonneg hp b k); rwa [R.add_zero] at this
      rw [R.rpow_mul_exp hab_nn hppos (R.inv_pos hppos), R.mul_inv_cancel hpne, R.rpow_one_exp hab_nn] at h2
      exact h2
    have hsum_le : R.finSum n (fun k => R.rpow (R.rpow (R.tsumNonneg (fun m => R.rpow (R.abs (a.val k m + b.val k m)) p) (hrow k)) (R.inv p)) q) ≤
                   R.finSum n (fun k => R.rpow (rowNorm a k + rowNorm b k) q) :=
      R.finSum_le_finSum n fun k _ => R.rpow_le_rpow_base (R.rpow_nonneg (R.inv_pos hppos)) (hrow_tsum k) hqpos
    have hm1 := R.rpow_le_rpow_base (R.finSum_nonneg n fun _ _ => R.rpow_nonneg hqpos) hsum_le (R.inv_pos hqpos)
    have hm2 := R.minkowski_fin n (rowNorm a) (rowNorm b) q hq
      (fun k _ => rowNorm_nonneg hp a k) (fun k _ => rowNorm_nonneg hp b k)
    have ha : R.rpow (R.finSum n (fun k => R.rpow (rowNorm a k) q)) (R.inv q) ≤ norm a :=
      R.rpow_le_rpow_base (R.finSum_nonneg n fun _ _ => R.rpow_nonneg hqpos)
        (R.finSum_le_tsumNonneg (Classical.choose_spec a.mem) n) (R.inv_pos hqpos)
    have hb : R.rpow (R.finSum n (fun k => R.rpow (rowNorm b k) q)) (R.inv q) ≤ norm b :=
      R.rpow_le_rpow_base (R.finSum_nonneg n fun _ _ => R.rpow_nonneg hqpos)
        (R.finSum_le_tsumNonneg (Classical.choose_spec b.mem) n) (R.inv_pos hqpos)
    have htot := R.le_trans hm1 (R.le_trans hm2 (R.add_le_add ha hb))
    have hpow := R.rpow_le_rpow_base (R.rpow_nonneg (R.inv_pos hqpos)) htot hqpos
    rw [R.rpow_mul_exp (R.finSum_nonneg n fun _ _ => R.rpow_nonneg hqpos) (R.inv_pos hqpos) hqpos,
        R.inv_mul_cancel hqne, R.rpow_one_exp (R.finSum_nonneg n fun _ _ => R.rpow_nonneg hqpos)] at hpow
    exact hpow

def smul {p q : R} (hp : 1 < p) (hq : 1 < q) (c : R) (a : SumLpLq p q) : SumLpLq p q where
  val k m := c * a.val k m
  mem := by
    have hppos := p_pos hp
    have hqpos := p_pos hq
    have hpne : p ≠ 0 := fun h => R.lt_irrefl 0 (h ▸ hppos)
    have hrow : ∀ k, R.BoundedNonneg (fun m => R.rpow (R.abs (c * a.val k m)) p) := fun k => by
      refine ⟨fun _ => R.rpow_nonneg hppos, R.rpow (R.abs c) p * R.tsumNonneg _ (Classical.choose a.mem k), fun m => ?_⟩
      have heq : R.finSum m (fun i => R.rpow (R.abs (c * a.val k i)) p) =
                 R.rpow (R.abs c) p * R.finSum m (fun i => R.rpow (R.abs (a.val k i)) p) := by
        rw [← R.finSum_mul_left]
        exact R.finSum_congr m fun i _ => by rw [R.abs_mul, R.rpow_mul_base (R.abs_nonneg c) (R.abs_nonneg _) hppos]
      rw [heq]
      exact R.mul_le_mul_of_nonneg_left (R.rpow_nonneg hppos) (R.finSum_le_tsumNonneg (Classical.choose a.mem k) m)
    refine ⟨hrow, fun _ => R.rpow_nonneg hqpos, R.rpow (R.abs c) q * R.tsumNonneg _ (Classical.choose_spec a.mem), fun n => ?_⟩
    have hrow_le : ∀ k, R.rpow (R.tsumNonneg (fun m => R.rpow (R.abs (c * a.val k m)) p) (hrow k)) (R.inv p) ≤
        R.abs c * rowNorm a k := fun k => by
      have h1 : R.tsumNonneg (fun m => R.rpow (R.abs (c * a.val k m)) p) (hrow k) ≤
                R.rpow (R.abs c) p * R.tsumNonneg _ (Classical.choose a.mem k) :=
        R.tsumNonneg_le (hrow k) fun m => by
          have heq : R.finSum m (fun i => R.rpow (R.abs (c * a.val k i)) p) =
                     R.rpow (R.abs c) p * R.finSum m (fun i => R.rpow (R.abs (a.val k i)) p) := by
            rw [← R.finSum_mul_left]
            exact R.finSum_congr m fun i _ => by rw [R.abs_mul, R.rpow_mul_base (R.abs_nonneg c) (R.abs_nonneg _) hppos]
          rw [heq]
          exact R.mul_le_mul_of_nonneg_left (R.rpow_nonneg hppos) (R.finSum_le_tsumNonneg (Classical.choose a.mem k) m)
      have h2 := R.rpow_le_rpow_base (R.tsumNonneg_nonneg (hrow k)) h1 (R.inv_pos hppos)
      rw [R.rpow_mul_base (R.rpow_nonneg hppos) (R.tsumNonneg_nonneg _) (R.inv_pos hppos),
          R.rpow_mul_exp (R.abs_nonneg c) hppos (R.inv_pos hppos), R.mul_inv_cancel hpne,
          R.rpow_one_exp (R.abs_nonneg c)] at h2
      exact h2
    have hsum_le : R.finSum n (fun k => R.rpow (R.rpow (R.tsumNonneg (fun m => R.rpow (R.abs (c * a.val k m)) p) (hrow k)) (R.inv p)) q) ≤
                   R.rpow (R.abs c) q * R.finSum n (fun k => R.rpow (rowNorm a k) q) := by
      rw [← R.finSum_mul_left]
      exact R.finSum_le_finSum n fun k _ => by
        rw [← R.rpow_mul_base (R.abs_nonneg c) (rowNorm_nonneg hp a k) hqpos]
        exact R.rpow_le_rpow_base (R.rpow_nonneg (R.inv_pos hppos)) (hrow_le k) hqpos
    exact R.le_trans hsum_le (R.mul_le_mul_of_nonneg_left (R.rpow_nonneg hqpos) (R.finSum_le_tsumNonneg (Classical.choose_spec a.mem) n))

def neg {p q : R} (hp : 1 < p) (hq : 1 < q) (a : SumLpLq p q) : SumLpLq p q :=
  smul hp hq (-1) a

-- NormedSpace instance on SumLpLq p q (parameterized by hp, hq)!
def mkVecSpace (p q : R) (hp : 1 < p) (hq : 1 < q) : VecSpace (SumLpLq p q) where
  zero := zero p q hp hq
  add := add hp hq
  neg := neg hp hq
  smul := smul hp hq
  add_comm _ _ := ext fun _ _ => R.add_comm _ _
  add_assoc _ _ _ := ext fun _ _ => R.add_assoc _ _ _
  add_zero _ := ext fun _ _ => R.add_zero _
  add_neg _ := ext fun _ _ => by show _ + (-1) * _ = 0; rw [R.neg_mul, R.one_mul, R.add_neg]
  smul_add _ _ _ := ext fun _ _ => R.left_distrib _ _ _
  add_smul _ _ _ := ext fun _ _ => R.right_distrib _ _ _
  mul_smul _ _ _ := ext fun _ _ => R.mul_assoc _ _ _
  one_smul _ := ext fun _ _ => R.one_mul _

noncomputable def mkNormedSpace (p q : R) (hp : 1 < p) (hq : 1 < q) : NormedSpace (SumLpLq p q) :=
  letI := mkVecSpace p q hp hq
  {
    norm := norm
    norm_nonneg := norm_nonneg hq
    norm_eq_zero := fun a => by
      have hppos := p_pos hp
      have hqpos := p_pos hq
      constructor
      · intro h0
        apply ext; intro k m
        have hrk : rowNorm a k = 0 := R.le_antisymm (h0 ▸ rowNorm_le_norm hp hq a k) (rowNorm_nonneg hp a k)
        have htsum0 : R.tsumNonneg (fun i => R.rpow (R.abs (a.val k i)) p) (Classical.choose a.mem k) = 0 := by
          rcases R.tsumNonneg_nonneg (Classical.choose a.mem k) with hpos | hzero
          · exfalso
            have h := R.rpow_pos hpos (R.inv_pos hppos)
            change 0 < rowNorm a k at h
            rw [hrk] at h; exact R.lt_irrefl 0 h
          · exact hzero.symm
        have hterm : R.rpow (R.abs (a.val k m)) p ≤ 0 := by
          rw [← htsum0]
          exact R.le_trans (R.finSum_term_le (m + 1) (f := fun i => R.rpow (R.abs (a.val k i)) p)
              (fun _ _ => R.rpow_nonneg hppos) (i := m) (by omega))
                           (R.finSum_le_tsumNonneg (Classical.choose a.mem k) (m + 1))
        rcases R.abs_nonneg (a.val k m) with hpos | hzero
        · exact False.elim (R.not_lt_of_le hterm (R.rpow_pos hpos hppos))
        · exact R.abs_eq_zero_iff.mp hzero.symm
      · rintro rfl
        show norm (zero p q hp hq) = 0
        have h0 : R.tsumNonneg (fun k => R.rpow (rowNorm (zero p q hp hq) k) q)
                    (Classical.choose_spec (zero p q hp hq).mem) = 0 := by
          apply R.le_antisymm _ (R.tsumNonneg_nonneg _)
          apply R.tsumNonneg_le
          intro n
          have hz : ∀ k, R.rpow (rowNorm (zero p q hp hq) k) q = 0 := fun k => by
            have ht0 : R.tsumNonneg (fun m => R.rpow (R.abs 0) p) (Classical.choose (zero p q hp hq).mem k) = 0 :=
              R.le_antisymm (R.tsumNonneg_le _ fun m => by rw [R.abs_zero, R.rpow_zero_base, R.finSum_const_zero]; exact R.le_refl 0)
                (R.tsumNonneg_nonneg _)
            show R.rpow (R.rpow (R.tsumNonneg (fun m => R.rpow (R.abs 0) p) _) (R.inv p)) q = 0
            rw [ht0, R.rpow_zero_base, R.rpow_zero_base]
          rw [R.finSum_congr n (g := fun _ => 0) (fun k _ => hz k), R.finSum_const_zero]
          exact R.le_refl 0
        unfold norm; rw [h0, R.rpow_zero_base]
    norm_smul := fun c a => by
      have hppos := p_pos hp
      have hqpos := p_pos hq
      have hpne : p ≠ 0 := fun h => R.lt_irrefl 0 (h ▸ hppos)
      have hqne : q ≠ 0 := fun h => R.lt_irrefl 0 (h ▸ hqpos)
      have hrow_eq : ∀ k, rowNorm (smul hp hq c a) k = R.abs c * rowNorm a k := fun k => by
        have hts : R.tsumNonneg (fun m => R.rpow (R.abs (c * a.val k m)) p) (Classical.choose (smul hp hq c a).mem k) =
                   R.rpow (R.abs c) p * R.tsumNonneg (fun m => R.rpow (R.abs (a.val k m)) p) (Classical.choose a.mem k) := by
          apply R.le_antisymm
          · apply R.tsumNonneg_le; intro m
            have heq : R.finSum m (fun i => R.rpow (R.abs (c * a.val k i)) p) =
                       R.rpow (R.abs c) p * R.finSum m (fun i => R.rpow (R.abs (a.val k i)) p) := by
              rw [← R.finSum_mul_left]
              exact R.finSum_congr m fun i _ => by rw [R.abs_mul, R.rpow_mul_base (R.abs_nonneg c) (R.abs_nonneg _) hppos]
            rw [heq]
            exact R.mul_le_mul_of_nonneg_left (R.rpow_nonneg hppos) (R.finSum_le_tsumNonneg (Classical.choose a.mem k) m)
          · rcases R.abs_nonneg c with hcpos | hc0
            · have hcp : 0 < R.rpow (R.abs c) p := R.rpow_pos hcpos hppos
              have hcp_ne : R.rpow (R.abs c) p ≠ 0 := fun h => R.lt_irrefl 0 (h ▸ hcp)
              have hle : R.tsumNonneg (fun m => R.rpow (R.abs (a.val k m)) p) (Classical.choose a.mem k) ≤
                  R.inv (R.rpow (R.abs c) p) * R.tsumNonneg (fun m => R.rpow (R.abs (c * a.val k m)) p) (Classical.choose (smul hp hq c a).mem k) := by
                apply R.tsumNonneg_le; intro m
                have h1 : R.finSum m (fun i => R.rpow (R.abs (c * a.val k i)) p) ≤
                          R.tsumNonneg (fun i => R.rpow (R.abs (c * a.val k i)) p) (Classical.choose (smul hp hq c a).mem k) :=
                  R.finSum_le_tsumNonneg (Classical.choose (smul hp hq c a).mem k) m
                have heq : R.finSum m (fun i => R.rpow (R.abs (c * a.val k i)) p) =
                           R.rpow (R.abs c) p * R.finSum m (fun i => R.rpow (R.abs (a.val k i)) p) := by
                  rw [← R.finSum_mul_left]
                  exact R.finSum_congr m fun i _ => by rw [R.abs_mul, R.rpow_mul_base (R.abs_nonneg c) (R.abs_nonneg _) hppos]
                rw [heq] at h1
                have h2 := R.mul_le_mul_of_nonneg_left (R.le_of_lt (R.inv_pos hcp)) h1
                rwa [← R.mul_assoc, R.inv_mul_cancel hcp_ne, R.one_mul] at h2
              have hmul := R.mul_le_mul_of_nonneg_left (R.le_of_lt hcp) hle
              rwa [← R.mul_assoc, R.mul_inv_cancel hcp_ne, R.one_mul] at hmul
            · rw [← hc0, R.rpow_zero_base, R.zero_mul]; exact R.tsumNonneg_nonneg _
        show R.rpow (R.tsumNonneg (fun m => R.rpow (R.abs (c * a.val k m)) p) _) (R.inv p) = _
        rw [hts, R.rpow_mul_base (R.rpow_nonneg hppos) (R.tsumNonneg_nonneg _) (R.inv_pos hppos),
            R.rpow_mul_exp (R.abs_nonneg c) hppos (R.inv_pos hppos), R.mul_inv_cancel hpne,
            R.rpow_one_exp (R.abs_nonneg c)]
        rfl
      have htot_eq : R.tsumNonneg (fun k => R.rpow (rowNorm (smul hp hq c a) k) q) (Classical.choose_spec (smul hp hq c a).mem) =
                     R.rpow (R.abs c) q * R.tsumNonneg (fun k => R.rpow (rowNorm a k) q) (Classical.choose_spec a.mem) := by
        apply R.le_antisymm
        · apply R.tsumNonneg_le; intro n
          have heq : R.finSum n (fun k => R.rpow (rowNorm (smul hp hq c a) k) q) =
                     R.rpow (R.abs c) q * R.finSum n (fun k => R.rpow (rowNorm a k) q) := by
            rw [← R.finSum_mul_left]
            exact R.finSum_congr n fun k _ => by rw [hrow_eq k, R.rpow_mul_base (R.abs_nonneg c) (rowNorm_nonneg hp a k) hqpos]
          rw [heq]
          exact R.mul_le_mul_of_nonneg_left (R.rpow_nonneg hqpos) (R.finSum_le_tsumNonneg (Classical.choose_spec a.mem) n)
        · rcases R.abs_nonneg c with hcpos | hc0
          · have hcq : 0 < R.rpow (R.abs c) q := R.rpow_pos hcpos hqpos
            have hcq_ne : R.rpow (R.abs c) q ≠ 0 := fun h => R.lt_irrefl 0 (h ▸ hcq)
            have hle : R.tsumNonneg (fun k => R.rpow (rowNorm a k) q) (Classical.choose_spec a.mem) ≤
                R.inv (R.rpow (R.abs c) q) * R.tsumNonneg (fun k => R.rpow (rowNorm (smul hp hq c a) k) q) (Classical.choose_spec (smul hp hq c a).mem) := by
              apply R.tsumNonneg_le; intro n
              have h1 : R.finSum n (fun k => R.rpow (rowNorm (smul hp hq c a) k) q) ≤
                        R.tsumNonneg (fun k => R.rpow (rowNorm (smul hp hq c a) k) q) (Classical.choose_spec (smul hp hq c a).mem) :=
                R.finSum_le_tsumNonneg (Classical.choose_spec (smul hp hq c a).mem) n
              have heq : R.finSum n (fun k => R.rpow (rowNorm (smul hp hq c a) k) q) =
                         R.rpow (R.abs c) q * R.finSum n (fun k => R.rpow (rowNorm a k) q) := by
                rw [← R.finSum_mul_left]
                exact R.finSum_congr n fun k _ => by rw [hrow_eq k, R.rpow_mul_base (R.abs_nonneg c) (rowNorm_nonneg hp a k) hqpos]
              rw [heq] at h1
              have h2 := R.mul_le_mul_of_nonneg_left (R.le_of_lt (R.inv_pos hcq)) h1
              rwa [← R.mul_assoc, R.inv_mul_cancel hcq_ne, R.one_mul] at h2
            have hmul := R.mul_le_mul_of_nonneg_left (R.le_of_lt hcq) hle
            rwa [← R.mul_assoc, R.mul_inv_cancel hcq_ne, R.one_mul] at hmul
          · rw [← hc0, R.rpow_zero_base, R.zero_mul]; exact R.tsumNonneg_nonneg _
      show norm (smul hp hq c a) = R.abs c * norm a
      unfold norm
      have hmb := R.rpow_mul_base (R.rpow_nonneg (x := R.abs c) hqpos)
                    (R.tsumNonneg_nonneg (Classical.choose_spec a.mem)) (R.inv_pos hqpos)
      calc R.rpow (R.tsumNonneg (fun k => R.rpow (rowNorm (smul hp hq c a) k) q) (Classical.choose_spec (smul hp hq c a).mem)) (R.inv q)
          = R.rpow (R.rpow (R.abs c) q * R.tsumNonneg (fun k => R.rpow (rowNorm a k) q) (Classical.choose_spec a.mem)) (R.inv q) := by
            rw [htot_eq]
        _ = R.rpow (R.rpow (R.abs c) q) (R.inv q) *
            R.rpow (R.tsumNonneg (fun k => R.rpow (rowNorm a k) q) (Classical.choose_spec a.mem)) (R.inv q) := hmb
        _ = R.abs c * R.rpow (R.tsumNonneg (fun k => R.rpow (rowNorm a k) q) (Classical.choose_spec a.mem)) (R.inv q) := by
            rw [R.rpow_mul_exp (R.abs_nonneg c) hqpos (R.inv_pos hqpos), R.mul_inv_cancel hqne, R.rpow_one_exp (R.abs_nonneg c)]
    norm_add := fun a b => by
      have hppos := p_pos hp
      have hqpos := p_pos hq
      have hpne : p ≠ 0 := fun h => R.lt_irrefl 0 (h ▸ hppos)
      have hqne : q ≠ 0 := fun h => R.lt_irrefl 0 (h ▸ hqpos)
      have hrow_le : ∀ k, rowNorm (add hp hq a b) k ≤ rowNorm a k + rowNorm b k := fun k => by
        have hle : R.tsumNonneg (fun m => R.rpow (R.abs (a.val k m + b.val k m)) p) (Classical.choose (add hp hq a b).mem k) ≤
                   R.rpow (rowNorm a k + rowNorm b k) p := by
          apply R.tsumNonneg_le; intro m
          have htri : R.finSum m (fun i => R.rpow (R.abs (a.val k i + b.val k i)) p) ≤
                      R.finSum m (fun i => R.rpow (R.abs (a.val k i) + R.abs (b.val k i)) p) :=
            R.finSum_le_finSum m fun i _ => R.rpow_le_rpow_base (R.abs_nonneg _) (R.abs_add _ _) hppos
          have hm1 := R.rpow_le_rpow_base (R.finSum_nonneg m fun _ _ => R.rpow_nonneg hppos) htri (R.inv_pos hppos)
          have hm2 := R.minkowski_fin m (fun i => R.abs (a.val k i)) (fun i => R.abs (b.val k i)) p hp
            (fun _ _ => R.abs_nonneg _) (fun _ _ => R.abs_nonneg _)
          have ha : R.rpow (R.finSum m (fun i => R.rpow (R.abs (a.val k i)) p)) (R.inv p) ≤ rowNorm a k :=
            R.rpow_le_rpow_base (R.finSum_nonneg m fun _ _ => R.rpow_nonneg hppos)
              (R.finSum_le_tsumNonneg (Classical.choose a.mem k) m) (R.inv_pos hppos)
          have hb : R.rpow (R.finSum m (fun i => R.rpow (R.abs (b.val k i)) p)) (R.inv p) ≤ rowNorm b k :=
            R.rpow_le_rpow_base (R.finSum_nonneg m fun _ _ => R.rpow_nonneg hppos)
              (R.finSum_le_tsumNonneg (Classical.choose b.mem k) m) (R.inv_pos hppos)
          have htot := R.le_trans hm1 (R.le_trans hm2 (R.add_le_add ha hb))
          have hpow := R.rpow_le_rpow_base (R.rpow_nonneg (R.inv_pos hppos)) htot hppos
          rwa [R.rpow_mul_exp (R.finSum_nonneg m fun _ _ => R.rpow_nonneg hppos) (R.inv_pos hppos) hppos,
               R.inv_mul_cancel hpne, R.rpow_one_exp (R.finSum_nonneg m fun _ _ => R.rpow_nonneg hppos)] at hpow
        have h2 := R.rpow_le_rpow_base (R.tsumNonneg_nonneg _) hle (R.inv_pos hppos)
        have hab_nn : 0 ≤ rowNorm a k + rowNorm b k := by
          have := R.add_le_add (rowNorm_nonneg hp a k) (rowNorm_nonneg hp b k); rwa [R.add_zero] at this
        rwa [R.rpow_mul_exp hab_nn hppos (R.inv_pos hppos), R.mul_inv_cancel hpne, R.rpow_one_exp hab_nn] at h2
      have htot_le : R.tsumNonneg (fun k => R.rpow (rowNorm (add hp hq a b) k) q) (Classical.choose_spec (add hp hq a b).mem) ≤
                     R.rpow (norm a + norm b) q := by
        apply R.tsumNonneg_le; intro n
        have hsum := R.finSum_le_finSum n fun k _ =>
          R.rpow_le_rpow_base (rowNorm_nonneg hp (add hp hq a b) k) (hrow_le k) hqpos
        have hm1 := R.rpow_le_rpow_base (R.finSum_nonneg n fun _ _ => R.rpow_nonneg hqpos) hsum (R.inv_pos hqpos)
        have hm2 := R.minkowski_fin n (rowNorm a) (rowNorm b) q hq
          (fun k _ => rowNorm_nonneg hp a k) (fun k _ => rowNorm_nonneg hp b k)
        have ha : R.rpow (R.finSum n (fun k => R.rpow (rowNorm a k) q)) (R.inv q) ≤ norm a :=
          R.rpow_le_rpow_base (R.finSum_nonneg n fun _ _ => R.rpow_nonneg hqpos)
            (R.finSum_le_tsumNonneg (Classical.choose_spec a.mem) n) (R.inv_pos hqpos)
        have hb : R.rpow (R.finSum n (fun k => R.rpow (rowNorm b k) q)) (R.inv q) ≤ norm b :=
          R.rpow_le_rpow_base (R.finSum_nonneg n fun _ _ => R.rpow_nonneg hqpos)
            (R.finSum_le_tsumNonneg (Classical.choose_spec b.mem) n) (R.inv_pos hqpos)
        have htot := R.le_trans hm1 (R.le_trans hm2 (R.add_le_add ha hb))
        have hpow := R.rpow_le_rpow_base (R.rpow_nonneg (R.inv_pos hqpos)) htot hqpos
        rwa [R.rpow_mul_exp (R.finSum_nonneg n fun _ _ => R.rpow_nonneg hqpos) (R.inv_pos hqpos) hqpos,
             R.inv_mul_cancel hqne, R.rpow_one_exp (R.finSum_nonneg n fun _ _ => R.rpow_nonneg hqpos)] at hpow
      have h2 := R.rpow_le_rpow_base (R.tsumNonneg_nonneg _) htot_le (R.inv_pos hqpos)
      have hab_nn : 0 ≤ norm a + norm b := by
        have := R.add_le_add (norm_nonneg hq a) (norm_nonneg hq b); rwa [R.add_zero] at this
      rwa [R.rpow_mul_exp hab_nn hqpos (R.inv_pos hqpos), R.mul_inv_cancel hqne, R.rpow_one_exp hab_nn] at h2
  }

-- Canonical basis vector e_{k, m} in (∑ ℓ_p)_q!
def basisVec (p q : R) (hp : 1 < p) (hq : 1 < q) (k0 m0 : Nat) : SumLpLq p q where
  val k m := if k = k0 ∧ m = m0 then 1 else 0
  mem := by
    have hppos := p_pos hp
    have hqpos := p_pos hq
    have hrow : ∀ k, R.BoundedNonneg (fun m => R.rpow (R.abs (if k = k0 ∧ m = m0 then 1 else 0)) p) := fun k =>
      ⟨fun _ => R.rpow_nonneg hppos, 1, fun n => by
        -- At most one term (m = m0) is 1, all others are 0!
        induction n with
        | zero => exact R.le_of_lt R.zero_lt_one
        | succ j ih =>
          rw [R.finSum]
          by_cases hkm : k = k0 ∧ j = m0
          · have hprev : R.finSum j (fun i => R.rpow (R.abs (if k = k0 ∧ i = m0 then 1 else 0)) p) = 0 := by
              rw [R.finSum_congr j (g := fun _ => 0) (fun i hi => by
                have hne : ¬ (k = k0 ∧ i = m0) := fun h => by omega
                rw [if_neg hne, R.abs_zero, R.rpow_zero_base]), R.finSum_const_zero]
            rw [hprev, R.zero_add, if_pos hkm, R.abs_of_nonneg (R.le_of_lt R.zero_lt_one), R.rpow_one_base hppos]
            exact R.le_refl 1
          · rw [if_neg hkm, R.abs_zero, R.rpow_zero_base, R.add_zero]; exact ih⟩
    refine ⟨hrow, fun _ => R.rpow_nonneg hqpos, 1, fun n => ?_⟩
    induction n with
    | zero => exact R.le_of_lt R.zero_lt_one
    | succ j ih =>
      rw [R.finSum]
      by_cases hj : j = k0
      · have hprev : R.finSum j (fun k => R.rpow (R.rpow (R.tsumNonneg _ (hrow k)) (R.inv p)) q) = 0 := by
          rw [R.finSum_congr j (g := fun _ => 0) (fun k hk => by
            have ht0 : R.tsumNonneg _ (hrow k) = 0 :=
              R.le_antisymm (R.tsumNonneg_le _ fun m => by
                rw [R.finSum_congr m (g := fun _ => 0) (fun i _ => by
                  have hne : ¬ (k = k0 ∧ i = m0) := fun h => by omega
                  rw [if_neg hne, R.abs_zero, R.rpow_zero_base]), R.finSum_const_zero]
                exact R.le_refl 0) (R.tsumNonneg_nonneg _)
            rw [ht0, R.rpow_zero_base, R.rpow_zero_base]), R.finSum_const_zero]
        rw [hprev, R.zero_add]
        have ht1 : R.tsumNonneg _ (hrow j) ≤ 1 := R.tsumNonneg_le (hrow j) fun m => by
          induction m with
          | zero => exact R.le_of_lt R.zero_lt_one
          | succ i ihi =>
            rw [R.finSum]
            by_cases hi : j = k0 ∧ i = m0
            · have hp0 : R.finSum i (fun t => R.rpow (R.abs (if j = k0 ∧ t = m0 then 1 else 0)) p) = 0 := by
                rw [R.finSum_congr i (g := fun _ => 0) (fun t ht => by
                  have hne : ¬ (j = k0 ∧ t = m0) := fun h => by omega
                  rw [if_neg hne, R.abs_zero, R.rpow_zero_base]), R.finSum_const_zero]
              rw [hp0, R.zero_add, if_pos hi, R.abs_of_nonneg (R.le_of_lt R.zero_lt_one), R.rpow_one_base hppos]
              exact R.le_refl 1
            · rw [if_neg hi, R.abs_zero, R.rpow_zero_base, R.add_zero]; exact ihi
        have h1 := R.rpow_le_rpow_base (R.tsumNonneg_nonneg (hrow j)) ht1 (R.inv_pos hppos)
        rw [R.rpow_one_base (R.inv_pos hppos)] at h1
        have h2 := R.rpow_le_rpow_base (R.rpow_nonneg (R.inv_pos hppos)) h1 hqpos
        rwa [R.rpow_one_base hqpos] at h2
      · have ht0 : R.tsumNonneg _ (hrow j) = 0 :=
          R.le_antisymm (R.tsumNonneg_le _ fun m => by
            rw [R.finSum_congr m (g := fun _ => 0) (fun i _ => by
              have hne : ¬ (j = k0 ∧ i = m0) := fun h => hj h.1
              rw [if_neg hne, R.abs_zero, R.rpow_zero_base]), R.finSum_const_zero]
            exact R.le_refl 0) (R.tsumNonneg_nonneg _)
        rw [ht0, R.rpow_zero_base, R.rpow_zero_base, R.add_zero]; exact ih

end SumLpLq

-- Exact definition of E-compactness and E-AP for E = (∑ ℓ_p)_q (indexed by ℕ × ℕ)!
-- A double sequence (y_{k,m}) in Y belongs to E(Y) iff (‖y_{k,m}‖) ∈ E = (∑ ℓ_p)_q,
-- and y ∈ E-co(y_{k,m}) iff ∃ e* ∈ B_{E*} such that y = ∑_{k,m} e*(e_{k,m}) y_{k,m}
-- (here expressed via any bijection Nat ≃ Nat × Nat, or directly: for our reduction
-- only row k = 0 is nonzero, so the series over (k, m) reduces to the single series over m!).
-- To be 100% faithful to Kim & Zheng (2020) Definition 11 with a single-indexed basis (e_n)_{n ∈ ℕ}:
-- Let π : Nat → Nat × Nat be ANY bijection (e.g. Cantor pairing inverse).
structure NatPairBijection where
  toPair : Nat → Nat × Nat
  ofPair : Nat × Nat → Nat
  left_inv : ∀ n, ofPair (toPair n) = n
  right_inv : ∀ km, toPair (ofPair km) = km

def IsSumLpLqSeq {Y : Type} [NormedSpace Y] (p q : R) (π : NatPairBijection) (y : Nat → Y) : Prop :=
  InSumLpLq p q (fun k m => NormedSpace.norm (y (π.ofPair (k, m))))

def SumLpLqCo {Y : Type} [NormedSpace Y] (p q : R) (hp : 1 < p) (hq : 1 < q)
    (π : NatPairBijection) (y : Nat → Y) (z : Y) : Prop :=
  letI := SumLpLq.mkNormedSpace p q hp hq
  ∃ f : BoundedLinearMap.Dual (SumLpLq p q),
    BoundedLinearMap.opNorm f ≤ 1 ∧
    HasSum (fun n => VecSpace.smul (f.toFun (SumLpLq.basisVec p q hp hq (π.toPair n).1 (π.toPair n).2)) (y n)) z

def IsSumLpLqCompact {Y : Type} [NormedSpace Y] (p q : R) (hp : 1 < p) (hq : 1 < q)
    (π : NatPairBijection) (K : Y → Prop) : Prop :=
  ∃ y : Nat → Y, IsSumLpLqSeq p q π y ∧ ∀ z, K z → SumLpLqCo p q hp hq π y z

def HasSumLpLqAP (Y : Type) [NormedSpace Y] (p q : R) (hp : 1 < p) (hq : 1 < q)
    (π : NatPairBijection) : Prop :=
  ∀ (K : Y → Prop), IsSumLpLqCompact p q hp hq π K → ∀ eps : R, 0 < eps →
    ∃ S : BoundedLinearMap Y Y, IsFiniteRank S ∧
      ∀ z, K z → NormedSpace.norm (vsub z (S.toFun z)) ≤ eps

-- ============================================================================
-- THEOREM 1 (SUBBASIS REDUCTION):
-- For ANY 1 < p, 1 < q (in particular 1 < q < p), ANY bijection π : ℕ ≃ ℕ × ℕ,
-- and ANY Banach space Y: if Y has the (∑ ℓ_p)_q-AP, then Y has the p-AP!
-- ============================================================================

theorem sumLpLq_AP_implies_pAP
    (p q : R) (hp : 1 < p) (hq : 1 < q) (π : NatPairBijection)
    (Y : Type) [BanachSpace Y]
    (hY : HasSumLpLqAP Y p q hp hq π) :
    HasPAP Y p := by
  intro K ⟨x, hx, hK⟩ eps heps
  -- Embed x : Nat → Y into the k = 0 row of (∑ ℓ_p)_q via π!
  let y : Nat → Y := fun n => if (π.toPair n).1 = 0 then x (π.toPair n).2 else VecSpace.zero
  have hy_seq : IsSumLpLqSeq p q π y := by
    unfold IsSumLpLqSeq InSumLpLq
    have hppos := p_pos hp
    have hqpos := p_pos hq
    have hval : ∀ k m, NormedSpace.norm (y (π.ofPair (k, m))) = if k = 0 then NormedSpace.norm (x m) else 0 := by
      intro k m
      dsimp only [y]
      rw [π.right_inv (k, m)]
      by_cases hk : k = 0
      · rw [if_pos hk, if_pos hk]
      · rw [if_neg hk, if_neg hk, norm_zero]
    have hrow : ∀ k, R.BoundedNonneg (fun m => R.rpow (R.abs (NormedSpace.norm (y (π.ofPair (k, m))))) p) := fun k => by
      by_cases hk : k = 0
      · refine ⟨fun _ => R.rpow_nonneg hppos, Classical.choose hx.2, fun n => ?_⟩
        have hcongr := R.finSum_congr n (f := fun m => R.rpow (R.abs (NormedSpace.norm (y (π.ofPair (k, m))))) p)
          (g := fun m => R.rpow (NormedSpace.norm (x m)) p) fun m _ => by
          rw [hval k m, if_pos hk, R.abs_of_nonneg (NormedSpace.norm_nonneg _)]
        rw [hcongr]
        exact Classical.choose_spec hx.2 n
      · refine ⟨fun _ => R.rpow_nonneg hppos, 0, fun n => ?_⟩
        have hcongr := R.finSum_congr n (f := fun m => R.rpow (R.abs (NormedSpace.norm (y (π.ofPair (k, m))))) p)
          (g := fun _ => 0) fun m _ => by
          rw [hval k m, if_neg hk, R.abs_zero, R.rpow_zero_base]
        rw [hcongr, R.finSum_const_zero]; exact R.le_refl 0
    refine ⟨hrow, fun _ => R.rpow_nonneg hqpos,
      R.rpow (R.rpow (R.tsumNonneg _ (hrow 0)) (R.inv p)) q, fun n => ?_⟩
    cases n with
    | zero => exact R.rpow_nonneg hqpos
    | succ j =>
      have htail : ∀ k, 0 < k → R.rpow (R.rpow (R.tsumNonneg _ (hrow k)) (R.inv p)) q = 0 := fun k hk => by
        have hk0 : k ≠ 0 := by omega
        have ht0 : R.tsumNonneg _ (hrow k) = 0 :=
          R.le_antisymm (R.tsumNonneg_le _ fun m => by
            rw [R.finSum_congr m (g := fun _ => 0) (fun i _ => by rw [hval k i, if_neg hk0, R.abs_zero, R.rpow_zero_base]),
                R.finSum_const_zero]
            exact R.le_refl 0) (R.tsumNonneg_nonneg _)
        rw [ht0, R.rpow_zero_base, R.rpow_zero_base]
      have hsum : R.finSum (j + 1) (fun k => R.rpow (R.rpow (R.tsumNonneg _ (hrow k)) (R.inv p)) q) =
                  R.rpow (R.rpow (R.tsumNonneg _ (hrow 0)) (R.inv p)) q := by
        induction j with
        | zero => simp [R.finSum, R.zero_add]
        | succ i ih => rw [R.finSum, ih, htail (i + 1) (by omega), R.add_zero]
      rw [hsum]; exact R.le_refl _
  -- Show K ⊆ SumLpLqCo p q hp hq π y!
  have hK_E : IsSumLpLqCompact p q hp hq π K := by
    refine ⟨y, hy_seq, fun z hz => ?_⟩
    rcases hK z hz with ⟨α, hα, hsum⟩
    letI := SumLpLq.mkNormedSpace p q hp hq
    -- Define the functional f ∈ Dual (SumLpLq p q) by f(a) = ∑_{m=0}^∞ α_m * a_{0, m}!
    have hppos := p_pos hp
    have hqpos := pConj_pos hp
    have hpq := inv_p_add_inv_pConj hp
    have habs_bdd : ∀ a : SumLpLq p q, R.BoundedNonneg (fun m => R.abs (α m * a.val 0 m)) := fun a => by
      refine ⟨fun _ => R.abs_nonneg _, SumLpLq.rowNorm a 0, fun n => ?_⟩
      have h1 : R.finSum n (fun m => R.abs (α m * a.val 0 m)) =
                R.finSum n (fun m => R.abs (a.val 0 m) * R.abs (α m)) :=
        R.finSum_congr n fun m _ => by rw [R.abs_mul, R.mul_comm]
      rw [h1]
      have hH := R.holder_fin n (fun m => R.abs (a.val 0 m)) (fun m => R.abs (α m)) p (pConj p)
        hppos hqpos hpq (fun _ _ => R.abs_nonneg _) (fun _ _ => R.abs_nonneg _)
      have ha_le : R.rpow (R.finSum n (fun m => R.rpow (R.abs (a.val 0 m)) p)) (R.inv p) ≤ SumLpLq.rowNorm a 0 :=
        R.rpow_le_rpow_base (R.finSum_nonneg n fun _ _ => R.rpow_nonneg hppos)
          (R.finSum_le_tsumNonneg (Classical.choose a.mem 0) n) (R.inv_pos hppos)
      have hb_le : R.rpow (R.finSum n (fun m => R.rpow (R.abs (α m)) (pConj p))) (R.inv (pConj p)) ≤ 1 := by
        have h := R.rpow_le_rpow_base (R.finSum_nonneg n fun _ _ => R.rpow_nonneg hqpos) (hα n) (R.inv_pos hqpos)
        rwa [R.rpow_one_base (R.inv_pos hqpos)] at h
      have hmul := R.le_trans (R.mul_le_mul_of_nonneg_right (R.rpow_nonneg (R.inv_pos hqpos)) ha_le)
                              (by simpa [R.mul_one] using R.mul_le_mul_of_nonneg_left (SumLpLq.rowNorm_nonneg hp a 0) hb_le)
      exact R.le_trans hH hmul
    have hex_sum : ∀ a : SumLpLq p q, ∃ s : R, HasSum (fun m => α m * a.val 0 m) s := fun a =>
      abs_summable_hasSum (fun m => α m * a.val 0 m) (habs_bdd a)
    let fFun : SumLpLq p q → R := fun a => Classical.choose (hex_sum a)
    have hfSum : ∀ a : SumLpLq p q, HasSum (fun m => α m * a.val 0 m) (fFun a) :=
      fun a => Classical.choose_spec (hex_sum a)
    have hf_add : ∀ a b : SumLpLq p q, fFun (VecSpace.add a b) = fFun a + fFun b := fun a b => by
      have hsum_ab : HasSum (fun m => α m * (a.val 0 m + b.val 0 m)) (fFun a + fFun b) := by
        intro d hd
        let d2 := d * R.inv (1 + 1)
        have hd2 := R.half_pos hd
        rcases hfSum a d2 hd2 with ⟨Na, hNa⟩
        rcases hfSum b d2 hd2 with ⟨Nb, hNb⟩
        refine ⟨Nat.max Na Nb, fun n hn => ?_⟩
        have hsplit : vecFinSum n (fun m => α m * (a.val 0 m + b.val 0 m)) =
                      vecFinSum n (fun m => α m * a.val 0 m) + vecFinSum n (fun m => α m * b.val 0 m) := by
          clear hNa hNb hn
          induction n with
          | zero => show (0 : R) = 0 + 0; rw [R.add_zero]
          | succ k ih =>
            show vecFinSum k (fun m => α m * (a.val 0 m + b.val 0 m)) + α k * (a.val 0 k + b.val 0 k) =
                 (vecFinSum k (fun m => α m * a.val 0 m) + α k * a.val 0 k) +
                 (vecFinSum k (fun m => α m * b.val 0 m) + α k * b.val 0 k)
            rw [ih, R.left_distrib]
            simp only [R.add_assoc, R.add_left_comm, R.add_comm]
        show R.abs (vecFinSum n (fun m => α m * (a.val 0 m + b.val 0 m)) - (fFun a + fFun b)) < d
        rw [hsplit]
        have hrearr : (vecFinSum n (fun m => α m * a.val 0 m) + vecFinSum n (fun m => α m * b.val 0 m)) - (fFun a + fFun b) =
            (vecFinSum n (fun m => α m * a.val 0 m) - fFun a) + (vecFinSum n (fun m => α m * b.val 0 m) - fFun b) := by
          simp only [R.sub_eq_add_neg, R.neg_add_distrib, R.add_assoc, R.add_left_comm, R.add_comm]
        rw [hrearr]
        have ha := hNa n (Nat.le_trans (Nat.le_max_left _ _) hn)
        have hb := hNb n (Nat.le_trans (Nat.le_max_right _ _) hn)
        have hsum2 := R.add_lt_add ha hb
        rw [R.half_add_half d] at hsum2
        exact R.lt_of_le_of_lt (R.abs_add _ _) hsum2
      exact tendsto_unique (hfSum (VecSpace.add a b)) hsum_ab
    have hf_smul : ∀ (c : R) (a : SumLpLq p q), fFun (VecSpace.smul c a) = c * fFun a := fun c a => by
      have hsum_ca : HasSum (fun m => α m * (c * a.val 0 m)) (c * fFun a) := by
        intro d hd
        let d' := d * R.inv (R.abs c + 1)
        have hc1 : 0 < R.abs c + 1 := by
          have h := R.add_lt_add_left (R.abs c) R.zero_lt_one; rw [R.add_zero] at h
          exact R.lt_of_le_of_lt (R.abs_nonneg c) h
        have hd' := R.mul_pos hd (R.inv_pos hc1)
        rcases hfSum a d' hd' with ⟨N, hN⟩
        refine ⟨N, fun n hn => ?_⟩
        have hfac : vecFinSum n (fun m => α m * (c * a.val 0 m)) = c * vecFinSum n (fun m => α m * a.val 0 m) := by
          clear hN hn
          induction n with
          | zero => show (0 : R) = c * 0; rw [R.mul_zero]
          | succ k ih =>
            show vecFinSum k (fun m => α m * (c * a.val 0 m)) + α k * (c * a.val 0 k) =
                 c * (vecFinSum k (fun m => α m * a.val 0 m) + α k * a.val 0 k)
            rw [ih, R.left_distrib, R.mul_left_comm c (α k)]
        show R.abs (vecFinSum n (fun m => α m * (c * a.val 0 m)) - c * fFun a) < d
        rw [hfac]
        have hdiff : c * vecFinSum n (fun m => α m * a.val 0 m) - c * fFun a =
                     c * (vecFinSum n (fun m => α m * a.val 0 m) - fFun a) := by
          rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.left_distrib, R.mul_neg]
        rw [hdiff, R.abs_mul]
        have h1 := R.mul_le_mul_of_nonneg_left (R.abs_nonneg c) (R.le_of_lt (hN n hn))
        have h2 : R.abs c * d' < (R.abs c + 1) * d' := by
          rw [R.mul_comm _ d', R.mul_comm _ d']
          exact R.mul_lt_mul_of_pos_left hd' (by simpa [R.add_zero] using R.add_lt_add_left (R.abs c) R.zero_lt_one)
        have hne : R.abs c + 1 ≠ 0 := fun h => R.lt_irrefl 0 (h ▸ hc1)
        have h3 : (R.abs c + 1) * d' = d := by
          show (R.abs c + 1) * (d * R.inv (R.abs c + 1)) = d
          rw [R.mul_comm d, ← R.mul_assoc, R.mul_inv_cancel hne, R.one_mul]
        rw [h3] at h2
        exact R.lt_of_le_of_lt h1 h2
      exact tendsto_unique (hfSum (VecSpace.smul c a)) hsum_ca
    have hf_bd : ∀ a : SumLpLq p q, R.abs (fFun a) ≤ 1 * SumLpLq.norm a := fun a => by
      rw [R.one_mul]
      have h1 : R.abs (fFun a) ≤ SumLpLq.rowNorm a 0 :=
        hasSum_norm_le (hfSum a) fun n => by
          have htri := norm_vecFinSum n (fun m => α m * a.val 0 m)
          have hbdd := R.finSum_le_tsumNonneg (habs_bdd a) n
          have hle := R.tsumNonneg_le (habs_bdd a) fun m => by
            have h1' : R.finSum m (fun i => R.abs (α i * a.val 0 i)) =
                       R.finSum m (fun i => R.abs (a.val 0 i) * R.abs (α i)) :=
              R.finSum_congr m fun i _ => by rw [R.abs_mul, R.mul_comm]
            rw [h1']
            have hH := R.holder_fin m (fun i => R.abs (a.val 0 i)) (fun i => R.abs (α i)) p (pConj p)
              hppos hqpos hpq (fun _ _ => R.abs_nonneg _) (fun _ _ => R.abs_nonneg _)
            have ha_le : R.rpow (R.finSum m (fun i => R.rpow (R.abs (a.val 0 i)) p)) (R.inv p) ≤ SumLpLq.rowNorm a 0 :=
              R.rpow_le_rpow_base (R.finSum_nonneg m fun _ _ => R.rpow_nonneg hppos)
                (R.finSum_le_tsumNonneg (Classical.choose a.mem 0) m) (R.inv_pos hppos)
            have hb_le : R.rpow (R.finSum m (fun i => R.rpow (R.abs (α i)) (pConj p))) (R.inv (pConj p)) ≤ 1 := by
              have h := R.rpow_le_rpow_base (R.finSum_nonneg m fun _ _ => R.rpow_nonneg hqpos) (hα m) (R.inv_pos hqpos)
              rwa [R.rpow_one_base (R.inv_pos hqpos)] at h
            exact R.le_trans hH (R.le_trans (R.mul_le_mul_of_nonneg_right (R.rpow_nonneg (R.inv_pos hqpos)) ha_le)
              (by simpa [R.mul_one] using R.mul_le_mul_of_nonneg_left (SumLpLq.rowNorm_nonneg hp a 0) hb_le))
          exact R.le_trans htri (R.le_trans hbdd hle)
      exact R.le_trans h1 (SumLpLq.rowNorm_le_norm hp hq a 0)
    let f : BoundedLinearMap.Dual (SumLpLq p q) := {
      toFun := fFun
      map_add := hf_add
      map_smul := hf_smul
      bound := ⟨1, R.le_of_lt R.zero_lt_one, hf_bd⟩
    }
    -- Compute f(e_{0, m}) = α m!
    have hf_basis : ∀ m, f.toFun (SumLpLq.basisVec p q hp hq 0 m) = α m := fun m => by
      have hsum_m : HasSum (fun i => α i * (SumLpLq.basisVec p q hp hq 0 m).val 0 i) (α m) := by
        intro d hd
        refine ⟨m + 1, fun n hn => ?_⟩
        have heq : vecFinSum n (fun i => α i * (SumLpLq.basisVec p q hp hq 0 m).val 0 i) = α m := by
          have hnm : n = (m + 1) + (n - (m + 1)) := by omega
          rw [hnm, vecFinSum_split (m + 1) (n - (m + 1))]
          have htail : vecFinSum (n - (m + 1)) (fun i => α (m + 1 + i) * (if 0 = 0 ∧ m + 1 + i = m then 1 else 0)) = 0 := by
            generalize n - (m + 1) = r
            induction r with
            | zero => rfl
            | succ j ih =>
              show vecFinSum j _ + α (m + 1 + j) * (if 0 = 0 ∧ m + 1 + j = m then 1 else 0) = 0
              have hne : ¬ (0 = 0 ∧ m + 1 + j = m) := fun h => by omega
              rw [ih, if_neg hne, R.mul_zero, R.add_zero]
          have hhead : vecFinSum (m + 1) (fun i => α i * (if 0 = 0 ∧ i = m then 1 else 0)) = α m := by
            rw [vecFinSum]
            have hprev : vecFinSum m (fun i => α i * (if 0 = 0 ∧ i = m then 1 else 0)) = 0 := by
              have h0 : ∀ t, t ≤ m → vecFinSum t (fun i => α i * (if 0 = 0 ∧ i = m then 1 else 0)) = 0 := by
                intro t ht; induction t with
                | zero => rfl
                | succ j ih =>
                  show vecFinSum j _ + α j * (if 0 = 0 ∧ j = m then 1 else 0) = 0
                  have hne : ¬ (0 = 0 ∧ j = m) := fun h => by omega
                  rw [ih (by omega), if_neg hne, R.mul_zero, R.add_zero]
              exact h0 m (Nat.le_refl m)
            show vecFinSum m _ + α m * (if 0 = 0 ∧ m = m then 1 else 0) = α m
            rw [hprev, R.zero_add, if_pos ⟨rfl, rfl⟩, R.mul_one]
          show vecFinSum (m + 1) (fun i => α i * (if 0 = 0 ∧ i = m then 1 else 0)) +
               vecFinSum (n - (m + 1)) (fun i => α (m + 1 + i) * (if 0 = 0 ∧ m + 1 + i = m then 1 else 0)) = α m
          rw [hhead, htail, R.add_zero]
        show R.abs (vecFinSum n (fun i => α i * (SumLpLq.basisVec p q hp hq 0 m).val 0 i) - α m) < d
        rw [heq, R.sub_self, R.abs_zero]; exact hd
      exact tendsto_unique (hfSum (SumLpLq.basisVec p q hp hq 0 m)) hsum_m
    -- Show HasSum (fun n => f(e_{π n}) • y n) z!
    -- Since terms with (π n).1 ≠ 0 are 0 and the series ∑_m α_m x_m converges ABSOLUTELY (by Holder),
    -- any enumeration of the nonzero terms converges to the same limit z!
    refine ⟨f, BoundedLinearMap.opNorm_le f (R.le_of_lt R.zero_lt_one) hf_bd, ?_⟩
    -- Absolute summability of ‖α_m x_m‖ = |α_m| ‖x_m‖:
    have hαx_abs : R.BoundedNonneg (fun m => NormedSpace.norm (VecSpace.smul (α m) (x m))) := by
      refine ⟨fun _ => NormedSpace.norm_nonneg _,
        R.rpow (R.tsumNonneg _ hx) (R.inv p), fun n => ?_⟩
      have h1 : R.finSum n (fun m => NormedSpace.norm (VecSpace.smul (α m) (x m))) =
                R.finSum n (fun m => NormedSpace.norm (x m) * R.abs (α m)) :=
        R.finSum_congr n fun m _ => by rw [NormedSpace.norm_smul, R.mul_comm]
      rw [h1]
      have hH := R.holder_fin n (fun m => NormedSpace.norm (x m)) (fun m => R.abs (α m)) p (pConj p)
        hppos hqpos hpq (fun _ _ => NormedSpace.norm_nonneg _) (fun _ _ => R.abs_nonneg _)
      have ha_le := R.rpow_le_rpow_base (R.finSum_nonneg n fun _ _ => R.rpow_nonneg hppos)
        (R.finSum_le_tsumNonneg hx n) (R.inv_pos hppos)
      have hb_le : R.rpow (R.finSum n (fun m => R.rpow (R.abs (α m)) (pConj p))) (R.inv (pConj p)) ≤ 1 := by
        have h := R.rpow_le_rpow_base (R.finSum_nonneg n fun _ _ => R.rpow_nonneg hqpos) (hα n) (R.inv_pos hqpos)
        rwa [R.rpow_one_base (R.inv_pos hqpos)] at h
      exact R.le_trans hH (R.le_trans (R.mul_le_mul_of_nonneg_right (R.rpow_nonneg (R.inv_pos hqpos)) ha_le)
        (by simpa [R.mul_one] using R.mul_le_mul_of_nonneg_left (R.rpow_nonneg (R.inv_pos hppos)) hb_le))
    -- Given d > 0: pick M such that tail ∑_{m ≥ M} ‖α_m x_m‖ < d/2 AND ‖∑_{m < M} α_m x_m - z‖ < d/2.
    -- Then pick N = max_{m < M} (π.ofPair (0, m) + 1).
    -- For all n ≥ N, the partial sum ∑_{i < n} f(e_{π i}) • y i equals
    -- (∑_{m < M} α_m x_m) + (finite sum of α_m x_m for distinct m ≥ M),
    -- whose distance to ∑_{m < M} α_m x_m is ≤ tail ∑_{m ≥ M} ‖α_m x_m‖ < d/2!
    intro d hd
    let d2 := d * R.inv (1 + 1)
    have hd2 := R.half_pos hd
    rcases hsum d2 hd2 with ⟨M1, hM1⟩
    rcases R.tsumNonneg_tail hαx_abs hd2 with ⟨M2, hM2⟩
    let M := Nat.max M1 M2
    -- Max index N covering { π.ofPair (0, m) | m < M }:
    have hcover : ∃ N : Nat, ∀ m, m < M → π.ofPair (0, m) < N := by
      clear hM1 hM2
      induction M with
      | zero => exact ⟨0, fun _ h => by omega⟩
      | succ k ih =>
        rcases ih with ⟨N, hN⟩
        exact ⟨Nat.max N (π.ofPair (0, k) + 1), fun m hm => by
          by_cases hmk : m < k
          · exact Nat.lt_of_lt_of_le (hN m hmk) (Nat.le_max_left _ _)
          · have heq : m = k := by omega
            rw [heq]; exact Nat.lt_of_lt_of_le (by omega) (Nat.le_max_right _ _)⟩
    rcases hcover with ⟨N, hN⟩
    refine ⟨N, fun n hn => ?_⟩
    -- Let g i := f(e_{π i}) • y i. Notice g i = if (π i).1 = 0 then α (π i).2 • x (π i).2 else 0!
    -- Split vecFinSum n g into terms with (π i).2 < M (which is EXACTLY vecFinSum M (fun m => α m • x m)!)
    -- plus terms with (π i).2 ≥ M (whose norm is ≤ tsum - finSum M < d2)!
    let g : Nat → Y := fun i => VecSpace.smul (f.toFun (SumLpLq.basisVec p q hp hq (π.toPair i).1 (π.toPair i).2)) (y i)
    let gLow : Nat → Y := fun i => if (π.toPair i).1 = 0 ∧ (π.toPair i).2 < M then g i else VecSpace.zero
    let gHigh : Nat → Y := fun i => if (π.toPair i).1 = 0 ∧ M ≤ (π.toPair i).2 then g i else VecSpace.zero
    have hg_split : ∀ i, g i = VecSpace.add (gLow i) (gHigh i) := fun i => by
      dsimp only [g, gLow, gHigh, y]
      by_cases h1 : (π.toPair i).1 = 0
      · by_cases h2 : (π.toPair i).2 < M
        · have hnot : ¬ ((π.toPair i).1 = 0 ∧ M ≤ (π.toPair i).2) := fun h => by omega
          rw [if_pos (And.intro h1 h2), if_neg hnot, VecSpace.add_zero]
        · have hge : M ≤ (π.toPair i).2 := by omega
          have hnot : ¬ ((π.toPair i).1 = 0 ∧ (π.toPair i).2 < M) := fun h => h2 h.2
          rw [if_neg hnot, if_pos (And.intro h1 hge), vzero_add]
      · have hn1 : ¬ ((π.toPair i).1 = 0 ∧ (π.toPair i).2 < M) := fun h => h1 h.1
        have hn2 : ¬ ((π.toPair i).1 = 0 ∧ M ≤ (π.toPair i).2) := fun h => h1 h.1
        rw [if_neg hn1, if_neg hn2, if_neg h1, vsmul_zero, VecSpace.add_zero]
    have hsum_add : ∀ k (u v : Nat → Y),
        vecFinSum k (fun i => VecSpace.add (u i) (v i)) = VecSpace.add (vecFinSum k u) (vecFinSum k v) := by
      intro k u v; induction k with
      | zero => exact (VecSpace.add_zero VecSpace.zero).symm
      | succ j ih =>
        rw [vecFinSum, vecFinSum, vecFinSum, ih]
        have hlc : ∀ a b c : Y, VecSpace.add a (VecSpace.add b c) = VecSpace.add b (VecSpace.add a c) := fun a b c => by
          rw [← VecSpace.add_assoc, VecSpace.add_comm a b, VecSpace.add_assoc]
        rw [VecSpace.add_assoc (vecFinSum j u), hlc (vecFinSum j v) (u j),
            ← VecSpace.add_assoc (vecFinSum j u)]
    have hgn : vecFinSum n g = VecSpace.add (vecFinSum n gLow) (vecFinSum n gHigh) := by
      have hcongr : ∀ k, vecFinSum k g = vecFinSum k (fun i => VecSpace.add (gLow i) (gHigh i)) := fun k => by
        induction k with
        | zero => rfl
        | succ j ih => rw [vecFinSum, vecFinSum, ih, hg_split j]
      rw [hcongr n, hsum_add]
    -- Show vecFinSum n gLow = vecFinSum M (fun m => α m • x m) (by induction on M)!
    have hLow_eq : vecFinSum n gLow = vecFinSum M (fun m => VecSpace.smul (α m) (x m)) := by
      -- Prove for any t ≤ M: vecFinSum n (fun i => if (π i).1 = 0 ∧ (π i).2 < t then g i else 0) = vecFinSum t (α • x)
      have hind : ∀ t, t ≤ M →
          vecFinSum n (fun i => if (π.toPair i).1 = 0 ∧ (π.toPair i).2 < t then g i else VecSpace.zero) =
          vecFinSum t (fun m => VecSpace.smul (α m) (x m)) := by
        intro t ht
        induction t with
        | zero =>
          have h0 : ∀ k, vecFinSum k (fun i => if (π.toPair i).1 = 0 ∧ (π.toPair i).2 < 0 then g i else VecSpace.zero) = VecSpace.zero := fun k => by
            induction k with
            | zero => rfl
            | succ j ih =>
              rw [vecFinSum, ih, if_neg (fun h => by omega), VecSpace.add_zero]
          exact h0 n
        | succ t' ih =>
          rw [vecFinSum, ← ih (by omega)]
          -- Split indicator `< t' + 1` into `< t'` plus `= t'`!
          let idx := π.ofPair (0, t')
          have hidx_lt : idx < n := Nat.lt_of_lt_of_le (hN t' (by omega)) hn
          have hpt : ∀ k, vecFinSum k (fun i => if (π.toPair i).1 = 0 ∧ (π.toPair i).2 < t' + 1 then g i else VecSpace.zero) =
              VecSpace.add (vecFinSum k (fun i => if (π.toPair i).1 = 0 ∧ (π.toPair i).2 < t' then g i else VecSpace.zero))
                           (vecFinSum k (fun i => if i = idx then VecSpace.smul (α t') (x t') else VecSpace.zero)) := by
            intro k; rw [← hsum_add]
            induction k with
            | zero => rfl
            | succ j ihk =>
              rw [vecFinSum, vecFinSum, ihk]; congr 1
              by_cases hj : j = idx
              · subst hj
                have hp0 : π.toPair idx = (0, t') := π.right_inv (0, t')
                have hnlt : ¬ ((π.toPair idx).1 = 0 ∧ (π.toPair idx).2 < t') := by rw [hp0]; intro h; omega
                rw [if_pos (by rw [hp0]; exact ⟨rfl, by omega⟩), if_neg hnlt, if_pos rfl, vzero_add]
                dsimp only [g, y]
                rw [hp0, if_pos rfl, hf_basis t']
              · have hne : ¬ ((π.toPair j).1 = 0 ∧ (π.toPair j).2 = t') := fun h => by
                  apply hj
                  have hpair : π.toPair j = (0, t') := Prod.ext h.1 h.2
                  calc j = π.ofPair (π.toPair j) := (π.left_inv j).symm
                    _ = π.ofPair (0, t') := congrArg π.ofPair hpair
                rw [if_neg hj, VecSpace.add_zero]
                by_cases hlt : (π.toPair j).1 = 0 ∧ (π.toPair j).2 < t'
                · rw [if_pos ⟨hlt.1, by omega⟩, if_pos hlt]
                · have hnot : ¬ ((π.toPair j).1 = 0 ∧ (π.toPair j).2 < t' + 1) := fun h => by
                    by_cases he : (π.toPair j).2 = t'
                    · exact hne ⟨h.1, he⟩
                    · exact hlt ⟨h.1, by omega⟩
                  rw [if_neg hnot, if_neg hlt]
          rw [hpt n]
          congr 1
          -- Show vecFinSum n (fun i => if i = idx then v else 0) = v since idx < n!
          have hsingle : ∀ k (v : Y), idx < k →
              vecFinSum k (fun i => if i = idx then v else VecSpace.zero) = v := by
            intro k v hk; induction k with
            | zero => omega
            | succ j ihk =>
              rw [vecFinSum]
              by_cases hji : j = idx
              · subst hji
                have h0 : ∀ r, r ≤ idx → vecFinSum r (fun i => if i = idx then v else VecSpace.zero) = VecSpace.zero := by
                  intro r hr; induction r with
                  | zero => rfl
                  | succ s ihs => rw [vecFinSum, ihs (by omega), if_neg (by omega), VecSpace.add_zero]
                rw [h0 idx (Nat.le_refl idx), if_pos rfl, vzero_add]
              · rw [if_neg hji, VecSpace.add_zero, ihk (by omega)]
          exact hsingle n _ hidx_lt
      exact hind M (Nat.le_refl M)
    -- Bound norm (vecFinSum n gHigh) ≤ tsumNonneg hαx_abs - finSum M < d2!
    have hHigh_bd : NormedSpace.norm (vecFinSum n gHigh) < d2 := by
      have htri := norm_vecFinSum n gHigh
      -- Find K ≥ M such that ∀ i < n, (π.toPair i).2 < K!
      have hexK : ∃ K : Nat, M ≤ K ∧ ∀ i, i < n → (π.toPair i).2 < K := by
        clear hLow_eq hgn htri hn
        induction n with
        | zero => exact ⟨M, Nat.le_refl M, fun _ h => by omega⟩
        | succ j ih =>
          rcases ih with ⟨K, hMK, hK⟩
          exact ⟨Nat.max K ((π.toPair j).2 + 1), Nat.le_trans hMK (Nat.le_max_left _ _), fun i hi => by
            by_cases hij : i < j
            · exact Nat.lt_of_lt_of_le (hK i hij) (Nat.le_max_left _ _)
            · have heq : i = j := by omega
              rw [heq]; exact Nat.lt_of_lt_of_le (by omega) (Nat.le_max_right _ _)⟩
      rcases hexK with ⟨K, hMK, hK⟩
      -- Show R.finSum n (fun i => norm (gHigh i)) ≤ R.finSum K (norm (α • x)) - R.finSum M (norm (α • x))!
      -- By induction on t from M to K: sum of indicators for M ≤ (π i).2 < t ≤ finSum t - finSum M!
      have hind : ∀ t, M ≤ t →
          R.finSum n (fun i => if (π.toPair i).1 = 0 ∧ M ≤ (π.toPair i).2 ∧ (π.toPair i).2 < t
                               then NormedSpace.norm (g i) else 0) ≤
          R.finSum t (fun m => NormedSpace.norm (VecSpace.smul (α m) (x m))) -
          R.finSum M (fun m => NormedSpace.norm (VecSpace.smul (α m) (x m))) := by
        intro t ht
        have hd : t = M + (t - M) := by omega
        rw [hd]
        generalize t - M = r
        induction r with
        | zero =>
          rw [Nat.add_zero, R.sub_self]
          rw [R.finSum_congr n (g := fun _ => 0) (fun i _ => by rw [if_neg (fun h => by omega)]), R.finSum_const_zero]
          exact R.le_refl 0
        | succ j ih =>
          rw [Nat.add_succ]
          let m0 := M + j
          let idx := π.ofPair (0, m0)
          have hsplit : R.finSum n (fun i => if (π.toPair i).1 = 0 ∧ M ≤ (π.toPair i).2 ∧ (π.toPair i).2 < m0 + 1
                                             then NormedSpace.norm (g i) else 0) =
              R.finSum n (fun i => if (π.toPair i).1 = 0 ∧ M ≤ (π.toPair i).2 ∧ (π.toPair i).2 < m0
                                   then NormedSpace.norm (g i) else 0) +
              R.finSum n (fun i => if i = idx then NormedSpace.norm (VecSpace.smul (α m0) (x m0)) else 0) := by
            rw [← R.finSum_add]
            exact R.finSum_congr n fun i _ => by
              by_cases hi : i = idx
              · subst hi
                have hp0 : π.toPair idx = (0, m0) := π.right_inv (0, m0)
                rw [if_pos (by rw [hp0]; exact ⟨rfl, by omega, by omega⟩),
                    if_neg (by rw [hp0]; intro h; omega), if_pos rfl, R.zero_add]
                dsimp only [g, y]; rw [hp0, if_pos rfl, hf_basis m0]
              · have hne : ¬ ((π.toPair i).1 = 0 ∧ (π.toPair i).2 = m0) := fun h => by
                  apply hi
                  have hpair : π.toPair i = (0, m0) := Prod.ext h.1 h.2
                  calc i = π.ofPair (π.toPair i) := (π.left_inv i).symm
                    _ = π.ofPair (0, m0) := congrArg π.ofPair hpair
                rw [if_neg hi, R.add_zero]
                by_cases hlt : (π.toPair i).1 = 0 ∧ M ≤ (π.toPair i).2 ∧ (π.toPair i).2 < m0
                · rw [if_pos ⟨hlt.1, hlt.2.1, by omega⟩, if_pos hlt]
                · have hnot : ¬ ((π.toPair i).1 = 0 ∧ M ≤ (π.toPair i).2 ∧ (π.toPair i).2 < m0 + 1) := fun h => by
                    by_cases he : (π.toPair i).2 = m0
                    · exact hne ⟨h.1, he⟩
                    · exact hlt ⟨h.1, h.2.1, by omega⟩
                  rw [if_neg hnot, if_neg hlt]
          have hsingle_le : ∀ k (v : R), 0 ≤ v →
              R.finSum k (fun i => if i = idx then v else 0) ≤ v := by
            intro k v hv; induction k with
            | zero => exact hv
            | succ s ihs =>
              rw [R.finSum]
              by_cases hsi : s = idx
              · subst hsi
                have h0 : ∀ r, r ≤ idx → R.finSum r (fun i => if i = idx then v else 0) = 0 := by
                  intro r hr; induction r with
                  | zero => rfl
                  | succ u ihu => rw [R.finSum, ihu (by omega), if_neg (by omega), R.add_zero]
                rw [h0 idx (Nat.le_refl idx), if_pos rfl, R.zero_add]; exact R.le_refl v
              · rw [if_neg hsi, R.add_zero]; exact ihs
          rw [hsplit, R.finSum]
          have hrhs : (R.finSum m0 (fun m => NormedSpace.norm (VecSpace.smul (α m) (x m))) +
                       NormedSpace.norm (VecSpace.smul (α m0) (x m0))) -
                      R.finSum M (fun m => NormedSpace.norm (VecSpace.smul (α m) (x m))) =
                      (R.finSum m0 (fun m => NormedSpace.norm (VecSpace.smul (α m) (x m))) -
                       R.finSum M (fun m => NormedSpace.norm (VecSpace.smul (α m) (x m)))) +
                      NormedSpace.norm (VecSpace.smul (α m0) (x m0)) := by
            simp only [R.sub_eq_add_neg, R.add_assoc, R.add_left_comm, R.add_comm]
          rw [hrhs]
          exact R.add_le_add ih (hsingle_le n _ (NormedSpace.norm_nonneg _))
      have hcongr : R.finSum n (fun i => NormedSpace.norm (gHigh i)) =
                    R.finSum n (fun i => if (π.toPair i).1 = 0 ∧ M ≤ (π.toPair i).2 ∧ (π.toPair i).2 < K
                                         then NormedSpace.norm (g i) else 0) :=
        R.finSum_congr n fun i hi => by
          dsimp only [gHigh]
          by_cases h1 : (π.toPair i).1 = 0 ∧ M ≤ (π.toPair i).2
          · rw [if_pos h1, if_pos ⟨h1.1, h1.2, hK i hi⟩]
          · have hnot : ¬ ((π.toPair i).1 = 0 ∧ M ≤ (π.toPair i).2 ∧ (π.toPair i).2 < K) := fun h => h1 ⟨h.1, h.2.1⟩
            rw [if_neg h1, if_neg hnot, norm_zero]
      rw [hcongr] at htri
      have hle1 := R.le_trans htri (hind K hMK)
      have hle2 : R.finSum K (fun m => NormedSpace.norm (VecSpace.smul (α m) (x m))) -
                  R.finSum M (fun m => NormedSpace.norm (VecSpace.smul (α m) (x m))) ≤
                  R.tsumNonneg _ hαx_abs - R.finSum M (fun m => NormedSpace.norm (VecSpace.smul (α m) (x m))) := by
        rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.add_comm _ (-R.finSum M _), R.add_comm (R.tsumNonneg _ _)]
        exact R.add_le_add_left _ (R.finSum_le_tsumNonneg hαx_abs K)
      exact R.lt_of_le_of_lt (R.le_trans hle1 hle2) (hM2 M (Nat.le_max_right M1 M2))
    -- Combine: ‖vecFinSum n g - z‖ ≤ ‖vecFinSum M (α•x) - z‖ + ‖vecFinSum n gHigh‖ < d/2 + d/2 = d!
    show NormedSpace.norm (vsub (vecFinSum n g) z) < d
    rw [hgn, hLow_eq]
    have hrearr : vsub (VecSpace.add (vecFinSum M (fun m => VecSpace.smul (α m) (x m))) (vecFinSum n gHigh)) z =
                  VecSpace.add (vsub (vecFinSum M (fun m => VecSpace.smul (α m) (x m))) z) (vecFinSum n gHigh) := by
      unfold vsub
      rw [VecSpace.add_assoc, VecSpace.add_comm (vecFinSum n gHigh), ← VecSpace.add_assoc]
    rw [hrearr]
    have h1 := NormedSpace.norm_add (vsub (vecFinSum M (fun m => VecSpace.smul (α m) (x m))) z) (vecFinSum n gHigh)
    have h2 := hM1 M (Nat.le_max_left M1 M2)
    have htot := R.add_lt_add h2 hHigh_bd
    rw [R.half_add_half d] at htot
    exact R.lt_of_le_of_lt h1 htot
  exact hY K hK_E eps heps

-- ============================================================================
-- SECTION 5C: ELEMENTARY PROOF OF CHOI-KIM LIFTING (X* has p-AP ⇒ X has p-AP)
-- ============================================================================

-- Helper: 2^{-k} in R
noncomputable def powHalf : Nat → R
  | 0 => 1
  | k + 1 => powHalf k * R.inv (1 + 1)

theorem powHalf_pos (k : Nat) : 0 < powHalf k := by
  induction k with
  | zero => exact R.zero_lt_one
  | succ j ih => exact R.half_pos ih

theorem finSum_powHalf_le (n : Nat) : R.finSum n powHalf ≤ 1 + 1 := by
  -- Prove finSum n powHalf + powHalf n = 2 - powHalf n? Even simpler:
  -- finSum n powHalf + powHalf (n - 1) = 2 for n ≥ 1, or directly:
  -- finSum n powHalf + (1 + 1) * powHalf n = 1 + 1!
  -- Check: n = 0: 0 + 2 * 1 = 2.
  -- n -> n + 1: finSum n + powHalf n + 2 * (powHalf n / 2) = finSum n + 2 * powHalf n = 2!!
  have heq : R.finSum n powHalf + (1 + 1) * powHalf n = 1 + 1 := by
    induction n with
    | zero => simp [R.finSum, powHalf, R.zero_add, R.mul_one]
    | succ k ih =>
      rw [R.finSum, powHalf]
      have h2 : (0 : R) < 1 + 1 := by
        have := R.add_lt_add R.zero_lt_one R.zero_lt_one; rwa [R.add_zero] at this
      have h2ne : (1 : R) + 1 ≠ 0 := fun h => R.lt_irrefl 0 (h ▸ h2)
      have hmul : (1 + 1) * (powHalf k * R.inv (1 + 1)) = powHalf k := by
        rw [R.mul_comm (powHalf k), ← R.mul_assoc, R.mul_inv_cancel h2ne, R.one_mul]
      rw [hmul, R.add_assoc]
      have h2p : powHalf k + powHalf k = (1 + 1) * powHalf k := by
        rw [R.right_distrib, R.one_mul]
      rw [h2p]; exact ih
  have hnn : 0 ≤ (1 + 1) * powHalf n := by
    have h2 : (0 : R) < 1 + 1 := by
      have := R.add_lt_add R.zero_lt_one R.zero_lt_one; rwa [R.add_zero] at this
    exact R.mul_nonneg (R.le_of_lt h2) (R.le_of_lt (powHalf_pos n))
  have h1 := R.add_le_add_left (R.finSum n powHalf) hnn
  rw [R.add_zero, heq] at h1
  exact h1

-- Weak ℓ_p norm of a sequence u : Nat → X
def BoundedWeakLp {X : Type} [NormedSpace X] (p : R) (u : Nat → X) : Prop :=
  ∃ M : R, 0 ≤ M ∧ ∀ (n : Nat) (f : BoundedLinearMap.Dual X),
    BoundedLinearMap.opNorm f ≤ 1 →
    R.rpow (R.finSum n (fun i => R.rpow (R.abs (f.toFun (u i))) p)) (R.inv p) ≤ M

noncomputable def weakLpNorm {X : Type} [NormedSpace X] (p : R) (hp : 1 < p)
    (u : Nat → X) (hu : BoundedWeakLp p u) : R :=
  R.sSup (fun r => ∃ (n : Nat) (f : BoundedLinearMap.Dual X),
      BoundedLinearMap.opNorm f ≤ 1 ∧
      r = R.rpow (R.finSum n (fun i => R.rpow (R.abs (f.toFun (u i))) p)) (R.inv p))
    ⟨0, 0, BoundedLinearMap.blmZero,
      BoundedLinearMap.opNorm_le _ (R.le_of_lt R.zero_lt_one) (fun v => by
        show R.abs 0 ≤ 1 * NormedSpace.norm v; rw [R.abs_zero, R.one_mul]; exact NormedSpace.norm_nonneg v),
      by rw [R.finSum_zero, R.rpow_zero_base]⟩
    ⟨Classical.choose hu, fun _ ⟨n, f, hf, hr⟩ => hr ▸ (Classical.choose_spec hu).2 n f hf⟩

theorem weakLpNorm_nonneg {X : Type} [NormedSpace X] {p : R} (hp : 1 < p)
    {u : Nat → X} (hu : BoundedWeakLp p u) : 0 ≤ weakLpNorm p hp u hu :=
  R.le_sSup ⟨0, BoundedLinearMap.blmZero,
    BoundedLinearMap.opNorm_le _ (R.le_of_lt R.zero_lt_one) (fun v => by
      show R.abs 0 ≤ 1 * NormedSpace.norm v; rw [R.abs_zero, R.one_mul]; exact NormedSpace.norm_nonneg v),
    by rw [R.finSum_zero, R.rpow_zero_base]⟩

theorem le_weakLpNorm {X : Type} [NormedSpace X] {p : R} (hp : 1 < p)
    {u : Nat → X} (hu : BoundedWeakLp p u) (n : Nat) (f : BoundedLinearMap.Dual X)
    (hf : BoundedLinearMap.opNorm f ≤ 1) :
    R.rpow (R.finSum n (fun i => R.rpow (R.abs (f.toFun (u i))) p)) (R.inv p) ≤ weakLpNorm p hp u hu :=
  R.le_sSup ⟨n, f, hf, rfl⟩

theorem weakLpNorm_le {X : Type} [NormedSpace X] {p : R} (hp : 1 < p)
    {u : Nat → X} (hu : BoundedWeakLp p u) {M : R}
    (hM : ∀ (n : Nat) (f : BoundedLinearMap.Dual X), BoundedLinearMap.opNorm f ≤ 1 →
      R.rpow (R.finSum n (fun i => R.rpow (R.abs (f.toFun (u i))) p)) (R.inv p) ≤ M) :
    weakLpNorm p hp u hu ≤ M :=
  R.sSup_le fun _ ⟨n, f, hf, hr⟩ => hr ▸ hM n f hf

def truncSeq {X : Type} [VecSpace X] (N : Nat) (u : Nat → X) : Nat → X :=
  fun i => if i < N then u i else VecSpace.zero

def tailSeq {X : Type} [VecSpace X] (N : Nat) (u : Nat → X) : Nat → X :=
  fun i => if N ≤ i then u i else VecSpace.zero

theorem boundedWeakLp_tail {X : Type} [NormedSpace X] {p : R} (hp : 1 < p)
    {u : Nat → X} (hu : BoundedWeakLp p u) (N : Nat) : BoundedWeakLp p (tailSeq N u) := by
  have hppos := p_pos hp
  refine ⟨Classical.choose hu, (Classical.choose_spec hu).1, fun n f hf => ?_⟩
  have hle : R.finSum n (fun i => R.rpow (R.abs (f.toFun (tailSeq N u i))) p) ≤
             R.finSum n (fun i => R.rpow (R.abs (f.toFun (u i))) p) :=
    R.finSum_le_finSum n fun i _ => by
      dsimp only [tailSeq]
      by_cases hi : N ≤ i
      · rw [ite_eq_left hi]; exact R.le_refl _
      · rw [ite_eq_right hi, BoundedLinearMap.dual_map_zero, R.abs_zero, R.rpow_zero_base]
        exact R.rpow_nonneg hppos
  exact R.le_trans (R.rpow_le_rpow_base (R.finSum_nonneg n fun _ _ => R.rpow_nonneg hppos) hle (R.inv_pos hppos))
                   ((Classical.choose_spec hu).2 n f hf)

theorem boundedWeakLp_trunc {X : Type} [NormedSpace X] {p : R} (hp : 1 < p)
    {u : Nat → X} (hu : BoundedWeakLp p u) (N : Nat) : BoundedWeakLp p (truncSeq N u) := by
  have hppos := p_pos hp
  refine ⟨Classical.choose hu, (Classical.choose_spec hu).1, fun n f hf => ?_⟩
  have hle : R.finSum n (fun i => R.rpow (R.abs (f.toFun (truncSeq N u i))) p) ≤
             R.finSum n (fun i => R.rpow (R.abs (f.toFun (u i))) p) :=
    R.finSum_le_finSum n fun i _ => by
      dsimp only [truncSeq]
      by_cases hi : i < N
      · rw [ite_eq_left hi]; exact R.le_refl _
      · rw [ite_eq_right hi, BoundedLinearMap.dual_map_zero, R.abs_zero, R.rpow_zero_base]
        exact R.rpow_nonneg hppos
  exact R.le_trans (R.rpow_le_rpow_base (R.finSum_nonneg n fun _ _ => R.rpow_nonneg hppos) hle (R.inv_pos hppos))
                   ((Classical.choose_spec hu).2 n f hf)

-- The space ℓ_p^u(X): unconditionally weakly p-summable sequences in X!
def InLpu {X : Type} [NormedSpace X] (p : R) (hp : 1 < p) (u : Nat → X) : Prop :=
  ∃ hu : BoundedWeakLp p u, ∀ eps : R, 0 < eps →
    ∃ N : Nat, weakLpNorm p hp (tailSeq N u) (boundedWeakLp_tail hp hu N) < eps

structure Lpu (X : Type) [NormedSpace X] (p : R) (hp : 1 < p) where
  val : Nat → X
  mem : InLpu p hp val

namespace Lpu

theorem ext {X : Type} [NormedSpace X] {p : R} {hp : 1 < p} {u v : Lpu X p hp}
    (h : ∀ i, u.val i = v.val i) : u = v := by
  cases u; cases v; congr; funext i; exact h i

noncomputable def norm {X : Type} [NormedSpace X] {p : R} {hp : 1 < p} (u : Lpu X p hp) : R :=
  weakLpNorm p hp u.val (Classical.choose u.mem)

theorem norm_nonneg {X : Type} [NormedSpace X] {p : R} {hp : 1 < p} (u : Lpu X p hp) : 0 ≤ norm u :=
  weakLpNorm_nonneg hp _

theorem boundedWeakLp_add {X : Type} [NormedSpace X] {p : R} (hp : 1 < p)
    {u v : Nat → X} (hu : BoundedWeakLp p u) (hv : BoundedWeakLp p v) :
    BoundedWeakLp p (fun i => VecSpace.add (u i) (v i)) := by
  have hppos := p_pos hp
  refine ⟨weakLpNorm p hp u hu + weakLpNorm p hp v hv,
    by have := R.add_le_add (weakLpNorm_nonneg hp hu) (weakLpNorm_nonneg hp hv); rwa [R.add_zero] at this,
    fun n f hf => ?_⟩
  have htri : R.finSum n (fun i => R.rpow (R.abs (f.toFun (VecSpace.add (u i) (v i)))) p) ≤
              R.finSum n (fun i => R.rpow (R.abs (f.toFun (u i)) + R.abs (f.toFun (v i))) p) :=
    R.finSum_le_finSum n fun i _ => by
      rw [f.map_add]; exact R.rpow_le_rpow_base (R.abs_nonneg _) (R.abs_add _ _) hppos
  have h1 := R.rpow_le_rpow_base (R.finSum_nonneg n fun _ _ => R.rpow_nonneg hppos) htri (R.inv_pos hppos)
  have h2 := R.minkowski_fin n (fun i => R.abs (f.toFun (u i))) (fun i => R.abs (f.toFun (v i))) p hp
    (fun _ _ => R.abs_nonneg _) (fun _ _ => R.abs_nonneg _)
  exact R.le_trans h1 (R.le_trans h2 (R.add_le_add (le_weakLpNorm hp hu n f hf) (le_weakLpNorm hp hv n f hf)))

theorem boundedWeakLp_smul {X : Type} [NormedSpace X] {p : R} (hp : 1 < p)
    (c : R) {u : Nat → X} (hu : BoundedWeakLp p u) :
    BoundedWeakLp p (fun i => VecSpace.smul c (u i)) := by
  have hppos := p_pos hp
  have hpne : p ≠ 0 := fun h => R.lt_irrefl 0 (h ▸ hppos)
  refine ⟨R.abs c * weakLpNorm p hp u hu, R.mul_nonneg (R.abs_nonneg c) (weakLpNorm_nonneg hp hu),
    fun n f hf => ?_⟩
  have heq : R.finSum n (fun i => R.rpow (R.abs (f.toFun (VecSpace.smul c (u i)))) p) =
             R.rpow (R.abs c) p * R.finSum n (fun i => R.rpow (R.abs (f.toFun (u i))) p) := by
    rw [← R.finSum_mul_left]
    exact R.finSum_congr n fun i _ => by
      rw [BoundedLinearMap.dual_map_smul, R.abs_mul, R.rpow_mul_base (R.abs_nonneg c) (R.abs_nonneg _) hppos]
  rw [heq, R.rpow_mul_base (R.rpow_nonneg hppos) (R.finSum_nonneg n fun _ _ => R.rpow_nonneg hppos) (R.inv_pos hppos),
      R.rpow_mul_exp (R.abs_nonneg c) hppos (R.inv_pos hppos), R.mul_inv_cancel hpne,
      R.rpow_one_exp (R.abs_nonneg c)]
  exact R.mul_le_mul_of_nonneg_left (R.abs_nonneg c) (le_weakLpNorm hp hu n f hf)

def zero {X : Type} [NormedSpace X] (p : R) (hp : 1 < p) : Lpu X p hp where
  val _ := VecSpace.zero
  mem := by
    have h0 : BoundedWeakLp p (fun _ : Nat => (VecSpace.zero : X)) :=
      ⟨0, R.le_refl 0, fun n f _ => by
        rw [R.finSum_congr n (g := fun _ => 0) (fun _ _ => by rw [BoundedLinearMap.dual_map_zero, R.abs_zero, R.rpow_zero_base]),
            R.finSum_const_zero, R.rpow_zero_base]; exact R.le_refl 0⟩
    refine ⟨h0, fun eps heps => ⟨0, ?_⟩⟩
    have hle : weakLpNorm p hp (tailSeq 0 (fun _ : Nat => (VecSpace.zero : X))) (boundedWeakLp_tail hp h0 0) ≤ 0 :=
      weakLpNorm_le hp _ fun n f _ => by
        rw [R.finSum_congr n (g := fun _ => 0) (fun i _ => by
          dsimp only [tailSeq]; rw [ite_eq_left (Nat.zero_le i), BoundedLinearMap.dual_map_zero, R.abs_zero, R.rpow_zero_base]),
          R.finSum_const_zero, R.rpow_zero_base]; exact R.le_refl 0
    exact R.lt_of_le_of_lt hle heps

def add {X : Type} [NormedSpace X] {p : R} {hp : 1 < p} (u v : Lpu X p hp) : Lpu X p hp where
  val i := VecSpace.add (u.val i) (v.val i)
  mem := by
    have hu := Classical.choose u.mem
    have hv := Classical.choose v.mem
    refine ⟨boundedWeakLp_add hp hu hv, fun eps heps => ?_⟩
    let e2 := eps * R.inv (1 + 1)
    have he2 := R.half_pos heps
    rcases Classical.choose_spec u.mem e2 he2 with ⟨Nu, hNu⟩
    rcases Classical.choose_spec v.mem e2 he2 with ⟨Nv, hNv⟩
    let N := Nat.max Nu Nv
    refine ⟨N, ?_⟩
    have hle : weakLpNorm p hp (tailSeq N (fun i => VecSpace.add (u.val i) (v.val i)))
                 (boundedWeakLp_tail hp (boundedWeakLp_add hp hu hv) N) ≤
               weakLpNorm p hp (tailSeq Nu u.val) (boundedWeakLp_tail hp hu Nu) +
               weakLpNorm p hp (tailSeq Nv v.val) (boundedWeakLp_tail hp hv Nv) := by
      have hppos := p_pos hp
      apply weakLpNorm_le hp _
      intro n f hf
      have hterm : R.finSum n (fun i => R.rpow (R.abs (f.toFun (tailSeq N (fun j => VecSpace.add (u.val j) (v.val j)) i))) p) ≤
                   R.finSum n (fun i => R.rpow (R.abs (f.toFun (tailSeq Nu u.val i)) + R.abs (f.toFun (tailSeq Nv v.val i))) p) :=
        R.finSum_le_finSum n fun i _ => by
          dsimp only [tailSeq]
          by_cases hNi : N ≤ i
          · have h1 : Nu ≤ i := Nat.le_trans (Nat.le_max_left _ _) hNi
            have h2 : Nv ≤ i := Nat.le_trans (Nat.le_max_right _ _) hNi
            rw [ite_eq_left hNi, ite_eq_left h1, ite_eq_left h2, BoundedLinearMap.dual_map_add]
            exact R.rpow_le_rpow_base (R.abs_nonneg _) (R.abs_add _ _) hppos
          · rw [ite_eq_right hNi, BoundedLinearMap.dual_map_zero, R.abs_zero, R.rpow_zero_base]
            exact R.rpow_nonneg hppos
      have hm1 := R.rpow_le_rpow_base (R.finSum_nonneg n fun _ _ => R.rpow_nonneg hppos) hterm (R.inv_pos hppos)
      have hm2 := R.minkowski_fin n (fun i => R.abs (f.toFun (tailSeq Nu u.val i)))
        (fun i => R.abs (f.toFun (tailSeq Nv v.val i))) p hp
        (fun _ _ => R.abs_nonneg _) (fun _ _ => R.abs_nonneg _)
      exact R.le_trans hm1 (R.le_trans hm2 (R.add_le_add (le_weakLpNorm hp _ n f hf) (le_weakLpNorm hp _ n f hf)))
    have hsum := R.add_lt_add hNu hNv
    rw [R.half_add_half eps] at hsum
    exact R.lt_of_le_of_lt hle hsum

def smul {X : Type} [NormedSpace X] {p : R} {hp : 1 < p} (c : R) (u : Lpu X p hp) : Lpu X p hp where
  val i := VecSpace.smul c (u.val i)
  mem := by
    have hu := Classical.choose u.mem
    refine ⟨boundedWeakLp_smul hp c hu, fun eps heps => ?_⟩
    let d := eps * R.inv (R.abs c + 1)
    have hc1 : 0 < R.abs c + 1 := by
      have h := R.add_lt_add_left (R.abs c) R.zero_lt_one; rw [R.add_zero] at h
      exact R.lt_of_le_of_lt (R.abs_nonneg c) h
    have hd := R.mul_pos heps (R.inv_pos hc1)
    rcases Classical.choose_spec u.mem d hd with ⟨N, hN⟩
    refine ⟨N, ?_⟩
    have hppos := p_pos hp
    have hpne : p ≠ 0 := fun h => R.lt_irrefl 0 (h ▸ hppos)
    have hle : weakLpNorm p hp (tailSeq N (fun i => VecSpace.smul c (u.val i)))
                 (boundedWeakLp_tail hp (boundedWeakLp_smul hp c hu) N) ≤
               R.abs c * weakLpNorm p hp (tailSeq N u.val) (boundedWeakLp_tail hp hu N) := by
      apply weakLpNorm_le hp _
      intro n f hf
      have heq : R.finSum n (fun i => R.rpow (R.abs (f.toFun (tailSeq N (fun j => VecSpace.smul c (u.val j)) i))) p) =
                 R.rpow (R.abs c) p * R.finSum n (fun i => R.rpow (R.abs (f.toFun (tailSeq N u.val i))) p) := by
        rw [← R.finSum_mul_left]
        exact R.finSum_congr n fun i _ => by
          dsimp only [tailSeq]
          by_cases hNi : N ≤ i
          · rw [ite_eq_left hNi, ite_eq_left hNi, BoundedLinearMap.dual_map_smul, R.abs_mul, R.rpow_mul_base (R.abs_nonneg c) (R.abs_nonneg _) hppos]
          · rw [ite_eq_right hNi, ite_eq_right hNi, BoundedLinearMap.dual_map_zero, R.abs_zero, R.rpow_zero_base, R.mul_zero]
      rw [heq, R.rpow_mul_base (R.rpow_nonneg hppos) (R.finSum_nonneg n fun _ _ => R.rpow_nonneg hppos) (R.inv_pos hppos),
          R.rpow_mul_exp (R.abs_nonneg c) hppos (R.inv_pos hppos), R.mul_inv_cancel hpne,
          R.rpow_one_exp (R.abs_nonneg c)]
      exact R.mul_le_mul_of_nonneg_left (R.abs_nonneg c) (le_weakLpNorm hp _ n f hf)
    have h1 := R.mul_le_mul_of_nonneg_left (R.abs_nonneg c) (R.le_of_lt hN)
    have h2 : R.abs c * d < (R.abs c + 1) * d := by
      rw [R.mul_comm _ d, R.mul_comm _ d]
      exact R.mul_lt_mul_of_pos_left hd (by simpa [R.add_zero] using R.add_lt_add_left (R.abs c) R.zero_lt_one)
    have hne : R.abs c + 1 ≠ 0 := fun h => R.lt_irrefl 0 (h ▸ hc1)
    have h3 : (R.abs c + 1) * d = eps := by
      show (R.abs c + 1) * (eps * R.inv (R.abs c + 1)) = eps
      rw [R.mul_comm eps, ← R.mul_assoc, R.mul_inv_cancel hne, R.one_mul]
    rw [h3] at h2
    exact R.lt_of_le_of_lt (R.le_trans hle h1) h2

def neg {X : Type} [NormedSpace X] {p : R} {hp : 1 < p} (u : Lpu X p hp) : Lpu X p hp :=
  smul (-1) u

instance lpuVecSpace (X : Type) [NormedSpace X] (p : R) (hp : 1 < p) : VecSpace (Lpu X p hp) where
  zero := zero p hp
  add := add
  neg := neg
  smul := smul
  add_comm _ _ := ext fun _ => VecSpace.add_comm _ _
  add_assoc _ _ _ := ext fun _ => VecSpace.add_assoc _ _ _
  add_zero _ := ext fun _ => VecSpace.add_zero _
  add_neg _ := ext fun _ => by show VecSpace.add _ (VecSpace.smul (-1) _) = VecSpace.zero; rw [← vneg_eq_neg_one_smul, VecSpace.add_neg]
  smul_add _ _ _ := ext fun _ => VecSpace.smul_add _ _ _
  add_smul _ _ _ := ext fun _ => VecSpace.add_smul _ _ _
  mul_smul _ _ _ := ext fun _ => VecSpace.mul_smul _ _ _
  one_smul _ := ext fun _ => VecSpace.one_smul _

noncomputable instance lpuNormedSpace (X : Type) [NormedSpace X] (p : R) (hp : 1 < p) :
    NormedSpace (Lpu X p hp) where
  norm := norm
  norm_nonneg := norm_nonneg
  norm_eq_zero u := by
    have hppos := p_pos hp
    have hpne : p ≠ 0 := fun h => R.lt_irrefl 0 (h ▸ hppos)
    constructor
    · intro h0
      apply ext; intro i
      rcases norming_functional (u.val i) with ⟨f, hf, hfu⟩
      have hterm : NormedSpace.norm (u.val i) ≤ norm u := by
        have h1 := R.finSum_term_le (i + 1) (f := fun j => R.rpow (R.abs (f.toFun (u.val j))) p)
          (fun _ _ => R.rpow_nonneg hppos) (i := i) (by omega)
        have h2 := R.rpow_le_rpow_base (R.rpow_nonneg hppos) h1 (R.inv_pos hppos)
        rw [R.rpow_mul_exp (R.abs_nonneg _) hppos (R.inv_pos hppos), R.mul_inv_cancel hpne,
            R.rpow_one_exp (R.abs_nonneg _), hfu, R.abs_of_nonneg (NormedSpace.norm_nonneg _)] at h2
        exact R.le_trans h2 (le_weakLpNorm hp (Classical.choose u.mem) (i + 1) f hf)
      rw [h0] at hterm
      exact (NormedSpace.norm_eq_zero (u.val i)).mp (R.le_antisymm hterm (NormedSpace.norm_nonneg _))
    · rintro rfl
      apply R.le_antisymm _ (norm_nonneg _)
      apply weakLpNorm_le hp _
      intro n f _
      rw [R.finSum_congr n (g := fun _ => 0) (fun _ _ => by show R.rpow (R.abs (f.toFun VecSpace.zero)) p = 0; rw [BoundedLinearMap.dual_map_zero, R.abs_zero, R.rpow_zero_base]),
          R.finSum_const_zero, R.rpow_zero_base]; exact R.le_refl 0
  norm_smul c u := by
    have hppos := p_pos hp
    have hpne : p ≠ 0 := fun h => R.lt_irrefl 0 (h ▸ hppos)
    apply R.le_antisymm
    · apply weakLpNorm_le hp _
      intro n f hf
      have heq : R.finSum n (fun i => R.rpow (R.abs (f.toFun (VecSpace.smul c (u.val i)))) p) =
                 R.rpow (R.abs c) p * R.finSum n (fun i => R.rpow (R.abs (f.toFun (u.val i))) p) := by
        rw [← R.finSum_mul_left]
        exact R.finSum_congr n fun i _ => by rw [BoundedLinearMap.dual_map_smul, R.abs_mul, R.rpow_mul_base (R.abs_nonneg c) (R.abs_nonneg _) hppos]
      show R.rpow (R.finSum n (fun i => R.rpow (R.abs (f.toFun (VecSpace.smul c (u.val i)))) p)) (R.inv p) ≤ R.abs c * norm u
      show R.rpow (R.finSum n (fun i => R.rpow (R.abs (f.toFun (VecSpace.smul c (u.val i)))) p)) (R.inv p) ≤ R.abs c * norm u
      rw [heq, R.rpow_mul_base (R.rpow_nonneg hppos) (R.finSum_nonneg n fun _ _ => R.rpow_nonneg hppos) (R.inv_pos hppos),
          R.rpow_mul_exp (R.abs_nonneg c) hppos (R.inv_pos hppos), R.mul_inv_cancel hpne,
          R.rpow_one_exp (R.abs_nonneg c)]
      exact R.mul_le_mul_of_nonneg_left (R.abs_nonneg c) (le_weakLpNorm hp (Classical.choose u.mem) n f hf)
    · by_cases hc : c = 0
      · subst hc; rw [R.abs_zero, R.zero_mul]; exact norm_nonneg _
      · have hcpos : 0 < R.abs c := by
          rcases R.abs_nonneg c with h | h
          · exact h
          · exact False.elim (hc (R.abs_eq_zero_iff.mp h.symm))
        have hcne : R.abs c ≠ 0 := fun h => R.lt_irrefl 0 (h ▸ hcpos)
        have hle : norm u ≤ R.inv (R.abs c) * norm (smul c u) := by
          apply weakLpNorm_le hp _
          intro n f hf
          have h1 := le_weakLpNorm hp (Classical.choose (smul c u).mem) n f hf
          have heq : R.finSum n (fun i => R.rpow (R.abs (f.toFun (VecSpace.smul c (u.val i)))) p) =
                     R.rpow (R.abs c) p * R.finSum n (fun i => R.rpow (R.abs (f.toFun (u.val i))) p) := by
            rw [← R.finSum_mul_left]
            exact R.finSum_congr n fun i _ => by rw [BoundedLinearMap.dual_map_smul, R.abs_mul, R.rpow_mul_base (R.abs_nonneg c) (R.abs_nonneg _) hppos]
          change R.rpow (R.finSum n (fun i => R.rpow (R.abs (f.toFun (VecSpace.smul c (u.val i)))) p)) (R.inv p) ≤ norm (smul c u) at h1
          rw [heq, R.rpow_mul_base (R.rpow_nonneg hppos) (R.finSum_nonneg n fun _ _ => R.rpow_nonneg hppos) (R.inv_pos hppos),
              R.rpow_mul_exp (R.abs_nonneg c) hppos (R.inv_pos hppos), R.mul_inv_cancel hpne,
              R.rpow_one_exp (R.abs_nonneg c)] at h1
          have h2 := R.mul_le_mul_of_nonneg_left (R.le_of_lt (R.inv_pos hcpos)) h1
          rwa [← R.mul_assoc, R.inv_mul_cancel hcne, R.one_mul] at h2
        have hmul := R.mul_le_mul_of_nonneg_left (R.le_of_lt hcpos) hle
        rwa [← R.mul_assoc, R.mul_inv_cancel hcne, R.one_mul] at hmul
  norm_add u v := by
    have hppos := p_pos hp
    apply weakLpNorm_le hp _
    intro n f hf
    have htri : R.finSum n (fun i => R.rpow (R.abs (f.toFun (VecSpace.add (u.val i) (v.val i)))) p) ≤
                R.finSum n (fun i => R.rpow (R.abs (f.toFun (u.val i)) + R.abs (f.toFun (v.val i))) p) :=
      R.finSum_le_finSum n fun i _ => by
        rw [BoundedLinearMap.dual_map_add]; exact R.rpow_le_rpow_base (R.abs_nonneg _) (R.abs_add _ _) hppos
    have h1 := R.rpow_le_rpow_base (R.finSum_nonneg n fun _ _ => R.rpow_nonneg hppos) htri (R.inv_pos hppos)
    have h2 := R.minkowski_fin n (fun i => R.abs (f.toFun (u.val i))) (fun i => R.abs (f.toFun (v.val i))) p hp
      (fun _ _ => R.abs_nonneg _) (fun _ _ => R.abs_nonneg _)
    exact R.le_trans h1 (R.le_trans h2 (R.add_le_add (le_weakLpNorm hp _ n f hf) (le_weakLpNorm hp _ n f hf)))

-- Truncation operator P_N on Lpu X p
def trunc {X : Type} [NormedSpace X] {p : R} {hp : 1 < p} (N : Nat) (u : Lpu X p hp) : Lpu X p hp where
  val := truncSeq N u.val
  mem := by
    have ht := boundedWeakLp_trunc hp (Classical.choose u.mem) N
    refine ⟨ht, fun eps heps => ⟨N, ?_⟩⟩
    have hle : weakLpNorm p hp (tailSeq N (truncSeq N u.val)) (boundedWeakLp_tail hp ht N) ≤ 0 :=
      weakLpNorm_le hp _ fun n f _ => by
        rw [R.finSum_congr n (g := fun _ => 0) (fun i _ => by
          dsimp only [tailSeq, truncSeq]
          by_cases hNi : N ≤ i
          · rw [ite_eq_left hNi, ite_eq_right (by omega : ¬ i < N), BoundedLinearMap.dual_map_zero, R.abs_zero, R.rpow_zero_base]
          · rw [ite_eq_right hNi, BoundedLinearMap.dual_map_zero, R.abs_zero, R.rpow_zero_base]),
          R.finSum_const_zero, R.rpow_zero_base]; exact R.le_refl 0
    exact R.lt_of_le_of_lt hle heps

def tail {X : Type} [NormedSpace X] {p : R} {hp : 1 < p} (N : Nat) (u : Lpu X p hp) : Lpu X p hp where
  val := tailSeq N u.val
  mem := by
    have ht := boundedWeakLp_tail hp (Classical.choose u.mem) N
    refine ⟨ht, fun eps heps => ?_⟩
    rcases Classical.choose_spec u.mem eps heps with ⟨M, hM⟩
    refine ⟨Nat.max N M, ?_⟩
    have hppos := p_pos hp
    have hle : weakLpNorm p hp (tailSeq (Nat.max N M) (tailSeq N u.val)) (boundedWeakLp_tail hp ht (Nat.max N M)) ≤
               weakLpNorm p hp (tailSeq M u.val) (boundedWeakLp_tail hp (Classical.choose u.mem) M) := by
      apply weakLpNorm_le hp _
      intro n f hf
      have hterm : R.finSum n (fun i => R.rpow (R.abs (f.toFun (tailSeq (Nat.max N M) (tailSeq N u.val) i))) p) ≤
                   R.finSum n (fun i => R.rpow (R.abs (f.toFun (tailSeq M u.val i))) p) :=
        R.finSum_le_finSum n fun i _ => by
          dsimp only [tailSeq]
          by_cases h1 : Nat.max N M ≤ i
          · have hNi : N ≤ i := Nat.le_trans (Nat.le_max_left _ _) h1
            have hMi : M ≤ i := Nat.le_trans (Nat.le_max_right _ _) h1
            rw [ite_eq_left h1, ite_eq_left hNi, ite_eq_left hMi]; exact R.le_refl _
          · rw [ite_eq_right h1, BoundedLinearMap.dual_map_zero, R.abs_zero, R.rpow_zero_base]
            exact R.rpow_nonneg hppos
      exact R.le_trans (R.rpow_le_rpow_base (R.finSum_nonneg n fun _ _ => R.rpow_nonneg hppos) hterm (R.inv_pos hppos))
                       (le_weakLpNorm hp _ n f hf)
    exact R.lt_of_le_of_lt hle hM

theorem vsub_trunc_eq_tail {X : Type} [NormedSpace X] {p : R} {hp : 1 < p} (N : Nat) (u : Lpu X p hp) :
    vsub u (trunc N u) = tail N u := by
  apply ext; intro i
  show VecSpace.add (u.val i) (VecSpace.smul (-1) (truncSeq N u.val i)) = tailSeq N u.val i
  dsimp only [truncSeq, tailSeq]
  by_cases hi : i < N
  · rw [ite_eq_left hi, ite_eq_right (by omega : ¬ N ≤ i), ← vneg_eq_neg_one_smul, VecSpace.add_neg]
  · rw [ite_eq_right hi, ite_eq_left (by omega : N ≤ i), vsmul_zero, VecSpace.add_zero]

theorem trunc_tendsto {X : Type} [NormedSpace X] {p : R} {hp : 1 < p} (u : Lpu X p hp) :
    Tendsto (fun N => trunc N u) u := by
  intro eps heps
  rcases Classical.choose_spec u.mem eps heps with ⟨N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  rw [norm_sub_comm, vsub_trunc_eq_tail]
  have hppos := p_pos hp
  have hle : norm (tail n u) ≤ weakLpNorm p hp (tailSeq N u.val) (boundedWeakLp_tail hp (Classical.choose u.mem) N) := by
    apply weakLpNorm_le hp _
    intro m f hf
    have hterm : R.finSum m (fun i => R.rpow (R.abs (f.toFun (tailSeq n u.val i))) p) ≤
                 R.finSum m (fun i => R.rpow (R.abs (f.toFun (tailSeq N u.val i))) p) :=
      R.finSum_le_finSum m fun i _ => by
        dsimp only [tailSeq]
        by_cases hni : n ≤ i
        · rw [ite_eq_left hni, ite_eq_left (Nat.le_trans hn hni)]; exact R.le_refl _
        · rw [ite_eq_right hni, BoundedLinearMap.dual_map_zero, R.abs_zero, R.rpow_zero_base]
          exact R.rpow_nonneg hppos
    exact R.le_trans (R.rpow_le_rpow_base (R.finSum_nonneg m fun _ _ => R.rpow_nonneg hppos) hterm (R.inv_pos hppos))
                     (le_weakLpNorm hp _ m f hf)
  exact R.lt_of_le_of_lt hle hN

-- Lemma 5C.1 (Disjoint-block tail convergence):
-- For any φ ∈ (ℓ_p^u(X))* and any η > 0, ∃ N such that ∀ u, |φ(tail N u)| ≤ η * ‖u‖!
theorem tail_norm_zero {X : Type} [NormedSpace X] {p : R} {hp : 1 < p}
    (φ : BoundedLinearMap.Dual (Lpu X p hp)) (η : R) (hη : 0 < η) :
    ∃ N : Nat, ∀ u : Lpu X p hp, R.abs (φ.toFun (tail N u)) ≤ η * norm u := by
  apply Classical.byContradiction
  intro hnot
  -- For every M, ∃ M' > M and block u supported in [M, M') with ‖u‖ ≤ 1 and φ(u) > η/2!
  have hstep : ∀ M : Nat, ∃ M' : Nat, ∃ u : Lpu X p hp,
      M < M' ∧ (∀ i, ¬ (M ≤ i ∧ i < M') → u.val i = VecSpace.zero) ∧
      norm u ≤ 1 ∧ η * R.inv (1 + 1) < φ.toFun u := by
    intro M
    have hex : ∃ v : Lpu X p hp, η * norm v < R.abs (φ.toFun (tail M v)) := by
      apply Classical.byContradiction; intro h
      exact hnot ⟨M, fun v => R.le_of_not_lt fun hlt => h ⟨v, hlt⟩⟩
    rcases hex with ⟨v, hv⟩
    have hvpos : 0 < norm v := by
      rcases norm_nonneg v with hpos | h0
      · exact hpos
      · exfalso
        have hv0 : v = VecSpace.zero := (NormedSpace.norm_eq_zero v).mp h0.symm
        have ht0 : tail M v = VecSpace.zero := by
          apply ext; intro i; show tailSeq M v.val i = VecSpace.zero
          rw [hv0]; dsimp only [tailSeq]; by_cases h : M ≤ i; rw [ite_eq_left h]; rfl; rw [ite_eq_right h]
        rw [ht0, BoundedLinearMap.dual_map_zero, R.abs_zero, ← h0, R.mul_zero] at hv
        exact R.lt_irrefl 0 hv
    have hvne : norm v ≠ 0 := fun h => R.lt_irrefl 0 (h ▸ hvpos)
    -- Normalize v so norm w = 1 and φ(tail M w) > η!
    let sgn : R := @ite _ (0 ≤ φ.toFun (tail M v)) (Classical.propDecidable _) (R.inv (norm v)) (-R.inv (norm v))
    let w : Lpu X p hp := smul sgn v
    have hsgn_abs : R.abs sgn = R.inv (norm v) := by
      dsimp only [sgn]; split
      · exact R.abs_of_nonneg (R.le_of_lt (R.inv_pos hvpos))
      · rw [R.abs_neg]; exact R.abs_of_nonneg (R.le_of_lt (R.inv_pos hvpos))
    have hwnorm : norm w = 1 := by
      change NormedSpace.norm (VecSpace.smul sgn v) = 1
      rw [NormedSpace.norm_smul, hsgn_abs]
      exact R.inv_mul_cancel hvne
    have htail_smul : tail M w = VecSpace.smul sgn (tail M v) := by
      apply ext; intro i; show tailSeq M (fun j => VecSpace.smul sgn (v.val j)) i = VecSpace.smul sgn (tailSeq M v.val i)
      dsimp only [tailSeq]; by_cases h : M ≤ i; rw [ite_eq_left h, ite_eq_left h]; rw [ite_eq_right h, ite_eq_right h, vsmul_zero]
    have hφw : η < φ.toFun (tail M w) := by
      rw [htail_smul, φ.map_smul]
      show η < sgn * φ.toFun (tail M v)
      have hpos_val : sgn * φ.toFun (tail M v) = R.inv (norm v) * R.abs (φ.toFun (tail M v)) := by
        dsimp only [sgn]; split
        · rename_i hge; rw [R.abs_of_nonneg hge]
        · rename_i hlt
          have hneg : φ.toFun (tail M v) < 0 := by
            rcases R.lt_trichotomy (φ.toFun (tail M v)) 0 with h | heq | h
            · exact h
            · exact False.elim (hlt (heq ▸ R.le_refl 0))
            · exact False.elim (hlt (R.le_of_lt h))
          rw [R.abs_of_neg hneg, R.neg_mul, R.mul_neg]
      rw [hpos_val]
      have hmul := R.mul_lt_mul_of_pos_left (R.inv_pos hvpos) hv
      rwa [R.mul_comm η (norm v), ← R.mul_assoc, R.inv_mul_cancel hvne, R.one_mul] at hmul
    -- Since trunc K (tail M w) → tail M w as K → ∞, pick M' > M with |φ(trunc M' (tail M w)) - φ(tail M w)| < η/2!
    let η2 := η * R.inv (1 + 1)
    have hη2 := R.half_pos hη
    let d := η2 * R.inv (BoundedLinearMap.opNorm φ + 1)
    have hφ1 : 0 < BoundedLinearMap.opNorm φ + 1 := by
      have h := R.add_lt_add_left (BoundedLinearMap.opNorm φ) R.zero_lt_one; rw [R.add_zero] at h
      exact R.lt_of_le_of_lt (BoundedLinearMap.opNorm_nonneg φ) h
    have hd := R.mul_pos hη2 (R.inv_pos hφ1)
    rcases trunc_tendsto (tail M w) d hd with ⟨K, hK⟩
    let M' := Nat.max (M + 1) K
    let u := trunc M' (tail M w)
    refine ⟨M', u, Nat.lt_of_lt_of_le (Nat.lt_succ_self M) (Nat.le_max_left _ _), fun i hi => ?_, ?_, ?_⟩
    · show truncSeq M' (tailSeq M w.val) i = VecSpace.zero
      dsimp only [truncSeq, tailSeq]
      by_cases h1 : i < M'
      · rw [ite_eq_left h1, ite_eq_right (fun h => hi ⟨h, h1⟩)]
      · rw [ite_eq_right h1]
    · have hppos := p_pos hp
      have hle : norm u ≤ norm w := by
        apply weakLpNorm_le hp _
        intro n f hf
        have hterm : R.finSum n (fun i => R.rpow (R.abs (f.toFun (u.val i))) p) ≤
                     R.finSum n (fun i => R.rpow (R.abs (f.toFun (w.val i))) p) :=
          R.finSum_le_finSum n fun i _ => by
            show R.rpow (R.abs (f.toFun (truncSeq M' (tailSeq M w.val) i))) p ≤ _
            dsimp only [truncSeq, tailSeq]
            by_cases h1 : i < M'
            · by_cases h2 : M ≤ i
              · rw [ite_eq_left h1, ite_eq_left h2]; exact R.le_refl _
              · rw [ite_eq_left h1, ite_eq_right h2, BoundedLinearMap.dual_map_zero, R.abs_zero, R.rpow_zero_base]
                exact R.rpow_nonneg hppos
            · rw [ite_eq_right h1, BoundedLinearMap.dual_map_zero, R.abs_zero, R.rpow_zero_base]
              exact R.rpow_nonneg hppos
        exact R.le_trans (R.rpow_le_rpow_base (R.finSum_nonneg n fun _ _ => R.rpow_nonneg hppos) hterm (R.inv_pos hppos))
                         (le_weakLpNorm hp _ n f hf)
      rwa [hwnorm] at hle
    · -- φ(u) > φ(tail M w) - η/2 > η - η/2 = η/2!
      have hdiff : R.abs (φ.toFun u - φ.toFun (tail M w)) < η2 := by
        have h1 := BoundedLinearMap.le_opNorm φ (vsub u (tail M w))
        rw [BoundedLinearMap.map_sub] at h1
        have h2 := R.mul_le_mul_of_nonneg_left (BoundedLinearMap.opNorm_nonneg φ)
                     (R.le_of_lt (hK M' (Nat.le_max_right _ _)))
        have h3 : BoundedLinearMap.opNorm φ * d < (BoundedLinearMap.opNorm φ + 1) * d := by
          rw [R.mul_comm _ d, R.mul_comm _ d]
          exact R.mul_lt_mul_of_pos_left hd (by simpa [R.add_zero] using R.add_lt_add_left (BoundedLinearMap.opNorm φ) R.zero_lt_one)
        have hne : BoundedLinearMap.opNorm φ + 1 ≠ 0 := fun h => R.lt_irrefl 0 (h ▸ hφ1)
        have h4 : (BoundedLinearMap.opNorm φ + 1) * d = η2 := by
          show (BoundedLinearMap.opNorm φ + 1) * (η2 * R.inv (BoundedLinearMap.opNorm φ + 1)) = η2
          rw [R.mul_comm η2, ← R.mul_assoc, R.mul_inv_cancel hne, R.one_mul]
        rw [h4] at h3
        exact R.lt_of_le_of_lt (R.le_trans h1 h2) h3
      have hlow : -η2 < φ.toFun u - φ.toFun (tail M w) := by
        have h1 := R.lt_of_le_of_lt (R.neg_le_abs (φ.toFun u - φ.toFun (tail M w))) hdiff
        have h2 := R.neg_lt_neg h1; rwa [R.neg_neg] at h2
      have hadd := R.add_lt_add hφw hlow
      have hl : η + -η2 = η2 := by
        calc η + -η2 = (η2 + η2) + -η2 := by rw [R.half_add_half η]
          _ = η2 + (η2 + -η2) := R.add_assoc _ _ _
          _ = η2 := by rw [R.add_neg, R.add_zero]
      have hr : φ.toFun (tail M w) + (φ.toFun u - φ.toFun (tail M w)) = φ.toFun u := by
        rw [R.sub_eq_add_neg, R.add_comm (φ.toFun u), ← R.add_assoc, R.add_neg, R.zero_add]
      rwa [hl, hr] at hadd
  -- Build a sequence of disjoint blocks (M_k, u_k) inductively!
  let nextM : Nat → Nat := fun M => Classical.choose (hstep M)
  let seqM : Nat → Nat := Nat.rec 0 (fun _ prev => nextM prev)
  let seqU : Nat → Lpu X p hp := fun k => Classical.choose (Classical.choose_spec (hstep (seqM k)))
  have hspec : ∀ k, seqM k < seqM (k + 1) ∧
      (∀ i, ¬ (seqM k ≤ i ∧ i < seqM (k + 1)) → (seqU k).val i = VecSpace.zero) ∧
      norm (seqU k) ≤ 1 ∧ η * R.inv (1 + 1) < φ.toFun (seqU k) :=
    fun k => Classical.choose_spec (Classical.choose_spec (hstep (seqM k)))
  have hmono : ∀ a b, a ≤ b → seqM a ≤ seqM b := by
    intro a b hab
    have hd : b = a + (b - a) := by omega
    rw [hd]; generalize b - a = r
    induction r with
    | zero => exact Nat.le_refl _
    | succ j ih => exact Nat.le_trans ih (Nat.le_of_lt (hspec (a + j)).1)
  -- For any K ≥ 1, let U_K := vecFinSum K seqU.
  -- Show norm U_K ≤ (ofNat K)^{1/p} AND φ(U_K) ≥ K * (η/2)!
  have hppos := p_pos hp
  have hqpos := pConj_pos hp
  have hpq := inv_p_add_inv_pConj hp
  have hUK_norm : ∀ K : Nat, norm (vecFinSum K seqU) ≤ R.rpow (R.ofNat K) (R.inv p) := by
    intro K
    apply weakLpNorm_le hp _
    intro n f hf
    -- For each i < n, at most one k < K has (seqU k).val i ≠ 0!
    -- Therefore |f((vecFinSum K seqU).val i)|^p = ∑_{k < K} |f((seqU k).val i)|^p!
    have hpt : ∀ i, R.rpow (R.abs (f.toFun ((vecFinSum K seqU).val i))) p =
                    R.finSum K (fun k => R.rpow (R.abs (f.toFun ((seqU k).val i))) p) := by
      intro i
      -- Helper: evaluation at i of vecFinSum
      have heval : ∀ t, (vecFinSum t seqU).val i = vecFinSum t (fun k => (seqU k).val i) := fun t => by
        induction t with
        | zero => rfl
        | succ j ih => show VecSpace.add ((vecFinSum j seqU).val i) ((seqU j).val i) = _; rw [ih]; rfl
      rw [heval K]
      rcases Classical.em (∃ k, k < K ∧ seqM k ≤ i ∧ i < seqM (k + 1)) with ⟨k0, hk0, hlo, hhi⟩ | hnot
      · have hother : ∀ k, k < K → k ≠ k0 → (seqU k).val i = VecSpace.zero := fun k _ hne => by
          apply (hspec k).2.1 i; rintro ⟨h1, h2⟩
          by_cases hlt : k < k0
          · have := hmono (k + 1) k0 (by omega); omega
          · have := hmono (k0 + 1) k (by omega); omega
        have hsum_v : vecFinSum K (fun k => (seqU k).val i) = (seqU k0).val i := by
          have hind : ∀ t, t ≤ K → vecFinSum t (fun k => (seqU k).val i) =
              if k0 < t then (seqU k0).val i else VecSpace.zero := by
            intro t ht; induction t with
            | zero => rw [ite_eq_right (by omega : ¬ k0 < 0)]; rfl
            | succ j ih =>
              rw [vecFinSum, ih (by omega)]
              by_cases hjk : j = k0
              · subst hjk; rw [ite_eq_right (by omega : ¬ j < j), ite_eq_left (by omega : j < j + 1), vzero_add]
              · rw [hother j (by omega) hjk, VecSpace.add_zero]
                by_cases hlt : k0 < j
                · rw [ite_eq_left hlt, ite_eq_left (by omega : k0 < j + 1)]
                · rw [ite_eq_right hlt, ite_eq_right (by omega : ¬ k0 < j + 1)]
          have h := hind K (Nat.le_refl K); rwa [ite_eq_left hk0] at h
        have hsum_r : R.finSum K (fun k => R.rpow (R.abs (f.toFun ((seqU k).val i))) p) =
                      R.rpow (R.abs (f.toFun ((seqU k0).val i))) p := by
          have hind : ∀ t, t ≤ K → R.finSum t (fun k => R.rpow (R.abs (f.toFun ((seqU k).val i))) p) =
              if k0 < t then R.rpow (R.abs (f.toFun ((seqU k0).val i))) p else 0 := by
            intro t ht; induction t with
            | zero => rw [ite_eq_right (by omega : ¬ k0 < 0)]; rfl
            | succ j ih =>
              rw [R.finSum, ih (by omega)]
              by_cases hjk : j = k0
              · subst hjk; rw [ite_eq_right (by omega : ¬ j < j), ite_eq_left (by omega : j < j + 1), R.zero_add]
              · rw [hother j (by omega) hjk, BoundedLinearMap.dual_map_zero, R.abs_zero, R.rpow_zero_base, R.add_zero]
                by_cases hlt : k0 < j
                · rw [ite_eq_left hlt, ite_eq_left (by omega : k0 < j + 1)]
                · rw [ite_eq_right hlt, ite_eq_right (by omega : ¬ k0 < j + 1)]
          have h := hind K (Nat.le_refl K); rwa [ite_eq_left hk0] at h
        rw [hsum_v, hsum_r]
      · have hall0 : ∀ k, k < K → (seqU k).val i = VecSpace.zero := fun k hk =>
          (hspec k).2.1 i fun h => hnot ⟨k, hk, h⟩
        have hv0 : vecFinSum K (fun k => (seqU k).val i) = VecSpace.zero := by
          have hind : ∀ t, t ≤ K → vecFinSum t (fun k => (seqU k).val i) = VecSpace.zero := by
            intro t ht; induction t with
            | zero => rfl
            | succ j ih => rw [vecFinSum, ih (by omega), hall0 j (by omega), VecSpace.add_zero]
          exact hind K (Nat.le_refl K)
        have hr0 : R.finSum K (fun k => R.rpow (R.abs (f.toFun ((seqU k).val i))) p) = 0 := by
          rw [R.finSum_congr K (g := fun _ => 0) (fun k hk => by
            rw [hall0 k hk, BoundedLinearMap.dual_map_zero, R.abs_zero, R.rpow_zero_base]), R.finSum_const_zero]
        rw [hv0, hr0, BoundedLinearMap.dual_map_zero, R.abs_zero, R.rpow_zero_base]
    -- Swap finite sums ∑_{i < n} ∑_{k < K} = ∑_{k < K} ∑_{i < n} ≤ ∑_{k < K} 1 = K!
    have hswap : ∀ a b (g : Nat → Nat → R),
        R.finSum a (fun i => R.finSum b (fun k => g i k)) =
        R.finSum b (fun k => R.finSum a (fun i => g i k)) := by
      intro a b g; induction a with
      | zero => rw [R.finSum_zero, R.finSum_congr b (f := fun k => R.finSum 0 (fun i => g i k)) (g := fun _ => 0) (fun _ _ => rfl), R.finSum_const_zero]
      | succ j ih => rw [R.finSum, ih, ← R.finSum_add]; exact R.finSum_congr b fun _ _ => rfl
    have hsum_le : R.finSum n (fun i => R.rpow (R.abs (f.toFun ((vecFinSum K seqU).val i))) p) ≤ R.ofNat K := by
      rw [R.finSum_congr n (fun i _ => hpt i), hswap n K]
      have hterm : ∀ k, k < K → R.finSum n (fun i => R.rpow (R.abs (f.toFun ((seqU k).val i))) p) ≤ 1 := fun k _ => by
        have h1 := R.le_trans (le_weakLpNorm hp (Classical.choose (seqU k).mem) n f hf) (hspec k).2.2.1
        have hpne : p ≠ 0 := fun h => R.lt_irrefl 0 (h ▸ hppos)
        have h2 := R.rpow_le_rpow_base (R.rpow_nonneg (R.inv_pos hppos)) h1 hppos
        rwa [R.rpow_mul_exp (R.finSum_nonneg n fun _ _ => R.rpow_nonneg hppos) (R.inv_pos hppos) hppos,
             R.inv_mul_cancel hpne, R.rpow_one_exp (R.finSum_nonneg n fun _ _ => R.rpow_nonneg hppos),
             R.rpow_one_base hppos] at h2
      have hle := R.finSum_le_finSum K hterm
      rwa [R.finSum_const, R.mul_one] at hle
    exact R.rpow_le_rpow_base (R.finSum_nonneg n fun _ _ => R.rpow_nonneg hppos) hsum_le (R.inv_pos hppos)
  -- Now pick K large enough so K^{1/p*} * (η/2) > opNorm φ!
  let η2 := η * R.inv (1 + 1)
  have hη2 := R.half_pos hη
  have hη2ne : η2 ≠ 0 := fun h => R.lt_irrefl 0 (h ▸ hη2)
  let B := BoundedLinearMap.opNorm φ * R.inv η2 + 1
  have hB : 0 < B := by
    have h1 : 0 ≤ BoundedLinearMap.opNorm φ * R.inv η2 :=
      R.mul_nonneg (BoundedLinearMap.opNorm_nonneg φ) (R.le_of_lt (R.inv_pos hη2))
    have h2 := R.add_lt_add_left (BoundedLinearMap.opNorm φ * R.inv η2) R.zero_lt_one
    rw [R.add_zero] at h2
    exact R.lt_of_le_of_lt h1 h2
  rcases R.archimedean (R.rpow B (pConj p)) with ⟨K, hK⟩
  have hKpos : 0 < R.ofNat K := R.lt_trans (R.rpow_pos hB hqpos) hK
  -- Lower bound: K * η2 ≤ φ(vecFinSum K seqU)
  have hlow : R.ofNat K * η2 ≤ φ.toFun (vecFinSum K seqU) := by
    rw [BoundedLinearMap.map_vecFinSum]
    have hge : ∀ t, R.ofNat t * η2 ≤ vecFinSum t (fun k => φ.toFun (seqU k)) := fun t => by
      induction t with
      | zero => show 0 * η2 ≤ 0; rw [R.zero_mul]; exact R.le_refl 0
      | succ j ih =>
        show (R.ofNat j + 1) * η2 ≤ vecFinSum j (fun k => φ.toFun (seqU k)) + φ.toFun (seqU j)
        rw [R.right_distrib, R.one_mul]
        exact R.add_le_add ih (R.le_of_lt (hspec j).2.2.2)
    exact hge K
  -- Upper bound: φ(vecFinSum K seqU) ≤ opNorm φ * K^{1/p}
  have hhigh : φ.toFun (vecFinSum K seqU) ≤ BoundedLinearMap.opNorm φ * R.rpow (R.ofNat K) (R.inv p) :=
    R.le_trans (R.le_trans (R.le_abs _) (BoundedLinearMap.le_opNorm φ (vecFinSum K seqU)))
               (R.mul_le_mul_of_nonneg_left (BoundedLinearMap.opNorm_nonneg φ) (hUK_norm K))
  have hchain := R.le_trans hlow hhigh
  -- Divide by K^{1/p} * η2: K^{1/p*} ≤ opNorm φ / η2 < B < K^{1/p*}, contradiction!
  have hK1p_pos : 0 < R.rpow (R.ofNat K) (R.inv p) := R.rpow_pos hKpos (R.inv_pos hppos)
  have hK1p_ne : R.rpow (R.ofNat K) (R.inv p) ≠ 0 := fun h => R.lt_irrefl 0 (h ▸ hK1p_pos)
  have hsplit : R.ofNat K = R.rpow (R.ofNat K) (R.inv p) * R.rpow (R.ofNat K) (R.inv (pConj p)) := by
    rw [← R.rpow_add hKpos (R.inv_pos hppos) (R.inv_pos hqpos), hpq, R.rpow_one_exp (R.le_of_lt hKpos)]
  have hmul := R.mul_le_mul_of_nonneg_left (R.le_of_lt (R.mul_pos (R.inv_pos hK1p_pos) (R.inv_pos hη2))) hchain
  have hl : (R.inv (R.rpow (R.ofNat K) (R.inv p)) * R.inv η2) * (R.ofNat K * η2) =
            R.rpow (R.ofNat K) (R.inv (pConj p)) := by
    calc (R.inv (R.rpow (R.ofNat K) (R.inv p)) * R.inv η2) * (R.ofNat K * η2)
        = (R.inv (R.rpow (R.ofNat K) (R.inv p)) * R.inv η2) *
           ((R.rpow (R.ofNat K) (R.inv p) * R.rpow (R.ofNat K) (R.inv (pConj p))) * η2) := by
          exact congrArg (fun u => (R.inv (R.rpow (R.ofNat K) (R.inv p)) * R.inv η2) * (u * η2)) hsplit
      _ = (R.inv (R.rpow (R.ofNat K) (R.inv p)) * R.rpow (R.ofNat K) (R.inv p)) *
          (R.inv η2 * η2) * R.rpow (R.ofNat K) (R.inv (pConj p)) := by
          simp only [R.mul_assoc, R.mul_left_comm, R.mul_comm]
      _ = R.rpow (R.ofNat K) (R.inv (pConj p)) := by
          rw [R.inv_mul_cancel hK1p_ne, R.inv_mul_cancel hη2ne, R.one_mul, R.one_mul]
  have hr : (R.inv (R.rpow (R.ofNat K) (R.inv p)) * R.inv η2) *
            (BoundedLinearMap.opNorm φ * R.rpow (R.ofNat K) (R.inv p)) =
            BoundedLinearMap.opNorm φ * R.inv η2 := by
    calc (R.inv (R.rpow (R.ofNat K) (R.inv p)) * R.inv η2) *
           (BoundedLinearMap.opNorm φ * R.rpow (R.ofNat K) (R.inv p))
        = (R.inv (R.rpow (R.ofNat K) (R.inv p)) * R.rpow (R.ofNat K) (R.inv p)) *
          (BoundedLinearMap.opNorm φ * R.inv η2) := by
          simp only [R.mul_assoc, R.mul_left_comm, R.mul_comm]
      _ = BoundedLinearMap.opNorm φ * R.inv η2 := by rw [R.inv_mul_cancel hK1p_ne, R.one_mul]
  rw [hl, hr] at hmul
  have hqne : pConj p ≠ 0 := fun h => R.lt_irrefl 0 (h ▸ hqpos)
  have h1 := R.rpow_le_rpow_base (R.le_of_lt (R.rpow_pos hB hqpos)) (R.le_of_lt hK) (R.inv_pos hqpos)
  rw [R.rpow_mul_exp (R.le_of_lt hB) hqpos (R.inv_pos hqpos), R.mul_inv_cancel hqne,
      R.rpow_one_exp (R.le_of_lt hB)] at h1
  have hlt_B : BoundedLinearMap.opNorm φ * R.inv η2 < B := by
    have := R.add_lt_add_left (BoundedLinearMap.opNorm φ * R.inv η2) R.zero_lt_one
    rwa [R.add_zero] at this
  exact R.lt_irrefl _ (R.lt_of_lt_of_le (R.lt_of_le_of_lt hmul hlt_B) h1)

theorem vecFinSum_const_zero {X : Type} [VecSpace X] (n : Nat) :
    vecFinSum n (fun _ => (VecSpace.zero : X)) = VecSpace.zero := by
  induction n with
  | zero => rfl
  | succ k ih => rw [vecFinSum, ih, VecSpace.add_zero]

theorem vecFinSum_add {X : Type} [VecSpace X] (n : Nat) (u v : Nat → X) :
    vecFinSum n (fun i => VecSpace.add (u i) (v i)) = VecSpace.add (vecFinSum n u) (vecFinSum n v) := by
  induction n with
  | zero => exact (VecSpace.add_zero VecSpace.zero).symm
  | succ j ih =>
    rw [vecFinSum, vecFinSum, vecFinSum, ih]
    have hlc : ∀ a b c : X, VecSpace.add a (VecSpace.add b c) = VecSpace.add b (VecSpace.add a c) := fun a b c => by
      rw [← VecSpace.add_assoc, VecSpace.add_comm a b, VecSpace.add_assoc]
    rw [VecSpace.add_assoc (vecFinSum j u), hlc (vecFinSum j v) (u j), ← VecSpace.add_assoc (vecFinSum j u)]

theorem vecFinSum_smul {X : Type} [VecSpace X] (n : Nat) (c : R) (u : Nat → X) :
    vecFinSum n (fun i => VecSpace.smul c (u i)) = VecSpace.smul c (vecFinSum n u) := by
  induction n with
  | zero => exact (vsmul_zero c).symm
  | succ j ih => rw [vecFinSum, vecFinSum, ih, VecSpace.smul_add]

theorem vecFinSum_sub {X : Type} [VecSpace X] (n : Nat) (u v : Nat → X) :
    vecFinSum n (fun i => vsub (u i) (v i)) = vsub (vecFinSum n u) (vecFinSum n v) := by
  induction n with
  | zero => unfold vsub; show VecSpace.zero = VecSpace.add VecSpace.zero (VecSpace.neg VecSpace.zero); rw [vneg_eq_neg_one_smul, vsmul_zero, VecSpace.add_zero]
  | succ j ih =>
    rw [vecFinSum, vecFinSum, vecFinSum, ih]
    unfold vsub
    rw [vneg_eq_neg_one_smul (VecSpace.add _ _), VecSpace.smul_add,
        ← vneg_eq_neg_one_smul, ← vneg_eq_neg_one_smul]
    have hlc : ∀ a b c : X, VecSpace.add a (VecSpace.add b c) = VecSpace.add b (VecSpace.add a c) := fun a b c => by
      rw [← VecSpace.add_assoc, VecSpace.add_comm a b, VecSpace.add_assoc]
    rw [VecSpace.add_assoc (vecFinSum j u), hlc (VecSpace.neg (vecFinSum j v)) (u j),
        ← VecSpace.add_assoc (vecFinSum j u)]

theorem vecFinSum_congr {X : Type} [VecSpace X] (n : Nat) {u v : Nat → X}
    (h : ∀ i, i < n → u i = v i) : vecFinSum n u = vecFinSum n v := by
  induction n with
  | zero => rfl
  | succ j ih => rw [vecFinSum, vecFinSum, ih (fun i hi => h i (by omega)), h j (by omega)]

theorem vecFinSum_dual_smul {X : Type} [NormedSpace X] (f : BoundedLinearMap.Dual X)
    (n : Nat) (c : Nat → R) (v : Nat → X) :
    f.toFun (vecFinSum n (fun i => VecSpace.smul (c i) (v i))) =
      R.finSum n (fun i => c i * f.toFun (v i)) := by
  induction n with
  | zero => exact BoundedLinearMap.dual_map_zero f
  | succ j ih =>
    rw [vecFinSum, BoundedLinearMap.dual_map_add, ih, BoundedLinearMap.dual_map_smul, R.finSum]

end Lpu

-- ============================================================================
-- SECTION 5C PART 2: FINITE-BLOCK NUCLEAR REPRESENTATION & DUAL OF ℓ_p^u(X)
-- ============================================================================

noncomputable def rmax (a b : R) : R :=
  @ite _ (a ≤ b) (Classical.propDecidable _) b a

theorem le_rmax_left (a b : R) : a ≤ rmax a b := by
  unfold rmax; split
  · assumption
  · exact R.le_refl a

theorem le_rmax_right (a b : R) : b ≤ rmax a b := by
  unfold rmax; split
  · exact R.le_refl b
  · exact R.le_of_not_lt fun h => ‹¬ a ≤ b› (R.le_of_lt h)

theorem rmax_le {a b c : R} (ha : a ≤ c) (hb : b ≤ c) : rmax a b ≤ c := by
  unfold rmax; split <;> assumption

noncomputable def maxFin : Nat → (Nat → R) → R
  | 0, _ => 0
  | k + 1, f => rmax (maxFin k f) (f k)

theorem maxFin_nonneg (K : Nat) (f : Nat → R) (hf : ∀ i, i < K → 0 ≤ f i) : 0 ≤ maxFin K f := by
  induction K with
  | zero => exact R.le_refl 0
  | succ j ih => exact R.le_trans (ih fun i hi => hf i (by omega)) (le_rmax_left _ _)

theorem le_maxFin (K : Nat) (f : Nat → R) {i : Nat} (hi : i < K) : f i ≤ maxFin K f := by
  induction K with
  | zero => omega
  | succ j ih =>
    by_cases hij : i < j
    · exact R.le_trans (ih hij) (le_rmax_left _ _)
    · have heq : i = j := by omega
      rw [heq]; exact le_rmax_right _ _

theorem maxFin_le (K : Nat) (f : Nat → R) {M : R} (hM0 : 0 ≤ M) (hM : ∀ i, i < K → f i ≤ M) :
    maxFin K f ≤ M := by
  induction K with
  | zero => exact hM0
  | succ j ih => exact rmax_le (ih fun i hi => hM i (by omega)) (hM j (by omega))

-- The finite ℓ_∞^K(X) Banach space: Fin K → X with sup norm!
def FinVec (K : Nat) (X : Type) : Type := Fin K → X

namespace FinVec

instance vecSpace (K : Nat) (X : Type) [VecSpace X] : VecSpace (FinVec K X) where
  zero _ := VecSpace.zero
  add u v i := VecSpace.add (u i) (v i)
  neg u i := VecSpace.neg (u i)
  smul a u i := VecSpace.smul a (u i)
  add_comm _ _ := funext fun _ => VecSpace.add_comm _ _
  add_assoc _ _ _ := funext fun _ => VecSpace.add_assoc _ _ _
  add_zero _ := funext fun _ => VecSpace.add_zero _
  add_neg _ := funext fun _ => VecSpace.add_neg _
  smul_add _ _ _ := funext fun _ => VecSpace.smul_add _ _ _
  add_smul _ _ _ := funext fun _ => VecSpace.add_smul _ _ _
  mul_smul _ _ _ := funext fun _ => VecSpace.mul_smul _ _ _
  one_smul _ := funext fun _ => VecSpace.one_smul _

noncomputable def norm {K : Nat} {X : Type} [NormedSpace X] (v : FinVec K X) : R :=
  maxFin K (fun i => if hi : i < K then NormedSpace.norm (v ⟨i, hi⟩) else 0)

noncomputable instance normedSpace (K : Nat) (X : Type) [NormedSpace X] : NormedSpace (FinVec K X) where
  norm := norm
  norm_nonneg v := maxFin_nonneg K _ fun i hi => by rw [dite_eq_left hi]; exact NormedSpace.norm_nonneg _
  norm_eq_zero v := by
    constructor
    · intro h0; funext ⟨i, hi⟩
      have hle : NormedSpace.norm (v ⟨i, hi⟩) ≤ norm v := by
        have h := le_maxFin K (fun j => if hj : j < K then NormedSpace.norm (v ⟨j, hj⟩) else 0) hi
        rwa [dite_eq_left hi] at h
      rw [h0] at hle
      exact (NormedSpace.norm_eq_zero _).mp (R.le_antisymm hle (NormedSpace.norm_nonneg _))
    · rintro rfl
      apply R.le_antisymm _ (maxFin_nonneg K _ fun i hi => by rw [dite_eq_left hi]; exact NormedSpace.norm_nonneg _)
      exact maxFin_le K _ (R.le_refl 0) fun i hi => by
        rw [dite_eq_left hi]; show NormedSpace.norm (VecSpace.zero : X) ≤ 0; rw [norm_zero]; exact R.le_refl 0
  norm_smul c v := by
    apply R.le_antisymm
    · exact maxFin_le K _ (R.mul_nonneg (R.abs_nonneg c) (maxFin_nonneg K _ fun i hi => by rw [dite_eq_left hi]; exact NormedSpace.norm_nonneg _))
        fun i hi => by
          rw [dite_eq_left hi]
          show NormedSpace.norm (VecSpace.smul c (v ⟨i, hi⟩)) ≤ R.abs c * norm v
          rw [NormedSpace.norm_smul]
          have hle : NormedSpace.norm (v ⟨i, hi⟩) ≤ norm v := by
            have h := le_maxFin K (fun j => if hj : j < K then NormedSpace.norm (v ⟨j, hj⟩) else 0) hi
            rwa [dite_eq_left hi] at h
          exact R.mul_le_mul_of_nonneg_left (R.abs_nonneg c) hle
    · by_cases hc : c = 0
      · subst hc; rw [R.abs_zero, R.zero_mul]
        exact maxFin_nonneg K _ fun i hi => by rw [dite_eq_left hi]; exact NormedSpace.norm_nonneg _
      · have hcpos : 0 < R.abs c := by
          rcases R.abs_nonneg c with h | h
          · exact h
          · exact False.elim (hc (R.abs_eq_zero_iff.mp h.symm))
        have hcne : R.abs c ≠ 0 := fun h => R.lt_irrefl 0 (h ▸ hcpos)
        have hle : norm v ≤ R.inv (R.abs c) * norm (VecSpace.smul c v) := by
          apply maxFin_le K _ (R.mul_nonneg (R.le_of_lt (R.inv_pos hcpos))
            (maxFin_nonneg K _ fun i hi => by rw [dite_eq_left hi]; exact NormedSpace.norm_nonneg _))
          intro i hi; rw [dite_eq_left hi]
          have h1 : NormedSpace.norm (VecSpace.smul c (v ⟨i, hi⟩)) ≤ norm (VecSpace.smul c v) := by
            have h := le_maxFin K (fun j => if hj : j < K then NormedSpace.norm ((VecSpace.smul c v) ⟨j, hj⟩) else 0) hi
            rwa [dite_eq_left hi] at h
          rw [NormedSpace.norm_smul] at h1
          have h2 := R.mul_le_mul_of_nonneg_left (R.le_of_lt (R.inv_pos hcpos)) h1
          rwa [← R.mul_assoc, R.inv_mul_cancel hcne, R.one_mul] at h2
        have hmul := R.mul_le_mul_of_nonneg_left (R.le_of_lt hcpos) hle
        rwa [← R.mul_assoc, R.mul_inv_cancel hcne, R.one_mul] at hmul
  norm_add u v := by
    apply maxFin_le K _ (by
      have := R.add_le_add (maxFin_nonneg K (fun i => if hi : i < K then NormedSpace.norm (u ⟨i, hi⟩) else 0)
                              fun i hi => by rw [dite_eq_left hi]; exact NormedSpace.norm_nonneg _)
                           (maxFin_nonneg K (fun i => if hi : i < K then NormedSpace.norm (v ⟨i, hi⟩) else 0)
                              fun i hi => by rw [dite_eq_left hi]; exact NormedSpace.norm_nonneg _)
      rwa [R.add_zero] at this)
    intro i hi; rw [dite_eq_left hi]
    have hu : NormedSpace.norm (u ⟨i, hi⟩) ≤ norm u := by
      have h := le_maxFin K (fun j => if hj : j < K then NormedSpace.norm (u ⟨j, hj⟩) else 0) hi
      rwa [dite_eq_left hi] at h
    have hv : NormedSpace.norm (v ⟨i, hi⟩) ≤ norm v := by
      have h := le_maxFin K (fun j => if hj : j < K then NormedSpace.norm (v ⟨j, hj⟩) else 0) hi
      rwa [dite_eq_left hi] at h
    exact R.le_trans (NormedSpace.norm_add _ _) (R.add_le_add hu hv)

def single {K : Nat} {X : Type} [VecSpace X] (k : Nat) (x : X) : FinVec K X :=
  fun i => if i.1 = k then x else VecSpace.zero

-- Dual of ℓ_∞^K(X) is ℓ_1^K(X*)!
theorem dual_lInf_sum {K : Nat} {X : Type} [NormedSpace X] (H : BoundedLinearMap.Dual (FinVec K X)) :
    ∃ h : Nat → BoundedLinearMap.Dual X,
      R.finSum K (fun k => BoundedLinearMap.opNorm (h k)) ≤ BoundedLinearMap.opNorm H ∧
      ∀ v : FinVec K X, H.toFun v = R.finSum K (fun k => if hk : k < K then (h k).toFun (v ⟨k, hk⟩) else 0) := by
  let h : Nat → BoundedLinearMap.Dual X := fun k => {
    toFun := fun x => H.toFun (single k x)
    map_add := fun x₁ x₂ => by
      have hs : single (K := K) k (VecSpace.add x₁ x₂) = VecSpace.add (single k x₁) (single k x₂) := by
        funext i; dsimp only [single]; show (if i.1 = k then VecSpace.add x₁ x₂ else VecSpace.zero) =
          VecSpace.add (if i.1 = k then x₁ else VecSpace.zero) (if i.1 = k then x₂ else VecSpace.zero)
        by_cases h1 : i.1 = k
        · rw [ite_eq_left h1, ite_eq_left h1, ite_eq_left h1]
        · rw [ite_eq_right h1, ite_eq_right h1, ite_eq_right h1, VecSpace.add_zero]
      rw [hs, H.map_add]
    map_smul := fun a x => by
      have hs : single (K := K) k (VecSpace.smul a x) = VecSpace.smul a (single k x) := by
        funext i; dsimp only [single]; show (if i.1 = k then VecSpace.smul a x else VecSpace.zero) =
          VecSpace.smul a (if i.1 = k then x else VecSpace.zero)
        by_cases h1 : i.1 = k
        · rw [ite_eq_left h1, ite_eq_left h1]
        · rw [ite_eq_right h1, ite_eq_right h1, vsmul_zero]
      rw [hs, H.map_smul]
    bound := ⟨BoundedLinearMap.opNorm H, BoundedLinearMap.opNorm_nonneg H, fun x => by
      have hle := BoundedLinearMap.le_opNorm H (single (K := K) k x)
      have hsn : NormedSpace.norm (single (K := K) k x) ≤ NormedSpace.norm x :=
        maxFin_le K _ (NormedSpace.norm_nonneg x) fun i hi => by
          rw [dite_eq_left hi]; dsimp only [single]
          by_cases h1 : i = k
          · rw [ite_eq_left h1]; exact R.le_refl _
          · rw [ite_eq_right h1, norm_zero]; exact NormedSpace.norm_nonneg x
      exact R.le_trans hle (R.mul_le_mul_of_nonneg_left (BoundedLinearMap.opNorm_nonneg H) hsn)⟩
  }
  have hrep : ∀ v : FinVec K X, H.toFun v = R.finSum K (fun k => if hk : k < K then (h k).toFun (v ⟨k, hk⟩) else 0) := by
    intro v
    have hv_eq : v = vecFinSum K (fun k => if hk : k < K then single k (v ⟨k, hk⟩) else VecSpace.zero) := by
      funext ⟨i, hi⟩
      have heval : ∀ t, (vecFinSum t (fun k => if hk : k < K then single (K := K) k (v ⟨k, hk⟩) else VecSpace.zero)) ⟨i, hi⟩ =
          if i < t then v ⟨i, hi⟩ else VecSpace.zero := by
        intro t; induction t with
        | zero => rw [ite_eq_right (by omega : ¬ i < 0)]; rfl
        | succ j ih =>
          show VecSpace.add ((vecFinSum j (fun k => if hk : k < K then single (K := K) k (v ⟨k, hk⟩) else VecSpace.zero)) ⟨i, hi⟩)
                ((if hj : j < K then single j (v ⟨j, hj⟩) else VecSpace.zero) ⟨i, hi⟩) = _
          rw [ih]
          by_cases hij : i = j
          · subst hij
            rw [ite_eq_right (by omega : ¬ i < i), ite_eq_left (by omega : i < i + 1),
                dite_eq_left hi, vzero_add]
            dsimp only [single]; rw [ite_eq_left rfl]
          · have hzero : (if hj : j < K then single (K := K) j (v ⟨j, hj⟩) else VecSpace.zero) ⟨i, hi⟩ = VecSpace.zero := by
              by_cases hj : j < K
              · rw [dite_eq_left hj]; dsimp only [single]; rw [ite_eq_right hij]
              · rw [dite_eq_right hj]; rfl
            rw [hzero, VecSpace.add_zero]
            by_cases hlt : i < j
            · rw [ite_eq_left hlt, ite_eq_left (by omega : i < j + 1)]
            · rw [ite_eq_right hlt, ite_eq_right (by omega : ¬ i < j + 1)]
      have h0 := heval K; rw [ite_eq_left hi] at h0; exact h0.symm
    have hmap : H.toFun v = vecFinSum K (fun k => H.toFun (if hk : k < K then single k (v ⟨k, hk⟩) else VecSpace.zero)) := by
      rw [← BoundedLinearMap.map_vecFinSum H K]; exact congrArg H.toFun hv_eq
    rw [hmap]
    have hsum_eq : ∀ t (g : Nat → R), vecFinSum t g = R.finSum t g := fun t g => by
      induction t with
      | zero => rfl
      | succ j ih => show vecFinSum j g + g j = R.finSum j g + g j; rw [ih]
    rw [hsum_eq]
    exact R.finSum_congr K fun k hk => by rw [dite_eq_left hk, dite_eq_left hk]
  refine ⟨h, ?_, hrep⟩
  -- Prove ∑_{k < K} opNorm (h k) ≤ opNorm H!
  apply R.le_of_forall_pos_le_add; intro eps heps
  let δ := eps * R.inv (R.ofNat (K + 1))
  have hK1 : (0 : R) < R.ofNat (K + 1) := R.ofNat_pos (by omega)
  have hδ : 0 < δ := R.mul_pos heps (R.inv_pos hK1)
  have hpick : ∀ k, ∃ x : X, NormedSpace.norm x ≤ 1 ∧ BoundedLinearMap.opNorm (h k) - δ ≤ (h k).toFun x := by
    intro k
    have hlt : BoundedLinearMap.opNorm (h k) - δ < BoundedLinearMap.opNorm (h k) := by
      have := R.add_lt_add_left (BoundedLinearMap.opNorm (h k)) (by have := R.neg_lt_neg hδ; rwa [R.neg_zero] at this)
      rwa [R.add_zero] at this
    have hex : ∃ x : X, NormedSpace.norm x ≤ 1 ∧ BoundedLinearMap.opNorm (h k) - δ < R.abs ((h k).toFun x) := by
      apply Classical.byContradiction; intro hnot
      have hle : BoundedLinearMap.opNorm (h k) ≤ BoundedLinearMap.opNorm (h k) - δ :=
        R.sSup_le fun _ ⟨x, hx, hr⟩ => hr ▸ R.le_of_not_lt fun h1 => hnot ⟨x, hx, h1⟩
      exact R.not_lt_of_le hle hlt
    rcases hex with ⟨x, hx, hval⟩
    rcases R.le_total 0 ((h k).toFun x) with hnn | hneg
    · rw [R.abs_of_nonneg hnn] at hval; exact ⟨x, hx, R.le_of_lt hval⟩
    · refine ⟨VecSpace.neg x, by rw [norm_neg]; exact hx, ?_⟩
      rw [BoundedLinearMap.map_neg]
      show BoundedLinearMap.opNorm (h k) - δ ≤ -(h k).toFun x
      rcases hneg with hlt' | h0
      · rw [R.abs_of_neg hlt'] at hval; exact R.le_of_lt hval
      · rw [h0, R.abs_zero] at hval; rw [h0, R.neg_zero]; exact R.le_of_lt hval
  let v : FinVec K X := fun ⟨k, _⟩ => Classical.choose (hpick k)
  have hv_norm : NormedSpace.norm v ≤ 1 :=
    maxFin_le K _ (R.le_of_lt R.zero_lt_one) fun k hk => by
      rw [dite_eq_left hk]; exact (Classical.choose_spec (hpick k)).1
  have hHv : H.toFun v ≤ BoundedLinearMap.opNorm H :=
    R.le_trans (R.le_abs _) (R.le_trans (BoundedLinearMap.le_opNorm H v)
      (by simpa [R.mul_one] using R.mul_le_mul_of_nonneg_left (BoundedLinearMap.opNorm_nonneg H) hv_norm))
  rw [hrep v] at hHv
  have hlow : R.finSum K (fun k => BoundedLinearMap.opNorm (h k) - δ) ≤
              R.finSum K (fun k => if hk : k < K then (h k).toFun (v ⟨k, hk⟩) else 0) :=
    R.finSum_le_finSum K fun k hk => by rw [dite_eq_left hk]; exact (Classical.choose_spec (hpick k)).2
  have hsub_sum : R.finSum K (fun k => BoundedLinearMap.opNorm (h k) - δ) =
                  R.finSum K (fun k => BoundedLinearMap.opNorm (h k)) - R.ofNat K * δ := by
    have h1 := R.finSum_add K (fun k => BoundedLinearMap.opNorm (h k)) (fun _ => -δ)
    rw [R.finSum_const, R.mul_neg] at h1
    exact h1
  rw [hsub_sum] at hlow
  have hcomb := R.le_trans hlow hHv
  have hadd := R.add_le_add_left (R.ofNat K * δ) hcomb
  have hl : R.ofNat K * δ + (R.finSum K (fun k => BoundedLinearMap.opNorm (h k)) - R.ofNat K * δ) =
            R.finSum K (fun k => BoundedLinearMap.opNorm (h k)) := by
    rw [R.sub_eq_add_neg, R.add_comm (R.finSum K _), ← R.add_assoc, R.add_neg, R.zero_add]
  rw [hl, R.add_comm (R.ofNat K * δ)] at hadd
  have hKδ : R.ofNat K * δ ≤ eps := by
    have hle1 : R.ofNat K ≤ R.ofNat (K + 1) := by
      rw [R.ofNat]; simpa [R.add_zero] using R.add_le_add_left (R.ofNat K) (R.le_of_lt R.zero_lt_one)
    have hmul := R.mul_le_mul_of_nonneg_right (R.le_of_lt hδ) hle1
    have hne : R.ofNat (K + 1) ≠ 0 := fun h => R.lt_irrefl 0 (h ▸ hK1)
    have hr : R.ofNat (K + 1) * δ = eps := by
      show R.ofNat (K + 1) * (eps * R.inv (R.ofNat (K + 1))) = eps
      rw [R.mul_comm eps, ← R.mul_assoc, R.mul_inv_cancel hne, R.one_mul]
    rwa [hr] at hmul
  exact R.le_trans hadd (R.add_le_add_left (BoundedLinearMap.opNorm H) hKδ)

end FinVec

-- Explicit finite 1/2-net of B_{ℓ_q^d} (for any q > 1 and d : Nat) via rounding toward zero!
theorem exists_half_net (d : Nat) (q : R) (hq : 1 < q) :
    ∃ (K : Nat) (net : Nat → Nat → R),
      0 < K ∧
      (∀ k, k < K → R.finSum d (fun i => R.rpow (R.abs (net k i)) q) ≤ 1) ∧
      (∀ z : Nat → R, R.finSum d (fun i => R.rpow (R.abs (z i)) q) ≤ 1 →
        ∃ k, k < K ∧
          R.rpow (R.finSum d (fun i => R.rpow (R.abs (z i - net k i)) q)) (R.inv q) ≤ R.inv (1 + 1)) := by
  have hqpos := p_pos hq
  have hqne : q ≠ 0 := fun h => R.lt_irrefl 0 (h ▸ hqpos)
  let M : Nat := 2 * d + 1
  have hMpos : (0 : R) < R.ofNat M := R.ofNat_pos (by omega)
  have hMne : R.ofNat M ≠ 0 := fun h => R.lt_irrefl 0 (h ▸ hMpos)
  -- Coordinate grid values: gridVal t = (ofNat t - ofNat M) * inv (ofNat M) for t ≤ 2 * M
  let gridVal : Nat → R := fun t => (R.ofNat t - R.ofNat M) * R.inv (R.ofNat M)
  -- Step 1: for any r : R with |r| ≤ 1, ∃ t ≤ 2 * M with |gridVal t| ≤ |r| and |r - gridVal t| ≤ inv (ofNat M)!
  have hcoord : ∀ r : R, R.abs r ≤ 1 →
      ∃ t : Nat, t ≤ 2 * M ∧ R.abs (gridVal t) ≤ R.abs r ∧ R.abs (r - gridVal t) ≤ R.inv (R.ofNat M) := by
    intro r hr
    -- Find largest k ≤ M with ofNat k ≤ ofNat M * |r|!
    have hfloor : ∀ n : Nat, ∀ x : R, 0 ≤ x → x ≤ R.ofNat n →
        ∃ k : Nat, k ≤ n ∧ R.ofNat k ≤ x ∧ x ≤ R.ofNat (k + 1) := by
      intro n x hx0 hxn
      induction n with
      | zero =>
        have hx : x = 0 := R.le_antisymm hxn hx0
        refine ⟨0, Nat.le_refl 0, hx ▸ R.le_refl 0, ?_⟩
        rw [hx, R.ofNat, R.ofNat, R.zero_add]; exact R.le_of_lt R.zero_lt_one
      | succ j ih =>
        rcases R.le_total x (R.ofNat j) with hle | hge
        · rcases ih hle with ⟨k, hkj, h1, h2⟩
          exact ⟨k, by omega, h1, h2⟩
        · exact ⟨j, by omega, hge, hxn⟩
    have hMr_nn : 0 ≤ R.ofNat M * R.abs r := R.mul_nonneg (R.le_of_lt hMpos) (R.abs_nonneg r)
    have hMr_le : R.ofNat M * R.abs r ≤ R.ofNat M := by
      simpa [R.mul_one] using R.mul_le_mul_of_nonneg_left (R.le_of_lt hMpos) hr
    rcases hfloor M (R.ofNat M * R.abs r) hMr_nn hMr_le with ⟨k, hkM, hk1, hk2⟩
    rcases R.le_total 0 r with hr0 | hr0
    · -- r ≥ 0: take t = M + k ≤ 2 * M, so gridVal t = ofNat k * inv (ofNat M) ∈ [0, r]!
      refine ⟨M + k, by omega, ?_, ?_⟩
      · have hgv : gridVal (M + k) = R.ofNat k * R.inv (R.ofNat M) := by
          dsimp only [gridVal]
          rw [R.ofNat_add, R.sub_eq_add_neg, R.add_comm (R.ofNat M), R.add_assoc, R.add_neg, R.add_zero]
        rw [hgv, R.abs_of_nonneg (R.mul_nonneg (R.ofNat_nonneg k) (R.le_of_lt (R.inv_pos hMpos)))]
        have hmul := R.mul_le_mul_of_nonneg_right (R.le_of_lt (R.inv_pos hMpos)) hk1
        rwa [R.mul_comm (R.ofNat M), R.mul_assoc, R.mul_inv_cancel hMne, R.mul_one] at hmul
      · have hgv : gridVal (M + k) = R.ofNat k * R.inv (R.ofNat M) := by
          dsimp only [gridVal]
          rw [R.ofNat_add, R.sub_eq_add_neg, R.add_comm (R.ofNat M), R.add_assoc, R.add_neg, R.add_zero]
        rw [hgv]
        have hge : R.ofNat k * R.inv (R.ofNat M) ≤ r := by
          rw [R.abs_of_nonneg hr0] at hk1
          have hmul := R.mul_le_mul_of_nonneg_right (R.le_of_lt (R.inv_pos hMpos)) hk1
          rwa [R.mul_comm (R.ofNat M), R.mul_assoc, R.mul_inv_cancel hMne, R.mul_one] at hmul
        rw [R.abs_of_nonneg (R.sub_nonneg_of_le hge)]
        rw [R.abs_of_nonneg hr0] at hk2
        have hk2' : R.ofNat M * r ≤ R.ofNat k + 1 := hk2
        have hmul := R.mul_le_mul_of_nonneg_right (R.le_of_lt (R.inv_pos hMpos)) hk2'
        rw [R.mul_comm (R.ofNat M), R.mul_assoc, R.mul_inv_cancel hMne, R.mul_one,
            R.right_distrib, R.one_mul] at hmul
        have hsub := R.add_le_add_left (-(R.ofNat k * R.inv (R.ofNat M))) hmul
        rw [R.add_comm _ r, ← R.add_assoc, R.neg_add, R.zero_add] at hsub
        exact hsub
    · -- r ≤ 0: take t = M - k ≤ 2 * M, so gridVal t = -(ofNat k * inv (ofNat M))!
      refine ⟨M - k, by omega, ?_, ?_⟩
      · have hgv : gridVal (M - k) = -(R.ofNat k * R.inv (R.ofNat M)) := by
          dsimp only [gridVal]
          have hMk : R.ofNat (M - k) + R.ofNat k = R.ofNat M := by
            rw [← R.ofNat_add]; exact congrArg R.ofNat (by omega)
          have hsub : R.ofNat (M - k) - R.ofNat M = -R.ofNat k := by
            rw [← hMk, R.sub_eq_add_neg, R.neg_add_distrib, ← R.add_assoc, R.add_neg, R.zero_add]
          rw [hsub, R.neg_mul]
        rw [hgv, R.abs_neg, R.abs_of_nonneg (R.mul_nonneg (R.ofNat_nonneg k) (R.le_of_lt (R.inv_pos hMpos)))]
        have hmul := R.mul_le_mul_of_nonneg_right (R.le_of_lt (R.inv_pos hMpos)) hk1
        rwa [R.mul_comm (R.ofNat M), R.mul_assoc, R.mul_inv_cancel hMne, R.mul_one] at hmul
      · have hgv : gridVal (M - k) = -(R.ofNat k * R.inv (R.ofNat M)) := by
          dsimp only [gridVal]
          have hMk : R.ofNat (M - k) + R.ofNat k = R.ofNat M := by
            rw [← R.ofNat_add]; exact congrArg R.ofNat (by omega)
          have hsub : R.ofNat (M - k) - R.ofNat M = -R.ofNat k := by
            rw [← hMk, R.sub_eq_add_neg, R.neg_add_distrib, ← R.add_assoc, R.add_neg, R.zero_add]
          rw [hsub, R.neg_mul]
        have hnr : R.abs r = -r := by
          rcases hr0 with hlt | h0
          · exact R.abs_of_neg hlt
          · rw [h0, R.abs_zero, R.neg_zero]
        rw [hgv, R.sub_eq_add_neg, R.neg_neg, ← R.abs_neg]
        have hge : R.ofNat k * R.inv (R.ofNat M) ≤ -r := by
          rw [hnr] at hk1
          have hmul := R.mul_le_mul_of_nonneg_right (R.le_of_lt (R.inv_pos hMpos)) hk1
          rwa [R.mul_comm (R.ofNat M), R.mul_assoc, R.mul_inv_cancel hMne, R.mul_one] at hmul
        have hneg_eq : -(r + R.ofNat k * R.inv (R.ofNat M)) = -r - R.ofNat k * R.inv (R.ofNat M) := by
          rw [R.neg_add_distrib, R.sub_eq_add_neg]
        rw [hneg_eq, R.abs_of_nonneg (R.sub_nonneg_of_le hge)]
        rw [hnr] at hk2
        have hk2' : R.ofNat M * -r ≤ R.ofNat k + 1 := hk2
        have hmul := R.mul_le_mul_of_nonneg_right (R.le_of_lt (R.inv_pos hMpos)) hk2'
        rw [R.mul_comm (R.ofNat M), R.mul_assoc, R.mul_inv_cancel hMne, R.mul_one,
            R.right_distrib, R.one_mul] at hmul
        have hsub := R.add_le_add_left (-(R.ofNat k * R.inv (R.ofNat M))) hmul
        rw [R.add_comm _ (-r), ← R.add_assoc, R.neg_add, R.zero_add] at hsub
        exact hsub
  let base := 2 * M + 1
  have hbase_pow_pos : ∀ i : Nat, 0 < base ^ i := fun i => by
    induction i with
    | zero => exact Nat.zero_lt_one
    | succ j ih => rw [Nat.pow_succ]; exact Nat.mul_pos ih (by omega)
  let decode : Nat → Nat → Nat := fun code i => (code / (base ^ i)) % base
  let gridVec : Nat → Nat → R := fun code i => if i < d then gridVal (decode code i) else 0
  let K : Nat := base ^ d
  have hKpos : 0 < K := hbase_pow_pos d
  let net : Nat → Nat → R := fun k =>
    @ite _ (R.finSum d (fun i => R.rpow (R.abs (gridVec k i)) q) ≤ 1) (Classical.propDecidable _)
      (gridVec k) (fun _ => 0)
  refine ⟨K, net, hKpos, fun k _ => ?_, fun z hz => ?_⟩
  · dsimp only [net]; split
    · assumption
    · rw [R.finSum_congr d (g := fun _ => 0) (fun _ _ => by rw [R.abs_zero, R.rpow_zero_base]),
          R.finSum_const_zero]; exact R.le_of_lt R.zero_lt_one
  · -- For each i < d, |z i| ≤ 1, so pick t i ≤ 2 * M via hcoord!
    have hzi : ∀ i, i < d → R.abs (z i) ≤ 1 := fun i hi => by
      have h1 := R.le_trans (R.finSum_term_le d (fun _ _ => R.rpow_nonneg hqpos) hi) hz
      have h2 := R.rpow_le_rpow_base (R.rpow_nonneg hqpos) h1 (R.inv_pos hqpos)
      rwa [R.rpow_mul_exp (R.abs_nonneg _) hqpos (R.inv_pos hqpos), R.mul_inv_cancel hqne,
           R.rpow_one_exp (R.abs_nonneg _), R.rpow_one_base (R.inv_pos hqpos)] at h2
    let t : Nat → Nat := fun i => if hi : i < d then Classical.choose (hcoord (z i) (hzi i hi)) else 0
    have ht_spec : ∀ i, i < d → t i < base ∧ R.abs (gridVal (t i)) ≤ R.abs (z i) ∧
        R.abs (z i - gridVal (t i)) ≤ R.inv (R.ofNat M) := fun i hi => by
      dsimp only [t]; rw [dite_eq_left hi]
      have hsp := Classical.choose_spec (hcoord (z i) (hzi i hi))
      exact ⟨by omega, hsp.2.1, hsp.2.2⟩
    -- Encode (t 0, ..., t (d-1)) into a Nat code < base^d!
    have henc : ∀ m, m ≤ d → ∃ code : Nat, code < base ^ m ∧ ∀ i, i < m → decode code i = t i := by
      intro m hm; induction m with
      | zero => exact ⟨0, by simp, fun _ h => by omega⟩
      | succ j ih =>
        rcases ih (by omega) with ⟨c, hc, hdec⟩
        refine ⟨c + t j * base ^ j, ?_, fun i hi => ?_⟩
        · have htlt : t j < base := (ht_spec j (by omega)).1
          have hstep : c + t j * base ^ j < base ^ j + t j * base ^ j := Nat.add_lt_add_right hc _
          have hle : base ^ j + t j * base ^ j ≤ base ^ (j + 1) := by
            have h1 : base ^ j + t j * base ^ j = (t j + 1) * base ^ j := by
              rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
            rw [h1, Nat.pow_succ, Nat.mul_comm (base ^ j) base]
            exact Nat.mul_le_mul_right (base ^ j) htlt
          exact Nat.lt_of_lt_of_le hstep hle
        · dsimp only [decode]
          by_cases hij : i < j
          · have hdiv : (c + t j * base ^ j) / base ^ i = c / base ^ i + t j * base ^ (j - i) := by
              have hpow : base ^ j = base ^ (j - i) * base ^ i := by
                rw [← Nat.pow_add]; exact congrArg (base ^ ·) (by omega)
              rw [hpow, ← Nat.mul_assoc]
              exact Nat.add_mul_div_right c (t j * base ^ (j - i)) (hbase_pow_pos i)
            rw [hdiv]
            have hmod : (c / base ^ i + t j * base ^ (j - i)) % base = (c / base ^ i) % base := by
              have hge1 : j - i = (j - i - 1) + 1 := by omega
              rw [hge1, Nat.pow_succ, ← Nat.mul_assoc, Nat.add_mul_mod_self_right]
            rw [hmod]; exact hdec i hij
          · have heq : i = j := by omega
            subst heq
            have hdiv : (c + t i * base ^ i) / base ^ i = c / base ^ i + t i :=
              Nat.add_mul_div_right c (t i) (hbase_pow_pos i)
            rw [hdiv, Nat.div_eq_of_lt hc, Nat.zero_add, Nat.mod_eq_of_lt (ht_spec i (by omega)).1]
    rcases henc d (Nat.le_refl d) with ⟨k, hk, hdec⟩
    have hgv_ball : R.finSum d (fun i => R.rpow (R.abs (gridVec k i)) q) ≤ 1 := by
      have hle : R.finSum d (fun i => R.rpow (R.abs (gridVec k i)) q) ≤
                 R.finSum d (fun i => R.rpow (R.abs (z i)) q) :=
        R.finSum_le_finSum d fun i hi => by
          dsimp only [gridVec]; rw [ite_eq_left hi, hdec i hi]
          exact R.rpow_le_rpow_base (R.abs_nonneg _) (ht_spec i hi).2.1 hqpos
      exact R.le_trans hle hz
    refine ⟨k, hk, ?_⟩
    have hnet_eq : net k = gridVec k := ite_eq_left hgv_ball
    rw [hnet_eq]
    have hdiff : R.finSum d (fun i => R.rpow (R.abs (z i - gridVec k i)) q) ≤
                 R.ofNat d * R.rpow (R.inv (R.ofNat M)) q := by
      have h1 : R.finSum d (fun i => R.rpow (R.abs (z i - gridVec k i)) q) ≤
                R.finSum d (fun _ => R.rpow (R.inv (R.ofNat M)) q) :=
        R.finSum_le_finSum d fun i hi => by
          dsimp only [gridVec]; rw [ite_eq_left hi, hdec i hi]
          exact R.rpow_le_rpow_base (R.abs_nonneg _) (ht_spec i hi).2.2 hqpos
      rwa [R.finSum_const] at h1
    have h2 : R.rpow (R.finSum d (fun i => R.rpow (R.abs (z i - gridVec k i)) q)) (R.inv q) ≤
              R.rpow (R.ofNat d) (R.inv q) * R.inv (R.ofNat M) := by
      have ha := R.rpow_le_rpow_base (R.finSum_nonneg d fun _ _ => R.rpow_nonneg hqpos) hdiff (R.inv_pos hqpos)
      rwa [R.rpow_mul_base (R.ofNat_nonneg d) (R.rpow_nonneg hqpos) (R.inv_pos hqpos),
           R.rpow_mul_exp (R.le_of_lt (R.inv_pos hMpos)) hqpos (R.inv_pos hqpos),
           R.mul_inv_cancel hqne, R.rpow_one_exp (R.le_of_lt (R.inv_pos hMpos))] at ha
    -- Bound d^{1/q} ≤ d (for d ≥ 1, since 1/q < 1; for d = 0, 0 ≤ 0!) and d / (2d+1) ≤ 1/2!
    have hd_le : R.rpow (R.ofNat d) (R.inv q) ≤ R.ofNat d := by
      cases d with
      | zero => show R.rpow 0 (R.inv q) ≤ 0; rw [R.rpow_zero_base]; exact R.le_refl 0
      | succ j =>
        have h1d : (1 : R) ≤ R.ofNat (j + 1) := by
          rw [R.ofNat]; simpa [R.zero_add] using R.add_le_add (R.ofNat_nonneg j) (R.le_refl 1)
        have hinv1 : R.inv q ≤ 1 := by
          have h := R.mul_lt_mul_of_pos_left (R.inv_pos hqpos) hq
          rw [R.mul_one, R.inv_mul_cancel hqne] at h; exact R.le_of_lt h
        -- d^{1/q} ≤ d^1 = d because d ≥ 1 and 1/q ≤ 1:
        -- Wait: prove x^{1/q} ≤ x for x ≥ 1 by raising both sides to q: x ≤ x^q!
        -- For x ≥ 1, x^q = x * x^{q-1} ≥ x * 1 = x!
        have hq1 : 0 < q - 1 := p_sub_one_pos hq
        have hxq : R.ofNat (j + 1) ≤ R.rpow (R.ofNat (j + 1)) q := by
          have hq_eq : q = 1 + (q - 1) := by
            rw [R.sub_eq_add_neg, R.add_comm q (-1), ← R.add_assoc, R.add_neg, R.zero_add]
          have hdpos : (0 : R) < R.ofNat (j + 1) := R.ofNat_pos (by omega)
          have hge1 : 1 ≤ R.rpow (R.ofNat (j + 1)) (q - 1) := by
            have h := R.rpow_le_rpow_base (R.le_of_lt R.zero_lt_one) h1d hq1
            rwa [R.rpow_one_base hq1] at h
          have hmul := R.mul_le_mul_of_nonneg_left (R.le_of_lt hdpos) hge1
          rw [R.mul_one] at hmul
          have hprod : R.ofNat (j + 1) * R.rpow (R.ofNat (j + 1)) (q - 1) = R.rpow (R.ofNat (j + 1)) q := by
            calc R.ofNat (j + 1) * R.rpow (R.ofNat (j + 1)) (q - 1)
                = R.rpow (R.ofNat (j + 1)) 1 * R.rpow (R.ofNat (j + 1)) (q - 1) := by rw [R.rpow_one_exp (R.le_of_lt hdpos)]
              _ = R.rpow (R.ofNat (j + 1)) (1 + (q - 1)) := (R.rpow_add hdpos R.zero_lt_one hq1).symm
              _ = R.rpow (R.ofNat (j + 1)) q := by rw [← hq_eq]
          rwa [hprod] at hmul
        have h3 := R.rpow_le_rpow_base (R.ofNat_nonneg (j + 1)) hxq (R.inv_pos hqpos)
        rwa [R.rpow_mul_exp (R.ofNat_nonneg (j + 1)) hqpos (R.inv_pos hqpos),
             R.mul_inv_cancel hqne, R.rpow_one_exp (R.ofNat_nonneg (j + 1))] at h3
    have hfrac : R.ofNat d * R.inv (R.ofNat M) ≤ R.inv (1 + 1) := by
      -- (1 + 1) * d = 2*d ≤ 2*d + 1 = M!
      have h2d : (1 + 1) * R.ofNat d ≤ R.ofNat M := by
        have h2d_eq : (1 + 1) * R.ofNat d = R.ofNat (2 * d) := by
          rw [R.right_distrib, R.one_mul, ← R.ofNat_add]; exact congrArg R.ofNat (by omega)
        rw [h2d_eq]
        show R.ofNat (2 * d) ≤ R.ofNat (2 * d + 1)
        rw [R.ofNat]; simpa [R.add_zero] using R.add_le_add_left (R.ofNat (2 * d)) (R.le_of_lt R.zero_lt_one)
      have h2pos : (0 : R) < 1 + 1 := by
        have := R.add_lt_add R.zero_lt_one R.zero_lt_one; rwa [R.add_zero] at this
      have h2ne : (1 : R) + 1 ≠ 0 := fun h => R.lt_irrefl 0 (h ▸ h2pos)
      have hmul := R.mul_le_mul_of_nonneg_left (R.le_of_lt (R.mul_pos (R.inv_pos h2pos) (R.inv_pos hMpos))) h2d
      have hl : (R.inv (1 + 1) * R.inv (R.ofNat M)) * ((1 + 1) * R.ofNat d) = R.ofNat d * R.inv (R.ofNat M) := by
        calc (R.inv (1 + 1) * R.inv (R.ofNat M)) * ((1 + 1) * R.ofNat d)
            = (R.inv (1 + 1) * (1 + 1)) * (R.ofNat d * R.inv (R.ofNat M)) := by
              simp only [R.mul_assoc, R.mul_left_comm, R.mul_comm]
          _ = R.ofNat d * R.inv (R.ofNat M) := by rw [R.inv_mul_cancel h2ne, R.one_mul]
      have hr : (R.inv (1 + 1) * R.inv (R.ofNat M)) * R.ofNat M = R.inv (1 + 1) := by
        rw [R.mul_assoc, R.inv_mul_cancel hMne, R.mul_one]
      rwa [hl, hr] at hmul
    exact R.le_trans h2 (R.le_trans (R.mul_le_mul_of_nonneg_right (R.le_of_lt (R.inv_pos hMpos)) hd_le) hfrac)

-- Block projection of u : Lpu X p hp onto [a, a + d)
def Lpu.block {X : Type} [NormedSpace X] {p : R} {hp : 1 < p} (a d : Nat) (u : Lpu X p hp) : Lpu X p hp :=
  Lpu.tail a (Lpu.trunc (a + d) u)

theorem Lpu.block_val {X : Type} [NormedSpace X] {p : R} {hp : 1 < p} (a d : Nat) (u : Lpu X p hp) (i : Nat) :
    (Lpu.block a d u).val i = if a ≤ i ∧ i < a + d then u.val i else VecSpace.zero := by
  show tailSeq a (truncSeq (a + d) u.val) i = _
  dsimp only [tailSeq, truncSeq]
  by_cases h1 : a ≤ i
  · by_cases h2 : i < a + d
    · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left (And.intro h1 h2)]
    · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right (fun h => h2 h.2)]
  · rw [ite_eq_right h1, ite_eq_right (fun h => h1 h.1)]

-- Embed a finite d-tuple (v : Nat → X) at [a, a + d) into Lpu X p hp!
def Lpu.ofBlock {X : Type} [NormedSpace X] (p : R) (hp : 1 < p) (a d : Nat) (v : Nat → X) : Lpu X p hp where
  val i := if a ≤ i ∧ i < a + d then v (i - a) else VecSpace.zero
  mem := by
    have hppos := p_pos hp
    have hbdd : BoundedWeakLp p (fun i => if a ≤ i ∧ i < a + d then v (i - a) else VecSpace.zero) := by
      refine ⟨R.rpow (R.finSum d (fun i => R.rpow (NormedSpace.norm (v i)) p)) (R.inv p),
        R.rpow_nonneg (R.inv_pos hppos), fun n f hf => ?_⟩
      -- Every term at a + i (i < d) has |f(v i)| ≤ ‖v i‖!
      have hle : R.finSum n (fun j => R.rpow (R.abs (f.toFun (if a ≤ j ∧ j < a + d then v (j - a) else VecSpace.zero))) p) ≤
                 R.finSum d (fun i => R.rpow (NormedSpace.norm (v i)) p) := by
        have hstep : R.finSum n (fun j => R.rpow (R.abs (f.toFun (if a ≤ j ∧ j < a + d then v (j - a) else VecSpace.zero))) p) ≤
                     R.finSum (a + d) (fun j => R.rpow (R.abs (f.toFun (if a ≤ j ∧ j < a + d then v (j - a) else VecSpace.zero))) p) := by
          by_cases hna : n ≤ a + d
          · have hd : a + d = n + (a + d - n) := by omega
            have hsp : R.finSum (a + d) (fun j => R.rpow (R.abs (f.toFun (if a ≤ j ∧ j < a + d then v (j - a) else VecSpace.zero))) p) =
                       R.finSum n (fun j => R.rpow (R.abs (f.toFun (if a ≤ j ∧ j < a + d then v (j - a) else VecSpace.zero))) p) +
                       R.finSum (a + d - n) (fun i => R.rpow (R.abs (f.toFun (if a ≤ n + i ∧ n + i < a + d then v (n + i - a) else VecSpace.zero))) p) := by
              calc R.finSum (a + d) (fun j => R.rpow (R.abs (f.toFun (if a ≤ j ∧ j < a + d then v (j - a) else VecSpace.zero))) p)
                  = R.finSum (n + (a + d - n)) (fun j => R.rpow (R.abs (f.toFun (if a ≤ j ∧ j < a + d then v (j - a) else VecSpace.zero))) p) :=
                    congrArg (fun t => R.finSum t _) hd
                _ = _ := finSum_split n (a + d - n) _
            rw [hsp]
            have hnn := R.finSum_nonneg (a + d - n) (f := fun i => R.rpow (R.abs (f.toFun (if a ≤ n + i ∧ n + i < a + d then v (n + i - a) else VecSpace.zero))) p)
              (fun _ _ => R.rpow_nonneg hppos)
            have h1 := R.add_le_add_left (R.finSum n (fun j => R.rpow (R.abs (f.toFun (if a ≤ j ∧ j < a + d then v (j - a) else VecSpace.zero))) p)) hnn
            rwa [R.add_zero] at h1
          · have hd : n = (a + d) + (n - (a + d)) := by omega
            rw [hd, finSum_split (a + d) (n - (a + d))]
            have h0 : R.finSum (n - (a + d)) (fun i => R.rpow (R.abs (f.toFun (if a ≤ a + d + i ∧ a + d + i < a + d then v (a + d + i - a) else VecSpace.zero))) p) = 0 := by
              rw [R.finSum_congr _ (g := fun _ => 0) (fun i _ => by
                rw [ite_eq_right (by omega : ¬ (a ≤ a + d + i ∧ a + d + i < a + d)),
                    BoundedLinearMap.dual_map_zero, R.abs_zero, R.rpow_zero_base]), R.finSum_const_zero]
            rw [h0, R.add_zero]; exact R.le_refl _
        have hsplit : R.finSum (a + d) (fun j => R.rpow (R.abs (f.toFun (if a ≤ j ∧ j < a + d then v (j - a) else VecSpace.zero))) p) =
                      R.finSum d (fun i => R.rpow (R.abs (f.toFun (v i))) p) := by
          rw [finSum_split a d]
          have hhead : R.finSum a (fun j => R.rpow (R.abs (f.toFun (if a ≤ j ∧ j < a + d then v (j - a) else VecSpace.zero))) p) = 0 := by
            rw [R.finSum_congr a (g := fun _ => 0) (fun j hj => by
              rw [ite_eq_right (by omega : ¬ (a ≤ j ∧ j < a + d)),
                  BoundedLinearMap.dual_map_zero, R.abs_zero, R.rpow_zero_base]), R.finSum_const_zero]
          rw [hhead, R.zero_add]
          exact R.finSum_congr d fun i hi => by
            rw [ite_eq_left (And.intro (by omega : a ≤ a + i) (by omega : a + i < a + d))]
            have hsub : a + i - a = i := by omega
            rw [hsub]
        rw [hsplit] at hstep
        have hbd : R.finSum d (fun i => R.rpow (R.abs (f.toFun (v i))) p) ≤
                   R.finSum d (fun i => R.rpow (NormedSpace.norm (v i)) p) :=
          R.finSum_le_finSum d fun i _ => R.rpow_le_rpow_base (R.abs_nonneg _)
            (R.le_trans (BoundedLinearMap.le_opNorm f (v i))
              (by simpa [R.one_mul] using R.mul_le_mul_of_nonneg_right (NormedSpace.norm_nonneg (v i)) hf)) hppos
        exact R.le_trans hstep hbd
      exact R.rpow_le_rpow_base (R.finSum_nonneg n fun _ _ => R.rpow_nonneg hppos) hle (R.inv_pos hppos)
    refine ⟨hbdd, fun eps heps => ⟨a + d, ?_⟩⟩
    have hle : weakLpNorm p hp (tailSeq (a + d) _) (boundedWeakLp_tail hp hbdd (a + d)) ≤ 0 :=
      weakLpNorm_le hp _ fun n f _ => by
        rw [R.finSum_congr n (g := fun _ => 0) (fun j _ => by
          dsimp only [tailSeq]
          by_cases h1 : a + d ≤ j
          · rw [ite_eq_left h1, ite_eq_right (by omega : ¬ (a ≤ j ∧ j < a + d)),
                BoundedLinearMap.dual_map_zero, R.abs_zero, R.rpow_zero_base]
          · rw [ite_eq_right h1, BoundedLinearMap.dual_map_zero, R.abs_zero, R.rpow_zero_base]),
          R.finSum_const_zero, R.rpow_zero_base]; exact R.le_refl 0
    exact R.lt_of_le_of_lt hle heps

-- Lemma 5C.2: Finite-block nuclear representation via 1/2-net + Hahn-Banach on ℓ_∞^K(X)!
theorem fin_block_nuclear {X : Type} [NormedSpace X] {p : R} {hp : 1 < p}
    (φ : BoundedLinearMap.Dual (Lpu X p hp)) (a d : Nat) (C : R) (hC : 0 ≤ C)
    (hbd : ∀ u : Lpu X p hp, R.abs (φ.toFun (Lpu.block a d u)) ≤ C * Lpu.norm (Lpu.block a d u)) :
    ∃ (K : Nat) (z : Nat → Nat → R) (h : Nat → BoundedLinearMap.Dual X),
      (∀ k, k < K → InLpBall (pConj p) (z k) ∧ ∀ n, ¬ (a ≤ n ∧ n < a + d) → z k n = 0) ∧
      R.finSum K (fun k => BoundedLinearMap.opNorm (h k)) ≤ (1 + 1) * C ∧
      ∀ u : Lpu X p hp,
        φ.toFun (Lpu.block a d u) =
          R.finSum K (fun k => R.finSum d (fun i => z k (a + i) * (h k).toFun (u.val (a + i)))) := by
  have hppos := p_pos hp
  have hqgt1 := pConj_gt_one hp
  have hqpos := pConj_pos hp
  have hpq := inv_p_add_inv_pConj hp
  have hpne : p ≠ 0 := fun h => R.lt_irrefl 0 (h ▸ hppos)
  have hqne : pConj p ≠ 0 := fun h => R.lt_irrefl 0 (h ▸ hqpos)
  rcases exists_half_net d (pConj p) hqgt1 with ⟨K, net, _, hnet_ball, hnet_approx⟩
  -- Define A(u) ∈ FinVec K X by (A u)_k = ∑_{i < d} net k i • u (a + i)!
  let evalNet : (Nat → X) → FinVec K X := fun v ⟨k, _⟩ =>
    vecFinSum d (fun i => VecSpace.smul (net k i) (v i))
  -- Key estimate: norm (Lpu.ofBlock p hp a d v) ≤ 2 * norm (evalNet v)!
  have hkey : ∀ v : Nat → X,
      Lpu.norm (Lpu.ofBlock p hp a d v) ≤ (1 + 1) * FinVec.norm (evalNet v) := by
    intro v
    -- First show: ∀ z ∈ B_{ℓ_{p*}^d}, ‖∑_{i < d} z i • v i‖ ≤ norm (Lpu.ofBlock p hp a d v)!
    have hz_le : ∀ z : Nat → R, R.finSum d (fun i => R.rpow (R.abs (z i)) (pConj p)) ≤ 1 →
        NormedSpace.norm (vecFinSum d (fun i => VecSpace.smul (z i) (v i))) ≤
          Lpu.norm (Lpu.ofBlock p hp a d v) := by
      intro z hz
      rcases norming_functional (vecFinSum d (fun i => VecSpace.smul (z i) (v i))) with ⟨f, hf, hfv⟩
      rw [← hfv, Lpu.vecFinSum_dual_smul f d z v]
      have h1 : R.finSum d (fun i => z i * f.toFun (v i)) ≤
                R.finSum d (fun i => R.abs (f.toFun (v i)) * R.abs (z i)) := by
        have habs := R.le_trans (R.le_abs _) (R.abs_finSum d (fun i => z i * f.toFun (v i)))
        have hcongr : R.finSum d (fun i => R.abs (z i * f.toFun (v i))) =
                      R.finSum d (fun i => R.abs (f.toFun (v i)) * R.abs (z i)) :=
          R.finSum_congr d fun i _ => by rw [R.abs_mul, R.mul_comm]
        rwa [hcongr] at habs
      have hH := R.holder_fin d (fun i => R.abs (f.toFun (v i))) (fun i => R.abs (z i)) p (pConj p)
        hppos hqpos hpq (fun _ _ => R.abs_nonneg _) (fun _ _ => R.abs_nonneg _)
      have hz1 : R.rpow (R.finSum d (fun i => R.rpow (R.abs (z i)) (pConj p))) (R.inv (pConj p)) ≤ 1 := by
        have h := R.rpow_le_rpow_base (R.finSum_nonneg d fun _ _ => R.rpow_nonneg hqpos) hz (R.inv_pos hqpos)
        rwa [R.rpow_one_base (R.inv_pos hqpos)] at h
      have hf_le : R.rpow (R.finSum d (fun i => R.rpow (R.abs (f.toFun (v i))) p)) (R.inv p) ≤
                   Lpu.norm (Lpu.ofBlock p hp a d v) := by
        have heq : R.finSum (a + d) (fun j => R.rpow (R.abs (f.toFun ((Lpu.ofBlock p hp a d v).val j))) p) =
                   R.finSum d (fun i => R.rpow (R.abs (f.toFun (v i))) p) := by
          rw [finSum_split a d]
          have hhead : R.finSum a (fun j => R.rpow (R.abs (f.toFun ((Lpu.ofBlock p hp a d v).val j))) p) = 0 := by
            rw [R.finSum_congr a (g := fun _ => 0) (fun j hj => by
              show R.rpow (R.abs (f.toFun (if a ≤ j ∧ j < a + d then v (j - a) else VecSpace.zero))) p = 0
              rw [ite_eq_right (by omega : ¬ (a ≤ j ∧ j < a + d)), BoundedLinearMap.dual_map_zero, R.abs_zero, R.rpow_zero_base]),
              R.finSum_const_zero]
          rw [hhead, R.zero_add]
          exact R.finSum_congr d fun i hi => by
            show R.rpow (R.abs (f.toFun (if a ≤ a + i ∧ a + i < a + d then v (a + i - a) else VecSpace.zero))) p = _
            rw [ite_eq_left (And.intro (by omega : a ≤ a + i) (by omega : a + i < a + d))]
            have hsub : a + i - a = i := by omega
            rw [hsub]
        rw [← heq]
        exact le_weakLpNorm hp (Classical.choose (Lpu.ofBlock p hp a d v).mem) (a + d) f hf
      exact R.le_trans h1 (R.le_trans hH (R.le_trans
        (R.mul_le_mul_of_nonneg_right (R.rpow_nonneg (R.inv_pos hqpos)) hf_le)
        (by simpa [R.mul_one] using R.mul_le_mul_of_nonneg_left (Lpu.norm_nonneg _) hz1)))
    -- Second: for any f ∈ B_{X*}, let S_f := (∑_{i < d} |f(v i)|^p)^{1/p}.
    -- Show S_f ≤ norm (evalNet v) + (1/2) * Lpu.norm (ofBlock v)!
    have hweak_le : Lpu.norm (Lpu.ofBlock p hp a d v) ≤
        FinVec.norm (evalNet v) + R.inv (1 + 1) * Lpu.norm (Lpu.ofBlock p hp a d v) := by
      apply weakLpNorm_le hp _
      intro n f hf
      -- Truncate sum to d terms (since ofBlock is supported on [a, a + d)):
      have htrunc : R.finSum n (fun j => R.rpow (R.abs (f.toFun ((Lpu.ofBlock p hp a d v).val j))) p) ≤
                    R.finSum d (fun i => R.rpow (R.abs (f.toFun (v i))) p) := by
        have hstep : R.finSum n (fun j => R.rpow (R.abs (f.toFun ((Lpu.ofBlock p hp a d v).val j))) p) ≤
                     R.finSum (a + d) (fun j => R.rpow (R.abs (f.toFun ((Lpu.ofBlock p hp a d v).val j))) p) := by
          by_cases hna : n ≤ a + d
          · have hd : a + d = n + (a + d - n) := by omega
            rw [hd, finSum_split n (a + d - n)]
            have hnn := R.finSum_nonneg (a + d - n) (f := fun i => R.rpow (R.abs (f.toFun ((Lpu.ofBlock p hp a d v).val (n + i)))) p)
              (fun _ _ => R.rpow_nonneg hppos)
            have h1 := R.add_le_add_left (R.finSum n (fun j => R.rpow (R.abs (f.toFun (if a ≤ j ∧ j < a + d then v (j - a) else VecSpace.zero))) p)) hnn
            rwa [R.add_zero] at h1
          · have hd : n = (a + d) + (n - (a + d)) := by omega
            rw [hd, finSum_split (a + d) (n - (a + d))]
            have h0 : R.finSum (n - (a + d)) (fun i => R.rpow (R.abs (f.toFun ((Lpu.ofBlock p hp a d v).val (a + d + i)))) p) = 0 := by
              rw [R.finSum_congr _ (g := fun _ => 0) (fun i _ => by
                show R.rpow (R.abs (f.toFun (if a ≤ a + d + i ∧ a + d + i < a + d then v (a + d + i - a) else VecSpace.zero))) p = 0
                rw [ite_eq_right (by omega : ¬ (a ≤ a + d + i ∧ a + d + i < a + d)),
                    BoundedLinearMap.dual_map_zero, R.abs_zero, R.rpow_zero_base]), R.finSum_const_zero]
            rw [h0, R.add_zero]; exact R.le_refl _
        have hsplit : R.finSum (a + d) (fun j => R.rpow (R.abs (f.toFun ((Lpu.ofBlock p hp a d v).val j))) p) =
                      R.finSum d (fun i => R.rpow (R.abs (f.toFun (v i))) p) := by
          rw [finSum_split a d]
          have hhead : R.finSum a (fun j => R.rpow (R.abs (f.toFun ((Lpu.ofBlock p hp a d v).val j))) p) = 0 := by
            rw [R.finSum_congr a (g := fun _ => 0) (fun j hj => by
              show R.rpow (R.abs (f.toFun (if a ≤ j ∧ j < a + d then v (j - a) else VecSpace.zero))) p = 0
              rw [ite_eq_right (by omega : ¬ (a ≤ j ∧ j < a + d)), BoundedLinearMap.dual_map_zero, R.abs_zero, R.rpow_zero_base]),
              R.finSum_const_zero]
          rw [hhead, R.zero_add]
          exact R.finSum_congr d fun i hi => by
            show R.rpow (R.abs (f.toFun (if a ≤ a + i ∧ a + i < a + d then v (a + i - a) else VecSpace.zero))) p = _
            rw [ite_eq_left (And.intro (by omega : a ≤ a + i) (by omega : a + i < a + d))]
            have hsub : a + i - a = i := by omega
            rw [hsub]
        rwa [hsplit] at hstep
      have htr := R.rpow_le_rpow_base (R.finSum_nonneg n fun _ _ => R.rpow_nonneg hppos) htrunc (R.inv_pos hppos)
      let Sf := R.finSum d (fun i => R.rpow (R.abs (f.toFun (v i))) p)
      have hSf_nn : 0 ≤ Sf := R.finSum_nonneg d fun _ _ => R.rpow_nonneg hppos
      rcases hSf_nn with hSf_pos | hSf_zero
      · -- Construct dualizing vector z ∈ B_{ℓ_{p*}^d} with ∑_{i < d} z i * f(v i) = Sf^{1/p}!
        have hp1 : 0 < p - 1 := p_sub_one_pos hp
        let denom := R.rpow Sf (R.inv (pConj p))
        have hdenom_pos : 0 < denom := R.rpow_pos hSf_pos (R.inv_pos hqpos)
        have hdenom_ne : denom ≠ 0 := fun h => R.lt_irrefl 0 (h ▸ hdenom_pos)
        let z : Nat → R := fun i =>
          (@ite _ (0 ≤ f.toFun (v i)) (Classical.propDecidable _) 1 (-1)) *
          R.rpow (R.abs (f.toFun (v i))) (p - 1) * R.inv denom
        have hz_ball : R.finSum d (fun i => R.rpow (R.abs (z i)) (pConj p)) ≤ 1 := by
          have hp1q : (p - 1) * pConj p = p := by
            have hp1_ne : p - 1 ≠ 0 := fun h => R.lt_irrefl 0 (h ▸ hp1)
            show (p - 1) * (p * R.inv (p - 1)) = p
            rw [R.mul_comm p (R.inv (p - 1)), ← R.mul_assoc, R.mul_inv_cancel hp1_ne, R.one_mul]
          have hdq : R.rpow (R.inv denom) (pConj p) = R.inv Sf := by
            have h1 : R.rpow denom (pConj p) = Sf := by
              show R.rpow (R.rpow Sf (R.inv (pConj p))) (pConj p) = Sf
              rw [R.rpow_mul_exp (R.le_of_lt hSf_pos) (R.inv_pos hqpos) hqpos,
                  R.inv_mul_cancel hqne, R.rpow_one_exp (R.le_of_lt hSf_pos)]
            have hmul : R.rpow denom (pConj p) * R.rpow (R.inv denom) (pConj p) = 1 := by
              rw [← R.rpow_mul_base (R.le_of_lt hdenom_pos) (R.le_of_lt (R.inv_pos hdenom_pos)) hqpos,
                  R.mul_inv_cancel hdenom_ne, R.rpow_one_base hqpos]
            rw [h1] at hmul
            have hSf_ne : Sf ≠ 0 := fun h => R.lt_irrefl 0 (h ▸ hSf_pos)
            calc R.rpow (R.inv denom) (pConj p) = (R.inv Sf * Sf) * R.rpow (R.inv denom) (pConj p) := by rw [R.inv_mul_cancel hSf_ne, R.one_mul]
              _ = R.inv Sf * (Sf * R.rpow (R.inv denom) (pConj p)) := R.mul_assoc _ _ _
              _ = R.inv Sf := by rw [hmul, R.mul_one]
          have hcongr : R.finSum d (fun i => R.rpow (R.abs (z i)) (pConj p)) = R.inv Sf * Sf := by
            rw [← R.finSum_mul_left]
            exact R.finSum_congr d fun i _ => by
              dsimp only [z]
              have hsgn : R.abs (@ite _ (0 ≤ f.toFun (v i)) (Classical.propDecidable _) (1 : R) (-1)) = 1 := by
                split; exact R.abs_of_nonneg (R.le_of_lt R.zero_lt_one)
                rw [R.abs_neg]; exact R.abs_of_nonneg (R.le_of_lt R.zero_lt_one)
              rw [R.abs_mul, R.abs_mul, hsgn, R.one_mul, R.abs_of_nonneg (R.rpow_nonneg hp1),
                  R.abs_of_nonneg (R.le_of_lt (R.inv_pos hdenom_pos)),
                  R.rpow_mul_base (R.rpow_nonneg hp1) (R.le_of_lt (R.inv_pos hdenom_pos)) hqpos,
                  R.rpow_mul_exp (R.abs_nonneg _) hp1 hqpos, hp1q, hdq, R.mul_comm]
          have hSf_ne : Sf ≠ 0 := fun h => R.lt_irrefl 0 (h ▸ hSf_pos)
          rw [hcongr, R.inv_mul_cancel hSf_ne]; exact R.le_refl 1
        have hz_eval : R.finSum d (fun i => z i * f.toFun (v i)) = R.rpow Sf (R.inv p) := by
          have hcongr : R.finSum d (fun i => z i * f.toFun (v i)) = R.inv denom * Sf := by
            rw [← R.finSum_mul_left]
            exact R.finSum_congr d fun i _ => by
              dsimp only [z]
              have hsgn : (@ite _ (0 ≤ f.toFun (v i)) (Classical.propDecidable _) (1 : R) (-1)) * f.toFun (v i) =
                          R.abs (f.toFun (v i)) := by
                split
                · rename_i hge; rw [R.one_mul, R.abs_of_nonneg hge]
                · rename_i hlt
                  have hneg : f.toFun (v i) < 0 := by
                    rcases R.lt_trichotomy (f.toFun (v i)) 0 with h | heq | h
                    · exact h
                    · exact False.elim (hlt (heq ▸ R.le_refl 0))
                    · exact False.elim (hlt (R.le_of_lt h))
                  rw [R.neg_mul, R.one_mul, R.abs_of_neg hneg]
              have hprod : R.abs (f.toFun (v i)) * R.rpow (R.abs (f.toFun (v i))) (p - 1) =
                           R.rpow (R.abs (f.toFun (v i))) p := by
                rcases R.abs_nonneg (f.toFun (v i)) with ha | ha
                · have hp_eq : p = 1 + (p - 1) := by
                    rw [R.sub_eq_add_neg, R.add_comm p (-1), ← R.add_assoc, R.add_neg, R.zero_add]
                  calc R.abs (f.toFun (v i)) * R.rpow (R.abs (f.toFun (v i))) (p - 1)
                      = R.rpow (R.abs (f.toFun (v i))) 1 * R.rpow (R.abs (f.toFun (v i))) (p - 1) := by
                        rw [R.rpow_one_exp (R.le_of_lt ha)]
                    _ = R.rpow (R.abs (f.toFun (v i))) (1 + (p - 1)) := (R.rpow_add ha R.zero_lt_one hp1).symm
                    _ = R.rpow (R.abs (f.toFun (v i))) p := by rw [← hp_eq]
                · rw [← ha, R.zero_mul, R.rpow_zero_base]
              calc (@ite _ (0 ≤ f.toFun (v i)) (Classical.propDecidable _) (1 : R) (-1)) *
                     R.rpow (R.abs (f.toFun (v i))) (p - 1) * R.inv denom * f.toFun (v i)
                  = R.inv denom * (((@ite _ (0 ≤ f.toFun (v i)) (Classical.propDecidable _) (1 : R) (-1)) * f.toFun (v i)) *
                     R.rpow (R.abs (f.toFun (v i))) (p - 1)) := by
                    simp only [R.mul_assoc, R.mul_left_comm, R.mul_comm]
                _ = R.inv denom * R.rpow (R.abs (f.toFun (v i))) p := by rw [hsgn, hprod]
          have hSsplit : Sf = R.rpow Sf (R.inv p) * denom := by
            show Sf = R.rpow Sf (R.inv p) * R.rpow Sf (R.inv (pConj p))
            rw [← R.rpow_add hSf_pos (R.inv_pos hppos) (R.inv_pos hqpos), hpq, R.rpow_one_exp (R.le_of_lt hSf_pos)]
          rw [hcongr]
          calc R.inv denom * Sf = R.inv denom * (R.rpow Sf (R.inv p) * denom) := congrArg (R.inv denom * ·) hSsplit
            _ = R.rpow Sf (R.inv p) * (R.inv denom * denom) := by simp only [R.mul_assoc, R.mul_left_comm, R.mul_comm]
            _ = R.rpow Sf (R.inv p) := by rw [R.inv_mul_cancel hdenom_ne, R.mul_one]
        -- Approximate z by net k0 with ‖z - net k0‖_{p*} ≤ 1/2!
        rcases hnet_approx z hz_ball with ⟨k0, hk0, hdist⟩
        have hvec_eval : R.rpow Sf (R.inv p) ≤ NormedSpace.norm (vecFinSum d (fun i => VecSpace.smul (z i) (v i))) := by
          rw [← hz_eval, ← Lpu.vecFinSum_dual_smul f d z v]
          exact R.le_trans (R.le_abs _) (R.le_trans (BoundedLinearMap.le_opNorm f _)
            (by simpa [R.one_mul] using R.mul_le_mul_of_nonneg_right (NormedSpace.norm_nonneg _) hf))
        have hsplit_v : vecFinSum d (fun i => VecSpace.smul (z i) (v i)) =
            VecSpace.add (evalNet v ⟨k0, hk0⟩) (vecFinSum d (fun i => VecSpace.smul (z i - net k0 i) (v i))) := by
          dsimp only [evalNet]
          rw [← Lpu.vecFinSum_add]
          exact Lpu.vecFinSum_congr d fun i _ => by
            rw [← VecSpace.add_smul, R.sub_eq_add_neg, R.add_comm (z i), ← R.add_assoc, R.add_neg, R.zero_add]
        have htri : NormedSpace.norm (vecFinSum d (fun i => VecSpace.smul (z i) (v i))) ≤
            FinVec.norm (evalNet v) + NormedSpace.norm (vecFinSum d (fun i => VecSpace.smul (z i - net k0 i) (v i))) := by
          rw [hsplit_v]
          have h1 := NormedSpace.norm_add (evalNet v ⟨k0, hk0⟩) (vecFinSum d (fun i => VecSpace.smul (z i - net k0 i) (v i)))
          have hk0_le : NormedSpace.norm (evalNet v ⟨k0, hk0⟩) ≤ FinVec.norm (evalNet v) := by
            have h := le_maxFin K (fun j => if hj : j < K then NormedSpace.norm (evalNet v ⟨j, hj⟩) else 0) hk0
            rwa [dite_eq_left hk0] at h
          exact R.le_trans h1 (R.add_le_add hk0_le (R.le_refl _))
        -- Bound second term by (1/2) * Lpu.norm (ofBlock v) using hz_le on 2*(z - net k0)!
        have hrem : NormedSpace.norm (vecFinSum d (fun i => VecSpace.smul (z i - net k0 i) (v i))) ≤
            R.inv (1 + 1) * Lpu.norm (Lpu.ofBlock p hp a d v) := by
          have h2pos : (0 : R) < 1 + 1 := by
            have := R.add_lt_add R.zero_lt_one R.zero_lt_one; rwa [R.add_zero] at this
          have h2ne : (1 : R) + 1 ≠ 0 := fun h => R.lt_irrefl 0 (h ▸ h2pos)
          have h2ball : R.finSum d (fun i => R.rpow (R.abs ((1 + 1) * (z i - net k0 i))) (pConj p)) ≤ 1 := by
            have heq : R.finSum d (fun i => R.rpow (R.abs ((1 + 1) * (z i - net k0 i))) (pConj p)) =
                       R.rpow (1 + 1) (pConj p) * R.finSum d (fun i => R.rpow (R.abs (z i - net k0 i)) (pConj p)) := by
              rw [← R.finSum_mul_left]
              exact R.finSum_congr d fun i _ => by
                rw [R.abs_mul, R.abs_of_nonneg (R.le_of_lt h2pos),
                    R.rpow_mul_base (R.le_of_lt h2pos) (R.abs_nonneg _) hqpos]
            rw [heq]
            have hpow := R.rpow_le_rpow_base (R.rpow_nonneg (R.inv_pos hqpos)) hdist hqpos
            rw [R.rpow_mul_exp (R.finSum_nonneg d fun _ _ => R.rpow_nonneg hqpos) (R.inv_pos hqpos) hqpos,
                R.inv_mul_cancel hqne, R.rpow_one_exp (R.finSum_nonneg d fun _ _ => R.rpow_nonneg hqpos)] at hpow
            have hmul := R.mul_le_mul_of_nonneg_left (R.rpow_nonneg (x := 1 + 1) hqpos) hpow
            rwa [← R.rpow_mul_base (R.le_of_lt h2pos) (R.le_of_lt (R.inv_pos h2pos)) hqpos,
                 R.mul_inv_cancel h2ne, R.rpow_one_base hqpos] at hmul
          have h2le := hz_le (fun i => (1 + 1) * (z i - net k0 i)) h2ball
          have hsmul_sum : vecFinSum d (fun i => VecSpace.smul ((1 + 1) * (z i - net k0 i)) (v i)) =
                           VecSpace.smul (1 + 1) (vecFinSum d (fun i => VecSpace.smul (z i - net k0 i) (v i))) := by
            rw [← Lpu.vecFinSum_smul]
            exact Lpu.vecFinSum_congr d fun i _ => VecSpace.mul_smul (1 + 1) (z i - net k0 i) (v i)
          rw [hsmul_sum, NormedSpace.norm_smul, R.abs_of_nonneg (R.le_of_lt h2pos)] at h2le
          have hmul := R.mul_le_mul_of_nonneg_left (R.le_of_lt (R.inv_pos h2pos)) h2le
          rwa [← R.mul_assoc, R.inv_mul_cancel h2ne, R.one_mul] at hmul
        exact R.le_trans htr (R.le_trans hvec_eval (R.le_trans htri (R.add_le_add (R.le_refl _) hrem)))
      · -- Sf = 0
        have h0 : R.rpow Sf (R.inv p) = 0 := by rw [← hSf_zero, R.rpow_zero_base]
        rw [h0] at htr
        have hnn : 0 ≤ FinVec.norm (evalNet v) + R.inv (1 + 1) * Lpu.norm (Lpu.ofBlock p hp a d v) := by
          have h1 : 0 ≤ FinVec.norm (evalNet v) := NormedSpace.norm_nonneg (evalNet v)
          have h2 : 0 ≤ R.inv (1 + 1) * Lpu.norm (Lpu.ofBlock p hp a d v) :=
            R.mul_nonneg (R.le_of_lt (R.half_pos R.zero_lt_one |> fun h => by rwa [R.one_mul] at h)) (Lpu.norm_nonneg _)
          have := R.add_le_add h1 h2; rwa [R.add_zero] at this
        exact R.le_trans htr hnn
    -- From N ≤ E + (1/2) N, deduce N ≤ 2 * E!
    have h2pos : (0 : R) < 1 + 1 := by
      have := R.add_lt_add R.zero_lt_one R.zero_lt_one; rwa [R.add_zero] at this
    have h2ne : (1 : R) + 1 ≠ 0 := fun h => R.lt_irrefl 0 (h ▸ h2pos)
    have hmul := R.mul_le_mul_of_nonneg_left (R.le_of_lt h2pos) hweak_le
    rw [R.left_distrib, ← R.mul_assoc, R.mul_inv_cancel h2ne, R.one_mul] at hmul
    have hsub := R.add_le_add_left (-Lpu.norm (Lpu.ofBlock p hp a d v)) hmul
    have hl : -Lpu.norm (Lpu.ofBlock p hp a d v) + (1 + 1) * Lpu.norm (Lpu.ofBlock p hp a d v) =
              Lpu.norm (Lpu.ofBlock p hp a d v) := by
      rw [R.right_distrib, R.one_mul, ← R.add_assoc, R.neg_add, R.zero_add]
    have hr : -Lpu.norm (Lpu.ofBlock p hp a d v) + ((1 + 1) * FinVec.norm (evalNet v) + Lpu.norm (Lpu.ofBlock p hp a d v)) =
              (1 + 1) * FinVec.norm (evalNet v) := by
      rw [R.add_comm ((1 + 1) * FinVec.norm (evalNet v)), ← R.add_assoc, R.neg_add, R.zero_add]
    rwa [hl, hr] at hsub
  -- Apply Hahn-Banach on FinVec K X to the subspace im(evalNet)!
  let W : Subspace (FinVec K X) := {
    mem := fun y => ∃ v : Nat → X, y = evalNet v
    zero_mem := ⟨fun _ => VecSpace.zero, by
      funext ⟨k, _⟩; dsimp only [evalNet]
      show VecSpace.zero = vecFinSum d (fun i => VecSpace.smul (net k i) VecSpace.zero)
      rw [Lpu.vecFinSum_congr d (v := fun _ => VecSpace.zero) (fun i _ => vsmul_zero (net k i)), Lpu.vecFinSum_const_zero]⟩
    add_mem := by
      rintro y1 y2 ⟨v1, rfl⟩ ⟨v2, rfl⟩
      refine ⟨fun i => VecSpace.add (v1 i) (v2 i), ?_⟩
      funext ⟨k, _⟩; dsimp only [evalNet]
      show VecSpace.add (vecFinSum d _) (vecFinSum d _) = vecFinSum d _
      rw [← Lpu.vecFinSum_add]
      exact Lpu.vecFinSum_congr d fun i _ => (VecSpace.smul_add (net k i) (v1 i) (v2 i)).symm
    smul_mem := by
      rintro c y ⟨v, rfl⟩
      refine ⟨fun i => VecSpace.smul c (v i), ?_⟩
      funext ⟨k, _⟩; dsimp only [evalNet]
      show VecSpace.smul c (vecFinSum d _) = vecFinSum d _
      rw [← Lpu.vecFinSum_smul]
      exact Lpu.vecFinSum_congr d fun i _ => by rw [← VecSpace.mul_smul, ← VecSpace.mul_smul, R.mul_comm]
  }
  have hwd : ∀ v1 v2 : Nat → X, evalNet v1 = evalNet v2 →
      φ.toFun (Lpu.ofBlock p hp a d v1) = φ.toFun (Lpu.ofBlock p hp a d v2) := by
    intro v1 v2 heq
    have hdiff : evalNet (fun i => vsub (v1 i) (v2 i)) = VecSpace.zero := by
      funext ⟨k, hk⟩
      have h1 : evalNet (fun i => vsub (v1 i) (v2 i)) ⟨k, hk⟩ =
                vsub (evalNet v1 ⟨k, hk⟩) (evalNet v2 ⟨k, hk⟩) := by
        dsimp only [evalNet]
        rw [← Lpu.vecFinSum_sub]
        exact Lpu.vecFinSum_congr d fun i _ => by
          unfold vsub
          rw [VecSpace.smul_add, vneg_eq_neg_one_smul (v2 i), ← VecSpace.mul_smul,
              vneg_eq_neg_one_smul (VecSpace.smul (net k i) (v2 i)), ← VecSpace.mul_smul, R.mul_comm]
      rw [h1, heq]; exact VecSpace.add_neg _
    have hnorm0 : Lpu.norm (Lpu.ofBlock p hp a d (fun i => vsub (v1 i) (v2 i))) ≤ 0 := by
      have h1 := hkey (fun i => vsub (v1 i) (v2 i))
      rw [hdiff] at h1
      have h0 : FinVec.norm (VecSpace.zero : FinVec K X) = 0 := @norm_zero (FinVec K X) _
      rwa [h0, R.mul_zero] at h1
    have hob0 : Lpu.ofBlock p hp a d (fun i => vsub (v1 i) (v2 i)) = VecSpace.zero :=
      (NormedSpace.norm_eq_zero _).mp (R.le_antisymm hnorm0 (Lpu.norm_nonneg _))
    have hsub_eq : vsub (Lpu.ofBlock p hp a d v1) (Lpu.ofBlock p hp a d v2) =
                   Lpu.ofBlock p hp a d (fun i => vsub (v1 i) (v2 i)) := by
      apply Lpu.ext; intro i
      show VecSpace.add (if a ≤ i ∧ i < a + d then v1 (i - a) else VecSpace.zero)
            (VecSpace.smul (-1) (if a ≤ i ∧ i < a + d then v2 (i - a) else VecSpace.zero)) =
           if a ≤ i ∧ i < a + d then vsub (v1 (i - a)) (v2 (i - a)) else VecSpace.zero
      by_cases hi : a ≤ i ∧ i < a + d
      · rw [ite_eq_left hi, ite_eq_left hi, ite_eq_left hi, ← vneg_eq_neg_one_smul]; rfl
      · rw [ite_eq_right hi, ite_eq_right hi, ite_eq_right hi, vsmul_zero, VecSpace.add_zero]
    have hφ0 : φ.toFun (Lpu.ofBlock p hp a d v1) - φ.toFun (Lpu.ofBlock p hp a d v2) = 0 := by
      show vsub (φ.toFun (Lpu.ofBlock p hp a d v1)) (φ.toFun (Lpu.ofBlock p hp a d v2)) = 0
      rw [← BoundedLinearMap.map_sub, hsub_eq, hob0, BoundedLinearMap.dual_map_zero]
    calc φ.toFun (Lpu.ofBlock p hp a d v1)
        = (φ.toFun (Lpu.ofBlock p hp a d v1) - φ.toFun (Lpu.ofBlock p hp a d v2)) + φ.toFun (Lpu.ofBlock p hp a d v2) := by
          rw [R.sub_eq_add_neg, R.add_assoc, R.neg_add, R.add_zero]
      _ = φ.toFun (Lpu.ofBlock p hp a d v2) := by rw [hφ0, R.zero_add]
  let fW : FinVec K X → R := fun y =>
    @dite _ (W.mem y) (Classical.propDecidable _)
      (fun hy => φ.toFun (Lpu.ofBlock p hp a d (Classical.choose hy)))
      (fun _ => 0)
  have hfW_eq : ∀ v : Nat → X, fW (evalNet v) = φ.toFun (Lpu.ofBlock p hp a d v) := fun v => by
    have hm : W.mem (evalNet v) := ⟨v, rfl⟩
    unfold fW; rw [dite_eq_left hm]
    exact hwd (Classical.choose hm) v (Classical.choose_spec hm).symm
  have h2C_nn : 0 ≤ (1 + 1) * C := by
    have h2 : (0 : R) < 1 + 1 := by have := R.add_lt_add R.zero_lt_one R.zero_lt_one; rwa [R.add_zero] at this
    exact R.mul_nonneg (R.le_of_lt h2) hC
  -- Notice Lpu.block a d (Lpu.ofBlock p hp a d v) = Lpu.ofBlock p hp a d v!
  have hblock_ofBlock : ∀ v : Nat → X, Lpu.block a d (Lpu.ofBlock p hp a d v) = Lpu.ofBlock p hp a d v := fun v => by
    apply Lpu.ext; intro i; rw [Lpu.block_val]
    show (if a ≤ i ∧ i < a + d then (if a ≤ i ∧ i < a + d then v (i - a) else VecSpace.zero) else VecSpace.zero) =
         (if a ≤ i ∧ i < a + d then v (i - a) else VecSpace.zero)
    by_cases hi : a ≤ i ∧ i < a + d
    · rw [ite_eq_left hi, ite_eq_left hi]
    · rw [ite_eq_right hi, ite_eq_right hi]
  have hHB := hahn_banach_normed W fW ((1 + 1) * C) h2C_nn
    (by
      rintro y1 y2 ⟨v1, rfl⟩ ⟨v2, rfl⟩
      have hadd_eval : VecSpace.add (evalNet v1) (evalNet v2) = evalNet (fun i => VecSpace.add (v1 i) (v2 i)) := by
        funext ⟨k, _⟩; dsimp only [evalNet]
        show VecSpace.add (vecFinSum d _) (vecFinSum d _) = vecFinSum d _
        rw [← Lpu.vecFinSum_add]
        exact Lpu.vecFinSum_congr d fun i _ => (VecSpace.smul_add (net k i) (v1 i) (v2 i)).symm
      have hadd_ob : Lpu.ofBlock p hp a d (fun i => VecSpace.add (v1 i) (v2 i)) =
                     VecSpace.add (Lpu.ofBlock p hp a d v1) (Lpu.ofBlock p hp a d v2) := by
        apply Lpu.ext; intro i
        show (if a ≤ i ∧ i < a + d then VecSpace.add (v1 (i - a)) (v2 (i - a)) else VecSpace.zero) =
             VecSpace.add (if a ≤ i ∧ i < a + d then v1 (i - a) else VecSpace.zero)
                          (if a ≤ i ∧ i < a + d then v2 (i - a) else VecSpace.zero)
        by_cases hi : a ≤ i ∧ i < a + d
        · rw [ite_eq_left hi, ite_eq_left hi, ite_eq_left hi]
        · rw [ite_eq_right hi, ite_eq_right hi, ite_eq_right hi, VecSpace.add_zero]
      rw [hadd_eval, hfW_eq, hfW_eq, hfW_eq, hadd_ob, BoundedLinearMap.dual_map_add])
    (by
      rintro c y ⟨v, rfl⟩
      have hsm_eval : VecSpace.smul c (evalNet v) = evalNet (fun i => VecSpace.smul c (v i)) := by
        funext ⟨k, _⟩; dsimp only [evalNet]
        show VecSpace.smul c (vecFinSum d _) = vecFinSum d _
        rw [← Lpu.vecFinSum_smul]
        exact Lpu.vecFinSum_congr d fun i _ => by rw [← VecSpace.mul_smul, ← VecSpace.mul_smul, R.mul_comm]
      have hsm_ob : Lpu.ofBlock p hp a d (fun i => VecSpace.smul c (v i)) =
                    VecSpace.smul c (Lpu.ofBlock p hp a d v) := by
        apply Lpu.ext; intro i
        show (if a ≤ i ∧ i < a + d then VecSpace.smul c (v (i - a)) else VecSpace.zero) =
             VecSpace.smul c (if a ≤ i ∧ i < a + d then v (i - a) else VecSpace.zero)
        by_cases hi : a ≤ i ∧ i < a + d
        · rw [ite_eq_left hi, ite_eq_left hi]
        · rw [ite_eq_right hi, ite_eq_right hi, vsmul_zero]
      rw [hsm_eval, hfW_eq, hfW_eq, hsm_ob, BoundedLinearMap.dual_map_smul])
    (by
      rintro y ⟨v, rfl⟩
      rw [hfW_eq]
      have h1 := hbd (Lpu.ofBlock p hp a d v)
      rw [hblock_ofBlock v] at h1
      have h2 := R.mul_le_mul_of_nonneg_left hC (hkey v)
      rw [R.mul_left_comm C (1 + 1), ← R.mul_assoc] at h2
      exact R.le_trans h1 h2)
  rcases hHB with ⟨H, hHnorm, hHext⟩
  rcases FinVec.dual_lInf_sum H with ⟨h, hh_sum, hh_rep⟩
  let z : Nat → Nat → R := fun k n => if a ≤ n ∧ n < a + d then net k (n - a) else 0
  refine ⟨K, z, h, fun k hk => ⟨?_, fun n hn => ite_eq_right hn⟩, R.le_trans hh_sum hHnorm, fun u => ?_⟩
  · -- InLpBall (pConj p) (z k)
    intro n
    have hstep : R.finSum n (fun j => R.rpow (R.abs (z k j)) (pConj p)) ≤
                 R.finSum (a + d) (fun j => R.rpow (R.abs (z k j)) (pConj p)) := by
      by_cases hna : n ≤ a + d
      · have hd : a + d = n + (a + d - n) := by omega
        rw [hd, finSum_split n (a + d - n)]
        have hnn := R.finSum_nonneg (a + d - n) (f := fun i => R.rpow (R.abs (z k (n + i))) (pConj p))
          (fun _ _ => R.rpow_nonneg hqpos)
        have h1 := R.add_le_add_left (R.finSum n (fun j => R.rpow (R.abs (z k j)) (pConj p))) hnn; rwa [R.add_zero] at h1
      · have hd : n = (a + d) + (n - (a + d)) := by omega
        rw [hd, finSum_split (a + d) (n - (a + d))]
        have h0 : R.finSum (n - (a + d)) (fun i => R.rpow (R.abs (z k (a + d + i))) (pConj p)) = 0 := by
          rw [R.finSum_congr _ (g := fun _ => 0) (fun i _ => by
            dsimp only [z]; rw [ite_eq_right (by omega : ¬ (a ≤ a + d + i ∧ a + d + i < a + d)), R.abs_zero, R.rpow_zero_base]),
            R.finSum_const_zero]
        rw [h0, R.add_zero]; exact R.le_refl _
    have hsplit : R.finSum (a + d) (fun j => R.rpow (R.abs (z k j)) (pConj p)) =
                  R.finSum d (fun i => R.rpow (R.abs (net k i)) (pConj p)) := by
      rw [finSum_split a d]
      have hhead : R.finSum a (fun j => R.rpow (R.abs (z k j)) (pConj p)) = 0 := by
        rw [R.finSum_congr a (g := fun _ => 0) (fun j hj => by
          dsimp only [z]; rw [ite_eq_right (by omega : ¬ (a ≤ j ∧ j < a + d)), R.abs_zero, R.rpow_zero_base]),
          R.finSum_const_zero]
      rw [hhead, R.zero_add]
      exact R.finSum_congr d fun i hi => by
        dsimp only [z]; rw [ite_eq_left (And.intro (by omega : a ≤ a + i) (by omega : a + i < a + d))]
        have hsub : a + i - a = i := by omega
        rw [hsub]
    rw [hsplit] at hstep
    exact R.le_trans hstep (hnet_ball k hk)
  · -- Representation of φ(block a d u)
    let v : Nat → X := fun i => u.val (a + i)
    have hblk : Lpu.block a d u = Lpu.ofBlock p hp a d v := by
      apply Lpu.ext; intro i; rw [Lpu.block_val]
      show (if a ≤ i ∧ i < a + d then u.val i else VecSpace.zero) =
           (if a ≤ i ∧ i < a + d then u.val (a + (i - a)) else VecSpace.zero)
      by_cases hi : a ≤ i ∧ i < a + d
      · rw [ite_eq_left hi, ite_eq_left hi]; congr 1; omega
      · rw [ite_eq_right hi, ite_eq_right hi]
    rw [hblk, ← hfW_eq v, ← hHext (evalNet v) ⟨v, rfl⟩, hh_rep (evalNet v)]
    exact R.finSum_congr K fun k hk => by
      rw [dite_eq_left hk]
      dsimp only [evalNet]
      rw [BoundedLinearMap.map_vecFinSum]
      have hsum_eq : ∀ t, t ≤ d →
          vecFinSum t (fun i => (h k).toFun (VecSpace.smul (net k i) (v i))) =
          R.finSum t (fun i => z k (a + i) * (h k).toFun (u.val (a + i))) := by
        intro t ht; induction t with
        | zero => rfl
        | succ j ih =>
          show vecFinSum j _ + (h k).toFun (VecSpace.smul (net k j) (u.val (a + j))) =
               R.finSum j _ + z k (a + j) * (h k).toFun (u.val (a + j))
          rw [ih (by omega), BoundedLinearMap.dual_map_smul]
          dsimp only [z]
          rw [ite_eq_left (And.intro (by omega : a ≤ a + j) (by omega : a + j < a + d))]
          have hsub : a + j - a = j := by omega
          rw [hsub]
      exact hsum_eq d (Nat.le_refl d)

-- ============================================================================
-- SECTION 5C PART 3: CANTOR PAIRING, DUAL REPRESENTATION OF ℓ_p^u(X), AND
--                    THEOREM 2 (CHOI-KIM LIFTING: X* has p-AP ⇒ X has p-AP)
-- ============================================================================

def tri (s : Nat) : Nat := s * (s + 1) / 2

theorem tri_zero : tri 0 = 0 := rfl

theorem tri_succ (s : Nat) : tri (s + 1) = tri s + (s + 1) := by
  unfold tri
  have h1 : (s + 1) * (s + 2) = s * (s + 1) + 2 * (s + 1) := by
    rw [Nat.mul_add, Nat.mul_comm (s + 1) s, Nat.mul_comm (s + 1) 2]
  rw [h1, Nat.add_mul_div_left _ _ (by omega : 0 < 2)]

theorem tri_mono {a b : Nat} (h : a ≤ b) : tri a ≤ tri b := by
  have hd : b = a + (b - a) := by omega
  rw [hd]; generalize b - a = r
  induction r with
  | zero => exact Nat.le_refl _
  | succ j ih => rw [Nat.add_succ, tri_succ]; exact Nat.le_trans ih (Nat.le_add_right _ _)

def findDiag (n : Nat) : Nat :=
  let rec go (s fuel : Nat) : Nat :=
    match fuel with
    | 0 => s
    | f + 1 => if n < tri (s + 1) then s else go (s + 1) f
  go 0 (n + 1)

theorem findDiag_spec (n : Nat) : tri (findDiag n) ≤ n ∧ n < tri (findDiag n + 1) := by
  have hgo : ∀ (fuel s : Nat), tri s ≤ n → n < tri (s + fuel) →
      tri (findDiag.go n s fuel) ≤ n ∧ n < tri (findDiag.go n s fuel + 1) := by
    intro fuel; induction fuel with
    | zero => intro s h1 h2; rw [Nat.add_zero] at h2; omega
    | succ f ih =>
      intro s h1 h2
      unfold findDiag.go
      by_cases hlt : n < tri (s + 1)
      · rw [ite_eq_left hlt]; exact ⟨h1, hlt⟩
      · rw [ite_eq_right hlt]
        have hge : tri (s + 1) ≤ n := by omega
        have hadd : s + 1 + f = s + (f + 1) := by omega
        exact ih (s + 1) hge (hadd ▸ h2)
  have hle_tri : ∀ m, m ≤ tri m := fun m => by
    induction m with
    | zero => exact Nat.le_refl 0
    | succ j ih => rw [tri_succ]; omega
  have h0n : 0 + (n + 1) = n + 1 := Nat.zero_add (n + 1)
  exact hgo (n + 1) 0 (Nat.zero_le n) (h0n.symm ▸ Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (hle_tri (n + 1)))

def cantorBij : NatPairBijection where
  ofPair km := tri (km.1 + km.2) + km.1
  toPair n :=
    let s := findDiag n
    (n - tri s, s - (n - tri s))
  left_inv n := by
    dsimp only
    have hsp := findDiag_spec n
    have hlt : n - tri (findDiag n) ≤ findDiag n := by
      have := hsp.2; rw [tri_succ] at this; omega
    have hadd : (n - tri (findDiag n)) + (findDiag n - (n - tri (findDiag n))) = findDiag n := by omega
    rw [hadd]; omega
  right_inv km := by
    dsimp only
    rcases km with ⟨k, m⟩
    let s := k + m
    let n := tri s + k
    have hsp := findDiag_spec n
    have h1 : tri s ≤ n := Nat.le_add_right _ _
    have h2 : n < tri (s + 1) := by rw [tri_succ]; omega
    have hs_eq : findDiag n = s := by
      by_cases hlt : findDiag n < s
      · have := tri_mono (by omega : findDiag n + 1 ≤ s); omega
      · by_cases hgt : s < findDiag n
        · have := tri_mono (by omega : s + 1 ≤ findDiag n); omega
        · omega
    rw [hs_eq]
    have hsub1 : n - tri s = k := by show tri s + k - tri s = k; omega
    have hsub2 : s - k = m := by show k + m - k = m; omega
    rw [hsub1, hsub2]

-- Helper: finite sum of (z_k, h_k*) over a block!
theorem lpu_dual_rep {X : Type} [NormedSpace X] {p : R} {hp : 1 < p}
    (φ : BoundedLinearMap.Dual (Lpu X p hp)) (hφ : BoundedLinearMap.opNorm φ ≤ 1) :
    ∃ (z : Nat → Nat → R) (B : Nat → Nat) (xs : Nat → BoundedLinearMap.Dual X)
      (hxs_bdd : R.BoundedNonneg (fun j => BoundedLinearMap.opNorm (xs j))),
      (∀ j, InLpBall (pConj p) (z j) ∧ ∀ n, B j ≤ n → z j n = 0) ∧
      R.tsumNonneg (fun j => BoundedLinearMap.opNorm (xs j)) hxs_bdd ≤ (1 + 1) * (1 + 1 + 1) ∧
      ∀ u : Lpu X p hp,
        HasSum (fun j => R.finSum (B j) (fun n => z j n * (xs j).toFun (u.val n))) (φ.toFun u) := by
  have hppos := p_pos hp
  have hqpos := pConj_pos hp
  have hpq := inv_p_add_inv_pConj hp
  -- Step 1: Choose strictly increasing block endpoints 0 = N_0 < N_1 < N_2 < ...
  -- such that for m ≥ 1, ∀ u, |φ(tail (N m) u)| ≤ powHalf (m + 1) * norm u!
  have hN_ex : ∀ m : Nat, ∃ N : Nat, ∀ u : Lpu X p hp,
      R.abs (φ.toFun (Lpu.tail N u)) ≤ powHalf (m + 1) * Lpu.norm u :=
    fun m => Lpu.tail_norm_zero φ (powHalf (m + 1)) (powHalf_pos (m + 1))
  let seqN : Nat → Nat := Nat.rec 0 (fun m prev => Nat.max (prev + 1) (Classical.choose (hN_ex (m + 1))))
  have hN_mono : ∀ m, seqN m < seqN (m + 1) := fun m =>
    Nat.lt_of_lt_of_le (Nat.lt_succ_self (seqN m)) (Nat.le_max_left _ _)
  have hN_tail : ∀ m, 0 < m → ∀ u : Lpu X p hp,
      R.abs (φ.toFun (Lpu.tail (seqN m) u)) ≤ powHalf (m + 1) * Lpu.norm u := by
    intro m hm u
    cases m with
    | zero => omega
    | succ j =>
      let M0 := Classical.choose (hN_ex (j + 1))
      have hM0_le : M0 ≤ seqN (j + 1) := Nat.le_max_right _ _
      -- tail (seqN (j+1)) u = tail M0 (tail (seqN (j+1)) u)!
      have htid : Lpu.tail (seqN (j + 1)) u = Lpu.tail M0 (Lpu.tail (seqN (j + 1)) u) := by
        apply Lpu.ext; intro i; show tailSeq (seqN (j + 1)) u.val i = tailSeq M0 (tailSeq (seqN (j + 1)) u.val) i
        dsimp only [tailSeq]
        by_cases hi : seqN (j + 1) ≤ i
        · rw [ite_eq_left hi, ite_eq_left (Nat.le_trans hM0_le hi)]
        · rw [ite_eq_right hi]
          by_cases hM : M0 ≤ i
          · rw [ite_eq_left hM]
          · rw [ite_eq_right hM]
      have h1 := Classical.choose_spec (hN_ex (j + 1)) (Lpu.tail (seqN (j + 1)) u)
      rw [← htid] at h1
      have htnorm : Lpu.norm (Lpu.tail (seqN (j + 1)) u) ≤ Lpu.norm u := by
        apply weakLpNorm_le hp _
        intro n f hf
        have hterm : R.finSum n (fun i => R.rpow (R.abs (f.toFun (tailSeq (seqN (j + 1)) u.val i))) p) ≤
                     R.finSum n (fun i => R.rpow (R.abs (f.toFun (u.val i))) p) :=
          R.finSum_le_finSum n fun i _ => by
            dsimp only [tailSeq]
            by_cases hi : seqN (j + 1) ≤ i
            · rw [ite_eq_left hi]; exact R.le_refl _
            · rw [ite_eq_right hi, BoundedLinearMap.dual_map_zero, R.abs_zero, R.rpow_zero_base]
              exact R.rpow_nonneg hppos
        exact R.le_trans (R.rpow_le_rpow_base (R.finSum_nonneg n fun _ _ => R.rpow_nonneg hppos) hterm (R.inv_pos hppos))
                         (le_weakLpNorm hp _ n f hf)
      exact R.le_trans h1 (R.mul_le_mul_of_nonneg_left (R.le_of_lt (powHalf_pos (j + 2))) htnorm)
  -- Block bound C m := if m = 0 then 1 else powHalf m (note powHalf (m+1) ≤ powHalf m, and block = tail (seqN m) (block))!
  let Cblk : Nat → R := fun m => if m = 0 then 1 else powHalf (m + 1)
  have hCblk_nn : ∀ m, 0 ≤ Cblk m := fun m => by
    dsimp only [Cblk]; by_cases hm : m = 0
    · rw [ite_eq_left hm]; exact R.le_of_lt R.zero_lt_one
    · rw [ite_eq_right hm]; exact R.le_of_lt (powHalf_pos (m + 1))
  have hblk_bd : ∀ m (u : Lpu X p hp),
      R.abs (φ.toFun (Lpu.block (seqN m) (seqN (m + 1) - seqN m) u)) ≤
        Cblk m * Lpu.norm (Lpu.block (seqN m) (seqN (m + 1) - seqN m) u) := by
    intro m u
    dsimp only [Cblk]
    by_cases hm : m = 0
    · rw [ite_eq_left hm]
      exact R.le_trans (BoundedLinearMap.le_opNorm φ _)
        (R.mul_le_mul_of_nonneg_right (Lpu.norm_nonneg _) hφ)
    · rw [ite_eq_right hm]
      have htid : Lpu.block (seqN m) (seqN (m + 1) - seqN m) u =
                  Lpu.tail (seqN m) (Lpu.block (seqN m) (seqN (m + 1) - seqN m) u) := by
        apply Lpu.ext; intro i
        show (Lpu.block (seqN m) (seqN (m + 1) - seqN m) u).val i =
             tailSeq (seqN m) (Lpu.block (seqN m) (seqN (m + 1) - seqN m) u).val i
        dsimp only [tailSeq]
        rcases Nat.lt_or_ge i (seqN m) with h1 | h1
        · have hnot : ¬ seqN m ≤ i := by omega
          rw [ite_eq_right hnot, Lpu.block_val]
          exact ite_eq_right (fun h => hnot h.1)
        · rw [ite_eq_left h1]
      have h1 := hN_tail m (by omega) (Lpu.block (seqN m) (seqN (m + 1) - seqN m) u)
      rwa [← htid] at h1
  -- Step 2: Apply fin_block_nuclear to each block m!
  have hfn : ∀ m : Nat, ∃ (K : Nat) (z : Nat → Nat → R) (h : Nat → BoundedLinearMap.Dual X),
      (∀ k, k < K → InLpBall (pConj p) (z k) ∧ ∀ n, ¬ (seqN m ≤ n ∧ n < seqN (m + 1)) → z k n = 0) ∧
      R.finSum K (fun k => BoundedLinearMap.opNorm (h k)) ≤ (1 + 1) * Cblk m ∧
      ∀ u : Lpu X p hp,
        φ.toFun (Lpu.block (seqN m) (seqN (m + 1) - seqN m) u) =
          R.finSum K (fun k => R.finSum (seqN (m + 1) - seqN m)
            (fun i => z k (seqN m + i) * (h k).toFun (u.val (seqN m + i)))) := by
    intro m
    have hadd : seqN m + (seqN (m + 1) - seqN m) = seqN (m + 1) := by have := hN_mono m; omega
    rcases fin_block_nuclear φ (seqN m) (seqN (m + 1) - seqN m) (Cblk m) (hCblk_nn m) (hblk_bd m) with
      ⟨K, z, h, hz, hh, hrep⟩
    refine ⟨K, z, h, fun k hk => ⟨(hz k hk).1, fun n hn => (hz k hk).2 n (hadd.symm ▸ hn)⟩, hh, hrep⟩
  let Kblk : Nat → Nat := fun m => Classical.choose (hfn m)
  let zblk : Nat → Nat → Nat → R := fun m => Classical.choose (Classical.choose_spec (hfn m))
  let hblk : Nat → Nat → BoundedLinearMap.Dual X := fun m => Classical.choose (Classical.choose_spec (Classical.choose_spec (hfn m)))
  have hblk_spec : ∀ m,
      (∀ k, k < Kblk m → InLpBall (pConj p) (zblk m k) ∧ ∀ n, ¬ (seqN m ≤ n ∧ n < seqN (m + 1)) → zblk m k n = 0) ∧
      R.finSum (Kblk m) (fun k => BoundedLinearMap.opNorm (hblk m k)) ≤ (1 + 1) * Cblk m ∧
      ∀ u : Lpu X p hp,
        φ.toFun (Lpu.block (seqN m) (seqN (m + 1) - seqN m) u) =
          R.finSum (Kblk m) (fun k => R.finSum (seqN (m + 1) - seqN m)
            (fun i => zblk m k (seqN m + i) * (hblk m k).toFun (u.val (seqN m + i)))) :=
    fun m => Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hfn m)))
  -- Step 3: Pack (m, k) via cantorBij into a single index j : Nat!
  let z : Nat → Nat → R := fun j =>
    let km := cantorBij.toPair j
    if km.2 < Kblk km.1 then zblk km.1 km.2 else fun _ => 0
  let B : Nat → Nat := fun j => seqN ((cantorBij.toPair j).1 + 1)
  let xs : Nat → BoundedLinearMap.Dual X := fun j =>
    let km := cantorBij.toPair j
    if km.2 < Kblk km.1 then hblk km.1 km.2 else BoundedLinearMap.blmZero
  -- Bound ∑_{m < M} Cblk m ≤ 1 + 1 + 1 = 3!
  have hCsum : ∀ M : Nat, R.finSum M Cblk ≤ 1 + 1 + 1 := by
    intro M
    cases M with
    | zero =>
      rw [R.finSum_zero]
      have h2 : (0 : R) < 1 + 1 := by have := R.add_lt_add R.zero_lt_one R.zero_lt_one; rwa [R.add_zero] at this
      have h3 : (0 : R) < 1 + 1 + 1 := by have := R.add_lt_add h2 R.zero_lt_one; rwa [R.add_zero] at this
      exact R.le_of_lt h3
    | succ r =>
      -- finSum (r+1) Cblk = 1 + finSum r (fun i => powHalf (i + 2)) ≤ 1 + finSum (r + 2) powHalf ≤ 1 + (1 + 1) = 1 + 1 + 1!
      have hle : R.finSum (r + 1) Cblk ≤ 1 + R.finSum (r + 2) powHalf := by
        rw [Nat.add_comm r 1, finSum_split 1 r]
        have h0 : R.finSum 1 Cblk = 1 := by
          rw [R.finSum, R.finSum_zero, R.zero_add]; dsimp only [Cblk]; exact ite_eq_left rfl
        rw [h0]
        apply R.add_le_add_left 1
        have hshift : R.finSum (r + 2) powHalf = R.finSum 2 powHalf + R.finSum r (fun i => powHalf (2 + i)) := by
          have := finSum_split 2 r powHalf; rwa [Nat.add_comm 2 r] at this
        rw [hshift]
        have hnn : 0 ≤ R.finSum 2 powHalf := R.finSum_nonneg 2 fun i _ => R.le_of_lt (powHalf_pos i)
        have hcongr : R.finSum r (fun i => Cblk (1 + i)) = R.finSum r (fun i => powHalf (2 + i)) :=
          R.finSum_congr r fun i _ => by
            dsimp only [Cblk]; rw [ite_eq_right (by omega : ¬ 1 + i = 0)]
            exact congrArg powHalf (by omega)
        rw [hcongr]
        have h1 := R.add_le_add_left (R.finSum r (fun i => powHalf (2 + i))) hnn
        rw [R.add_zero, R.add_comm] at h1; exact h1
      exact R.le_trans hle (by
        have := R.add_le_add_left (1 : R) (finSum_powHalf_le (r + 2))
        rwa [← R.add_assoc] at this)
  -- Bound ∑_{j < n} opNorm (xs j) ≤ (1 + 1) * (1 + 1 + 1)!
  have hxs_le_fin : ∀ n : Nat, R.finSum n (fun j => BoundedLinearMap.opNorm (xs j)) ≤ (1 + 1) * (1 + 1 + 1) := by
    intro n
    -- Find M such that ∀ j < n, (cantorBij.toPair j).1 < M!
    have hexM : ∃ M : Nat, ∀ j, j < n → (cantorBij.toPair j).1 < M := by
      induction n with
      | zero => exact ⟨0, fun _ h => by omega⟩
      | succ t ih =>
        rcases ih with ⟨M, hM⟩
        exact ⟨Nat.max M ((cantorBij.toPair t).1 + 1), fun j hj => by
          by_cases hjt : j < t
          · exact Nat.lt_of_lt_of_le (hM j hjt) (Nat.le_max_left _ _)
          · have heq : j = t := by omega
            rw [heq]; exact Nat.lt_of_lt_of_le (by omega) (Nat.le_max_right _ _)⟩
    rcases hexM with ⟨M, hM⟩
    -- Prove by induction on t ≤ M: ∑_{j < n, (toPair j).1 < t} opNorm (xs j) ≤ ∑_{m < t} (1+1)*Cblk m!
    have hind : ∀ t : Nat,
        R.finSum n (fun j => if (cantorBij.toPair j).1 < t then BoundedLinearMap.opNorm (xs j) else 0) ≤
        R.finSum t (fun m => (1 + 1) * Cblk m) := by
      intro t; induction t with
      | zero =>
        rw [R.finSum_zero, R.finSum_congr n (g := fun _ => 0) (fun j _ => by rw [ite_eq_right (by omega : ¬ (cantorBij.toPair j).1 < 0)]),
            R.finSum_const_zero]; exact R.le_refl 0
      | succ m ih =>
        rw [R.finSum]
        have hsplit : R.finSum n (fun j => if (cantorBij.toPair j).1 < m + 1 then BoundedLinearMap.opNorm (xs j) else 0) =
            R.finSum n (fun j => if (cantorBij.toPair j).1 < m then BoundedLinearMap.opNorm (xs j) else 0) +
            R.finSum n (fun j => if (cantorBij.toPair j).1 = m then BoundedLinearMap.opNorm (xs j) else 0) := by
          rw [← R.finSum_add]
          exact R.finSum_congr n fun j _ => by
            by_cases h1 : (cantorBij.toPair j).1 < m
            · rw [ite_eq_left (by omega : (cantorBij.toPair j).1 < m + 1), ite_eq_left h1,
                  ite_eq_right (by omega : ¬ (cantorBij.toPair j).1 = m), R.add_zero]
            · by_cases h2 : (cantorBij.toPair j).1 = m
              · rw [ite_eq_left (by omega : (cantorBij.toPair j).1 < m + 1), ite_eq_right h1, ite_eq_left h2, R.zero_add]
              · rw [ite_eq_right (by omega : ¬ (cantorBij.toPair j).1 < m + 1), ite_eq_right h1, ite_eq_right h2, R.add_zero]
        rw [hsplit]
        -- Bound the m-th slice by ∑_{k < Kblk m} opNorm (hblk m k) ≤ (1 + 1) * Cblk m!
        have hslice : R.finSum n (fun j => if (cantorBij.toPair j).1 = m then BoundedLinearMap.opNorm (xs j) else 0) ≤
                      R.finSum (Kblk m) (fun k => BoundedLinearMap.opNorm (hblk m k)) := by
          have hindK : ∀ s, s ≤ Kblk m →
              R.finSum n (fun j => if (cantorBij.toPair j).1 = m ∧ (cantorBij.toPair j).2 < s then BoundedLinearMap.opNorm (xs j) else 0) ≤
              R.finSum s (fun k => BoundedLinearMap.opNorm (hblk m k)) := by
            intro s hs; induction s with
            | zero =>
              rw [R.finSum_zero, R.finSum_congr n (g := fun _ => 0) (fun j _ => by rw [ite_eq_right (fun h => by omega)]),
                  R.finSum_const_zero]; exact R.le_refl 0
            | succ k ihk =>
              let idx := cantorBij.ofPair (m, k)
              have hsp : R.finSum n (fun j => if (cantorBij.toPair j).1 = m ∧ (cantorBij.toPair j).2 < k + 1 then BoundedLinearMap.opNorm (xs j) else 0) =
                  R.finSum n (fun j => if (cantorBij.toPair j).1 = m ∧ (cantorBij.toPair j).2 < k then BoundedLinearMap.opNorm (xs j) else 0) +
                  R.finSum n (fun j => if j = idx then BoundedLinearMap.opNorm (hblk m k) else 0) := by
                rw [← R.finSum_add]
                exact R.finSum_congr n fun j _ => by
                  by_cases hj : j = idx
                  · subst hj
                    have hp0 : cantorBij.toPair idx = (m, k) := cantorBij.right_inv (m, k)
                    rw [ite_eq_left (by rw [hp0]; exact ⟨rfl, by omega⟩),
                        ite_eq_right (by rw [hp0]; intro h; omega), ite_eq_left rfl, R.zero_add]
                    dsimp only [xs]; rw [hp0, ite_eq_left (by omega : k < Kblk m)]
                  · have hne : ¬ ((cantorBij.toPair j).1 = m ∧ (cantorBij.toPair j).2 = k) := fun h => by
                      apply hj
                      have hp : cantorBij.toPair j = (m, k) := Prod.ext h.1 h.2
                      calc j = cantorBij.ofPair (cantorBij.toPair j) := (cantorBij.left_inv j).symm
                        _ = cantorBij.ofPair (m, k) := congrArg cantorBij.ofPair hp
                    rw [ite_eq_right hj, R.add_zero]
                    by_cases hlt : (cantorBij.toPair j).1 = m ∧ (cantorBij.toPair j).2 < k
                    · rw [ite_eq_left ⟨hlt.1, by omega⟩, ite_eq_left hlt]
                    · have hnot : ¬ ((cantorBij.toPair j).1 = m ∧ (cantorBij.toPair j).2 < k + 1) := fun h => by
                        by_cases he : (cantorBij.toPair j).2 = k
                        · exact hne ⟨h.1, he⟩
                        · exact hlt ⟨h.1, by omega⟩
                      rw [ite_eq_right hnot, ite_eq_right hlt]
              have hsing : ∀ r (v : R), 0 ≤ v → R.finSum r (fun j => if j = idx then v else 0) ≤ v := by
                intro r v hv; induction r with
                | zero => exact hv
                | succ u ihu =>
                  rw [R.finSum]
                  by_cases hui : u = idx
                  · subst hui
                    have h0 : ∀ w, w ≤ idx → R.finSum w (fun j => if j = idx then v else 0) = 0 := by
                      intro w hw; induction w with
                      | zero => rfl
                      | succ z ihz => rw [R.finSum, ihz (by omega), ite_eq_right (by omega), R.add_zero]
                    rw [h0 idx (Nat.le_refl idx), ite_eq_left rfl, R.zero_add]; exact R.le_refl v
                  · rw [ite_eq_right hui, R.add_zero]; exact ihu
              rw [hsp, R.finSum]
              exact R.add_le_add (ihk (by omega)) (hsing n _ (BoundedLinearMap.opNorm_nonneg _))
          have hcongr : R.finSum n (fun j => if (cantorBij.toPair j).1 = m then BoundedLinearMap.opNorm (xs j) else 0) =
              R.finSum n (fun j => if (cantorBij.toPair j).1 = m ∧ (cantorBij.toPair j).2 < Kblk m then BoundedLinearMap.opNorm (xs j) else 0) :=
            R.finSum_congr n fun j _ => by
              by_cases h1 : (cantorBij.toPair j).1 = m
              · by_cases h2 : (cantorBij.toPair j).2 < Kblk m
                · rw [ite_eq_left h1, ite_eq_left ⟨h1, h2⟩]
                · rw [ite_eq_left h1, ite_eq_right (fun h => h2 h.2)]
                  dsimp only [xs]; rw [h1, ite_eq_right h2]
                  exact (NormedSpace.norm_eq_zero (VecSpace.zero : BoundedLinearMap.Dual X)).mpr rfl
              · rw [ite_eq_right h1, ite_eq_right (fun h => h1 h.1)]
          rw [hcongr]; exact hindK (Kblk m) (Nat.le_refl _)
        exact R.add_le_add ih (R.le_trans hslice (hblk_spec m).2.1)
    have hcongr : R.finSum n (fun j => BoundedLinearMap.opNorm (xs j)) =
                  R.finSum n (fun j => if (cantorBij.toPair j).1 < M then BoundedLinearMap.opNorm (xs j) else 0) :=
      R.finSum_congr n fun j hj => (ite_eq_left (hM j hj)).symm
    rw [hcongr]
    have hle := hind M
    rw [R.finSum_mul_left] at hle
    have h2pos : (0 : R) < 1 + 1 := by have := R.add_lt_add R.zero_lt_one R.zero_lt_one; rwa [R.add_zero] at this
    exact R.le_trans hle (R.mul_le_mul_of_nonneg_left (R.le_of_lt h2pos) (hCsum M))
  have hxs_bdd : R.BoundedNonneg (fun j => BoundedLinearMap.opNorm (xs j)) :=
    ⟨fun _ => BoundedLinearMap.opNorm_nonneg _, (1 + 1) * (1 + 1 + 1), hxs_le_fin⟩
  refine ⟨z, B, xs, hxs_bdd, fun j => ?_, R.tsumNonneg_le hxs_bdd hxs_le_fin, fun u => ?_⟩
  · dsimp only [z, B]
    by_cases hk : (cantorBij.toPair j).2 < Kblk (cantorBij.toPair j).1
    · rw [ite_eq_left hk]
      exact ⟨((hblk_spec _).1 _ hk).1, fun n hn => ((hblk_spec _).1 _ hk).2 n (fun h => by omega)⟩
    · rw [ite_eq_right hk]
      exact ⟨fun n => by rw [R.finSum_congr n (g := fun _ => 0) (fun _ _ => by rw [R.abs_zero, R.rpow_zero_base]), R.finSum_const_zero]; exact R.le_of_lt R.zero_lt_one,
             fun _ _ => rfl⟩
  · -- Show HasSum (fun j => ∑_{n < B j} z j n * (xs j)(u n)) (φ u)!
    -- First, each term has absolute value ≤ opNorm (xs j) * norm u (by Holder!), so the series is absolutely summable!
    let term : Nat → R := fun j => R.finSum (B j) (fun n => z j n * (xs j).toFun (u.val n))
    have hterm_bd : ∀ j, R.abs (term j) ≤ BoundedLinearMap.opNorm (xs j) * Lpu.norm u := fun j => by
      dsimp only [term]
      have h1 := R.abs_finSum (B j) (fun n => z j n * (xs j).toFun (u.val n))
      have hcongr : R.finSum (B j) (fun n => R.abs (z j n * (xs j).toFun (u.val n))) =
                    R.finSum (B j) (fun n => R.abs ((xs j).toFun (u.val n)) * R.abs (z j n)) :=
        R.finSum_congr (B j) fun n _ => by rw [R.abs_mul, R.mul_comm]
      rw [hcongr] at h1
      have hH := R.holder_fin (B j) (fun n => R.abs ((xs j).toFun (u.val n))) (fun n => R.abs (z j n))
        p (pConj p) hppos hqpos hpq (fun _ _ => R.abs_nonneg _) (fun _ _ => R.abs_nonneg _)
      have hz1 : R.rpow (R.finSum (B j) (fun n => R.rpow (R.abs (z j n)) (pConj p))) (R.inv (pConj p)) ≤ 1 := by
        have hball : R.finSum (B j) (fun n => R.rpow (R.abs (z j n)) (pConj p)) ≤ 1 := by
          dsimp only [z]
          by_cases hk : (cantorBij.toPair j).2 < Kblk (cantorBij.toPair j).1
          · rw [ite_eq_left hk]; exact ((hblk_spec _).1 _ hk).1 (B j)
          · rw [ite_eq_right hk, R.finSum_congr _ (g := fun _ => 0) (fun _ _ => by rw [R.abs_zero, R.rpow_zero_base]),
                R.finSum_const_zero]; exact R.le_of_lt R.zero_lt_one
        have h := R.rpow_le_rpow_base (R.finSum_nonneg _ fun _ _ => R.rpow_nonneg hqpos) hball (R.inv_pos hqpos)
        rwa [R.rpow_one_base (R.inv_pos hqpos)] at h
      have hxs_le : R.rpow (R.finSum (B j) (fun n => R.rpow (R.abs ((xs j).toFun (u.val n))) p)) (R.inv p) ≤
                    BoundedLinearMap.opNorm (xs j) * Lpu.norm u := by
        rcases BoundedLinearMap.opNorm_nonneg (xs j) with hpos | h0
        · have hne : BoundedLinearMap.opNorm (xs j) ≠ 0 := fun h => R.lt_irrefl 0 (h ▸ hpos)
          let f : BoundedLinearMap.Dual X := VecSpace.smul (R.inv (BoundedLinearMap.opNorm (xs j))) (xs j)
          have hf : BoundedLinearMap.opNorm f ≤ 1 := by
            show NormedSpace.norm (VecSpace.smul (R.inv (BoundedLinearMap.opNorm (xs j))) (xs j)) ≤ 1
            rw [NormedSpace.norm_smul, R.abs_of_nonneg (R.le_of_lt (R.inv_pos hpos))]
            show R.inv (BoundedLinearMap.opNorm (xs j)) * BoundedLinearMap.opNorm (xs j) ≤ 1
            rw [R.inv_mul_cancel hne]
            exact R.le_refl 1
          have hle := le_weakLpNorm hp (Classical.choose u.mem) (B j) f hf
          have hpne : p ≠ 0 := fun h => R.lt_irrefl 0 (h ▸ hppos)
          have hfac : R.finSum (B j) (fun n => R.rpow (R.abs (f.toFun (u.val n))) p) =
                      R.rpow (R.inv (BoundedLinearMap.opNorm (xs j))) p *
                      R.finSum (B j) (fun n => R.rpow (R.abs ((xs j).toFun (u.val n))) p) := by
            rw [← R.finSum_mul_left]
            exact R.finSum_congr (B j) fun n _ => by
              show R.rpow (R.abs (R.inv (BoundedLinearMap.opNorm (xs j)) * (xs j).toFun (u.val n))) p = _
              rw [R.abs_mul, R.abs_of_nonneg (R.le_of_lt (R.inv_pos hpos)),
                  R.rpow_mul_base (R.le_of_lt (R.inv_pos hpos)) (R.abs_nonneg _) hppos]
          rw [hfac, R.rpow_mul_base (R.rpow_nonneg hppos) (R.finSum_nonneg _ fun _ _ => R.rpow_nonneg hppos) (R.inv_pos hppos),
              R.rpow_mul_exp (R.le_of_lt (R.inv_pos hpos)) hppos (R.inv_pos hppos), R.mul_inv_cancel hpne,
              R.rpow_one_exp (R.le_of_lt (R.inv_pos hpos))] at hle
          have hmul := R.mul_le_mul_of_nonneg_left (R.le_of_lt hpos) hle
          rwa [← R.mul_assoc, R.mul_inv_cancel hne, R.one_mul] at hmul
        · have hx0 : xs j = VecSpace.zero := (NormedSpace.norm_eq_zero (xs j)).mp h0.symm
          rw [hx0, R.finSum_congr (B j) (g := fun _ => 0) (fun _ _ => by show R.rpow (R.abs 0) p = 0; rw [R.abs_zero, R.rpow_zero_base]),
              R.finSum_const_zero, R.rpow_zero_base]
          exact R.mul_nonneg (BoundedLinearMap.opNorm_nonneg _) (Lpu.norm_nonneg u)
      exact R.le_trans h1 (R.le_trans hH (R.le_trans
        (R.mul_le_mul_of_nonneg_right (R.rpow_nonneg (R.inv_pos hqpos)) hxs_le)
        (by simpa [R.mul_one] using R.mul_le_mul_of_nonneg_left (R.mul_nonneg (BoundedLinearMap.opNorm_nonneg _) (Lpu.norm_nonneg u)) hz1)))
    have hterm_bdd : R.BoundedNonneg (fun j => R.abs (term j)) :=
      ⟨fun _ => R.abs_nonneg _, (1 + 1) * (1 + 1 + 1) * Lpu.norm u, fun n =>
        R.le_trans (R.finSum_le_finSum n fun j _ => hterm_bd j)
          (by have hcomm : R.finSum n (fun j => BoundedLinearMap.opNorm (xs j) * Lpu.norm u) =
                           Lpu.norm u * R.finSum n (fun j => BoundedLinearMap.opNorm (xs j)) := by
                rw [← R.finSum_mul_left]; exact R.finSum_congr n fun j _ => R.mul_comm _ _
              rw [hcomm, R.mul_comm (Lpu.norm u)]
              exact R.mul_le_mul_of_nonneg_right (Lpu.norm_nonneg u) (hxs_le_fin n))⟩
    -- For each M, the sum of term j over all j with (toPair j).1 < M equals φ(trunc (seqN M) u)!
    -- Given eps > 0: pick M large enough so:
    --   (1) |φ(trunc (seqN M) u) - φ(u)| < eps/2 (by trunc_tendsto + seqN M ≥ M), AND
    --   (2) tail of ∑_j |term j| beyond some N0 is < eps/2!
    -- Then pick N ≥ N0 covering all cantorBij.ofPair (m, k) with m < M, k < Kblk m!
    intro eps heps
    let e2 := eps * R.inv (1 + 1)
    have he2 := R.half_pos heps
    -- (1) Continuity of φ at trunc_tendsto u:
    let d := e2 * R.inv (BoundedLinearMap.opNorm φ + 1)
    have hφ1 : 0 < BoundedLinearMap.opNorm φ + 1 := by
      have h := R.add_lt_add_left (BoundedLinearMap.opNorm φ) R.zero_lt_one; rw [R.add_zero] at h
      exact R.lt_of_le_of_lt (BoundedLinearMap.opNorm_nonneg φ) h
    have hd := R.mul_pos he2 (R.inv_pos hφ1)
    rcases Lpu.trunc_tendsto u d hd with ⟨M1, hM1⟩
    rcases R.tsumNonneg_tail hterm_bdd he2 with ⟨N0, hN0⟩
    -- Find M ≥ M1 such that ∀ j < N0, (cantorBij.toPair j).1 < M!
    have hexM : ∃ M : Nat, M1 ≤ M ∧ ∀ j, j < N0 → (cantorBij.toPair j).1 < M := by
      clear hN0
      induction N0 with
      | zero => exact ⟨M1, Nat.le_refl M1, fun _ h => by omega⟩
      | succ t ih =>
        rcases ih with ⟨M, hM1M, hMt⟩
        exact ⟨Nat.max M ((cantorBij.toPair t).1 + 1), Nat.le_trans hM1M (Nat.le_max_left _ _), fun j hj => by
          by_cases hjt : j < t
          · exact Nat.lt_of_lt_of_le (hMt j hjt) (Nat.le_max_left _ _)
          · have heq : j = t := by omega
            rw [heq]; exact Nat.lt_of_lt_of_le (by omega) (Nat.le_max_right _ _)⟩
    rcases hexM with ⟨M, hM1M, hMN0⟩
    -- Find N ≥ N0 covering all ofPair (m, k) for m < M and k < Kblk m!
    have hcover : ∃ N : Nat, N0 ≤ N ∧ ∀ m k, m < M → k < Kblk m → cantorBij.ofPair (m, k) < N := by
      clear hM1M hMN0
      induction M with
      | zero => exact ⟨N0, Nat.le_refl N0, fun _ _ h => by omega⟩
      | succ m ih =>
        rcases ih with ⟨N1, hN01, hcov⟩
        have hrow : ∀ s, ∃ N2, N1 ≤ N2 ∧ ∀ k, k < s → cantorBij.ofPair (m, k) < N2 := by
          intro s; induction s with
          | zero => exact ⟨N1, Nat.le_refl N1, fun _ h => by omega⟩
          | succ k ihk =>
            rcases ihk with ⟨N2, h12, hck⟩
            exact ⟨Nat.max N2 (cantorBij.ofPair (m, k) + 1), Nat.le_trans h12 (Nat.le_max_left _ _), fun k' hk' => by
              by_cases hkk : k' < k
              · exact Nat.lt_of_lt_of_le (hck k' hkk) (Nat.le_max_left _ _)
              · have heq : k' = k := by omega
                rw [heq]; exact Nat.lt_of_lt_of_le (by omega) (Nat.le_max_right _ _)⟩
        rcases hrow (Kblk m) with ⟨N2, h12, hcm⟩
        exact ⟨N2, Nat.le_trans hN01 h12, fun m' k hm' hk => by
          by_cases hmm : m' < m
          · exact Nat.lt_of_lt_of_le (hcov m' k hmm hk) h12
          · have heq : m' = m := by omega
            subst heq; exact hcm k hk⟩
    rcases hcover with ⟨N, hN0N, hcov⟩
    refine ⟨N, fun n hn => ?_⟩
    -- Split vecFinSum n term = finSum n term = (terms with (toPair j).1 < M) + (terms with (toPair j).1 ≥ M)!
    have hvec_eq : vecFinSum n term = R.finSum n term := by
      clear hn; induction n with
      | zero => rfl
      | succ t ih => show vecFinSum t term + term t = R.finSum t term + term t; rw [ih]
    show R.abs (vecFinSum n term - φ.toFun u) < eps
    rw [hvec_eq]
    have hsplit : R.finSum n term =
        R.finSum n (fun j => if (cantorBij.toPair j).1 < M then term j else 0) +
        R.finSum n (fun j => if M ≤ (cantorBij.toPair j).1 then term j else 0) := by
      rw [← R.finSum_add]
      exact R.finSum_congr n fun j _ => by
        by_cases h1 : (cantorBij.toPair j).1 < M
        · rw [ite_eq_left h1, ite_eq_right (by omega : ¬ M ≤ (cantorBij.toPair j).1), R.add_zero]
        · rw [ite_eq_right h1, ite_eq_left (by omega : M ≤ (cantorBij.toPair j).1), R.zero_add]
    -- Part A: finSum n (if (toPair j).1 < M then term j else 0) = φ(trunc (seqN M) u)!
    have hPartA : R.finSum n (fun j => if (cantorBij.toPair j).1 < M then term j else 0) =
                  φ.toFun (Lpu.trunc (seqN M) u) := by
      -- Induct on t ≤ M!
      have hind : ∀ t, t ≤ M →
          R.finSum n (fun j => if (cantorBij.toPair j).1 < t then term j else 0) =
          φ.toFun (Lpu.trunc (seqN t) u) := by
        intro t ht; induction t with
        | zero =>
          rw [R.finSum_congr n (g := fun _ => 0) (fun j _ => by rw [ite_eq_right (by omega : ¬ (cantorBij.toPair j).1 < 0)]),
              R.finSum_const_zero]
          have ht0 : Lpu.trunc (seqN 0) u = VecSpace.zero := by
            apply Lpu.ext; intro i; show truncSeq 0 u.val i = VecSpace.zero
            dsimp only [truncSeq]; rw [ite_eq_right (by omega : ¬ i < 0)]
          rw [ht0, BoundedLinearMap.dual_map_zero]
        | succ m ih =>
          -- trunc (seqN (m+1)) u = trunc (seqN m) u + block (seqN m) (seqN (m+1) - seqN m) u!
          have htr_add : Lpu.trunc (seqN (m + 1)) u =
              VecSpace.add (Lpu.trunc (seqN m) u) (Lpu.block (seqN m) (seqN (m + 1) - seqN m) u) := by
            apply Lpu.ext; intro i
            show truncSeq (seqN (m + 1)) u.val i =
                 VecSpace.add (truncSeq (seqN m) u.val i) ((Lpu.block (seqN m) (seqN (m + 1) - seqN m) u).val i)
            rw [Lpu.block_val]; dsimp only [truncSeq]
            have hadd : seqN m + (seqN (m + 1) - seqN m) = seqN (m + 1) := by have := hN_mono m; omega
            rw [hadd]
            rcases Nat.lt_or_ge i (seqN m) with h1 | h1
            · have h2 : i < seqN (m + 1) := Nat.lt_trans h1 (hN_mono m)
              have hnot : ¬ (seqN m ≤ i ∧ i < seqN (m + 1)) := by omega
              rw [ite_eq_left h2, ite_eq_left h1, ite_eq_right hnot, VecSpace.add_zero]
            · rcases Nat.lt_or_ge i (seqN (m + 1)) with h2 | h2
              · have hnot1 : ¬ i < seqN m := by omega
                have hband : seqN m ≤ i ∧ i < seqN (m + 1) := ⟨h1, h2⟩
                rw [ite_eq_left h2, ite_eq_right hnot1, ite_eq_left hband, vzero_add]
              · have hnot1 : ¬ i < seqN m := by omega
                have hnot2 : ¬ i < seqN (m + 1) := by omega
                have hnotb : ¬ (seqN m ≤ i ∧ i < seqN (m + 1)) := by omega
                rw [ite_eq_right hnot2, ite_eq_right hnot1, ite_eq_right hnotb, VecSpace.add_zero]
          rw [htr_add, BoundedLinearMap.dual_map_add, ← ih (by omega)]
          have hsp : R.finSum n (fun j => if (cantorBij.toPair j).1 < m + 1 then term j else 0) =
              R.finSum n (fun j => if (cantorBij.toPair j).1 < m then term j else 0) +
              R.finSum n (fun j => if (cantorBij.toPair j).1 = m then term j else 0) := by
            rw [← R.finSum_add]
            exact R.finSum_congr n fun j _ => by
              by_cases h1 : (cantorBij.toPair j).1 < m
              · rw [ite_eq_left (by omega : (cantorBij.toPair j).1 < m + 1), ite_eq_left h1,
                    ite_eq_right (by omega : ¬ (cantorBij.toPair j).1 = m), R.add_zero]
              · by_cases h2 : (cantorBij.toPair j).1 = m
                · rw [ite_eq_left (by omega : (cantorBij.toPair j).1 < m + 1), ite_eq_right h1, ite_eq_left h2, R.zero_add]
                · rw [ite_eq_right (by omega : ¬ (cantorBij.toPair j).1 < m + 1), ite_eq_right h1, ite_eq_right h2, R.add_zero]
          rw [hsp]; congr 1
          rw [(hblk_spec m).2.2 u]
          -- Show slice m = ∑_{k < Kblk m} ∑_{i < d_m} zblk m k (seqN m + i) * (hblk m k)(u (seqN m + i))!
          have hindK : ∀ s, s ≤ Kblk m →
              R.finSum n (fun j => if (cantorBij.toPair j).1 = m ∧ (cantorBij.toPair j).2 < s then term j else 0) =
              R.finSum s (fun k => R.finSum (seqN (m + 1) - seqN m)
                (fun i => zblk m k (seqN m + i) * (hblk m k).toFun (u.val (seqN m + i)))) := by
            intro s hs; induction s with
            | zero =>
              rw [R.finSum_zero, R.finSum_congr n (g := fun _ => 0) (fun j _ => by rw [ite_eq_right (fun h => by omega)]),
                  R.finSum_const_zero]
            | succ k ihk =>
              let idx := cantorBij.ofPair (m, k)
              have hidx_lt : idx < n := Nat.lt_of_lt_of_le (hcov m k (by omega) (by omega)) hn
              have hsp2 : R.finSum n (fun j => if (cantorBij.toPair j).1 = m ∧ (cantorBij.toPair j).2 < k + 1 then term j else 0) =
                  R.finSum n (fun j => if (cantorBij.toPair j).1 = m ∧ (cantorBij.toPair j).2 < k then term j else 0) +
                  R.finSum n (fun j => if j = idx then term idx else 0) := by
                rw [← R.finSum_add]
                exact R.finSum_congr n fun j _ => by
                  by_cases hj : j = idx
                  · subst hj
                    have hp0 : cantorBij.toPair idx = (m, k) := cantorBij.right_inv (m, k)
                    rw [ite_eq_left (by rw [hp0]; exact ⟨rfl, by omega⟩),
                        ite_eq_right (by rw [hp0]; intro h; omega), ite_eq_left rfl, R.zero_add]
                  · have hne : ¬ ((cantorBij.toPair j).1 = m ∧ (cantorBij.toPair j).2 = k) := fun h => by
                      apply hj
                      have hp : cantorBij.toPair j = (m, k) := Prod.ext h.1 h.2
                      calc j = cantorBij.ofPair (cantorBij.toPair j) := (cantorBij.left_inv j).symm
                        _ = cantorBij.ofPair (m, k) := congrArg cantorBij.ofPair hp
                    rw [ite_eq_right hj, R.add_zero]
                    by_cases hlt : (cantorBij.toPair j).1 = m ∧ (cantorBij.toPair j).2 < k
                    · rw [ite_eq_left ⟨hlt.1, by omega⟩, ite_eq_left hlt]
                    · have hnot : ¬ ((cantorBij.toPair j).1 = m ∧ (cantorBij.toPair j).2 < k + 1) := fun h => by
                        by_cases he : (cantorBij.toPair j).2 = k
                        · exact hne ⟨h.1, he⟩
                        · exact hlt ⟨h.1, by omega⟩
                      rw [ite_eq_right hnot, ite_eq_right hlt]
              have hsing : ∀ r (v : R), idx < r → R.finSum r (fun j => if j = idx then v else 0) = v := by
                intro r v hr; induction r with
                | zero => omega
                | succ u ihu =>
                  rw [R.finSum]
                  by_cases hui : u = idx
                  · subst hui
                    have h0 : ∀ w, w ≤ idx → R.finSum w (fun j => if j = idx then v else 0) = 0 := by
                      intro w hw; induction w with
                      | zero => rfl
                      | succ z ihz => rw [R.finSum, ihz (by omega), ite_eq_right (by omega), R.add_zero]
                    rw [h0 idx (Nat.le_refl idx), ite_eq_left rfl, R.zero_add]
                  · rw [ite_eq_right hui, R.add_zero, ihu (by omega)]
              rw [hsp2, ihk (by omega), hsing n _ hidx_lt, R.finSum]; congr 1
              -- Show term idx = R.finSum (seqN (m+1) - seqN m) (fun i => zblk m k (seqN m + i) * (hblk m k)(u (seqN m + i)))!
              dsimp only [term, B, z, xs]
              have hp0 : cantorBij.toPair idx = (m, k) := cantorBij.right_inv (m, k)
              rw [hp0]
              dsimp only
              rw [ite_eq_left (by omega : k < Kblk m), ite_eq_left (by omega : k < Kblk m)]
              have hadd : seqN (m + 1) = seqN m + (seqN (m + 1) - seqN m) := by have := hN_mono m; omega
              have hsplit_idx : R.finSum (seqN (m + 1)) (fun i => zblk m k i * (hblk m k).toFun (u.val i)) =
                  R.finSum (seqN m) (fun i => zblk m k i * (hblk m k).toFun (u.val i)) +
                  R.finSum (seqN (m + 1) - seqN m) (fun i => zblk m k (seqN m + i) * (hblk m k).toFun (u.val (seqN m + i))) := by
                calc R.finSum (seqN (m + 1)) (fun i => zblk m k i * (hblk m k).toFun (u.val i))
                    = R.finSum (seqN m + (seqN (m + 1) - seqN m)) (fun i => zblk m k i * (hblk m k).toFun (u.val i)) :=
                      congrArg (fun t => R.finSum t _) hadd
                  _ = _ := finSum_split (seqN m) (seqN (m + 1) - seqN m) _
              rw [hsplit_idx]
              have hhead : R.finSum (seqN m) (fun i => zblk m k i * (hblk m k).toFun (u.val i)) = 0 := by
                rw [R.finSum_congr (seqN m) (g := fun _ => 0) (fun i hi => by
                  rw [((hblk_spec m).1 k (by omega)).2 i (by omega), R.zero_mul]), R.finSum_const_zero]
              rw [hhead, R.zero_add]
          have hcongr : R.finSum n (fun j => if (cantorBij.toPair j).1 = m then term j else 0) =
              R.finSum n (fun j => if (cantorBij.toPair j).1 = m ∧ (cantorBij.toPair j).2 < Kblk m then term j else 0) :=
            R.finSum_congr n fun j _ => by
              by_cases h1 : (cantorBij.toPair j).1 = m
              · by_cases h2 : (cantorBij.toPair j).2 < Kblk m
                · rw [ite_eq_left h1, ite_eq_left ⟨h1, h2⟩]
                · rw [ite_eq_left h1, ite_eq_right (fun h => h2 h.2)]
                  dsimp only [term, z]; rw [h1, ite_eq_right h2]
                  rw [R.finSum_congr _ (g := fun _ => 0) (fun _ _ => R.zero_mul _), R.finSum_const_zero]
              · rw [ite_eq_right h1, ite_eq_right (fun h => h1 h.1)]
          rw [hcongr]; exact hindK (Kblk m) (Nat.le_refl _)
      exact hind M (Nat.le_refl M)
    -- Part B: |finSum n (if M ≤ (toPair j).1 then term j else 0)| < e2 (since every j < N0 has (toPair j).1 < M)!
    have hPartB : R.abs (R.finSum n (fun j => if M ≤ (cantorBij.toPair j).1 then term j else 0)) < e2 := by
      have h1 := R.abs_finSum n (fun j => if M ≤ (cantorBij.toPair j).1 then term j else 0)
      have hN0n : N0 ≤ n := Nat.le_trans hN0N hn
      have hhd : n = N0 + (n - N0) := by omega
      have hle : R.finSum n (fun j => R.abs (if M ≤ (cantorBij.toPair j).1 then term j else 0)) ≤
                 R.finSum n (fun j => R.abs (term j)) - R.finSum N0 (fun j => R.abs (term j)) := by
        rw [hhd, finSum_split N0 (n - N0), finSum_split N0 (n - N0)]
        have h0 : R.finSum N0 (fun j => R.abs (if M ≤ (cantorBij.toPair j).1 then term j else 0)) = 0 := by
          rw [R.finSum_congr N0 (g := fun _ => 0) (fun j hj => by
            have := hMN0 j hj; rw [ite_eq_right (by omega : ¬ M ≤ (cantorBij.toPair j).1), R.abs_zero]),
            R.finSum_const_zero]
        rw [h0, R.zero_add]
        have hrsub : (R.finSum N0 (fun j => R.abs (term j)) + R.finSum (n - N0) (fun i => R.abs (term (N0 + i)))) -
                     R.finSum N0 (fun j => R.abs (term j)) = R.finSum (n - N0) (fun i => R.abs (term (N0 + i))) := by
          rw [R.sub_eq_add_neg, R.add_comm (R.finSum N0 _), R.add_assoc, R.add_neg, R.add_zero]
        rw [hrsub]
        exact R.finSum_le_finSum (n - N0) fun i _ => by
          by_cases hMge : M ≤ (cantorBij.toPair (N0 + i)).1
          · rw [ite_eq_left hMge]; exact R.le_refl _
          · rw [ite_eq_right hMge, R.abs_zero]; exact R.abs_nonneg _
      have htail : R.finSum n (fun j => R.abs (term j)) - R.finSum N0 (fun j => R.abs (term j)) ≤
                   R.tsumNonneg _ hterm_bdd - R.finSum N0 (fun j => R.abs (term j)) := by
        rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.add_comm _ (-R.finSum N0 _), R.add_comm (R.tsumNonneg _ _)]
        exact R.add_le_add_left _ (R.finSum_le_tsumNonneg hterm_bdd n)
      exact R.lt_of_le_of_lt (R.le_trans h1 (R.le_trans hle htail)) (hN0 N0 (Nat.le_refl N0))
    -- Part C: |φ(trunc (seqN M) u) - φ(u)| < e2!
    have hPartC : R.abs (φ.toFun (Lpu.trunc (seqN M) u) - φ.toFun u) < e2 := by
      have hgeM : M ≤ seqN M := by
        clear hM1M hMN0 hcov hPartA hPartB hsplit
        induction M with
        | zero => exact Nat.le_refl 0
        | succ m ih => have := hN_mono m; omega
      have h1 := BoundedLinearMap.le_opNorm φ (vsub (Lpu.trunc (seqN M) u) u)
      rw [BoundedLinearMap.map_sub] at h1
      have h2 := R.mul_le_mul_of_nonneg_left (BoundedLinearMap.opNorm_nonneg φ)
                   (R.le_of_lt (hM1 (seqN M) (Nat.le_trans hM1M hgeM)))
      have h3 : BoundedLinearMap.opNorm φ * d < (BoundedLinearMap.opNorm φ + 1) * d := by
        rw [R.mul_comm _ d, R.mul_comm _ d]
        exact R.mul_lt_mul_of_pos_left hd (by simpa [R.add_zero] using R.add_lt_add_left (BoundedLinearMap.opNorm φ) R.zero_lt_one)
      have hne : BoundedLinearMap.opNorm φ + 1 ≠ 0 := fun h => R.lt_irrefl 0 (h ▸ hφ1)
      have h4 : (BoundedLinearMap.opNorm φ + 1) * d = e2 := by
        show (BoundedLinearMap.opNorm φ + 1) * (e2 * R.inv (BoundedLinearMap.opNorm φ + 1)) = e2
        rw [R.mul_comm e2, ← R.mul_assoc, R.mul_inv_cancel hne, R.one_mul]
      rw [h4] at h3
      exact R.lt_of_le_of_lt (R.le_trans h1 h2) h3
    rw [hsplit, hPartA]
    have hrearr : (φ.toFun (Lpu.trunc (seqN M) u) + R.finSum n (fun j => if M ≤ (cantorBij.toPair j).1 then term j else 0)) - φ.toFun u =
        (φ.toFun (Lpu.trunc (seqN M) u) - φ.toFun u) + R.finSum n (fun j => if M ≤ (cantorBij.toPair j).1 then term j else 0) := by
      simp only [R.sub_eq_add_neg, R.add_left_comm, R.add_comm]
    rw [hrearr]
    have hsum := R.add_lt_add hPartC hPartB
    rw [R.half_add_half eps] at hsum
    exact R.lt_of_le_of_lt (R.abs_add _ _) hsum

-- ============================================================================
-- SECTION 5D: THEOREM 2 (DUAL p-AP IMPLIES p-AP) AND MAIN THEOREM (PROBLEM 1)
-- ============================================================================

theorem R.mul_le_mul {a b c d : R} (hab : a ≤ b) (hcd : c ≤ d) (hc : 0 ≤ c) (hb : 0 ≤ b) :
    a * c ≤ b * d :=
  R.le_trans (R.mul_le_mul_of_nonneg_right hc hab) (R.mul_le_mul_of_nonneg_left hb hcd)

-- Helper 1: Embed any p-summable sequence x ∈ ℓ_p(X) into ℓ_p^u(X)
noncomputable def Lpu.ofLpSeq {X : Type} [NormedSpace X] {p : R} (hp : 1 < p)
    {x : Nat → X} (hx : IsLpSeq p x) : Lpu X p hp where
  val := x
  mem := by
    have hppos := p_pos hp
    have hpne : p ≠ 0 := fun h => R.lt_irrefl 0 (h ▸ hppos)
    have hbdd : BoundedWeakLp p x := by
      refine ⟨R.rpow (R.tsumNonneg _ hx) (R.inv p), R.rpow_nonneg (R.inv_pos hppos), fun n f hf => ?_⟩
      have hterm : R.finSum n (fun i => R.rpow (R.abs (f.toFun (x i))) p) ≤
                   R.finSum n (fun i => R.rpow (NormedSpace.norm (x i)) p) :=
        R.finSum_le_finSum n fun i _ => by
          have h1 := BoundedLinearMap.le_opNorm f (x i)
          have h2 := R.mul_le_mul_of_nonneg_right (NormedSpace.norm_nonneg (x i)) hf
          rw [R.one_mul] at h2
          exact R.rpow_le_rpow_base (R.abs_nonneg _) (R.le_trans h1 h2) hppos
      exact R.rpow_le_rpow_base (R.finSum_nonneg n fun _ _ => R.rpow_nonneg hppos)
        (R.le_trans hterm (R.finSum_le_tsumNonneg hx n)) (R.inv_pos hppos)
    refine ⟨hbdd, fun eps heps => ?_⟩
    let e2 := eps * R.inv (1 + 1)
    have he2 : 0 < e2 := R.half_pos heps
    rcases R.tsumNonneg_tail hx (R.rpow_pos he2 hppos) with ⟨N, hN⟩
    refine ⟨N, ?_⟩
    have hle : weakLpNorm p hp (tailSeq N x) (boundedWeakLp_tail hp hbdd N) ≤ e2 := by
      apply weakLpNorm_le hp _
      intro n f hf
      have hfin : R.finSum n (fun i => R.rpow (R.abs (f.toFun (tailSeq N x i))) p) ≤ R.rpow e2 p := by
        by_cases hn : n ≤ N
        · rw [R.finSum_congr n (g := fun _ => 0) (fun i hi => by
            dsimp only [tailSeq]; rw [ite_eq_right (by omega), BoundedLinearMap.dual_map_zero, R.abs_zero, R.rpow_zero_base]),
            R.finSum_const_zero]
          exact R.rpow_nonneg hppos
        · have hsplit : n = N + (n - N) := by omega
          have hle1 : R.finSum n (fun i => R.rpow (R.abs (f.toFun (tailSeq N x i))) p) ≤
                      R.finSum n (fun i => R.rpow (NormedSpace.norm (x i)) p) -
                      R.finSum N (fun i => R.rpow (NormedSpace.norm (x i)) p) := by
            rw [hsplit, finSum_split N (n - N), finSum_split N (n - N)]
            have h0 : R.finSum N (fun i => R.rpow (R.abs (f.toFun (tailSeq N x i))) p) = 0 := by
              rw [R.finSum_congr N (g := fun _ => 0) (fun i hi => by
                dsimp only [tailSeq]; rw [ite_eq_right (by omega), BoundedLinearMap.dual_map_zero, R.abs_zero, R.rpow_zero_base]),
                R.finSum_const_zero]
            rw [h0, R.zero_add]
            have hrsub : (R.finSum N (fun i => R.rpow (NormedSpace.norm (x i)) p) +
                          R.finSum (n - N) (fun i => R.rpow (NormedSpace.norm (x (N + i))) p)) -
                         R.finSum N (fun i => R.rpow (NormedSpace.norm (x i)) p) =
                         R.finSum (n - N) (fun i => R.rpow (NormedSpace.norm (x (N + i))) p) := by
              rw [R.sub_eq_add_neg, R.add_comm (R.finSum N _), R.add_assoc, R.add_neg, R.add_zero]
            rw [hrsub]
            exact R.finSum_le_finSum (n - N) fun i _ => by
              dsimp only [tailSeq]; rw [ite_eq_left (by omega)]
              have h1 := BoundedLinearMap.le_opNorm f (x (N + i))
              have h2 := R.mul_le_mul_of_nonneg_right (NormedSpace.norm_nonneg (x (N + i))) hf
              rw [R.one_mul] at h2
              exact R.rpow_le_rpow_base (R.abs_nonneg _) (R.le_trans h1 h2) hppos
          have hle2 : R.finSum n (fun i => R.rpow (NormedSpace.norm (x i)) p) -
                      R.finSum N (fun i => R.rpow (NormedSpace.norm (x i)) p) ≤
                      R.tsumNonneg _ hx - R.finSum N (fun i => R.rpow (NormedSpace.norm (x i)) p) :=
            R.add_le_add (R.finSum_le_tsumNonneg hx n) (R.le_refl _)
          exact R.le_trans (R.le_trans hle1 hle2) (R.le_of_lt (hN N (Nat.le_refl N)))
      have hr := R.rpow_le_rpow_base (R.finSum_nonneg n fun _ _ => R.rpow_nonneg hppos) hfin (R.inv_pos hppos)
      rw [R.rpow_mul_exp (R.le_of_lt he2) hppos (R.inv_pos hppos), R.mul_inv_cancel hpne,
          R.rpow_one_exp (R.le_of_lt he2)] at hr
      exact hr
    have he2_lt : e2 < eps := by
      rw [← R.half_add_half eps]
      have := R.add_lt_add_left e2 he2; rwa [R.add_zero] at this
    exact R.lt_of_le_of_lt hle he2_lt

-- Helper 2: Compose a bounded linear operator S : X → X coordinatewise on Lpu X p hp
noncomputable def Lpu.mapBLM {X : Type} [NormedSpace X] {p : R} {hp : 1 < p}
    (S : BoundedLinearMap X X) (u : Lpu X p hp) : Lpu X p hp where
  val i := S.toFun (u.val i)
  mem := by
    have hppos := p_pos hp
    have hpne : p ≠ 0 := fun h => R.lt_irrefl 0 (h ▸ hppos)
    let C := BoundedLinearMap.opNorm S + 1
    have hCpos : 0 < C := by
      have h := R.add_lt_add_left (BoundedLinearMap.opNorm S) R.zero_lt_one; rw [R.add_zero] at h
      exact R.lt_of_le_of_lt (BoundedLinearMap.opNorm_nonneg S) h
    have hCne : C ≠ 0 := fun h => R.lt_irrefl 0 (h ▸ hCpos)
    have hscale : ∀ (f : BoundedLinearMap.Dual X), BoundedLinearMap.opNorm f ≤ 1 →
        ∃ g : BoundedLinearMap.Dual X, BoundedLinearMap.opNorm g ≤ 1 ∧
          ∀ v : X, f.toFun (S.toFun v) = C * g.toFun v := by
      intro f hf
      let g : BoundedLinearMap.Dual X := BoundedLinearMap.blmSmul (R.inv C) (BoundedLinearMap.comp f S)
      refine ⟨g, ?_, fun v => ?_⟩
      · apply BoundedLinearMap.opNorm_le g (R.le_of_lt R.zero_lt_one)
        intro v
        show R.abs (R.inv C * f.toFun (S.toFun v)) ≤ 1 * NormedSpace.norm v
        rw [R.one_mul, R.abs_mul, R.abs_of_nonneg (R.le_of_lt (R.inv_pos hCpos))]
        have h1 := BoundedLinearMap.le_opNorm f (S.toFun v)
        have h2 := R.mul_le_mul_of_nonneg_right (NormedSpace.norm_nonneg (S.toFun v)) hf
        rw [R.one_mul] at h2
        have h3 := BoundedLinearMap.le_opNorm S v
        have hSC : BoundedLinearMap.opNorm S ≤ C := by
          have := R.add_le_add_left (BoundedLinearMap.opNorm S) (R.le_of_lt R.zero_lt_one); rwa [R.add_zero] at this
        have h4 := R.le_trans (R.le_trans h1 h2) (R.le_trans h3 (R.mul_le_mul_of_nonneg_right (NormedSpace.norm_nonneg v) hSC))
        have h5 := R.mul_le_mul_of_nonneg_left (R.le_of_lt (R.inv_pos hCpos)) h4
        rwa [← R.mul_assoc, R.inv_mul_cancel hCne, R.one_mul] at h5
      · show f.toFun (S.toFun v) = C * (R.inv C * f.toFun (S.toFun v))
        rw [← R.mul_assoc, R.mul_inv_cancel hCne, R.one_mul]
    have hu := Classical.choose u.mem
    have hbdd : BoundedWeakLp p (fun i => S.toFun (u.val i)) := by
      refine ⟨C * weakLpNorm p hp u.val hu, R.mul_nonneg (R.le_of_lt hCpos) (weakLpNorm_nonneg hp hu), fun n f hf => ?_⟩
      rcases hscale f hf with ⟨g, hg, hfg⟩
      have heq : R.finSum n (fun i => R.rpow (R.abs (f.toFun (S.toFun (u.val i)))) p) =
                 R.rpow C p * R.finSum n (fun i => R.rpow (R.abs (g.toFun (u.val i))) p) := by
        rw [← R.finSum_mul_left]
        exact R.finSum_congr n fun i _ => by
          rw [hfg, R.abs_mul, R.abs_of_nonneg (R.le_of_lt hCpos), R.rpow_mul_base (R.le_of_lt hCpos) (R.abs_nonneg _) hppos]
      rw [heq, R.rpow_mul_base (R.rpow_nonneg hppos) (R.finSum_nonneg n fun _ _ => R.rpow_nonneg hppos) (R.inv_pos hppos),
          R.rpow_mul_exp (R.le_of_lt hCpos) hppos (R.inv_pos hppos), R.mul_inv_cancel hpne,
          R.rpow_one_exp (R.le_of_lt hCpos)]
      exact R.mul_le_mul_of_nonneg_left (R.le_of_lt hCpos) (le_weakLpNorm hp hu n g hg)
    refine ⟨hbdd, fun eps heps => ?_⟩
    let d := eps * R.inv C
    have hd : 0 < d := R.mul_pos heps (R.inv_pos hCpos)
    rcases Classical.choose_spec u.mem d hd with ⟨N, hN⟩
    refine ⟨N, ?_⟩
    have hle : weakLpNorm p hp (tailSeq N (fun i => S.toFun (u.val i))) (boundedWeakLp_tail hp hbdd N) ≤
               C * weakLpNorm p hp (tailSeq N u.val) (boundedWeakLp_tail hp hu N) := by
      apply weakLpNorm_le hp _
      intro n f hf
      rcases hscale f hf with ⟨g, hg, hfg⟩
      have heq : R.finSum n (fun i => R.rpow (R.abs (f.toFun (tailSeq N (fun j => S.toFun (u.val j)) i))) p) =
                 R.rpow C p * R.finSum n (fun i => R.rpow (R.abs (g.toFun (tailSeq N u.val i))) p) := by
        rw [← R.finSum_mul_left]
        exact R.finSum_congr n fun i _ => by
          dsimp only [tailSeq]
          by_cases hi : N ≤ i
          · rw [ite_eq_left hi, ite_eq_left hi, hfg, R.abs_mul, R.abs_of_nonneg (R.le_of_lt hCpos),
                R.rpow_mul_base (R.le_of_lt hCpos) (R.abs_nonneg _) hppos]
          · rw [ite_eq_right hi, ite_eq_right hi, BoundedLinearMap.dual_map_zero, BoundedLinearMap.dual_map_zero,
                R.abs_zero, R.rpow_zero_base, R.mul_zero]
      rw [heq, R.rpow_mul_base (R.rpow_nonneg hppos) (R.finSum_nonneg n fun _ _ => R.rpow_nonneg hppos) (R.inv_pos hppos),
          R.rpow_mul_exp (R.le_of_lt hCpos) hppos (R.inv_pos hppos), R.mul_inv_cancel hpne,
          R.rpow_one_exp (R.le_of_lt hCpos)]
      exact R.mul_le_mul_of_nonneg_left (R.le_of_lt hCpos) (le_weakLpNorm hp _ n g hg)
    have hmul : C * weakLpNorm p hp (tailSeq N u.val) (boundedWeakLp_tail hp hu N) < C * d :=
      R.mul_lt_mul_of_pos_left hCpos hN
    have hCd : C * d = eps := by
      show C * (eps * R.inv C) = eps
      rw [R.mul_comm eps, ← R.mul_assoc, R.mul_inv_cancel hCne, R.one_mul]
    rw [hCd] at hmul
    exact R.lt_of_le_of_lt hle hmul

-- Helper 3: Pointwise approximation on pCo p x is bounded by Lpu.norm (x - S x)
theorem pCo_sub_norm_le {X : Type} [NormedSpace X] {p : R} (hp : 1 < p)
    (S : BoundedLinearMap X X) {x : Nat → X} (hx : IsLpSeq p x) {y : X} (hy : pCo p x y) :
    NormedSpace.norm (vsub y (S.toFun y)) ≤
      Lpu.norm (vsub (Lpu.ofLpSeq hp hx) (Lpu.mapBLM S (Lpu.ofLpSeq hp hx))) := by
  have hppos := p_pos hp
  have hqpos := pConj_pos hp
  have hpq := inv_p_add_inv_pConj hp
  rcases hy with ⟨α, hα, hsum⟩
  let T : BoundedLinearMap X X := vsub (BoundedLinearMap.id X) S
  have hTsum : HasSum (fun n => T.toFun (VecSpace.smul (α n) (x n))) (T.toFun y) :=
    blm_hasSum T hsum
  have hTeq : T.toFun y = vsub y (S.toFun y) := rfl
  rw [← hTeq]
  apply hasSum_norm_le hTsum
  intro n
  let v := vsub (Lpu.ofLpSeq hp hx) (Lpu.mapBLM S (Lpu.ofLpSeq hp hx))
  have hval : ∀ i, T.toFun (VecSpace.smul (α i) (x i)) = VecSpace.smul (α i) (v.val i) := fun i => by
    rw [T.map_smul]; congr 1
    show vsub (x i) (S.toFun (x i)) = VecSpace.add (x i) (VecSpace.smul (-1) (S.toFun (x i)))
    unfold vsub; rw [vneg_eq_neg_one_smul]
  have hfn : vecFinSum n (fun i => T.toFun (VecSpace.smul (α i) (x i))) =
             vecFinSum n (fun i => VecSpace.smul (α i) (v.val i)) :=
    Lpu.vecFinSum_congr n (fun i _ => hval i)
  rw [hfn]
  rcases norming_functional (vecFinSum n (fun i => VecSpace.smul (α i) (v.val i))) with ⟨f, hf, hfnorm⟩
  rw [← hfnorm, Lpu.vecFinSum_dual_smul]
  have h1 : R.finSum n (fun i => α i * f.toFun (v.val i)) ≤
            R.finSum n (fun i => R.abs (α i) * R.abs (f.toFun (v.val i))) :=
    R.finSum_le_finSum n fun i _ => by rw [← R.abs_mul]; exact R.le_abs _
  have h2 := R.holder_fin n (fun i => R.abs (α i)) (fun i => R.abs (f.toFun (v.val i))) (pConj p) p
    hqpos hppos (by rw [R.add_comm]; exact hpq) (fun _ _ => R.abs_nonneg _) (fun _ _ => R.abs_nonneg _)
  have hα1 : R.rpow (R.finSum n (fun i => R.rpow (R.abs (α i)) (pConj p))) (R.inv (pConj p)) ≤ 1 := by
    have hr := R.rpow_le_rpow_base (R.finSum_nonneg n fun _ _ => R.rpow_nonneg hqpos) (hα n) (R.inv_pos hqpos)
    rwa [R.rpow_one_base (R.inv_pos hqpos)] at hr
  have hv1 : R.rpow (R.finSum n (fun i => R.rpow (R.abs (f.toFun (v.val i))) p)) (R.inv p) ≤ Lpu.norm v :=
    le_weakLpNorm hp (Classical.choose v.mem) n f hf
  have hmul := R.mul_le_mul hα1 hv1 (R.rpow_nonneg (R.inv_pos hppos)) (R.le_of_lt R.zero_lt_one)
  rw [R.one_mul] at hmul
  exact R.le_trans h1 (R.le_trans h2 hmul)

-- Helper 4: Basic HasSum algebraic lemmas and finite double-sum swap
theorem hasSum_unique {X : Type} [NormedSpace X] {f : Nat → X} {s₁ s₂ : X}
    (h1 : HasSum f s₁) (h2 : HasSum f s₂) : s₁ = s₂ := by
  have h0 : NormedSpace.norm (vsub s₁ s₂) = 0 := by
    apply R.le_antisymm _ (NormedSpace.norm_nonneg _)
    apply R.le_of_forall_pos_le_add; intro eps heps
    rw [R.zero_add]
    let e2 := eps * R.inv (1 + 1)
    have he2 : 0 < e2 := R.half_pos heps
    rcases h1 e2 he2 with ⟨N1, hN1⟩
    rcases h2 e2 he2 with ⟨N2, hN2⟩
    let N := Nat.max N1 N2
    have htri := norm_sub_le s₁ (vecFinSum N f) s₂
    rw [norm_sub_comm s₁ (vecFinSum N f)] at htri
    have hsum := R.add_lt_add (hN1 N (Nat.le_max_left _ _)) (hN2 N (Nat.le_max_right _ _))
    rw [R.half_add_half eps] at hsum
    exact R.le_trans htri (R.le_of_lt hsum)
  have hv0 : vsub s₁ s₂ = VecSpace.zero := (NormedSpace.norm_eq_zero _).mp h0
  calc s₁ = VecSpace.add s₁ VecSpace.zero := (VecSpace.add_zero s₁).symm
    _ = VecSpace.add s₁ (VecSpace.add (VecSpace.neg s₂) s₂) := by rw [VecSpace.add_comm (VecSpace.neg s₂) s₂, VecSpace.add_neg]
    _ = VecSpace.add (vsub s₁ s₂) s₂ := (VecSpace.add_assoc s₁ (VecSpace.neg s₂) s₂).symm
    _ = s₂ := by rw [hv0, vzero_add]

theorem hasSum_add {X : Type} [NormedSpace X] {f g : Nat → X} {s₁ s₂ : X}
    (hf : HasSum f s₁) (hg : HasSum g s₂) :
    HasSum (fun n => VecSpace.add (f n) (g n)) (VecSpace.add s₁ s₂) := by
  intro eps heps
  let e2 := eps * R.inv (1 + 1)
  have he2 : 0 < e2 := R.half_pos heps
  rcases hf e2 he2 with ⟨N1, hN1⟩
  rcases hg e2 he2 with ⟨N2, hN2⟩
  refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
  dsimp only
  rw [Lpu.vecFinSum_add]
  have hlc : ∀ a b c : X, VecSpace.add a (VecSpace.add b c) = VecSpace.add b (VecSpace.add a c) := fun a b c => by
    rw [← VecSpace.add_assoc, VecSpace.add_comm a b, VecSpace.add_assoc]
  have heq : vsub (VecSpace.add (vecFinSum n f) (vecFinSum n g)) (VecSpace.add s₁ s₂) =
             VecSpace.add (vsub (vecFinSum n f) s₁) (vsub (vecFinSum n g) s₂) := by
    unfold vsub
    rw [vneg_eq_neg_one_smul (VecSpace.add s₁ s₂), VecSpace.smul_add, ← vneg_eq_neg_one_smul, ← vneg_eq_neg_one_smul]
    calc VecSpace.add (VecSpace.add (vecFinSum n f) (vecFinSum n g)) (VecSpace.add (VecSpace.neg s₁) (VecSpace.neg s₂))
        = VecSpace.add (vecFinSum n f) (VecSpace.add (vecFinSum n g) (VecSpace.add (VecSpace.neg s₁) (VecSpace.neg s₂))) := VecSpace.add_assoc _ _ _
      _ = VecSpace.add (vecFinSum n f) (VecSpace.add (VecSpace.neg s₁) (VecSpace.add (vecFinSum n g) (VecSpace.neg s₂))) := by rw [hlc (vecFinSum n g)]
      _ = VecSpace.add (VecSpace.add (vecFinSum n f) (VecSpace.neg s₁)) (VecSpace.add (vecFinSum n g) (VecSpace.neg s₂)) := (VecSpace.add_assoc _ _ _).symm
  rw [heq]
  have hsum := R.add_lt_add (hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)) (hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn))
  rw [R.half_add_half eps] at hsum
  exact R.lt_of_le_of_lt (NormedSpace.norm_add _ _) hsum

theorem hasSum_sub_R {f g : Nat → R} {s₁ s₂ : R} (hf : HasSum f s₁) (hg : HasSum g s₂) :
    HasSum (fun n => f n - g n) (s₁ - s₂) := by
  have hneg : HasSum (fun n => -g n) (-s₂) := by
    intro eps heps
    rcases hg eps heps with ⟨N, hN⟩
    refine ⟨N, fun n hn => ?_⟩
    have hv1 : vecFinSum n (fun i => -g i) = -vecFinSum n g := by
      clear hn
      induction n with
      | zero => exact R.neg_zero.symm
      | succ k ih =>
        show vecFinSum k (fun i => -g i) + -g k = -(vecFinSum k g + g k)
        rw [ih, R.neg_add_distrib]
    show R.abs (vecFinSum n (fun i => -g i) - -s₂) < eps
    rw [hv1]
    have heq : -vecFinSum n g - -s₂ = -(vecFinSum n g - s₂) := by
      simp only [R.sub_eq_add_neg, R.neg_add_distrib, R.neg_neg]
    rw [heq, R.abs_neg]
    exact hN n hn
  have hadd := hasSum_add hf hneg
  exact hadd

theorem hasSum_finSum_zero (m : Nat) (f : Nat → Nat → R) (hf : ∀ r, r < m → HasSum (f r) 0) :
    HasSum (fun j => R.finSum m (fun r => f r j)) 0 := by
  induction m with
  | zero =>
    intro eps heps
    refine ⟨0, fun n hn0 => ?_⟩
    have h0 : vecFinSum n (fun _ => (0 : R)) = 0 := by
      clear hn0
      induction n with
      | zero => rfl
      | succ k ih => show vecFinSum k (fun _ => (0 : R)) + 0 = 0; rw [ih, R.add_zero]
    show R.abs (vecFinSum n (fun _ => (0 : R)) - 0) < eps
    rw [h0, R.sub_self, R.abs_zero]; exact heps
  | succ k ih =>
    have h1 := ih (fun r hr => hf r (by omega))
    have h2 := hf k (by omega)
    have h3 := hasSum_add h1 h2
    have h0 : VecSpace.add (0 : R) (0 : R) = 0 := R.add_zero 0
    rw [h0] at h3
    exact h3

theorem hasSum_finite {X : Type} [NormedSpace X] (J : Nat) (f : Nat → X)
    (hf : ∀ j, J ≤ j → f j = VecSpace.zero) :
    HasSum f (vecFinSum J f) := by
  intro eps heps
  refine ⟨J, fun n hn => ?_⟩
  have heq : vecFinSum n f = vecFinSum J f := by
    have hd : n = J + (n - J) := by omega
    rw [hd]
    generalize n - J = r
    induction r with
    | zero => rw [Nat.add_zero]
    | succ k ih => rw [Nat.add_succ, vecFinSum, ih, hf (J + k) (by omega), VecSpace.add_zero]
  dsimp only
  rw [heq, show vsub (vecFinSum J f) (vecFinSum J f) = VecSpace.zero from VecSpace.add_neg _, norm_zero]
  exact heps

theorem finSum_swap (J M : Nat) (f : Nat → Nat → R) :
    R.finSum J (fun j => R.finSum M (fun n => f j n)) =
    R.finSum M (fun n => R.finSum J (fun j => f j n)) := by
  induction J with
  | zero =>
    exact (R.finSum_const_zero M).symm
  | succ k ih =>
    rw [R.finSum, ih, ← R.finSum_add]
    exact R.finSum_congr M fun _ _ => rfl

-- Helper 5: Finite-rank closure under addition, scalar multiplication, and rank-1
theorem isFiniteRank_zero {X Y : Type} [NormedSpace X] [NormedSpace Y] :
    IsFiniteRank (BoundedLinearMap.blmZero : BoundedLinearMap X Y) :=
  ⟨0, fun _ => BoundedLinearMap.blmZero, fun _ => VecSpace.zero, fun _ => rfl⟩

theorem isFiniteRank_add {X Y : Type} [NormedSpace X] [NormedSpace Y]
    {S₁ S₂ : BoundedLinearMap X Y} (h1 : IsFiniteRank S₁) (h2 : IsFiniteRank S₂) :
    IsFiniteRank (BoundedLinearMap.blmAdd S₁ S₂) := by
  rcases h1 with ⟨m1, g1, y1, hS1⟩
  rcases h2 with ⟨m2, g2, y2, hS2⟩
  refine ⟨m1 + m2, fun i => if i < m1 then g1 i else g2 (i - m1),
          fun i => if i < m1 then y1 i else y2 (i - m1), fun x => ?_⟩
  show VecSpace.add (S₁.toFun x) (S₂.toFun x) = _
  rw [hS1 x, hS2 x]
  have hsplit : ∀ k (f : Nat → Y), vecFinSum (m1 + k) f = VecSpace.add (vecFinSum m1 f) (vecFinSum k (fun j => f (m1 + j))) := by
    intro k f; induction k with
    | zero => rw [Nat.add_zero, vecFinSum, VecSpace.add_zero]
    | succ r ih => rw [Nat.add_succ, vecFinSum, vecFinSum, ih, VecSpace.add_assoc]
  rw [hsplit m2]
  congr 1
  · exact Lpu.vecFinSum_congr m1 fun i hi => by dsimp only; rw [ite_eq_left hi, ite_eq_left hi]
  · exact Lpu.vecFinSum_congr m2 fun j _ => by
      dsimp only
      have hge : ¬ m1 + j < m1 := by omega
      have hsub : m1 + j - m1 = j := by omega
      rw [ite_eq_right hge, ite_eq_right hge, hsub]

theorem isFiniteRank_smul {X Y : Type} [NormedSpace X] [NormedSpace Y]
    (c : R) {S : BoundedLinearMap X Y} (h : IsFiniteRank S) :
    IsFiniteRank (BoundedLinearMap.blmSmul c S) := by
  rcases h with ⟨m, gs, ys, hS⟩
  refine ⟨m, gs, fun i => VecSpace.smul c (ys i), fun x => ?_⟩
  show VecSpace.smul c (S.toFun x) = _
  rw [hS x, ← Lpu.vecFinSum_smul]
  exact Lpu.vecFinSum_congr m fun i _ => by rw [← VecSpace.mul_smul, ← VecSpace.mul_smul, R.mul_comm]

theorem isFiniteRank_rankOne {X : Type} [NormedSpace X]
    (g : BoundedLinearMap.Dual X) (y0 : X) :
    ∃ S : BoundedLinearMap X X, IsFiniteRank S ∧ ∀ v : X, S.toFun v = VecSpace.smul (g.toFun v) y0 := by
  let S : BoundedLinearMap X X := {
    toFun := fun v => VecSpace.smul (g.toFun v) y0
    map_add := fun v1 v2 => by rw [BoundedLinearMap.dual_map_add, VecSpace.add_smul]
    map_smul := fun a v => by rw [BoundedLinearMap.dual_map_smul, ← VecSpace.mul_smul]
    bound := ⟨BoundedLinearMap.opNorm g * NormedSpace.norm y0,
              R.mul_nonneg (BoundedLinearMap.opNorm_nonneg g) (NormedSpace.norm_nonneg y0),
              fun v => by
                rw [NormedSpace.norm_smul, R.mul_comm (BoundedLinearMap.opNorm g), R.mul_assoc]
                rw [R.mul_comm (R.abs (g.toFun v))]
                exact R.mul_le_mul_of_nonneg_left (NormedSpace.norm_nonneg y0) (BoundedLinearMap.le_opNorm g v)⟩
  }
  refine ⟨S, ⟨1, fun _ => g, fun _ => y0, fun v => ?_⟩, fun _ => rfl⟩
  rw [vecFinSum, vecFinSum, vzero_add]

-- Helper 6: Evaluation of a finite sum of dual functionals at a vector
theorem vecFinSum_dual_apply {X : Type} [NormedSpace X] (m : Nat)
    (fs : Nat → BoundedLinearMap.Dual X) (v : X) :
    (vecFinSum m fs).toFun v = R.finSum m (fun r => (fs r).toFun v) := by
  induction m with
  | zero => rfl
  | succ k ih =>
    show (vecFinSum k fs).toFun v + (fs k).toFun v = R.finSum k (fun r => (fs r).toFun v) + (fs k).toFun v
    rw [ih]

-- ============================================================================
-- THEOREM 2: DUAL p-AP IMPLIES p-AP (CHOI & KIM 2010, SELF-CONTAINED PROOF)
-- ============================================================================

theorem dual_pAP_implies_pAP
    {X : Type} [BanachSpace X] {p : R} (hp : 1 < p)
    (hdual : HasPAP (BoundedLinearMap.Dual X) p) :
    HasPAP X p := by
  have hppos := p_pos hp
  have hqpos := pConj_pos hp
  have hpne : p ≠ 0 := fun h => R.lt_irrefl 0 (h ▸ hppos)
  have hqne : pConj p ≠ 0 := fun h => R.lt_irrefl 0 (h ▸ hqpos)
  have hpq := inv_p_add_inv_pConj hp
  intro K hK eps heps
  rcases hK with ⟨x, hx, hKsub⟩
  let x_lpu : Lpu X p hp := Lpu.ofLpSeq hp hx
  -- Proof by contradiction: assume no finite-rank operator approximates K within eps!
  apply Classical.byContradiction
  intro hno
  -- Step 1: Subspace W = { S ∘ x_lpu | S finite-rank } in Lpu X p hp
  let W : Subspace (Lpu X p hp) := {
    mem := fun w => ∃ S : BoundedLinearMap X X, IsFiniteRank S ∧ w = Lpu.mapBLM S x_lpu
    zero_mem := ⟨BoundedLinearMap.blmZero, isFiniteRank_zero, Lpu.ext fun _ => rfl⟩
    add_mem := by
      rintro w1 w2 ⟨S1, hS1, rfl⟩ ⟨S2, hS2, rfl⟩
      exact ⟨BoundedLinearMap.blmAdd S1 S2, isFiniteRank_add hS1 hS2, Lpu.ext fun _ => rfl⟩
    smul_mem := by
      rintro c w ⟨S, hS, rfl⟩
      exact ⟨BoundedLinearMap.blmSmul c S, isFiniteRank_smul c hS, Lpu.ext fun _ => rfl⟩
  }
  have hdist : ∀ w, W.mem w → eps ≤ NormedSpace.norm (vsub x_lpu w) := by
    rintro w ⟨S, hS, rfl⟩
    rcases R.le_total eps (Lpu.norm (vsub x_lpu (Lpu.mapBLM S x_lpu))) with hge | hle
    · exact hge
    · exfalso; apply hno
      exact ⟨S, hS, fun y hy => R.le_trans (pCo_sub_norm_le hp S hx (hKsub y hy)) hle⟩
  -- Step 2: Hahn-Banach separation gives φ ∈ (Lpu X p hp)* with ‖φ‖ ≤ 1, φ|_W = 0, φ(x_lpu) ≥ eps!
  rcases hahn_banach_sep W x_lpu eps heps hdist with ⟨φ, hφ_norm, hφ_W, hφ_x⟩
  -- Step 3: Nuclear representation of φ via Lemma 5C.3 (lpu_dual_rep)!
  rcases lpu_dual_rep φ hφ_norm with ⟨z, B, xs, hxs_bdd, hz_spec, hxs_sum6, hφ_rep⟩
  -- Step 4: Rescale (z_j, xs_j) into (tilde_z_j, tilde_xs_j) with zero negative exponents!
  let q := pConj p
  let tilde_xs : Nat → BoundedLinearMap.Dual X := fun j =>
    @dite _ (BoundedLinearMap.opNorm (xs j) = 0) (Classical.propDecidable _)
      (fun _ => VecSpace.zero)
      (fun _ => VecSpace.smul (R.rpow (R.inv (BoundedLinearMap.opNorm (xs j))) (R.inv q)) (xs j))
  let tilde_z : Nat → Nat → R := fun j n => R.rpow (BoundedLinearMap.opNorm (xs j)) (R.inv q) * z j n
  -- Identity 4a: opNorm (tilde_xs j) = (opNorm (xs j))^{1/p}, so (opNorm (tilde_xs j))^p = opNorm (xs j)!
  have htilde_norm : ∀ j, R.rpow (BoundedLinearMap.opNorm (tilde_xs j)) p = BoundedLinearMap.opNorm (xs j) := by
    intro j
    let nj := BoundedLinearMap.opNorm (xs j)
    have hnj_nn : 0 ≤ nj := BoundedLinearMap.opNorm_nonneg (xs j)
    rcases Classical.em (nj = 0) with h0 | hne
    · have htx : tilde_xs j = VecSpace.zero := dite_eq_left h0
      rw [htx]
      have h0n : BoundedLinearMap.opNorm (VecSpace.zero : BoundedLinearMap.Dual X) = 0 :=
        norm_zero (X := BoundedLinearMap.Dual X)
      rw [h0n, R.rpow_zero_base]; exact h0.symm
    · have hnj_pos : 0 < nj := by rcases hnj_nn with hlt | heq; exact hlt; exact False.elim (hne heq.symm)
      have htx : tilde_xs j = VecSpace.smul (R.rpow (R.inv nj) (R.inv q)) (xs j) := dite_eq_right hne
      have h1 : BoundedLinearMap.opNorm (tilde_xs j) = R.rpow (R.inv nj) (R.inv q) * nj := by
        rw [htx]
        show NormedSpace.norm (VecSpace.smul (R.rpow (R.inv nj) (R.inv q)) (xs j)) = _
        rw [NormedSpace.norm_smul, R.abs_of_nonneg (R.rpow_nonneg (R.inv_pos hqpos))]
        rfl
      have h2 : R.rpow (R.inv nj) (R.inv q) * nj = R.rpow nj (R.inv p) := by
        have hqpow_pos : 0 < R.rpow nj (R.inv q) := R.rpow_pos hnj_pos (R.inv_pos hqpos)
        have hqpow_ne : R.rpow nj (R.inv q) ≠ 0 := fun h => R.lt_irrefl 0 (h ▸ hqpow_pos)
        have hmul : (R.rpow (R.inv nj) (R.inv q) * nj) * R.rpow nj (R.inv q) =
                    R.rpow nj (R.inv p) * R.rpow nj (R.inv q) := by
          calc (R.rpow (R.inv nj) (R.inv q) * nj) * R.rpow nj (R.inv q)
              = (R.rpow (R.inv nj) (R.inv q) * R.rpow nj (R.inv q)) * nj := by
                rw [R.mul_assoc, R.mul_comm nj, ← R.mul_assoc]
            _ = R.rpow (R.inv nj * nj) (R.inv q) * nj := by
                rw [R.rpow_mul_base (R.le_of_lt (R.inv_pos hnj_pos)) hnj_nn (R.inv_pos hqpos)]
            _ = nj := by rw [R.inv_mul_cancel hne, R.rpow_one_base (R.inv_pos hqpos), R.one_mul]
            _ = R.rpow nj 1 := (R.rpow_one_exp hnj_nn).symm
            _ = R.rpow nj (R.inv p + R.inv q) := by rw [hpq]
            _ = R.rpow nj (R.inv p) * R.rpow nj (R.inv q) :=
                R.rpow_add hnj_pos (R.inv_pos hppos) (R.inv_pos hqpos)
        calc R.rpow (R.inv nj) (R.inv q) * nj
            = ((R.rpow (R.inv nj) (R.inv q) * nj) * R.rpow nj (R.inv q)) * R.inv (R.rpow nj (R.inv q)) := by
              rw [R.mul_assoc, R.mul_inv_cancel hqpow_ne, R.mul_one]
          _ = (R.rpow nj (R.inv p) * R.rpow nj (R.inv q)) * R.inv (R.rpow nj (R.inv q)) := by rw [hmul]
          _ = R.rpow nj (R.inv p) := by rw [R.mul_assoc, R.mul_inv_cancel hqpow_ne, R.mul_one]
      rw [h1, h2, R.rpow_mul_exp hnj_nn (R.inv_pos hppos) hppos, R.inv_mul_cancel hpne, R.rpow_one_exp hnj_nn]
  have htilde_lp : IsLpSeq p tilde_xs := by
    refine ⟨fun _ => R.rpow_nonneg hppos, (1 + 1) * (1 + 1 + 1), fun n => ?_⟩
    change R.finSum n (fun j => R.rpow (BoundedLinearMap.opNorm (tilde_xs j)) p) ≤ _
    rw [R.finSum_congr n (g := fun j => BoundedLinearMap.opNorm (xs j)) (fun j _ => htilde_norm j)]
    exact R.le_trans (R.finSum_le_tsumNonneg hxs_bdd n) hxs_sum6
  -- Identity 4b: tilde_z j n • tilde_xs j = z j n • xs j!
  have htilde_smul : ∀ j n, VecSpace.smul (tilde_z j n) (tilde_xs j) = VecSpace.smul (z j n) (xs j) := by
    intro j n
    let nj := BoundedLinearMap.opNorm (xs j)
    have hnj_nn : 0 ≤ nj := BoundedLinearMap.opNorm_nonneg (xs j)
    rcases Classical.em (nj = 0) with h0 | hne
    · have hxs0 : xs j = VecSpace.zero := (NormedSpace.norm_eq_zero (xs j)).mp h0
      have htx : tilde_xs j = VecSpace.zero := dite_eq_left h0
      rw [htx, hxs0, vsmul_zero, vsmul_zero]
    · have hnj_pos : 0 < nj := by rcases hnj_nn with hlt | heq; exact hlt; exact False.elim (hne heq.symm)
      have htx : tilde_xs j = VecSpace.smul (R.rpow (R.inv nj) (R.inv q)) (xs j) := dite_eq_right hne
      rw [htx, ← VecSpace.mul_smul]
      congr 1
      show (R.rpow nj (R.inv q) * z j n) * R.rpow (R.inv nj) (R.inv q) = z j n
      calc (R.rpow nj (R.inv q) * z j n) * R.rpow (R.inv nj) (R.inv q)
          = (R.rpow nj (R.inv q) * R.rpow (R.inv nj) (R.inv q)) * z j n := by
            rw [R.mul_assoc, R.mul_comm (z j n), ← R.mul_assoc]
        _ = R.rpow (nj * R.inv nj) (R.inv q) * z j n := by
            rw [R.rpow_mul_base hnj_nn (R.le_of_lt (R.inv_pos hnj_pos)) (R.inv_pos hqpos)]
        _ = z j n := by rw [R.mul_inv_cancel hne, R.rpow_one_base (R.inv_pos hqpos), R.one_mul]
  -- Identity 4c: |tilde_z j n|^q = opNorm (xs j) * |z j n|^q!
  have htilde_z_pow : ∀ j n, R.rpow (R.abs (tilde_z j n)) q = BoundedLinearMap.opNorm (xs j) * R.rpow (R.abs (z j n)) q := by
    intro j n
    show R.rpow (R.abs (R.rpow (BoundedLinearMap.opNorm (xs j)) (R.inv q) * z j n)) q = _
    rw [R.abs_mul, R.abs_of_nonneg (R.rpow_nonneg (R.inv_pos hqpos)),
        R.rpow_mul_base (R.rpow_nonneg (R.inv_pos hqpos)) (R.abs_nonneg _) hqpos,
        R.rpow_mul_exp (BoundedLinearMap.opNorm_nonneg (xs j)) (R.inv_pos hqpos) hqpos,
        R.inv_mul_cancel hqne, R.rpow_one_exp (BoundedLinearMap.opNorm_nonneg (xs j))]
  -- Step 5: Apply HasPAP (Dual X) p to L = pCo p tilde_xs with small δ > 0!
  let C6 := R.rpow ((1 + 1) * (1 + 1 + 1)) (R.inv q)
  let Cx := R.rpow (R.tsumNonneg _ hx) (R.inv p)
  have hC6_nn : 0 ≤ C6 := R.rpow_nonneg (R.inv_pos hqpos)
  have hCx_nn : 0 ≤ Cx := R.rpow_nonneg (R.inv_pos hppos)
  have hden_pos : 0 < C6 * Cx + 1 := by
    have h := R.add_lt_add_left (C6 * Cx) R.zero_lt_one; rw [R.add_zero] at h
    exact R.lt_of_le_of_lt (R.mul_nonneg hC6_nn hCx_nn) h
  let δ := eps * R.inv (C6 * Cx + 1)
  have hδ_pos : 0 < δ := R.mul_pos heps (R.inv_pos hden_pos)
  have hδ_lt : δ * (C6 * Cx) < eps := by
    have h1 : δ * (C6 * Cx) < δ * (C6 * Cx + 1) :=
      R.mul_lt_mul_of_pos_left hδ_pos (by have := R.add_lt_add_left (C6 * Cx) R.zero_lt_one; rwa [R.add_zero] at this)
    have hne : C6 * Cx + 1 ≠ 0 := fun h => R.lt_irrefl 0 (h ▸ hden_pos)
    have h2 : δ * (C6 * Cx + 1) = eps := by
      show (eps * R.inv (C6 * Cx + 1)) * (C6 * Cx + 1) = eps
      rw [R.mul_assoc, R.inv_mul_cancel hne, R.mul_one]
    rwa [h2] at h1
  rcases hdual (pCo p tilde_xs) ⟨tilde_xs, htilde_lp, fun _ h => h⟩ δ hδ_pos with ⟨R_op, hR_fin, hR_approx⟩
  -- Step 6: Prove HasSum (fun j => finSum (B j) (fun n => z j n * (R_op (xs j))(x n))) 0!
  have hR_zero : HasSum (fun j => R.finSum (B j) (fun n => z j n * (R_op.toFun (xs j)).toFun (x n))) 0 := by
    rcases hR_fin with ⟨m, ξ, w, hR_eq⟩
    let a : Nat → Nat → R := fun r j => R.finSum (B j) (fun n => z j n * (w r).toFun (x n))
    have ha_bd : ∀ r j, R.abs (a r j) ≤ BoundedLinearMap.opNorm (w r) * R.rpow (R.tsumNonneg _ hx) (R.inv p) := by
      intro r j
      have h1 := R.abs_finSum (B j) (fun n => z j n * (w r).toFun (x n))
      have h2 : R.finSum (B j) (fun n => R.abs (z j n * (w r).toFun (x n))) ≤
                R.finSum (B j) (fun n => R.abs (z j n) * (BoundedLinearMap.opNorm (w r) * NormedSpace.norm (x n))) :=
        R.finSum_le_finSum (B j) fun n _ => by
          rw [R.abs_mul]
          exact R.mul_le_mul_of_nonneg_left (R.abs_nonneg _) (BoundedLinearMap.le_opNorm (w r) (x n))
      have h3 : R.finSum (B j) (fun n => R.abs (z j n) * (BoundedLinearMap.opNorm (w r) * NormedSpace.norm (x n))) =
                BoundedLinearMap.opNorm (w r) * R.finSum (B j) (fun n => R.abs (z j n) * NormedSpace.norm (x n)) := by
        rw [← R.finSum_mul_left]
        exact R.finSum_congr (B j) fun n _ => by rw [R.mul_comm (R.abs (z j n)), R.mul_assoc, R.mul_comm (NormedSpace.norm (x n))]
      have h4 := R.holder_fin (B j) (fun n => R.abs (z j n)) (fun n => NormedSpace.norm (x n)) q p
        hqpos hppos (by rw [R.add_comm]; exact hpq) (fun _ _ => R.abs_nonneg _) (fun _ _ => NormedSpace.norm_nonneg _)
      have hz1 : R.rpow (R.finSum (B j) (fun n => R.rpow (R.abs (z j n)) q)) (R.inv q) ≤ 1 := by
        have hr := R.rpow_le_rpow_base (R.finSum_nonneg (B j) fun _ _ => R.rpow_nonneg hqpos) ((hz_spec j).1 (B j)) (R.inv_pos hqpos)
        rwa [R.rpow_one_base (R.inv_pos hqpos)] at hr
      have hx1 : R.rpow (R.finSum (B j) (fun n => R.rpow (NormedSpace.norm (x n)) p)) (R.inv p) ≤ Cx :=
        R.rpow_le_rpow_base (R.finSum_nonneg (B j) fun _ _ => R.rpow_nonneg hppos) (R.finSum_le_tsumNonneg hx (B j)) (R.inv_pos hppos)
      have hmul := R.mul_le_mul hz1 hx1 (R.rpow_nonneg (R.inv_pos hppos)) (R.le_of_lt R.zero_lt_one)
      rw [R.one_mul] at hmul
      exact R.le_trans h1 (R.le_trans h2 (by rw [h3]; exact R.mul_le_mul_of_nonneg_left (BoundedLinearMap.opNorm_nonneg (w r)) (R.le_trans h4 hmul)))
    -- For each r < m, series ∑_j (a r j) • xs j converges absolutely in Dual X to v_r = 0!
    have hξ_zero : ∀ r, r < m → HasSum (fun j => (ξ r).toFun (VecSpace.smul (a r j) (xs j))) 0 := by
      intro r _
      have habs : R.BoundedNonneg (fun j => NormedSpace.norm (VecSpace.smul (a r j) (xs j))) := by
        refine ⟨fun _ => NormedSpace.norm_nonneg _, (BoundedLinearMap.opNorm (w r) * Cx) * ((1 + 1) * (1 + 1 + 1)), fun n => ?_⟩
        have hle : R.finSum n (fun j => NormedSpace.norm (VecSpace.smul (a r j) (xs j))) ≤
                   (BoundedLinearMap.opNorm (w r) * Cx) * R.finSum n (fun j => BoundedLinearMap.opNorm (xs j)) := by
          rw [← R.finSum_mul_left]
          exact R.finSum_le_finSum n fun j _ => by
            rw [NormedSpace.norm_smul]
            exact R.mul_le_mul_of_nonneg_right (BoundedLinearMap.opNorm_nonneg (xs j)) (ha_bd r j)
        exact R.le_trans hle (R.mul_le_mul_of_nonneg_left (R.mul_nonneg (BoundedLinearMap.opNorm_nonneg (w r)) hCx_nn)
          (R.le_trans (R.finSum_le_tsumNonneg hxs_bdd n) hxs_sum6))
      rcases abs_summable_hasSum (fun j => VecSpace.smul (a r j) (xs j)) habs with ⟨vr, hvr⟩
      have hvr0 : vr = VecSpace.zero := by
        apply BoundedLinearMap.ext; intro y0
        -- Evaluation at y0 is a bounded linear functional on Dual X!
        let ev : BoundedLinearMap.Dual (BoundedLinearMap.Dual X) := {
          toFun := fun f => f.toFun y0
          map_add := fun _ _ => rfl
          map_smul := fun _ _ => rfl
          bound := ⟨NormedSpace.norm y0, NormedSpace.norm_nonneg y0, fun f => by
            rw [R.mul_comm]; exact BoundedLinearMap.le_opNorm f y0⟩
        }
        have hev1 : HasSum (fun j => a r j * (xs j).toFun y0) (vr.toFun y0) := blm_hasSum ev hvr
        -- Rank-1 operator S(v) = (w r)(v) • y0 is in W, so φ(S ∘ x_lpu) = 0!
        rcases isFiniteRank_rankOne (w r) y0 with ⟨S1, hS1_fin, hS1_eq⟩
        have hφ0 : φ.toFun (Lpu.mapBLM S1 x_lpu) = 0 := hφ_W _ ⟨S1, hS1_fin, rfl⟩
        have hev2 := hφ_rep (Lpu.mapBLM S1 x_lpu)
        rw [hφ0] at hev2
        have hterm_eq : (fun j => R.finSum (B j) (fun n => z j n * (xs j).toFun ((Lpu.mapBLM S1 x_lpu).val n))) =
                        (fun j => a r j * (xs j).toFun y0) := by
          funext j
          dsimp only [a]
          rw [R.mul_comm _ ((xs j).toFun y0), ← R.finSum_mul_left]
          exact R.finSum_congr (B j) fun n _ => by
            show z j n * (xs j).toFun (S1.toFun (x n)) = (xs j).toFun y0 * (z j n * (w r).toFun (x n))
            rw [hS1_eq (x n), BoundedLinearMap.dual_map_smul]
            rw [R.mul_comm ((xs j).toFun y0), R.mul_assoc, R.mul_comm ((w r).toFun (x n))]
        rw [hterm_eq] at hev2
        exact hasSum_unique hev1 hev2
      have hξsum := blm_hasSum (ξ r) hvr
      rw [hvr0, BoundedLinearMap.dual_map_zero] at hξsum
      exact hξsum
    have hsum_m := hasSum_finSum_zero m (fun r j => (ξ r).toFun (VecSpace.smul (a r j) (xs j))) hξ_zero
    have hfun_eq : (fun j => R.finSum m (fun r => (ξ r).toFun (VecSpace.smul (a r j) (xs j)))) =
                   (fun j => R.finSum (B j) (fun n => z j n * (R_op.toFun (xs j)).toFun (x n))) := by
      funext j
      have h1 : R.finSum (B j) (fun n => z j n * (R_op.toFun (xs j)).toFun (x n)) =
                R.finSum (B j) (fun n => R.finSum m (fun r => z j n * ((ξ r).toFun (xs j) * (w r).toFun (x n)))) :=
        R.finSum_congr (B j) fun n _ => by
          rw [hR_eq (xs j), vecFinSum_dual_apply, ← R.finSum_mul_left]
          exact R.finSum_congr m fun r _ => rfl
      rw [h1, finSum_swap (B j) m]
      exact R.finSum_congr m fun r _ => by
        rw [BoundedLinearMap.dual_map_smul, R.mul_comm (a r j)]
        dsimp only [a]
        rw [← R.finSum_mul_left]
        exact R.finSum_congr (B j) fun n _ => by
          rw [R.mul_comm ((ξ r).toFun (xs j)), R.mul_assoc, R.mul_comm ((w r).toFun (x n))]
    rwa [← hfun_eq]
  -- Step 7: Subtract Step 6 from hφ_rep x_lpu and bound every finite partial sum by δ * C6 * Cx!
  let D_op : BoundedLinearMap (BoundedLinearMap.Dual X) (BoundedLinearMap.Dual X) :=
    vsub (BoundedLinearMap.id (BoundedLinearMap.Dual X)) R_op
  have hD_sum : HasSum (fun j => R.finSum (B j) (fun n => z j n * (D_op.toFun (xs j)).toFun (x n))) (φ.toFun x_lpu) := by
    have hsub := hasSum_sub_R (hφ_rep x_lpu) hR_zero
    rw [R.sub_eq_add_neg, R.neg_zero, R.add_zero] at hsub
    have heq : (fun j => R.finSum (B j) (fun n => z j n * (xs j).toFun (x_lpu.val n)) -
                         R.finSum (B j) (fun n => z j n * (R_op.toFun (xs j)).toFun (x n))) =
               (fun j => R.finSum (B j) (fun n => z j n * (D_op.toFun (xs j)).toFun (x n))) := by
      funext j
      rw [R.sub_eq_add_neg, show -R.finSum (B j) (fun n => z j n * (R_op.toFun (xs j)).toFun (x n)) =
                              R.finSum (B j) (fun n => -(z j n * (R_op.toFun (xs j)).toFun (x n))) by
            induction (B j) with
            | zero => exact R.neg_zero
            | succ k ih => rw [R.finSum, R.finSum, R.neg_add_distrib, ih],
          ← R.finSum_add]
      exact R.finSum_congr (B j) fun n _ => by
        show z j n * (xs j).toFun (x n) + -(z j n * (R_op.toFun (xs j)).toFun (x n)) =
             z j n * ((xs j).toFun (x n) + -(R_op.toFun (xs j)).toFun (x n))
        rw [R.left_distrib, R.mul_neg]
    rwa [← heq]
  have hφ_le : R.abs (φ.toFun x_lpu) ≤ δ * (C6 * Cx) := by
    apply hasSum_norm_le hD_sum
    intro J
    have hvec_eq : ∀ k (f : Nat → R), vecFinSum k f = R.finSum k f := fun k f => by
      induction k with
      | zero => rfl
      | succ r ih => show vecFinSum r f + f r = R.finSum r f + f r; rw [ih]
    show R.abs (vecFinSum J _) ≤ δ * (C6 * Cx)
    rw [hvec_eq]
    -- Find M ≥ B j for all j < J
    have hexM : ∃ M : Nat, ∀ j, j < J → B j ≤ M := by
      induction J with
      | zero => exact ⟨0, fun _ h => by omega⟩
      | succ k ih =>
        rcases ih with ⟨M, hM⟩
        exact ⟨Nat.max M (B k), fun j hj => by
          by_cases hjk : j < k
          · exact Nat.le_trans (hM j hjk) (Nat.le_max_left _ _)
          · have heq : j = k := by omega
            rw [heq]; exact Nat.le_max_right _ _⟩
    rcases hexM with ⟨M, hM⟩
    -- Rewrite terms using tilde_z and tilde_xs, extend inner sum from B j to M, and swap!
    have hrew : R.finSum J (fun j => R.finSum (B j) (fun n => z j n * (D_op.toFun (xs j)).toFun (x n))) =
                R.finSum M (fun n => R.finSum J (fun j => tilde_z j n * (D_op.toFun (tilde_xs j)).toFun (x n))) := by
      rw [← finSum_swap J M]
      apply R.finSum_congr J; intro j hj
      have hBM : B j ≤ M := hM j hj
      have hterm : ∀ n, z j n * (D_op.toFun (xs j)).toFun (x n) =
                        tilde_z j n * (D_op.toFun (tilde_xs j)).toFun (x n) := fun n => by
        have h1 : (D_op.toFun (VecSpace.smul (tilde_z j n) (tilde_xs j))).toFun (x n) =
                  (D_op.toFun (VecSpace.smul (z j n) (xs j))).toFun (x n) := by rw [htilde_smul j n]
        rw [D_op.map_smul, D_op.map_smul] at h1
        exact h1.symm
      rw [R.finSum_congr (B j) (fun n _ => hterm n)]
      have hd : M = B j + (M - B j) := by omega
      rw [hd, finSum_split (B j) (M - B j)]
      have htail0 : R.finSum (M - B j) (fun i => tilde_z j (B j + i) * (D_op.toFun (tilde_xs j)).toFun (x (B j + i))) = 0 := by
        rw [R.finSum_congr (M - B j) (g := fun _ => 0) (fun i _ => by
          dsimp only [tilde_z]; rw [(hz_spec j).2 (B j + i) (by omega), R.mul_zero, R.zero_mul]), R.finSum_const_zero]
      rw [htail0, R.add_zero]
    rw [hrew]
    -- For each n < M, define β n := (∑_{j < J} |tilde_z j n|^q)^{1/q} and bound inner sum by δ * β n * ‖x n‖!
    let β : Nat → R := fun n => R.rpow (R.finSum J (fun j => R.rpow (R.abs (tilde_z j n)) q)) (R.inv q)
    have hβ_nn : ∀ n, 0 ≤ β n := fun _ => R.rpow_nonneg (R.inv_pos hqpos)
    have hinner : ∀ n, R.abs (R.finSum J (fun j => tilde_z j n * (D_op.toFun (tilde_xs j)).toFun (x n))) ≤
                       δ * (β n * NormedSpace.norm (x n)) := by
      intro n
      rcases hβ_nn n with hβpos | hβ0
      · have hβne : β n ≠ 0 := fun h => R.lt_irrefl 0 (h ▸ hβpos)
        let α : Nat → R := fun j => if j < J then tilde_z j n * R.inv (β n) else 0
        have hα_ball : InLpBall q α := fun k => by
          have hle1 : R.finSum k (fun j => R.rpow (R.abs (α j)) q) ≤
                      R.finSum J (fun j => R.rpow (R.abs (tilde_z j n * R.inv (β n))) q) := by
            by_cases hk : k ≤ J
            · have hd : J = k + (J - k) := by omega
              rw [hd, finSum_split k (J - k)]
              have h1 : R.finSum k (fun j => R.rpow (R.abs (α j)) q) =
                        R.finSum k (fun j => R.rpow (R.abs (tilde_z j n * R.inv (β n))) q) :=
                R.finSum_congr k fun j hj => by dsimp only [α]; rw [ite_eq_left (by omega)]
              rw [h1]
              have h2 := R.add_le_add_left (R.finSum k (fun j => R.rpow (R.abs (tilde_z j n * R.inv (β n))) q))
                (R.finSum_nonneg (J - k) (f := fun i => R.rpow (R.abs (tilde_z (k + i) n * R.inv (β n))) q) (fun _ _ => R.rpow_nonneg hqpos))
              rwa [R.add_zero] at h2
            · have hd : k = J + (k - J) := by omega
              rw [hd, finSum_split J (k - J)]
              have h1 : R.finSum J (fun j => R.rpow (R.abs (α j)) q) =
                        R.finSum J (fun j => R.rpow (R.abs (tilde_z j n * R.inv (β n))) q) :=
                R.finSum_congr J fun j hj => by dsimp only [α]; rw [ite_eq_left hj]
              have h2 : R.finSum (k - J) (fun i => R.rpow (R.abs (α (J + i))) q) = 0 := by
                rw [R.finSum_congr (k - J) (g := fun _ => 0) (fun i _ => by
                  dsimp only [α]; rw [ite_eq_right (by omega), R.abs_zero, R.rpow_zero_base]), R.finSum_const_zero]
              rw [h1, h2, R.add_zero]; exact R.le_refl _
          have hfactor : R.finSum J (fun j => R.rpow (R.abs (tilde_z j n * R.inv (β n))) q) =
                         R.rpow (R.inv (β n)) q * R.finSum J (fun j => R.rpow (R.abs (tilde_z j n)) q) := by
            rw [← R.finSum_mul_left]
            exact R.finSum_congr J fun j _ => by
              rw [R.abs_mul, R.abs_of_nonneg (R.le_of_lt (R.inv_pos hβpos)),
                  R.rpow_mul_base (R.abs_nonneg _) (R.le_of_lt (R.inv_pos hβpos)) hqpos, R.mul_comm]
          have hβq : R.rpow (β n) q = R.finSum J (fun j => R.rpow (R.abs (tilde_z j n)) q) := by
            show R.rpow (R.rpow (R.finSum J (fun j => R.rpow (R.abs (tilde_z j n)) q)) (R.inv q)) q = _
            rw [R.rpow_mul_exp (R.finSum_nonneg J fun _ _ => R.rpow_nonneg hqpos) (R.inv_pos hqpos) hqpos,
                R.inv_mul_cancel hqne, R.rpow_one_exp (R.finSum_nonneg J fun _ _ => R.rpow_nonneg hqpos)]
          rw [hfactor, ← hβq, ← R.rpow_mul_base (R.le_of_lt (R.inv_pos hβpos)) (R.le_of_lt hβpos) hqpos,
              R.inv_mul_cancel hβne, R.rpow_one_base hqpos] at hle1
          exact hle1
        let un : BoundedLinearMap.Dual X := vecFinSum J (fun j => VecSpace.smul (α j) (tilde_xs j))
        have hun_mem : pCo p tilde_xs un :=
          ⟨α, hα_ball, hasSum_finite J (fun j => VecSpace.smul (α j) (tilde_xs j)) fun j hj => by
            dsimp only [α]; rw [ite_eq_right (by omega), vzero_smul]⟩
        have hDun : BoundedLinearMap.opNorm (D_op.toFun un) ≤ δ := hR_approx un hun_mem
        have hsum_eq : R.finSum J (fun j => tilde_z j n * (D_op.toFun (tilde_xs j)).toFun (x n)) =
                       β n * (D_op.toFun un).toFun (x n) := by
          rw [BoundedLinearMap.map_vecFinSum D_op J, vecFinSum_dual_apply, ← R.finSum_mul_left]
          exact R.finSum_congr J fun j hj => by
            rw [D_op.map_smul]
            show tilde_z j n * (D_op.toFun (tilde_xs j)).toFun (x n) =
                 β n * (α j * (D_op.toFun (tilde_xs j)).toFun (x n))
            have hαj : α j = tilde_z j n * R.inv (β n) := ite_eq_left hj
            rw [hαj]
            calc tilde_z j n * (D_op.toFun (tilde_xs j)).toFun (x n)
                = ((β n * R.inv (β n)) * tilde_z j n) * (D_op.toFun (tilde_xs j)).toFun (x n) := by
                  rw [R.mul_inv_cancel hβne, R.one_mul]
              _ = β n * ((tilde_z j n * R.inv (β n)) * (D_op.toFun (tilde_xs j)).toFun (x n)) := by
                  rw [R.mul_assoc (β n), R.mul_comm (R.inv (β n)) (tilde_z j n), R.mul_assoc]
        rw [hsum_eq, R.abs_mul, R.abs_of_nonneg (R.le_of_lt hβpos)]
        have h1 := BoundedLinearMap.le_opNorm (D_op.toFun un) (x n)
        have h2 := R.mul_le_mul_of_nonneg_right (NormedSpace.norm_nonneg (x n)) hDun
        have h3 := R.mul_le_mul_of_nonneg_left (R.le_of_lt hβpos) (R.le_trans h1 h2)
        rwa [← R.mul_assoc, R.mul_comm (β n) δ, R.mul_assoc] at h3
      · -- β n = 0 implies every tilde_z j n = 0 for j < J!
        have hsum0 : R.finSum J (fun j => R.rpow (R.abs (tilde_z j n)) q) = 0 := by
          have hβq : R.rpow (β n) q = R.finSum J (fun j => R.rpow (R.abs (tilde_z j n)) q) := by
            show R.rpow (R.rpow (R.finSum J (fun j => R.rpow (R.abs (tilde_z j n)) q)) (R.inv q)) q = _
            rw [R.rpow_mul_exp (R.finSum_nonneg J fun _ _ => R.rpow_nonneg hqpos) (R.inv_pos hqpos) hqpos,
                R.inv_mul_cancel hqne, R.rpow_one_exp (R.finSum_nonneg J fun _ _ => R.rpow_nonneg hqpos)]
          rw [← hβq, ← hβ0, R.rpow_zero_base]
        have hzero : R.finSum J (fun j => tilde_z j n * (D_op.toFun (tilde_xs j)).toFun (x n)) = 0 := by
          rw [R.finSum_congr J (g := fun _ => 0) (fun j hj => by
            have hle := R.finSum_term_le J (f := fun j => R.rpow (R.abs (tilde_z j n)) q)
              (fun _ _ => R.rpow_nonneg hqpos) hj
            rw [hsum0] at hle
            have htz0 : tilde_z j n = 0 := by
              apply Classical.byContradiction; intro hne
              have habs_pos : 0 < R.abs (tilde_z j n) := by
                rcases R.lt_trichotomy (tilde_z j n) 0 with hlt | heq0 | hgt
                · rw [R.abs_of_neg hlt]; have := R.neg_lt_neg hlt; rwa [R.neg_zero] at this
                · exact False.elim (hne heq0)
                · rw [R.abs_of_nonneg (R.le_of_lt hgt)]; exact hgt
              exact R.not_lt_of_le hle (R.rpow_pos habs_pos hqpos)
            rw [htz0, R.zero_mul]), R.finSum_const_zero]
        rw [hzero, R.abs_zero]
        exact R.mul_nonneg (R.le_of_lt hδ_pos) (R.mul_nonneg (hβ_nn n) (NormedSpace.norm_nonneg (x n)))
    -- Sum over n < M and apply Hölder!
    have htri := R.abs_finSum M (fun n => R.finSum J (fun j => tilde_z j n * (D_op.toFun (tilde_xs j)).toFun (x n)))
    have hsum_le : R.finSum M (fun n => R.abs (R.finSum J (fun j => tilde_z j n * (D_op.toFun (tilde_xs j)).toFun (x n)))) ≤
                   δ * R.finSum M (fun n => β n * NormedSpace.norm (x n)) := by
      rw [← R.finSum_mul_left]
      exact R.finSum_le_finSum M fun n _ => hinner n
    have hhol := R.holder_fin M β (fun n => NormedSpace.norm (x n)) q p hqpos hppos
      (by rw [R.add_comm]; exact hpq) (fun n _ => hβ_nn n) (fun n _ => NormedSpace.norm_nonneg (x n))
    have hβ_sum : R.finSum M (fun n => R.rpow (β n) q) ≤ (1 + 1) * (1 + 1 + 1) := by
      have heq1 : R.finSum M (fun n => R.rpow (β n) q) =
                  R.finSum M (fun n => R.finSum J (fun j => BoundedLinearMap.opNorm (xs j) * R.rpow (R.abs (z j n)) q)) :=
        R.finSum_congr M fun n _ => by
          show R.rpow (R.rpow (R.finSum J (fun j => R.rpow (R.abs (tilde_z j n)) q)) (R.inv q)) q = _
          rw [R.rpow_mul_exp (R.finSum_nonneg J fun _ _ => R.rpow_nonneg hqpos) (R.inv_pos hqpos) hqpos,
              R.inv_mul_cancel hqne, R.rpow_one_exp (R.finSum_nonneg J fun _ _ => R.rpow_nonneg hqpos)]
          exact R.finSum_congr J fun j _ => htilde_z_pow j n
      rw [heq1, ← finSum_swap J M]
      have hle2 : R.finSum J (fun j => R.finSum M (fun n => BoundedLinearMap.opNorm (xs j) * R.rpow (R.abs (z j n)) q)) ≤
                  R.finSum J (fun j => BoundedLinearMap.opNorm (xs j)) :=
        R.finSum_le_finSum J fun j _ => by
          rw [R.finSum_mul_left]
          have h1 := R.mul_le_mul_of_nonneg_left (BoundedLinearMap.opNorm_nonneg (xs j)) ((hz_spec j).1 M)
          rwa [R.mul_one] at h1
      exact R.le_trans hle2 (R.le_trans (R.finSum_le_tsumNonneg hxs_bdd J) hxs_sum6)
    have hβC6 : R.rpow (R.finSum M (fun n => R.rpow (β n) q)) (R.inv q) ≤ C6 :=
      R.rpow_le_rpow_base (R.finSum_nonneg M fun _ _ => R.rpow_nonneg hqpos) hβ_sum (R.inv_pos hqpos)
    have hxCx : R.rpow (R.finSum M (fun n => R.rpow (NormedSpace.norm (x n)) p)) (R.inv p) ≤ Cx :=
      R.rpow_le_rpow_base (R.finSum_nonneg M fun _ _ => R.rpow_nonneg hppos) (R.finSum_le_tsumNonneg hx M) (R.inv_pos hppos)
    have hmul := R.mul_le_mul hβC6 hxCx (R.rpow_nonneg (R.inv_pos hppos)) hC6_nn
    exact R.le_trans htri (R.le_trans hsum_le (R.mul_le_mul_of_nonneg_left (R.le_of_lt hδ_pos) (R.le_trans hhol hmul)))
  -- Contradiction: eps ≤ φ(x_lpu) ≤ |φ(x_lpu)| ≤ δ * (C6 * Cx) < eps!
  exact R.not_lt_of_le (R.le_trans hφ_x (R.le_trans (R.le_abs _) hφ_le)) hδ_lt

-- ============================================================================
-- MAIN THEOREM: AFFIRMATIVE RESOLUTION OF PROBLEM 1 OF KIM & ZHENG (2020)
-- ============================================================================
-- Problem 1 (J. M. Kim & B. Zheng, Mathematics 2020, 8(7), 1117):
--   "Let 1 < q < p < ∞ and X be a Banach space.
--    If X* has the (∑ ℓ_p)_q-AP, does X have the p-AP?"
-- Answer: YES.

theorem kim_zheng_problem_1
    {X : Type} [BanachSpace X] {p q : R}
    (hq : 1 < q) (hqp : q < p) (π : NatPairBijection)
    (hdual : HasSumLpLqAP (BoundedLinearMap.Dual X) p q (R.lt_trans hq hqp) hq π) :
    HasPAP X p :=
  have hp : 1 < p := R.lt_trans hq hqp
  dual_pAP_implies_pAP hp (sumLpLq_AP_implies_pAP p q hp hq π (BoundedLinearMap.Dual X) hdual)

end KimZhengProblem1

#print axioms KimZhengProblem1.kim_zheng_problem_1
