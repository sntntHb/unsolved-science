/-!
# Resolution of Open Question 2 of Bénéteau–Centner (arXiv:2102.01725)

**Paper**: C. Bénéteau and R. Centner, *"A survey of optimal polynomial approximants,
applications to digital filter design, and related open problems"*, `arXiv:2102.01725` (2021).

**Open Question 2**:
> Given a cyclic function `f ∈ H^2_ω`, and given `ζ ∈ T`, is there a sector with vertex at `ζ`
> that is devoid of zeros of opas? More generally, are there regions or rays that the zeros avoid?

**Complete Resolution (Negative Answer in `H^2`)**:
1. (`opa_exists_unique`): For any `f ∈ H^2` with `f(0) ≠ 0` and any degree `n`, there exists a
   unique `n`-th optimal polynomial approximant `q_n` minimizing `‖q f - 1‖_{H^2}` over
   polynomials of degree `≤ n`.
2. (`opa_zeros_outside_closed_disk`): In the Hardy space `H^2` (weights `ω_k = 1`), for any
   `f ∈ H^2` with `f(0) ≠ 0`, every zero `z ∈ C` of every optimal polynomial approximant `q_n`
   satisfies `|z| > 1`. Thus the closed unit disk is always devoid of zeros.
3. (`dense_exterior_zeros_cyclic_H2`): There exists a cyclic function `f ∈ H^2` (in fact
   `f ∈ l^1 ⊂ H^2` with `f(0) = 1` and `1/f ∈ l^1`) such that the union of the zero sets of its
   optimal polynomial approximants `{q_n}` is **dense in the entire exterior `{z ∈ C : |z| > 1}`**.
4. (`no_zero_free_exterior_sector`): Consequently, for this cyclic `f ∈ H^2`, for every
   `ζ ∈ T` (`|ζ| = 1`) and every open sector with vertex at `ζ` intersecting `{|z| > 1}`,
   the sector is NOT devoid of zeros of OPAs.
5. (`outward_sector_meets_exterior`): Every outward open sector at `ζ ∈ T` (with direction
   `u ∈ T` satisfying `Re(u * conj ζ) > 0`, opening cosine `c < 1`, and radius `r0 > 0`)
   intersects `{z ∈ C : |z| > 1}`.
6. (`no_zero_free_exterior_open_region`): No nonempty open subset of `{z ∈ C : |z| > 1}` is
   devoid of zeros of OPAs of `1/f`.

Self-contained pure Lean 4 (`v4.36.0`, `Init`-only, zero external imports, standard axioms only).
-/

namespace Form20202

/-! ## Section 1: Rationals `Q` -/

structure QPre where
  num : Int
  den : Int
  den_pos : 0 < den

def QPre.equiv (a b : QPre) : Prop := a.num * b.den = b.num * a.den

theorem QPre.equiv_refl (a : QPre) : QPre.equiv a a := rfl
theorem QPre.equiv_symm {a b : QPre} (h : QPre.equiv a b) : QPre.equiv b a := h.symm
theorem QPre.equiv_trans {a b c : QPre} (h1 : QPre.equiv a b) (h2 : QPre.equiv b c) :
    QPre.equiv a c := by
  unfold QPre.equiv at *
  have hb : b.den ≠ 0 := by have := b.den_pos; omega
  exact Int.eq_of_mul_eq_mul_right hb (by grind)

instance QPre.setoid : Setoid QPre where
  r := QPre.equiv
  iseqv := ⟨QPre.equiv_refl, QPre.equiv_symm, QPre.equiv_trans⟩

def Q := Quotient QPre.setoid

def Q.mk (n d : Int) (hd : 0 < d) : Q := Quotient.mk QPre.setoid ⟨n, d, hd⟩
def Q.ofInt (n : Int) : Q := Q.mk n 1 (by omega)
def Q.ofNat (n : Nat) : Q := Q.ofInt (n : Int)
instance : OfNat Q n where ofNat := Q.ofNat n

def QPre.add (a b : QPre) : QPre := ⟨a.num * b.den + b.num * a.den, a.den * b.den, Int.mul_pos a.den_pos b.den_pos⟩
def QPre.neg (a : QPre) : QPre := ⟨-a.num, a.den, a.den_pos⟩
def QPre.mul (a b : QPre) : QPre := ⟨a.num * b.num, a.den * b.den, Int.mul_pos a.den_pos b.den_pos⟩
def QPre.le (a b : QPre) : Prop := a.num * b.den ≤ b.num * a.den

private theorem int_mul_le_cancel_pos {x y d : Int} (hd : 0 < d) (h : x * d ≤ y * d) : x ≤ y := by
  by_cases hxy : x ≤ y
  · exact hxy
  · exfalso
    have h2 : (y - x) * d < 0 := Int.mul_neg_of_neg_of_pos (by omega) hd
    rw [Int.sub_mul] at h2; omega

theorem QPre.add_congr {a₁ a₂ b₁ b₂ : QPre} (ha : QPre.equiv a₁ a₂) (hb : QPre.equiv b₁ b₂) :
    QPre.equiv (QPre.add a₁ b₁) (QPre.add a₂ b₂) := by
  unfold QPre.equiv QPre.add at *; grind

theorem QPre.neg_congr {a₁ a₂ : QPre} (ha : QPre.equiv a₁ a₂) :
    QPre.equiv (QPre.neg a₁) (QPre.neg a₂) := by
  unfold QPre.equiv QPre.neg at *; grind

theorem QPre.mul_congr {a₁ a₂ b₁ b₂ : QPre} (ha : QPre.equiv a₁ a₂) (hb : QPre.equiv b₁ b₂) :
    QPre.equiv (QPre.mul a₁ b₁) (QPre.mul a₂ b₂) := by
  unfold QPre.equiv QPre.mul at *; grind

theorem QPre.le_congr {a₁ a₂ b₁ b₂ : QPre} (ha : QPre.equiv a₁ a₂) (hb : QPre.equiv b₁ b₂) :
    QPre.le a₁ b₁ = QPre.le a₂ b₂ := by
  apply propext; unfold QPre.le QPre.equiv at *
  have hd1 : 0 < a₁.den * b₁.den := Int.mul_pos a₁.den_pos b₁.den_pos
  have hd2 : 0 < a₂.den * b₂.den := Int.mul_pos a₂.den_pos b₂.den_pos
  constructor
  · intro h
    apply int_mul_le_cancel_pos hd1
    have hm := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hd2)
    have eL : a₁.num * b₁.den * (a₂.den * b₂.den) = a₂.num * b₂.den * (a₁.den * b₁.den) := by grind
    have eR : b₁.num * a₁.den * (a₂.den * b₂.den) = b₂.num * a₂.den * (a₁.den * b₁.den) := by grind
    omega
  · intro h
    apply int_mul_le_cancel_pos hd2
    have hm := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hd1)
    have eL : a₂.num * b₂.den * (a₁.den * b₁.den) = a₁.num * b₁.den * (a₂.den * b₂.den) := by grind
    have eR : b₂.num * a₂.den * (a₁.den * b₁.den) = b₁.num * a₁.den * (a₂.den * b₂.den) := by grind
    omega

def Q.add : Q → Q → Q := Quotient.lift₂ (fun a b => Quotient.mk QPre.setoid (QPre.add a b))
  (fun _ _ _ _ ha hb => Quotient.sound (QPre.add_congr ha hb))
def Q.neg : Q → Q := Quotient.lift (fun a => Quotient.mk QPre.setoid (QPre.neg a))
  (fun _ _ ha => Quotient.sound (QPre.neg_congr ha))
def Q.sub (a b : Q) : Q := Q.add a (Q.neg b)
def Q.mul : Q → Q → Q := Quotient.lift₂ (fun a b => Quotient.mk QPre.setoid (QPre.mul a b))
  (fun _ _ _ _ ha hb => Quotient.sound (QPre.mul_congr ha hb))
def Q.le : Q → Q → Prop := Quotient.lift₂ QPre.le (fun _ _ _ _ ha hb => QPre.le_congr ha hb)
def Q.lt (a b : Q) : Prop := Q.le a b ∧ a ≠ b

instance : Add Q := ⟨Q.add⟩
instance : Neg Q := ⟨Q.neg⟩
instance : Sub Q := ⟨Q.sub⟩
instance : Mul Q := ⟨Q.mul⟩
instance : LE Q := ⟨Q.le⟩
instance : LT Q := ⟨Q.lt⟩

def QPre.inv (a : QPre) : QPre :=
  if h : 0 < a.num then ⟨a.den, a.num, h⟩
  else if h2 : a.num < 0 then ⟨-a.den, -a.num, by omega⟩
  else ⟨0, 1, by omega⟩

theorem QPre.inv_congr {a b : QPre} (hab : QPre.equiv a b) : QPre.equiv (QPre.inv a) (QPre.inv b) := by
  unfold QPre.equiv QPre.inv at *
  have had := a.den_pos; have hbd := b.den_pos
  split
  · rename_i ha
    have hb : 0 < b.num := by
      have hpos : 0 < a.num * b.den := Int.mul_pos ha hbd
      by_cases hbn : 0 < b.num
      · exact hbn
      · exfalso; have := Int.mul_nonpos_of_nonpos_of_nonneg (show b.num ≤ 0 by omega) (Int.le_of_lt had); omega
    simp only [hb, ↓reduceDIte]; grind
  · rename_i ha1
    split
    · rename_i ha2
      have hb1 : ¬(0 < b.num) := by
        intro hbp; have := Int.mul_neg_of_neg_of_pos ha2 hbd; have := Int.mul_pos hbp had; omega
      have hb2 : b.num < 0 := by
        have hneg : a.num * b.den < 0 := Int.mul_neg_of_neg_of_pos ha2 hbd
        by_cases hbn : b.num < 0
        · exact hbn
        · exfalso; have := Int.mul_nonneg (show 0 ≤ b.num by omega) (Int.le_of_lt had); omega
      simp only [hb1, ↓reduceDIte, hb2]; grind
    · rename_i ha2
      have ha0 : a.num = 0 := by omega
      have hb0 : b.num = 0 := by
        rw [ha0, Int.zero_mul] at hab
        have := Int.mul_eq_zero.mp hab.symm
        exact this.resolve_right (by omega)
      simp only [show ¬(0 < b.num) by omega, ↓reduceDIte, show ¬(b.num < 0) by omega]

def Q.inv : Q → Q := Quotient.lift (fun a => Quotient.mk QPre.setoid (QPre.inv a))
  (fun _ _ ha => Quotient.sound (QPre.inv_congr ha))
def Q.div (a b : Q) : Q := a * Q.inv b
instance : Div Q := ⟨Q.div⟩

theorem Q.add_comm (a b : Q) : a + b = b + a :=
  Quotient.inductionOn₂ a b fun x y => Quotient.sound (show QPre.equiv (QPre.add x y) (QPre.add y x) by unfold QPre.equiv QPre.add; grind)

theorem Q.add_assoc (a b c : Q) : (a + b) + c = a + (b + c) :=
  Quotient.inductionOn₃ a b c fun x y z => Quotient.sound (show QPre.equiv _ _ by unfold QPre.equiv QPre.add; grind)

theorem Q.zero_add (a : Q) : (0 : Q) + a = a :=
  Quotient.inductionOn a fun x => Quotient.sound (show QPre.equiv _ _ by unfold QPre.equiv QPre.add; simp)

theorem Q.add_zero (a : Q) : a + 0 = a := by rw [Q.add_comm, Q.zero_add]

theorem Q.add_neg_cancel (a : Q) : a + (-a) = 0 :=
  Quotient.inductionOn a fun x => Quotient.sound (show QPre.equiv _ _ by unfold QPre.equiv QPre.add QPre.neg; grind)

theorem Q.sub_eq_add_neg (a b : Q) : a - b = a + (-b) := rfl

theorem Q.mul_comm (a b : Q) : a * b = b * a :=
  Quotient.inductionOn₂ a b fun x y => Quotient.sound (show QPre.equiv _ _ by unfold QPre.equiv QPre.mul; grind)

theorem Q.mul_assoc (a b c : Q) : (a * b) * c = a * (b * c) :=
  Quotient.inductionOn₃ a b c fun x y z => Quotient.sound (show QPre.equiv _ _ by unfold QPre.equiv QPre.mul; grind)

theorem Q.one_mul (a : Q) : (1 : Q) * a = a :=
  Quotient.inductionOn a fun x => Quotient.sound (show QPre.equiv _ _ by unfold QPre.equiv QPre.mul; simp)

theorem Q.mul_one (a : Q) : a * 1 = a := by rw [Q.mul_comm, Q.one_mul]

theorem Q.left_distrib (a b c : Q) : a * (b + c) = a * b + a * c :=
  Quotient.inductionOn₃ a b c fun x y z => Quotient.sound (show QPre.equiv _ _ by unfold QPre.equiv QPre.mul QPre.add; grind)

theorem Q.right_distrib (a b c : Q) : (a + b) * c = a * c + b * c := by
  rw [Q.mul_comm, Q.left_distrib, Q.mul_comm c a, Q.mul_comm c b]

theorem Q.zero_mul (a : Q) : (0 : Q) * a = 0 :=
  Quotient.inductionOn a fun _ => Quotient.sound (show QPre.equiv _ _ by unfold QPre.equiv QPre.mul; simp)

theorem Q.mul_zero (a : Q) : a * 0 = 0 := by rw [Q.mul_comm, Q.zero_mul]

theorem Q.mul_inv_cancel {a : Q} (ha : a ≠ 0) : a * Q.inv a = 1 := by
  refine Quotient.inductionOn a (fun x hx => Quotient.sound ?_) ha
  change QPre.equiv (QPre.mul x (QPre.inv x)) ⟨1, 1, _⟩
  unfold QPre.equiv QPre.mul QPre.inv
  have hx0 : x.num ≠ 0 := fun h0 => hx (Quotient.sound (show QPre.equiv x ⟨0, 1, _⟩ by unfold QPre.equiv; simp [h0]))
  split
  · grind
  · have hneg : x.num < 0 := by omega
    simp only [hneg, ↓reduceDIte]; grind

theorem Q.le_refl (a : Q) : a ≤ a := Quotient.inductionOn a fun _ => Int.le_refl _

theorem Q.le_trans {a b c : Q} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  refine Quotient.inductionOn₃ a b c (fun x y z hxy hyz => ?_) h1 h2
  change QPre.le x y at hxy; change QPre.le y z at hyz; change QPre.le x z
  unfold QPre.le at *
  apply int_mul_le_cancel_pos y.den_pos
  have h1' := Int.mul_le_mul_of_nonneg_right hxy (Int.le_of_lt z.den_pos)
  have h2' := Int.mul_le_mul_of_nonneg_right hyz (Int.le_of_lt x.den_pos)
  have e1 : x.num * z.den * y.den = x.num * y.den * z.den := by grind
  have e2 : y.num * x.den * z.den = y.num * z.den * x.den := by grind
  have e3 : z.num * y.den * x.den = z.num * x.den * y.den := by grind
  omega

theorem Q.le_antisymm {a b : Q} (h1 : a ≤ b) (h2 : b ≤ a) : a = b := by
  refine Quotient.inductionOn₂ a b (fun x y hxy hyx => Quotient.sound ?_) h1 h2
  change QPre.le x y at hxy; change QPre.le y x at hyx
  change QPre.equiv x y; unfold QPre.le QPre.equiv at *; omega

theorem Q.le_total (a b : Q) : a ≤ b ∨ b ≤ a :=
  Quotient.inductionOn₂ a b fun x y => by change QPre.le x y ∨ QPre.le y x; unfold QPre.le; omega

theorem Q.lt_iff_le_not_le {a b : Q} : a < b ↔ a ≤ b ∧ ¬(b ≤ a) :=
  ⟨fun ⟨h, hn⟩ => ⟨h, fun hba => hn (Q.le_antisymm h hba)⟩,
   fun ⟨h, hnba⟩ => ⟨h, fun heq => hnba (heq ▸ Q.le_refl a)⟩⟩

theorem Q.le_of_lt {a b : Q} (h : a < b) : a ≤ b := h.1

theorem Q.not_le_of_lt {a b : Q} (h : a < b) : ¬(b ≤ a) := (Q.lt_iff_le_not_le.mp h).2

theorem Q.lt_of_not_le {a b : Q} (h : ¬(b ≤ a)) : a < b :=
  Q.lt_iff_le_not_le.mpr ⟨(Q.le_total a b).resolve_right h, h⟩

theorem Q.add_le_add_right {a b : Q} (h : a ≤ b) (c : Q) : a + c ≤ b + c := by
  refine Quotient.inductionOn₃ a b c (fun x y z hxy => ?_) h
  change QPre.le x y at hxy; change QPre.le (QPre.add x z) (QPre.add y z)
  unfold QPre.le QPre.add at *; dsimp only at *
  have hzz : 0 ≤ z.den * z.den := Int.le_of_lt (Int.mul_pos z.den_pos z.den_pos)
  have hm := Int.mul_le_mul_of_nonneg_right hxy hzz
  have e1 : (x.num * z.den + z.num * x.den) * (y.den * z.den) =
            x.num * y.den * (z.den * z.den) + z.num * x.den * y.den * z.den := by grind
  have e2 : (y.num * z.den + z.num * y.den) * (x.den * z.den) =
            y.num * x.den * (z.den * z.den) + z.num * x.den * y.den * z.den := by grind
  omega

theorem Q.add_le_add_left {a b : Q} (h : a ≤ b) (c : Q) : c + a ≤ c + b := by
  rw [Q.add_comm c a, Q.add_comm c b]; exact Q.add_le_add_right h c

theorem Q.add_le_add {a b c d : Q} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  Q.le_trans (Q.add_le_add_right h1 c) (Q.add_le_add_left h2 b)

theorem Q.mul_nonneg {a b : Q} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  refine Quotient.inductionOn₂ a b (fun x y hx hy => ?_) ha hb
  change QPre.le ⟨0, 1, _⟩ x at hx; change QPre.le ⟨0, 1, _⟩ y at hy
  change QPre.le ⟨0, 1, _⟩ (QPre.mul x y)
  unfold QPre.le QPre.mul at *; simp only [Int.zero_mul, Int.mul_one] at *
  exact Int.mul_nonneg hx hy

theorem Q.zero_lt_one : (0 : Q) < 1 := by
  rw [Q.lt_iff_le_not_le]
  exact ⟨by change QPre.le ⟨0, 1, _⟩ ⟨1, 1, _⟩; unfold QPre.le; dsimp; omega,
         fun h => by change QPre.le ⟨1, 1, _⟩ ⟨0, 1, _⟩ at h; unfold QPre.le at h; dsimp at h; omega⟩

theorem Q.neg_neg (a : Q) : -(-a) = a := by
  have h1 : (-(-a)) + (-a) = 0 := by rw [Q.add_comm, Q.add_neg_cancel]
  have h2 : (-(-a)) + (-a) + a = 0 + a := congrArg (· + a) h1
  rw [Q.add_assoc, Q.add_comm (-a) a, Q.add_neg_cancel, Q.add_zero, Q.zero_add] at h2
  exact h2

theorem Q.neg_add (a b : Q) : -(a + b) = (-a) + (-b) := by
  have h : (a + b) + ((-a) + (-b)) = 0 := by
    calc (a + b) + ((-a) + (-b)) = (a + (-a)) + (b + (-b)) := by
          rw [Q.add_assoc, ← Q.add_assoc b (-a), Q.add_comm b (-a), Q.add_assoc (-a) b, ← Q.add_assoc]
      _ = 0 + 0 := by rw [Q.add_neg_cancel, Q.add_neg_cancel]
      _ = 0 := Q.add_zero 0
  have h2 : -(a + b) + ((a + b) + ((-a) + (-b))) = -(a + b) + 0 := congrArg (-(a + b) + ·) h
  rw [← Q.add_assoc, Q.add_comm (-(a + b)), Q.add_neg_cancel, Q.zero_add, Q.add_zero] at h2
  exact h2.symm

theorem Q.neg_mul (a b : Q) : (-a) * b = -(a * b) := by
  have h : a * b + (-a) * b = 0 := by rw [← Q.right_distrib, Q.add_neg_cancel, Q.zero_mul]
  have h2 : -(a * b) + (a * b + (-a) * b) = -(a * b) + 0 := congrArg (-(a * b) + ·) h
  rw [← Q.add_assoc, Q.add_comm (-(a * b)), Q.add_neg_cancel, Q.zero_add, Q.add_zero] at h2
  exact h2

theorem Q.mul_neg (a b : Q) : a * (-b) = -(a * b) := by rw [Q.mul_comm, Q.neg_mul, Q.mul_comm]

theorem Q.sub_self (a : Q) : a - a = 0 := Q.add_neg_cancel a

theorem Q.neg_le_neg {a b : Q} (h : a ≤ b) : -b ≤ -a := by
  have h1 := Q.add_le_add_right h (-a + -b)
  have eL : a + (-a + -b) = -b := by rw [← Q.add_assoc, Q.add_neg_cancel, Q.zero_add]
  have eR : b + (-a + -b) = -a := by rw [Q.add_comm (-a) (-b), ← Q.add_assoc, Q.add_neg_cancel, Q.zero_add]
  rw [eL, eR] at h1; exact h1

theorem Q.sub_nonneg {a b : Q} : 0 ≤ a - b ↔ b ≤ a := by
  constructor
  · intro h
    have h1 := Q.add_le_add_right h b
    rw [Q.zero_add, Q.sub_eq_add_neg, Q.add_assoc, Q.add_comm (-b) b, Q.add_neg_cancel, Q.add_zero] at h1
    exact h1
  · intro h
    have h1 := Q.add_le_add_right h (-b)
    rw [Q.add_neg_cancel] at h1; exact h1

theorem Q.mul_le_mul_of_nonneg_left {a b c : Q} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  rw [← Q.sub_nonneg] at h ⊢
  have : c * b - c * a = c * (b - a) := by
    rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.left_distrib, Q.mul_neg]
  rw [this]; exact Q.mul_nonneg hc h

theorem Q.mul_le_mul_of_nonneg_right {a b c : Q} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  rw [Q.mul_comm a c, Q.mul_comm b c]; exact Q.mul_le_mul_of_nonneg_left h hc

theorem Q.mul_pos {a b : Q} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  refine ⟨Q.mul_nonneg ha.1 hb.1, fun h0 => ?_⟩
  have h1 : Q.inv a * (a * b) = Q.inv a * 0 := congrArg (Q.inv a * ·) h0.symm
  rw [← Q.mul_assoc, Q.mul_comm (Q.inv a) a, Q.mul_inv_cancel ha.2.symm, Q.one_mul, Q.mul_zero] at h1
  exact hb.2 h1.symm

theorem Q.inv_pos {a : Q} (ha : 0 < a) : 0 < Q.inv a := by
  apply Q.lt_of_not_le; intro hle
  have hneg : 0 ≤ -Q.inv a := by
    have := Q.neg_le_neg hle; rwa [show -(0 : Q) = 0 by rw [← Q.zero_add (-0), Q.add_neg_cancel]] at this
  have h1 : 0 ≤ a * (-Q.inv a) := Q.mul_nonneg ha.1 hneg
  rw [Q.mul_neg, Q.mul_inv_cancel ha.2.symm] at h1
  have h2 := Q.neg_le_neg h1
  rw [Q.neg_neg, show -(0 : Q) = 0 by rw [← Q.zero_add (-0), Q.add_neg_cancel]] at h2
  exact Q.not_le_of_lt Q.zero_lt_one h2

theorem Q.add_lt_add_right {a b : Q} (h : a < b) (c : Q) : a + c < b + c := by
  refine ⟨Q.add_le_add_right h.1 c, fun heq => h.2 ?_⟩
  have h1 := congrArg (· + (-c)) heq
  rwa [Q.add_assoc, Q.add_neg_cancel, Q.add_zero, Q.add_assoc, Q.add_neg_cancel, Q.add_zero] at h1

theorem Q.add_lt_add_left {a b : Q} (h : a < b) (c : Q) : c + a < c + b := by
  rw [Q.add_comm c a, Q.add_comm c b]; exact Q.add_lt_add_right h c

theorem Q.lt_trans {a b c : Q} (h1 : a < b) (h2 : b < c) : a < c :=
  Q.lt_iff_le_not_le.mpr ⟨Q.le_trans h1.1 h2.1, fun hca => Q.not_le_of_lt h1 (Q.le_trans h2.1 hca)⟩

theorem Q.lt_of_le_of_lt {a b c : Q} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  Q.lt_iff_le_not_le.mpr ⟨Q.le_trans h1 h2.1, fun hca => Q.not_le_of_lt h2 (Q.le_trans hca h1)⟩

theorem Q.lt_of_lt_of_le {a b c : Q} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  Q.lt_iff_le_not_le.mpr ⟨Q.le_trans h1.1 h2, fun hca => Q.not_le_of_lt h1 (Q.le_trans h2 hca)⟩

noncomputable def Q.abs (a : Q) : Q :=
  haveI := Classical.propDecidable (0 ≤ a)
  if 0 ≤ a then a else -a

theorem Q.abs_nonneg (a : Q) : 0 ≤ Q.abs a := by
  unfold Q.abs; split
  · assumption
  · rename_i h
    have hlt := Q.lt_of_not_le h
    have := Q.neg_le_neg hlt.1
    rwa [show -(0 : Q) = 0 by rw [← Q.zero_add (-0), Q.add_neg_cancel]] at this

theorem Q.le_abs_self (a : Q) : a ≤ Q.abs a := by
  unfold Q.abs; split
  · exact Q.le_refl a
  · rename_i h
    have hle := (Q.lt_of_not_le h).1
    have h2 := Q.neg_le_neg hle
    rw [show -(0 : Q) = 0 by rw [← Q.zero_add (-0), Q.add_neg_cancel]] at h2
    exact Q.le_trans hle h2

theorem Q.neg_le_abs_self (a : Q) : -a ≤ Q.abs a := by
  unfold Q.abs; split
  · rename_i h
    have h2 := Q.neg_le_neg h
    rw [show -(0 : Q) = 0 by rw [← Q.zero_add (-0), Q.add_neg_cancel]] at h2
    exact Q.le_trans h2 h
  · exact Q.le_refl (-a)

theorem Q.abs_le {a b : Q} : Q.abs a ≤ b ↔ -b ≤ a ∧ a ≤ b := by
  constructor
  · intro h
    exact ⟨by have := Q.neg_le_neg (Q.le_trans (Q.neg_le_abs_self a) h); rwa [Q.neg_neg] at this,
           Q.le_trans (Q.le_abs_self a) h⟩
  · intro ⟨h1, h2⟩
    unfold Q.abs; split
    · exact h2
    · have := Q.neg_le_neg h1; rwa [Q.neg_neg] at this

theorem Q.abs_add (a b : Q) : Q.abs (a + b) ≤ Q.abs a + Q.abs b := by
  rw [Q.abs_le]; constructor
  · rw [Q.neg_add]
    exact Q.add_le_add (Q.abs_le.mp (Q.le_refl (Q.abs a))).1 (Q.abs_le.mp (Q.le_refl (Q.abs b))).1
  · exact Q.add_le_add (Q.le_abs_self a) (Q.le_abs_self b)

theorem Q.abs_neg (a : Q) : Q.abs (-a) = Q.abs a := by
  apply Q.le_antisymm
  · rw [Q.abs_le]; exact ⟨Q.neg_le_neg (Q.le_abs_self a), Q.neg_le_abs_self a⟩
  · rw [Q.abs_le]
    have h := Q.abs_le.mp (Q.le_refl (Q.abs (-a)))
    exact ⟨by have := Q.neg_le_neg h.2; rwa [Q.neg_neg] at this,
           by have := Q.neg_le_neg h.1; rwa [Q.neg_neg, Q.neg_neg] at this⟩

theorem Q.abs_sub_comm (a b : Q) : Q.abs (a - b) = Q.abs (b - a) := by
  rw [← Q.abs_neg (a - b)]
  congr 1; rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add, Q.neg_neg, Q.add_comm]

theorem Q.abs_mul (a b : Q) : Q.abs (a * b) = Q.abs a * Q.abs b := by
  have hneg0 : -(0 : Q) = 0 := by rw [← Q.zero_add (-0), Q.add_neg_cancel]
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
  · have hab : 0 ≤ a * b := Q.mul_nonneg ha hb
    unfold Q.abs; simp only [hab, ha, hb, ↓reduceIte]
  · have hnb : 0 ≤ -b := by have := Q.neg_le_neg (Q.lt_of_not_le hb).1; rwa [hneg0] at this
    have h4 : 0 ≤ -(a * b) := by rw [← Q.mul_neg]; exact Q.mul_nonneg ha hnb
    have h5 : a * b ≤ 0 := by have := Q.neg_le_neg h4; rwa [Q.neg_neg, hneg0] at this
    unfold Q.abs; simp only [ha, hb, ↓reduceIte]
    split
    · rename_i hab; have h0 := Q.le_antisymm h5 hab; rw [Q.mul_neg, h0, hneg0]
    · rw [Q.mul_neg]
  · have hna : 0 ≤ -a := by have := Q.neg_le_neg (Q.lt_of_not_le ha).1; rwa [hneg0] at this
    have h4 : 0 ≤ -(a * b) := by rw [← Q.neg_mul]; exact Q.mul_nonneg hna hb
    have h5 : a * b ≤ 0 := by have := Q.neg_le_neg h4; rwa [Q.neg_neg, hneg0] at this
    unfold Q.abs; simp only [ha, hb, ↓reduceIte]
    split
    · rename_i hab; have h0 := Q.le_antisymm h5 hab; rw [Q.neg_mul, h0, hneg0]
    · rw [Q.neg_mul]
  · have hna : 0 ≤ -a := by have := Q.neg_le_neg (Q.lt_of_not_le ha).1; rwa [hneg0] at this
    have hnb : 0 ≤ -b := by have := Q.neg_le_neg (Q.lt_of_not_le hb).1; rwa [hneg0] at this
    have hab : 0 ≤ a * b := by have := Q.mul_nonneg hna hnb; rwa [Q.neg_mul, Q.mul_neg, Q.neg_neg] at this
    unfold Q.abs; simp only [hab, ha, hb, ↓reduceIte, Q.neg_mul, Q.mul_neg, Q.neg_neg]

theorem Q.zero_lt_two : (0 : Q) < 2 := by
  rw [Q.lt_iff_le_not_le]
  exact ⟨by change QPre.le ⟨0, 1, _⟩ ⟨2, 1, _⟩; unfold QPre.le; dsimp; omega,
         fun hle => by change QPre.le ⟨2, 1, _⟩ ⟨0, 1, _⟩ at hle; unfold QPre.le at hle; dsimp at hle; omega⟩

theorem Q.half_pos {ε : Q} (h : 0 < ε) : 0 < ε / 2 := Q.mul_pos h (Q.inv_pos Q.zero_lt_two)

theorem Q.half_add_half (ε : Q) : ε / 2 + ε / 2 = ε := by
  change ε * Q.inv 2 + ε * Q.inv 2 = ε
  rw [← Q.left_distrib]
  have h1 : Q.inv 2 + Q.inv 2 = (1 + 1) * Q.inv 2 := by rw [Q.right_distrib, Q.one_mul]
  have h2 : (1 : Q) + 1 = 2 := Quotient.sound (show QPre.equiv _ _ by unfold QPre.equiv QPre.add; dsimp)
  rw [h1, h2, Q.mul_inv_cancel Q.zero_lt_two.2.symm, Q.mul_one]

theorem Q.exists_nat_gt (q : Q) : ∃ n : Nat, q < Q.ofNat n := by
  refine Quotient.inductionOn q fun x => ?_
  let m : Nat := x.num.toNat + 1
  refine ⟨m, ?_⟩
  change Q.lt (Quotient.mk QPre.setoid x) (Q.ofNat m)
  rw [show Q.lt (Quotient.mk QPre.setoid x) (Q.ofNat m) ↔
      Q.le (Quotient.mk QPre.setoid x) (Q.ofNat m) ∧
      ¬ Q.le (Q.ofNat m) (Quotient.mk QPre.setoid x) from Q.lt_iff_le_not_le]
  have hd := x.den_pos
  have h2 : 1 ≤ x.den := by omega
  have h3 : (m : Int) * 1 ≤ (m : Int) * x.den :=
    Int.mul_le_mul_of_nonneg_left h2 (by omega)
  have hm : x.num < (m : Int) := by omega
  constructor
  · change QPre.le x ⟨(m : Int), 1, _⟩; unfold QPre.le; dsimp; omega
  · intro hle
    change QPre.le ⟨(m : Int), 1, _⟩ x at hle
    unfold QPre.le at hle; dsimp at hle; omega

theorem Q.pow2_gt (n : Nat) : (n : Int) < (2 : Int) ^ n := by
  induction n with
  | zero => decide
  | succ k ih =>
    have h1 : (2 : Int) ^ (k + 1) = (2 : Int) ^ k * 2 := by rw [Int.pow_succ]
    omega

def Q.pow (a : Q) : Nat → Q
  | 0 => 1
  | n + 1 => Q.pow a n * a

theorem Q.pow_pos {a : Q} (ha : 0 < a) : ∀ n, 0 < Q.pow a n
  | 0 => Q.zero_lt_one
  | n + 1 => Q.mul_pos (Q.pow_pos ha n) ha

theorem Q.ofNat_le_ofNat {m n : Nat} (h : m ≤ n) : Q.ofNat m ≤ Q.ofNat n := by
  change QPre.le ⟨(m : Int), 1, _⟩ ⟨(n : Int), 1, _⟩; unfold QPre.le; dsimp; omega

theorem Q.ofNat_lt_ofNat {m n : Nat} (h : m < n) : Q.ofNat m < Q.ofNat n := by
  rw [Q.lt_iff_le_not_le]
  exact ⟨Q.ofNat_le_ofNat (Nat.le_of_lt h), fun hle => by
    change QPre.le ⟨(n : Int), 1, _⟩ ⟨(m : Int), 1, _⟩ at hle; unfold QPre.le at hle; dsimp at hle; omega⟩

theorem Q.ofNat_add (m n : Nat) : Q.ofNat (m + n) = Q.ofNat m + Q.ofNat n :=
  Quotient.sound (show QPre.equiv _ _ by unfold QPre.equiv QPre.add; dsimp; omega)

theorem Q.ofNat_mul (m n : Nat) : Q.ofNat (m * n) = Q.ofNat m * Q.ofNat n :=
  Quotient.sound (show QPre.equiv _ _ by unfold QPre.equiv QPre.mul; simp [Int.natCast_mul])

theorem Q.two_pow_gt_nat (n : Nat) : Q.ofNat n < Q.pow 2 n := by
  have hpow : ∀ k, Q.pow 2 k = Q.ofInt ((2 : Int) ^ k) := by
    intro k; induction k with
    | zero => rfl
    | succ m ih =>
      rw [Q.pow, ih]
      exact Quotient.sound (show QPre.equiv _ _ by
        unfold QPre.equiv QPre.mul; dsimp; rw [Int.pow_succ])
  rw [hpow n, Q.lt_iff_le_not_le]
  have hgt := Q.pow2_gt n
  exact ⟨by change QPre.le ⟨(n : Int), 1, _⟩ ⟨(2 : Int) ^ n, 1, _⟩; unfold QPre.le; dsimp; omega,
         fun hle => by change QPre.le ⟨(2 : Int) ^ n, 1, _⟩ ⟨(n : Int), 1, _⟩ at hle; unfold QPre.le at hle; dsimp at hle; omega⟩

theorem Q.exists_pow_half_lt {M ε : Q} (hε : 0 < ε) :
    ∃ n : Nat, M * Q.inv (Q.pow 2 n) < ε := by
  obtain ⟨n, hn⟩ := Q.exists_nat_gt (M * Q.inv ε)
  refine ⟨n, ?_⟩
  have h2n : (0 : Q) < Q.pow 2 n := Q.pow_pos Q.zero_lt_two n
  have hlt : M * Q.inv ε < Q.pow 2 n := Q.lt_trans hn (Q.two_pow_gt_nat n)
  have h1 : (M * Q.inv ε) * (ε * Q.inv (Q.pow 2 n)) < Q.pow 2 n * (ε * Q.inv (Q.pow 2 n)) := by
    have hp : 0 < ε * Q.inv (Q.pow 2 n) := Q.mul_pos hε (Q.inv_pos h2n)
    rw [Q.lt_iff_le_not_le]
    refine ⟨Q.mul_le_mul_of_nonneg_right hlt.1 hp.1, fun hle => ?_⟩
    have hm := Q.mul_le_mul_of_nonneg_right hle (Q.inv_pos hp).1
    rw [Q.mul_assoc, Q.mul_inv_cancel hp.2.symm, Q.mul_one,
        Q.mul_assoc, Q.mul_inv_cancel hp.2.symm, Q.mul_one] at hm
    exact Q.not_le_of_lt hlt hm
  have eL : (M * Q.inv ε) * (ε * Q.inv (Q.pow 2 n)) = M * Q.inv (Q.pow 2 n) := by
    calc (M * Q.inv ε) * (ε * Q.inv (Q.pow 2 n))
        = M * ((Q.inv ε * ε) * Q.inv (Q.pow 2 n)) := by rw [Q.mul_assoc, ← Q.mul_assoc (Q.inv ε)]
      _ = M * (1 * Q.inv (Q.pow 2 n)) := by rw [Q.mul_comm (Q.inv ε) ε, Q.mul_inv_cancel hε.2.symm]
      _ = M * Q.inv (Q.pow 2 n) := by rw [Q.one_mul]
  have eR : Q.pow 2 n * (ε * Q.inv (Q.pow 2 n)) = ε := by
    calc Q.pow 2 n * (ε * Q.inv (Q.pow 2 n))
        = (Q.pow 2 n * Q.inv (Q.pow 2 n)) * ε := by rw [Q.mul_comm ε, ← Q.mul_assoc]
      _ = 1 * ε := by rw [Q.mul_inv_cancel h2n.2.symm]
      _ = ε := Q.one_mul ε
  rw [eL, eR] at h1; exact h1

theorem Q.exists_inv_nat_lt {ε : Q} (hε : 0 < ε) : ∃ n : Nat, 0 < n ∧ Q.inv (Q.ofNat n) < ε := by
  obtain ⟨k, hk⟩ := Q.exists_pow_half_lt (M := 1) hε
  rw [Q.one_mul] at hk
  have heq : ∀ j, Q.ofNat (2 ^ j) = Q.pow 2 j := by
    intro j; induction j with
    | zero => rfl
    | succ m ih => rw [Nat.pow_succ, Q.ofNat_mul, ih, Q.pow]; rfl
  refine ⟨2 ^ k, Nat.pos_of_ne_zero (by intro h; have := Nat.two_pow_pos k; omega), ?_⟩
  rwa [heq k]

/-! ## Section 2: Reals `R` (Cauchy sequences of `Q`) -/

def IsCauchy (a : Nat → Q) : Prop :=
  ∀ ε : Q, 0 < ε → ∃ N : Nat, ∀ m n, N ≤ m → N ≤ n → Q.abs (a m - a n) < ε

structure RPre where
  seq : Nat → Q
  cauchy : IsCauchy seq

def RPre.equiv (a b : RPre) : Prop :=
  ∀ ε : Q, 0 < ε → ∃ N : Nat, ∀ n, N ≤ n → Q.abs (a.seq n - b.seq n) < ε

theorem RPre.equiv_refl (a : RPre) : RPre.equiv a a := fun ε hε =>
  ⟨0, fun n _ => by rw [Q.sub_self]; unfold Q.abs; simp only [Q.le_refl, ↓reduceIte]; exact hε⟩

theorem RPre.equiv_symm {a b : RPre} (h : RPre.equiv a b) : RPre.equiv b a := fun ε hε => by
  obtain ⟨N, hN⟩ := h ε hε
  exact ⟨N, fun n hn => by rw [Q.abs_sub_comm]; exact hN n hn⟩

theorem RPre.equiv_trans {a b c : RPre} (h1 : RPre.equiv a b) (h2 : RPre.equiv b c) :
    RPre.equiv a c := fun ε hε => by
  obtain ⟨N1, hN1⟩ := h1 (ε / 2) (Q.half_pos hε)
  obtain ⟨N2, hN2⟩ := h2 (ε / 2) (Q.half_pos hε)
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have e : a.seq n - c.seq n = (a.seq n - b.seq n) + (b.seq n - c.seq n) := by
    rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.add_assoc,
        ← Q.add_assoc (-b.seq n) (b.seq n), Q.add_comm (-b.seq n) (b.seq n),
        Q.add_neg_cancel, Q.zero_add]
  rw [e]
  have hle := Q.abs_add (a.seq n - b.seq n) (b.seq n - c.seq n)
  have hlt1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have hlt2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have hsum : Q.abs (a.seq n - b.seq n) + Q.abs (b.seq n - c.seq n) < ε / 2 + ε / 2 :=
    Q.lt_trans (Q.add_lt_add_right hlt1 _) (Q.add_lt_add_left hlt2 _)
  rw [Q.half_add_half] at hsum
  exact Q.lt_of_le_of_lt hle hsum

instance RPre.setoid : Setoid RPre where
  r := RPre.equiv
  iseqv := ⟨RPre.equiv_refl, RPre.equiv_symm, RPre.equiv_trans⟩

def R := Quotient RPre.setoid

def RPre.const (q : Q) : RPre :=
  ⟨fun _ => q, fun ε hε => ⟨0, fun _ _ _ _ => by
    rw [Q.sub_self]; unfold Q.abs; simp only [Q.le_refl, ↓reduceIte]; exact hε⟩⟩

def R.ofQ (q : Q) : R := Quotient.mk RPre.setoid (RPre.const q)
def R.ofNat (n : Nat) : R := R.ofQ (Q.ofNat n)
instance : OfNat R n where ofNat := R.ofNat n

private theorem cauchy_bounded (a : RPre) : ∃ B : Q, 0 < B ∧ ∀ n, Q.abs (a.seq n) ≤ B := by
  obtain ⟨N, hN⟩ := a.cauchy 1 Q.zero_lt_one
  have hfin : ∀ k : Nat, ∃ M : Q, 0 ≤ M ∧ ∀ j, j ≤ k → Q.abs (a.seq j) ≤ M := by
    intro k; induction k with
    | zero => exact ⟨Q.abs (a.seq 0), Q.abs_nonneg _, fun j hj => by
        have : j = 0 := by omega
        subst this; exact Q.le_refl _⟩
    | succ m ih =>
      obtain ⟨M, hM0, hM⟩ := ih
      refine ⟨M + Q.abs (a.seq (m + 1)), Q.add_le_add hM0 (Q.abs_nonneg _), fun j hj => ?_⟩
      by_cases hjm : j ≤ m
      · exact Q.le_trans (hM j hjm) (by
          have := Q.add_le_add_left (Q.abs_nonneg (a.seq (m + 1))) M
          rwa [Q.add_zero] at this)
      · have : j = m + 1 := by omega
        subst this
        have := Q.add_le_add_right hM0 (Q.abs (a.seq (m + 1)))
        rwa [Q.zero_add] at this
  obtain ⟨M, hM0, hM⟩ := hfin N
  refine ⟨M + 1, Q.lt_of_le_of_lt hM0 (by
    have := Q.add_lt_add_left Q.zero_lt_one M; rwa [Q.add_zero] at this), fun n => ?_⟩
  by_cases hn : n ≤ N
  · exact Q.le_trans (hM n hn) (by
      have := Q.add_le_add_left Q.zero_lt_one.1 M; rwa [Q.add_zero] at this)
  · have hge : N ≤ n := by omega
    have e : a.seq n = (a.seq n - a.seq N) + a.seq N := by
      rw [Q.sub_eq_add_neg, Q.add_assoc, Q.add_comm (-a.seq N), Q.add_neg_cancel, Q.add_zero]
    rw [e]
    exact Q.le_trans (Q.abs_add _ _) (by
      rw [Q.add_comm]
      exact Q.add_le_add (hM N (Nat.le_refl N)) (hN n N hge (Nat.le_refl N)).1)

def RPre.add (a b : RPre) : RPre :=
  ⟨fun n => a.seq n + b.seq n, fun ε hε => by
    obtain ⟨N1, hN1⟩ := a.cauchy (ε / 2) (Q.half_pos hε)
    obtain ⟨N2, hN2⟩ := b.cauchy (ε / 2) (Q.half_pos hε)
    refine ⟨max N1 N2, fun m n hm hn => ?_⟩
    have e : (a.seq m + b.seq m) - (a.seq n + b.seq n) =
             (a.seq m - a.seq n) + (b.seq m - b.seq n) := by
      rw [Q.sub_eq_add_neg, Q.neg_add, Q.sub_eq_add_neg, Q.sub_eq_add_neg]
      rw [Q.add_assoc, ← Q.add_assoc (b.seq m) (-a.seq n), Q.add_comm (b.seq m) (-a.seq n),
          Q.add_assoc (-a.seq n) (b.seq m), ← Q.add_assoc]
    rw [e]
    have h1 := hN1 m n (Nat.le_trans (Nat.le_max_left _ _) hm) (Nat.le_trans (Nat.le_max_left _ _) hn)
    have h2 := hN2 m n (Nat.le_trans (Nat.le_max_right _ _) hm) (Nat.le_trans (Nat.le_max_right _ _) hn)
    have hs := Q.lt_trans (Q.add_lt_add_right h1 _) (Q.add_lt_add_left h2 _)
    rw [Q.half_add_half] at hs
    exact Q.lt_of_le_of_lt (Q.abs_add _ _) hs⟩

def RPre.neg (a : RPre) : RPre :=
  ⟨fun n => -a.seq n, fun ε hε => by
    obtain ⟨N, hN⟩ := a.cauchy ε hε
    refine ⟨N, fun m n hm hn => ?_⟩
    have e : -a.seq m - (-a.seq n) = -(a.seq m - a.seq n) := by
      rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add]
    rw [e, Q.abs_neg]; exact hN m n hm hn⟩

def RPre.mul (a b : RPre) : RPre :=
  ⟨fun n => a.seq n * b.seq n, fun ε hε => by
    obtain ⟨Ba, hBa_pos, hBa⟩ := cauchy_bounded a
    obtain ⟨Bb, hBb_pos, hBb⟩ := cauchy_bounded b
    have hε1 : 0 < (ε / 2) * Q.inv Bb := Q.mul_pos (Q.half_pos hε) (Q.inv_pos hBb_pos)
    have hε2 : 0 < (ε / 2) * Q.inv Ba := Q.mul_pos (Q.half_pos hε) (Q.inv_pos hBa_pos)
    obtain ⟨N1, hN1⟩ := a.cauchy _ hε1
    obtain ⟨N2, hN2⟩ := b.cauchy _ hε2
    refine ⟨max N1 N2, fun m n hm hn => ?_⟩
    have e : a.seq m * b.seq m - a.seq n * b.seq n =
             (a.seq m - a.seq n) * b.seq m + a.seq n * (b.seq m - b.seq n) := by
      rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.right_distrib, Q.left_distrib,
          Q.neg_mul, Q.mul_neg, Q.add_assoc, ← Q.add_assoc (-(a.seq n * b.seq m)),
          Q.add_comm (-(a.seq n * b.seq m)), Q.add_neg_cancel, Q.zero_add]
    rw [e]
    have h1 : Q.abs ((a.seq m - a.seq n) * b.seq m) < ε / 2 := by
      rw [Q.abs_mul]
      have ha := hN1 m n (Nat.le_trans (Nat.le_max_left _ _) hm) (Nat.le_trans (Nat.le_max_left _ _) hn)
      have hle : Q.abs (a.seq m - a.seq n) * Q.abs (b.seq m) ≤ Q.abs (a.seq m - a.seq n) * Bb :=
        Q.mul_le_mul_of_nonneg_left (hBb m) (Q.abs_nonneg _)
      have hlt : Q.abs (a.seq m - a.seq n) * Bb < ((ε / 2) * Q.inv Bb) * Bb := by
        rw [Q.lt_iff_le_not_le]
        refine ⟨Q.mul_le_mul_of_nonneg_right ha.1 hBb_pos.1, fun hge => ?_⟩
        have hm := Q.mul_le_mul_of_nonneg_right hge (Q.inv_pos hBb_pos).1
        rw [Q.mul_assoc, Q.mul_inv_cancel hBb_pos.2.symm, Q.mul_one,
            Q.mul_assoc, Q.mul_inv_cancel hBb_pos.2.symm, Q.mul_one] at hm
        exact Q.not_le_of_lt ha hm
      rw [Q.mul_assoc, Q.mul_comm (Q.inv Bb) Bb, Q.mul_inv_cancel hBb_pos.2.symm, Q.mul_one] at hlt
      exact Q.lt_of_le_of_lt hle hlt
    have h2 : Q.abs (a.seq n * (b.seq m - b.seq n)) < ε / 2 := by
      rw [Q.abs_mul]
      have hb := hN2 m n (Nat.le_trans (Nat.le_max_right _ _) hm) (Nat.le_trans (Nat.le_max_right _ _) hn)
      have hle : Q.abs (a.seq n) * Q.abs (b.seq m - b.seq n) ≤ Ba * Q.abs (b.seq m - b.seq n) :=
        Q.mul_le_mul_of_nonneg_right (hBa n) (Q.abs_nonneg _)
      have hlt : Ba * Q.abs (b.seq m - b.seq n) < Ba * ((ε / 2) * Q.inv Ba) := by
        rw [Q.lt_iff_le_not_le]
        refine ⟨Q.mul_le_mul_of_nonneg_left hb.1 hBa_pos.1, fun hge => ?_⟩
        have hm := Q.mul_le_mul_of_nonneg_left hge (Q.inv_pos hBa_pos).1
        rw [← Q.mul_assoc, Q.mul_comm (Q.inv Ba) Ba, Q.mul_inv_cancel hBa_pos.2.symm, Q.one_mul,
            ← Q.mul_assoc, Q.mul_comm (Q.inv Ba) Ba, Q.mul_inv_cancel hBa_pos.2.symm, Q.one_mul] at hm
        exact Q.not_le_of_lt hb hm
      have eR : Ba * ((ε / 2) * Q.inv Ba) = ε / 2 := by
        rw [Q.mul_comm (ε / 2), ← Q.mul_assoc, Q.mul_inv_cancel hBa_pos.2.symm, Q.one_mul]
      rw [eR] at hlt
      exact Q.lt_of_le_of_lt hle hlt
    have hs := Q.lt_trans (Q.add_lt_add_right h1 _) (Q.add_lt_add_left h2 _)
    rw [Q.half_add_half] at hs
    exact Q.lt_of_le_of_lt (Q.abs_add _ _) hs⟩

theorem RPre.add_congr {a₁ a₂ b₁ b₂ : RPre} (ha : RPre.equiv a₁ a₂) (hb : RPre.equiv b₁ b₂) :
    RPre.equiv (RPre.add a₁ b₁) (RPre.add a₂ b₂) := fun ε hε => by
  obtain ⟨N1, hN1⟩ := ha (ε / 2) (Q.half_pos hε)
  obtain ⟨N2, hN2⟩ := hb (ε / 2) (Q.half_pos hε)
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have e : (a₁.seq n + b₁.seq n) - (a₂.seq n + b₂.seq n) =
           (a₁.seq n - a₂.seq n) + (b₁.seq n - b₂.seq n) := by
    rw [Q.sub_eq_add_neg, Q.neg_add, Q.sub_eq_add_neg, Q.sub_eq_add_neg]
    rw [Q.add_assoc, ← Q.add_assoc (b₁.seq n) (-a₂.seq n), Q.add_comm (b₁.seq n) (-a₂.seq n),
        Q.add_assoc (-a₂.seq n) (b₁.seq n), ← Q.add_assoc]
  rw [show (RPre.add a₁ b₁).seq n - (RPre.add a₂ b₂).seq n = _ from e]
  have h1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have h2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have hs := Q.lt_trans (Q.add_lt_add_right h1 _) (Q.add_lt_add_left h2 _)
  rw [Q.half_add_half] at hs
  exact Q.lt_of_le_of_lt (Q.abs_add _ _) hs

theorem RPre.neg_congr {a₁ a₂ : RPre} (ha : RPre.equiv a₁ a₂) :
    RPre.equiv (RPre.neg a₁) (RPre.neg a₂) := fun ε hε => by
  obtain ⟨N, hN⟩ := ha ε hε
  refine ⟨N, fun n hn => ?_⟩
  have e : -a₁.seq n - (-a₂.seq n) = -(a₁.seq n - a₂.seq n) := by
    rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add]
  change Q.abs (-a₁.seq n - (-a₂.seq n)) < ε
  rw [e, Q.abs_neg]; exact hN n hn

theorem RPre.mul_congr {a₁ a₂ b₁ b₂ : RPre} (ha : RPre.equiv a₁ a₂) (hb : RPre.equiv b₁ b₂) :
    RPre.equiv (RPre.mul a₁ b₁) (RPre.mul a₂ b₂) := fun ε hε => by
  obtain ⟨Ba, hBa_pos, hBa⟩ := cauchy_bounded a₂
  obtain ⟨Bb, hBb_pos, hBb⟩ := cauchy_bounded b₁
  obtain ⟨N1, hN1⟩ := ha ((ε / 2) * Q.inv Bb) (Q.mul_pos (Q.half_pos hε) (Q.inv_pos hBb_pos))
  obtain ⟨N2, hN2⟩ := hb ((ε / 2) * Q.inv Ba) (Q.mul_pos (Q.half_pos hε) (Q.inv_pos hBa_pos))
  refine ⟨max N1 N2, fun n hn => ?_⟩
  change Q.abs (a₁.seq n * b₁.seq n - a₂.seq n * b₂.seq n) < ε
  have e : a₁.seq n * b₁.seq n - a₂.seq n * b₂.seq n =
           (a₁.seq n - a₂.seq n) * b₁.seq n + a₂.seq n * (b₁.seq n - b₂.seq n) := by
    rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.right_distrib, Q.left_distrib,
        Q.neg_mul, Q.mul_neg, Q.add_assoc, ← Q.add_assoc (-(a₂.seq n * b₁.seq n)),
        Q.add_comm (-(a₂.seq n * b₁.seq n)), Q.add_neg_cancel, Q.zero_add]
  rw [e]
  have h1 : Q.abs ((a₁.seq n - a₂.seq n) * b₁.seq n) < ε / 2 := by
    rw [Q.abs_mul]
    have ha' := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
    have hle := Q.mul_le_mul_of_nonneg_left (hBb n) (Q.abs_nonneg (a₁.seq n - a₂.seq n))
    have hlt : Q.abs (a₁.seq n - a₂.seq n) * Bb < ((ε / 2) * Q.inv Bb) * Bb := by
      rw [Q.lt_iff_le_not_le]
      refine ⟨Q.mul_le_mul_of_nonneg_right ha'.1 hBb_pos.1, fun hge => ?_⟩
      have hm := Q.mul_le_mul_of_nonneg_right hge (Q.inv_pos hBb_pos).1
      rw [Q.mul_assoc, Q.mul_inv_cancel hBb_pos.2.symm, Q.mul_one,
          Q.mul_assoc, Q.mul_inv_cancel hBb_pos.2.symm, Q.mul_one] at hm
      exact Q.not_le_of_lt ha' hm
    rw [Q.mul_assoc, Q.mul_comm (Q.inv Bb) Bb, Q.mul_inv_cancel hBb_pos.2.symm, Q.mul_one] at hlt
    exact Q.lt_of_le_of_lt hle hlt
  have h2 : Q.abs (a₂.seq n * (b₁.seq n - b₂.seq n)) < ε / 2 := by
    rw [Q.abs_mul]
    have hb' := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
    have hle := Q.mul_le_mul_of_nonneg_right (hBa n) (Q.abs_nonneg (b₁.seq n - b₂.seq n))
    have hlt : Ba * Q.abs (b₁.seq n - b₂.seq n) < Ba * ((ε / 2) * Q.inv Ba) := by
      rw [Q.lt_iff_le_not_le]
      refine ⟨Q.mul_le_mul_of_nonneg_left hb'.1 hBa_pos.1, fun hge => ?_⟩
      have hm := Q.mul_le_mul_of_nonneg_left hge (Q.inv_pos hBa_pos).1
      rw [← Q.mul_assoc, Q.mul_comm (Q.inv Ba) Ba, Q.mul_inv_cancel hBa_pos.2.symm, Q.one_mul,
          ← Q.mul_assoc, Q.mul_comm (Q.inv Ba) Ba, Q.mul_inv_cancel hBa_pos.2.symm, Q.one_mul] at hm
      exact Q.not_le_of_lt hb' hm
    have eR : Ba * ((ε / 2) * Q.inv Ba) = ε / 2 := by
      rw [Q.mul_comm (ε / 2), ← Q.mul_assoc, Q.mul_inv_cancel hBa_pos.2.symm, Q.one_mul]
    rw [eR] at hlt
    exact Q.lt_of_le_of_lt hle hlt
  have hs := Q.lt_trans (Q.add_lt_add_right h1 _) (Q.add_lt_add_left h2 _)
  rw [Q.half_add_half] at hs
  exact Q.lt_of_le_of_lt (Q.abs_add _ _) hs

def RPre.le (a b : RPre) : Prop :=
  ∀ ε : Q, 0 < ε → ∃ N : Nat, ∀ n, N ≤ n → a.seq n ≤ b.seq n + ε

theorem RPre.le_congr {a₁ a₂ b₁ b₂ : RPre} (ha : RPre.equiv a₁ a₂) (hb : RPre.equiv b₁ b₂) :
    RPre.le a₁ b₁ = RPre.le a₂ b₂ := by
  apply propext
  have dir : ∀ {x₁ x₂ y₁ y₂ : RPre}, RPre.equiv x₁ x₂ → RPre.equiv y₁ y₂ →
      RPre.le x₁ y₁ → RPre.le x₂ y₂ := by
    intro x₁ x₂ y₁ y₂ hx hy hle ε hε
    have hε3 : 0 < ε / 2 / 2 := Q.half_pos (Q.half_pos hε)
    obtain ⟨N1, hN1⟩ := hx (ε / 2 / 2) hε3
    obtain ⟨N2, hN2⟩ := hy (ε / 2 / 2) hε3
    obtain ⟨N3, hN3⟩ := hle (ε / 2) (Q.half_pos hε)
    refine ⟨max N1 (max N2 N3), fun n hn => ?_⟩
    have hn1 : N1 ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
    have hn2 : N2 ≤ n := Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hn
    have hn3 : N3 ≤ n := Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) hn
    have h1 : x₂.seq n - x₁.seq n ≤ ε / 2 / 2 := by
      have h1a := hN1 n hn1
      rw [Q.abs_sub_comm] at h1a
      exact Q.le_trans (Q.le_abs_self _) h1a.1
    have h2 : y₁.seq n - y₂.seq n ≤ ε / 2 / 2 :=
      Q.le_trans (Q.le_abs_self _) (hN2 n hn2).1
    have h3 : x₁.seq n ≤ y₁.seq n + ε / 2 := hN3 n hn3
    have h1' : x₂.seq n ≤ x₁.seq n + ε / 2 / 2 := by
      have := Q.add_le_add_right h1 (x₁.seq n)
      rwa [Q.sub_eq_add_neg, Q.add_assoc, Q.add_comm (-x₁.seq n), Q.add_neg_cancel, Q.add_zero, Q.add_comm] at this
    have h2' : y₁.seq n ≤ y₂.seq n + ε / 2 / 2 := by
      have := Q.add_le_add_right h2 (y₂.seq n)
      rwa [Q.sub_eq_add_neg, Q.add_assoc, Q.add_comm (-y₂.seq n), Q.add_neg_cancel, Q.add_zero, Q.add_comm] at this
    have hstep := Q.le_trans h1' (Q.add_le_add_right h3 _)
    have hstep2 := Q.le_trans hstep (Q.add_le_add_right (Q.add_le_add_right h2' _) _)
    have eR : y₂.seq n + ε / 2 / 2 + ε / 2 + ε / 2 / 2 = y₂.seq n + ε := by
      rw [Q.add_assoc (y₂.seq n), Q.add_assoc (y₂.seq n),
          Q.add_comm (ε / 2 / 2 + ε / 2) (ε / 2 / 2), ← Q.add_assoc (ε / 2 / 2),
          Q.half_add_half, Q.half_add_half]
    rwa [eR] at hstep2
  exact ⟨dir ha hb, dir (RPre.equiv_symm ha) (RPre.equiv_symm hb)⟩

def R.add : R → R → R := Quotient.lift₂ (fun a b => Quotient.mk RPre.setoid (RPre.add a b))
  (fun _ _ _ _ ha hb => Quotient.sound (RPre.add_congr ha hb))
def R.neg : R → R := Quotient.lift (fun a => Quotient.mk RPre.setoid (RPre.neg a))
  (fun _ _ ha => Quotient.sound (RPre.neg_congr ha))
def R.sub (a b : R) : R := R.add a (R.neg b)
def R.mul : R → R → R := Quotient.lift₂ (fun a b => Quotient.mk RPre.setoid (RPre.mul a b))
  (fun _ _ _ _ ha hb => Quotient.sound (RPre.mul_congr ha hb))
def R.le : R → R → Prop := Quotient.lift₂ RPre.le (fun _ _ _ _ ha hb => RPre.le_congr ha hb)
def R.lt (a b : R) : Prop := R.le a b ∧ a ≠ b

instance : Add R := ⟨R.add⟩
instance : Neg R := ⟨R.neg⟩
instance : Sub R := ⟨R.sub⟩
instance : Mul R := ⟨R.mul⟩
instance : LE R := ⟨R.le⟩
instance : LT R := ⟨R.lt⟩

theorem R.add_comm (a b : R) : a + b = b + a :=
  Quotient.inductionOn₂ a b fun x y => Quotient.sound fun ε hε =>
    ⟨0, fun n _ => by
      change Q.abs ((x.seq n + y.seq n) - (y.seq n + x.seq n)) < ε
      rw [Q.add_comm (x.seq n), Q.sub_self]; unfold Q.abs; simp only [Q.le_refl, ↓reduceIte]; exact hε⟩

theorem R.add_assoc (a b c : R) : (a + b) + c = a + (b + c) :=
  Quotient.inductionOn₃ a b c fun x y z => Quotient.sound fun ε hε =>
    ⟨0, fun n _ => by
      change Q.abs (((x.seq n + y.seq n) + z.seq n) - (x.seq n + (y.seq n + z.seq n))) < ε
      rw [Q.add_assoc, Q.sub_self]; unfold Q.abs; simp only [Q.le_refl, ↓reduceIte]; exact hε⟩

theorem R.zero_add (a : R) : (0 : R) + a = a :=
  Quotient.inductionOn a fun x => Quotient.sound fun ε hε =>
    ⟨0, fun n _ => by
      change Q.abs ((0 + x.seq n) - x.seq n) < ε
      rw [Q.zero_add, Q.sub_self]; unfold Q.abs; simp only [Q.le_refl, ↓reduceIte]; exact hε⟩

theorem R.add_zero (a : R) : a + 0 = a := by rw [R.add_comm, R.zero_add]

theorem R.add_neg_cancel (a : R) : a + (-a) = 0 :=
  Quotient.inductionOn a fun x => Quotient.sound fun ε hε =>
    ⟨0, fun n _ => by
      change Q.abs ((x.seq n + (-x.seq n)) - 0) < ε
      rw [Q.add_neg_cancel, Q.sub_self]; unfold Q.abs; simp only [Q.le_refl, ↓reduceIte]; exact hε⟩

theorem R.sub_eq_add_neg (a b : R) : a - b = a + (-b) := rfl

theorem R.mul_comm (a b : R) : a * b = b * a :=
  Quotient.inductionOn₂ a b fun x y => Quotient.sound fun ε hε =>
    ⟨0, fun n _ => by
      change Q.abs ((x.seq n * y.seq n) - (y.seq n * x.seq n)) < ε
      rw [Q.mul_comm (x.seq n), Q.sub_self]; unfold Q.abs; simp only [Q.le_refl, ↓reduceIte]; exact hε⟩

theorem R.mul_assoc (a b c : R) : (a * b) * c = a * (b * c) :=
  Quotient.inductionOn₃ a b c fun x y z => Quotient.sound fun ε hε =>
    ⟨0, fun n _ => by
      change Q.abs (((x.seq n * y.seq n) * z.seq n) - (x.seq n * (y.seq n * z.seq n))) < ε
      rw [Q.mul_assoc, Q.sub_self]; unfold Q.abs; simp only [Q.le_refl, ↓reduceIte]; exact hε⟩

theorem R.one_mul (a : R) : (1 : R) * a = a :=
  Quotient.inductionOn a fun x => Quotient.sound fun ε hε =>
    ⟨0, fun n _ => by
      change Q.abs ((1 * x.seq n) - x.seq n) < ε
      rw [Q.one_mul, Q.sub_self]; unfold Q.abs; simp only [Q.le_refl, ↓reduceIte]; exact hε⟩

theorem R.mul_one (a : R) : a * 1 = a := by rw [R.mul_comm, R.one_mul]

theorem R.left_distrib (a b c : R) : a * (b + c) = a * b + a * c :=
  Quotient.inductionOn₃ a b c fun x y z => Quotient.sound fun ε hε =>
    ⟨0, fun n _ => by
      change Q.abs (x.seq n * (y.seq n + z.seq n) - (x.seq n * y.seq n + x.seq n * z.seq n)) < ε
      rw [Q.left_distrib, Q.sub_self]; unfold Q.abs; simp only [Q.le_refl, ↓reduceIte]; exact hε⟩

theorem R.right_distrib (a b c : R) : (a + b) * c = a * c + b * c := by
  rw [R.mul_comm, R.left_distrib, R.mul_comm c a, R.mul_comm c b]

theorem R.zero_mul (a : R) : (0 : R) * a = 0 :=
  Quotient.inductionOn a fun x => Quotient.sound fun ε hε =>
    ⟨0, fun n _ => by
      change Q.abs ((0 * x.seq n) - 0) < ε
      rw [Q.zero_mul, Q.sub_self]; unfold Q.abs; simp only [Q.le_refl, ↓reduceIte]; exact hε⟩

theorem R.mul_zero (a : R) : a * 0 = 0 := by rw [R.mul_comm, R.zero_mul]

theorem R.neg_neg (a : R) : -(-a) = a := by
  have h1 : (-(-a)) + (-a) = 0 := by rw [R.add_comm, R.add_neg_cancel]
  have h2 := congrArg (· + a) h1
  rwa [R.add_assoc, R.add_comm (-a) a, R.add_neg_cancel, R.add_zero, R.zero_add] at h2

theorem R.neg_add (a b : R) : -(a + b) = (-a) + (-b) := by
  have h : (a + b) + ((-a) + (-b)) = 0 := by
    calc (a + b) + ((-a) + (-b)) = (a + (-a)) + (b + (-b)) := by
          rw [R.add_assoc, ← R.add_assoc b (-a), R.add_comm b (-a), R.add_assoc (-a) b, ← R.add_assoc]
      _ = 0 + 0 := by rw [R.add_neg_cancel, R.add_neg_cancel]
      _ = 0 := R.add_zero 0
  have h2 := congrArg (-(a + b) + ·) h
  rw [← R.add_assoc, R.add_comm (-(a + b)), R.add_neg_cancel, R.zero_add, R.add_zero] at h2
  exact h2.symm

theorem R.neg_mul (a b : R) : (-a) * b = -(a * b) := by
  have h : a * b + (-a) * b = 0 := by rw [← R.right_distrib, R.add_neg_cancel, R.zero_mul]
  have h2 := congrArg (-(a * b) + ·) h
  rwa [← R.add_assoc, R.add_comm (-(a * b)), R.add_neg_cancel, R.zero_add, R.add_zero] at h2

theorem R.mul_neg (a b : R) : a * (-b) = -(a * b) := by rw [R.mul_comm, R.neg_mul, R.mul_comm]
theorem R.sub_self (a : R) : a - a = 0 := R.add_neg_cancel a
theorem R.neg_zero : -(0 : R) = 0 := by rw [← R.zero_add (-0), R.add_neg_cancel]

private theorem rpre_ne_zero_bound {a : RPre} (ha : ¬ RPre.equiv a (RPre.const 0)) :
    ∃ δ : Q, 0 < δ ∧ ∃ N : Nat, ∀ n, N ≤ n → δ ≤ Q.abs (a.seq n) := by
  apply Classical.byContradiction; intro h
  apply ha; intro ε hε
  obtain ⟨N1, hN1⟩ := a.cauchy (ε / 2) (Q.half_pos hε)
  have hnot : ¬ ∃ N : Nat, ∀ n, N ≤ n → ε / 2 ≤ Q.abs (a.seq n) :=
    fun hex => h ⟨ε / 2, Q.half_pos hε, hex⟩
  have hnotN1 : ¬ ∀ n, N1 ≤ n → ε / 2 ≤ Q.abs (a.seq n) := fun hall => hnot ⟨N1, hall⟩
  have hex_lt : ∃ n, N1 ≤ n ∧ ¬(ε / 2 ≤ Q.abs (a.seq n)) := by
    apply Classical.byContradiction; intro hne; apply hnotN1; intro n hn
    apply Classical.byContradiction; intro hlt; exact hne ⟨n, hn, hlt⟩
  obtain ⟨m, hm, hmlt⟩ := hex_lt
  have hmlt' : Q.abs (a.seq m) < ε / 2 := Q.lt_of_not_le hmlt
  refine ⟨N1, fun n hn => ?_⟩
  change Q.abs (a.seq n - 0) < ε
  rw [Q.sub_eq_add_neg, show -(0 : Q) = 0 by rw [← Q.zero_add (-0), Q.add_neg_cancel], Q.add_zero]
  have e : a.seq n = (a.seq n - a.seq m) + a.seq m := by
    rw [Q.sub_eq_add_neg, Q.add_assoc, Q.add_comm (-a.seq m), Q.add_neg_cancel, Q.add_zero]
  rw [e]
  have h1 := hN1 n m hn hm
  have hs := Q.lt_trans (Q.add_lt_add_right h1 _) (Q.add_lt_add_left hmlt' _)
  rw [Q.half_add_half] at hs
  exact Q.lt_of_le_of_lt (Q.abs_add _ _) hs

private noncomputable def RPre.inv_of_ne (a : RPre) (ha : ¬ RPre.equiv a (RPre.const 0)) : RPre :=
  let δ := Classical.choose (rpre_ne_zero_bound ha)
  let hδ := Classical.choose_spec (rpre_ne_zero_bound ha)
  let N0 := Classical.choose hδ.2
  let hN0 := Classical.choose_spec hδ.2
  ⟨fun n => if n < N0 then 0 else Q.inv (a.seq n), fun ε hε => by
    have hδ_pos : 0 < δ := hδ.1
    have hδ2 : 0 < δ * δ := Q.mul_pos hδ_pos hδ_pos
    obtain ⟨N1, hN1⟩ := a.cauchy (ε * (δ * δ)) (Q.mul_pos hε hδ2)
    refine ⟨max N0 N1, fun m n hm hn => ?_⟩
    have hm0 : ¬(m < N0) := by have := Nat.le_trans (Nat.le_max_left N0 N1) hm; omega
    have hn0 : ¬(n < N0) := by have := Nat.le_trans (Nat.le_max_left N0 N1) hn; omega
    simp only [hm0, hn0, ↓reduceIte]
    have hma : δ ≤ Q.abs (a.seq m) := hN0 m (Nat.le_trans (Nat.le_max_left _ _) hm)
    have hna : δ ≤ Q.abs (a.seq n) := hN0 n (Nat.le_trans (Nat.le_max_left _ _) hn)
    have hm_ne : a.seq m ≠ 0 := by
      intro h0; rw [h0] at hma
      unfold Q.abs at hma; simp only [Q.le_refl, ↓reduceIte] at hma
      exact Q.not_le_of_lt hδ_pos hma
    have hn_ne : a.seq n ≠ 0 := by
      intro h0; rw [h0] at hna
      unfold Q.abs at hna; simp only [Q.le_refl, ↓reduceIte] at hna
      exact Q.not_le_of_lt hδ_pos hna
    have ediff : Q.inv (a.seq m) - Q.inv (a.seq n) =
                 (a.seq n - a.seq m) * (Q.inv (a.seq m) * Q.inv (a.seq n)) := by
      rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.right_distrib, Q.neg_mul]
      have t1 : a.seq n * (Q.inv (a.seq m) * Q.inv (a.seq n)) = Q.inv (a.seq m) := by
        rw [Q.mul_comm (Q.inv (a.seq m)), ← Q.mul_assoc, Q.mul_inv_cancel hn_ne, Q.one_mul]
      have t2 : a.seq m * (Q.inv (a.seq m) * Q.inv (a.seq n)) = Q.inv (a.seq n) := by
        rw [← Q.mul_assoc, Q.mul_inv_cancel hm_ne, Q.one_mul]
      rw [t1, t2]
    rw [ediff, Q.abs_mul, Q.abs_mul]
    have hinv_le : ∀ x : Q, δ ≤ Q.abs x → Q.abs (Q.inv x) ≤ Q.inv δ := by
      intro x hx
      have hxne : x ≠ 0 := fun h0 => by
        rw [h0] at hx; unfold Q.abs at hx; simp only [Q.le_refl, ↓reduceIte] at hx
        exact Q.not_le_of_lt hδ_pos hx
      have h1 : Q.abs x * Q.abs (Q.inv x) = 1 := by
        rw [← Q.abs_mul, Q.mul_inv_cancel hxne]
        unfold Q.abs
        have h01 : (0 : Q) ≤ 1 := Q.zero_lt_one.1
        simp only [h01, ↓reduceIte]
      have h2 : δ * Q.abs (Q.inv x) ≤ 1 := by
        rw [← h1]; exact Q.mul_le_mul_of_nonneg_right hx (Q.abs_nonneg _)
      have h3 := Q.mul_le_mul_of_nonneg_left h2 (Q.inv_pos hδ_pos).1
      rwa [← Q.mul_assoc, Q.mul_comm (Q.inv δ) δ, Q.mul_inv_cancel hδ_pos.2.symm, Q.one_mul, Q.mul_one] at h3
    have hprod_le : Q.abs (Q.inv (a.seq m)) * Q.abs (Q.inv (a.seq n)) ≤ Q.inv δ * Q.inv δ :=
      Q.le_trans (Q.mul_le_mul_of_nonneg_right (hinv_le _ hma) (Q.abs_nonneg _))
                 (Q.mul_le_mul_of_nonneg_left (hinv_le _ hna) (Q.inv_pos hδ_pos).1)
    have hdiff_lt := hN1 n m (Nat.le_trans (Nat.le_max_right _ _) hn) (Nat.le_trans (Nat.le_max_right _ _) hm)
    have hle1 := Q.mul_le_mul_of_nonneg_left hprod_le (Q.abs_nonneg (a.seq n - a.seq m))
    have hinv_pos : 0 < Q.inv δ * Q.inv δ := Q.mul_pos (Q.inv_pos hδ_pos) (Q.inv_pos hδ_pos)
    have hlt2 : Q.abs (a.seq n - a.seq m) * (Q.inv δ * Q.inv δ) <
                (ε * (δ * δ)) * (Q.inv δ * Q.inv δ) := by
      rw [Q.lt_iff_le_not_le]
      refine ⟨Q.mul_le_mul_of_nonneg_right hdiff_lt.1 hinv_pos.1, fun hge => ?_⟩
      have hm := Q.mul_le_mul_of_nonneg_right hge (Q.inv_pos hinv_pos).1
      rw [Q.mul_assoc, Q.mul_inv_cancel hinv_pos.2.symm, Q.mul_one,
          Q.mul_assoc, Q.mul_inv_cancel hinv_pos.2.symm, Q.mul_one] at hm
      exact Q.not_le_of_lt hdiff_lt hm
    have eR : (ε * (δ * δ)) * (Q.inv δ * Q.inv δ) = ε := by
      have hcancel : (δ * δ) * (Q.inv δ * Q.inv δ) = 1 := by
        calc (δ * δ) * (Q.inv δ * Q.inv δ) = (δ * Q.inv δ) * (δ * Q.inv δ) := by
              rw [Q.mul_assoc, ← Q.mul_assoc δ (Q.inv δ), Q.mul_comm δ (Q.inv δ),
                  Q.mul_assoc (Q.inv δ) δ, ← Q.mul_assoc, Q.mul_comm (Q.inv δ) δ]
          _ = 1 * 1 := by rw [Q.mul_inv_cancel hδ_pos.2.symm]
          _ = 1 := Q.one_mul 1
      rw [Q.mul_assoc, hcancel, Q.mul_one]
    rw [eR] at hlt2
    exact Q.lt_of_le_of_lt hle1 hlt2⟩

noncomputable def R.rep (a : R) : RPre := Classical.choose (Quotient.exists_rep a)
theorem R.mk_rep (a : R) : Quotient.mk RPre.setoid (R.rep a) = a :=
  Classical.choose_spec (Quotient.exists_rep a)

noncomputable def R.inv (a : R) : R :=
  haveI := Classical.propDecidable (a = 0)
  if h : a = 0 then 0
  else
    let rep := R.rep a
    have hne : ¬ RPre.equiv rep (RPre.const 0) := fun heq => h (by
      rw [← R.mk_rep a]; exact Quotient.sound heq)
    Quotient.mk RPre.setoid (RPre.inv_of_ne rep hne)

noncomputable def R.div (a b : R) : R := a * R.inv b
noncomputable instance : Div R := ⟨R.div⟩

theorem R.mul_inv_cancel {a : R} (ha : a ≠ 0) : a * R.inv a = 1 := by
  unfold R.inv; simp only [ha, ↓reduceDIte]
  let rep := R.rep a
  have hne : ¬ RPre.equiv rep (RPre.const 0) := fun heq => ha (by
    rw [← R.mk_rep a]; exact Quotient.sound heq)
  let b : R := Quotient.mk RPre.setoid (RPre.inv_of_ne rep hne)
  let a' : R := Quotient.mk RPre.setoid rep
  have ha' : a' = a := R.mk_rep a
  change a * b = 1
  rw [← ha']
  apply Quotient.sound; intro ε hε
  let hδ := Classical.choose_spec (rpre_ne_zero_bound hne)
  let N0 := Classical.choose hδ.2
  let hN0 := Classical.choose_spec hδ.2
  refine ⟨N0, fun n hn => ?_⟩
  change Q.abs (rep.seq n * (if n < N0 then 0 else Q.inv (rep.seq n)) - 1) < ε
  have hn0 : ¬(n < N0) := by omega
  simp only [hn0, ↓reduceIte]
  have hna := hN0 n hn
  have hne_n : rep.seq n ≠ 0 := fun h0 => by
    rw [h0] at hna; unfold Q.abs at hna; simp only [Q.le_refl, ↓reduceIte] at hna
    exact Q.not_le_of_lt hδ.1 hna
  rw [Q.mul_inv_cancel hne_n, Q.sub_self]
  unfold Q.abs; simp only [Q.le_refl, ↓reduceIte]; exact hε

theorem R.le_refl (a : R) : a ≤ a :=
  Quotient.inductionOn a fun x ε hε => ⟨0, fun n _ => by
    have := Q.add_le_add_left hε.1 (x.seq n); rwa [Q.add_zero] at this⟩

theorem R.le_trans {a b c : R} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  refine Quotient.inductionOn₃ a b c (fun x y z hxy hyz ε hε => ?_) h1 h2
  obtain ⟨N1, hN1⟩ := hxy (ε / 2) (Q.half_pos hε)
  obtain ⟨N2, hN2⟩ := hyz (ε / 2) (Q.half_pos hε)
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have h1' := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have h2' := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have h3 := Q.le_trans h1' (Q.add_le_add_right h2' (ε / 2))
  rwa [Q.add_assoc, Q.half_add_half] at h3

theorem R.le_antisymm {a b : R} (h1 : a ≤ b) (h2 : b ≤ a) : a = b := by
  refine Quotient.inductionOn₂ a b (fun x y hxy hyx => Quotient.sound ?_) h1 h2
  intro ε hε
  obtain ⟨N1, hN1⟩ := hxy (ε / 2) (Q.half_pos hε)
  obtain ⟨N2, hN2⟩ := hyx (ε / 2) (Q.half_pos hε)
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have h1' := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have h2' := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have hle : Q.abs (x.seq n - y.seq n) ≤ ε / 2 := by
    rw [Q.abs_le]; constructor
    · have := Q.add_le_add_right h2' (-y.seq n + -(ε / 2))
      have eL : y.seq n + (-y.seq n + -(ε / 2)) = -(ε / 2) := by
        rw [← Q.add_assoc, Q.add_neg_cancel, Q.zero_add]
      have eR : x.seq n + ε / 2 + (-y.seq n + -(ε / 2)) = x.seq n - y.seq n := by
        rw [Q.sub_eq_add_neg, Q.add_assoc (x.seq n), ← Q.add_assoc (ε / 2), Q.add_comm (ε / 2) (-y.seq n),
            Q.add_assoc (-y.seq n), Q.add_neg_cancel, Q.add_zero]
      rwa [eL, eR] at this
    · have := Q.add_le_add_right h1' (-y.seq n)
      have eR : y.seq n + ε / 2 + -y.seq n = ε / 2 := by
        rw [Q.add_comm (y.seq n), Q.add_assoc, Q.add_neg_cancel, Q.add_zero]
      rwa [eR] at this
  have hlt : ε / 2 < ε := by
    have := Q.add_lt_add_left (Q.half_pos hε) (ε / 2)
    rwa [Q.add_zero, Q.half_add_half] at this
  exact Q.lt_of_le_of_lt hle hlt

theorem R.le_total (a b : R) : a ≤ b ∨ b ≤ a := by
  refine Quotient.inductionOn₂ a b fun x y => ?_
  by_cases h : RPre.le x y
  · exact Or.inl h
  · right; intro ε hε
    have hex : ∃ δ : Q, 0 < δ ∧ ∀ N : Nat, ∃ n, N ≤ n ∧ ¬(x.seq n ≤ y.seq n + δ) := by
      apply Classical.byContradiction; intro hno; apply h; intro δ hδ
      apply Classical.byContradiction; intro hnoN; apply hno; refine ⟨δ, hδ, fun N => ?_⟩
      apply Classical.byContradiction; intro hno_n; apply hnoN; refine ⟨N, fun n hn => ?_⟩
      apply Classical.byContradiction; intro hnot; exact hno_n ⟨n, hn, hnot⟩
    obtain ⟨δ, hδ, hall⟩ := hex
    obtain ⟨Nx, hNx⟩ := x.cauchy (ε / 2) (Q.half_pos hε)
    obtain ⟨Ny, hNy⟩ := y.cauchy (ε / 2) (Q.half_pos hε)
    let N := max Nx Ny
    obtain ⟨m, hm, hmlt⟩ := hall N
    have hgt : y.seq m + δ < x.seq m := Q.lt_of_not_le hmlt
    have hyx : y.seq m ≤ x.seq m := Q.le_trans (by
      have := Q.add_le_add_left hδ.1 (y.seq m); rwa [Q.add_zero] at this) hgt.1
    refine ⟨N, fun n hn => ?_⟩
    have hx := hNx m n (Nat.le_trans (Nat.le_max_left _ _) hm) (Nat.le_trans (Nat.le_max_left _ _) hn)
    have hy := hNy n m (Nat.le_trans (Nat.le_max_right _ _) hn) (Nat.le_trans (Nat.le_max_right _ _) hm)
    have hx' : x.seq m ≤ x.seq n + ε / 2 := by
      have h1 := Q.le_trans (Q.le_abs_self (x.seq m - x.seq n)) hx.1
      have h2 := Q.add_le_add_right h1 (x.seq n)
      rwa [Q.sub_eq_add_neg, Q.add_assoc, Q.add_comm (-x.seq n), Q.add_neg_cancel, Q.add_zero, Q.add_comm] at h2
    have hy' : y.seq n ≤ y.seq m + ε / 2 := by
      have h1 := Q.le_trans (Q.le_abs_self (y.seq n - y.seq m)) hy.1
      have h2 := Q.add_le_add_right h1 (y.seq m)
      rwa [Q.sub_eq_add_neg, Q.add_assoc, Q.add_comm (-y.seq m), Q.add_neg_cancel, Q.add_zero, Q.add_comm] at h2
    have hstep := Q.le_trans hy' (Q.add_le_add_right (Q.le_trans hyx hx') (ε / 2))
    rwa [Q.add_assoc, Q.half_add_half] at hstep

theorem R.lt_iff_le_not_le {a b : R} : a < b ↔ a ≤ b ∧ ¬(b ≤ a) :=
  ⟨fun ⟨h, hn⟩ => ⟨h, fun hba => hn (R.le_antisymm h hba)⟩,
   fun ⟨h, hnba⟩ => ⟨h, fun heq => hnba (heq ▸ R.le_refl a)⟩⟩

theorem R.le_of_lt {a b : R} (h : a < b) : a ≤ b := h.1
theorem R.not_le_of_lt {a b : R} (h : a < b) : ¬(b ≤ a) := (R.lt_iff_le_not_le.mp h).2
theorem R.lt_of_not_le {a b : R} (h : ¬(b ≤ a)) : a < b :=
  R.lt_iff_le_not_le.mpr ⟨(R.le_total a b).resolve_right h, h⟩

theorem R.add_le_add_right {a b : R} (h : a ≤ b) (c : R) : a + c ≤ b + c := by
  refine Quotient.inductionOn₃ a b c (fun x y z hxy ε hε => ?_) h
  obtain ⟨N, hN⟩ := hxy ε hε
  refine ⟨N, fun n hn => ?_⟩
  change x.seq n + z.seq n ≤ y.seq n + z.seq n + ε
  have := Q.add_le_add_right (hN n hn) (z.seq n)
  rwa [Q.add_assoc (y.seq n), Q.add_comm ε (z.seq n), ← Q.add_assoc (y.seq n)] at this

theorem R.add_le_add_left {a b : R} (h : a ≤ b) (c : R) : c + a ≤ c + b := by
  rw [R.add_comm c a, R.add_comm c b]; exact R.add_le_add_right h c

theorem R.add_le_add {a b c d : R} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  R.le_trans (R.add_le_add_right h1 c) (R.add_le_add_left h2 b)

theorem R.mul_nonneg {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  refine Quotient.inductionOn₂ a b (fun x y hx hy ε hε => ?_) ha hb
  obtain ⟨Bx, hBx_pos, hBx⟩ := cauchy_bounded x
  obtain ⟨By, hBy_pos, hBy⟩ := cauchy_bounded y
  let M := Bx + By + 1
  have hM_pos : 0 < M := Q.lt_of_lt_of_le (Q.lt_trans hBx_pos (by
    have := Q.add_lt_add_left hBy_pos Bx; rwa [Q.add_zero] at this)) (by
    have := Q.add_le_add_left Q.zero_lt_one.1 (Bx + By); rwa [Q.add_zero] at this)
  let δ := Q.inv M * (ε / 2)
  have hδ_pos : 0 < δ := Q.mul_pos (Q.inv_pos hM_pos) (Q.half_pos hε)
  have hδ_le_half : ∃ δ' : Q, 0 < δ' ∧ δ' ≤ δ ∧ δ' * δ' ≤ ε / 2 := by
    by_cases h1 : δ ≤ 1
    · refine ⟨δ, hδ_pos, Q.le_refl _, ?_⟩
      have hδ_le_M : δ ≤ ε / 2 := by
        have hM1 : 1 ≤ M := by
          have h0 : 0 ≤ Bx + By := Q.add_le_add hBx_pos.1 hBy_pos.1
          have := Q.add_le_add_right h0 1; rwa [Q.zero_add] at this
        have hinv1 : Q.inv M ≤ 1 := by
          have hm := Q.mul_le_mul_of_nonneg_left hM1 (Q.inv_pos hM_pos).1
          rwa [Q.mul_one, Q.mul_comm (Q.inv M) M, Q.mul_inv_cancel hM_pos.2.symm] at hm
        have := Q.mul_le_mul_of_nonneg_right hinv1 (Q.half_pos hε).1
        rwa [Q.one_mul] at this
      exact Q.le_trans (Q.mul_le_mul_of_nonneg_left h1 hδ_pos.1) (by rwa [Q.mul_one])
    · have h1' : 1 ≤ δ := (Q.lt_of_not_le h1).1
      -- since 1 ≤ δ = ε/(2M) and 1 ≤ M, we have 1 ≤ ε/2
      have hM1 : 1 ≤ M := by
        have h0 : 0 ≤ Bx + By := Q.add_le_add hBx_pos.1 hBy_pos.1
        have := Q.add_le_add_right h0 1; rwa [Q.zero_add] at this
      have h1ε : 1 ≤ ε / 2 := by
        have hm := Q.mul_le_mul_of_nonneg_left h1' hM_pos.1
        rw [Q.mul_one, ← Q.mul_assoc, Q.mul_inv_cancel hM_pos.2.symm, Q.one_mul] at hm
        exact Q.le_trans hM1 hm
      exact ⟨1, Q.zero_lt_one, h1', by rwa [Q.one_mul]⟩
  obtain ⟨δ', hδ'_pos, hδ'_le, hδ'2⟩ := hδ_le_half
  obtain ⟨N1, hN1⟩ := hx δ' hδ'_pos
  obtain ⟨N2, hN2⟩ := hy δ' hδ'_pos
  refine ⟨max N1 N2, fun n hn => ?_⟩
  change 0 ≤ x.seq n * y.seq n + ε
  have hx' : 0 ≤ x.seq n + δ' := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have hy' : 0 ≤ y.seq n + δ' := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have hprod : 0 ≤ (x.seq n + δ') * (y.seq n + δ') := Q.mul_nonneg hx' hy'
  have hexp : (x.seq n + δ') * (y.seq n + δ') =
              x.seq n * y.seq n + δ' * (x.seq n + y.seq n) + δ' * δ' := by
    rw [Q.left_distrib, Q.right_distrib, Q.right_distrib, Q.left_distrib]
    rw [Q.add_assoc (x.seq n * y.seq n), ← Q.add_assoc (δ' * y.seq n),
        Q.add_comm (δ' * y.seq n) (x.seq n * δ'), Q.mul_comm (x.seq n) δ',
        ← Q.add_assoc (x.seq n * y.seq n)]
  rw [hexp] at hprod
  have hxy_le : x.seq n + y.seq n ≤ M := by
    have hxB := Q.le_trans (Q.le_abs_self (x.seq n)) (hBx n)
    have hyB := Q.le_trans (Q.le_abs_self (y.seq n)) (hBy n)
    exact Q.le_trans (Q.add_le_add hxB hyB) (by
      have := Q.add_le_add_left Q.zero_lt_one.1 (Bx + By); rwa [Q.add_zero] at this)
  have hmid : δ' * (x.seq n + y.seq n) ≤ ε / 2 := by
    have h1 := Q.mul_le_mul_of_nonneg_left hxy_le hδ'_pos.1
    have h2 := Q.mul_le_mul_of_nonneg_right hδ'_le hM_pos.1
    have e : δ * M = ε / 2 := by
      change (Q.inv M * (ε / 2)) * M = ε / 2
      rw [Q.mul_comm (Q.inv M), Q.mul_assoc, Q.mul_comm (Q.inv M) M, Q.mul_inv_cancel hM_pos.2.symm, Q.mul_one]
    rw [e] at h2; exact Q.le_trans h1 h2
  have htot : δ' * (x.seq n + y.seq n) + δ' * δ' ≤ ε := by
    have := Q.add_le_add hmid hδ'2; rwa [Q.half_add_half] at this
  have hfin := Q.add_le_add_left htot (x.seq n * y.seq n)
  rw [← Q.add_assoc] at hfin
  exact Q.le_trans hprod hfin

theorem R.zero_lt_one : (0 : R) < 1 := by
  rw [R.lt_iff_le_not_le]; constructor
  · intro ε hε; exact ⟨0, fun _ _ => Q.add_le_add Q.zero_lt_one.1 hε.1⟩
  · intro hle
    obtain ⟨N, hN⟩ := hle (1 / 2) (Q.half_pos Q.zero_lt_one)
    have h1 := hN N (Nat.le_refl N)
    change (1 : Q) ≤ 0 + 1 / 2 at h1
    rw [Q.zero_add] at h1
    have h2 := Q.add_lt_add_left (Q.half_pos Q.zero_lt_one) (1 / 2)
    rw [Q.add_zero, Q.half_add_half] at h2
    exact Q.not_le_of_lt h2 h1

/-! ### Section 2b: Derived `R` lemmas, `abs`, `min`, `max`, Completeness (`sInf`, `sSup`), `sqrt`, `pow` -/

theorem R.neg_le_neg {a b : R} (h : a ≤ b) : -b ≤ -a := by
  have h1 := R.add_le_add_right h (-a + -b)
  have eL : a + (-a + -b) = -b := by rw [← R.add_assoc, R.add_neg_cancel, R.zero_add]
  have eR : b + (-a + -b) = -a := by rw [R.add_comm (-a) (-b), ← R.add_assoc, R.add_neg_cancel, R.zero_add]
  rwa [eL, eR] at h1

theorem R.sub_nonneg {a b : R} : 0 ≤ a - b ↔ b ≤ a := by
  constructor
  · intro h
    have h1 := R.add_le_add_right h b
    rwa [R.zero_add, R.sub_eq_add_neg, R.add_assoc, R.add_comm (-b) b, R.add_neg_cancel, R.add_zero] at h1
  · intro h
    have h1 := R.add_le_add_right h (-b)
    rwa [R.add_neg_cancel] at h1

theorem R.mul_le_mul_of_nonneg_left {a b c : R} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  rw [← R.sub_nonneg] at h ⊢
  have : c * b - c * a = c * (b - a) := by
    rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.left_distrib, R.mul_neg]
  rw [this]; exact R.mul_nonneg hc h

theorem R.mul_le_mul_of_nonneg_right {a b c : R} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  rw [R.mul_comm a c, R.mul_comm b c]; exact R.mul_le_mul_of_nonneg_left h hc

theorem R.mul_pos {a b : R} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  refine ⟨R.mul_nonneg ha.1 hb.1, fun h0 => ?_⟩
  have h1 := congrArg (R.inv a * ·) h0.symm
  rw [← R.mul_assoc, R.mul_comm (R.inv a) a, R.mul_inv_cancel ha.2.symm, R.one_mul, R.mul_zero] at h1
  exact hb.2 h1.symm

theorem R.inv_pos {a : R} (ha : 0 < a) : 0 < R.inv a := by
  apply R.lt_of_not_le; intro hle
  have hneg : 0 ≤ -R.inv a := by have := R.neg_le_neg hle; rwa [R.neg_zero] at this
  have h1 : 0 ≤ a * (-R.inv a) := R.mul_nonneg ha.1 hneg
  rw [R.mul_neg, R.mul_inv_cancel ha.2.symm] at h1
  have h2 := R.neg_le_neg h1; rw [R.neg_neg, R.neg_zero] at h2
  exact R.not_le_of_lt R.zero_lt_one h2

theorem R.add_lt_add_right {a b : R} (h : a < b) (c : R) : a + c < b + c := by
  refine ⟨R.add_le_add_right h.1 c, fun heq => h.2 ?_⟩
  have h1 := congrArg (· + (-c)) heq
  rwa [R.add_assoc, R.add_neg_cancel, R.add_zero, R.add_assoc, R.add_neg_cancel, R.add_zero] at h1

theorem R.add_lt_add_left {a b : R} (h : a < b) (c : R) : c + a < c + b := by
  rw [R.add_comm c a, R.add_comm c b]; exact R.add_lt_add_right h c

theorem R.lt_trans {a b c : R} (h1 : a < b) (h2 : b < c) : a < c :=
  R.lt_iff_le_not_le.mpr ⟨R.le_trans h1.1 h2.1, fun hca => R.not_le_of_lt h1 (R.le_trans h2.1 hca)⟩

theorem R.lt_of_le_of_lt {a b c : R} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  R.lt_iff_le_not_le.mpr ⟨R.le_trans h1 h2.1, fun hca => R.not_le_of_lt h2 (R.le_trans hca h1)⟩

theorem R.lt_of_lt_of_le {a b c : R} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  R.lt_iff_le_not_le.mpr ⟨R.le_trans h1.1 h2, fun hca => R.not_le_of_lt h1 (R.le_trans h2 hca)⟩

theorem R.mul_lt_mul_of_pos_right {a b c : R} (h : a < b) (hc : 0 < c) : a * c < b * c := by
  rw [R.lt_iff_le_not_le]
  refine ⟨R.mul_le_mul_of_nonneg_right h.1 hc.1, fun hge => ?_⟩
  have hm := R.mul_le_mul_of_nonneg_right hge (R.inv_pos hc).1
  rw [R.mul_assoc, R.mul_inv_cancel hc.2.symm, R.mul_one,
      R.mul_assoc, R.mul_inv_cancel hc.2.symm, R.mul_one] at hm
  exact R.not_le_of_lt h hm

theorem R.mul_lt_mul_of_pos_left {a b c : R} (h : a < b) (hc : 0 < c) : c * a < c * b := by
  rw [R.mul_comm c a, R.mul_comm c b]; exact R.mul_lt_mul_of_pos_right h hc

theorem R.sq_nonneg (a : R) : 0 ≤ a * a := by
  rcases R.le_total 0 a with h | h
  · exact R.mul_nonneg h h
  · have hna : 0 ≤ -a := by have := R.neg_le_neg h; rwa [R.neg_zero] at this
    have := R.mul_nonneg hna hna
    rwa [R.neg_mul, R.mul_neg, R.neg_neg] at this

theorem R.ofQ_add (a b : Q) : R.ofQ (a + b) = R.ofQ a + R.ofQ b :=
  Quotient.sound fun ε hε => ⟨0, fun _ _ => by
    change Q.abs ((a + b) - (a + b)) < ε; rw [Q.sub_self]; unfold Q.abs; simp only [Q.le_refl, ↓reduceIte]; exact hε⟩

theorem R.ofQ_mul (a b : Q) : R.ofQ (a * b) = R.ofQ a * R.ofQ b :=
  Quotient.sound fun ε hε => ⟨0, fun _ _ => by
    change Q.abs ((a * b) - (a * b)) < ε; rw [Q.sub_self]; unfold Q.abs; simp only [Q.le_refl, ↓reduceIte]; exact hε⟩

theorem R.ofQ_neg (a : Q) : R.ofQ (-a) = -R.ofQ a :=
  Quotient.sound fun ε hε => ⟨0, fun _ _ => by
    change Q.abs ((-a) - (-a)) < ε; rw [Q.sub_self]; unfold Q.abs; simp only [Q.le_refl, ↓reduceIte]; exact hε⟩

theorem R.ofQ_le {a b : Q} : R.ofQ a ≤ R.ofQ b ↔ a ≤ b := by
  constructor
  · intro h
    apply Classical.byContradiction; intro hnot
    have hlt : b < a := Q.lt_of_not_le hnot
    have hdiff : 0 < a - b := by
      rw [Q.lt_iff_le_not_le]; refine ⟨Q.sub_nonneg.mpr hlt.1, fun hle => ?_⟩
      have h1 := Q.add_le_add_right hle b
      rw [Q.zero_add, Q.sub_eq_add_neg, Q.add_assoc, Q.add_comm (-b), Q.add_neg_cancel, Q.add_zero] at h1
      exact hlt.2 (Q.le_antisymm hlt.1 h1)
    obtain ⟨N, hN⟩ := h ((a - b) / 2) (Q.half_pos hdiff)
    have h1 := hN N (Nat.le_refl N)
    change a ≤ b + (a - b) / 2 at h1
    have h2 := Q.add_le_add_right h1 (-b)
    rw [Q.add_comm b, Q.add_assoc, Q.add_neg_cancel, Q.add_zero] at h2
    have h3 : (a - b) / 2 < a - b := by
      have := Q.add_lt_add_left (Q.half_pos hdiff) ((a - b) / 2)
      rwa [Q.add_zero, Q.half_add_half] at this
    exact Q.not_le_of_lt h3 h2
  · intro h ε hε
    exact ⟨0, fun _ _ => Q.le_trans h (by have := Q.add_le_add_left hε.1 b; rwa [Q.add_zero] at this)⟩

theorem R.ofQ_lt {a b : Q} : R.ofQ a < R.ofQ b ↔ a < b := by
  rw [R.lt_iff_le_not_le, Q.lt_iff_le_not_le, R.ofQ_le, R.ofQ_le]

theorem R.zero_lt_two : (0 : R) < 2 := R.ofQ_lt.mpr Q.zero_lt_two

theorem R.half_pos {ε : R} (h : 0 < ε) : 0 < ε / 2 := R.mul_pos h (R.inv_pos R.zero_lt_two)

theorem R.half_add_half (a : R) : a / 2 + a / 2 = a := by
  change a * R.inv 2 + a * R.inv 2 = a
  rw [← R.left_distrib]
  have h1 : R.inv 2 + R.inv 2 = (1 + 1) * R.inv 2 := by rw [R.right_distrib, R.one_mul]
  have h2 : (1 : R) + 1 = 2 := by
    change R.ofQ 1 + R.ofQ 1 = R.ofQ 2
    rw [← R.ofQ_add]
    exact congrArg R.ofQ (Quotient.sound (show QPre.equiv _ _ by unfold QPre.equiv QPre.add; dsimp))
  rw [h1, h2, R.mul_inv_cancel R.zero_lt_two.2.symm, R.mul_one]

theorem R.ofNat_add (m n : Nat) : R.ofNat (m + n) = R.ofNat m + R.ofNat n := by
  unfold R.ofNat; rw [Q.ofNat_add, R.ofQ_add]

theorem R.ofNat_mul (m n : Nat) : R.ofNat (m * n) = R.ofNat m * R.ofNat n := by
  unfold R.ofNat; rw [Q.ofNat_mul, R.ofQ_mul]

theorem R.ofNat_le {m n : Nat} (h : m ≤ n) : R.ofNat m ≤ R.ofNat n :=
  R.ofQ_le.mpr (Q.ofNat_le_ofNat h)

theorem R.ofNat_lt {m n : Nat} (h : m < n) : R.ofNat m < R.ofNat n :=
  R.ofQ_lt.mpr (Q.ofNat_lt_ofNat h)

theorem R.exists_rat_gt (x : R) : ∃ q : Q, x < R.ofQ q := by
  refine Quotient.inductionOn x fun a => ?_
  obtain ⟨B, _, hB⟩ := cauchy_bounded a
  refine ⟨B + 1, ?_⟩
  change R.lt (Quotient.mk RPre.setoid a) (R.ofQ (B + 1))
  rw [show R.lt (Quotient.mk RPre.setoid a) (R.ofQ (B + 1)) ↔
      R.le (Quotient.mk RPre.setoid a) (R.ofQ (B + 1)) ∧
      ¬ R.le (R.ofQ (B + 1)) (Quotient.mk RPre.setoid a) from R.lt_iff_le_not_le]
  constructor
  · intro ε hε
    refine ⟨0, fun n _ => ?_⟩
    have h1 := Q.le_trans (Q.le_abs_self (a.seq n)) (hB n)
    have h2 : B ≤ B + 1 := by have := Q.add_le_add_left Q.zero_lt_one.1 B; rwa [Q.add_zero] at this
    exact Q.le_trans (Q.le_trans h1 h2) (by have := Q.add_le_add_left hε.1 (B + 1); rwa [Q.add_zero] at this)
  · intro hle
    obtain ⟨N, hN⟩ := hle (1 / 2) (Q.half_pos Q.zero_lt_one)
    have h1 := hN N (Nat.le_refl N)
    change B + 1 ≤ a.seq N + 1 / 2 at h1
    have h2 := Q.le_trans (Q.le_abs_self (a.seq N)) (hB N)
    have h3 := Q.le_trans h1 (Q.add_le_add_right h2 (1 / 2))
    have h4 := Q.add_le_add_right h3 (-B)
    rw [Q.add_comm B 1, Q.add_assoc, Q.add_neg_cancel, Q.add_zero,
        Q.add_comm B (1 / 2), Q.add_assoc, Q.add_neg_cancel, Q.add_zero] at h4
    have h5 : (1 : Q) / 2 < 1 := by
      have := Q.add_lt_add_left (Q.half_pos Q.zero_lt_one) (1 / 2)
      rwa [Q.add_zero, Q.half_add_half] at this
    exact Q.not_le_of_lt h5 h4

theorem R.exists_nat_gt (x : R) : ∃ n : Nat, x < R.ofNat n := by
  obtain ⟨q, hq⟩ := R.exists_rat_gt x
  obtain ⟨n, hn⟩ := Q.exists_nat_gt q
  exact ⟨n, R.lt_trans hq (R.ofQ_lt.mpr hn)⟩

theorem R.exists_rat_between {x y : R} (h : x < y) : ∃ q : Q, x < R.ofQ q ∧ R.ofQ q < y := by
  have hpos : 0 < y - x := by
    rw [R.lt_iff_le_not_le]
    refine ⟨R.sub_nonneg.mpr h.1, fun hle => ?_⟩
    have h1 := R.add_le_add_right hle x
    rw [R.zero_add, R.sub_eq_add_neg, R.add_assoc, R.add_comm (-x), R.add_neg_cancel, R.add_zero] at h1
    exact R.not_le_of_lt h h1
  obtain ⟨N, hN⟩ := R.exists_nat_gt (R.inv (y - x))
  have hNpos : 0 < N + 1 := by omega
  let d : R := R.ofNat (N + 1)
  have hd_pos : 0 < d := R.ofNat_lt hNpos
  have h1d : R.inv d < y - x := by
    have hlt : R.inv (y - x) < d := R.lt_trans hN (R.ofNat_lt (by omega))
    have hm := R.mul_lt_mul_of_pos_right hlt (R.mul_pos hpos (R.inv_pos hd_pos))
    have eL : R.inv (y - x) * ((y - x) * R.inv d) = R.inv d := by
      rw [← R.mul_assoc, R.mul_comm (R.inv (y - x)), R.mul_inv_cancel hpos.2.symm, R.one_mul]
    have eR : d * ((y - x) * R.inv d) = y - x := by
      rw [R.mul_comm (y - x), ← R.mul_assoc, R.mul_inv_cancel hd_pos.2.symm, R.one_mul]
    rwa [eL, eR] at hm
  -- Now find integer m with m / (N+1) ∈ (x, y), i.e., x * d < m < y * d
  -- First shift so x * d + k > 0
  obtain ⟨K, hK⟩ := R.exists_nat_gt (-(x * d))
  have hpos_shift : 0 < x * d + R.ofNat K := by
    have := R.add_lt_add_left hK (x * d)
    rwa [R.add_neg_cancel] at this
  obtain ⟨M, hM⟩ := R.exists_nat_gt (x * d + R.ofNat K)
  -- Find smallest m ≤ M such that x * d + K < m
  have hex_min' : ∀ n : Nat, x * d + R.ofNat K < R.ofNat n →
      ∃ m : Nat, x * d + R.ofNat K < R.ofNat m ∧ R.ofNat m ≤ x * d + R.ofNat K + 1 := by
    intro n; induction n with
    | zero => intro h0; exfalso; exact R.not_le_of_lt (R.lt_trans hpos_shift h0) (R.le_refl 0)
    | succ k ih =>
      intro hk
      by_cases hprev : x * d + R.ofNat K < R.ofNat k
      · exact ih hprev
      · refine ⟨k + 1, hk, ?_⟩
        have hle : R.ofNat k ≤ x * d + R.ofNat K := by
          apply Classical.byContradiction; intro hnot; exact hprev (R.lt_of_not_le hnot)
        rw [R.ofNat_add]
        exact R.add_le_add_right hle 1
  obtain ⟨m, hm1, hm2⟩ := hex_min' M hM
  let q : Q := (Q.ofNat m - Q.ofNat K) * Q.inv (Q.ofNat (N + 1))
  refine ⟨q, ?_, ?_⟩
  · have hqR : R.ofQ q * d = R.ofNat m - R.ofNat K := by
      have h1 : q * Q.ofNat (N + 1) = Q.ofNat m - Q.ofNat K := by
        change ((Q.ofNat m - Q.ofNat K) * Q.inv (Q.ofNat (N + 1))) * Q.ofNat (N + 1) = _
        rw [Q.mul_assoc, Q.mul_comm (Q.inv _), Q.mul_inv_cancel (Q.ofNat_lt_ofNat hNpos).2.symm, Q.mul_one]
      have h2 := congrArg R.ofQ h1
      rw [R.ofQ_mul, Q.sub_eq_add_neg, R.ofQ_add, R.ofQ_neg] at h2
      exact h2
    have hxd : x * d < R.ofQ q * d := by
      rw [hqR]
      have := R.add_lt_add_right hm1 (-R.ofNat K)
      rwa [R.add_assoc, R.add_neg_cancel, R.add_zero] at this
    have hm' := R.mul_lt_mul_of_pos_right hxd (R.inv_pos hd_pos)
    rwa [R.mul_assoc, R.mul_inv_cancel hd_pos.2.symm, R.mul_one,
         R.mul_assoc, R.mul_inv_cancel hd_pos.2.symm, R.mul_one] at hm'
  · have hqR : R.ofQ q * d = R.ofNat m - R.ofNat K := by
      have h1 : q * Q.ofNat (N + 1) = Q.ofNat m - Q.ofNat K := by
        change ((Q.ofNat m - Q.ofNat K) * Q.inv (Q.ofNat (N + 1))) * Q.ofNat (N + 1) = _
        rw [Q.mul_assoc, Q.mul_comm (Q.inv _), Q.mul_inv_cancel (Q.ofNat_lt_ofNat hNpos).2.symm, Q.mul_one]
      have h2 := congrArg R.ofQ h1
      rw [R.ofQ_mul, Q.sub_eq_add_neg, R.ofQ_add, R.ofQ_neg] at h2
      exact h2
    have hqle : R.ofQ q * d ≤ x * d + 1 := by
      rw [hqR]
      have := R.add_le_add_right hm2 (-R.ofNat K)
      have eR : x * d + R.ofNat K + 1 + -R.ofNat K = x * d + 1 := by
        rw [R.add_assoc (x * d), R.add_comm (R.ofNat K) 1, ← R.add_assoc (x * d),
            R.add_assoc (x * d + 1), R.add_neg_cancel, R.add_zero]
      rwa [eR] at this
    have h1 : R.ofQ q ≤ x + R.inv d := by
      have hm' := R.mul_le_mul_of_nonneg_right hqle (R.inv_pos hd_pos).1
      rw [R.mul_assoc, R.mul_inv_cancel hd_pos.2.symm, R.mul_one,
          R.right_distrib, R.mul_assoc, R.mul_inv_cancel hd_pos.2.symm, R.mul_one, R.one_mul] at hm'
      exact hm'
    have h2 : x + R.inv d < y := by
      have := R.add_lt_add_left h1d x
      rwa [R.sub_eq_add_neg, R.add_comm y (-x), ← R.add_assoc, R.add_neg_cancel, R.zero_add] at this
    exact R.lt_of_le_of_lt h1 h2

noncomputable def R.abs (a : R) : R :=
  haveI := Classical.propDecidable (0 ≤ a)
  if 0 ≤ a then a else -a

noncomputable def R.min (a b : R) : R :=
  haveI := Classical.propDecidable (a ≤ b)
  if a ≤ b then a else b

noncomputable def R.max (a b : R) : R :=
  haveI := Classical.propDecidable (a ≤ b)
  if a ≤ b then b else a

theorem R.abs_nonneg (a : R) : 0 ≤ R.abs a := by
  unfold R.abs; split
  · assumption
  · rename_i h; have := R.neg_le_neg (R.lt_of_not_le h).1; rwa [R.neg_zero] at this

theorem R.le_abs_self (a : R) : a ≤ R.abs a := by
  unfold R.abs; split
  · exact R.le_refl a
  · rename_i h
    have hle := (R.lt_of_not_le h).1
    exact R.le_trans hle (by have := R.neg_le_neg hle; rwa [R.neg_zero] at this)

theorem R.neg_le_abs_self (a : R) : -a ≤ R.abs a := by
  unfold R.abs; split
  · rename_i h; exact R.le_trans (by have := R.neg_le_neg h; rwa [R.neg_zero] at this) h
  · exact R.le_refl (-a)

theorem R.abs_le {a b : R} : R.abs a ≤ b ↔ -b ≤ a ∧ a ≤ b := by
  constructor
  · intro h
    exact ⟨by have := R.neg_le_neg (R.le_trans (R.neg_le_abs_self a) h); rwa [R.neg_neg] at this,
           R.le_trans (R.le_abs_self a) h⟩
  · intro ⟨h1, h2⟩; unfold R.abs; split
    · exact h2
    · have := R.neg_le_neg h1; rwa [R.neg_neg] at this

theorem R.abs_add (a b : R) : R.abs (a + b) ≤ R.abs a + R.abs b := by
  rw [R.abs_le]; constructor
  · rw [R.neg_add]
    exact R.add_le_add (R.abs_le.mp (R.le_refl (R.abs a))).1 (R.abs_le.mp (R.le_refl (R.abs b))).1
  · exact R.add_le_add (R.le_abs_self a) (R.le_abs_self b)

theorem R.abs_neg (a : R) : R.abs (-a) = R.abs a := by
  apply R.le_antisymm
  · rw [R.abs_le]; exact ⟨R.neg_le_neg (R.le_abs_self a), R.neg_le_abs_self a⟩
  · rw [R.abs_le]
    have h := R.abs_le.mp (R.le_refl (R.abs (-a)))
    exact ⟨by have := R.neg_le_neg h.2; rwa [R.neg_neg] at this,
           by have := R.neg_le_neg h.1; rwa [R.neg_neg, R.neg_neg] at this⟩

theorem R.abs_sub_comm (a b : R) : R.abs (a - b) = R.abs (b - a) := by
  rw [← R.abs_neg (a - b)]
  congr 1; rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.neg_add, R.neg_neg, R.add_comm]

theorem R.abs_of_nonneg {a : R} (h : 0 ≤ a) : R.abs a = a := by
  unfold R.abs; simp only [h, ↓reduceIte]

theorem R.abs_mul (a b : R) : R.abs (a * b) = R.abs a * R.abs b := by
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
  · have hab := R.mul_nonneg ha hb
    unfold R.abs; simp only [hab, ha, hb, ↓reduceIte]
  · have hnb : 0 ≤ -b := by have := R.neg_le_neg (R.lt_of_not_le hb).1; rwa [R.neg_zero] at this
    have h4 : 0 ≤ -(a * b) := by rw [← R.mul_neg]; exact R.mul_nonneg ha hnb
    have h5 : a * b ≤ 0 := by have := R.neg_le_neg h4; rwa [R.neg_neg, R.neg_zero] at this
    unfold R.abs; simp only [ha, hb, ↓reduceIte]; split
    · rename_i hab; have h0 := R.le_antisymm h5 hab; rw [R.mul_neg, h0, R.neg_zero]
    · rw [R.mul_neg]
  · have hna : 0 ≤ -a := by have := R.neg_le_neg (R.lt_of_not_le ha).1; rwa [R.neg_zero] at this
    have h4 : 0 ≤ -(a * b) := by rw [← R.neg_mul]; exact R.mul_nonneg hna hb
    have h5 : a * b ≤ 0 := by have := R.neg_le_neg h4; rwa [R.neg_neg, R.neg_zero] at this
    unfold R.abs; simp only [ha, hb, ↓reduceIte]; split
    · rename_i hab; have h0 := R.le_antisymm h5 hab; rw [R.neg_mul, h0, R.neg_zero]
    · rw [R.neg_mul]
  · have hna : 0 ≤ -a := by have := R.neg_le_neg (R.lt_of_not_le ha).1; rwa [R.neg_zero] at this
    have hnb : 0 ≤ -b := by have := R.neg_le_neg (R.lt_of_not_le hb).1; rwa [R.neg_zero] at this
    have hab : 0 ≤ a * b := by have := R.mul_nonneg hna hnb; rwa [R.neg_mul, R.mul_neg, R.neg_neg] at this
    unfold R.abs; simp only [hab, ha, hb, ↓reduceIte, R.neg_mul, R.mul_neg, R.neg_neg]

theorem R.min_le_left (a b : R) : R.min a b ≤ a := by
  unfold R.min; split
  · exact R.le_refl a
  · rename_i h; exact (R.lt_of_not_le h).1

theorem R.min_le_right (a b : R) : R.min a b ≤ b := by
  unfold R.min; split
  · assumption
  · exact R.le_refl b

theorem R.le_min {a b c : R} (h1 : c ≤ a) (h2 : c ≤ b) : c ≤ R.min a b := by
  unfold R.min; split <;> assumption

theorem R.lt_min {a b c : R} (h1 : c < a) (h2 : c < b) : c < R.min a b := by
  unfold R.min; split <;> assumption

theorem R.le_max_left (a b : R) : a ≤ R.max a b := by
  unfold R.max; split
  · assumption
  · exact R.le_refl a

theorem R.le_max_right (a b : R) : b ≤ R.max a b := by
  unfold R.max; split
  · exact R.le_refl b
  · rename_i h; exact (R.lt_of_not_le h).1

/-! ### Completeness of `R` (`sInf`, `sSup`, `sqrt`, `pow`) -/

private noncomputable def bisectStep (S : R → Prop) (p : Q × Q) : Q × Q :=
  let mid := (p.1 + p.2) / 2
  haveI := Classical.propDecidable (∀ x, S x → R.ofQ mid ≤ x)
  if ∀ x, S x → R.ofQ mid ≤ x then (mid, p.2) else (p.1, mid)

private noncomputable def bisectSeq (S : R → Prop) (lo hi : Q) : Nat → Q × Q
  | 0 => (lo, hi)
  | n + 1 => bisectStep S (bisectSeq S lo hi n)

private theorem bisect_props (S : R → Prop) (lo hi : Q)
    (hlo : ∀ x, S x → R.ofQ lo ≤ x) (hhi : ∃ x, S x ∧ x ≤ R.ofQ hi) (hlh : lo ≤ hi) :
    ∀ n, (∀ x, S x → R.ofQ (bisectSeq S lo hi n).1 ≤ x) ∧
         (∃ x, S x ∧ x ≤ R.ofQ (bisectSeq S lo hi n).2) ∧
         (bisectSeq S lo hi n).2 - (bisectSeq S lo hi n).1 = (hi - lo) * Q.inv (Q.pow 2 n) ∧
         (bisectSeq S lo hi n).1 ≤ (bisectSeq S lo hi n).2 := by
  intro n; induction n with
  | zero =>
    refine ⟨hlo, hhi, ?_, hlh⟩
    change hi - lo = (hi - lo) * Q.inv 1
    have h1 : Q.inv (1 : Q) = 1 := by
      have := Q.mul_inv_cancel Q.zero_lt_one.2.symm; rwa [Q.one_mul] at this
    rw [h1, Q.mul_one]
  | succ k ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    let p := bisectSeq S lo hi k
    let mid := (p.1 + p.2) / 2
    have hstep_len : p.2 - mid = (p.2 - p.1) / 2 ∧ mid - p.1 = (p.2 - p.1) / 2 := by
      have hmid_add : mid + mid = p.1 + p.2 := Q.half_add_half (p.1 + p.2)
      have hsub1 : (p.2 - mid) + (p.2 - mid) = p.2 - p.1 := by
        have e : (p.2 - mid) + (p.2 - mid) = (p.2 + p.2) - (mid + mid) := by
          rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add]
          rw [Q.add_assoc p.2 (-mid), ← Q.add_assoc (-mid) p.2, Q.add_comm (-mid) p.2,
              Q.add_assoc p.2 (-mid), ← Q.add_assoc]
        rw [e, hmid_add, Q.sub_eq_add_neg, Q.neg_add, Q.add_assoc p.2 p.2,
            Q.add_comm (-p.1) (-p.2), ← Q.add_assoc p.2 (-p.2), Q.add_neg_cancel, Q.zero_add,
            ← Q.sub_eq_add_neg]
      have hsub2 : (mid - p.1) + (mid - p.1) = p.2 - p.1 := by
        have e : (mid - p.1) + (mid - p.1) = (mid + mid) - (p.1 + p.1) := by
          rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add]
          rw [Q.add_assoc mid (-p.1), ← Q.add_assoc (-p.1) mid, Q.add_comm (-p.1) mid,
              Q.add_assoc mid (-p.1), ← Q.add_assoc]
        rw [e, hmid_add, Q.sub_eq_add_neg, Q.neg_add, Q.add_comm p.1 p.2, Q.add_assoc p.2 p.1,
            ← Q.add_assoc p.1 (-p.1), Q.add_neg_cancel, Q.zero_add, ← Q.sub_eq_add_neg]
      have half_eq : ∀ u v : Q, u + u = v → u = v / 2 := by
        intro u v huv
        have h2u : 2 * u = v := by
          have h2 : (2 : Q) = 1 + 1 := (Quotient.sound (show QPre.equiv _ _ by unfold QPre.equiv QPre.add; dsimp)).symm
          rw [h2, Q.right_distrib, Q.one_mul]; exact huv
        have hm := congrArg (· * Q.inv 2) h2u
        rw [Q.mul_comm 2 u, Q.mul_assoc, Q.mul_inv_cancel Q.zero_lt_two.2.symm, Q.mul_one] at hm
        exact hm
      exact ⟨half_eq _ _ hsub1, half_eq _ _ hsub2⟩
    have hpow_step : (p.2 - p.1) / 2 = (hi - lo) * Q.inv (Q.pow 2 (k + 1)) := by
      change (p.2 - p.1) * Q.inv 2 = _
      rw [h3, Q.mul_assoc]; congr 1
      have hinv : Q.inv (Q.pow 2 k) * Q.inv 2 = Q.inv (Q.pow 2 (k + 1)) := by
        have hp : Q.pow 2 (k + 1) ≠ 0 := (Q.pow_pos Q.zero_lt_two (k + 1)).2.symm
        have h1 : Q.pow 2 (k + 1) * (Q.inv (Q.pow 2 k) * Q.inv 2) = 1 := by
          rw [Q.pow, Q.mul_assoc, ← Q.mul_assoc 2, Q.mul_comm 2 (Q.inv (Q.pow 2 k)),
              Q.mul_assoc (Q.inv (Q.pow 2 k)), Q.mul_inv_cancel Q.zero_lt_two.2.symm,
              Q.mul_one, Q.mul_inv_cancel (Q.pow_pos Q.zero_lt_two k).2.symm]
        have h2 := congrArg (Q.inv (Q.pow 2 (k + 1)) * ·) h1
        rwa [← Q.mul_assoc, Q.mul_comm (Q.inv _), Q.mul_inv_cancel hp, Q.one_mul, Q.mul_one] at h2
      exact hinv
    have hnonneg : 0 ≤ (p.2 - p.1) / 2 :=
      Q.mul_nonneg (Q.sub_nonneg.mpr h4) (Q.inv_pos Q.zero_lt_two).1
    change (∀ x, S x → R.ofQ (bisectStep S p).1 ≤ x) ∧
           (∃ x, S x ∧ x ≤ R.ofQ (bisectStep S p).2) ∧
           (bisectStep S p).2 - (bisectStep S p).1 = (hi - lo) * Q.inv (Q.pow 2 (k + 1)) ∧
           (bisectStep S p).1 ≤ (bisectStep S p).2
    unfold bisectStep; dsimp only; split
    · rename_i hmid
      refine ⟨hmid, h2, by rw [hstep_len.1, hpow_step], Q.sub_nonneg.mp (by rw [hstep_len.1]; exact hnonneg)⟩
    · rename_i hnmid
      have hex : ∃ x, S x ∧ x ≤ R.ofQ mid := by
        apply Classical.byContradiction; intro hno; apply hnmid; intro x hx
        apply Classical.byContradiction; intro hnot
        exact hno ⟨x, hx, (R.lt_of_not_le hnot).1⟩
      refine ⟨h1, hex, by rw [hstep_len.2, hpow_step], Q.sub_nonneg.mp (by rw [hstep_len.2]; exact hnonneg)⟩

private theorem bisect_mono (S : R → Prop) (lo hi : Q) (hlh : lo ≤ hi)
    (hlo : ∀ x, S x → R.ofQ lo ≤ x) (hhi : ∃ x, S x ∧ x ≤ R.ofQ hi) :
    ∀ m n, m ≤ n → (bisectSeq S lo hi m).1 ≤ (bisectSeq S lo hi n).1 ∧
                    (bisectSeq S lo hi n).2 ≤ (bisectSeq S lo hi m).2 := by
  have hstep : ∀ k, (bisectSeq S lo hi k).1 ≤ (bisectSeq S lo hi (k + 1)).1 ∧
                    (bisectSeq S lo hi (k + 1)).2 ≤ (bisectSeq S lo hi k).2 := by
    intro k
    have hp := (bisect_props S lo hi hlo hhi hlh k).2.2.2
    let p := bisectSeq S lo hi k
    let mid := (p.1 + p.2) / 2
    have h1 : p.1 ≤ mid := by
      have h2 := Q.add_le_add_left hp p.1
      have h3 := Q.mul_le_mul_of_nonneg_right h2 (Q.inv_pos Q.zero_lt_two).1
      have eL : (p.1 + p.1) * Q.inv 2 = p.1 := by
        rw [Q.right_distrib]; exact Q.half_add_half p.1
      rwa [eL] at h3
    have h2 : mid ≤ p.2 := by
      have h2' := Q.add_le_add_right hp p.2
      have h3 := Q.mul_le_mul_of_nonneg_right h2' (Q.inv_pos Q.zero_lt_two).1
      have eR : (p.2 + p.2) * Q.inv 2 = p.2 := by
        rw [Q.right_distrib]; exact Q.half_add_half p.2
      rwa [eR] at h3
    change p.1 ≤ (bisectStep S p).1 ∧ (bisectStep S p).2 ≤ p.2
    unfold bisectStep; dsimp only; split
    · exact ⟨h1, Q.le_refl _⟩
    · exact ⟨Q.le_refl _, h2⟩
  intro m n hmn
  induction hmn with
  | refl => exact ⟨Q.le_refl _, Q.le_refl _⟩
  | step _ ih =>
    rename_i k _
    exact ⟨Q.le_trans ih.1 (hstep k).1, Q.le_trans (hstep k).2 ih.2⟩

theorem R.exists_sInf {S : R → Prop} (hne : ∃ x, S x) (hbdd : ∃ L, ∀ x, S x → L ≤ x) :
    ∃ m : R, (∀ x, S x → m ≤ x) ∧ (∀ y, (∀ x, S x → y ≤ x) → y ≤ m) := by
  obtain ⟨x0, hx0⟩ := hne
  obtain ⟨L, hL⟩ := hbdd
  obtain ⟨qhi, hqhi⟩ := R.exists_rat_gt x0
  obtain ⟨qlo', hqlo'⟩ := R.exists_rat_gt (-L)
  let qlo : Q := -qlo'
  have hlo : ∀ x, S x → R.ofQ qlo ≤ x := fun x hx => by
    have h1 : R.ofQ qlo < L := by
      rw [R.ofQ_neg]; have := R.neg_le_neg hqlo'.1
      rw [R.neg_neg] at this
      exact R.lt_iff_le_not_le.mpr ⟨this, fun hle => R.not_le_of_lt hqlo' (by
        have := R.neg_le_neg hle; rwa [R.neg_neg] at this)⟩
    exact R.le_trans h1.1 (hL x hx)
  have hhi : ∃ x, S x ∧ x ≤ R.ofQ qhi := ⟨x0, hx0, hqhi.1⟩
  have hlh : qlo ≤ qhi := R.ofQ_le.mp (R.le_trans (hlo x0 hx0) hqhi.1)
  have hprops := bisect_props S qlo qhi hlo hhi hlh
  have hmono := bisect_mono S qlo qhi hlh hlo hhi
  have hcauchy : IsCauchy (fun n => (bisectSeq S qlo qhi n).1) := fun ε hε => by
    obtain ⟨N, hN⟩ := Q.exists_pow_half_lt (M := qhi - qlo) hε
    refine ⟨N, fun m n hm hn => ?_⟩
    have hbound : ∀ k, N ≤ k → Q.abs ((bisectSeq S qlo qhi k).1 - (bisectSeq S qlo qhi N).1) < ε := by
      intro k hk
      have hge : (bisectSeq S qlo qhi N).1 ≤ (bisectSeq S qlo qhi k).1 := (hmono N k hk).1
      have hle1 : (bisectSeq S qlo qhi k).1 ≤ (bisectSeq S qlo qhi k).2 := (hprops k).2.2.2
      have hle2 : (bisectSeq S qlo qhi k).2 ≤ (bisectSeq S qlo qhi N).2 := (hmono N k hk).2
      have hdiff_nn : 0 ≤ (bisectSeq S qlo qhi k).1 - (bisectSeq S qlo qhi N).1 := Q.sub_nonneg.mpr hge
      have hdiff_le : (bisectSeq S qlo qhi k).1 - (bisectSeq S qlo qhi N).1 ≤
                      (bisectSeq S qlo qhi N).2 - (bisectSeq S qlo qhi N).1 :=
        Q.add_le_add_right (Q.le_trans hle1 hle2) _
      rw [(hprops N).2.2.1] at hdiff_le
      have habs : Q.abs ((bisectSeq S qlo qhi k).1 - (bisectSeq S qlo qhi N).1) =
                  (bisectSeq S qlo qhi k).1 - (bisectSeq S qlo qhi N).1 := by
        unfold Q.abs; simp only [hdiff_nn, ↓reduceIte]
      rw [habs]; exact Q.lt_of_le_of_lt hdiff_le hN
    -- Actually both a m and a n lie in [lo N, hi N] so |a m - a n| ≤ hi N - lo N < ε
    have hm1 : (bisectSeq S qlo qhi N).1 ≤ (bisectSeq S qlo qhi m).1 := (hmono N m hm).1
    have hm2 : (bisectSeq S qlo qhi m).1 ≤ (bisectSeq S qlo qhi N).2 :=
      Q.le_trans (hprops m).2.2.2 (hmono N m hm).2
    have hn1 : (bisectSeq S qlo qhi N).1 ≤ (bisectSeq S qlo qhi n).1 := (hmono N n hn).1
    have hn2 : (bisectSeq S qlo qhi n).1 ≤ (bisectSeq S qlo qhi N).2 :=
      Q.le_trans (hprops n).2.2.2 (hmono N n hn).2
    have hdiff_le : Q.abs ((bisectSeq S qlo qhi m).1 - (bisectSeq S qlo qhi n).1) ≤
                    (bisectSeq S qlo qhi N).2 - (bisectSeq S qlo qhi N).1 := by
      rw [Q.abs_le]; constructor
      · have h1 := Q.add_le_add hm1 (Q.neg_le_neg hn2)
        have e : -((bisectSeq S qlo qhi N).2 - (bisectSeq S qlo qhi N).1) =
                 (bisectSeq S qlo qhi N).1 + -(bisectSeq S qlo qhi N).2 := by
          rw [Q.sub_eq_add_neg, Q.neg_add, Q.neg_neg, Q.add_comm]
        rwa [e]
      · exact Q.add_le_add hm2 (Q.neg_le_neg hn1)
    rw [(hprops N).2.2.1] at hdiff_le
    exact Q.lt_of_le_of_lt hdiff_le hN
  let mPre : RPre := ⟨fun n => (bisectSeq S qlo qhi n).1, hcauchy⟩
  let m : R := Quotient.mk RPre.setoid mPre
  refine ⟨m, ?_, ?_⟩
  · intro x hx
    apply Classical.byContradiction; intro hnot
    have hlt : x < m := R.lt_of_not_le hnot
    obtain ⟨q, hxq, hqm⟩ := R.exists_rat_between hlt
    -- Since q < m, eventually lo n > q, contradicting lo n ≤ x < q
    have hnotle : ¬ R.le m (R.ofQ q) := R.not_le_of_lt hqm
    have hex : ∃ n, q < (bisectSeq S qlo qhi n).1 := by
      apply Classical.byContradiction; intro hno
      apply hnotle; intro ε hε; refine ⟨0, fun n _ => ?_⟩
      have hle : (bisectSeq S qlo qhi n).1 ≤ q := by
        apply Classical.byContradiction; intro hnle; exact hno ⟨n, Q.lt_of_not_le hnle⟩
      exact Q.le_trans hle (by have := Q.add_le_add_left hε.1 q; rwa [Q.add_zero] at this)
    obtain ⟨n, hn⟩ := hex
    have h1 : R.ofQ q < R.ofQ (bisectSeq S qlo qhi n).1 := R.ofQ_lt.mpr hn
    have h2 : R.ofQ (bisectSeq S qlo qhi n).1 ≤ x := (hprops n).1 x hx
    exact R.not_le_of_lt (R.lt_trans hxq h1) h2
  · intro y hy
    apply Classical.byContradiction; intro hnot
    have hlt : m < y := R.lt_of_not_le hnot
    obtain ⟨q1, hmq1, hq1y⟩ := R.exists_rat_between hlt
    obtain ⟨q2, hq12, hq2y⟩ := R.exists_rat_between hq1y
    -- Choose N large enough that hi N - lo N < q2 - q1, and lo N ≤ q1
    have hdiff : 0 < q2 - q1 := by
      have hlt' := R.ofQ_lt.mp hq12
      rw [Q.lt_iff_le_not_le]; refine ⟨Q.sub_nonneg.mpr hlt'.1, fun hle => ?_⟩
      have h1 := Q.add_le_add_right hle q1
      rw [Q.zero_add, Q.sub_eq_add_neg, Q.add_assoc, Q.add_comm (-q1), Q.add_neg_cancel, Q.add_zero] at h1
      exact Q.not_le_of_lt hlt' h1
    obtain ⟨N, hN⟩ := Q.exists_pow_half_lt (M := qhi - qlo) hdiff
    -- lo N ≤ m < q1
    have hlo_le_m : R.ofQ (bisectSeq S qlo qhi N).1 ≤ m := by
      intro ε hε; refine ⟨N, fun n hn => ?_⟩
      change (bisectSeq S qlo qhi N).1 ≤ (bisectSeq S qlo qhi n).1 + ε
      exact Q.le_trans (hmono N n hn).1 (by have := Q.add_le_add_left hε.1 (bisectSeq S qlo qhi n).1; rwa [Q.add_zero] at this)
    have hlo_lt_q1 : (bisectSeq S qlo qhi N).1 < q1 := R.ofQ_lt.mp (R.lt_of_le_of_lt hlo_le_m hmq1)
    have hhi_lt_q2 : (bisectSeq S qlo qhi N).2 < q2 := by
      have e : (bisectSeq S qlo qhi N).2 = (bisectSeq S qlo qhi N).1 + ((bisectSeq S qlo qhi N).2 - (bisectSeq S qlo qhi N).1) := by
        rw [Q.sub_eq_add_neg, Q.add_comm _ (-(bisectSeq S qlo qhi N).1), ← Q.add_assoc,
            Q.add_neg_cancel, Q.zero_add]
      rw [e, (hprops N).2.2.1]
      have hsum := Q.lt_trans (Q.add_lt_add_right hlo_lt_q1 _) (Q.add_lt_add_left hN q1)
      have eR : q1 + (q2 - q1) = q2 := by
        rw [Q.sub_eq_add_neg, Q.add_comm q2, ← Q.add_assoc, Q.add_neg_cancel, Q.zero_add]
      rwa [eR] at hsum
    obtain ⟨x, hxS, hx_le⟩ := (hprops N).2.1
    have hx_lt_y : x < y := R.lt_of_le_of_lt hx_le (R.lt_trans (R.ofQ_lt.mpr hhi_lt_q2) hq2y)
    exact R.not_le_of_lt hx_lt_y (hy x hxS)

theorem R.exists_sSup {S : R → Prop} (hne : ∃ x, S x) (hbdd : ∃ U, ∀ x, S x → x ≤ U) :
    ∃ M : R, (∀ x, S x → x ≤ M) ∧ (∀ y, (∀ x, S x → x ≤ y) → M ≤ y) := by
  let S' : R → Prop := fun z => S (-z)
  have hne' : ∃ z, S' z := by obtain ⟨x, hx⟩ := hne; exact ⟨-x, by change S (-(-x)); rwa [R.neg_neg]⟩
  have hbdd' : ∃ L, ∀ z, S' z → L ≤ z := by
    obtain ⟨U, hU⟩ := hbdd
    exact ⟨-U, fun z hz => by have := R.neg_le_neg (hU (-z) hz); rwa [R.neg_neg] at this⟩
  obtain ⟨m, hm1, hm2⟩ := R.exists_sInf hne' hbdd'
  refine ⟨-m, fun x hx => ?_, fun y hy => ?_⟩
  · have := R.neg_le_neg (hm1 (-x) (by change S (-(-x)); rwa [R.neg_neg]))
    rwa [R.neg_neg] at this
  · have := R.neg_le_neg (hm2 (-y) (fun z hz => by
      have := R.neg_le_neg (hy (-z) hz); rwa [R.neg_neg] at this))
    rwa [R.neg_neg] at this

noncomputable def R.sqrt (x : R) : R :=
  haveI := Classical.propDecidable (0 ≤ x)
  if h : 0 ≤ x then
    let S : R → Prop := fun y => 0 ≤ y ∧ y * y ≤ x
    have hne : ∃ y, S y := ⟨0, R.le_refl 0, by rwa [R.zero_mul]⟩
    have hbdd : ∃ U, ∀ y, S y → y ≤ U := ⟨x + 1, fun y ⟨hy0, hy2⟩ => by
      rcases R.le_total y 1 with h1 | h1
      · exact R.le_trans h1 (by have := R.add_le_add_right h 1; rwa [R.zero_add] at this)
      · have hy_le : y ≤ y * y := by
          have := R.mul_le_mul_of_nonneg_left h1 hy0; rwa [R.mul_one] at this
        exact R.le_trans (R.le_trans hy_le hy2) (by
          have := R.add_le_add_left R.zero_lt_one.1 x; rwa [R.add_zero] at this)⟩
    Classical.choose (R.exists_sSup hne hbdd)
  else 0

theorem R.sqrt_nonneg (x : R) : 0 ≤ R.sqrt x := by
  unfold R.sqrt; split
  · rename_i h
    have hspec := Classical.choose_spec (R.exists_sSup (S := fun y => 0 ≤ y ∧ y * y ≤ x)
      ⟨0, R.le_refl 0, by rwa [R.zero_mul]⟩
      ⟨x + 1, fun y ⟨hy0, hy2⟩ => by
        rcases R.le_total y 1 with h1 | h1
        · exact R.le_trans h1 (by have := R.add_le_add_right h 1; rwa [R.zero_add] at this)
        · have hy_le : y ≤ y * y := by
            have := R.mul_le_mul_of_nonneg_left h1 hy0; rwa [R.mul_one] at this
          exact R.le_trans (R.le_trans hy_le hy2) (by
            have := R.add_le_add_left R.zero_lt_one.1 x; rwa [R.add_zero] at this)⟩)
    exact hspec.1 0 ⟨R.le_refl 0, by rwa [R.zero_mul]⟩
  · exact R.le_refl 0

theorem R.sqrt_mul_self {x : R} (hx : 0 ≤ x) : R.sqrt x * R.sqrt x = x := by
  let s := R.sqrt x
  have hs0 : 0 ≤ s := R.sqrt_nonneg x
  have hspec : (∀ y, (0 ≤ y ∧ y * y ≤ x) → y ≤ s) ∧
               (∀ U, (∀ y, (0 ≤ y ∧ y * y ≤ x) → y ≤ U) → s ≤ U) := by
    have hsup := R.exists_sSup (S := fun y => 0 ≤ y ∧ y * y ≤ x)
      ⟨0, R.le_refl 0, by rwa [R.zero_mul]⟩
      ⟨x + 1, fun y ⟨hy0, hy2⟩ => by
        rcases R.le_total y 1 with h1 | h1
        · exact R.le_trans h1 (by have := R.add_le_add_right hx 1; rwa [R.zero_add] at this)
        · have hy_le : y ≤ y * y := by
            have := R.mul_le_mul_of_nonneg_left h1 hy0; rwa [R.mul_one] at this
          exact R.le_trans (R.le_trans hy_le hy2) (by
            have := R.add_le_add_left R.zero_lt_one.1 x; rwa [R.add_zero] at this)⟩
    have heq : s = Classical.choose hsup := by
      change R.sqrt x = _; unfold R.sqrt; simp only [hx, ↓reduceDIte]
    rw [heq]; exact Classical.choose_spec hsup
  apply R.le_antisymm
  · apply Classical.byContradiction; intro hnot
    have hlt : x < s * s := R.lt_of_not_le hnot
    have hspos : 0 < s := by
      refine ⟨hs0, fun h0 => ?_⟩
      rw [← h0, R.zero_mul] at hlt; exact R.not_le_of_lt hlt hx
    -- Pick ε = min (s / 2) ((s * s - x) / (2 * s)) > 0, then (s - ε)^2 > x, so s - ε is an upper bound!
    have hdiff : 0 < s * s - x := by
      rw [R.lt_iff_le_not_le]; refine ⟨R.sub_nonneg.mpr hlt.1, fun hle => ?_⟩
      have := R.add_le_add_right hle x
      rw [R.zero_add, R.sub_eq_add_neg, R.add_assoc, R.add_comm (-x), R.add_neg_cancel, R.add_zero] at this
      exact R.not_le_of_lt hlt this
    let ε := R.min (s / 2) ((s * s - x) * R.inv (2 * s + 1))
    have h2s1 : 0 < 2 * s + 1 :=
      R.lt_of_le_of_lt (R.mul_nonneg R.zero_lt_two.1 hs0) (by
        have := R.add_lt_add_left R.zero_lt_one (2 * s); rwa [R.add_zero] at this)
    have hε_pos : 0 < ε := R.lt_min (R.half_pos hspos) (R.mul_pos hdiff (R.inv_pos h2s1))
    have hε_le1 : ε ≤ s / 2 := R.min_le_left _ _
    have hε_le2 : ε ≤ (s * s - x) * R.inv (2 * s + 1) := R.min_le_right _ _
    have hsε_pos : 0 ≤ s - ε := R.sub_nonneg.mpr (R.le_trans hε_le1 (by
      have := R.add_le_add_left (R.half_pos hspos).1 (s / 2); rwa [R.add_zero, R.half_add_half] at this))
    have hsq_gt : x < (s - ε) * (s - ε) := by
      have hexp : (s - ε) * (s - ε) = s * s - 2 * s * ε + ε * ε := by
        have h2 : (2 : R) = 1 + 1 := by
          change R.ofQ 2 = R.ofQ 1 + R.ofQ 1; rw [← R.ofQ_add]
          exact congrArg R.ofQ (Quotient.sound (show QPre.equiv _ _ by unfold QPre.equiv QPre.add; dsimp))
        rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.left_distrib, R.right_distrib, R.right_distrib,
            R.neg_mul, R.mul_neg, R.mul_neg, R.neg_mul, R.neg_neg, R.mul_comm ε s, h2, R.right_distrib,
            R.one_mul, R.right_distrib, R.neg_add, ← R.add_assoc (s * s + -(s * ε)),
            R.add_assoc (s * s) (-(s * ε)) (-(s * ε)), ← R.add_assoc (s * s)]
      have h2s_lt : 2 * s * ε < s * s - x := by
        have h1 : 2 * s * ε < (2 * s + 1) * ε := by
          have hlt' : 2 * s < 2 * s + 1 := by
            have := R.add_lt_add_left R.zero_lt_one (2 * s); rwa [R.add_zero] at this
          exact R.mul_lt_mul_of_pos_right hlt' hε_pos
        have h2 : (2 * s + 1) * ε ≤ s * s - x := by
          have hm := R.mul_le_mul_of_nonneg_left hε_le2 h2s1.1
          rwa [R.mul_comm (s * s - x), ← R.mul_assoc, R.mul_inv_cancel h2s1.2.symm, R.one_mul] at hm
        exact R.lt_of_lt_of_le h1 h2
      have h3 : x < s * s - 2 * s * ε := by
        have := R.add_lt_add_left h2s_lt (x - 2 * s * ε)
        have eL : x - 2 * s * ε + 2 * s * ε = x := by
          rw [R.sub_eq_add_neg, R.add_assoc, R.add_comm (-(2 * s * ε)), R.add_neg_cancel, R.add_zero]
        have eR : x - 2 * s * ε + (s * s - x) = s * s - 2 * s * ε := by
          rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.sub_eq_add_neg, R.add_comm x, R.add_assoc,
              ← R.add_assoc x, R.add_comm x (s * s), R.add_assoc (s * s), R.add_neg_cancel,
              R.add_zero, R.add_comm]
        rwa [eL, eR] at this
      rw [hexp]
      exact R.lt_of_lt_of_le h3 (by have := R.add_le_add_left (R.sq_nonneg ε) (s * s - 2 * s * ε); rwa [R.add_zero] at this)
    have hub : ∀ y, (0 ≤ y ∧ y * y ≤ x) → y ≤ s - ε := fun y ⟨hy0, hy2⟩ => by
      apply Classical.byContradiction; intro hny
      have hlt_y : s - ε < y := R.lt_of_not_le hny
      have hsq_le : (s - ε) * (s - ε) ≤ y * y :=
        R.le_trans (R.mul_le_mul_of_nonneg_left hlt_y.1 hsε_pos) (R.mul_le_mul_of_nonneg_right hlt_y.1 hy0)
      exact R.not_le_of_lt (R.lt_of_lt_of_le hsq_gt hsq_le) hy2
    have hcontra := hspec.2 (s - ε) hub
    have hlt_s : s - ε < s := by
      have := R.add_lt_add_left hε_pos (s - ε)
      rwa [R.add_zero, R.sub_eq_add_neg, R.add_assoc, R.add_comm (-ε), R.add_neg_cancel, R.add_zero] at this
    exact R.not_le_of_lt hlt_s hcontra
  · apply Classical.byContradiction; intro hnot
    have hlt : s * s < x := R.lt_of_not_le hnot
    have hdiff : 0 < x - s * s := by
      rw [R.lt_iff_le_not_le]; refine ⟨R.sub_nonneg.mpr hlt.1, fun hle => ?_⟩
      have := R.add_le_add_right hle (s * s)
      rw [R.zero_add, R.sub_eq_add_neg, R.add_assoc, R.add_comm (-(s * s)), R.add_neg_cancel, R.add_zero] at this
      exact R.not_le_of_lt hlt this
    let ε := R.min 1 ((x - s * s) * R.inv (2 * s + 1))
    have h2s1 : 0 < 2 * s + 1 :=
      R.lt_of_le_of_lt (R.mul_nonneg R.zero_lt_two.1 hs0) (by
        have := R.add_lt_add_left R.zero_lt_one (2 * s); rwa [R.add_zero] at this)
    have hε_pos : 0 < ε := R.lt_min R.zero_lt_one (R.mul_pos hdiff (R.inv_pos h2s1))
    have hε_le1 : ε ≤ 1 := R.min_le_left _ _
    have hε_le2 : ε ≤ (x - s * s) * R.inv (2 * s + 1) := R.min_le_right _ _
    have hsq_le : (s + ε) * (s + ε) ≤ x := by
      have hexp : (s + ε) * (s + ε) = s * s + 2 * s * ε + ε * ε := by
        have h2 : (2 : R) = 1 + 1 := by
          change R.ofQ 2 = R.ofQ 1 + R.ofQ 1; rw [← R.ofQ_add]
          exact congrArg R.ofQ (Quotient.sound (show QPre.equiv _ _ by unfold QPre.equiv QPre.add; dsimp))
        rw [R.left_distrib, R.right_distrib, R.right_distrib, R.mul_comm ε s, h2,
            R.right_distrib, R.one_mul, R.right_distrib, R.add_assoc (s * s),
            ← R.add_assoc (s * ε) (s * ε), ← R.add_assoc (s * s)]
      have hε2 : ε * ε ≤ ε := by
        have := R.mul_le_mul_of_nonneg_left hε_le1 hε_pos.1; rwa [R.mul_one] at this
      have hsum : 2 * s * ε + ε * ε ≤ (2 * s + 1) * ε := by
        rw [R.right_distrib, R.one_mul]; exact R.add_le_add_left hε2 _
      have hbound : (2 * s + 1) * ε ≤ x - s * s := by
        have hm := R.mul_le_mul_of_nonneg_left hε_le2 h2s1.1
        rwa [R.mul_comm (x - s * s), ← R.mul_assoc, R.mul_inv_cancel h2s1.2.symm, R.one_mul] at hm
      rw [hexp, R.add_assoc]
      have h1 := R.add_le_add_left (R.le_trans hsum hbound) (s * s)
      have eR : s * s + (x - s * s) = x := by
        rw [R.sub_eq_add_neg, R.add_comm x, ← R.add_assoc, R.add_neg_cancel, R.zero_add]
      rwa [eR] at h1
    have hmem : s + ε ≤ s := hspec.1 (s + ε) ⟨R.add_le_add hs0 hε_pos.1, hsq_le⟩
    have hlt_s : s < s + ε := by
      have := R.add_lt_add_left hε_pos s; rwa [R.add_zero] at this
    exact R.not_le_of_lt hlt_s hmem

def R.pow (a : R) : Nat → R
  | 0 => 1
  | n + 1 => R.pow a n * a

theorem R.pow_nonneg {a : R} (ha : 0 ≤ a) : ∀ n, 0 ≤ R.pow a n
  | 0 => R.zero_lt_one.1
  | n + 1 => R.mul_nonneg (R.pow_nonneg ha n) ha

theorem R.pow_pos {a : R} (ha : 0 < a) : ∀ n, 0 < R.pow a n
  | 0 => R.zero_lt_one
  | n + 1 => R.mul_pos (R.pow_pos ha n) ha

theorem R.pow_mono_exp {a : R} (ha : 1 ≤ a) : ∀ {m n}, m ≤ n → R.pow a m ≤ R.pow a n := by
  intro m n hmn; induction hmn with
  | refl => exact R.le_refl _
  | step _ ih =>
    rename_i k _
    have h0 : 0 ≤ R.pow a k := R.pow_nonneg (R.le_trans R.zero_lt_one.1 ha) k
    exact R.le_trans ih (by have := R.mul_le_mul_of_nonneg_left ha h0; rwa [R.mul_one] at this)

theorem R.bernoulli {h : R} (hh : 0 ≤ h) : ∀ n : Nat, 1 + R.ofNat n * h ≤ R.pow (1 + h) n := by
  intro n; induction n with
  | zero =>
    change 1 + (0 : R) * h ≤ 1
    rw [R.zero_mul, R.add_zero]; exact R.le_refl 1
  | succ k ih =>
    rw [R.pow, R.ofNat_add, R.right_distrib]
    change 1 + (R.ofNat k * h + (1 : R) * h) ≤ R.pow (1 + h) k * (1 + h)
    rw [R.one_mul]
    have h1h : 0 ≤ 1 + h := R.add_le_add R.zero_lt_one.1 hh
    have hm := R.mul_le_mul_of_nonneg_right ih h1h
    have hexp : (1 + R.ofNat k * h) * (1 + h) = 1 + (R.ofNat k * h + h) + R.ofNat k * (h * h) := by
      rw [R.left_distrib, R.right_distrib, R.right_distrib, R.mul_one, R.mul_one, R.one_mul,
          R.mul_assoc (R.ofNat k) h h, ← R.add_assoc (1 + R.ofNat k * h) h, R.add_assoc 1 (R.ofNat k * h) h]
    rw [hexp] at hm
    have hnn : 0 ≤ R.ofNat k * (h * h) :=
      R.mul_nonneg (R.ofNat_le (Nat.zero_le k)) (R.mul_nonneg hh hh)
    have hle : 1 + (R.ofNat k * h + h) ≤ 1 + (R.ofNat k * h + h) + R.ofNat k * (h * h) := by
      have := R.add_le_add_left hnn (1 + (R.ofNat k * h + h)); rwa [R.add_zero] at this
    exact R.le_trans hle hm

theorem R.exists_pow_gt {r : R} (hr : 1 < r) (M : R) : ∃ n : Nat, M < R.pow r n := by
  have hh : 0 < r - 1 := by
    rw [R.lt_iff_le_not_le]; refine ⟨R.sub_nonneg.mpr hr.1, fun hle => ?_⟩
    have := R.add_le_add_right hle 1
    rw [R.zero_add, R.sub_eq_add_neg, R.add_assoc, R.add_comm (-1), R.add_neg_cancel, R.add_zero] at this
    exact R.not_le_of_lt hr this
  obtain ⟨n, hn⟩ := R.exists_nat_gt (M * R.inv (r - 1))
  refine ⟨n, ?_⟩
  have h1 : M < R.ofNat n * (r - 1) := by
    have hm := R.mul_lt_mul_of_pos_right hn hh
    rwa [R.mul_assoc, R.mul_comm (R.inv (r - 1)), R.mul_inv_cancel hh.2.symm, R.mul_one] at hm
  have h2 : R.ofNat n * (r - 1) ≤ 1 + R.ofNat n * (r - 1) := by
    have := R.add_le_add_right R.zero_lt_one.1 (R.ofNat n * (r - 1)); rwa [R.zero_add] at this
  have h3 := R.bernoulli hh.1 n
  have er : 1 + (r - 1) = r := by
    rw [R.sub_eq_add_neg, R.add_comm r, ← R.add_assoc, R.add_neg_cancel, R.zero_add]
  rw [er] at h3
  exact R.lt_of_lt_of_le h1 (R.le_trans h2 h3)

theorem R.sqrt_le_sqrt {a b : R} (ha : 0 ≤ a) (hab : a ≤ b) : R.sqrt a ≤ R.sqrt b := by
  have hb : 0 ≤ b := R.le_trans ha hab
  apply Classical.byContradiction; intro hnot
  have hlt : R.sqrt b < R.sqrt a := R.lt_of_not_le hnot
  have hsq : R.sqrt b * R.sqrt b < R.sqrt a * R.sqrt a := by
    have h1 := R.mul_le_mul_of_nonneg_left hlt.1 (R.sqrt_nonneg b)
    have h2 := R.mul_lt_mul_of_pos_right hlt (R.lt_of_le_of_lt (R.sqrt_nonneg b) hlt)
    exact R.lt_of_le_of_lt h1 h2
  rw [R.sqrt_mul_self hb, R.sqrt_mul_self ha] at hsq
  exact R.not_le_of_lt hsq hab

theorem R.sqrt_mul {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) : R.sqrt (a * b) = R.sqrt a * R.sqrt b := by
  have hnn : 0 ≤ R.sqrt a * R.sqrt b := R.mul_nonneg (R.sqrt_nonneg a) (R.sqrt_nonneg b)
  have hsq : (R.sqrt a * R.sqrt b) * (R.sqrt a * R.sqrt b) = a * b := by
    calc (R.sqrt a * R.sqrt b) * (R.sqrt a * R.sqrt b)
        = (R.sqrt a * R.sqrt a) * (R.sqrt b * R.sqrt b) := by
          rw [R.mul_assoc, ← R.mul_assoc (R.sqrt b) (R.sqrt a), R.mul_comm (R.sqrt b) (R.sqrt a),
              R.mul_assoc (R.sqrt a) (R.sqrt b), ← R.mul_assoc]
      _ = a * b := by rw [R.sqrt_mul_self ha, R.sqrt_mul_self hb]
  apply R.le_antisymm
  · apply Classical.byContradiction; intro hnot
    have hlt : R.sqrt a * R.sqrt b < R.sqrt (a * b) := R.lt_of_not_le hnot
    have h1 := R.mul_le_mul_of_nonneg_left hlt.1 hnn
    have h2 := R.mul_lt_mul_of_pos_right hlt (R.lt_of_le_of_lt hnn hlt)
    have h3 := R.lt_of_le_of_lt h1 h2
    rw [hsq, R.sqrt_mul_self (R.mul_nonneg ha hb)] at h3; exact h3.2 rfl
  · apply Classical.byContradiction; intro hnot
    have hlt : R.sqrt (a * b) < R.sqrt a * R.sqrt b := R.lt_of_not_le hnot
    have h1 := R.mul_le_mul_of_nonneg_left hlt.1 (R.sqrt_nonneg (a * b))
    have h2 := R.mul_lt_mul_of_pos_right hlt (R.lt_of_le_of_lt (R.sqrt_nonneg (a * b)) hlt)
    have h3 := R.lt_of_le_of_lt h1 h2
    rw [hsq, R.sqrt_mul_self (R.mul_nonneg ha hb)] at h3; exact h3.2 rfl

theorem R.sqrt_sq {a : R} (ha : 0 ≤ a) : R.sqrt (a * a) = a := by
  have h := R.sqrt_mul ha ha
  rw [R.sqrt_mul_self ha] at h
  exact h

/-! ## Section 3: Complex Numbers `C` -/

structure C where
  re : R
  im : R

def C.ofR (x : R) : C := ⟨x, 0⟩
def C.ofNat (n : Nat) : C := ⟨R.ofNat n, 0⟩
instance : OfNat C n where ofNat := C.ofNat n

def C.add (z w : C) : C := ⟨z.re + w.re, z.im + w.im⟩
def C.neg (z : C) : C := ⟨-z.re, -z.im⟩
def C.sub (z w : C) : C := C.add z (C.neg w)
def C.mul (z w : C) : C := ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩
def C.conj (z : C) : C := ⟨z.re, -z.im⟩
def C.normSq (z : C) : R := z.re * z.re + z.im * z.im
noncomputable def C.norm (z : C) : R := R.sqrt (C.normSq z)
noncomputable def C.inv (z : C) : C := ⟨z.re * R.inv (C.normSq z), -z.im * R.inv (C.normSq z)⟩
noncomputable def C.div (z w : C) : C := C.mul z (C.inv w)

instance : Add C := ⟨C.add⟩
instance : Neg C := ⟨C.neg⟩
instance : Sub C := ⟨C.sub⟩
instance : Mul C := ⟨C.mul⟩
noncomputable instance : Div C := ⟨C.div⟩

theorem C.ext {z w : C} (hre : z.re = w.re) (him : z.im = w.im) : z = w := by
  cases z; cases w; simp only [C.mk.injEq]; exact ⟨hre, him⟩

theorem C.add_comm (z w : C) : z + w = w + z :=
  C.ext (R.add_comm _ _) (R.add_comm _ _)

theorem C.add_assoc (a b c : C) : (a + b) + c = a + (b + c) :=
  C.ext (R.add_assoc _ _ _) (R.add_assoc _ _ _)

theorem C.zero_add (z : C) : (0 : C) + z = z :=
  C.ext (R.zero_add _) (R.zero_add _)

theorem C.add_zero (z : C) : z + 0 = z := by rw [C.add_comm, C.zero_add]

theorem C.add_neg_cancel (z : C) : z + (-z) = 0 :=
  C.ext (R.add_neg_cancel _) (R.add_neg_cancel _)

theorem C.sub_eq_add_neg (z w : C) : z - w = z + (-w) := rfl

theorem C.sub_self (z : C) : z - z = 0 := C.add_neg_cancel z

theorem C.mul_comm (z w : C) : z * w = w * z :=
  C.ext (by change z.re * w.re - z.im * w.im = w.re * z.re - w.im * z.im; rw [R.mul_comm z.re, R.mul_comm z.im])
        (by change z.re * w.im + z.im * w.re = w.re * z.im + w.im * z.re; rw [R.mul_comm z.re, R.mul_comm z.im, R.add_comm])

private theorem R.ring4_add (a b c d : R) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [R.add_assoc, ← R.add_assoc b c, R.add_comm b c, R.add_assoc c b, ← R.add_assoc]

theorem C.mul_assoc (a b c : C) : (a * b) * c = a * (b * c) := by
  apply C.ext
  · change (a.re * b.re - a.im * b.im) * c.re - (a.re * b.im + a.im * b.re) * c.im =
           a.re * (b.re * c.re - b.im * c.im) - a.im * (b.re * c.im + b.im * c.re)
    simp only [R.sub_eq_add_neg, R.right_distrib, R.left_distrib, R.neg_mul, R.mul_neg, R.neg_add, R.mul_assoc]
    rw [R.ring4_add, R.add_comm (-(a.im * (b.im * c.re))) (-(a.im * (b.re * c.im)))]
  · change (a.re * b.re - a.im * b.im) * c.im + (a.re * b.im + a.im * b.re) * c.re =
           a.re * (b.re * c.im + b.im * c.re) + a.im * (b.re * c.re - b.im * c.im)
    simp only [R.sub_eq_add_neg, R.right_distrib, R.left_distrib, R.neg_mul, R.mul_neg, R.mul_assoc]
    rw [R.ring4_add, R.add_comm (-(a.im * (b.im * c.im))) (a.im * (b.re * c.re))]

theorem C.one_mul (z : C) : (1 : C) * z = z :=
  C.ext (by change 1 * z.re - 0 * z.im = z.re; rw [R.one_mul, R.zero_mul, R.sub_eq_add_neg, R.neg_zero, R.add_zero])
        (by change 1 * z.im + 0 * z.re = z.im; rw [R.one_mul, R.zero_mul, R.add_zero])

theorem C.mul_one (z : C) : z * 1 = z := by rw [C.mul_comm, C.one_mul]

theorem C.zero_mul (z : C) : (0 : C) * z = 0 :=
  C.ext (by change 0 * z.re - 0 * z.im = 0; rw [R.zero_mul, R.zero_mul, R.sub_self])
        (by change 0 * z.im + 0 * z.re = 0; rw [R.zero_mul, R.zero_mul, R.add_zero])

theorem C.mul_zero (z : C) : z * 0 = 0 := by rw [C.mul_comm, C.zero_mul]

theorem C.left_distrib (a b c : C) : a * (b + c) = a * b + a * c := by
  apply C.ext
  · change a.re * (b.re + c.re) - a.im * (b.im + c.im) =
           (a.re * b.re - a.im * b.im) + (a.re * c.re - a.im * c.im)
    simp only [R.sub_eq_add_neg, R.left_distrib, R.neg_add]; exact R.ring4_add _ _ _ _
  · change a.re * (b.im + c.im) + a.im * (b.re + c.re) =
           (a.re * b.im + a.im * b.re) + (a.re * c.im + a.im * c.re)
    simp only [R.left_distrib]; exact R.ring4_add _ _ _ _

theorem C.right_distrib (a b c : C) : (a + b) * c = a * c + b * c := by
  rw [C.mul_comm, C.left_distrib, C.mul_comm c a, C.mul_comm c b]

theorem C.neg_mul (a b : C) : (-a) * b = -(a * b) := by
  have h : a * b + (-a) * b = 0 := by rw [← C.right_distrib, C.add_neg_cancel, C.zero_mul]
  have h2 := congrArg (-(a * b) + ·) h
  rwa [← C.add_assoc, C.add_comm (-(a * b)), C.add_neg_cancel, C.zero_add, C.add_zero] at h2

theorem C.mul_neg (a b : C) : a * (-b) = -(a * b) := by rw [C.mul_comm, C.neg_mul, C.mul_comm]
theorem C.neg_neg (a : C) : -(-a) = a := C.ext (R.neg_neg _) (R.neg_neg _)
theorem C.neg_add (a b : C) : -(a + b) = -a + -b := C.ext (R.neg_add _ _) (R.neg_add _ _)

theorem C.normSq_nonneg (z : C) : 0 ≤ C.normSq z :=
  R.add_le_add (R.sq_nonneg z.re) (R.sq_nonneg z.im)

theorem C.norm_nonneg (z : C) : 0 ≤ C.norm z := R.sqrt_nonneg _

theorem C.norm_sq (z : C) : C.norm z * C.norm z = C.normSq z :=
  R.sqrt_mul_self (C.normSq_nonneg z)

theorem C.normSq_eq_zero {z : C} : C.normSq z = 0 ↔ z = 0 := by
  constructor
  · intro h
    have hre0 : z.re * z.re = 0 := R.le_antisymm (by
      have := R.add_le_add_left (R.sq_nonneg z.im) (z.re * z.re)
      rw [R.add_zero] at this; exact R.le_trans this (h ▸ R.le_refl 0)) (R.sq_nonneg z.re)
    have him0 : z.im * z.im = 0 := by
      unfold C.normSq at h; rw [hre0, R.zero_add] at h; exact h
    have hrz : z.re = 0 := by
      apply Classical.byContradiction; intro hne
      have h1 := congrArg (· * R.inv z.re) hre0
      rw [R.mul_assoc, R.mul_inv_cancel hne, R.mul_one, R.zero_mul] at h1; exact hne h1
    have hiz : z.im = 0 := by
      apply Classical.byContradiction; intro hne
      have h1 := congrArg (· * R.inv z.im) him0
      rw [R.mul_assoc, R.mul_inv_cancel hne, R.mul_one, R.zero_mul] at h1; exact hne h1
    exact C.ext hrz hiz
  · intro h; rw [h]; unfold C.normSq; change 0 * 0 + 0 * 0 = 0; rw [R.zero_mul, R.add_zero]

theorem C.norm_eq_zero {z : C} : C.norm z = 0 ↔ z = 0 := by
  constructor
  · intro h; rw [← C.normSq_eq_zero, ← C.norm_sq, h, R.zero_mul]
  · intro h; rw [h]; unfold C.norm
    have h0 : C.normSq 0 = 0 := C.normSq_eq_zero.mpr rfl
    rw [h0]
    have hsq := R.sqrt_mul_self (R.le_refl (0 : R))
    apply Classical.byContradiction; intro hne
    have h1 := congrArg (· * R.inv (R.sqrt 0)) hsq
    rw [R.mul_assoc, R.mul_inv_cancel hne, R.mul_one, R.zero_mul] at h1; exact hne h1

theorem C.normSq_pos {z : C} (hz : z ≠ 0) : 0 < C.normSq z :=
  ⟨C.normSq_nonneg z, fun h => hz (C.normSq_eq_zero.mp h.symm)⟩

theorem C.norm_pos {z : C} (hz : z ≠ 0) : 0 < C.norm z :=
  ⟨C.norm_nonneg z, fun h => hz (C.norm_eq_zero.mp h.symm)⟩

theorem C.mul_inv_cancel {z : C} (hz : z ≠ 0) : z * C.inv z = 1 := by
  have hns : C.normSq z ≠ 0 := (C.normSq_pos hz).2.symm
  apply C.ext
  · change z.re * (z.re * R.inv (C.normSq z)) - z.im * (-z.im * R.inv (C.normSq z)) = 1
    rw [← R.mul_assoc, ← R.mul_assoc, R.mul_neg, R.neg_mul, R.sub_eq_add_neg, R.neg_neg,
        ← R.right_distrib]
    exact R.mul_inv_cancel hns
  · change z.re * (-z.im * R.inv (C.normSq z)) + z.im * (z.re * R.inv (C.normSq z)) = 0
    rw [← R.mul_assoc, ← R.mul_assoc, R.mul_neg, R.neg_mul, R.mul_comm z.im z.re,
        R.add_comm, R.add_neg_cancel]

theorem C.normSq_mul (z w : C) : C.normSq (z * w) = C.normSq z * C.normSq w := by
  unfold C.normSq
  change (z.re * w.re - z.im * w.im) * (z.re * w.re - z.im * w.im) +
         (z.re * w.im + z.im * w.re) * (z.re * w.im + z.im * w.re) =
         (z.re * z.re + z.im * z.im) * (w.re * w.re + w.im * w.im)
  have h1 : (z.re * w.re - z.im * w.im) * (z.re * w.re - z.im * w.im) =
            (z.re * w.re) * (z.re * w.re) + (z.im * w.im) * (z.im * w.im) +
            (-((z.re * w.re) * (z.im * w.im)) + -((z.re * w.re) * (z.im * w.im))) := by
    rw [R.sub_eq_add_neg, R.left_distrib, R.right_distrib, R.right_distrib, R.neg_mul, R.mul_neg,
        R.mul_neg, R.neg_mul, R.neg_neg, R.mul_comm (z.im * w.im) (z.re * w.re)]
    rw [R.ring4_add, R.add_comm (-((z.re * w.re) * (z.im * w.im))) ((z.im * w.im) * (z.im * w.im)),
        R.ring4_add]
  have h2 : (z.re * w.im + z.im * w.re) * (z.re * w.im + z.im * w.re) =
            (z.re * w.im) * (z.re * w.im) + (z.im * w.re) * (z.im * w.re) +
            ((z.re * w.re) * (z.im * w.im) + (z.re * w.re) * (z.im * w.im)) := by
    have hcross : (z.re * w.im) * (z.im * w.re) = (z.re * w.re) * (z.im * w.im) := by
      rw [R.mul_assoc, ← R.mul_assoc w.im z.im, R.mul_comm w.im z.im, R.mul_assoc z.im w.im,
          R.mul_comm w.im w.re, ← R.mul_assoc z.im w.re, R.mul_comm z.im w.re,
          R.mul_assoc w.re z.im, ← R.mul_assoc]
    rw [R.left_distrib, R.right_distrib, R.right_distrib, R.mul_comm (z.im * w.re) (z.re * w.im), hcross]
    rw [R.ring4_add, R.add_comm ((z.re * w.re) * (z.im * w.im)) ((z.im * w.re) * (z.im * w.re)),
        R.ring4_add]
  rw [h1, h2, R.ring4_add]
  have hcancel : (-((z.re * w.re) * (z.im * w.im)) + -((z.re * w.re) * (z.im * w.im))) +
                 ((z.re * w.re) * (z.im * w.im) + (z.re * w.re) * (z.im * w.im)) = 0 := by
    rw [R.ring4_add, R.add_comm (-_), R.add_neg_cancel, R.add_zero]
  rw [hcancel, R.add_zero]
  rw [R.left_distrib, R.right_distrib, R.right_distrib]
  have e1 : (z.re * w.re) * (z.re * w.re) = (z.re * z.re) * (w.re * w.re) := by
    rw [R.mul_assoc, ← R.mul_assoc w.re z.re, R.mul_comm w.re z.re, R.mul_assoc z.re w.re, ← R.mul_assoc]
  have e2 : (z.im * w.im) * (z.im * w.im) = (z.im * z.im) * (w.im * w.im) := by
    rw [R.mul_assoc, ← R.mul_assoc w.im z.im, R.mul_comm w.im z.im, R.mul_assoc z.im w.im, ← R.mul_assoc]
  have e3 : (z.re * w.im) * (z.re * w.im) = (z.re * z.re) * (w.im * w.im) := by
    rw [R.mul_assoc, ← R.mul_assoc w.im z.re, R.mul_comm w.im z.re, R.mul_assoc z.re w.im, ← R.mul_assoc]
  have e4 : (z.im * w.re) * (z.im * w.re) = (z.im * z.im) * (w.re * w.re) := by
    rw [R.mul_assoc, ← R.mul_assoc w.re z.im, R.mul_comm w.re z.im, R.mul_assoc z.im w.re, ← R.mul_assoc]
  rw [e1, e2, e3, e4, R.ring4_add, R.add_comm ((z.im * z.im) * (w.im * w.im)) ((z.im * z.im) * (w.re * w.re)),
      R.ring4_add]

theorem C.norm_mul (z w : C) : C.norm (z * w) = C.norm z * C.norm w := by
  unfold C.norm; rw [C.normSq_mul, R.sqrt_mul (C.normSq_nonneg z) (C.normSq_nonneg w)]

theorem C.norm_neg (z : C) : C.norm (-z) = C.norm z := by
  unfold C.norm C.normSq
  change R.sqrt (-z.re * -z.re + -z.im * -z.im) = R.sqrt (z.re * z.re + z.im * z.im)
  rw [R.neg_mul, R.mul_neg, R.neg_neg, R.neg_mul, R.mul_neg, R.neg_neg]

theorem C.norm_conj (z : C) : C.norm (C.conj z) = C.norm z := by
  unfold C.norm C.normSq C.conj
  dsimp only; rw [R.neg_mul, R.mul_neg, R.neg_neg]

theorem C.re_le_norm (z : C) : z.re ≤ C.norm z := by
  have h1 : z.re * z.re ≤ C.normSq z := by
    unfold C.normSq; have := R.add_le_add_left (R.sq_nonneg z.im) (z.re * z.re); rwa [R.add_zero] at this
  have h2 := R.sqrt_le_sqrt (R.sq_nonneg z.re) h1
  have habs : R.abs z.re = R.sqrt (z.re * z.re) := by
    have hnn := R.abs_nonneg z.re
    have hsq : R.abs z.re * R.abs z.re = z.re * z.re := by
      rw [← R.abs_mul, R.abs_of_nonneg (R.sq_nonneg z.re)]
    rw [← hsq, R.sqrt_sq hnn]
  exact R.le_trans (R.le_abs_self z.re) (by rw [habs]; exact h2)

theorem C.im_le_norm (z : C) : z.im ≤ C.norm z := by
  have h1 : z.im * z.im ≤ C.normSq z := by
    unfold C.normSq; have := R.add_le_add_right (R.sq_nonneg z.re) (z.im * z.im); rwa [R.zero_add] at this
  have h2 := R.sqrt_le_sqrt (R.sq_nonneg z.im) h1
  have habs : R.abs z.im = R.sqrt (z.im * z.im) := by
    have hnn := R.abs_nonneg z.im
    have hsq : R.abs z.im * R.abs z.im = z.im * z.im := by
      rw [← R.abs_mul, R.abs_of_nonneg (R.sq_nonneg z.im)]
    rw [← hsq, R.sqrt_sq hnn]
  exact R.le_trans (R.le_abs_self z.im) (by rw [habs]; exact h2)

theorem C.norm_add (z w : C) : C.norm (z + w) ≤ C.norm z + C.norm w := by
  have hsum_nn : 0 ≤ C.norm z + C.norm w := R.add_le_add (C.norm_nonneg z) (C.norm_nonneg w)
  have hsq : C.normSq (z + w) ≤ (C.norm z + C.norm w) * (C.norm z + C.norm w) := by
    have hcross : z.re * w.re + z.im * w.im ≤ C.norm z * C.norm w := by
      have h := C.re_le_norm (z * C.conj w)
      have hre : (z * C.conj w).re = z.re * w.re + z.im * w.im := by
        change z.re * w.re - z.im * (-w.im) = _
        rw [R.mul_neg, R.sub_eq_add_neg, R.neg_neg]
      rw [hre, C.norm_mul, C.norm_conj] at h; exact h
    have hexpL : C.normSq (z + w) = C.normSq z + C.normSq w + (z.re * w.re + z.im * w.im) + (z.re * w.re + z.im * w.im) := by
      unfold C.normSq
      change (z.re + w.re) * (z.re + w.re) + (z.im + w.im) * (z.im + w.im) = _
      rw [R.left_distrib, R.right_distrib, R.right_distrib, R.left_distrib, R.right_distrib, R.right_distrib,
          R.mul_comm w.re z.re, R.mul_comm w.im z.im]
      rw [R.add_comm (z.re * w.re) (w.re * w.re), R.add_comm (z.im * w.im) (w.im * w.im),
          R.ring4_add (z.re * z.re), R.ring4_add (z.im * z.im),
          R.ring4_add (z.re * z.re + w.re * w.re),
          R.ring4_add (z.re * z.re), R.ring4_add (z.re * w.re), ← R.add_assoc]
    have hexpR : (C.norm z + C.norm w) * (C.norm z + C.norm w) =
                 C.normSq z + C.normSq w + C.norm z * C.norm w + C.norm z * C.norm w := by
      rw [R.left_distrib, R.right_distrib, R.right_distrib, C.norm_sq, C.norm_sq,
          R.mul_comm (C.norm w) (C.norm z), R.add_comm (C.norm z * C.norm w) (C.normSq w),
          R.ring4_add, ← R.add_assoc]
    rw [hexpL, hexpR]
    exact R.add_le_add (R.add_le_add_left hcross _) hcross
  have h2 := R.sqrt_le_sqrt (C.normSq_nonneg (z + w)) hsq
  rwa [R.sqrt_sq hsum_nn] at h2

theorem C.norm_sub_ge (z w : C) : C.norm z - C.norm w ≤ C.norm (z - w) := by
  have e : z = (z - w) + w := by
    rw [C.sub_eq_add_neg, C.add_assoc, C.add_comm (-w), C.add_neg_cancel, C.add_zero]
  have h1 : C.norm z ≤ C.norm (z - w) + C.norm w := by
    have h := C.norm_add (z - w) w; rwa [← e] at h
  have h2 := R.add_le_add_right h1 (-C.norm w)
  rwa [R.add_assoc, R.add_neg_cancel, R.add_zero] at h2

theorem C.norm_ofR (x : R) : C.norm (C.ofR x) = R.abs x := by
  unfold C.norm C.normSq C.ofR; dsimp only
  rw [R.zero_mul, R.add_zero]
  have hsq : R.abs x * R.abs x = x * x := by rw [← R.abs_mul, R.abs_of_nonneg (R.sq_nonneg x)]
  rw [← hsq, R.sqrt_sq (R.abs_nonneg x)]

def C.pow (z : C) : Nat → C
  | 0 => 1
  | n + 1 => C.pow z n * z

theorem C.norm_pow (z : C) : ∀ n, C.norm (C.pow z n) = R.pow (C.norm z) n
  | 0 => by
    change C.norm (C.ofR 1) = 1
    rw [C.norm_ofR, R.abs_of_nonneg R.zero_lt_one.1]
  | n + 1 => by rw [C.pow, C.norm_mul, C.norm_pow z n, R.pow]

theorem C.pow_ne_zero {z : C} (hz : z ≠ 0) : ∀ n, C.pow z n ≠ 0
  | 0 => fun h0 => R.zero_lt_one.2 (congrArg C.re h0).symm
  | n + 1 => fun h0 => by
    have hnorm := C.norm_eq_zero.mpr h0
    rw [C.pow, C.norm_mul] at hnorm
    have hpos := R.mul_pos (C.norm_pos (C.pow_ne_zero hz n)) (C.norm_pos hz)
    exact hpos.2 hnorm.symm

theorem C.conj_add (z w : C) : C.conj (z + w) = C.conj z + C.conj w :=
  C.ext rfl (R.neg_add _ _)

theorem C.conj_mul (z w : C) : C.conj (z * w) = C.conj z * C.conj w :=
  C.ext (by change z.re * w.re - z.im * w.im = z.re * w.re - (-z.im) * (-w.im)
            rw [R.neg_mul, R.mul_neg, R.neg_neg])
        (by change -(z.re * w.im + z.im * w.re) = z.re * (-w.im) + (-z.im) * w.re
            rw [R.neg_add, R.mul_neg, R.neg_mul])

theorem C.mul_conj_self (z : C) : z * C.conj z = C.ofR (C.normSq z) :=
  C.ext (by change z.re * z.re - z.im * (-z.im) = z.re * z.re + z.im * z.im
            rw [R.mul_neg, R.sub_eq_add_neg, R.neg_neg])
        (by change z.re * (-z.im) + z.im * z.re = 0
            rw [R.mul_neg, R.mul_comm z.im z.re, R.add_comm, R.add_neg_cancel])

/-! ## Section 4: Finite Sums, Nonnegative Series, `H^2`, `l^1`, Cauchy Product, Neumann Inverse -/

def finSumR (f : Nat → R) : Nat → R
  | 0 => 0
  | n + 1 => finSumR f n + f n

def finSumC (f : Nat → C) : Nat → C
  | 0 => 0
  | n + 1 => finSumC f n + f n

theorem finSumR_nonneg {f : Nat → R} (hf : ∀ k, 0 ≤ f k) : ∀ n, 0 ≤ finSumR f n
  | 0 => R.le_refl 0
  | n + 1 => R.add_le_add (finSumR_nonneg hf n) (hf n)

theorem finSumR_mono {f g : Nat → R} (hfg : ∀ k, f k ≤ g k) : ∀ n, finSumR f n ≤ finSumR g n
  | 0 => R.le_refl 0
  | n + 1 => R.add_le_add (finSumR_mono hfg n) (hfg n)

theorem finSumR_add (f g : Nat → R) : ∀ n, finSumR (fun k => f k + g k) n = finSumR f n + finSumR g n
  | 0 => (R.add_zero 0).symm
  | n + 1 => by rw [finSumR, finSumR, finSumR, finSumR_add f g n, R.ring4_add]

theorem finSumR_mul_left (c : R) (f : Nat → R) : ∀ n, finSumR (fun k => c * f k) n = c * finSumR f n
  | 0 => (R.mul_zero c).symm
  | n + 1 => by rw [finSumR, finSumR, finSumR_mul_left c f n, R.left_distrib]

theorem finSumR_le_of_le {f : Nat → R} (hf : ∀ k, 0 ≤ f k) {m n : Nat} (hmn : m ≤ n) :
    finSumR f m ≤ finSumR f n := by
  induction hmn with
  | refl => exact R.le_refl _
  | step _ ih =>
    rename_i k _
    exact R.le_trans ih (by have := R.add_le_add_left (hf k) (finSumR f k); rwa [R.add_zero] at this)

theorem finSumC_add (f g : Nat → C) : ∀ n, finSumC (fun k => f k + g k) n = finSumC f n + finSumC g n
  | 0 => (C.add_zero 0).symm
  | n + 1 => by
    rw [finSumC, finSumC, finSumC, finSumC_add f g n]
    rw [C.add_assoc, ← C.add_assoc (finSumC g n) (f n), C.add_comm (finSumC g n) (f n),
        C.add_assoc (f n) (finSumC g n), ← C.add_assoc]

theorem finSumC_mul_left (c : C) (f : Nat → C) : ∀ n, finSumC (fun k => c * f k) n = c * finSumC f n
  | 0 => (C.mul_zero c).symm
  | n + 1 => by rw [finSumC, finSumC, finSumC_mul_left c f n, C.left_distrib]

theorem finSumC_mul_right (f : Nat → C) (c : C) : ∀ n, finSumC (fun k => f k * c) n = finSumC f n * c
  | 0 => (C.zero_mul c).symm
  | n + 1 => by rw [finSumC, finSumC, finSumC_mul_right f c n, C.right_distrib]

theorem finSumC_conj (f : Nat → C) : ∀ n, C.conj (finSumC f n) = finSumC (fun k => C.conj (f k)) n
  | 0 => C.ext rfl R.neg_zero
  | n + 1 => by rw [finSumC, finSumC, C.conj_add, finSumC_conj f n]

theorem finSumC_norm_le (f : Nat → C) : ∀ n, C.norm (finSumC f n) ≤ finSumR (fun k => C.norm (f k)) n
  | 0 => by
    have h0 : C.norm (0 : C) = 0 := C.norm_eq_zero.mpr rfl
    rw [finSumC, finSumR, h0]; exact R.le_refl 0
  | n + 1 => R.le_trans (C.norm_add _ _) (R.add_le_add_right (finSumC_norm_le f n) _)

theorem finSumR_cauchy_schwarz (a b : Nat → R) (ha : ∀ k, 0 ≤ a k) (hb : ∀ k, 0 ≤ b k) (n : Nat) :
    finSumR (fun k => a k * b k) n * finSumR (fun k => a k * b k) n ≤
    finSumR (fun k => a k * a k) n * finSumR (fun k => b k * b k) n := by
  -- Proof via discriminant: for all t : R, 0 ≤ ∑ (a_k * t - b_k)^2 = A t^2 - 2 S t + B
  let A := finSumR (fun k => a k * a k) n
  let B := finSumR (fun k => b k * b k) n
  let S := finSumR (fun k => a k * b k) n
  have hA : 0 ≤ A := finSumR_nonneg (fun k => R.mul_nonneg (ha k) (ha k)) n
  have hB : 0 ≤ B := finSumR_nonneg (fun k => R.mul_nonneg (hb k) (hb k)) n
  have hquad : ∀ t : R, 0 ≤ A * (t * t) - (S + S) * t + B := by
    intro t
    have hterm : ∀ k, 0 ≤ (a k * t - b k) * (a k * t - b k) := fun k => R.sq_nonneg _
    have hsum : 0 ≤ finSumR (fun k => (a k * t - b k) * (a k * t - b k)) n := finSumR_nonneg hterm n
    have hexp : ∀ m, finSumR (fun k => (a k * t - b k) * (a k * t - b k)) m =
        finSumR (fun k => a k * a k) m * (t * t) - (finSumR (fun k => a k * b k) m + finSumR (fun k => a k * b k) m) * t +
        finSumR (fun k => b k * b k) m := by
      intro m; induction m with
      | zero =>
        simp only [finSumR, R.zero_mul, R.add_zero, R.sub_self]
      | succ k ih =>
        rw [finSumR, ih, finSumR, finSumR, finSumR]
        have hstep : (a k * t - b k) * (a k * t - b k) =
            (a k * a k) * (t * t) - (a k * b k + a k * b k) * t + b k * b k := by
          rw [R.sub_eq_add_neg, R.left_distrib, R.right_distrib, R.right_distrib,
              R.neg_mul, R.mul_neg, R.mul_neg, R.neg_mul, R.neg_neg]
          have e1 : (a k * t) * (a k * t) = (a k * a k) * (t * t) := by
            rw [R.mul_assoc, ← R.mul_assoc t (a k), R.mul_comm t (a k), R.mul_assoc (a k) t, ← R.mul_assoc]
          have e2 : (a k * t) * b k = (a k * b k) * t := by
            rw [R.mul_assoc, R.mul_comm t (b k), ← R.mul_assoc]
          have e3 : b k * (a k * t) = (a k * b k) * t := by
            rw [← R.mul_assoc, R.mul_comm (b k) (a k)]
          rw [e1, e2, e3, R.sub_eq_add_neg, R.right_distrib, R.neg_add,
              R.add_assoc (a k * a k * (t * t)), ← R.add_assoc (-(a k * b k * t)) (-(a k * b k * t)),
              ← R.add_assoc (a k * a k * (t * t))]
        rw [hstep]
        simp only [R.sub_eq_add_neg, R.right_distrib, R.neg_add]
        rw [R.ring4_add (finSumR (fun k => a k * a k) k * (t * t) + _),
            R.ring4_add (finSumR (fun k => a k * a k) k * (t * t))]
        congr 1; congr 1; exact R.ring4_add _ _ _ _
    rw [hexp n] at hsum; exact hsum
  by_cases hA0 : A = 0
  · -- If A = 0, then for all t, -(2 S) t + B ≥ 0, so S = 0
    have hS0 : S = 0 := by
      apply R.le_antisymm
      · apply Classical.byContradiction; intro hnot
        have hSpos : 0 < S := R.lt_of_not_le hnot
        let t := (B + 1) * R.inv (S + S)
        have h2S : 0 < S + S := R.lt_trans hSpos (by have := R.add_lt_add_left hSpos S; rwa [R.add_zero] at this)
        have hq := hquad t
        rw [hA0, R.zero_mul, R.sub_eq_add_neg, R.zero_add] at hq
        have ht : (S + S) * t = B + 1 := by
          change (S + S) * ((B + 1) * R.inv (S + S)) = B + 1
          rw [R.mul_comm (B + 1), ← R.mul_assoc, R.mul_inv_cancel h2S.2.symm, R.one_mul]
        rw [ht, R.neg_add, R.add_assoc (-B), R.add_comm (-1) B, ← R.add_assoc (-B),
            R.add_comm (-B) B, R.add_neg_cancel, R.zero_add] at hq
        have h1 := R.neg_le_neg hq; rw [R.neg_neg, R.neg_zero] at h1
        exact R.not_le_of_lt R.zero_lt_one h1
      · exact finSumR_nonneg (fun k => R.mul_nonneg (ha k) (hb k)) n
    change S * S ≤ A * B
    rw [hS0, hA0, R.zero_mul, R.zero_mul]; exact R.le_refl 0
  · have hApos : 0 < A := ⟨hA, fun h => hA0 h.symm⟩
    have hq := hquad (S * R.inv A)
    have h1 : A * ((S * R.inv A) * (S * R.inv A)) = S * S * R.inv A := by
      calc A * ((S * R.inv A) * (S * R.inv A))
          = (A * R.inv A) * (S * S * R.inv A) := by
            rw [R.mul_comm (S * R.inv A) (S * R.inv A), ← R.mul_assoc A,
                R.mul_comm S (R.inv A), ← R.mul_assoc A (R.inv A) S,
                R.mul_assoc (A * R.inv A) S, R.mul_comm (R.inv A) S, ← R.mul_assoc S S (R.inv A)]
        _ = S * S * R.inv A := by rw [R.mul_inv_cancel hA0, R.one_mul]
    have h2 : (S + S) * (S * R.inv A) = S * S * R.inv A + S * S * R.inv A := by
      rw [R.right_distrib, ← R.mul_assoc]
    rw [h1, h2, R.sub_eq_add_neg, R.neg_add, ← R.add_assoc (S * S * R.inv A),
        R.add_neg_cancel, R.zero_add] at hq
    have h3 : S * S * R.inv A ≤ B := by
      have := R.add_le_add_left hq (S * S * R.inv A)
      rwa [R.add_zero, ← R.add_assoc, R.add_neg_cancel, R.zero_add] at this
    have h4 := R.mul_le_mul_of_nonneg_right h3 hApos.1
    rwa [R.mul_assoc, R.mul_comm (R.inv A) A, R.mul_inv_cancel hA0, R.mul_one, R.mul_comm B A] at h4

/-! ### Nonnegative Summable Series and `tsum` -/

def Summable (u : Nat → R) : Prop :=
  (∀ k, 0 ≤ u k) ∧ ∃ M : R, ∀ N : Nat, finSumR u N ≤ M

noncomputable def tsum (u : Nat → R) : R :=
  haveI := Classical.propDecidable (Summable u)
  if h : Summable u then
    let S : R → Prop := fun x => ∃ N : Nat, x = finSumR u N
    have hne : ∃ x, S x := ⟨0, 0, rfl⟩
    have hbdd : ∃ U, ∀ x, S x → x ≤ U := by
      obtain ⟨M, hM⟩ := h.2; exact ⟨M, fun x ⟨N, hN⟩ => hN ▸ hM N⟩
    Classical.choose (R.exists_sSup hne hbdd)
  else 0

theorem tsum_nonneg {u : Nat → R} (hu : Summable u) : 0 ≤ tsum u := by
  unfold tsum; simp only [hu, ↓reduceDIte]
  have hspec := Classical.choose_spec (R.exists_sSup (S := fun x => ∃ N : Nat, x = finSumR u N)
    ⟨0, 0, rfl⟩ (by obtain ⟨M, hM⟩ := hu.2; exact ⟨M, fun x ⟨N, hN⟩ => hN ▸ hM N⟩))
  exact hspec.1 0 ⟨0, rfl⟩

theorem finSumR_le_tsum {u : Nat → R} (hu : Summable u) (N : Nat) : finSumR u N ≤ tsum u := by
  unfold tsum; simp only [hu, ↓reduceDIte]
  have hspec := Classical.choose_spec (R.exists_sSup (S := fun x => ∃ N : Nat, x = finSumR u N)
    ⟨0, 0, rfl⟩ (by obtain ⟨M, hM⟩ := hu.2; exact ⟨M, fun x ⟨N, hN⟩ => hN ▸ hM N⟩))
  exact hspec.1 (finSumR u N) ⟨N, rfl⟩

theorem tsum_le_of_bound {u : Nat → R} (hu : Summable u) {M : R} (hM : ∀ N, finSumR u N ≤ M) :
    tsum u ≤ M := by
  unfold tsum; simp only [hu, ↓reduceDIte]
  have hspec := Classical.choose_spec (R.exists_sSup (S := fun x => ∃ N : Nat, x = finSumR u N)
    ⟨0, 0, rfl⟩ (by obtain ⟨M0, hM0⟩ := hu.2; exact ⟨M0, fun x ⟨N, hN⟩ => hN ▸ hM0 N⟩))
  exact hspec.2 M (fun x ⟨N, hN⟩ => hN ▸ hM N)

theorem term_le_tsum {u : Nat → R} (hu : Summable u) (k : Nat) : u k ≤ tsum u := by
  have h1 : u k ≤ finSumR u (k + 1) := by
    rw [finSumR]
    have := R.add_le_add_right (finSumR_nonneg hu.1 k) (u k)
    rwa [R.zero_add] at this
  exact R.le_trans h1 (finSumR_le_tsum hu (k + 1))

theorem summable_of_le {u v : Nat → R} (hu : ∀ k, 0 ≤ u k) (huv : ∀ k, u k ≤ v k) (hv : Summable v) :
    Summable u := by
  refine ⟨hu, tsum v, fun N => R.le_trans (finSumR_mono huv N) (finSumR_le_tsum hv N)⟩

theorem tsum_mono {u v : Nat → R} (hu : Summable u) (hv : Summable v) (huv : ∀ k, u k ≤ v k) :
    tsum u ≤ tsum v :=
  tsum_le_of_bound hu (fun N => R.le_trans (finSumR_mono huv N) (finSumR_le_tsum hv N))

theorem summable_add {u v : Nat → R} (hu : Summable u) (hv : Summable v) :
    Summable (fun k => u k + v k) := by
  refine ⟨fun k => R.add_le_add (hu.1 k) (hv.1 k), tsum u + tsum v, fun N => ?_⟩
  rw [finSumR_add]; exact R.add_le_add (finSumR_le_tsum hu N) (finSumR_le_tsum hv N)

theorem tsum_add {u v : Nat → R} (hu : Summable u) (hv : Summable v) :
    tsum (fun k => u k + v k) = tsum u + tsum v := by
  apply R.le_antisymm
  · exact tsum_le_of_bound (summable_add hu hv) (fun N => by
      rw [finSumR_add]; exact R.add_le_add (finSumR_le_tsum hu N) (finSumR_le_tsum hv N))
  · apply Classical.byContradiction; intro hnot
    have hlt := R.lt_of_not_le hnot
    have hdiff : 0 < (tsum u + tsum v) - tsum (fun k => u k + v k) := by
      rw [R.lt_iff_le_not_le]; refine ⟨R.sub_nonneg.mpr hlt.1, fun hle => ?_⟩
      have := R.add_le_add_right hle (tsum (fun k => u k + v k))
      rw [R.zero_add, R.sub_eq_add_neg, R.add_assoc, R.add_comm (-_), R.add_neg_cancel, R.add_zero] at this
      exact R.not_le_of_lt hlt this
    let ε := ((tsum u + tsum v) - tsum (fun k => u k + v k)) / 2
    have hε : 0 < ε := R.half_pos hdiff
    -- There exist N1, N2 with finSumR u N1 > tsum u - ε and finSumR v N2 > tsum v - ε
    have ex1 : ∃ N1, tsum u - ε < finSumR u N1 := by
      apply Classical.byContradiction; intro hno
      have hub : ∀ N, finSumR u N ≤ tsum u - ε := fun N => by
        apply Classical.byContradiction; intro hlt'; exact hno ⟨N, R.lt_of_not_le hlt'⟩
      have hle := tsum_le_of_bound hu hub
      have hlt' : tsum u - ε < tsum u := by
        have := R.add_lt_add_left hε (tsum u - ε)
        rwa [R.add_zero, R.sub_eq_add_neg, R.add_assoc, R.add_comm (-ε), R.add_neg_cancel, R.add_zero] at this
      exact R.not_le_of_lt hlt' hle
    have ex2 : ∃ N2, tsum v - ε < finSumR v N2 := by
      apply Classical.byContradiction; intro hno
      have hub : ∀ N, finSumR v N ≤ tsum v - ε := fun N => by
        apply Classical.byContradiction; intro hlt'; exact hno ⟨N, R.lt_of_not_le hlt'⟩
      have hle := tsum_le_of_bound hv hub
      have hlt' : tsum v - ε < tsum v := by
        have := R.add_lt_add_left hε (tsum v - ε)
        rwa [R.add_zero, R.sub_eq_add_neg, R.add_assoc, R.add_comm (-ε), R.add_neg_cancel, R.add_zero] at this
      exact R.not_le_of_lt hlt' hle
    obtain ⟨N1, hN1⟩ := ex1
    obtain ⟨N2, hN2⟩ := ex2
    let N := max N1 N2
    have h1 := R.lt_of_lt_of_le hN1 (finSumR_le_of_le hu.1 (Nat.le_max_left N1 N2))
    have h2 := R.lt_of_lt_of_le hN2 (finSumR_le_of_le hv.1 (Nat.le_max_right N1 N2))
    have hsum := R.lt_trans (R.add_lt_add_right h1 _) (R.add_lt_add_left h2 _)
    rw [← finSumR_add] at hsum
    have hle := finSumR_le_tsum (summable_add hu hv) N
    have eL : (tsum u - ε) + (tsum v - ε) = tsum (fun k => u k + v k) := by
      rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.ring4_add, ← R.neg_add, R.half_add_half]
      rw [R.sub_eq_add_neg, R.neg_add, R.neg_neg,
          ← R.add_assoc (tsum u + tsum v), R.add_neg_cancel, R.zero_add]
    rw [eL] at hsum
    exact R.not_le_of_lt hsum hle

theorem summable_mul_left {c : R} (hc : 0 ≤ c) {u : Nat → R} (hu : Summable u) :
    Summable (fun k => c * u k) := by
  refine ⟨fun k => R.mul_nonneg hc (hu.1 k), c * tsum u, fun N => ?_⟩
  rw [finSumR_mul_left]; exact R.mul_le_mul_of_nonneg_left (finSumR_le_tsum hu N) hc

theorem tsum_mul_left {c : R} (hc : 0 ≤ c) {u : Nat → R} (hu : Summable u) :
    tsum (fun k => c * u k) = c * tsum u := by
  apply R.le_antisymm
  · exact tsum_le_of_bound (summable_mul_left hc hu) (fun N => by
      rw [finSumR_mul_left]; exact R.mul_le_mul_of_nonneg_left (finSumR_le_tsum hu N) hc)
  · by_cases hc0 : c = 0
    · subst hc0; rw [R.zero_mul]; exact tsum_nonneg (summable_mul_left hc hu)
    · have hcpos : 0 < c := ⟨hc, fun h => hc0 h.symm⟩
      have h1 : tsum u ≤ R.inv c * tsum (fun k => c * u k) :=
        tsum_le_of_bound hu (fun N => by
          have h := finSumR_le_tsum (summable_mul_left hc hu) N
          rw [finSumR_mul_left] at h
          have hm := R.mul_le_mul_of_nonneg_left h (R.inv_pos hcpos).1
          rwa [← R.mul_assoc, R.mul_comm (R.inv c) c, R.mul_inv_cancel hc0, R.one_mul] at hm)
      have h2 := R.mul_le_mul_of_nonneg_left h1 hc
      rwa [← R.mul_assoc, R.mul_inv_cancel hc0, R.one_mul] at h2

/-! ### Hardy Space `H^2`, Wiener Algebra `l^1`, Cauchy Product, and Neumann Inverse -/

def Seq := Nat → C

def Seq.zero : Seq := fun _ => 0
def Seq.one : Seq := fun k => if k = 0 then 1 else 0
def Seq.add (u v : Seq) : Seq := fun k => u k + v k
def Seq.neg (u : Seq) : Seq := fun k => -u k
def Seq.sub (u v : Seq) : Seq := fun k => u k - v k
def Seq.smul (c : C) (u : Seq) : Seq := fun k => c * u k
def Seq.shift (u : Seq) : Seq := fun k => match k with | 0 => 0 | n + 1 => u n

def Seq.mul (u v : Seq) : Seq :=
  fun n => finSumC (fun j => u j * v (n - j)) (n + 1)

def InH2 (u : Seq) : Prop := Summable (fun k => C.normSq (u k))
def InL1 (u : Seq) : Prop := Summable (fun k => C.norm (u k))

noncomputable def h2NormSq (u : Seq) : R := tsum (fun k => C.normSq (u k))
noncomputable def h2Norm (u : Seq) : R := R.sqrt (h2NormSq u)
noncomputable def l1Norm (u : Seq) : R := tsum (fun k => C.norm (u k))

theorem finSumC_congr {f g : Nat → C} (n : Nat) (h : ∀ k, k < n → f k = g k) :
    finSumC f n = finSumC g n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [finSumC, finSumC, ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), h m (Nat.lt_succ_self m)]

theorem finSumR_congr {f g : Nat → R} (n : Nat) (h : ∀ k, k < n → f k = g k) :
    finSumR f n = finSumR g n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [finSumR, finSumR, ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), h m (Nat.lt_succ_self m)]

private theorem finSumC_rev (f : Nat → C) : ∀ n : Nat,
    finSumC (fun j => f (n - j)) (n + 1) = finSumC f (n + 1) := by
  intro n; induction n with
  | zero => simp only [finSumC, Nat.sub_zero]
  | succ m ih =>
    have hsplit : ∀ (g : Nat → C) (k : Nat),
        finSumC g (k + 1) = g 0 + finSumC (fun j => g (j + 1)) k := by
      intro g k; induction k with
      | zero => simp only [finSumC, C.zero_add, C.add_zero]
      | succ r ihr => rw [finSumC, ihr, finSumC, C.add_assoc]
    rw [hsplit (fun j => f (m + 1 - j)) (m + 1)]
    have h0 : m + 1 - 0 = m + 1 := Nat.sub_zero _
    rw [h0]
    have hrest : finSumC (fun j => f (m + 1 - (j + 1))) (m + 1) =
                 finSumC (fun j => f (m - j)) (m + 1) :=
      finSumC_congr (m + 1) (fun j _ => by congr 1; omega)
    rw [hrest, ih, C.add_comm]; rfl

theorem Seq.mul_comm (u v : Seq) : Seq.mul u v = Seq.mul v u := by
  funext n; unfold Seq.mul
  rw [← finSumC_rev (fun j => v j * u (n - j)) n]
  exact finSumC_congr (n + 1) (fun j hj => by
    rw [C.mul_comm]; congr 2; omega)

theorem Seq.one_mul (u : Seq) : Seq.mul Seq.one u = u := by
  funext n; unfold Seq.mul
  have hsplit : ∀ (g : Nat → C) (k : Nat),
      finSumC g (k + 1) = g 0 + finSumC (fun j => g (j + 1)) k := by
    intro g k; induction k with
    | zero => simp only [finSumC, C.zero_add, C.add_zero]
    | succ r ihr => rw [finSumC, ihr, finSumC, C.add_assoc]
  rw [hsplit _ n]
  have h0 : Seq.one 0 * u (n - 0) = u n := by
    unfold Seq.one; simp only [↓reduceIte, Nat.sub_zero, C.one_mul]
  have hrest : finSumC (fun j => Seq.one (j + 1) * u (n - (j + 1))) n = 0 := by
    have hzero : ∀ k, finSumC (fun _ => (0 : C)) k = 0 := by
      intro k; induction k with | zero => rfl | succ r ihr => rw [finSumC, ihr, C.add_zero]
    rw [finSumC_congr (g := fun _ => (0 : C)) n (fun j _ => by
      unfold Seq.one; simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte, C.zero_mul])]
    exact hzero n
  rw [h0, hrest, C.add_zero]

theorem Seq.mul_one (u : Seq) : Seq.mul u Seq.one = u := by rw [Seq.mul_comm, Seq.one_mul]

theorem Seq.mul_add (u v w : Seq) : Seq.mul u (Seq.add v w) = Seq.add (Seq.mul u v) (Seq.mul u w) := by
  funext n; unfold Seq.mul Seq.add
  rw [← finSumC_add]
  exact finSumC_congr (n + 1) (fun j _ => C.left_distrib _ _ _)

theorem Seq.add_mul (u v w : Seq) : Seq.mul (Seq.add u v) w = Seq.add (Seq.mul u w) (Seq.mul v w) := by
  rw [Seq.mul_comm, Seq.mul_add, Seq.mul_comm w u, Seq.mul_comm w v]

private theorem finSumC_swap (f : Nat → Nat → C) (m n : Nat) :
    finSumC (fun i => finSumC (fun j => f i j) n) m =
    finSumC (fun j => finSumC (fun i => f i j) m) n := by
  induction m with
  | zero =>
    have hzero : ∀ k, finSumC (fun _ => (0 : C)) k = 0 := by
      intro k; induction k with | zero => rfl | succ r ihr => rw [finSumC, ihr, C.add_zero]
    simp only [finSumC]; exact (hzero n).symm
  | succ k ih =>
    rw [finSumC, ih]
    have hstep : ∀ r, finSumC (fun j => finSumC (fun i => f i j) k) r + finSumC (fun j => f k j) r =
                      finSumC (fun j => finSumC (fun i => f i j) k + f k j) r :=
      fun r => (finSumC_add _ _ r).symm
    rw [hstep]
    exact finSumC_congr n (fun j _ => rfl)

theorem Seq.mul_assoc (u v w : Seq) : Seq.mul (Seq.mul u v) w = Seq.mul u (Seq.mul v w) := by
  funext n; unfold Seq.mul
  -- Both sides equal ∑_{i=0}^n ∑_{j=0}^{n-i} u_i v_j w_{n-i-j}
  have hzero : ∀ k, finSumC (fun _ => (0 : C)) k = 0 := by
    intro k; induction k with | zero => rfl | succ r ihr => rw [finSumC, ihr, C.add_zero]
  have hpad : ∀ (g : Nat → C) (a b : Nat), a ≤ b →
      finSumC (fun j => if j < a then g j else 0) b = finSumC g a := by
    intro g a b hab; induction b with
    | zero => have ha0 : a = 0 := by omega
              subst ha0; rfl
    | succ m ih =>
      by_cases ham : a ≤ m
      · rw [finSumC, ih ham]; simp only [show ¬(m < a) by omega, ↓reduceIte, C.add_zero]
      · have heq : a = m + 1 := by omega
        subst heq; exact finSumC_congr (m + 1) (fun j hj => by simp only [hj, ↓reduceIte])
  -- Rewrite LHS as double sum over (i, j) ∈ [0..n]×[0..n] with i + j ≤ n
  have hL : finSumC (fun k => finSumC (fun i => u i * v (k - i)) (k + 1) * w (n - k)) (n + 1) =
            finSumC (fun k => finSumC (fun i => if i ≤ k then u i * v (k - i) * w (n - k) else 0) (n + 1)) (n + 1) := by
    refine finSumC_congr (n + 1) (fun k hk => ?_)
    rw [← finSumC_mul_right, ← hpad (fun i => u i * v (k - i) * w (n - k)) (k + 1) (n + 1) (by omega)]
    exact finSumC_congr (n + 1) (fun i _ => by
      by_cases h : i ≤ k
      · simp only [show i < k + 1 by omega, h, ↓reduceIte]
      · simp only [show ¬(i < k + 1) by omega, h, ↓reduceIte])
  rw [hL, finSumC_swap]
  refine finSumC_congr (n + 1) (fun i hi => ?_)
  rw [← finSumC_mul_left]
  -- Now match ∑_{k=0}^n (if i ≤ k then u_i v_{k-i} w_{n-k} else 0) with ∑_{j=0}^{n-i} u_i (v_j w_{n-i-j})
  have hshift : ∀ (g : Nat → C) (a b : Nat),
      finSumC (fun k => if a ≤ k then g (k - a) else 0) (a + b) = finSumC g b := by
    intro g a b; induction b with
    | zero =>
      rw [Nat.add_zero, finSumC]
      rw [finSumC_congr (g := fun _ => (0 : C)) a (fun k hk => by simp only [show ¬(a ≤ k) by omega, ↓reduceIte])]
      exact hzero a
    | succ r ihr =>
      rw [← Nat.add_assoc, finSumC, ihr, finSumC]
      simp only [show a ≤ a + r by omega, ↓reduceIte, Nat.add_sub_cancel_left]
  have hni : n + 1 = i + (n - i + 1) := by omega
  rw [hni]
  have hcongr : finSumC (fun k => if i ≤ k then u i * v (k - i) * w (n - k) else 0) (i + (n - i + 1)) =
                finSumC (fun k => if i ≤ k then u i * (v (k - i) * w (n - i - (k - i))) else 0) (i + (n - i + 1)) := by
    refine finSumC_congr _ (fun k hk => ?_)
    by_cases h : i ≤ k
    · simp only [h, ↓reduceIte, C.mul_assoc]; congr 3; omega
    · simp only [h, ↓reduceIte]
  rw [hcongr]
  exact hshift (fun j => u i * (v j * w (n - i - j))) i (n - i + 1)

theorem Seq.mul_neg (u v : Seq) : Seq.mul u (Seq.neg v) = Seq.neg (Seq.mul u v) := by
  funext n; unfold Seq.mul Seq.neg
  have hneg : ∀ (g : Nat → C) (k : Nat), finSumC (fun j => -g j) k = -finSumC g k := by
    intro g k; induction k with
    | zero => exact C.ext R.neg_zero.symm R.neg_zero.symm
    | succ m ih => rw [finSumC, finSumC, ih, C.neg_add]
  rw [← hneg]
  exact finSumC_congr (n + 1) (fun j _ => C.mul_neg _ _)

theorem Seq.mul_sub (u v w : Seq) : Seq.mul u (Seq.sub v w) = Seq.sub (Seq.mul u v) (Seq.mul u w) := by
  change Seq.mul u (Seq.add v (Seq.neg w)) = Seq.add (Seq.mul u v) (Seq.neg (Seq.mul u w))
  rw [Seq.mul_add, Seq.mul_neg]

theorem Seq.sub_mul (u v w : Seq) : Seq.mul (Seq.sub u v) w = Seq.sub (Seq.mul u w) (Seq.mul v w) := by
  rw [Seq.mul_comm, Seq.mul_sub, Seq.mul_comm w u, Seq.mul_comm w v]

private theorem finSumR_cauchy_prod_le (a b : Nat → R) (ha : ∀ k, 0 ≤ a k) (hb : ∀ k, 0 ≤ b k) (N : Nat) :
    finSumR (fun n => finSumR (fun j => a j * b (n - j)) (n + 1)) N ≤
    finSumR a N * finSumR b N := by
  -- Swap sums: ∑_{n<N} ∑_{j≤n} a_j b_{n-j} = ∑_{j<N} a_j ∑_{m<N-j} b_m ≤ ∑_{j<N} a_j (∑_{m<N} b_m)
  have hswap : ∀ (f : Nat → Nat → R) (p q : Nat),
      finSumR (fun i => finSumR (fun j => f i j) q) p =
      finSumR (fun j => finSumR (fun i => f i j) p) q := by
    intro f p q; induction p with
    | zero =>
      have hz : ∀ k, finSumR (fun _ => (0 : R)) k = 0 := by
        intro k; induction k with | zero => rfl | succ r ihr => rw [finSumR, ihr, R.add_zero]
      simp only [finSumR]; exact (hz q).symm
    | succ k ih =>
      rw [finSumR, ih, ← finSumR_add]; exact finSumR_congr q (fun _ _ => rfl)
  have hpad : ∀ (g : Nat → R) (p q : Nat), p ≤ q →
      finSumR (fun j => if j < p then g j else 0) q = finSumR g p := by
    intro g p q hpq; induction q with
    | zero => have hp0 : p = 0 := by omega
              subst hp0; rfl
    | succ m ih =>
      by_cases hpm : p ≤ m
      · rw [finSumR, ih hpm]; simp only [show ¬(m < p) by omega, ↓reduceIte, R.add_zero]
      · have heq : p = m + 1 := by omega
        subst heq; exact finSumR_congr (m + 1) (fun j hj => by simp only [hj, ↓reduceIte])
  have hL : finSumR (fun n => finSumR (fun j => a j * b (n - j)) (n + 1)) N =
            finSumR (fun n => finSumR (fun j => if j ≤ n then a j * b (n - j) else 0) N) N := by
    refine finSumR_congr N (fun n hn => ?_)
    rw [← hpad (fun j => a j * b (n - j)) (n + 1) N (by omega)]
    exact finSumR_congr N (fun j _ => by
      by_cases h : j ≤ n
      · simp only [show j < n + 1 by omega, h, ↓reduceIte]
      · simp only [show ¬(j < n + 1) by omega, h, ↓reduceIte])
  rw [hL, hswap]
  have hbound : ∀ j, j < N →
      finSumR (fun n => if j ≤ n then a j * b (n - j) else 0) N ≤ a j * finSumR b N := by
    intro j hj
    have hshift : ∀ (g : Nat → R) (p q : Nat),
        finSumR (fun n => if p ≤ n then g (n - p) else 0) (p + q) = finSumR g q := by
      intro g p q; induction q with
      | zero =>
        have hz : ∀ k, finSumR (fun _ => (0 : R)) k = 0 := by
          intro k; induction k with | zero => rfl | succ r ihr => rw [finSumR, ihr, R.add_zero]
        rw [Nat.add_zero, finSumR]
        rw [finSumR_congr (g := fun _ => (0 : R)) p (fun k hk => by simp only [show ¬(p ≤ k) by omega, ↓reduceIte])]
        exact hz p
      | succ r ihr =>
        rw [← Nat.add_assoc, finSumR, ihr, finSumR]
        simp only [show p ≤ p + r by omega, ↓reduceIte, Nat.add_sub_cancel_left]
    have hNj : N = j + (N - j) := by omega
    rw [hNj, hshift (fun m => a j * b m) j (N - j), finSumR_mul_left]
    exact R.mul_le_mul_of_nonneg_left (finSumR_le_of_le hb (by omega)) (ha j)
  have h1 : finSumR (fun j => finSumR (fun n => if j ≤ n then a j * b (n - j) else 0) N) N ≤
            finSumR (fun j => a j * finSumR b N) N := by
    have hrec : ∀ k, k ≤ N →
        finSumR (fun j => finSumR (fun n => if j ≤ n then a j * b (n - j) else 0) N) k ≤
        finSumR (fun j => a j * finSumR b N) k := by
      intro k hk; induction k with
      | zero => exact R.le_refl 0
      | succ m ih =>
        rw [finSumR, finSumR]
        exact R.add_le_add (ih (by omega)) (hbound m (by omega))
    exact hrec N (Nat.le_refl N)
  have hR : finSumR (fun j => a j * finSumR b N) N = finSumR a N * finSumR b N := by
    rw [R.mul_comm, ← finSumR_mul_left]
    exact finSumR_congr N (fun j _ => R.mul_comm _ _)
  rwa [hR] at h1

theorem InH2.of_InL1 {u : Seq} (hu : InL1 u) : InH2 u := by
  refine ⟨fun k => C.normSq_nonneg (u k), l1Norm u * l1Norm u, fun N => ?_⟩
  have hterm : ∀ k, C.normSq (u k) ≤ l1Norm u * C.norm (u k) := fun k => by
    rw [← C.norm_sq, R.mul_comm (l1Norm u)]
    exact R.mul_le_mul_of_nonneg_left (term_le_tsum hu k) (C.norm_nonneg (u k))
  exact R.le_trans (finSumR_mono hterm N) (by
    rw [finSumR_mul_left]; exact R.mul_le_mul_of_nonneg_left (finSumR_le_tsum hu N) (tsum_nonneg hu))

theorem h2Norm_le_l1Norm {u : Seq} (hu : InL1 u) : h2Norm u ≤ l1Norm u := by
  have hsq : h2NormSq u ≤ l1Norm u * l1Norm u := by
    apply tsum_le_of_bound (InH2.of_InL1 hu)
    intro N
    have hterm : ∀ k, C.normSq (u k) ≤ l1Norm u * C.norm (u k) := fun k => by
      rw [← C.norm_sq, R.mul_comm (l1Norm u)]
      exact R.mul_le_mul_of_nonneg_left (term_le_tsum hu k) (C.norm_nonneg (u k))
    exact R.le_trans (finSumR_mono hterm N) (by
      rw [finSumR_mul_left]; exact R.mul_le_mul_of_nonneg_left (finSumR_le_tsum hu N) (tsum_nonneg hu))
  have h := R.sqrt_le_sqrt (tsum_nonneg (InH2.of_InL1 hu)) hsq
  change h2Norm u ≤ R.sqrt (l1Norm u * l1Norm u) at h
  have hnn : 0 ≤ l1Norm u := tsum_nonneg hu
  rwa [R.sqrt_sq hnn] at h

theorem InH2.mul_l1 {u v : Seq} (hu : InL1 u) (hv : InH2 v) :
    InH2 (Seq.mul u v) ∧ h2Norm (Seq.mul u v) ≤ l1Norm u * h2Norm v := by
  have hbound : ∀ N, finSumR (fun n => C.normSq (Seq.mul u v n)) N ≤
                     l1Norm u * l1Norm u * h2NormSq v := by
    intro N
    have hterm : ∀ n, C.normSq (Seq.mul u v n) ≤
        l1Norm u * finSumR (fun j => C.norm (u j) * C.normSq (v (n - j))) (n + 1) := by
      intro n
      have h1 : C.norm (Seq.mul u v n) ≤ finSumR (fun j => C.norm (u j) * C.norm (v (n - j))) (n + 1) := by
        have h := finSumC_norm_le (fun j => u j * v (n - j)) (n + 1)
        have heq := finSumR_congr (n + 1) (fun j _ => C.norm_mul (u j) (v (n - j)))
        rwa [heq] at h
      have hsq : C.normSq (Seq.mul u v n) ≤
          finSumR (fun j => C.norm (u j) * C.norm (v (n - j))) (n + 1) *
          finSumR (fun j => C.norm (u j) * C.norm (v (n - j))) (n + 1) := by
        rw [← C.norm_sq]
        have hnn := finSumR_nonneg (fun j => R.mul_nonneg (C.norm_nonneg (u j)) (C.norm_nonneg (v (n - j)))) (n + 1)
        exact R.le_trans (R.mul_le_mul_of_nonneg_left h1 (C.norm_nonneg _))
                         (R.mul_le_mul_of_nonneg_right h1 hnn)
      have hcs := finSumR_cauchy_schwarz
        (fun j => R.sqrt (C.norm (u j)))
        (fun j => R.sqrt (C.norm (u j)) * C.norm (v (n - j)))
        (fun j => R.sqrt_nonneg _)
        (fun j => R.mul_nonneg (R.sqrt_nonneg _) (C.norm_nonneg _))
        (n + 1)
      have eL : finSumR (fun j => R.sqrt (C.norm (u j)) * (R.sqrt (C.norm (u j)) * C.norm (v (n - j)))) (n + 1) =
                finSumR (fun j => C.norm (u j) * C.norm (v (n - j))) (n + 1) :=
        finSumR_congr (n + 1) (fun j _ => by rw [← R.mul_assoc, R.sqrt_mul_self (C.norm_nonneg _)])
      have eR1 : finSumR (fun j => R.sqrt (C.norm (u j)) * R.sqrt (C.norm (u j))) (n + 1) =
                 finSumR (fun j => C.norm (u j)) (n + 1) :=
        finSumR_congr (n + 1) (fun j _ => R.sqrt_mul_self (C.norm_nonneg _))
      have eR2 : finSumR (fun j => (R.sqrt (C.norm (u j)) * C.norm (v (n - j))) *
                                   (R.sqrt (C.norm (u j)) * C.norm (v (n - j)))) (n + 1) =
                 finSumR (fun j => C.norm (u j) * C.normSq (v (n - j))) (n + 1) :=
        finSumR_congr (n + 1) (fun j _ => by
          calc (R.sqrt (C.norm (u j)) * C.norm (v (n - j))) * (R.sqrt (C.norm (u j)) * C.norm (v (n - j)))
              = (R.sqrt (C.norm (u j)) * R.sqrt (C.norm (u j))) * (C.norm (v (n - j)) * C.norm (v (n - j))) := by
                rw [R.mul_assoc, ← R.mul_assoc (C.norm (v (n - j))), R.mul_comm (C.norm (v (n - j))),
                    R.mul_assoc (R.sqrt (C.norm (u j))) (C.norm (v (n - j))), ← R.mul_assoc]
            _ = C.norm (u j) * C.normSq (v (n - j)) := by rw [R.sqrt_mul_self (C.norm_nonneg _), C.norm_sq])
      rw [eL, eR1, eR2] at hcs
      have hle_l1 : finSumR (fun j => C.norm (u j)) (n + 1) ≤ l1Norm u := finSumR_le_tsum hu (n + 1)
      have hnn2 := finSumR_nonneg (fun j => R.mul_nonneg (C.norm_nonneg (u j)) (C.normSq_nonneg (v (n - j)))) (n + 1)
      exact R.le_trans hsq (R.le_trans hcs (R.mul_le_mul_of_nonneg_right hle_l1 hnn2))
    have hsum := finSumR_mono hterm N
    rw [finSumR_mul_left] at hsum
    have hcp := finSumR_cauchy_prod_le (fun j => C.norm (u j)) (fun m => C.normSq (v m))
      (fun j => C.norm_nonneg _) (fun m => C.normSq_nonneg _) N
    have h1 := R.le_trans hcp (R.le_trans
      (R.mul_le_mul_of_nonneg_right (finSumR_le_tsum hu N) (finSumR_nonneg (fun m => C.normSq_nonneg _) N))
      (R.mul_le_mul_of_nonneg_left (finSumR_le_tsum hv N) (tsum_nonneg hu)))
    exact R.le_trans hsum (by
      rw [R.mul_assoc]; exact R.mul_le_mul_of_nonneg_left h1 (tsum_nonneg hu))
  have hin : InH2 (Seq.mul u v) := ⟨fun n => C.normSq_nonneg _, l1Norm u * l1Norm u * h2NormSq v, hbound⟩
  refine ⟨hin, ?_⟩
  have hsq : h2NormSq (Seq.mul u v) ≤ (l1Norm u * h2Norm v) * (l1Norm u * h2Norm v) := by
    have e : (l1Norm u * h2Norm v) * (l1Norm u * h2Norm v) = l1Norm u * l1Norm u * h2NormSq v := by
      calc (l1Norm u * h2Norm v) * (l1Norm u * h2Norm v)
          = (l1Norm u * l1Norm u) * (h2Norm v * h2Norm v) := by
            rw [R.mul_assoc, ← R.mul_assoc (h2Norm v), R.mul_comm (h2Norm v), R.mul_assoc (l1Norm u), ← R.mul_assoc]
        _ = l1Norm u * l1Norm u * h2NormSq v := by
            have hv2 : h2Norm v * h2Norm v = h2NormSq v := R.sqrt_mul_self (tsum_nonneg hv)
            rw [hv2]
    rw [e]; exact tsum_le_of_bound hin hbound
  have h := R.sqrt_le_sqrt (tsum_nonneg hin) hsq
  change h2Norm (Seq.mul u v) ≤ R.sqrt ((l1Norm u * h2Norm v) * (l1Norm u * h2Norm v)) at h
  have hnn : 0 ≤ l1Norm u * h2Norm v := R.mul_nonneg (tsum_nonneg hu) (R.sqrt_nonneg _)
  rwa [R.sqrt_sq hnn] at h

theorem InH2.add {u v : Seq} (hu : InH2 u) (hv : InH2 v) :
    InH2 (Seq.add u v) ∧ h2Norm (Seq.add u v) ≤ h2Norm u + h2Norm v := by
  have hterm : ∀ k, C.normSq (u k + v k) ≤ (C.normSq (u k) + C.normSq (u k)) + (C.normSq (v k) + C.normSq (v k)) := by
    intro k
    have h1 := C.norm_add (u k) (v k)
    have h2 : C.normSq (u k + v k) ≤ (C.norm (u k) + C.norm (v k)) * (C.norm (u k) + C.norm (v k)) := by
      rw [← C.norm_sq]
      exact R.le_trans (R.mul_le_mul_of_nonneg_left h1 (C.norm_nonneg _))
        (R.mul_le_mul_of_nonneg_right h1 (R.add_le_add (C.norm_nonneg _) (C.norm_nonneg _)))
    have h3 : (C.norm (u k) + C.norm (v k)) * (C.norm (u k) + C.norm (v k)) ≤
              (C.normSq (u k) + C.normSq (u k)) + (C.normSq (v k) + C.normSq (v k)) := by
      have hsq : 0 ≤ (C.norm (u k) - C.norm (v k)) * (C.norm (u k) - C.norm (v k)) := R.sq_nonneg _
      have hexp : (C.norm (u k) + C.norm (v k)) * (C.norm (u k) + C.norm (v k)) +
                  (C.norm (u k) - C.norm (v k)) * (C.norm (u k) - C.norm (v k)) =
                  (C.normSq (u k) + C.normSq (u k)) + (C.normSq (v k) + C.normSq (v k)) := by
        rw [R.sub_eq_add_neg, R.left_distrib, R.right_distrib, R.right_distrib,
            R.left_distrib, R.right_distrib, R.right_distrib,
            R.neg_mul, R.mul_neg, R.mul_neg, R.neg_mul, R.neg_neg,
            C.norm_sq, C.norm_sq, R.mul_comm (C.norm (v k)) (C.norm (u k))]
        rw [R.ring4_add ((u k).normSq + (u k).norm * (v k).norm),
            R.ring4_add (u k).normSq, R.add_neg_cancel, R.add_zero,
            R.ring4_add ((u k).norm * (v k).norm), R.add_neg_cancel, R.zero_add]
      rw [← hexp]
      have := R.add_le_add_left hsq ((C.norm (u k) + C.norm (v k)) * (C.norm (u k) + C.norm (v k)))
      rwa [R.add_zero] at this
    exact R.le_trans h2 h3
  have hin : InH2 (Seq.add u v) :=
    summable_of_le (fun k => C.normSq_nonneg _) hterm (summable_add (summable_add hu hu) (summable_add hv hv))
  refine ⟨hin, ?_⟩
  -- Triangle inequality for h2Norm via finite sums + Cauchy-Schwarz
  have hfin : ∀ N, finSumR (fun k => C.normSq (u k + v k)) N ≤ (h2Norm u + h2Norm v) * (h2Norm u + h2Norm v) := by
    intro N
    have h1 : finSumR (fun k => C.normSq (u k + v k)) N ≤
              finSumR (fun k => C.normSq (u k)) N + finSumR (fun k => C.normSq (v k)) N +
              (finSumR (fun k => C.norm (u k) * C.norm (v k)) N + finSumR (fun k => C.norm (u k) * C.norm (v k)) N) := by
      have ht : ∀ k, C.normSq (u k + v k) ≤
          C.normSq (u k) + C.normSq (v k) + (C.norm (u k) * C.norm (v k) + C.norm (u k) * C.norm (v k)) := by
        intro k
        have hn := C.norm_add (u k) (v k)
        have hsq' : C.normSq (u k + v k) ≤ (C.norm (u k) + C.norm (v k)) * (C.norm (u k) + C.norm (v k)) := by
          rw [← C.norm_sq]
          exact R.le_trans (R.mul_le_mul_of_nonneg_left hn (C.norm_nonneg _))
            (R.mul_le_mul_of_nonneg_right hn (R.add_le_add (C.norm_nonneg _) (C.norm_nonneg _)))
        have hexp : (C.norm (u k) + C.norm (v k)) * (C.norm (u k) + C.norm (v k)) =
                    C.normSq (u k) + C.normSq (v k) + (C.norm (u k) * C.norm (v k) + C.norm (u k) * C.norm (v k)) := by
          rw [R.left_distrib, R.right_distrib, R.right_distrib, C.norm_sq, C.norm_sq,
              R.mul_comm (C.norm (v k)) (C.norm (u k)),
              R.add_comm (C.norm (u k) * C.norm (v k)) (C.normSq (v k)),
              R.ring4_add]
        rwa [hexp] at hsq'
      have hm := finSumR_mono ht N
      rwa [finSumR_add, finSumR_add, finSumR_add] at hm
    have hcs := finSumR_cauchy_schwarz (fun k => C.norm (u k)) (fun k => C.norm (v k))
      (fun k => C.norm_nonneg _) (fun k => C.norm_nonneg _) N
    have hcs_le : finSumR (fun k => C.norm (u k) * C.norm (v k)) N ≤ h2Norm u * h2Norm v := by
      have e1 : finSumR (fun k => C.norm (u k) * C.norm (u k)) N = finSumR (fun k => C.normSq (u k)) N :=
        finSumR_congr N (fun k _ => C.norm_sq _)
      have e2 : finSumR (fun k => C.norm (v k) * C.norm (v k)) N = finSumR (fun k => C.normSq (v k)) N :=
        finSumR_congr N (fun k _ => C.norm_sq _)
      rw [e1, e2] at hcs
      have hprod : finSumR (fun k => C.normSq (u k)) N * finSumR (fun k => C.normSq (v k)) N ≤
                   (h2Norm u * h2Norm v) * (h2Norm u * h2Norm v) := by
        have eR : (h2Norm u * h2Norm v) * (h2Norm u * h2Norm v) = h2NormSq u * h2NormSq v := by
          calc (h2Norm u * h2Norm v) * (h2Norm u * h2Norm v)
              = (h2Norm u * h2Norm u) * (h2Norm v * h2Norm v) := by
                rw [R.mul_assoc, ← R.mul_assoc (h2Norm v), R.mul_comm (h2Norm v), R.mul_assoc (h2Norm u), ← R.mul_assoc]
            _ = h2NormSq u * h2NormSq v := by
                have hu2 : h2Norm u * h2Norm u = h2NormSq u := R.sqrt_mul_self (tsum_nonneg hu)
                have hv2 : h2Norm v * h2Norm v = h2NormSq v := R.sqrt_mul_self (tsum_nonneg hv)
                rw [hu2, hv2]
        rw [eR]
        exact R.le_trans
          (R.mul_le_mul_of_nonneg_right (finSumR_le_tsum hu N) (finSumR_nonneg (fun k => C.normSq_nonneg _) N))
          (R.mul_le_mul_of_nonneg_left (finSumR_le_tsum hv N) (tsum_nonneg hu))
      have hnn := finSumR_nonneg (fun k => R.mul_nonneg (C.norm_nonneg (u k)) (C.norm_nonneg (v k))) N
      have h := R.sqrt_le_sqrt (R.mul_nonneg hnn hnn) (R.le_trans hcs hprod)
      have hnn2 : 0 ≤ h2Norm u * h2Norm v := R.mul_nonneg (R.sqrt_nonneg _) (R.sqrt_nonneg _)
      rwa [R.sqrt_sq hnn, R.sqrt_sq hnn2] at h
    have hexpR : (h2Norm u + h2Norm v) * (h2Norm u + h2Norm v) =
                 h2NormSq u + h2NormSq v + (h2Norm u * h2Norm v + h2Norm u * h2Norm v) := by
      have hu2 : h2Norm u * h2Norm u = h2NormSq u := R.sqrt_mul_self (tsum_nonneg hu)
      have hv2 : h2Norm v * h2Norm v = h2NormSq v := R.sqrt_mul_self (tsum_nonneg hv)
      rw [R.left_distrib, R.right_distrib, R.right_distrib, hu2, hv2,
          R.mul_comm (h2Norm v) (h2Norm u),
          R.add_comm (h2Norm u * h2Norm v) (h2NormSq v),
          R.ring4_add]
    rw [hexpR]
    exact R.le_trans h1 (R.add_le_add (R.add_le_add (finSumR_le_tsum hu N) (finSumR_le_tsum hv N))
      (R.add_le_add hcs_le hcs_le))
  have h := R.sqrt_le_sqrt (tsum_nonneg hin) (tsum_le_of_bound hin hfin)
  change h2Norm (Seq.add u v) ≤ R.sqrt ((h2Norm u + h2Norm v) * (h2Norm u + h2Norm v)) at h
  have hnn : 0 ≤ h2Norm u + h2Norm v := R.add_le_add (R.sqrt_nonneg _) (R.sqrt_nonneg _)
  rwa [R.sqrt_sq hnn] at h

theorem InH2.neg {u : Seq} (hu : InH2 u) : InH2 (Seq.neg u) ∧ h2Norm (Seq.neg u) = h2Norm u := by
  have heq : (fun k => C.normSq (Seq.neg u k)) = (fun k => C.normSq (u k)) := by
    funext k; rw [← C.norm_sq, ← C.norm_sq]; change C.norm (-u k) * C.norm (-u k) = _
    rw [C.norm_neg]
  exact ⟨by unfold InH2; rwa [heq], by unfold h2Norm h2NormSq; rw [heq]⟩

theorem InH2.sub {u v : Seq} (hu : InH2 u) (hv : InH2 v) :
    InH2 (Seq.sub u v) ∧ h2Norm (Seq.sub u v) ≤ h2Norm u + h2Norm v := by
  have h := InH2.add hu (InH2.neg hv).1
  rw [(InH2.neg hv).2] at h; exact h

/-! ### Neumann Inverse in `l^1` (5-line strong recursion!) -/

def neumannInv (h : Seq) : Nat → C
  | 0 => 1
  | n + 1 => -finSumC (fun j => h (j + 1) * neumannInv h (n - j)) (n + 1)

theorem neumannInv_spec {h : Seq} (hh0 : h 0 = 0) (hh : InL1 h) (hnorm : l1Norm h ≤ 1 / 2) :
    let g := Seq.add Seq.one h
    let f := neumannInv h
    f 0 = 1 ∧ Seq.mul g f = Seq.one ∧ InL1 f ∧ l1Norm f ≤ 2 := by
  intro g f
  have hf0 : f 0 = 1 := by unfold f; rw [neumannInv]
  have hmul : Seq.mul g f = Seq.one := by
    funext n; unfold Seq.mul
    cases n with
    | zero =>
      simp only [finSumC, C.zero_add, Nat.sub_zero, Seq.one, ↓reduceIte]
      change (1 + h 0) * f 0 = 1
      rw [hh0, C.add_zero, hf0, C.mul_one]
    | succ m =>
      have hsplit : ∀ (p : Nat → C) (k : Nat),
          finSumC p (k + 1) = p 0 + finSumC (fun j => p (j + 1)) k := by
        intro p k; induction k with
        | zero => simp only [finSumC, C.zero_add, C.add_zero]
        | succ r ihr => rw [finSumC, ihr, finSumC, C.add_assoc]
      rw [hsplit _ (m + 1)]
      have ht0 : g 0 * f (m + 1 - 0) = f (m + 1) := by
        change (1 + h 0) * f (m + 1) = f (m + 1); rw [hh0, C.add_zero, C.one_mul]
      have hrest : finSumC (fun j => g (j + 1) * f (m + 1 - (j + 1))) (m + 1) =
                   finSumC (fun j => h (j + 1) * f (m - j)) (m + 1) :=
        finSumC_congr (m + 1) (fun j _ => by
          have hg : g (j + 1) = h (j + 1) := by
            change (if j + 1 = 0 then (1 : C) else 0) + h (j + 1) = h (j + 1)
            simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte, C.zero_add]
          rw [hg]; congr 2; omega)
      rw [ht0, hrest]
      have hfstep : f (m + 1) = -finSumC (fun j => h (j + 1) * f (m - j)) (m + 1) := by
        unfold f; rw [neumannInv]
      rw [hfstep, C.add_comm, C.add_neg_cancel]
      unfold Seq.one; simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte]
  have hbound : ∀ N, finSumR (fun n => C.norm (f n)) N ≤ 2 := by
    intro N
    cases N with
    | zero => rw [finSumR]; exact R.zero_lt_two.1
    | succ M =>
      let P := finSumR (fun n => C.norm (f n)) (M + 1)
      have hP : P ≤ 1 + (1 / 2) * P := by
        have hsplit : ∀ (p : Nat → R) (k : Nat),
            finSumR p (k + 1) = p 0 + finSumR (fun j => p (j + 1)) k := by
          intro p k; induction k with
          | zero => simp only [finSumR, R.zero_add, R.add_zero]
          | succ r ihr => rw [finSumR, ihr, finSumR, R.add_assoc]
        change finSumR (fun n => C.norm (f n)) (M + 1) ≤ _
        rw [hsplit _ M]
        have h0 : C.norm (f 0) = 1 := by
          rw [hf0]; change C.norm (C.ofR 1) = 1; rw [C.norm_ofR, R.abs_of_nonneg R.zero_lt_one.1]
        rw [h0]
        apply R.add_le_add_left
        have hterm : ∀ m, C.norm (f (m + 1)) ≤
            finSumR (fun j => C.norm (h (j + 1)) * C.norm (f (m - j))) (m + 1) := fun m => by
          have hfstep : f (m + 1) = -finSumC (fun j => h (j + 1) * f (m - j)) (m + 1) := by
            unfold f; rw [neumannInv]
          rw [hfstep, C.norm_neg]
          have h1 := finSumC_norm_le (fun j => h (j + 1) * f (m - j)) (m + 1)
          have h2 : finSumR (fun j => C.norm (h (j + 1) * f (m - j))) (m + 1) =
                    finSumR (fun j => C.norm (h (j + 1)) * C.norm (f (m - j))) (m + 1) :=
            finSumR_congr (m + 1) (fun j _ => C.norm_mul _ _)
          rwa [h2] at h1
        have hsum := finSumR_mono hterm M
        have hcp := finSumR_cauchy_prod_le (fun j => C.norm (h (j + 1))) (fun m => C.norm (f m))
          (fun j => C.norm_nonneg _) (fun m => C.norm_nonneg _) M
        have hh_le : finSumR (fun j => C.norm (h (j + 1))) M ≤ l1Norm h := by
          have hsh : finSumR (fun j => C.norm (h j)) (M + 1) = C.norm (h 0) + finSumR (fun j => C.norm (h (j + 1))) M :=
            hsplit (fun j => C.norm (h j)) M
          have hle1 : finSumR (fun j => C.norm (h (j + 1))) M ≤ finSumR (fun j => C.norm (h j)) (M + 1) := by
            rw [hsh]
            have := R.add_le_add_right (C.norm_nonneg (h 0)) (finSumR (fun j => C.norm (h (j + 1))) M)
            rwa [R.zero_add] at this
          exact R.le_trans hle1 (finSumR_le_tsum hh (M + 1))
        have hf_le : finSumR (fun m => C.norm (f m)) M ≤ P :=
          finSumR_le_of_le (fun m => C.norm_nonneg _) (Nat.le_succ M)
        exact R.le_trans hsum (R.le_trans hcp (R.le_trans
          (R.mul_le_mul_of_nonneg_right (R.le_trans hh_le hnorm) (finSumR_nonneg (fun m => C.norm_nonneg _) M))
          (R.mul_le_mul_of_nonneg_left hf_le (R.half_pos R.zero_lt_one).1)))
      -- From P ≤ 1 + (1/2) P, multiply by 2: 2 P ≤ 2 + P, so P ≤ 2
      have h2P : 2 * P ≤ 2 * (1 + (1 / 2) * P) := R.mul_le_mul_of_nonneg_left hP R.zero_lt_two.1
      have h2eq : 2 * (1 + (1 / 2) * P) = 2 + P := by
        rw [R.left_distrib, R.mul_one, ← R.mul_assoc]
        have h2h : (2 : R) * (1 / 2) = 1 := by
          change (2 : R) * (1 * R.inv 2) = 1
          rw [R.one_mul, R.mul_inv_cancel R.zero_lt_two.2.symm]
        rw [h2h, R.one_mul]
      have h2PL : 2 * P = P + P := by
        have h2 : (2 : R) = 1 + 1 := by
          change R.ofQ 2 = R.ofQ 1 + R.ofQ 1; rw [← R.ofQ_add]
          exact congrArg R.ofQ (Quotient.sound (show QPre.equiv _ _ by unfold QPre.equiv QPre.add; dsimp))
        rw [h2, R.right_distrib, R.one_mul]
      rw [h2eq, h2PL] at h2P
      have hfin := R.add_le_add_right h2P (-P)
      rwa [R.add_assoc P P (-P), R.add_neg_cancel, R.add_zero,
           R.add_assoc 2 P (-P), R.add_neg_cancel, R.add_zero] at hfin
  have hfl1 : InL1 f := ⟨fun n => C.norm_nonneg _, 2, hbound⟩
  exact ⟨hf0, hmul, hfl1, tsum_le_of_bound hfl1 hbound⟩

/-! ## Section 5: Polynomials, Taylor Bounds, Root Bound, 2D EVT, and Simple-Zero Perturbation -/

def IsPoly (n : Nat) (p : Seq) : Prop := ∀ k, n < k → p k = 0

def polyEval (n : Nat) (p : Seq) (z : C) : C :=
  finSumC (fun j => p j * C.pow z j) (n + 1)

def polyDerivEval (n : Nat) (p : Seq) (z : C) : C :=
  finSumC (fun j => C.ofNat (j + 1) * p (j + 1) * C.pow z j) n

theorem IsPoly.inL1 {n : Nat} {p : Seq} (hp : IsPoly n p) : InL1 p := by
  refine ⟨fun k => C.norm_nonneg _, finSumR (fun k => C.norm (p k)) (n + 1), fun N => ?_⟩
  by_cases hN : N ≤ n + 1
  · exact finSumR_le_of_le (fun k => C.norm_nonneg _) hN
  · have hle : n + 1 ≤ N := by omega
    have heq : ∀ m, n + 1 ≤ m → finSumR (fun k => C.norm (p k)) m = finSumR (fun k => C.norm (p k)) (n + 1) := by
      intro m hm; induction m with
      | zero => omega
      | succ k ih =>
        by_cases hk : n + 1 ≤ k
        · rw [finSumR, ih hk, hp k (by omega), C.norm_eq_zero.mpr rfl, R.add_zero]
        · have : k + 1 = n + 1 := by omega
          rw [this]
    rw [heq N hle]; exact R.le_refl _

theorem IsPoly.inH2 {n : Nat} {p : Seq} (hp : IsPoly n p) : InH2 p := InH2.of_InL1 hp.inL1

theorem IsPoly.mono {m n : Nat} {p : Seq} (hmn : m ≤ n) (hp : IsPoly m p) : IsPoly n p :=
  fun k hk => hp k (by omega)

theorem polyEval_add (n : Nat) (p q : Seq) (z : C) :
    polyEval n (Seq.add p q) z = polyEval n p z + polyEval n q z := by
  unfold polyEval Seq.add; rw [← finSumC_add]
  exact finSumC_congr (n + 1) (fun j _ => C.right_distrib _ _ _)

theorem polyEval_sub (n : Nat) (p q : Seq) (z : C) :
    polyEval n (Seq.sub p q) z = polyEval n p z - polyEval n q z := by
  unfold polyEval Seq.sub
  have hneg : ∀ k, finSumC (fun j => -q j * C.pow z j) k = -finSumC (fun j => q j * C.pow z j) k := by
    intro k; induction k with
    | zero => exact C.ext R.neg_zero.symm R.neg_zero.symm
    | succ m ih => rw [finSumC, finSumC, ih, C.neg_mul, C.neg_add]
  rw [C.sub_eq_add_neg, ← hneg, ← finSumC_add]
  exact finSumC_congr (n + 1) (fun j _ => by rw [C.sub_eq_add_neg, C.right_distrib, C.neg_mul])

theorem polyDerivEval_sub (n : Nat) (p q : Seq) (z : C) :
    polyDerivEval n (Seq.sub p q) z = polyDerivEval n p z - polyDerivEval n q z := by
  unfold polyDerivEval Seq.sub
  have hneg : ∀ k, finSumC (fun j => -(C.ofNat (j + 1) * q (j + 1) * C.pow z j)) k =
                   -finSumC (fun j => C.ofNat (j + 1) * q (j + 1) * C.pow z j) k := by
    intro k; induction k with
    | zero => exact C.ext R.neg_zero.symm R.neg_zero.symm
    | succ m ih => rw [finSumC, finSumC, ih, C.neg_add]
  rw [C.sub_eq_add_neg, ← hneg, ← finSumC_add]
  exact finSumC_congr n (fun j _ => by
    rw [C.sub_eq_add_neg, C.left_distrib, C.mul_neg, C.right_distrib, C.neg_mul])

theorem polyEval_of_mono {m n : Nat} {p : Seq} (hmn : m ≤ n) (hp : IsPoly m p) (z : C) :
    polyEval n p z = polyEval m p z := by
  unfold polyEval
  induction n with
  | zero => have : m = 0 := by omega
            subst this; rfl
  | succ k ih =>
    by_cases hmk : m ≤ k
    · rw [finSumC, ih hmk, hp (k + 1) (by omega), C.zero_mul, C.add_zero]
    · have : m = k + 1 := by omega
      subst this; rfl

theorem polyDerivEval_of_mono {m n : Nat} {p : Seq} (hmn : m ≤ n) (hp : IsPoly m p) (z : C) :
    polyDerivEval n p z = polyDerivEval m p z := by
  unfold polyDerivEval
  induction n with
  | zero => have : m = 0 := by omega
            subst this; rfl
  | succ k ih =>
    by_cases hmk : m ≤ k
    · rw [finSumC, ih hmk, hp (k + 1) (by omega), C.mul_zero, C.zero_mul, C.add_zero]
    · have : m = k + 1 := by omega
      subst this; rfl

theorem polyEval_bound_h2 {n : Nat} {p : Seq} (hp : IsPoly n p) {z : C} {L : R}
    (hL1 : 1 ≤ L) (hzL : C.norm z ≤ L) :
    C.norm (polyEval n p z) ≤ R.ofNat (n + 1) * R.pow L n * h2Norm p := by
  have h1 := finSumC_norm_le (fun j => p j * C.pow z j) (n + 1)
  have hterm : ∀ j, j < n + 1 → C.norm (p j * C.pow z j) ≤ R.pow L n * h2Norm p := fun j hj => by
    rw [C.norm_mul, C.norm_pow]
    have hpj : C.norm (p j) ≤ h2Norm p := by
      have hsq : C.normSq (p j) ≤ h2NormSq p := term_le_tsum hp.inH2 j
      have h := R.sqrt_le_sqrt (C.normSq_nonneg _) hsq
      rwa [← C.norm_sq, R.sqrt_sq (C.norm_nonneg _)] at h
    have hpow_le : R.pow (C.norm z) j ≤ R.pow L j := by
      clear hpj hj
      induction j with
      | zero => exact R.le_refl 1
      | succ m ih =>
        rw [R.pow, R.pow]
        exact R.le_trans (R.mul_le_mul_of_nonneg_right ih (C.norm_nonneg z))
          (R.mul_le_mul_of_nonneg_left hzL (R.pow_nonneg (R.le_trans R.zero_lt_one.1 hL1) m))
    have hpow_n : R.pow L j ≤ R.pow L n := R.pow_mono_exp hL1 (by omega)
    exact R.le_trans (R.mul_le_mul_of_nonneg_left (R.le_trans hpow_le hpow_n) (C.norm_nonneg _))
      (by rw [R.mul_comm (C.norm (p j))]; exact R.mul_le_mul_of_nonneg_left hpj (R.pow_nonneg (R.le_trans R.zero_lt_one.1 hL1) n))
  have hsum : ∀ k, k ≤ n + 1 → finSumR (fun j => C.norm (p j * C.pow z j)) k ≤ R.ofNat k * (R.pow L n * h2Norm p) := by
    intro k hk; induction k with
    | zero =>
      rw [finSumR]; change 0 ≤ (0 : R) * _; rw [R.zero_mul]; exact R.le_refl 0
    | succ m ih =>
      rw [finSumR, R.ofNat_add, R.right_distrib]
      change finSumR _ m + C.norm (p m * C.pow z m) ≤ _ + (1 : R) * (R.pow L n * h2Norm p)
      rw [R.one_mul]
      exact R.add_le_add (ih (by omega)) (hterm m (by omega))
  exact R.le_trans h1 (by have := hsum (n + 1) (Nat.le_refl _); rwa [R.mul_assoc])

theorem polyDerivEval_bound_h2 {n : Nat} {p : Seq} (hp : IsPoly n p) {z : C} {L : R}
    (hL1 : 1 ≤ L) (hzL : C.norm z ≤ L) :
    C.norm (polyDerivEval n p z) ≤ R.ofNat (n + 1) * R.ofNat (n + 1) * R.pow L n * h2Norm p := by
  have h1 := finSumC_norm_le (fun j => C.ofNat (j + 1) * p (j + 1) * C.pow z j) n
  have hterm : ∀ j, j < n → C.norm (C.ofNat (j + 1) * p (j + 1) * C.pow z j) ≤
      R.ofNat (n + 1) * R.pow L n * h2Norm p := fun j hj => by
    rw [C.norm_mul, C.norm_mul, C.norm_pow]
    have hcj : C.norm (C.ofNat (j + 1)) = R.ofNat (j + 1) := by
      change C.norm (C.ofR (R.ofNat (j + 1))) = _
      rw [C.norm_ofR, R.abs_of_nonneg (R.ofNat_le (Nat.zero_le _))]
    rw [hcj]
    have hpj : C.norm (p (j + 1)) ≤ h2Norm p := by
      have hsq : C.normSq (p (j + 1)) ≤ h2NormSq p := term_le_tsum hp.inH2 (j + 1)
      have h := R.sqrt_le_sqrt (C.normSq_nonneg _) hsq
      rwa [← C.norm_sq, R.sqrt_sq (C.norm_nonneg _)] at h
    have hpow_le : R.pow (C.norm z) j ≤ R.pow L n := by
      have hle1 : R.pow (C.norm z) j ≤ R.pow L j := by
        clear hpj hj hcj
        induction j with
        | zero => exact R.le_refl 1
        | succ m ih =>
          rw [R.pow, R.pow]
          exact R.le_trans (R.mul_le_mul_of_nonneg_right ih (C.norm_nonneg z))
            (R.mul_le_mul_of_nonneg_left hzL (R.pow_nonneg (R.le_trans R.zero_lt_one.1 hL1) m))
      exact R.le_trans hle1 (R.pow_mono_exp hL1 (by omega))
    have hjn : R.ofNat (j + 1) ≤ R.ofNat (n + 1) := R.ofNat_le (by omega)
    have hLnn : 0 ≤ R.pow L n := R.pow_nonneg (R.le_trans R.zero_lt_one.1 hL1) n
    have h1' : R.ofNat (j + 1) * C.norm (p (j + 1)) ≤ R.ofNat (n + 1) * h2Norm p :=
      R.le_trans (R.mul_le_mul_of_nonneg_right hjn (C.norm_nonneg _))
                 (R.mul_le_mul_of_nonneg_left hpj (R.ofNat_le (Nat.zero_le _)))
    have h2' := R.le_trans (R.mul_le_mul_of_nonneg_left hpow_le (R.mul_nonneg (R.ofNat_le (Nat.zero_le _)) (C.norm_nonneg _)))
                           (R.mul_le_mul_of_nonneg_right h1' hLnn)
    rwa [R.mul_assoc (R.ofNat (n + 1)), R.mul_comm (h2Norm p) (R.pow L n), ← R.mul_assoc] at h2'
  have hsum : ∀ k, k ≤ n → finSumR (fun j => C.norm (C.ofNat (j + 1) * p (j + 1) * C.pow z j)) k ≤
      R.ofNat k * (R.ofNat (n + 1) * R.pow L n * h2Norm p) := by
    intro k hk; induction k with
    | zero =>
      rw [finSumR]; change 0 ≤ (0 : R) * _; rw [R.zero_mul]; exact R.le_refl 0
    | succ m ih =>
      rw [finSumR, R.ofNat_add, R.right_distrib]
      change finSumR _ m + _ ≤ _ + (1 : R) * _
      rw [R.one_mul]
      exact R.add_le_add (ih (by omega)) (hterm m (by omega))
  have hfin := R.le_trans h1 (hsum n (Nat.le_refl n))
  have hn_le : R.ofNat n ≤ R.ofNat (n + 1) := R.ofNat_le (Nat.le_succ n)
  have hnn : 0 ≤ R.ofNat (n + 1) * R.pow L n * h2Norm p :=
    R.mul_nonneg (R.mul_nonneg (R.ofNat_le (Nat.zero_le _)) (R.pow_nonneg (R.le_trans R.zero_lt_one.1 hL1) n)) (R.sqrt_nonneg _)
  have h2 := R.le_trans hfin (R.mul_le_mul_of_nonneg_right hn_le hnn)
  rwa [← R.mul_assoc, ← R.mul_assoc] at h2

/-! ### Taylor Expansion Bound for Polynomials -/

private theorem c_ofNat_add (m n : Nat) : C.ofNat (m + n) = C.ofNat m + C.ofNat n :=
  C.ext (R.ofNat_add m n) (R.add_zero 0).symm

private theorem pow_taylor_bound (k : Nat) (w : C) :
    ∃ M : R, 0 ≤ M ∧ ∀ ζ : C, C.norm ζ ≤ 1 →
      C.norm (C.pow (w + ζ) k - (C.pow w k + C.ofNat k * C.pow w (k - 1) * ζ)) ≤ M * (C.norm ζ * C.norm ζ) ∧
      (0 < k → C.norm (C.ofNat k * C.pow (w + ζ) (k - 1) - C.ofNat k * C.pow w (k - 1)) ≤ M * C.norm ζ) := by
  induction k with
  | zero =>
    refine ⟨0, R.le_refl 0, fun ζ _ => ⟨?_, fun h => by omega⟩⟩
    rw [C.pow, C.pow]; change C.norm (1 - (1 + (0 : C) * 1 * ζ)) ≤ 0 * _
    rw [C.zero_mul, C.zero_mul, C.add_zero, C.sub_self, C.norm_eq_zero.mpr rfl, R.zero_mul]
    exact R.le_refl 0
  | succ m ih =>
    obtain ⟨M, hM0, hM⟩ := ih
    -- Let B = (|w| + 1)^m + 1; then |(w+ζ)^m| ≤ B for |ζ| ≤ 1
    let W := C.norm w + 1
    have hW1 : 1 ≤ W := by have := R.add_le_add_right (C.norm_nonneg w) 1; rwa [R.zero_add] at this
    have hpow_le : ∀ (r : Nat) (ζ : C), C.norm ζ ≤ 1 → C.norm (C.pow (w + ζ) r) ≤ R.pow W r := by
      intro r ζ hζ; rw [C.norm_pow]
      have h1 : C.norm (w + ζ) ≤ W := R.le_trans (C.norm_add w ζ) (R.add_le_add_left hζ (C.norm w))
      induction r with
      | zero => exact R.le_refl 1
      | succ t iht =>
        rw [R.pow, R.pow]
        exact R.le_trans (R.mul_le_mul_of_nonneg_right iht (C.norm_nonneg _))
          (R.mul_le_mul_of_nonneg_left h1 (R.pow_nonneg (R.le_trans R.zero_lt_one.1 hW1) t))
    -- Wait: (w+ζ)^(m+1) - (w^(m+1) + (m+1) w^m ζ)
    -- = ((w+ζ)^m - w^m - m w^{m-1} ζ) * (w + ζ) + (m w^{m-1} ζ) * ζ + ... wait even simpler:
    -- (w+ζ)^(m+1) - (w^(m+1) + (m+1) w^m ζ)
    -- = ((w+ζ)^m - (w^m + m w^{m-1} ζ)) * w + ((w+ζ)^m - w^m) * ζ
    -- And |(w+ζ)^m - w^m| ≤ (M + m |w|^{m-1}) |ζ|!
    let A1 : R := M + R.ofNat m * R.pow W m
    let M' : R := M * C.norm w + A1 + R.ofNat (m + 1) * A1
    have hA1 : 0 ≤ A1 := R.add_le_add hM0 (R.mul_nonneg (R.ofNat_le (Nat.zero_le _)) (R.pow_nonneg (R.le_trans R.zero_lt_one.1 hW1) m))
    have hM' : 0 ≤ M' := R.add_le_add (R.add_le_add (R.mul_nonneg hM0 (C.norm_nonneg w)) hA1)
      (R.mul_nonneg (R.ofNat_le (Nat.zero_le _)) hA1)
    refine ⟨M', hM', fun ζ hζ => ?_⟩
    have hih := (hM ζ hζ).1
    -- First bound |(w+ζ)^m - w^m| ≤ A1 * |ζ|
    have hdiff_m : C.norm (C.pow (w + ζ) m - C.pow w m) ≤ A1 * C.norm ζ := by
      have e : C.pow (w + ζ) m - C.pow w m =
               (C.pow (w + ζ) m - (C.pow w m + C.ofNat m * C.pow w (m - 1) * ζ)) +
               C.ofNat m * C.pow w (m - 1) * ζ := by
        rw [C.sub_eq_add_neg, C.sub_eq_add_neg, C.neg_add, C.add_assoc (C.pow (w + ζ) m),
            C.add_assoc (-(C.pow w m)), C.add_comm (-(C.ofNat m * C.pow w (m - 1) * ζ)),
            C.add_neg_cancel, C.add_zero]
      rw [e]
      have h1 := C.norm_add (C.pow (w + ζ) m - (C.pow w m + C.ofNat m * C.pow w (m - 1) * ζ))
                            (C.ofNat m * C.pow w (m - 1) * ζ)
      have h2 : M * (C.norm ζ * C.norm ζ) ≤ M * C.norm ζ := by
        rw [← R.mul_assoc]
        have := R.mul_le_mul_of_nonneg_left hζ (R.mul_nonneg hM0 (C.norm_nonneg ζ))
        rwa [R.mul_one] at this
      have h3 : C.norm (C.ofNat m * C.pow w (m - 1) * ζ) ≤ R.ofNat m * R.pow W m * C.norm ζ := by
        rw [C.norm_mul, C.norm_mul, C.norm_pow]
        have hcm : C.norm (C.ofNat m) = R.ofNat m := by
          change C.norm (C.ofR (R.ofNat m)) = _; rw [C.norm_ofR, R.abs_of_nonneg (R.ofNat_le (Nat.zero_le _))]
        rw [hcm]
        have hwm : R.pow (C.norm w) (m - 1) ≤ R.pow W m := by
          have h1' : R.pow (C.norm w) (m - 1) ≤ R.pow W (m - 1) := by
            have hwW : C.norm w ≤ W := by have := R.add_le_add_left R.zero_lt_one.1 (C.norm w); rwa [R.add_zero] at this
            clear h1 h2 hih hM e
            induction (m - 1) with
            | zero => exact R.le_refl 1
            | succ t iht =>
              rw [R.pow, R.pow]
              exact R.le_trans (R.mul_le_mul_of_nonneg_right iht (C.norm_nonneg w))
                (R.mul_le_mul_of_nonneg_left hwW (R.pow_nonneg (R.le_trans R.zero_lt_one.1 hW1) t))
          exact R.le_trans h1' (R.pow_mono_exp hW1 (by omega))
        exact R.mul_le_mul_of_nonneg_right (R.mul_le_mul_of_nonneg_left hwm (R.ofNat_le (Nat.zero_le _))) (C.norm_nonneg ζ)
      rw [R.right_distrib]
      exact R.le_trans h1 (R.add_le_add (R.le_trans hih h2) h3)
    constructor
    · -- |(w+ζ)^(m+1) - (w^(m+1) + (m+1) w^m ζ)| ≤ M' * |ζ|^2
      have hsub_id : C.pow (w + ζ) (m + 1) - (C.pow w (m + 1) + C.ofNat (m + 1) * C.pow w m * ζ) =
          (C.pow (w + ζ) m - (C.pow w m + C.ofNat m * C.pow w (m - 1) * ζ)) * w +
          (C.pow (w + ζ) m - C.pow w m) * ζ := by
        cases m with
        | zero =>
          simp only [C.pow, C.one_mul, C.mul_one]
          change (w + ζ) - (w + (1 : C) * ζ) = (1 - (1 + (0 : C) * 1 * ζ)) * w + (1 - 1) * ζ
          rw [C.one_mul, C.zero_mul, C.zero_mul, C.add_zero, C.sub_self, C.sub_self, C.zero_mul, C.zero_mul, C.add_zero]
        | succ r =>
          have hpow_r : C.pow w (r + 1) = C.pow w r * w := rfl
          have hpow_r2 : C.pow w (r + 2) = C.pow w (r + 1) * w := rfl
          have hof : C.ofNat (r + 2) = C.ofNat (r + 1) + 1 := c_ofNat_add (r + 1) 1
          have hL : C.pow (w + ζ) (r + 2) = C.pow (w + ζ) (r + 1) * w + C.pow (w + ζ) (r + 1) * ζ := by
            rw [C.pow, C.left_distrib]
          rw [hL, hpow_r2, hof, C.right_distrib, C.one_mul, C.right_distrib]
          simp only [Nat.add_sub_cancel, C.sub_eq_add_neg, C.right_distrib, C.neg_add, C.neg_mul]
          have hmw : C.ofNat (r + 1) * C.pow w r * ζ * w = C.ofNat (r + 1) * C.pow w (r + 1) * ζ := by
            rw [hpow_r, C.mul_assoc (C.ofNat (r + 1) * C.pow w r) ζ w, C.mul_comm ζ w,
                ← C.mul_assoc (C.ofNat (r + 1) * C.pow w r), C.mul_assoc (C.ofNat (r + 1))]
          rw [hmw]
          have r4 : ∀ x1 x2 x3 x4 : C, (x1 + x2) + (x3 + x4) = (x1 + x3) + (x2 + x4) := fun x1 x2 x3 x4 => by
            rw [C.add_assoc, ← C.add_assoc x2 x3, C.add_comm x2 x3, C.add_assoc x3 x2, ← C.add_assoc]
          have h5 : ∀ a b c d e : C,
              (a + b) + (c + (d + e)) = (a + (b + d)) + (c + e) := fun a b c d e => by
            have hL' : (a + b) + (c + (d + e)) = ((a + b) + c) + (d + e) := (C.add_assoc (a + b) c (d + e)).symm
            have hR' : (a + (b + d)) + (c + e) = ((a + b) + c) + (d + e) := by
              rw [← C.add_assoc a b d, r4 (a + b) d c e]
            rw [hL', hR']
          rw [r4 (C.pow (w + ζ) (r + 1) * w)]
          exact h5 _ _ _ _ _
      simp only [Nat.add_sub_cancel]
      rw [hsub_id]
      have h1 := C.norm_add ((C.pow (w + ζ) m - (C.pow w m + C.ofNat m * C.pow w (m - 1) * ζ)) * w)
                            ((C.pow (w + ζ) m - C.pow w m) * ζ)
      rw [C.norm_mul, C.norm_mul] at h1
      have h2 := R.mul_le_mul_of_nonneg_right hih (C.norm_nonneg w)
      have h3 := R.mul_le_mul_of_nonneg_right hdiff_m (C.norm_nonneg ζ)
      have h2' : M * (C.norm ζ * C.norm ζ) * C.norm w = M * C.norm w * (C.norm ζ * C.norm ζ) := by
        rw [R.mul_assoc, R.mul_comm (C.norm ζ * C.norm ζ), ← R.mul_assoc]
      rw [h2'] at h2
      rw [R.mul_assoc A1] at h3
      have hsum := R.add_le_add h2 h3
      rw [← R.right_distrib] at hsum
      have hMle : M * C.norm w + A1 ≤ M' := by
        have := R.add_le_add_left (R.mul_nonneg (R.ofNat_le (Nat.zero_le (m + 1))) hA1) (M * C.norm w + A1)
        rwa [R.add_zero] at this
      exact R.le_trans h1 (R.le_trans hsum (R.mul_le_mul_of_nonneg_right hMle (R.mul_nonneg (C.norm_nonneg ζ) (C.norm_nonneg ζ))))
    · intro _
      simp only [Nat.add_sub_cancel]
      have hfactor : C.ofNat (m + 1) * C.pow (w + ζ) m - C.ofNat (m + 1) * C.pow w m =
                     C.ofNat (m + 1) * (C.pow (w + ζ) m - C.pow w m) := by
        rw [C.sub_eq_add_neg, C.sub_eq_add_neg, C.left_distrib, C.mul_neg]
      rw [hfactor, C.norm_mul]
      have hcm : C.norm (C.ofNat (m + 1)) = R.ofNat (m + 1) := by
        change C.norm (C.ofR (R.ofNat (m + 1))) = _; rw [C.norm_ofR, R.abs_of_nonneg (R.ofNat_le (Nat.zero_le _))]
      rw [hcm]
      have h1 := R.mul_le_mul_of_nonneg_left hdiff_m (R.ofNat_le (Nat.zero_le (m + 1)))
      rw [← R.mul_assoc] at h1
      have hMle : R.ofNat (m + 1) * A1 ≤ M' := by
        have h1' := R.add_le_add_right (R.add_le_add (R.mul_nonneg hM0 (C.norm_nonneg w)) hA1) (R.ofNat (m + 1) * A1)
        rwa [R.zero_add, R.zero_add] at h1'
      exact R.le_trans h1 (R.mul_le_mul_of_nonneg_right hMle (C.norm_nonneg ζ))

theorem poly_taylor_bound (n : Nat) (p : Seq) (w : C) :
    ∃ M : R, 1 ≤ M ∧ ∀ ζ : C, C.norm ζ ≤ 1 →
      C.norm (polyEval n p (w + ζ) - (polyEval n p w + polyDerivEval n p w * ζ)) ≤ M * (C.norm ζ * C.norm ζ) ∧
      C.norm (polyDerivEval n p (w + ζ) - polyDerivEval n p w) ≤ M * C.norm ζ := by
  induction n with
  | zero =>
    refine ⟨1, R.le_refl 1, fun ζ _ => ⟨?_, ?_⟩⟩
    · unfold polyEval polyDerivEval; simp only [finSumC, C.zero_add, C.pow, C.mul_one, C.zero_mul, C.add_zero, C.sub_self]
      rw [C.norm_eq_zero.mpr rfl]; exact R.mul_nonneg R.zero_lt_one.1 (R.mul_nonneg (C.norm_nonneg _) (C.norm_nonneg _))
    · unfold polyDerivEval; simp only [finSumC, C.sub_self]
      rw [C.norm_eq_zero.mpr rfl]; exact R.mul_nonneg R.zero_lt_one.1 (C.norm_nonneg _)
  | succ k ih =>
    obtain ⟨M1, hM1, h1⟩ := ih
    obtain ⟨M2, hM2, h2⟩ := pow_taylor_bound (k + 1) w
    let M := M1 + C.norm (p (k + 1)) * M2
    have hM : 1 ≤ M := R.le_trans hM1 (by
      have := R.add_le_add_left (R.mul_nonneg (C.norm_nonneg (p (k + 1))) hM2) M1
      rwa [R.add_zero] at this)
    refine ⟨M, hM, fun ζ hζ => ?_⟩
    have h1' := h1 ζ hζ
    have h2' := h2 ζ hζ
    constructor
    · have he1 : ∀ z, polyEval (k + 1) p z = polyEval k p z + p (k + 1) * C.pow z (k + 1) := fun _ => rfl
      have hd1 : ∀ z, polyDerivEval (k + 1) p z = polyDerivEval k p z + C.ofNat (k + 1) * p (k + 1) * C.pow z k := fun _ => rfl
      have esplit : polyEval (k + 1) p (w + ζ) - (polyEval (k + 1) p w + polyDerivEval (k + 1) p w * ζ) =
          (polyEval k p (w + ζ) - (polyEval k p w + polyDerivEval k p w * ζ)) +
          p (k + 1) * (C.pow (w + ζ) (k + 1) - (C.pow w (k + 1) + C.ofNat (k + 1) * C.pow w k * ζ)) := by
        rw [he1 (w + ζ), he1 w, hd1 w, C.right_distrib]
        simp only [C.sub_eq_add_neg, C.neg_add, C.left_distrib, C.mul_neg]
        have hcomm : p (k + 1) * (C.ofNat (k + 1) * C.pow w k * ζ) =
                     C.ofNat (k + 1) * p (k + 1) * C.pow w k * ζ := by
          rw [← C.mul_assoc (p (k + 1)), ← C.mul_assoc (p (k + 1)), C.mul_comm (p (k + 1)) (C.ofNat (k + 1))]
        rw [hcomm]
        have r4 : ∀ x1 x2 x3 x4 : C, (x1 + x2) + (x3 + x4) = (x1 + x3) + (x2 + x4) := fun x1 x2 x3 x4 => by
          rw [C.add_assoc, ← C.add_assoc x2 x3, C.add_comm x2 x3, C.add_assoc x3 x2, ← C.add_assoc]
        rw [r4 (polyEval k p (w + ζ))]
        have hswap' : ∀ a b c d e f : C,
            (a + (b + c)) + (d + (e + f)) = (a + (b + e)) + (d + (c + f)) := fun a b c d e f => by
          have h1 : (a + (b + c)) + (d + (e + f)) = ((a + b) + (d + f)) + (c + e) := by
            rw [← C.add_assoc a b c, C.add_comm e f, ← C.add_assoc d f e, r4 (a + b) c (d + f) e]
          have h2 : (a + (b + e)) + (d + (c + f)) = ((a + b) + (d + f)) + (e + c) := by
            rw [← C.add_assoc a b e, C.add_comm c f, ← C.add_assoc d f c, r4 (a + b) e (d + f) c]
          rw [h1, h2, C.add_comm c e]
        exact hswap' _ _ _ _ _ _
      rw [esplit]
      have hb1 := C.norm_add (polyEval k p (w + ζ) - (polyEval k p w + polyDerivEval k p w * ζ))
                             (p (k + 1) * (C.pow (w + ζ) (k + 1) - (C.pow w (k + 1) + C.ofNat (k + 1) * C.pow w k * ζ)))
      rw [C.norm_mul] at hb1
      have hb2 := R.add_le_add h1'.1 (R.mul_le_mul_of_nonneg_left h2'.1 (C.norm_nonneg (p (k + 1))))
      rw [← R.mul_assoc (C.norm (p (k + 1))), ← R.right_distrib] at hb2
      simp only [Nat.add_sub_cancel] at hb2
      exact R.le_trans hb1 hb2
    · have esplit : polyDerivEval (k + 1) p (w + ζ) - polyDerivEval (k + 1) p w =
          (polyDerivEval k p (w + ζ) - polyDerivEval k p w) +
          p (k + 1) * (C.ofNat (k + 1) * C.pow (w + ζ) k - C.ofNat (k + 1) * C.pow w k) := by
        unfold polyDerivEval; rw [finSumC, finSumC]
        simp only [C.sub_eq_add_neg, C.neg_add, C.left_distrib, C.mul_neg]
        have hc1 : p (k + 1) * (C.ofNat (k + 1) * C.pow (w + ζ) k) =
                   C.ofNat (k + 1) * p (k + 1) * C.pow (w + ζ) k := by
          rw [← C.mul_assoc, C.mul_comm (p (k + 1)) (C.ofNat (k + 1))]
        have hc2 : p (k + 1) * (C.ofNat (k + 1) * C.pow w k) =
                   C.ofNat (k + 1) * p (k + 1) * C.pow w k := by
          rw [← C.mul_assoc, C.mul_comm (p (k + 1)) (C.ofNat (k + 1))]
        rw [hc1, hc2]
        have r4 : ∀ x1 x2 x3 x4 : C, (x1 + x2) + (x3 + x4) = (x1 + x3) + (x2 + x4) := fun x1 x2 x3 x4 => by
          rw [C.add_assoc, ← C.add_assoc x2 x3, C.add_comm x2 x3, C.add_assoc x3 x2, ← C.add_assoc]
        exact r4 _ _ _ _
      rw [esplit]
      have hb1 := C.norm_add (polyDerivEval k p (w + ζ) - polyDerivEval k p w)
                             (p (k + 1) * (C.ofNat (k + 1) * C.pow (w + ζ) k - C.ofNat (k + 1) * C.pow w k))
      rw [C.norm_mul] at hb1
      have h2d := h2'.2 (Nat.succ_pos k)
      simp only [Nat.add_sub_cancel] at h2d
      have hb2 := R.add_le_add h1'.2 (R.mul_le_mul_of_nonneg_left h2d (C.norm_nonneg (p (k + 1))))
      rw [← R.mul_assoc, ← R.right_distrib] at hb2
      exact R.le_trans hb1 hb2

/-! ### Polynomial Root Bound (Nonzero Polynomial of Degree ≤ n Has at Most n Roots) -/

theorem poly_factor_root (n : Nat) (p : Seq) (a : C) (ha : polyEval n p a = 0) :
    ∃ q : Seq, IsPoly (n - 1) q ∧ ∀ z : C, polyEval n p z = (z - a) * polyEval (n - 1) q z := by
  -- Proof via p(z) - p(a) = ∑_{j=1}^n p_j (z^j - a^j) = (z - a) ∑_{j=1}^n p_j ∑_{i=0}^{j-1} z^i a^{j-1-i}
  cases n with
  | zero =>
    refine ⟨Seq.zero, fun _ _ => rfl, fun z => ?_⟩
    unfold polyEval at ha ⊢
    simp only [finSumC, C.zero_add, C.pow, C.mul_one] at ha ⊢
    rw [ha]; unfold Seq.zero
    change 0 = (z - a) * (finSumC (fun j => 0 * C.pow z j) 0 + 0 * C.pow z 0)
    rw [finSumC, C.zero_mul, C.add_zero, C.mul_zero]
  | succ m =>
    simp only [Nat.add_sub_cancel]
    -- q_i = ∑_{j = i+1}^{m+1} p_j a^{j - 1 - i} = ∑_{r = 0}^{m - i} p_{i + 1 + r} a^r
    let q : Seq := fun i => if i ≤ m then finSumC (fun r => p (i + 1 + r) * C.pow a r) (m - i + 1) else 0
    refine ⟨q, fun k hk => by unfold q; simp only [show ¬(k ≤ m) by omega, ↓reduceIte], fun z => ?_⟩
    have hdiff : polyEval (m + 1) p z = polyEval (m + 1) p z - polyEval (m + 1) p a := by
      rw [ha, C.sub_eq_add_neg, show -(0 : C) = 0 from C.ext R.neg_zero R.neg_zero, C.add_zero]
    rw [hdiff]
    -- Verify (z - a) * ∑_{i=0}^m q_i z^i = ∑_{j=0}^{m+1} p_j (z^j - a^j) by telescoping!
    have hteles : ∀ j : Nat, (z - a) * finSumC (fun i => C.pow z i * C.pow a (j - i)) (j + 1) =
                             C.pow z (j + 1) - C.pow a (j + 1) := by
      intro j; induction j with
      | zero =>
        simp only [finSumC, C.zero_add, Nat.sub_zero, C.pow, C.one_mul, C.mul_one]
      | succ r ih =>
        rw [finSumC, C.left_distrib]
        have hstep : finSumC (fun i => C.pow z i * C.pow a (r + 1 - i)) (r + 1) =
                     finSumC (fun i => C.pow z i * C.pow a (r - i)) (r + 1) * a := by
          rw [← finSumC_mul_right]
          exact finSumC_congr (r + 1) (fun i hi => by
            rw [C.mul_assoc]; congr 1
            have : r + 1 - i = (r - i) + 1 := by omega
            rw [this, C.pow])
        rw [hstep, ← C.mul_assoc, ih]
        have hlast : r + 1 - (r + 1) = 0 := Nat.sub_self _
        rw [hlast, C.pow, C.mul_one, C.sub_eq_add_neg, C.right_distrib, C.neg_mul,
            C.sub_eq_add_neg, C.right_distrib, C.neg_mul]
        have hpz : C.pow z (r + 2) = C.pow z (r + 1) * z := rfl
        have hpa : C.pow a (r + 2) = C.pow a (r + 1) * a := rfl
        rw [hpz, hpa, C.sub_eq_add_neg]
        have hcomm : a * C.pow z (r + 1) = C.pow z (r + 1) * a := C.mul_comm _ _
        have hcommz : z * C.pow z (r + 1) = C.pow z (r + 1) * z := C.mul_comm _ _
        rw [hcomm, hcommz, C.add_assoc (C.pow z (r + 1) * a), C.add_comm (-(C.pow a (r + 1) * a)),
            ← C.add_assoc (C.pow z (r + 1) * a), C.add_comm (C.pow z (r + 1) * z),
            ← C.add_assoc (C.pow z (r + 1) * a), C.add_neg_cancel, C.zero_add, C.add_comm]
    have hRHS : polyEval (m + 1) p z - polyEval (m + 1) p a =
                finSumC (fun j => p (j + 1) * (C.pow z (j + 1) - C.pow a (j + 1))) (m + 1) := by
      unfold polyEval
      have hsplit : ∀ (g : Nat → C) (k : Nat),
          finSumC g (k + 1) = g 0 + finSumC (fun j => g (j + 1)) k := by
        intro g k; induction k with
        | zero => simp only [finSumC, C.zero_add, C.add_zero]
        | succ r ihr => rw [finSumC, ihr, finSumC, C.add_assoc]
      rw [hsplit _ (m + 1), hsplit _ (m + 1), C.pow, C.mul_one, C.pow, C.mul_one]
      have hneg : ∀ (g : Nat → C) (k : Nat), finSumC (fun j => -g j) k = -finSumC g k := by
        intro g k; induction k with
        | zero => exact C.ext R.neg_zero.symm R.neg_zero.symm
        | succ r ihr => rw [finSumC, finSumC, ihr, C.neg_add]
      rw [C.sub_eq_add_neg, C.neg_add, C.add_assoc (p 0), ← C.add_assoc (finSumC _ (m + 1)) (-p 0),
          C.add_comm (finSumC _ (m + 1)) (-p 0), ← C.add_assoc (p 0) (-p 0 + _),
          ← C.add_assoc (p 0) (-p 0), C.add_neg_cancel, C.zero_add, ← hneg, ← finSumC_add]
      exact finSumC_congr (m + 1) (fun j _ => by
        rw [C.sub_eq_add_neg, C.left_distrib, C.mul_neg])
    rw [hRHS]
    -- Now rewrite each term using hteles and swap the double sum!
    have h1 : finSumC (fun j => p (j + 1) * (C.pow z (j + 1) - C.pow a (j + 1))) (m + 1) =
              (z - a) * finSumC (fun j => finSumC (fun i => if i ≤ j then p (j + 1) * C.pow a (j - i) * C.pow z i else 0) (m + 1)) (m + 1) := by
      rw [← finSumC_mul_left]
      refine finSumC_congr (m + 1) (fun j hj => ?_)
      rw [← hteles j, ← C.mul_assoc, C.mul_comm (p (j + 1)) (z - a), C.mul_assoc]
      congr 1
      have hpad : ∀ (g : Nat → C) (a' b' : Nat), a' ≤ b' →
          finSumC (fun i => if i < a' then g i else 0) b' = finSumC g a' := by
        intro g a' b' hab; induction b' with
        | zero => have : a' = 0 := by omega
                  subst this; rfl
        | succ t iht =>
          by_cases hat : a' ≤ t
          · rw [finSumC, iht hat]; simp only [show ¬(t < a') by omega, ↓reduceIte, C.add_zero]
          · have : a' = t + 1 := by omega
            subst this; exact finSumC_congr (t + 1) (fun i hi => by simp only [hi, ↓reduceIte])
      rw [← finSumC_mul_left, ← hpad (fun i => p (j + 1) * (C.pow z i * C.pow a (j - i))) (j + 1) (m + 1) (by omega)]
      exact finSumC_congr (m + 1) (fun i _ => by
        by_cases hij : i ≤ j
        · simp only [show i < j + 1 by omega, hij, ↓reduceIte]
          rw [C.mul_comm (C.pow z i) (C.pow a (j - i)), C.mul_assoc]
        · simp only [show ¬(i < j + 1) by omega, hij, ↓reduceIte])
    rw [h1, finSumC_swap]
    congr 1
    unfold polyEval
    refine finSumC_congr (m + 1) (fun i hi => ?_)
    have him : i ≤ m := by omega
    unfold q; simp only [him, ↓reduceIte]
    rw [← finSumC_mul_right]
    -- Match ∑_{j=0}^m (if i ≤ j then p_{j+1} a^{j-i} z^i else 0) with ∑_{r=0}^{m-i} p_{i+1+r} a^r z^i
    have hshift : ∀ (g : Nat → C) (p' q' : Nat),
        finSumC (fun j => if p' ≤ j then g (j - p') else 0) (p' + q') = finSumC g q' := by
      intro g p' q'; induction q' with
      | zero =>
        have hz : ∀ k, finSumC (fun _ => (0 : C)) k = 0 := by
          intro k; induction k with | zero => rfl | succ r ihr => rw [finSumC, ihr, C.add_zero]
        rw [Nat.add_zero, finSumC]
        rw [finSumC_congr (g := fun _ => (0 : C)) p' (fun k hk => by simp only [show ¬(p' ≤ k) by omega, ↓reduceIte])]
        exact hz p'
      | succ r ihr =>
        rw [← Nat.add_assoc, finSumC, ihr, finSumC]
        simp only [show p' ≤ p' + r by omega, ↓reduceIte, Nat.add_sub_cancel_left]
    have hmi : m + 1 = i + (m - i + 1) := by omega
    rw [hmi]
    have hcongr : finSumC (fun j => if i ≤ j then p (j + 1) * C.pow a (j - i) * C.pow z i else 0) (i + (m - i + 1)) =
                  finSumC (fun j => if i ≤ j then p (i + 1 + (j - i)) * C.pow a (j - i) * C.pow z i else 0) (i + (m - i + 1)) :=
      finSumC_congr _ (fun j _ => by
        by_cases h : i ≤ j
        · simp only [h, ↓reduceIte]; congr 3; omega
        · simp only [h, ↓reduceIte])
    rw [hcongr]
    exact hshift (fun r => p (i + 1 + r) * C.pow a r * C.pow z i) i (m - i + 1)

theorem poly_exists_nonroot_on_interval (n : Nat) (p : Seq) (hp0 : p 0 ≠ 0) (z0 : C) {r : R} (hr : 0 < r) :
    ∃ w : C, C.norm (w - z0) < r ∧ polyEval n p w ≠ 0 := by
  -- Stronger: for any nonzero polynomial of degree ≤ n (meaning ∃ u, polyEval n p u ≠ 0),
  -- among any n + 1 distinct points, at least one is not a root!
  have hmain : ∀ (d : Nat) (q : Seq), (∃ u : C, polyEval d q u ≠ 0) →
      ∀ (pts : Nat → C), (∀ i j, i < d + 1 → j < d + 1 → i ≠ j → pts i ≠ pts j) →
      ∃ i, i < d + 1 ∧ polyEval d q (pts i) ≠ 0 := by
    intro d; induction d with
    | zero =>
      intro q ⟨u, hu⟩ pts _
      refine ⟨0, Nat.zero_lt_one, ?_⟩
      unfold polyEval at hu ⊢
      simp only [finSumC, C.zero_add, C.pow, C.mul_one] at hu ⊢
      exact hu
    | succ m ih =>
      intro q ⟨u, hu⟩ pts hdist
      by_cases h0 : polyEval (m + 1) q (pts 0) ≠ 0
      · exact ⟨0, Nat.succ_pos _, h0⟩
      · have hroot : polyEval (m + 1) q (pts 0) = 0 := Classical.byContradiction h0
        obtain ⟨q', _, hfac⟩ := poly_factor_root (m + 1) q (pts 0) hroot
        simp only [Nat.add_sub_cancel] at hfac
        have hq'ne : ∃ v : C, polyEval m q' v ≠ 0 := ⟨u, fun h0' => by
          have := hfac u; rw [h0', C.mul_zero] at this; exact hu this⟩
        have hdist' : ∀ i j, i < m + 1 → j < m + 1 → i ≠ j → pts (i + 1) ≠ pts (j + 1) :=
          fun i j hi hj hij => hdist (i + 1) (j + 1) (by omega) (by omega) (by omega)
        obtain ⟨i, hi, hne⟩ := ih q' hq'ne (fun k => pts (k + 1)) hdist'
        refine ⟨i + 1, by omega, fun h0' => ?_⟩
        rw [hfac (pts (i + 1))] at h0'
        have hsub_ne : pts (i + 1) - pts 0 ≠ 0 := fun hs => by
          have heq : pts (i + 1) = pts 0 := by
            have := congrArg (· + pts 0) hs
            rwa [C.sub_eq_add_neg, C.add_assoc, C.add_comm (-pts 0), C.add_neg_cancel, C.add_zero, C.zero_add] at this
          exact hdist (i + 1) 0 (by omega) (Nat.succ_pos _) (by omega) heq
        have hmul := congrArg (C.inv (pts (i + 1) - pts 0) * ·) h0'
        rw [← C.mul_assoc, C.mul_comm (C.inv _), C.mul_inv_cancel hsub_ne, C.one_mul, C.mul_zero] at hmul
        exact hne hmul
  have hp_ne : ∃ u : C, polyEval n p u ≠ 0 := ⟨0, by
    unfold polyEval
    have hsplit : ∀ (g : Nat → C) (k : Nat),
        finSumC g (k + 1) = g 0 + finSumC (fun j => g (j + 1)) k := by
      intro g k; induction k with
      | zero => simp only [finSumC, C.zero_add, C.add_zero]
      | succ r ihr => rw [finSumC, ihr, finSumC, C.add_assoc]
    rw [hsplit _ n, C.pow, C.mul_one]
    have hrest : finSumC (fun j => p (j + 1) * C.pow 0 (j + 1)) n = 0 := by
      have hz : ∀ k, finSumC (fun _ => (0 : C)) k = 0 := by
        intro k; induction k with | zero => rfl | succ r ihr => rw [finSumC, ihr, C.add_zero]
      rw [finSumC_congr (g := fun _ => (0 : C)) n (fun j _ => by rw [C.pow, C.mul_zero, C.mul_zero])]
      exact hz n
    rwa [hrest, C.add_zero]⟩
  -- Define n + 1 distinct points z0 + (i / (n + 2)) * r
  let denom : R := R.ofNat (n + 2)
  have hd_pos : 0 < denom := R.ofNat_lt (Nat.succ_pos (n + 1))
  let pts : Nat → C := fun i => z0 + C.ofR (R.ofNat i * R.inv denom * r)
  have hdist : ∀ i j, i < n + 1 → j < n + 1 → i ≠ j → pts i ≠ pts j := fun i j _ _ hij heq => by
    have h1 := congrArg (fun z => (z - z0).re) heq
    have hsimp : ∀ k, (pts k - z0).re = R.ofNat k * R.inv denom * r := fun k => by
      change (z0 + C.ofR (R.ofNat k * R.inv denom * r) - z0).re = _
      rw [C.sub_eq_add_neg, C.add_comm z0, C.add_assoc, C.add_neg_cancel, C.add_zero]; rfl
    rw [hsimp i, hsimp j] at h1
    have h2 := congrArg (· * R.inv r) h1
    rw [R.mul_assoc, R.mul_inv_cancel hr.2.symm, R.mul_one, R.mul_assoc, R.mul_inv_cancel hr.2.symm, R.mul_one] at h2
    have h3 := congrArg (· * denom) h2
    rw [R.mul_assoc, R.mul_comm (R.inv denom) denom, R.mul_inv_cancel hd_pos.2.symm, R.mul_one,
        R.mul_assoc, R.mul_comm (R.inv denom) denom, R.mul_inv_cancel hd_pos.2.symm, R.mul_one] at h3
    rcases Nat.lt_or_gt_of_ne hij with hlt | hgt
    · exact (R.ofNat_lt hlt).2 h3
    · exact (R.ofNat_lt hgt).2 h3.symm
  obtain ⟨i, hi, hne⟩ := hmain n p hp_ne pts hdist
  refine ⟨pts i, ?_, hne⟩
  have hsub : pts i - z0 = C.ofR (R.ofNat i * R.inv denom * r) := by
    unfold pts; rw [C.sub_eq_add_neg, C.add_comm z0, C.add_assoc, C.add_neg_cancel, C.add_zero]
  rw [hsub, C.norm_ofR, R.abs_of_nonneg (R.mul_nonneg (R.mul_nonneg (R.ofNat_le (Nat.zero_le _)) (R.inv_pos hd_pos).1) hr.1)]
  have hlt1 : R.ofNat i * R.inv denom < 1 := by
    have hlt' : R.ofNat i < denom := R.ofNat_lt (by omega)
    have hm := R.mul_lt_mul_of_pos_right hlt' (R.inv_pos hd_pos)
    rwa [R.mul_inv_cancel hd_pos.2.symm] at hm
  have hm := R.mul_lt_mul_of_pos_right hlt1 hr
  rwa [R.one_mul] at hm

/-! ### 2D Extreme Value Theorem on a Closed Square & Simple-Zero Perturbation Lemma -/

structure Square where
  x0 : R
  x1 : R
  y0 : R
  y1 : R

def InSquare (Q : Square) (z : C) : Prop :=
  Q.x0 ≤ z.re ∧ z.re ≤ Q.x1 ∧ Q.y0 ≤ z.im ∧ z.im ≤ Q.y1

private noncomputable def quadStep (F : C → R) (m : R) (Q : Square) : Square :=
  let xm := (Q.x0 + Q.x1) / 2
  let ym := (Q.y0 + Q.y1) / 2
  let q1 : Square := ⟨Q.x0, xm, Q.y0, ym⟩
  let q2 : Square := ⟨xm, Q.x1, Q.y0, ym⟩
  let q3 : Square := ⟨Q.x0, xm, ym, Q.y1⟩
  let q4 : Square := ⟨xm, Q.x1, ym, Q.y1⟩
  haveI := Classical.propDecidable (∀ ε : R, 0 < ε → ∃ z, InSquare q1 z ∧ F z < m + ε)
  haveI := Classical.propDecidable (∀ ε : R, 0 < ε → ∃ z, InSquare q2 z ∧ F z < m + ε)
  haveI := Classical.propDecidable (∀ ε : R, 0 < ε → ∃ z, InSquare q3 z ∧ F z < m + ε)
  if ∀ ε : R, 0 < ε → ∃ z, InSquare q1 z ∧ F z < m + ε then q1
  else if ∀ ε : R, 0 < ε → ∃ z, InSquare q2 z ∧ F z < m + ε then q2
  else if ∀ ε : R, 0 < ε → ∃ z, InSquare q3 z ∧ F z < m + ε then q3
  else q4

private noncomputable def quadSeq (F : C → R) (m : R) (Q0 : Square) : Nat → Square
  | 0 => Q0
  | n + 1 => quadStep F m (quadSeq F m Q0 n)

theorem evt_square (F : C → R) (hF0 : ∀ z, 0 ≤ F z)
    (hcont : ∀ z : C, ∀ ε : R, 0 < ε → ∃ δ : R, 0 < δ ∧ ∀ w : C, C.norm (w - z) < δ → R.abs (F w - F z) < ε)
    (Q0 : Square) (hx : Q0.x0 ≤ Q0.x1) (hy : Q0.y0 ≤ Q0.y1) :
    ∃ zStar : C, InSquare Q0 zStar ∧ ∀ z : C, InSquare Q0 z → F zStar ≤ F z := by
  let S : R → Prop := fun v => ∃ z, InSquare Q0 z ∧ v = F z
  have hne : ∃ v, S v := ⟨F ⟨Q0.x0, Q0.y0⟩, ⟨Q0.x0, Q0.y0⟩, ⟨R.le_refl _, hx, R.le_refl _, hy⟩, rfl⟩
  have hbdd : ∃ L, ∀ v, S v → L ≤ v := ⟨0, fun v ⟨z, _, hv⟩ => hv ▸ hF0 z⟩
  obtain ⟨m, hm_lb, hm_glb⟩ := R.exists_sInf hne hbdd
  have hinf0 : ∀ ε : R, 0 < ε → ∃ z, InSquare Q0 z ∧ F z < m + ε := fun ε hε => by
    apply Classical.byContradiction; intro hno
    have hlb : ∀ v, S v → m + ε ≤ v := fun v ⟨z, hz, hv⟩ => by
      rw [hv]; apply Classical.byContradiction; intro hlt; exact hno ⟨z, hz, R.lt_of_not_le hlt⟩
    have hle := hm_glb (m + ε) hlb
    have hlt : m < m + ε := by have := R.add_lt_add_left hε m; rwa [R.add_zero] at this
    exact R.not_le_of_lt hlt hle
  -- Properties of quadSeq
  have hmid : ∀ a b : R, a ≤ b → a ≤ (a + b) / 2 ∧ (a + b) / 2 ≤ b ∧
      (a + b) / 2 - a = (b - a) / 2 ∧ b - (a + b) / 2 = (b - a) / 2 := fun a b hab => by
    have h1 : a ≤ (a + b) / 2 := by
      have hm := R.mul_le_mul_of_nonneg_right (R.add_le_add_left hab a) (R.inv_pos R.zero_lt_two).1
      rw [R.right_distrib] at hm
      change a / 2 + a / 2 ≤ (a + b) / 2 at hm; rwa [R.half_add_half] at hm
    have h2 : (a + b) / 2 ≤ b := by
      have hm := R.mul_le_mul_of_nonneg_right (R.add_le_add_right hab b) (R.inv_pos R.zero_lt_two).1
      rw [R.right_distrib (b) (b)] at hm
      change (a + b) / 2 ≤ b / 2 + b / 2 at hm; rwa [R.half_add_half] at hm
    have hhalf_eq : ∀ u v : R, u + u = v → u = v / 2 := fun u v huv => by
      have h2' : (2 : R) = 1 + 1 := by
        change R.ofQ 2 = R.ofQ 1 + R.ofQ 1; rw [← R.ofQ_add]
        exact congrArg R.ofQ (Quotient.sound (show QPre.equiv _ _ by unfold QPre.equiv QPre.add; dsimp))
      have h2u : 2 * u = v := by rw [h2', R.right_distrib, R.one_mul]; exact huv
      have hm := congrArg (· * R.inv 2) h2u
      rwa [R.mul_comm 2 u, R.mul_assoc, R.mul_inv_cancel R.zero_lt_two.2.symm, R.mul_one] at hm
    have h3 : (a + b) / 2 - a = (b - a) / 2 := by
      apply hhalf_eq
      have e : ((a + b) / 2 - a) + ((a + b) / 2 - a) = ((a + b) / 2 + (a + b) / 2) - (a + a) := by
        rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.neg_add, R.ring4_add]
      rw [e, R.half_add_half, R.sub_eq_add_neg, R.neg_add, R.add_comm a b, R.add_assoc b a,
          ← R.add_assoc a (-a), R.add_neg_cancel, R.zero_add, ← R.sub_eq_add_neg]
    have h4 : b - (a + b) / 2 = (b - a) / 2 := by
      apply hhalf_eq
      have e : (b - (a + b) / 2) + (b - (a + b) / 2) = (b + b) - ((a + b) / 2 + (a + b) / 2) := by
        rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.neg_add, R.ring4_add]
      rw [e, R.half_add_half, R.sub_eq_add_neg, R.neg_add, R.add_assoc b b,
          R.add_comm (-a) (-b), ← R.add_assoc b (-b), R.add_neg_cancel, R.zero_add, ← R.sub_eq_add_neg]
    exact ⟨h1, h2, h3, h4⟩
  have hinv2_step : ∀ (d : R) (k : Nat), (d * R.inv (R.pow 2 k)) / 2 = d * R.inv (R.pow 2 (k + 1)) := fun d k => by
    change (d * R.inv (R.pow 2 k)) * R.inv 2 = _
    rw [R.mul_assoc]; congr 1
    have hp : R.pow 2 (k + 1) ≠ 0 := (R.pow_pos R.zero_lt_two (k + 1)).2.symm
    have h1 : R.pow 2 (k + 1) * (R.inv (R.pow 2 k) * R.inv 2) = 1 := by
      rw [R.pow, R.mul_assoc, ← R.mul_assoc 2, R.mul_comm 2 (R.inv (R.pow 2 k)),
          R.mul_assoc (R.inv (R.pow 2 k)), R.mul_inv_cancel R.zero_lt_two.2.symm,
          R.mul_one, R.mul_inv_cancel (R.pow_pos R.zero_lt_two k).2.symm]
    have h2 := congrArg (R.inv (R.pow 2 (k + 1)) * ·) h1
    rwa [← R.mul_assoc, R.mul_comm (R.inv _), R.mul_inv_cancel hp, R.one_mul, R.mul_one] at h2
  have hprops : ∀ n,
      (quadSeq F m Q0 n).x0 ≤ (quadSeq F m Q0 n).x1 ∧
      (quadSeq F m Q0 n).y0 ≤ (quadSeq F m Q0 n).y1 ∧
      (quadSeq F m Q0 n).x1 - (quadSeq F m Q0 n).x0 = (Q0.x1 - Q0.x0) * R.inv (R.pow 2 n) ∧
      (quadSeq F m Q0 n).y1 - (quadSeq F m Q0 n).y0 = (Q0.y1 - Q0.y0) * R.inv (R.pow 2 n) ∧
      (∀ ε : R, 0 < ε → ∃ z, InSquare (quadSeq F m Q0 n) z ∧ F z < m + ε) ∧
      (∀ z, InSquare (quadSeq F m Q0 n) z → InSquare Q0 z) := by
    intro n; induction n with
    | zero =>
      have h1 : R.inv (1 : R) = 1 := by have := R.mul_inv_cancel R.zero_lt_one.2.symm; rwa [R.one_mul] at this
      exact ⟨hx, hy, by rw [quadSeq, R.pow, h1, R.mul_one], by rw [quadSeq, R.pow, h1, R.mul_one], hinf0, fun _ h => h⟩
    | succ k ih =>
      obtain ⟨hxk, hyk, hdx, hdy, hinfk, hsubk⟩ := ih
      let Qk := quadSeq F m Q0 k
      let xm := (Qk.x0 + Qk.x1) / 2
      let ym := (Qk.y0 + Qk.y1) / 2
      have hmx := hmid Qk.x0 Qk.x1 hxk
      have hmy := hmid Qk.y0 Qk.y1 hyk
      simp only [quadSeq]
      change (quadStep F m Qk).x0 ≤ (quadStep F m Qk).x1 ∧
             (quadStep F m Qk).y0 ≤ (quadStep F m Qk).y1 ∧
             (quadStep F m Qk).x1 - (quadStep F m Qk).x0 = (Q0.x1 - Q0.x0) * R.inv (R.pow 2 (k + 1)) ∧
             (quadStep F m Qk).y1 - (quadStep F m Qk).y0 = (Q0.y1 - Q0.y0) * R.inv (R.pow 2 (k + 1)) ∧
             (∀ ε : R, 0 < ε → ∃ z, InSquare (quadStep F m Qk) z ∧ F z < m + ε) ∧
             (∀ z, InSquare (quadStep F m Qk) z → InSquare Q0 z)
      unfold quadStep; dsimp only
      split
      · rename_i h1
        exact ⟨hmx.1, hmy.1, by rw [hmx.2.2.1, hdx, hinv2_step], by rw [hmy.2.2.1, hdy, hinv2_step], h1,
               fun z ⟨a, b, c, d⟩ => hsubk z ⟨a, R.le_trans b hmx.2.1, c, R.le_trans d hmy.2.1⟩⟩
      · split
        · rename_i _ h2
          exact ⟨hmx.2.1, hmy.1, by rw [hmx.2.2.2, hdx, hinv2_step], by rw [hmy.2.2.1, hdy, hinv2_step], h2,
                 fun z ⟨a, b, c, d⟩ => hsubk z ⟨R.le_trans hmx.1 a, b, c, R.le_trans d hmy.2.1⟩⟩
        · split
          · rename_i _ _ h3
            exact ⟨hmx.1, hmy.2.1, by rw [hmx.2.2.1, hdx, hinv2_step], by rw [hmy.2.2.2, hdy, hinv2_step], h3,
                   fun z ⟨a, b, c, d⟩ => hsubk z ⟨a, R.le_trans b hmx.2.1, R.le_trans hmy.1 c, d⟩⟩
          · rename_i hn1 hn2 hn3
            have h4 : ∀ ε : R, 0 < ε → ∃ z, InSquare ⟨xm, Qk.x1, ym, Qk.y1⟩ z ∧ F z < m + ε := by
              intro ε hε
              have hex_neg : ∀ (P : R → Prop), (¬ ∀ δ, 0 < δ → P δ) → ∃ δ, 0 < δ ∧ ¬ P δ := fun P hP => by
                apply Classical.byContradiction; intro hno; apply hP; intro δ hδ
                apply Classical.byContradiction; intro hnp; exact hno ⟨δ, hδ, hnp⟩
              obtain ⟨ε1, hε1, hno1⟩ := hex_neg _ hn1
              obtain ⟨ε2, hε2, hno2⟩ := hex_neg _ hn2
              obtain ⟨ε3, hε3, hno3⟩ := hex_neg _ hn3
              let ε' := R.min ε (R.min ε1 (R.min ε2 ε3))
              have hε' : 0 < ε' := R.lt_min hε (R.lt_min hε1 (R.lt_min hε2 hε3))
              obtain ⟨z, hzQk, hFz⟩ := hinfk ε' hε'
              have hFzε : F z < m + ε := R.lt_of_lt_of_le hFz (R.add_le_add_left (R.min_le_left _ _) m)
              have hFz1 : F z < m + ε1 := R.lt_of_lt_of_le hFz (R.add_le_add_left (R.le_trans (R.min_le_right _ _) (R.min_le_left _ _)) m)
              have hFz2 : F z < m + ε2 := R.lt_of_lt_of_le hFz (R.add_le_add_left (R.le_trans (R.min_le_right _ _) (R.le_trans (R.min_le_right _ _) (R.min_le_left _ _))) m)
              have hFz3 : F z < m + ε3 := R.lt_of_lt_of_le hFz (R.add_le_add_left (R.le_trans (R.min_le_right _ _) (R.le_trans (R.min_le_right _ _) (R.min_le_right _ _))) m)
              rcases R.le_total z.re xm with hxz | hxz <;> rcases R.le_total z.im ym with hyz | hyz
              · exfalso; exact hno1 ⟨z, ⟨hzQk.1, hxz, hzQk.2.2.1, hyz⟩, hFz1⟩
              · exfalso; exact hno3 ⟨z, ⟨hzQk.1, hxz, hyz, hzQk.2.2.2⟩, hFz3⟩
              · exfalso; exact hno2 ⟨z, ⟨hxz, hzQk.2.1, hzQk.2.2.1, hyz⟩, hFz2⟩
              · exact ⟨z, ⟨hxz, hzQk.2.1, hyz, hzQk.2.2.2⟩, hFzε⟩
            exact ⟨hmx.2.1, hmy.2.1, by rw [hmx.2.2.2, hdx, hinv2_step], by rw [hmy.2.2.2, hdy, hinv2_step], h4,
                   fun z ⟨a, b, c, d⟩ => hsubk z ⟨R.le_trans hmx.1 a, b, R.le_trans hmy.1 c, d⟩⟩
  -- Monotonicity of endpoints
  have hnest : ∀ n, (quadSeq F m Q0 n).x0 ≤ (quadSeq F m Q0 (n + 1)).x0 ∧
                    (quadSeq F m Q0 (n + 1)).x1 ≤ (quadSeq F m Q0 n).x1 ∧
                    (quadSeq F m Q0 n).y0 ≤ (quadSeq F m Q0 (n + 1)).y0 ∧
                    (quadSeq F m Q0 (n + 1)).y1 ≤ (quadSeq F m Q0 n).y1 := fun n => by
    have hp := hprops n
    have hmx := hmid _ _ hp.1; have hmy := hmid _ _ hp.2.1
    simp only [quadSeq]; unfold quadStep; dsimp only
    split
    · exact ⟨R.le_refl _, hmx.2.1, R.le_refl _, hmy.2.1⟩
    · split
      · exact ⟨hmx.1, R.le_refl _, R.le_refl _, hmy.2.1⟩
      · split
        · exact ⟨R.le_refl _, hmx.2.1, hmy.1, R.le_refl _⟩
        · exact ⟨hmx.1, R.le_refl _, hmy.1, R.le_refl _⟩
  have hmono : ∀ a b, a ≤ b →
      (quadSeq F m Q0 a).x0 ≤ (quadSeq F m Q0 b).x0 ∧ (quadSeq F m Q0 b).x1 ≤ (quadSeq F m Q0 a).x1 ∧
      (quadSeq F m Q0 a).y0 ≤ (quadSeq F m Q0 b).y0 ∧ (quadSeq F m Q0 b).y1 ≤ (quadSeq F m Q0 a).y1 := by
    intro a b hab; induction hab with
    | refl => exact ⟨R.le_refl _, R.le_refl _, R.le_refl _, R.le_refl _⟩
    | step _ ih =>
      rename_i k _
      have hs := hnest k
      exact ⟨R.le_trans ih.1 hs.1, R.le_trans hs.2.1 ih.2.1,
             R.le_trans ih.2.2.1 hs.2.2.1, R.le_trans hs.2.2.2 ih.2.2.2⟩
  -- Take x* = sSup { x0 n }, y* = sSup { y0 n }
  obtain ⟨xStar, hx_ub, hx_lub⟩ := R.exists_sSup (S := fun v => ∃ n, v = (quadSeq F m Q0 n).x0)
    ⟨Q0.x0, 0, rfl⟩ ⟨Q0.x1, fun v ⟨n, hn⟩ => hn ▸ R.le_trans (hprops n).1 (hmono 0 n (Nat.zero_le n)).2.1⟩
  obtain ⟨yStar, hy_ub, hy_lub⟩ := R.exists_sSup (S := fun v => ∃ n, v = (quadSeq F m Q0 n).y0)
    ⟨Q0.y0, 0, rfl⟩ ⟨Q0.y1, fun v ⟨n, hn⟩ => hn ▸ R.le_trans (hprops n).2.1 (hmono 0 n (Nat.zero_le n)).2.2.2⟩
  let zStar : C := ⟨xStar, yStar⟩
  have hz_in : ∀ n, InSquare (quadSeq F m Q0 n) zStar := fun n => by
    refine ⟨hx_ub _ ⟨n, rfl⟩, hx_lub _ (fun v ⟨k, hk⟩ => ?_), hy_ub _ ⟨n, rfl⟩, hy_lub _ (fun v ⟨k, hk⟩ => ?_)⟩
    · rw [hk]; rcases Nat.le_total k n with hkn | hnk
      · exact R.le_trans (hmono k n hkn).1 (hprops n).1
      · exact R.le_trans (hprops k).1 (hmono n k hnk).2.1
    · rw [hk]; rcases Nat.le_total k n with hkn | hnk
      · exact R.le_trans (hmono k n hkn).2.2.1 (hprops n).2.1
      · exact R.le_trans (hprops k).2.1 (hmono n k hnk).2.2.2
  refine ⟨zStar, hz_in 0, fun z hz => ?_⟩
  -- Show F zStar ≤ m (hence F zStar ≤ F z)
  have hFz_le_m : F zStar ≤ m := by
    apply Classical.byContradiction; intro hnot
    have hlt : m < F zStar := R.lt_of_not_le hnot
    have hdiff : 0 < F zStar - m := by
      rw [R.lt_iff_le_not_le]; refine ⟨R.sub_nonneg.mpr hlt.1, fun hle => ?_⟩
      have := R.add_le_add_right hle m
      rw [R.zero_add, R.sub_eq_add_neg, R.add_assoc, R.add_comm (-m), R.add_neg_cancel, R.add_zero] at this
      exact R.not_le_of_lt hlt this
    let ε := (F zStar - m) / 2
    have hε : 0 < ε := R.half_pos hdiff
    obtain ⟨δ, hδ, hball⟩ := hcont zStar ε hε
    -- Pick n so that (x1 - x0 + y1 - y0) / 2^n < δ
    let diam0 : R := (Q0.x1 - Q0.x0) + (Q0.y1 - Q0.y0) + 1
    have hdiam0 : 0 < diam0 := R.lt_of_le_of_lt (R.add_le_add (R.sub_nonneg.mpr hx) (R.sub_nonneg.mpr hy)) (by
      have := R.add_lt_add_left R.zero_lt_one ((Q0.x1 - Q0.x0) + (Q0.y1 - Q0.y0)); rwa [R.add_zero] at this)
    have h1lt2 : (1 : R) < 2 := R.ofQ_lt.mpr (by
      rw [Q.lt_iff_le_not_le]
      exact ⟨by change QPre.le ⟨1, 1, _⟩ ⟨2, 1, _⟩; unfold QPre.le; dsimp; omega,
             fun hle => by change QPre.le ⟨2, 1, _⟩ ⟨1, 1, _⟩ at hle; unfold QPre.le at hle; dsimp at hle; omega⟩)
    obtain ⟨n, hn⟩ := R.exists_pow_gt h1lt2 (diam0 * R.inv δ)
    have h2n_pos : 0 < R.pow 2 n := R.pow_pos R.zero_lt_two n
    have hdiam_lt : diam0 * R.inv (R.pow 2 n) < δ := by
      have hm := R.mul_lt_mul_of_pos_right hn (R.mul_pos hδ (R.inv_pos h2n_pos))
      have eL : diam0 * R.inv δ * (δ * R.inv (R.pow 2 n)) = diam0 * R.inv (R.pow 2 n) := by
        rw [R.mul_assoc, ← R.mul_assoc (R.inv δ), R.mul_comm (R.inv δ) δ, R.mul_inv_cancel hδ.2.symm, R.one_mul]
      have eR : R.pow 2 n * (δ * R.inv (R.pow 2 n)) = δ := by
        rw [R.mul_comm δ, ← R.mul_assoc, R.mul_inv_cancel h2n_pos.2.symm, R.one_mul]
      rwa [eL, eR] at hm
    obtain ⟨w, hw_in, hFw⟩ := (hprops n).2.2.2.2.1 ε hε
    -- Distance |w - zStar| ≤ |w.re - zStar.re| + |w.im - zStar.im| ≤ dx_n + dy_n < δ
    have hdist : C.norm (w - zStar) < δ := by
      have htri : C.norm (w - zStar) ≤ R.abs (w.re - zStar.re) + R.abs (w.im - zStar.im) := by
        have hdecomp : w - zStar = C.ofR (w.re - zStar.re) + ⟨0, w.im - zStar.im⟩ :=
          C.ext (R.add_zero _).symm (R.zero_add _).symm
        rw [hdecomp]
        have h1 := C.norm_add (C.ofR (w.re - zStar.re)) ⟨0, w.im - zStar.im⟩
        have h2 : C.norm ⟨0, w.im - zStar.im⟩ = R.abs (w.im - zStar.im) := by
          unfold C.norm C.normSq; dsimp only; rw [R.zero_mul, R.zero_add]
          have hsq : R.abs (w.im - zStar.im) * R.abs (w.im - zStar.im) = (w.im - zStar.im) * (w.im - zStar.im) := by
            rw [← R.abs_mul, R.abs_of_nonneg (R.sq_nonneg _)]
          rw [← hsq, R.sqrt_sq (R.abs_nonneg _)]
        rwa [C.norm_ofR, h2] at h1
      have hzin := hz_in n
      have hre : R.abs (w.re - zStar.re) ≤ (quadSeq F m Q0 n).x1 - (quadSeq F m Q0 n).x0 := by
        rw [R.abs_le]; constructor
        · have h1 := R.add_le_add hw_in.1 (R.neg_le_neg hzin.2.1)
          have e : -((quadSeq F m Q0 n).x1 - (quadSeq F m Q0 n).x0) = (quadSeq F m Q0 n).x0 + -(quadSeq F m Q0 n).x1 := by
            rw [R.sub_eq_add_neg, R.neg_add, R.neg_neg, R.add_comm]
          rwa [e]
        · exact R.add_le_add hw_in.2.1 (R.neg_le_neg hzin.1)
      have him : R.abs (w.im - zStar.im) ≤ (quadSeq F m Q0 n).y1 - (quadSeq F m Q0 n).y0 := by
        rw [R.abs_le]; constructor
        · have h1 := R.add_le_add hw_in.2.2.1 (R.neg_le_neg hzin.2.2.2)
          have e : -((quadSeq F m Q0 n).y1 - (quadSeq F m Q0 n).y0) = (quadSeq F m Q0 n).y0 + -(quadSeq F m Q0 n).y1 := by
            rw [R.sub_eq_add_neg, R.neg_add, R.neg_neg, R.add_comm]
          rwa [e]
        · exact R.add_le_add hw_in.2.2.2 (R.neg_le_neg hzin.2.2.1)
      have hsum := R.le_trans htri (R.add_le_add hre him)
      rw [(hprops n).2.2.1, (hprops n).2.2.2.1, ← R.right_distrib] at hsum
      have hle_diam : ((Q0.x1 - Q0.x0) + (Q0.y1 - Q0.y0)) * R.inv (R.pow 2 n) ≤ diam0 * R.inv (R.pow 2 n) :=
        R.mul_le_mul_of_nonneg_right (by have := R.add_le_add_left R.zero_lt_one.1 ((Q0.x1 - Q0.x0) + (Q0.y1 - Q0.y0)); rwa [R.add_zero] at this) (R.inv_pos h2n_pos).1
      exact R.lt_of_le_of_lt (R.le_trans hsum hle_diam) hdiam_lt
    have hclose := hball w hdist
    have hFz_lt : F zStar - F w < ε := by
      rw [R.abs_sub_comm] at hclose; exact R.lt_of_le_of_lt (R.le_abs_self _) hclose
    have hsum_lt : F zStar < m + (ε + ε) := by
      have h1 := R.add_lt_add_right hFz_lt (F w)
      rw [R.sub_eq_add_neg, R.add_assoc, R.add_comm (-F w), R.add_neg_cancel, R.add_zero] at h1
      have h2 := R.lt_trans h1 (R.add_lt_add_left hFw ε)
      rwa [R.add_comm ε (m + ε), R.add_assoc] at h2
    rw [R.half_add_half] at hsum_lt
    have eR : m + (F zStar - m) = F zStar := by
      rw [R.sub_eq_add_neg, R.add_comm (F zStar), ← R.add_assoc, R.add_neg_cancel, R.zero_add]
    rw [eR] at hsum_lt
    exact hsum_lt.2 rfl
  exact R.le_trans hFz_le_m (hm_lb (F z) ⟨z, hz, rfl⟩)

theorem simple_zero_perturbation (n : Nat) (q : Seq) (w : C) {δ μ : R} (hδ : 0 < δ)
    (hcenter : C.norm (polyEval n q w) < μ)
    (hbdry : ∀ z : C, InSquare ⟨w.re - δ, w.re + δ, w.im - δ, w.im + δ⟩ z →
      (z.re = w.re - δ ∨ z.re = w.re + δ ∨ z.im = w.im - δ ∨ z.im = w.im + δ) →
      μ ≤ C.norm (polyEval n q z))
    (hderiv : ∀ z : C, InSquare ⟨w.re - δ, w.re + δ, w.im - δ, w.im + δ⟩ z →
      polyDerivEval n q z ≠ 0) :
    ∃ zStar : C, InSquare ⟨w.re - δ, w.re + δ, w.im - δ, w.im + δ⟩ zStar ∧ polyEval n q zStar = 0 := by
  let sq : Square := ⟨w.re - δ, w.re + δ, w.im - δ, w.im + δ⟩
  have hx : sq.x0 ≤ sq.x1 := by
    change w.re - δ ≤ w.re + δ
    have h1 : -δ ≤ δ := R.le_trans (by have := R.neg_le_neg hδ.1; rwa [R.neg_zero] at this) hδ.1
    exact R.add_le_add_left h1 w.re
  have hy : sq.y0 ≤ sq.y1 := by
    change w.im - δ ≤ w.im + δ
    have h1 : -δ ≤ δ := R.le_trans (by have := R.neg_le_neg hδ.1; rwa [R.neg_zero] at this) hδ.1
    exact R.add_le_add_left h1 w.im
  -- Continuity of z ↦ C.norm (polyEval n q z) via poly_taylor_bound
  have hcont : ∀ z : C, ∀ ε : R, 0 < ε → ∃ r : R, 0 < r ∧ ∀ u : C, C.norm (u - z) < r →
      R.abs (C.norm (polyEval n q u) - C.norm (polyEval n q z)) < ε := fun z ε hε => by
    obtain ⟨M, hM1, hM⟩ := poly_taylor_bound n q z
    let K := C.norm (polyDerivEval n q z) + M + 1
    have hK : 0 < K := R.lt_of_le_of_lt (R.add_le_add (C.norm_nonneg _) (R.le_trans R.zero_lt_one.1 hM1)) (by
      have := R.add_lt_add_left R.zero_lt_one (C.norm (polyDerivEval n q z) + M); rwa [R.add_zero] at this)
    refine ⟨R.min 1 (ε * R.inv K), R.lt_min R.zero_lt_one (R.mul_pos hε (R.inv_pos hK)), fun u hu => ?_⟩
    let ζ := u - z
    have hζ1 : C.norm ζ ≤ 1 := (R.lt_of_lt_of_le hu (R.min_le_left _ _)).1
    have hζ2 : C.norm ζ < ε * R.inv K := R.lt_of_lt_of_le hu (R.min_le_right _ _)
    have hu_eq : u = z + ζ := by
      unfold ζ; rw [C.sub_eq_add_neg, C.add_comm u, ← C.add_assoc, C.add_neg_cancel, C.zero_add]
    have hdiff_le : C.norm (polyEval n q u - polyEval n q z) ≤ K * C.norm ζ := by
      rw [hu_eq]
      have e : polyEval n q (z + ζ) - polyEval n q z =
               (polyEval n q (z + ζ) - (polyEval n q z + polyDerivEval n q z * ζ)) +
               polyDerivEval n q z * ζ := by
        rw [C.sub_eq_add_neg, C.sub_eq_add_neg, C.neg_add, C.add_assoc (polyEval n q (z + ζ)),
            C.add_assoc (-polyEval n q z), C.add_comm (-(polyDerivEval n q z * ζ)),
            C.add_neg_cancel, C.add_zero]
      rw [e]
      have h1 := C.norm_add (polyEval n q (z + ζ) - (polyEval n q z + polyDerivEval n q z * ζ))
                            (polyDerivEval n q z * ζ)
      rw [C.norm_mul] at h1
      have h2 := (hM ζ hζ1).1
      have h3 : M * (C.norm ζ * C.norm ζ) ≤ M * C.norm ζ := by
        rw [← R.mul_assoc]
        have := R.mul_le_mul_of_nonneg_left hζ1 (R.mul_nonneg (R.le_trans R.zero_lt_one.1 hM1) (C.norm_nonneg ζ))
        rwa [R.mul_one] at this
      have hsum := R.le_trans h1 (R.add_le_add (R.le_trans h2 h3) (R.le_refl _))
      rw [R.add_comm (M * C.norm ζ), ← R.right_distrib] at hsum
      have hKle : C.norm (polyDerivEval n q z) + M ≤ K := by
        have := R.add_le_add_left R.zero_lt_one.1 (C.norm (polyDerivEval n q z) + M); rwa [R.add_zero] at this
      exact R.le_trans hsum (R.mul_le_mul_of_nonneg_right hKle (C.norm_nonneg ζ))
    have habs : R.abs (C.norm (polyEval n q u) - C.norm (polyEval n q z)) ≤ C.norm (polyEval n q u - polyEval n q z) := by
      rw [R.abs_le]; constructor
      · have h1 := C.norm_sub_ge (polyEval n q z) (polyEval n q u)
        have h2 : C.norm (polyEval n q z - polyEval n q u) = C.norm (polyEval n q u - polyEval n q z) := by
          rw [← C.norm_neg]; congr 1
          rw [C.sub_eq_add_neg, C.sub_eq_add_neg, C.neg_add, C.neg_neg, C.add_comm]
        rw [h2] at h1
        have h3 := R.neg_le_neg h1
        rwa [R.sub_eq_add_neg, R.neg_add, R.neg_neg, R.add_comm] at h3
      · exact C.norm_sub_ge _ _
    have hlt : K * C.norm ζ < ε := by
      have hm := R.mul_lt_mul_of_pos_left hζ2 hK
      rwa [R.mul_comm ε, ← R.mul_assoc, R.mul_inv_cancel hK.2.symm, R.one_mul] at hm
    exact R.lt_of_le_of_lt (R.le_trans habs hdiff_le) hlt
  obtain ⟨zStar, hz_in, hz_min⟩ := evt_square (fun z => C.norm (polyEval n q z)) (fun z => C.norm_nonneg _) hcont sq hx hy
  refine ⟨zStar, hz_in, ?_⟩
  -- First, zStar is strictly in the interior of sq
  have hw_in : InSquare sq w := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · change w.re - δ ≤ w.re; have := R.add_le_add_left (by have := R.neg_le_neg hδ.1; rwa [R.neg_zero] at this) w.re; rwa [R.add_zero] at this
    · change w.re ≤ w.re + δ; have := R.add_le_add_left hδ.1 w.re; rwa [R.add_zero] at this
    · change w.im - δ ≤ w.im; have := R.add_le_add_left (by have := R.neg_le_neg hδ.1; rwa [R.neg_zero] at this) w.im; rwa [R.add_zero] at this
    · change w.im ≤ w.im + δ; have := R.add_le_add_left hδ.1 w.im; rwa [R.add_zero] at this
  have hmin_lt : C.norm (polyEval n q zStar) < μ := R.lt_of_le_of_lt (hz_min w hw_in) hcenter
  have hint : sq.x0 < zStar.re ∧ zStar.re < sq.x1 ∧ sq.y0 < zStar.im ∧ zStar.im < sq.y1 := by
    refine ⟨⟨hz_in.1, fun h => R.not_le_of_lt hmin_lt (hbdry zStar hz_in (Or.inl h.symm))⟩,
            ⟨hz_in.2.1, fun h => R.not_le_of_lt hmin_lt (hbdry zStar hz_in (Or.inr (Or.inl h)))⟩,
            ⟨hz_in.2.2.1, fun h => R.not_le_of_lt hmin_lt (hbdry zStar hz_in (Or.inr (Or.inr (Or.inl h.symm))))⟩,
            ⟨hz_in.2.2.2, fun h => R.not_le_of_lt hmin_lt (hbdry zStar hz_in (Or.inr (Or.inr (Or.inr h))))⟩⟩
  -- Suppose for contradiction that q(zStar) ≠ 0; apply m=1 D'Alembert step!
  apply Classical.byContradiction; intro hne
  have hq0_pos : 0 < C.norm (polyEval n q zStar) := C.norm_pos hne
  have hqd_ne : polyDerivEval n q zStar ≠ 0 := hderiv zStar hz_in
  have hqd_pos : 0 < C.norm (polyDerivEval n q zStar) := C.norm_pos hqd_ne
  obtain ⟨M, hM1, hM⟩ := poly_taylor_bound n q zStar
  let u : C := -(polyEval n q zStar * C.inv (polyDerivEval n q zStar))
  have hu_pos : 0 < C.norm u := by
    rw [C.norm_neg, C.norm_mul]
    have hinv_pos : 0 < C.norm (C.inv (polyDerivEval n q zStar)) := C.norm_pos (fun h0 => by
      have := C.mul_inv_cancel hqd_ne; rw [h0, C.mul_zero] at this
      exact R.zero_lt_one.2 (congrArg C.re this))
    exact R.mul_pos hq0_pos hinv_pos
  -- Distance from zStar to boundary of sq
  have hgap : ∃ r : R, 0 < r ∧ ∀ ζ : C, C.norm ζ < r → InSquare sq (zStar + ζ) := by
    have h1 : 0 < zStar.re - sq.x0 := by
      rw [R.lt_iff_le_not_le]; refine ⟨R.sub_nonneg.mpr hint.1.1, fun hle => ?_⟩
      have := R.add_le_add_right hle sq.x0
      rw [R.zero_add, R.sub_eq_add_neg, R.add_assoc, R.add_comm (-sq.x0), R.add_neg_cancel, R.add_zero] at this
      exact R.not_le_of_lt hint.1 this
    have h2 : 0 < sq.x1 - zStar.re := by
      rw [R.lt_iff_le_not_le]; refine ⟨R.sub_nonneg.mpr hint.2.1.1, fun hle => ?_⟩
      have := R.add_le_add_right hle zStar.re
      rw [R.zero_add, R.sub_eq_add_neg, R.add_assoc, R.add_comm (-zStar.re), R.add_neg_cancel, R.add_zero] at this
      exact R.not_le_of_lt hint.2.1 this
    have h3 : 0 < zStar.im - sq.y0 := by
      rw [R.lt_iff_le_not_le]; refine ⟨R.sub_nonneg.mpr hint.2.2.1.1, fun hle => ?_⟩
      have := R.add_le_add_right hle sq.y0
      rw [R.zero_add, R.sub_eq_add_neg, R.add_assoc, R.add_comm (-sq.y0), R.add_neg_cancel, R.add_zero] at this
      exact R.not_le_of_lt hint.2.2.1 this
    have h4 : 0 < sq.y1 - zStar.im := by
      rw [R.lt_iff_le_not_le]; refine ⟨R.sub_nonneg.mpr hint.2.2.2.1, fun hle => ?_⟩
      have := R.add_le_add_right hle zStar.im
      rw [R.zero_add, R.sub_eq_add_neg, R.add_assoc, R.add_comm (-zStar.im), R.add_neg_cancel, R.add_zero] at this
      exact R.not_le_of_lt hint.2.2.2 this
    let r := R.min (R.min (zStar.re - sq.x0) (sq.x1 - zStar.re)) (R.min (zStar.im - sq.y0) (sq.y1 - zStar.im))
    refine ⟨r, R.lt_min (R.lt_min h1 h2) (R.lt_min h3 h4), fun ζ hζ => ?_⟩
    have hre_abs : R.abs ζ.re ≤ C.norm ζ := by
      rw [R.abs_le]; exact ⟨by have := C.re_le_norm (-ζ); rw [C.norm_neg] at this; change -ζ.re ≤ C.norm ζ at this; have h' := R.neg_le_neg this; rwa [R.neg_neg] at h', C.re_le_norm ζ⟩
    have him_abs : R.abs ζ.im ≤ C.norm ζ := by
      rw [R.abs_le]; exact ⟨by have := C.im_le_norm (-ζ); rw [C.norm_neg] at this; change -ζ.im ≤ C.norm ζ at this; have h' := R.neg_le_neg this; rwa [R.neg_neg] at h', C.im_le_norm ζ⟩
    have hre_lt := R.lt_of_le_of_lt hre_abs hζ
    have him_lt := R.lt_of_le_of_lt him_abs hζ
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hle := R.le_trans hre_lt.1 (R.le_trans (R.min_le_left _ _) (R.min_le_left _ _))
      have hneg := (R.abs_le.mp hle).1
      have := R.add_le_add_left hneg zStar.re
      rwa [R.sub_eq_add_neg, R.neg_add, R.neg_neg, R.add_comm (-zStar.re), ← R.add_assoc, R.add_comm zStar.re,
           R.add_assoc sq.x0, R.add_neg_cancel, R.add_zero] at this
    · have hle := R.le_trans hre_lt.1 (R.le_trans (R.min_le_left _ _) (R.min_le_right _ _))
      have hpos := (R.abs_le.mp hle).2
      have := R.add_le_add_left hpos zStar.re
      rwa [R.sub_eq_add_neg, R.add_comm sq.x1, ← R.add_assoc, R.add_neg_cancel, R.zero_add] at this
    · have hle := R.le_trans him_lt.1 (R.le_trans (R.min_le_right _ _) (R.min_le_left _ _))
      have hneg := (R.abs_le.mp hle).1
      have := R.add_le_add_left hneg zStar.im
      rwa [R.sub_eq_add_neg, R.neg_add, R.neg_neg, R.add_comm (-zStar.im), ← R.add_assoc, R.add_comm zStar.im,
           R.add_assoc sq.y0, R.add_neg_cancel, R.add_zero] at this
    · have hle := R.le_trans him_lt.1 (R.le_trans (R.min_le_right _ _) (R.min_le_right _ _))
      have hpos := (R.abs_le.mp hle).2
      have := R.add_le_add_left hpos zStar.im
      rwa [R.sub_eq_add_neg, R.add_comm sq.y1, ← R.add_assoc, R.add_neg_cancel, R.zero_add] at this
  obtain ⟨r, hr, hball_sq⟩ := hgap
  -- Choose t > 0 small enough: t < 1/2, t * |u| < min r 1, and t * (M * |u|^2) < |q(zStar)| / 2
  let D := M * (C.norm u * C.norm u) + 1
  have hD : 0 < D := R.lt_of_le_of_lt (R.mul_nonneg (R.le_trans R.zero_lt_one.1 hM1) (R.mul_nonneg (C.norm_nonneg u) (C.norm_nonneg u))) (by
    have := R.add_lt_add_left R.zero_lt_one (M * (C.norm u * C.norm u)); rwa [R.add_zero] at this)
  let t := R.min (1 / 2) (R.min ((R.min r 1 / 2) * R.inv (C.norm u)) ((C.norm (polyEval n q zStar) / 2) * R.inv D))
  have ht_pos : 0 < t := R.lt_min (R.half_pos R.zero_lt_one)
    (R.lt_min (R.mul_pos (R.half_pos (R.lt_min hr R.zero_lt_one)) (R.inv_pos hu_pos))
              (R.mul_pos (R.half_pos hq0_pos) (R.inv_pos hD)))
  have ht_le_half : t ≤ 1 / 2 := R.min_le_left _ _
  have ht_lt1 : t < 1 := R.lt_of_le_of_lt ht_le_half (by
    have := R.add_lt_add_left (R.half_pos R.zero_lt_one) (1 / 2); rwa [R.add_zero, R.half_add_half] at this)
  let ζ : C := C.ofR t * u
  have hζ_norm : C.norm ζ = t * C.norm u := by
    unfold ζ; rw [C.norm_mul, C.norm_ofR, R.abs_of_nonneg ht_pos.1]
  have hζ_lt : C.norm ζ < R.min r 1 := by
    rw [hζ_norm]
    have ht2 : t ≤ (R.min r 1 / 2) * R.inv (C.norm u) := R.le_trans (R.min_le_right _ _) (R.min_le_left _ _)
    have hm := R.mul_le_mul_of_nonneg_right ht2 hu_pos.1
    rw [R.mul_assoc, R.mul_comm (R.inv (C.norm u)), R.mul_inv_cancel hu_pos.2.symm, R.mul_one] at hm
    have hlt2 : R.min r 1 / 2 < R.min r 1 := by
      have := R.add_lt_add_left (R.half_pos (R.lt_min hr R.zero_lt_one)) (R.min r 1 / 2)
      rwa [R.add_zero, R.half_add_half] at this
    exact R.lt_of_le_of_lt hm hlt2
  have hζ_in : InSquare sq (zStar + ζ) := hball_sq ζ (R.lt_of_lt_of_le hζ_lt (R.min_le_left _ _))
  have hζ_le1 : C.norm ζ ≤ 1 := (R.lt_of_lt_of_le hζ_lt (R.min_le_right _ _)).1
  -- Compute q(zStar) + q'(zStar) * ζ = (1 - t) * q(zStar)
  have hlin : polyEval n q zStar + polyDerivEval n q zStar * ζ = C.ofR (1 - t) * polyEval n q zStar := by
    have hprod : polyDerivEval n q zStar * ζ = -(C.ofR t * polyEval n q zStar) := by
      unfold ζ u
      rw [C.mul_neg, C.mul_neg, C.mul_comm (C.ofR t), ← C.mul_assoc, C.mul_comm (polyDerivEval n q zStar),
          C.mul_assoc (polyEval n q zStar) (C.inv _) (polyDerivEval n q zStar),
          C.mul_comm (C.inv _) (polyDerivEval n q zStar), C.mul_inv_cancel hqd_ne, C.mul_one, C.mul_comm]
    rw [hprod]
    have hof : C.ofR (1 - t) = 1 - C.ofR t := C.ext rfl (by change 0 = 0 + -0; rw [R.neg_zero, R.add_zero])
    rw [hof, C.sub_eq_add_neg, C.right_distrib, C.one_mul, C.neg_mul]
  have hrem := (hM ζ hζ_le1).1
  rw [hlin] at hrem
  have hq_next : C.norm (polyEval n q (zStar + ζ)) ≤ (1 - t) * C.norm (polyEval n q zStar) + M * (C.norm ζ * C.norm ζ) := by
    have e : polyEval n q (zStar + ζ) =
             (polyEval n q (zStar + ζ) - C.ofR (1 - t) * polyEval n q zStar) +
             C.ofR (1 - t) * polyEval n q zStar := by
      rw [C.sub_eq_add_neg, C.add_assoc, C.add_comm (-_), C.add_neg_cancel, C.add_zero]
    rw [e]
    have h1 := C.norm_add (polyEval n q (zStar + ζ) - C.ofR (1 - t) * polyEval n q zStar)
                          (C.ofR (1 - t) * polyEval n q zStar)
    rw [C.norm_mul, C.norm_ofR, R.abs_of_nonneg (R.sub_nonneg.mpr ht_lt1.1)] at h1
    rw [R.add_comm]
    exact R.le_trans h1 (R.add_le_add_right hrem _)
  -- Show M * |ζ|^2 < t * |q(zStar)|
  have hrem_lt : M * (C.norm ζ * C.norm ζ) < t * C.norm (polyEval n q zStar) := by
    rw [hζ_norm]
    have e : M * (t * C.norm u * (t * C.norm u)) = t * (t * (M * (C.norm u * C.norm u))) := by
      have h1 : t * C.norm u * (t * C.norm u) = (t * t) * (C.norm u * C.norm u) := by
        rw [R.mul_assoc, ← R.mul_assoc (C.norm u) t, R.mul_comm (C.norm u) t, R.mul_assoc t (C.norm u), ← R.mul_assoc]
      rw [h1, R.mul_comm M (t * t * (C.norm u * C.norm u)), R.mul_assoc, R.mul_assoc, R.mul_comm (C.norm u * C.norm u) M]
    rw [e]
    apply R.mul_lt_mul_of_pos_left _ ht_pos
    have ht3 : t ≤ (C.norm (polyEval n q zStar) / 2) * R.inv D := R.le_trans (R.min_le_right _ _) (R.min_le_right _ _)
    have hle1 : t * (M * (C.norm u * C.norm u)) ≤ t * D :=
      R.mul_le_mul_of_nonneg_left (by have := R.add_le_add_left R.zero_lt_one.1 (M * (C.norm u * C.norm u)); rwa [R.add_zero] at this) ht_pos.1
    have hle2 : t * D ≤ C.norm (polyEval n q zStar) / 2 := by
      have hm := R.mul_le_mul_of_nonneg_right ht3 hD.1
      rwa [R.mul_assoc, R.mul_comm (R.inv D) D, R.mul_inv_cancel hD.2.symm, R.mul_one] at hm
    have hlt3 : C.norm (polyEval n q zStar) / 2 < C.norm (polyEval n q zStar) := by
      have := R.add_lt_add_left (R.half_pos hq0_pos) (C.norm (polyEval n q zStar) / 2)
      rwa [R.add_zero, R.half_add_half] at this
    exact R.lt_of_le_of_lt (R.le_trans hle1 hle2) hlt3
  have hstrict : C.norm (polyEval n q (zStar + ζ)) < C.norm (polyEval n q zStar) := by
    have h1 := R.lt_of_le_of_lt hq_next (R.add_lt_add_left hrem_lt _)
    have eR : (1 - t) * C.norm (polyEval n q zStar) + t * C.norm (polyEval n q zStar) = C.norm (polyEval n q zStar) := by
      rw [← R.right_distrib, R.sub_eq_add_neg, R.add_assoc, R.add_comm (-t) t, R.add_neg_cancel, R.add_zero, R.one_mul]
    rwa [eR] at h1
  exact R.not_le_of_lt hstrict (hz_min (zStar + ζ) hζ_in)

/-! ## Section 6: `H^2` Inner Product, OPA Existence & Uniqueness, and Minimal-Zero Theorem -/

def C.I : C := ⟨0, 1⟩

theorem C.I_mul_I : C.I * C.I = -1 :=
  C.ext (by change 0 * 0 - 1 * 1 = -1; rw [R.zero_mul, R.one_mul, R.sub_eq_add_neg, R.zero_add])
        (by change 0 * 1 + 1 * 0 = -0; rw [R.zero_mul, R.mul_zero, R.add_zero, R.neg_zero])

theorem C.norm_I : C.norm C.I = 1 := by
  unfold C.norm C.normSq C.I; dsimp only
  rw [R.zero_mul, R.zero_add, R.sqrt_sq R.zero_lt_one.1]

theorem InH2.smul (c : C) {u : Seq} (hu : InH2 u) :
    InH2 (Seq.smul c u) ∧ h2NormSq (Seq.smul c u) = C.normSq c * h2NormSq u := by
  have heq : (fun k => C.normSq (Seq.smul c u k)) = (fun k => C.normSq c * C.normSq (u k)) := by
    funext k; exact C.normSq_mul c (u k)
  refine ⟨by unfold InH2; rw [heq]; exact summable_mul_left (C.normSq_nonneg c) hu, ?_⟩
  unfold h2NormSq; rw [heq]; exact tsum_mul_left (C.normSq_nonneg c) hu

theorem InH2.zero : InH2 Seq.zero :=
  ⟨fun _ => C.normSq_nonneg _, 0, fun N => by
    induction N with
    | zero => exact R.le_refl 0
    | succ m ih => rw [finSumR]; unfold Seq.zero; rw [C.normSq_eq_zero.mpr rfl, R.add_zero]; exact ih⟩

theorem h2Norm_mul_self {u : Seq} (hu : InH2 u) : h2Norm u * h2Norm u = h2NormSq u :=
  R.sqrt_mul_self (tsum_nonneg hu)

theorem InH2.shift {u : Seq} (hu : InH2 u) :
    InH2 (Seq.shift u) ∧ h2NormSq (Seq.shift u) = h2NormSq u := by
  have hfin : ∀ N, finSumR (fun k => C.normSq (Seq.shift u k)) (N + 1) = finSumR (fun k => C.normSq (u k)) N := by
    intro N; induction N with
    | zero =>
      rw [finSumR, finSumR, finSumR, R.zero_add]; unfold Seq.shift; exact C.normSq_eq_zero.mpr rfl
    | succ m ih =>
      rw [finSumR, ih, finSumR]; rfl
  have hin : InH2 (Seq.shift u) := ⟨fun k => C.normSq_nonneg _, h2NormSq u, fun N => by
    cases N with
    | zero => rw [finSumR]; exact tsum_nonneg hu
    | succ m => rw [hfin m]; exact finSumR_le_tsum hu m⟩
  refine ⟨hin, R.le_antisymm ?_ ?_⟩
  · apply tsum_le_of_bound hin; intro N
    cases N with
    | zero => rw [finSumR]; exact tsum_nonneg hu
    | succ m => rw [hfin m]; exact finSumR_le_tsum hu m
  · apply tsum_le_of_bound hu; intro N
    rw [← hfin N]; exact finSumR_le_tsum hin (N + 1)

theorem h2NormSq_eq_zero {u : Seq} (hu : InH2 u) : h2NormSq u = 0 ↔ u = Seq.zero := by
  constructor
  · intro h; funext k
    have h1 : C.normSq (u k) ≤ 0 := h ▸ term_le_tsum hu k
    exact C.normSq_eq_zero.mp (R.le_antisymm h1 (C.normSq_nonneg _))
  · intro h; rw [h]; apply R.le_antisymm _ (tsum_nonneg (by rw [← h]; exact hu))
    apply tsum_le_of_bound (by rw [← h]; exact hu)
    intro N; induction N with
    | zero => exact R.le_refl 0
    | succ m ih =>
      rw [finSumR]; unfold Seq.zero; rw [C.normSq_eq_zero.mpr rfl, R.add_zero]; exact ih

theorem h2NormSq_parallelogram {u v : Seq} (hu : InH2 u) (hv : InH2 v) :
    h2NormSq (Seq.add u v) + h2NormSq (Seq.sub u v) =
    (h2NormSq u + h2NormSq u) + (h2NormSq v + h2NormSq v) := by
  have hpt : ∀ k, C.normSq (u k + v k) + C.normSq (u k - v k) =
      (C.normSq (u k) + C.normSq (u k)) + (C.normSq (v k) + C.normSq (v k)) := fun k => by
    unfold C.normSq
    change ((u k).re + (v k).re) * ((u k).re + (v k).re) + ((u k).im + (v k).im) * ((u k).im + (v k).im) +
           (((u k).re - (v k).re) * ((u k).re - (v k).re) + ((u k).im - (v k).im) * ((u k).im - (v k).im)) = _
    have hpara1 : ∀ x y : R, (x + y) * (x + y) + (x - y) * (x - y) = (x * x + x * x) + (y * y + y * y) := fun x y => by
      rw [R.sub_eq_add_neg, R.left_distrib, R.right_distrib, R.right_distrib,
          R.left_distrib, R.right_distrib, R.right_distrib,
          R.neg_mul, R.mul_neg, R.mul_neg, R.neg_mul, R.neg_neg, R.mul_comm y x]
      rw [R.ring4_add (x * x + x * y), R.ring4_add (x * x), R.add_neg_cancel, R.add_zero,
          R.ring4_add (x * y), R.add_neg_cancel, R.zero_add]
    rw [R.ring4_add, hpara1 (u k).re (v k).re, hpara1 (u k).im (v k).im,
        R.ring4_add ((u k).re * (u k).re + (u k).re * (u k).re),
        R.ring4_add ((u k).re * (u k).re), R.ring4_add ((v k).re * (v k).re)]
  have h1 := tsum_add (InH2.add hu hv).1 (InH2.sub hu hv).1
  have h2 := tsum_add (summable_add hu hu) (summable_add hv hv)
  rw [tsum_add hu hu, tsum_add hv hv] at h2
  have heq : (fun k => C.normSq (Seq.add u v k) + C.normSq (Seq.sub u v k)) =
             (fun k => (C.normSq (u k) + C.normSq (u k)) + (C.normSq (v k) + C.normSq (v k))) :=
    funext hpt
  unfold h2NormSq; rw [← h1, heq, h2]

noncomputable def h2Inner (u v : Seq) : C :=
  ⟨(h2NormSq (Seq.add u v) - h2NormSq (Seq.sub u v)) * R.inv 4,
   (h2NormSq (Seq.add u (Seq.smul C.I v)) - h2NormSq (Seq.sub u (Seq.smul C.I v))) * R.inv 4⟩

private theorem r_two_plus_two : (2 : R) + 2 = 4 := by
  change R.ofQ 2 + R.ofQ 2 = R.ofQ 4; rw [← R.ofQ_add]
  exact congrArg R.ofQ (Quotient.sound (show QPre.equiv _ _ by unfold QPre.equiv QPre.add; dsimp))

private theorem r_zero_lt_four : (0 : R) < 4 := by
  rw [← r_two_plus_two]; exact R.lt_trans R.zero_lt_two (by have := R.add_lt_add_left R.zero_lt_two 2; rwa [R.add_zero] at this)

theorem h2NormSq_add_eq {u v : Seq} (hu : InH2 u) (hv : InH2 v) :
    h2NormSq (Seq.add u v) = h2NormSq u + h2NormSq v + ((h2Inner u v).re + (h2Inner u v).re) := by
  have hpara := h2NormSq_parallelogram hu hv
  have h4 : 4 * (h2Inner u v).re = h2NormSq (Seq.add u v) - h2NormSq (Seq.sub u v) := by
    change 4 * ((h2NormSq (Seq.add u v) - h2NormSq (Seq.sub u v)) * R.inv 4) = _
    rw [R.mul_comm _ (R.inv 4), ← R.mul_assoc, R.mul_inv_cancel r_zero_lt_four.2.symm, R.one_mul]
  -- Add hpara and h4: 2 * ‖u+v‖^2 = 2 * ‖u‖^2 + 2 * ‖v‖^2 + 4 * Re⟨u,v⟩
  have hsum : (h2NormSq (Seq.add u v) + h2NormSq (Seq.sub u v)) +
              (h2NormSq (Seq.add u v) - h2NormSq (Seq.sub u v)) =
              ((h2NormSq u + h2NormSq u) + (h2NormSq v + h2NormSq v)) + 4 * (h2Inner u v).re := by
    rw [hpara, h4]
  have eL : (h2NormSq (Seq.add u v) + h2NormSq (Seq.sub u v)) +
            (h2NormSq (Seq.add u v) - h2NormSq (Seq.sub u v)) =
            h2NormSq (Seq.add u v) + h2NormSq (Seq.add u v) := by
    rw [R.sub_eq_add_neg, R.ring4_add, R.add_neg_cancel, R.add_zero]
  have e4 : 4 * (h2Inner u v).re = ((h2Inner u v).re + (h2Inner u v).re) + ((h2Inner u v).re + (h2Inner u v).re) := by
    have h2 : (2 : R) = 1 + 1 := by
      change R.ofQ 2 = R.ofQ 1 + R.ofQ 1; rw [← R.ofQ_add]
      exact congrArg R.ofQ (Quotient.sound (show QPre.equiv _ _ by unfold QPre.equiv QPre.add; dsimp))
    rw [← r_two_plus_two, R.right_distrib, h2, R.right_distrib, R.one_mul]
  rw [eL, e4, R.ring4_add (h2NormSq u), R.ring4_add (h2NormSq u + h2NormSq v)] at hsum
  have h2eq : ∀ a b : R, a + a = b + b → a = b := fun a b hab => by
    have h2 : (2 : R) = 1 + 1 := by
      change R.ofQ 2 = R.ofQ 1 + R.ofQ 1; rw [← R.ofQ_add]
      exact congrArg R.ofQ (Quotient.sound (show QPre.equiv _ _ by unfold QPre.equiv QPre.add; dsimp))
    have h1 : 2 * a = 2 * b := by rw [h2, R.right_distrib, R.right_distrib, R.one_mul, R.one_mul]; exact hab
    have h3 := congrArg (R.inv 2 * ·) h1
    rwa [← R.mul_assoc, R.mul_comm (R.inv 2) 2, R.mul_inv_cancel R.zero_lt_two.2.symm, R.one_mul,
         ← R.mul_assoc, R.mul_comm (R.inv 2) 2, R.mul_inv_cancel R.zero_lt_two.2.symm, R.one_mul] at h3
  exact h2eq _ _ hsum

theorem h2Inner_conj_symm {u v : Seq} : h2Inner v u = C.conj (h2Inner u v) := by
  have hadd : Seq.add v u = Seq.add u v := funext fun k => C.add_comm _ _
  have hsub : h2NormSq (Seq.sub v u) = h2NormSq (Seq.sub u v) := by
    have heq : (fun k => C.normSq (Seq.sub v u k)) = (fun k => C.normSq (Seq.sub u v k)) := by
      funext k; rw [← C.norm_sq, ← C.norm_sq]
      have hneg : Seq.sub v u k = -Seq.sub u v k := by
        unfold Seq.sub; rw [C.sub_eq_add_neg, C.sub_eq_add_neg, C.neg_add, C.neg_neg, C.add_comm]
      rw [hneg, C.norm_neg]
    unfold h2NormSq; rw [heq]
  apply C.ext
  · change (h2NormSq (Seq.add v u) - h2NormSq (Seq.sub v u)) * R.inv 4 =
           (h2NormSq (Seq.add u v) - h2NormSq (Seq.sub u v)) * R.inv 4
    rw [hadd, hsub]
  · -- Im⟨v, u⟩ = -Im⟨u, v⟩ because ‖v + i u‖^2 = ‖i (u - i v)‖^2 = ‖u - i v‖^2
    have h1 : h2NormSq (Seq.add v (Seq.smul C.I u)) = h2NormSq (Seq.sub u (Seq.smul C.I v)) := by
      have heq : (fun k => C.normSq (Seq.add v (Seq.smul C.I u) k)) =
                 (fun k => C.normSq (Seq.sub u (Seq.smul C.I v) k)) := by
        funext k; rw [← C.norm_sq, ← C.norm_sq]
        have hm : Seq.add v (Seq.smul C.I u) k = C.I * Seq.sub u (Seq.smul C.I v) k := by
          unfold Seq.add Seq.sub Seq.smul
          rw [C.sub_eq_add_neg, C.left_distrib, C.mul_neg, ← C.mul_assoc, C.I_mul_I, C.neg_mul, C.one_mul, C.neg_neg, C.add_comm]
        rw [hm, C.norm_mul, C.norm_I, R.one_mul]
      unfold h2NormSq; rw [heq]
    have h2 : h2NormSq (Seq.sub v (Seq.smul C.I u)) = h2NormSq (Seq.add u (Seq.smul C.I v)) := by
      have heq : (fun k => C.normSq (Seq.sub v (Seq.smul C.I u) k)) =
                 (fun k => C.normSq (Seq.add u (Seq.smul C.I v) k)) := by
        funext k; rw [← C.norm_sq, ← C.norm_sq]
        have hm : Seq.sub v (Seq.smul C.I u) k = (-C.I) * Seq.add u (Seq.smul C.I v) k := by
          unfold Seq.add Seq.sub Seq.smul
          rw [C.left_distrib, C.neg_mul, ← C.mul_assoc, C.neg_mul, C.I_mul_I, C.neg_neg, C.one_mul,
              C.sub_eq_add_neg, C.add_comm]
        rw [hm, C.norm_mul, C.norm_neg, C.norm_I, R.one_mul]
      unfold h2NormSq; rw [heq]
    change (h2NormSq (Seq.add v (Seq.smul C.I u)) - h2NormSq (Seq.sub v (Seq.smul C.I u))) * R.inv 4 =
           -((h2NormSq (Seq.add u (Seq.smul C.I v)) - h2NormSq (Seq.sub u (Seq.smul C.I v))) * R.inv 4)
    rw [h1, h2, ← R.neg_mul, R.sub_eq_add_neg, R.sub_eq_add_neg, R.neg_add, R.neg_neg, R.add_comm]

theorem h2Inner_self {u : Seq} (hu : InH2 u) : h2Inner u u = C.ofR (h2NormSq u) := by
  apply C.ext
  · change (h2NormSq (Seq.add u u) - h2NormSq (Seq.sub u u)) * R.inv 4 = h2NormSq u
    have hsub0 : Seq.sub u u = Seq.zero := funext fun k => C.sub_self (u k)
    have hns0 : h2NormSq Seq.zero = 0 := (h2NormSq_eq_zero (by rw [← hsub0]; exact (InH2.sub hu hu).1)).mpr rfl
    have h2u : Seq.add u u = Seq.smul 2 u := funext fun k => by
      unfold Seq.add Seq.smul
      have h2 : (2 : C) = 1 + 1 := C.ext (by
        change R.ofQ 2 = R.ofQ 1 + R.ofQ 1; rw [← R.ofQ_add]
        exact congrArg R.ofQ (Quotient.sound (show QPre.equiv _ _ by unfold QPre.equiv QPre.add; dsimp))) (R.add_zero 0).symm
      rw [h2, C.right_distrib, C.one_mul]
    have hns2 : C.normSq (2 : C) = 4 := by
      unfold C.normSq; change 2 * 2 + 0 * 0 = 4; rw [R.zero_mul, R.add_zero]
      have h2 : (2 : R) = 1 + 1 := by
        change R.ofQ 2 = R.ofQ 1 + R.ofQ 1; rw [← R.ofQ_add]
        exact congrArg R.ofQ (Quotient.sound (show QPre.equiv _ _ by unfold QPre.equiv QPre.add; dsimp))
      have hm : (2 : R) * 2 = (1 + 1) * 2 := by rw [← h2]
      rw [hm, R.right_distrib, R.one_mul, r_two_plus_two]
    rw [hsub0, hns0, R.sub_eq_add_neg, R.neg_zero, R.add_zero, h2u, (InH2.smul 2 hu).2, hns2,
        R.mul_comm 4, R.mul_assoc, R.mul_inv_cancel r_zero_lt_four.2.symm, R.mul_one]
  · change (h2NormSq (Seq.add u (Seq.smul C.I u)) - h2NormSq (Seq.sub u (Seq.smul C.I u))) * R.inv 4 = 0
    have heq : (fun k => C.normSq (Seq.add u (Seq.smul C.I u) k)) =
               (fun k => C.normSq (Seq.sub u (Seq.smul C.I u) k)) := by
      funext k; unfold Seq.add Seq.sub Seq.smul
      have h1 : u k + C.I * u k = (1 + C.I) * u k := by rw [C.right_distrib, C.one_mul]
      have h2 : u k - C.I * u k = (1 - C.I) * u k := by rw [C.sub_eq_add_neg, C.sub_eq_add_neg, C.right_distrib, C.one_mul, C.neg_mul]
      rw [h1, h2, C.normSq_mul, C.normSq_mul]
      apply congrArg (· * C.normSq (u k))
      unfold C.normSq C.I
      change (1 + 0) * (1 + 0) + (0 + 1) * (0 + 1) = (1 + -0) * (1 + -0) + (0 + -1) * (0 + -1)
      rw [R.neg_zero, R.add_zero, R.zero_add, R.zero_add, R.neg_mul, R.mul_neg, R.neg_neg]
    unfold h2NormSq; rw [heq, R.sub_self, R.zero_mul]

private theorem h2Inner_re_approx {u v : Seq} (hu : InH2 u) (hv : InH2 v) :
    ∀ ε : R, 0 < ε → ∃ N : Nat, ∀ n, N ≤ n →
      R.abs (finSumR (fun k => (u k * C.conj (v k)).re) n - (h2Inner u v).re) < ε := by
  intro ε hε
  -- For any N, 4 * finSumR (Re(u_k conj(v_k))) N = finSumR |u+v|^2 N - finSumR |u-v|^2 N
  have hfin : ∀ N, 4 * finSumR (fun k => (u k * C.conj (v k)).re) N =
      finSumR (fun k => C.normSq (Seq.add u v k)) N - finSumR (fun k => C.normSq (Seq.sub u v k)) N := by
    intro N; rw [← finSumR_mul_left]
    induction N with
    | zero => rw [finSumR, finSumR, finSumR, R.sub_self]
    | succ m ih =>
      rw [finSumR, finSumR, finSumR, ih]
      have hpt : 4 * (u m * C.conj (v m)).re = C.normSq (u m + v m) - C.normSq (u m - v m) := by
        have h1 : (u m * C.conj (v m)).re = (u m).re * (v m).re + (u m).im * (v m).im := by
          change (u m).re * (v m).re - (u m).im * (-(v m).im) = _
          rw [R.mul_neg, R.sub_eq_add_neg, R.neg_neg]
        have hdiff : ∀ x y : R, (x + y) * (x + y) - (x - y) * (x - y) = 4 * (x * y) := fun x y => by
          have h2 : (2 : R) = 1 + 1 := by
            change R.ofQ 2 = R.ofQ 1 + R.ofQ 1; rw [← R.ofQ_add]
            exact congrArg R.ofQ (Quotient.sound (show QPre.equiv _ _ by unfold QPre.equiv QPre.add; dsimp))
          rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.left_distrib, R.right_distrib, R.right_distrib,
              R.left_distrib, R.right_distrib, R.right_distrib, R.neg_mul, R.mul_neg, R.mul_neg,
              R.neg_mul, R.neg_neg, R.mul_comm y x, R.neg_add, R.neg_add, R.neg_add, R.neg_neg]
          rw [R.ring4_add (x * x + x * y), R.ring4_add (x * x), R.add_neg_cancel, R.zero_add,
              R.ring4_add (x * y) (y * y) (x * y) (-(y * y)), R.add_neg_cancel, R.add_zero]
          rw [← r_two_plus_two, R.right_distrib, h2, R.right_distrib, R.one_mul]
        rw [h1, R.left_distrib, ← hdiff (u m).re (v m).re, ← hdiff (u m).im (v m).im]
        unfold C.normSq
        change ((u m).re + (v m).re) * ((u m).re + (v m).re) - ((u m).re - (v m).re) * ((u m).re - (v m).re) +
               (((u m).im + (v m).im) * ((u m).im + (v m).im) - ((u m).im - (v m).im) * ((u m).im - (v m).im)) =
               ((u m).re + (v m).re) * ((u m).re + (v m).re) + ((u m).im + (v m).im) * ((u m).im + (v m).im) -
               (((u m).re - (v m).re) * ((u m).re - (v m).re) + ((u m).im - (v m).im) * ((u m).im - (v m).im))
        simp only [R.sub_eq_add_neg]; rw [R.neg_add, R.ring4_add]
      rw [hpt, R.sub_eq_add_neg, R.sub_eq_add_neg, R.sub_eq_add_neg, R.neg_add, R.ring4_add]; rfl
  have hadd_s := (InH2.add hu hv).1
  have hsub_s := (InH2.sub hu hv).1
  have hex_tail : ∀ (w : Nat → R), Summable w → ∀ δ : R, 0 < δ → ∃ N, ∀ n, N ≤ n → tsum w - finSumR w n < δ := by
    intro w hw δ hδ
    have hex1 : ∃ N, tsum w - δ < finSumR w N := by
      apply Classical.byContradiction; intro hno
      have hub : ∀ N, finSumR w N ≤ tsum w - δ := fun N => by
        apply Classical.byContradiction; intro hlt; exact hno ⟨N, R.lt_of_not_le hlt⟩
      have hle := tsum_le_of_bound hw hub
      have hlt : tsum w - δ < tsum w := by
        have := R.add_lt_add_left hδ (tsum w - δ)
        rwa [R.add_zero, R.sub_eq_add_neg, R.add_assoc, R.add_comm (-δ), R.add_neg_cancel, R.add_zero] at this
      exact R.not_le_of_lt hlt hle
    obtain ⟨N, hN⟩ := hex1
    refine ⟨N, fun n hn => ?_⟩
    have h1 := R.lt_of_lt_of_le hN (finSumR_le_of_le hw.1 hn)
    have h2 := R.add_lt_add_right h1 (δ - finSumR w n)
    have eL : tsum w - δ + (δ - finSumR w n) = tsum w - finSumR w n := by
      rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.add_assoc (tsum w), ← R.add_assoc (-δ) δ,
          R.add_comm (-δ) δ, R.add_neg_cancel, R.zero_add, ← R.sub_eq_add_neg]
    have eR : finSumR w n + (δ - finSumR w n) = δ := by
      rw [R.sub_eq_add_neg, R.add_comm δ, ← R.add_assoc, R.add_neg_cancel, R.zero_add]
    rwa [eL, eR] at h2
  obtain ⟨N1, hN1⟩ := hex_tail _ hadd_s (2 * ε) (R.mul_pos R.zero_lt_two hε)
  obtain ⟨N2, hN2⟩ := hex_tail _ hsub_s (2 * ε) (R.mul_pos R.zero_lt_two hε)
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have h1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have h2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have h1nn : 0 ≤ h2NormSq (Seq.add u v) - finSumR (fun k => C.normSq (Seq.add u v k)) n :=
    R.sub_nonneg.mpr (finSumR_le_tsum hadd_s n)
  have h2nn : 0 ≤ h2NormSq (Seq.sub u v) - finSumR (fun k => C.normSq (Seq.sub u v k)) n :=
    R.sub_nonneg.mpr (finSumR_le_tsum hsub_s n)
  have hdiff4 : 4 * (finSumR (fun k => (u k * C.conj (v k)).re) n - (h2Inner u v).re) =
      (h2NormSq (Seq.sub u v) - finSumR (fun k => C.normSq (Seq.sub u v k)) n) -
      (h2NormSq (Seq.add u v) - finSumR (fun k => C.normSq (Seq.add u v k)) n) := by
    rw [R.sub_eq_add_neg, R.left_distrib, R.mul_neg, hfin n]
    have h4 : 4 * (h2Inner u v).re = h2NormSq (Seq.add u v) - h2NormSq (Seq.sub u v) := by
      change 4 * ((h2NormSq (Seq.add u v) - h2NormSq (Seq.sub u v)) * R.inv 4) = _
      rw [R.mul_comm _ (R.inv 4), ← R.mul_assoc, R.mul_inv_cancel r_zero_lt_four.2.symm, R.one_mul]
    rw [h4, R.sub_eq_add_neg, R.sub_eq_add_neg, R.sub_eq_add_neg, R.sub_eq_add_neg, R.sub_eq_add_neg,
        R.neg_add, R.neg_add, R.neg_neg, R.neg_neg]
    rw [R.ring4_add, R.add_comm (finSumR (fun k => C.normSq (Seq.add u v k)) n) (-h2NormSq (Seq.add u v)),
        R.add_comm (-finSumR (fun k => C.normSq (Seq.sub u v k)) n) (h2NormSq (Seq.sub u v)),
        R.add_comm (-h2NormSq (Seq.add u v) + finSumR (fun k => C.normSq (Seq.add u v k)) n)]
  have habs4 : R.abs (4 * (finSumR (fun k => (u k * C.conj (v k)).re) n - (h2Inner u v).re)) < 4 * ε := by
    rw [hdiff4]
    have htri := R.abs_add (h2NormSq (Seq.sub u v) - finSumR (fun k => C.normSq (Seq.sub u v k)) n)
                           (-(h2NormSq (Seq.add u v) - finSumR (fun k => C.normSq (Seq.add u v k)) n))
    rw [R.abs_neg, R.abs_of_nonneg h2nn, R.abs_of_nonneg h1nn] at htri
    have hsum := R.lt_trans (R.add_lt_add_right h2 _) (R.add_lt_add_left h1 _)
    rw [← R.right_distrib, r_two_plus_two] at hsum
    exact R.lt_of_le_of_lt htri hsum
  rw [R.abs_mul, R.abs_of_nonneg r_zero_lt_four.1] at habs4
  have hm := R.mul_lt_mul_of_pos_left habs4 (R.inv_pos r_zero_lt_four)
  rwa [← R.mul_assoc, R.mul_comm (R.inv 4) 4, R.mul_inv_cancel r_zero_lt_four.2.symm, R.one_mul,
       ← R.mul_assoc, R.mul_comm (R.inv 4) 4, R.mul_inv_cancel r_zero_lt_four.2.symm, R.one_mul] at hm

theorem h2Inner_approx {u v : Seq} (hu : InH2 u) (hv : InH2 v) :
    ∀ ε : R, 0 < ε → ∃ N : Nat, ∀ n, N ≤ n →
      C.norm (finSumC (fun k => u k * C.conj (v k)) n - h2Inner u v) < ε := fun ε hε => by
  obtain ⟨N1, hN1⟩ := h2Inner_re_approx hu hv (ε / 2) (R.half_pos hε)
  obtain ⟨N2, hN2⟩ := h2Inner_re_approx hu (InH2.smul C.I hv).1 (ε / 2) (R.half_pos hε)
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have h1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have h2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have hre : ∀ r, (finSumC (fun k => u k * C.conj (v k)) r).re = finSumR (fun k => (u k * C.conj (v k)).re) r := by
    intro r; induction r with | zero => rfl | succ m ih => rw [finSumC, finSumR]; exact congrArg (· + _) ih
  have him : ∀ r, (finSumC (fun k => u k * C.conj (v k)) r).im = finSumR (fun k => (u k * C.conj (Seq.smul C.I v k)).re) r := by
    intro r; induction r with
    | zero => rfl
    | succ m ih =>
      rw [finSumC, finSumR]
      have hpt : (u m * C.conj (v m)).im = (u m * C.conj (Seq.smul C.I v m)).re := by
        unfold Seq.smul; rw [C.conj_mul]
        change (u m).re * (-(v m).im) + (u m).im * (v m).re =
               (u m).re * (0 * (v m).re - (-1) * (-(v m).im)) - (u m).im * (0 * (-(v m).im) + (-1) * (v m).re)
        rw [R.zero_mul, R.zero_mul, R.zero_add, R.neg_mul, R.one_mul, R.neg_mul, R.mul_neg,
            R.neg_neg, R.one_mul, R.sub_eq_add_neg, R.sub_eq_add_neg, R.zero_add, R.mul_neg,
            R.mul_neg, R.neg_neg]
      change (finSumC (fun k => u k * C.conj (v k)) m).im + (u m * C.conj (v m)).im = _
      rw [ih, hpt]
  have him_inner : (h2Inner u v).im = (h2Inner u (Seq.smul C.I v)).re := rfl
  let d := finSumC (fun k => u k * C.conj (v k)) n - h2Inner u v
  have htri : C.norm d ≤ R.abs d.re + R.abs d.im := by
    have hd : d = C.ofR d.re + ⟨0, d.im⟩ := C.ext (R.add_zero _).symm (R.zero_add _).symm
    have ha := C.norm_add (C.ofR d.re) ⟨0, d.im⟩
    have hbi : C.norm ⟨0, d.im⟩ = R.abs d.im := by
      unfold C.norm C.normSq; dsimp only; rw [R.zero_mul, R.zero_add]
      have hsq : R.abs d.im * R.abs d.im = d.im * d.im := by rw [← R.abs_mul, R.abs_of_nonneg (R.sq_nonneg _)]
      rw [← hsq, R.sqrt_sq (R.abs_nonneg _)]
    rw [C.norm_ofR, hbi, ← hd] at ha; exact ha
  have hdre : d.re = finSumR (fun k => (u k * C.conj (v k)).re) n - (h2Inner u v).re := by
    change (finSumC (fun k => u k * C.conj (v k)) n).re - (h2Inner u v).re = _; rw [hre n]
  have hdim : d.im = finSumR (fun k => (u k * C.conj (Seq.smul C.I v k)).re) n - (h2Inner u (Seq.smul C.I v)).re := by
    change (finSumC (fun k => u k * C.conj (v k)) n).im - (h2Inner u v).im = _; rw [him n, him_inner]
  rw [hdre, hdim] at htri
  have hsum := R.lt_trans (R.add_lt_add_right h1 _) (R.add_lt_add_left h2 _)
  rw [R.half_add_half] at hsum
  exact R.lt_of_le_of_lt htri hsum

private theorem c_eq_of_approx {a b : C} (h : ∀ ε : R, 0 < ε → C.norm (a - b) < ε) : a = b := by
  apply Classical.byContradiction; intro hne
  have hsub : a - b ≠ 0 := fun h0 => hne (by
    have := congrArg (· + b) h0
    rwa [C.sub_eq_add_neg, C.add_assoc, C.add_comm (-b), C.add_neg_cancel, C.add_zero, C.zero_add] at this)
  have hpos := C.norm_pos hsub
  exact (h (C.norm (a - b)) hpos).2 rfl

theorem h2Inner_add_left {u1 u2 v : Seq} (hu1 : InH2 u1) (hu2 : InH2 u2) (hv : InH2 v) :
    h2Inner (Seq.add u1 u2) v = h2Inner u1 v + h2Inner u2 v := by
  apply c_eq_of_approx; intro ε hε
  obtain ⟨N1, hN1⟩ := h2Inner_approx (InH2.add hu1 hu2).1 hv (ε / 2 / 2) (R.half_pos (R.half_pos hε))
  obtain ⟨N2, hN2⟩ := h2Inner_approx hu1 hv (ε / 2 / 2) (R.half_pos (R.half_pos hε))
  obtain ⟨N3, hN3⟩ := h2Inner_approx hu2 hv (ε / 2) (R.half_pos hε)
  let N := max N1 (max N2 N3)
  have h1 := hN1 N (Nat.le_max_left _ _)
  have h2 := hN2 N (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
  have h3 := hN3 N (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  have hfin : finSumC (fun k => Seq.add u1 u2 k * C.conj (v k)) N =
              finSumC (fun k => u1 k * C.conj (v k)) N + finSumC (fun k => u2 k * C.conj (v k)) N := by
    rw [← finSumC_add]; exact finSumC_congr N (fun k _ => C.right_distrib _ _ _)
  have ediff : h2Inner (Seq.add u1 u2) v - (h2Inner u1 v + h2Inner u2 v) =
      -(finSumC (fun k => Seq.add u1 u2 k * C.conj (v k)) N - h2Inner (Seq.add u1 u2) v) +
      ((finSumC (fun k => u1 k * C.conj (v k)) N - h2Inner u1 v) +
       (finSumC (fun k => u2 k * C.conj (v k)) N - h2Inner u2 v)) := by
    rw [hfin]
    simp only [C.sub_eq_add_neg, C.neg_add, C.neg_neg]
    have r4 : ∀ x1 x2 x3 x4 : C, (x1 + x2) + (x3 + x4) = (x1 + x3) + (x2 + x4) := fun x1 x2 x3 x4 => by
      rw [C.add_assoc, ← C.add_assoc x2 x3, C.add_comm x2 x3, C.add_assoc x3 x2, ← C.add_assoc]
    rw [r4 (finSumC (fun k => u1 k * C.conj (v k)) N),
        C.add_comm (-(finSumC (fun k => u1 k * C.conj (v k)) N) + -(finSumC (fun k => u2 k * C.conj (v k)) N)),
        C.add_assoc (h2Inner (Seq.add u1 u2) v),
        ← C.add_assoc (-(finSumC (fun k => u1 k * C.conj (v k)) N) + -(finSumC (fun k => u2 k * C.conj (v k)) N)),
        r4 (-(finSumC (fun k => u1 k * C.conj (v k)) N)),
        C.add_comm (-(finSumC (fun k => u1 k * C.conj (v k)) N)), C.add_neg_cancel,
        C.add_comm (-(finSumC (fun k => u2 k * C.conj (v k)) N)), C.add_neg_cancel,
        C.add_zero, C.zero_add]
  rw [ediff]
  have ht1 := C.norm_add (-(finSumC (fun k => Seq.add u1 u2 k * C.conj (v k)) N - h2Inner (Seq.add u1 u2) v))
                         ((finSumC (fun k => u1 k * C.conj (v k)) N - h2Inner u1 v) +
                          (finSumC (fun k => u2 k * C.conj (v k)) N - h2Inner u2 v))
  rw [C.norm_neg] at ht1
  have ht2 := C.norm_add (finSumC (fun k => u1 k * C.conj (v k)) N - h2Inner u1 v)
                         (finSumC (fun k => u2 k * C.conj (v k)) N - h2Inner u2 v)
  have hsum1 := R.lt_trans (R.add_lt_add_right h1 _) (R.add_lt_add_left h2 _)
  rw [R.half_add_half] at hsum1
  have hsum2 := R.lt_trans (R.add_lt_add_right hsum1 _) (R.add_lt_add_left h3 _)
  rw [R.half_add_half, R.add_assoc] at hsum2
  exact R.lt_of_le_of_lt (R.le_trans ht1 (R.add_le_add_left ht2 _)) hsum2

theorem h2Inner_smul_left (c : C) {u v : Seq} (hu : InH2 u) (hv : InH2 v) :
    h2Inner (Seq.smul c u) v = c * h2Inner u v := by
  apply c_eq_of_approx; intro ε hε
  obtain ⟨N1, hN1⟩ := h2Inner_approx (InH2.smul c hu).1 hv (ε / 2) (R.half_pos hε)
  have hc1 : 0 < C.norm c + 1 := R.lt_of_le_of_lt (C.norm_nonneg c) (by
    have := R.add_lt_add_left R.zero_lt_one (C.norm c); rwa [R.add_zero] at this)
  obtain ⟨N2, hN2⟩ := h2Inner_approx hu hv ((ε / 2) * R.inv (C.norm c + 1)) (R.mul_pos (R.half_pos hε) (R.inv_pos hc1))
  let N := max N1 N2
  have h1 := hN1 N (Nat.le_max_left _ _)
  have h2 := hN2 N (Nat.le_max_right _ _)
  have hfin : finSumC (fun k => Seq.smul c u k * C.conj (v k)) N = c * finSumC (fun k => u k * C.conj (v k)) N := by
    rw [← finSumC_mul_left]; exact finSumC_congr N (fun k _ => C.mul_assoc _ _ _)
  have ediff : h2Inner (Seq.smul c u) v - c * h2Inner u v =
      -(finSumC (fun k => Seq.smul c u k * C.conj (v k)) N - h2Inner (Seq.smul c u) v) +
      c * (finSumC (fun k => u k * C.conj (v k)) N - h2Inner u v) := by
    rw [hfin, C.sub_eq_add_neg, C.sub_eq_add_neg, C.sub_eq_add_neg, C.neg_add, C.neg_neg,
        C.left_distrib, C.mul_neg, C.add_comm (-(c * _)), C.add_assoc (h2Inner (Seq.smul c u) v),
        ← C.add_assoc (-(c * finSumC _ N)), C.add_comm (-(c * finSumC _ N)), C.add_neg_cancel, C.zero_add]
  rw [ediff]
  have ht := C.norm_add (-(finSumC (fun k => Seq.smul c u k * C.conj (v k)) N - h2Inner (Seq.smul c u) v))
                        (c * (finSumC (fun k => u k * C.conj (v k)) N - h2Inner u v))
  rw [C.norm_neg, C.norm_mul] at ht
  have h2' : C.norm c * C.norm (finSumC (fun k => u k * C.conj (v k)) N - h2Inner u v) < ε / 2 := by
    have hle := R.mul_le_mul_of_nonneg_right (by have := R.add_le_add_left R.zero_lt_one.1 (C.norm c); rwa [R.add_zero] at this) (C.norm_nonneg (finSumC (fun k => u k * C.conj (v k)) N - h2Inner u v))
    have hlt := R.mul_lt_mul_of_pos_left h2 hc1
    rw [R.mul_comm (ε / 2), ← R.mul_assoc, R.mul_inv_cancel hc1.2.symm, R.one_mul] at hlt
    exact R.lt_of_le_of_lt hle hlt
  have hsum := R.lt_trans (R.add_lt_add_right h1 _) (R.add_lt_add_left h2' _)
  rw [R.half_add_half] at hsum
  exact R.lt_of_le_of_lt ht hsum

theorem h2Inner_add_right {u v1 v2 : Seq} (hu : InH2 u) (hv1 : InH2 v1) (hv2 : InH2 v2) :
    h2Inner u (Seq.add v1 v2) = h2Inner u v1 + h2Inner u v2 := by
  have h := congrArg C.conj (h2Inner_add_left hv1 hv2 hu)
  rw [← h2Inner_conj_symm, C.conj_add, ← h2Inner_conj_symm, ← h2Inner_conj_symm] at h; exact h

theorem h2Inner_smul_right (c : C) {u v : Seq} (hu : InH2 u) (hv : InH2 v) :
    h2Inner u (Seq.smul c v) = C.conj c * h2Inner u v := by
  have h := congrArg C.conj (h2Inner_smul_left c hv hu)
  rw [← h2Inner_conj_symm, C.conj_mul, ← h2Inner_conj_symm] at h; exact h

theorem h2Inner_sub_left {u1 u2 v : Seq} (hu1 : InH2 u1) (hu2 : InH2 u2) (hv : InH2 v) :
    h2Inner (Seq.sub u1 u2) v = h2Inner u1 v - h2Inner u2 v := by
  have hneg : Seq.neg u2 = Seq.smul (-1) u2 := funext fun k => by
    unfold Seq.neg Seq.smul; rw [C.neg_mul, C.one_mul]
  change h2Inner (Seq.add u1 (Seq.neg u2)) v = _
  rw [hneg, h2Inner_add_left hu1 (InH2.smul (-1) hu2).1 hv, h2Inner_smul_left (-1) hu2 hv,
      C.neg_mul, C.one_mul, C.sub_eq_add_neg]

theorem h2Inner_one_shift {u : Seq} (hu : InH2 u) : h2Inner Seq.one (Seq.shift u) = 0 := by
  apply c_eq_of_approx; intro ε hε
  have hone : InH2 Seq.one := IsPoly.inH2 (n := 0) (fun k hk => by unfold Seq.one; simp only [show k ≠ 0 by omega, ↓reduceIte])
  obtain ⟨N, hN⟩ := h2Inner_approx hone (InH2.shift hu).1 ε hε
  have hfin0 : finSumC (fun k => Seq.one k * C.conj (Seq.shift u k)) (N + 1) = 0 := by
    have hz : ∀ k, finSumC (fun _ => (0 : C)) k = 0 := by
      intro k; induction k with | zero => rfl | succ r ihr => rw [finSumC, ihr, C.add_zero]
    rw [finSumC_congr (g := fun _ => (0 : C)) (N + 1) (fun k _ => by
      cases k with
      | zero => unfold Seq.shift; rw [show C.conj 0 = 0 from C.ext rfl R.neg_zero, C.mul_zero]
      | succ m => unfold Seq.one; simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte, C.zero_mul])]
    exact hz (N + 1)
  have h1 := hN (N + 1) (Nat.le_succ N)
  rw [hfin0, C.sub_eq_add_neg, C.zero_add, C.norm_neg] at h1
  rwa [C.sub_eq_add_neg, show -(0 : C) = 0 from C.ext R.neg_zero R.neg_zero, C.add_zero]

theorem h2Inner_cauchy_schwarz {u v : Seq} (hu : InH2 u) (hv : InH2 v) :
    C.norm (h2Inner u v) ≤ h2Norm u * h2Norm v := by
  by_cases hv0 : h2NormSq v = 0
  · have hvz : v = Seq.zero := (h2NormSq_eq_zero hv).mp hv0
    have hi0 : h2Inner u v = 0 := by
      rw [hvz]; have h0 : Seq.zero = Seq.smul 0 Seq.zero := funext fun _ => (C.zero_mul 0).symm
      rw [h0, h2Inner_smul_right 0 hu (by rw [← hvz]; exact hv),
          show C.conj 0 = 0 from C.ext rfl R.neg_zero, C.zero_mul]
    rw [hi0, C.norm_eq_zero.mpr rfl]; exact R.mul_nonneg (R.sqrt_nonneg _) (R.sqrt_nonneg _)
  · have hvpos : 0 < h2NormSq v := ⟨tsum_nonneg hv, fun h => hv0 h.symm⟩
    let c : C := -(h2Inner u v * C.ofR (R.inv (h2NormSq v)))
    have hnn : 0 ≤ h2NormSq (Seq.add u (Seq.smul c v)) := tsum_nonneg (InH2.add hu (InH2.smul c hv).1).1
    rw [h2NormSq_add_eq hu (InH2.smul c hv).1, (InH2.smul c hv).2, h2Inner_smul_right c hu hv] at hnn
    have hterm1 : (C.conj c * h2Inner u v).re = -(C.normSq (h2Inner u v) * R.inv (h2NormSq v)) := by
      unfold c
      have hconj : C.conj (-(h2Inner u v * C.ofR (R.inv (h2NormSq v)))) =
                   -(C.conj (h2Inner u v) * C.ofR (R.inv (h2NormSq v))) := by
        apply C.ext
        · change -((h2Inner u v).re * R.inv (h2NormSq v) - (h2Inner u v).im * 0) =
                 -((h2Inner u v).re * R.inv (h2NormSq v) - (-(h2Inner u v).im) * 0)
          rw [R.mul_zero, R.mul_zero]
        · change -(-((h2Inner u v).re * 0 + (h2Inner u v).im * R.inv (h2NormSq v))) =
                 -((h2Inner u v).re * 0 + (-(h2Inner u v).im) * R.inv (h2NormSq v))
          rw [R.mul_zero, R.zero_add, R.zero_add, R.neg_mul, R.neg_neg]
      rw [hconj, C.neg_mul, C.mul_comm (C.conj (h2Inner u v)), C.mul_assoc, C.mul_comm (C.conj _),
          C.mul_conj_self]
      change -(R.inv (h2NormSq v) * C.normSq (h2Inner u v) - 0 * 0) = _
      rw [R.zero_mul, R.sub_eq_add_neg, R.neg_zero, R.add_zero, R.mul_comm]
    have hterm2 : C.normSq c * h2NormSq v = C.normSq (h2Inner u v) * R.inv (h2NormSq v) := by
      unfold c
      rw [← C.norm_sq, C.norm_neg, C.norm_mul, C.norm_ofR, R.abs_of_nonneg (R.inv_pos hvpos).1]
      have hsq : C.norm (h2Inner u v) * R.inv (h2NormSq v) * (C.norm (h2Inner u v) * R.inv (h2NormSq v)) =
                 C.normSq (h2Inner u v) * (R.inv (h2NormSq v) * R.inv (h2NormSq v)) := by
        rw [R.mul_assoc, ← R.mul_assoc (R.inv (h2NormSq v)) (C.norm (h2Inner u v)),
            R.mul_comm (R.inv (h2NormSq v)) (C.norm (h2Inner u v)),
            R.mul_assoc (C.norm (h2Inner u v)), ← R.mul_assoc, C.norm_sq]
      rw [hsq, R.mul_assoc, R.mul_assoc, R.mul_comm (R.inv (h2NormSq v)) (h2NormSq v),
          R.mul_inv_cancel hv0, R.mul_one]
    rw [hterm1, hterm2] at hnn
    have hsimp : h2NormSq u + C.normSq (h2Inner u v) * R.inv (h2NormSq v) +
                 (-(C.normSq (h2Inner u v) * R.inv (h2NormSq v)) + -(C.normSq (h2Inner u v) * R.inv (h2NormSq v))) =
                 h2NormSq u - C.normSq (h2Inner u v) * R.inv (h2NormSq v) := by
      rw [R.add_assoc (h2NormSq u), ← R.add_assoc (C.normSq (h2Inner u v) * R.inv (h2NormSq v)),
          R.add_neg_cancel, R.zero_add, ← R.sub_eq_add_neg]
    rw [hsimp, R.sub_nonneg] at hnn
    have hmul := R.mul_le_mul_of_nonneg_right hnn hvpos.1
    rw [R.mul_assoc, R.mul_comm (R.inv (h2NormSq v)), R.mul_inv_cancel hv0, R.mul_one] at hmul
    have hsqrt := R.sqrt_le_sqrt (C.normSq_nonneg _) hmul
    have hm2 := R.sqrt_mul (tsum_nonneg hu) (tsum_nonneg hv)
    change R.sqrt (h2NormSq u * h2NormSq v) = h2Norm u * h2Norm v at hm2
    rwa [hm2] at hsqrt

/-! ### OPA Definition, Existence & Uniqueness, and Minimal-Zero Theorem -/

def IsOPA (f : Seq) (n : Nat) (q : Seq) : Prop :=
  IsPoly n q ∧ ∀ p : Seq, IsPoly n p →
    h2NormSq (Seq.sub (Seq.mul q f) Seq.one) ≤ h2NormSq (Seq.sub (Seq.mul p f) Seq.one)

def IsCyclicH2 (f : Seq) : Prop :=
  InH2 f ∧ ∀ ε : R, 0 < ε → ∃ n : Nat, ∃ p : Seq, IsPoly n p ∧ h2Norm (Seq.sub (Seq.mul p f) Seq.one) < ε

theorem poly_mul_eq_zero_of_f0_ne {f : Seq} (hf0 : f 0 ≠ 0) {p : Seq} (h : Seq.mul p f = Seq.zero) :
    p = Seq.zero := by
  funext n
  -- Strong induction on n
  have hstrong : ∀ N, ∀ k, k < N → p k = 0 := by
    intro N; induction N with
    | zero => intro k hk; omega
    | succ m ih =>
      intro k hk
      by_cases hkm : k < m
      · exact ih k hkm
      · have hkeq : k = m := by omega
        subst hkeq
        have hm0 : Seq.mul p f k = 0 := congrFun h k
        unfold Seq.mul at hm0
        rw [finSumC] at hm0
        have hprev : finSumC (fun j => p j * f (k - j)) k = 0 := by
          have hz : ∀ r, finSumC (fun _ => (0 : C)) r = 0 := by
            intro r; induction r with | zero => rfl | succ t iht => rw [finSumC, iht, C.add_zero]
          rw [finSumC_congr (g := fun _ => (0 : C)) k (fun j hj => by rw [ih j hj, C.zero_mul])]
          exact hz k
        rw [hprev, C.zero_add, Nat.sub_self] at hm0
        have hmul := congrArg (· * C.inv (f 0)) hm0
        rwa [C.mul_assoc, C.mul_inv_cancel hf0, C.mul_one, C.zero_mul] at hmul
  exact hstrong (n + 1) n (Nat.lt_succ_self n)

theorem poly_mul_inH2 {n : Nat} {p f : Seq} (hp : IsPoly n p) (hf : InH2 f) : InH2 (Seq.mul p f) :=
  (InH2.mul_l1 hp.inL1 hf).1

theorem opa_orthogonality {f : Seq} (hf : InH2 f) {n : Nat} {q : Seq} (hq : IsOPA f n q) :
    ∀ p : Seq, IsPoly n p → h2Inner (Seq.sub (Seq.mul q f) Seq.one) (Seq.mul p f) = 0 := by
  intro p hp
  let r := Seq.sub (Seq.mul q f) Seq.one
  let v := Seq.mul p f
  have hr : InH2 r := (InH2.sub (poly_mul_inH2 hq.1 hf) (IsPoly.inH2 (n := 0) (fun k hk => by unfold Seq.one; simp only [show k ≠ 0 by omega, ↓reduceIte]))).1
  have hv : InH2 v := poly_mul_inH2 hp hf
  by_cases hv0 : h2NormSq v = 0
  · have hvz : v = Seq.zero := (h2NormSq_eq_zero hv).mp hv0
    change h2Inner r v = 0
    rw [hvz]; have h0 : Seq.zero = Seq.smul 0 Seq.zero := funext fun _ => (C.zero_mul 0).symm
    rw [h0, h2Inner_smul_right 0 hr InH2.zero, show C.conj 0 = 0 from C.ext rfl R.neg_zero, C.zero_mul]
  · have hvpos : 0 < h2NormSq v := ⟨tsum_nonneg hv, fun h => hv0 h.symm⟩
    -- Take p' = q + c • p with c = -⟨r, v⟩ / ‖v‖^2
    let c : C := -(h2Inner r v * C.ofR (R.inv (h2NormSq v)))
    let p' : Seq := Seq.add q (Seq.smul c p)
    have hp' : IsPoly n p' := fun k hk => by
      unfold p' Seq.add Seq.smul; rw [hq.1 k hk, hp k hk, C.mul_zero, C.add_zero]
    have hopt := hq.2 p' hp'
    have hmul_eq : Seq.sub (Seq.mul p' f) Seq.one = Seq.add r (Seq.smul c v) := by
      funext k; unfold p' r v
      have hsm : Seq.mul (Seq.smul c p) f = Seq.smul c (Seq.mul p f) := by
        funext m; unfold Seq.mul Seq.smul; rw [← finSumC_mul_left]
        exact finSumC_congr (m + 1) (fun j _ => C.mul_assoc _ _ _)
      rw [Seq.add_mul, hsm]
      change (Seq.mul q f k + c * Seq.mul p f k) - Seq.one k = (Seq.mul q f k - Seq.one k) + c * Seq.mul p f k
      rw [C.sub_eq_add_neg, C.sub_eq_add_neg, C.add_assoc, C.add_comm (c * Seq.mul p f k), ← C.add_assoc]
    rw [hmul_eq, h2NormSq_add_eq hr (InH2.smul c hv).1, (InH2.smul c hv).2, h2Inner_smul_right c hr hv] at hopt
    -- Same algebra as Cauchy-Schwarz: ‖r‖^2 ≤ ‖r‖^2 - |⟨r, v⟩|^2 / ‖v‖^2 ⇒ ⟨r, v⟩ = 0!
    have hterm1 : (C.conj c * h2Inner r v).re = -(C.normSq (h2Inner r v) * R.inv (h2NormSq v)) := by
      unfold c
      have hconj : C.conj (-(h2Inner r v * C.ofR (R.inv (h2NormSq v)))) =
                   -(C.conj (h2Inner r v) * C.ofR (R.inv (h2NormSq v))) := by
        apply C.ext
        · change -((h2Inner r v).re * R.inv (h2NormSq v) - (h2Inner r v).im * 0) =
                 -((h2Inner r v).re * R.inv (h2NormSq v) - (-(h2Inner r v).im) * 0)
          rw [R.mul_zero, R.mul_zero]
        · change -(-((h2Inner r v).re * 0 + (h2Inner r v).im * R.inv (h2NormSq v))) =
                 -((h2Inner r v).re * 0 + (-(h2Inner r v).im) * R.inv (h2NormSq v))
          rw [R.mul_zero, R.zero_add, R.zero_add, R.neg_mul, R.neg_neg]
      rw [hconj, C.neg_mul, C.mul_comm (C.conj (h2Inner r v)), C.mul_assoc, C.mul_comm (C.conj _), C.mul_conj_self]
      change -(R.inv (h2NormSq v) * C.normSq (h2Inner r v) - 0 * 0) = _
      rw [R.zero_mul, R.sub_eq_add_neg, R.neg_zero, R.add_zero, R.mul_comm]
    have hterm2 : C.normSq c * h2NormSq v = C.normSq (h2Inner r v) * R.inv (h2NormSq v) := by
      unfold c
      rw [← C.norm_sq, C.norm_neg, C.norm_mul, C.norm_ofR, R.abs_of_nonneg (R.inv_pos hvpos).1]
      have hsq : C.norm (h2Inner r v) * R.inv (h2NormSq v) * (C.norm (h2Inner r v) * R.inv (h2NormSq v)) =
                 C.normSq (h2Inner r v) * (R.inv (h2NormSq v) * R.inv (h2NormSq v)) := by
        rw [R.mul_assoc, ← R.mul_assoc (R.inv (h2NormSq v)) (C.norm (h2Inner r v)),
            R.mul_comm (R.inv (h2NormSq v)) (C.norm (h2Inner r v)),
            R.mul_assoc (C.norm (h2Inner r v)), ← R.mul_assoc, C.norm_sq]
      rw [hsq, R.mul_assoc, R.mul_assoc, R.mul_comm (R.inv (h2NormSq v)) (h2NormSq v),
          R.mul_inv_cancel hv0, R.mul_one]
    rw [hterm1, hterm2] at hopt
    have hsimp : h2NormSq r + C.normSq (h2Inner r v) * R.inv (h2NormSq v) +
                 (-(C.normSq (h2Inner r v) * R.inv (h2NormSq v)) + -(C.normSq (h2Inner r v) * R.inv (h2NormSq v))) =
                 h2NormSq r - C.normSq (h2Inner r v) * R.inv (h2NormSq v) := by
      rw [R.add_assoc (h2NormSq r), ← R.add_assoc (C.normSq (h2Inner r v) * R.inv (h2NormSq v)),
          R.add_neg_cancel, R.zero_add, ← R.sub_eq_add_neg]
    rw [hsimp] at hopt
    have hle0 : C.normSq (h2Inner r v) * R.inv (h2NormSq v) ≤ 0 := by
      have h1 := R.add_le_add_left hopt (-h2NormSq r)
      rw [R.add_comm (-h2NormSq r), R.add_neg_cancel, R.sub_eq_add_neg,
          ← R.add_assoc, R.add_comm (-h2NormSq r), R.add_neg_cancel, R.zero_add] at h1
      have h2 := R.neg_le_neg h1; rwa [R.neg_neg, R.neg_zero] at h2
    have hns0 : C.normSq (h2Inner r v) = 0 := R.le_antisymm (by
      have hm := R.mul_le_mul_of_nonneg_right hle0 hvpos.1
      rwa [R.mul_assoc, R.mul_comm (R.inv (h2NormSq v)), R.mul_inv_cancel hv0, R.mul_one, R.zero_mul] at hm)
      (C.normSq_nonneg _)
    exact C.normSq_eq_zero.mp hns0

private def seqFinSum (u : Nat → Seq) : Nat → Seq
  | 0 => Seq.zero
  | n + 1 => Seq.add (seqFinSum u n) (u n)

private theorem seqFinSum_inH2 (u : Nat → Seq) (hu : ∀ j, InH2 (u j)) : ∀ n, InH2 (seqFinSum u n)
  | 0 => InH2.zero
  | n + 1 => (InH2.add (seqFinSum_inH2 u hu n) (hu n)).1

private theorem seqFinSum_isPoly (d : Nat) (u : Nat → Seq) (hu : ∀ j, j < n → IsPoly d (u j)) :
    IsPoly d (seqFinSum u n) := by
  induction n with
  | zero => intro k _; rfl
  | succ m ih =>
    intro k hk; unfold seqFinSum Seq.add
    rw [ih (fun j hj => hu j (Nat.lt_succ_of_lt hj)) k hk, hu m (Nat.lt_succ_self m) k hk, C.add_zero]

private theorem seqFinSum_mul (u : Nat → Seq) (f : Seq) : ∀ n,
    Seq.mul (seqFinSum u n) f = seqFinSum (fun j => Seq.mul (u j) f) n
  | 0 => by
    funext k; unfold Seq.mul seqFinSum Seq.zero
    have hz : ∀ r, finSumC (fun _ => (0 : C)) r = 0 := by
      intro r; induction r with | zero => rfl | succ t iht => rw [finSumC, iht, C.add_zero]
    rw [finSumC_congr (g := fun _ => (0 : C)) (k + 1) (fun j _ => C.zero_mul _)]; exact hz (k + 1)
  | n + 1 => by rw [seqFinSum, seqFinSum, Seq.add_mul, seqFinSum_mul u f n]

private theorem h2Inner_seqFinSum_left (u : Nat → Seq) (hu : ∀ j, InH2 (u j)) {v : Seq} (hv : InH2 v) :
    ∀ n, h2Inner (seqFinSum u n) v = finSumC (fun j => h2Inner (u j) v) n
  | 0 => by
    have h0 : Seq.zero = Seq.smul 0 Seq.zero := funext fun _ => (C.zero_mul 0).symm
    change h2Inner Seq.zero v = 0
    rw [h0, h2Inner_smul_left 0 InH2.zero hv, C.zero_mul]
  | n + 1 => by
    rw [seqFinSum, finSumC, h2Inner_add_left (seqFinSum_inH2 u hu n) (hu n) hv,
        h2Inner_seqFinSum_left u hu hv n]

private theorem h2Inner_seqFinSum_right {u : Seq} (hu : InH2 u) (v : Nat → Seq) (hv : ∀ j, InH2 (v j)) (n : Nat) :
    h2Inner u (seqFinSum v n) = finSumC (fun j => h2Inner u (v j)) n := by
  have h := congrArg C.conj (h2Inner_seqFinSum_left v hv hu n)
  rw [← h2Inner_conj_symm, finSumC_conj] at h
  rw [h]; exact finSumC_congr n (fun j _ => h2Inner_conj_symm.symm)

theorem opa_exists_unique {f : Seq} (hf : InH2 f) (hf0 : f 0 ≠ 0) (n : Nat) :
    ∃ q : Seq, IsOPA f n q ∧ ∀ q' : Seq, IsOPA f n q' → q' = q := by
  -- Gram-Schmidt on {1, z, ..., z^n} in the f-weighted H^2 inner product!
  have hgs : ∀ k : Nat, ∃ φ : Nat → Seq,
      (∀ j, j ≤ k → IsPoly j (φ j)) ∧
      (∀ j, j ≤ k → h2NormSq (Seq.mul (φ j) f) = 1) ∧
      (∀ i j, i ≤ k → j ≤ k → i ≠ j → h2Inner (Seq.mul (φ i) f) (Seq.mul (φ j) f) = 0) ∧
      (∀ p : Seq, IsPoly k p → ∃ c : Nat → C, p = seqFinSum (fun j => Seq.smul (c j) (φ j)) (k + 1)) := by
    intro k; induction k with
    | zero =>
      have hfpos : 0 < h2NormSq f := ⟨tsum_nonneg hf, fun h => hf0 (congrFun ((h2NormSq_eq_zero hf).mp h.symm) 0)⟩
      let c0 : C := C.ofR (R.inv (h2Norm f))
      let φ0 : Seq := Seq.smul c0 Seq.one
      have hφ0_poly : IsPoly 0 φ0 := fun m hm => by
        unfold φ0 Seq.smul Seq.one; simp only [show m ≠ 0 by omega, ↓reduceIte, C.mul_zero]
      have hφ0_norm : h2NormSq (Seq.mul φ0 f) = 1 := by
        have hmul : Seq.mul φ0 f = Seq.smul c0 f := by
          funext m; unfold φ0; rw [show Seq.mul (Seq.smul c0 Seq.one) f = Seq.smul c0 (Seq.mul Seq.one f) from by
            funext r; unfold Seq.mul Seq.smul; rw [← finSumC_mul_left]; exact finSumC_congr (r + 1) (fun j _ => C.mul_assoc _ _ _)]
          rw [Seq.one_mul]
        rw [hmul, (InH2.smul c0 hf).2]
        have hc0 : C.normSq c0 = R.inv (h2NormSq f) := by
          have hne : h2Norm f ≠ 0 := fun h => hfpos.2 (by
            have := h2Norm_mul_self hf; rw [h, R.zero_mul] at this; exact this)
          have hinv_nn : 0 ≤ R.inv (h2Norm f) := (R.inv_pos ⟨R.sqrt_nonneg _, fun h => hne h.symm⟩).1
          unfold c0; rw [← C.norm_sq, C.norm_ofR, R.abs_of_nonneg hinv_nn]
          have h1 : h2NormSq f * (R.inv (h2Norm f) * R.inv (h2Norm f)) = 1 := by
            have hsq : h2NormSq f = h2Norm f * h2Norm f := (h2Norm_mul_self hf).symm
            rw [hsq, R.mul_assoc, ← R.mul_assoc (h2Norm f) (R.inv (h2Norm f)),
                R.mul_inv_cancel hne, R.one_mul, R.mul_inv_cancel hne]
          have h2 := congrArg (R.inv (h2NormSq f) * ·) h1
          rwa [← R.mul_assoc, R.mul_comm (R.inv (h2NormSq f)), R.mul_inv_cancel hfpos.2.symm, R.one_mul, R.mul_one] at h2
        rw [hc0, R.mul_comm, R.mul_inv_cancel hfpos.2.symm]
      refine ⟨fun _ => φ0, fun j hj => by have : j = 0 := by omega
                                          rw [this]; exact hφ0_poly,
              fun j hj => hφ0_norm, fun i j hi hj hij => by omega, fun p hp => ?_⟩
      refine ⟨fun _ => p 0 * C.ofR (h2Norm f), ?_⟩
      funext m; rw [seqFinSum, seqFinSum]; unfold Seq.add Seq.zero Seq.smul φ0 Seq.one
      dsimp only; unfold Seq.smul
      rw [C.zero_add, C.mul_assoc (p 0)]
      have hinv : C.ofR (h2Norm f) * c0 = 1 := by
        unfold c0; apply C.ext
        · change h2Norm f * R.inv (h2Norm f) - 0 * 0 = 1
          rw [R.zero_mul, R.sub_eq_add_neg, R.neg_zero, R.add_zero]
          exact R.mul_inv_cancel (fun h => hfpos.2 (by have := h2Norm_mul_self hf; rw [h, R.zero_mul] at this; exact this))
        · change h2Norm f * 0 + 0 * R.inv (h2Norm f) = 0; rw [R.mul_zero, R.zero_mul, R.add_zero]
      rw [← C.mul_assoc (C.ofR (h2Norm f)), hinv, C.one_mul]
      cases m with
      | zero => simp only [↓reduceIte, C.mul_one]
      | succ r => simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte, C.mul_zero]; exact hp (r + 1) (Nat.succ_pos r)
    | succ m ih =>
      obtain ⟨φ, hφ_poly, hφ_norm, hφ_orth, hφ_span⟩ := ih
      let e_next : Seq := fun r => if r = m + 1 then 1 else 0
      have he_poly : IsPoly (m + 1) e_next := fun r hr => by unfold e_next; simp only [show r ≠ m + 1 by omega, ↓reduceIte]
      let proj : Seq := seqFinSum (fun j => Seq.smul (h2Inner (Seq.mul e_next f) (Seq.mul (φ j) f)) (φ j)) (m + 1)
      let raw : Seq := Seq.sub e_next proj
      have hproj_poly : IsPoly m proj := seqFinSum_isPoly m _ (fun j hj => fun r hr => by
        unfold Seq.smul; rw [hφ_poly j (by omega) r (by omega), C.mul_zero])
      have hraw_poly : IsPoly (m + 1) raw := fun r hr => by
        unfold raw Seq.sub; rw [he_poly r hr, hproj_poly r (by omega), C.sub_self]
      have hraw_ne : raw (m + 1) = 1 := by
        unfold raw Seq.sub e_next; simp only [↓reduceIte]
        rw [hproj_poly (m + 1) (Nat.lt_succ_self m), C.sub_eq_add_neg,
            show -(0 : C) = 0 from C.ext R.neg_zero R.neg_zero, C.add_zero]
      have hraw_f_pos : 0 < h2NormSq (Seq.mul raw f) := by
        refine ⟨tsum_nonneg (poly_mul_inH2 hraw_poly hf), fun h0 => ?_⟩
        have hz := poly_mul_eq_zero_of_f0_ne hf0 ((h2NormSq_eq_zero (poly_mul_inH2 hraw_poly hf)).mp h0.symm)
        have h10 : (1 : C) = 0 := hraw_ne ▸ congrFun hz (m + 1)
        exact R.zero_lt_one.2 (congrArg C.re h10).symm
      let scale : C := C.ofR (R.inv (h2Norm (Seq.mul raw f)))
      let φ_next : Seq := Seq.smul scale raw
      let φ' : Nat → Seq := fun j => if j ≤ m then φ j else φ_next
      have hφ_next_poly : IsPoly (m + 1) φ_next := fun r hr => by
        unfold φ_next Seq.smul; rw [hraw_poly r hr, C.mul_zero]
      have hφ_next_norm : h2NormSq (Seq.mul φ_next f) = 1 := by
        have hmul : Seq.mul φ_next f = Seq.smul scale (Seq.mul raw f) := by
          funext r; unfold φ_next Seq.mul Seq.smul; rw [← finSumC_mul_left]
          exact finSumC_congr (r + 1) (fun j _ => C.mul_assoc _ _ _)
        rw [hmul, (InH2.smul scale (poly_mul_inH2 hraw_poly hf)).2]
        have hne : h2Norm (Seq.mul raw f) ≠ 0 := fun h => hraw_f_pos.2 (by
          have := h2Norm_mul_self (poly_mul_inH2 hraw_poly hf); rw [h, R.zero_mul] at this; exact this)
        have hsc : C.normSq scale = R.inv (h2NormSq (Seq.mul raw f)) := by
          have hinv_nn : 0 ≤ R.inv (h2Norm (Seq.mul raw f)) := (R.inv_pos ⟨R.sqrt_nonneg _, fun h => hne h.symm⟩).1
          unfold scale; rw [← C.norm_sq, C.norm_ofR, R.abs_of_nonneg hinv_nn]
          have h1 : h2NormSq (Seq.mul raw f) * (R.inv (h2Norm (Seq.mul raw f)) * R.inv (h2Norm (Seq.mul raw f))) = 1 := by
            have hsq : h2NormSq (Seq.mul raw f) = h2Norm (Seq.mul raw f) * h2Norm (Seq.mul raw f) :=
              (h2Norm_mul_self (poly_mul_inH2 hraw_poly hf)).symm
            rw [hsq, R.mul_assoc, ← R.mul_assoc (h2Norm _) (R.inv _), R.mul_inv_cancel hne, R.one_mul, R.mul_inv_cancel hne]
          have h2 := congrArg (R.inv (h2NormSq (Seq.mul raw f)) * ·) h1
          rwa [← R.mul_assoc, R.mul_comm (R.inv _), R.mul_inv_cancel hraw_f_pos.2.symm, R.one_mul, R.mul_one] at h2
        rw [hsc, R.mul_comm, R.mul_inv_cancel hraw_f_pos.2.symm]
      have hraw_orth : ∀ j, j ≤ m → h2Inner (Seq.mul raw f) (Seq.mul (φ j) f) = 0 := fun j hj => by
        unfold raw; rw [Seq.sub_mul, h2Inner_sub_left (poly_mul_inH2 he_poly hf) (poly_mul_inH2 hproj_poly hf) (poly_mul_inH2 (hφ_poly j hj) hf)]
        unfold proj; rw [seqFinSum_mul]
        have hproj_inner : h2Inner (seqFinSum (fun i => Seq.mul (Seq.smul (h2Inner (Seq.mul e_next f) (Seq.mul (φ i) f)) (φ i)) f) (m + 1)) (Seq.mul (φ j) f) =
                           h2Inner (Seq.mul e_next f) (Seq.mul (φ j) f) := by
          have hrec : ∀ r, r ≤ m + 1 →
              InH2 (seqFinSum (fun i => Seq.mul (Seq.smul (h2Inner (Seq.mul e_next f) (Seq.mul (φ i) f)) (φ i)) f) r) ∧
              h2Inner (seqFinSum (fun i => Seq.mul (Seq.smul (h2Inner (Seq.mul e_next f) (Seq.mul (φ i) f)) (φ i)) f) r) (Seq.mul (φ j) f) =
              if j < r then h2Inner (Seq.mul e_next f) (Seq.mul (φ j) f) else 0 := by
            intro r hr; induction r with
            | zero =>
              refine ⟨InH2.zero, ?_⟩
              simp only [Nat.not_lt_zero, ↓reduceIte]
              have h0 : Seq.zero = Seq.smul 0 Seq.zero := funext fun _ => (C.zero_mul 0).symm
              change h2Inner Seq.zero _ = 0
              rw [h0, h2Inner_smul_left 0 InH2.zero (poly_mul_inH2 (hφ_poly j hj) hf), C.zero_mul]
            | succ t iht =>
              obtain ⟨ht_in, ht_eq⟩ := iht (by omega)
              have htm : t ≤ m := by omega
              have hterm_mul : Seq.mul (Seq.smul (h2Inner (Seq.mul e_next f) (Seq.mul (φ t) f)) (φ t)) f =
                               Seq.smul (h2Inner (Seq.mul e_next f) (Seq.mul (φ t) f)) (Seq.mul (φ t) f) := by
                funext s; unfold Seq.mul Seq.smul; rw [← finSumC_mul_left]; exact finSumC_congr (s + 1) (fun l _ => C.mul_assoc _ _ _)
              have hterm_in : InH2 (Seq.mul (Seq.smul (h2Inner (Seq.mul e_next f) (Seq.mul (φ t) f)) (φ t)) f) := by
                rw [hterm_mul]; exact (InH2.smul _ (poly_mul_inH2 (hφ_poly t htm) hf)).1
              refine ⟨(InH2.add ht_in hterm_in).1, ?_⟩
              rw [seqFinSum, h2Inner_add_left ht_in hterm_in (poly_mul_inH2 (hφ_poly j hj) hf), ht_eq, hterm_mul,
                  h2Inner_smul_left _ (poly_mul_inH2 (hφ_poly t htm) hf) (poly_mul_inH2 (hφ_poly j hj) hf)]
              by_cases hjt : j = t
              · subst hjt; simp only [Nat.lt_irrefl, Nat.lt_succ_self, ↓reduceIte, C.zero_add]
                rw [h2Inner_self (poly_mul_inH2 (hφ_poly j htm) hf), hφ_norm j htm]; exact C.mul_one _
              · rw [hφ_orth t j htm hj (Ne.symm hjt), C.mul_zero, C.add_zero]
                by_cases hlt : j < t
                · simp only [hlt, show j < t + 1 by omega, ↓reduceIte]
                · simp only [hlt, show ¬(j < t + 1) by omega, ↓reduceIte]
          have h := (hrec (m + 1) (Nat.le_refl _)).2
          simp only [show j < m + 1 by omega, ↓reduceIte] at h; exact h
        rw [hproj_inner, C.sub_self]
      refine ⟨φ', ?_, ?_, ?_, ?_⟩
      · intro j hj; unfold φ'; split
        · rename_i hjm; exact hφ_poly j hjm
        · rename_i hnjm; have : j = m + 1 := by omega
          subst this; exact hφ_next_poly
      · intro j hj; unfold φ'; split
        · rename_i hjm; exact hφ_norm j hjm
        · exact hφ_next_norm
      · intro i j hi hj hij; unfold φ'
        split <;> split
        · rename_i him hjm; exact hφ_orth i j him hjm hij
        · rename_i him hnjm
          have hmul : Seq.mul φ_next f = Seq.smul scale (Seq.mul raw f) := by
            funext r; unfold φ_next Seq.mul Seq.smul; rw [← finSumC_mul_left]; exact finSumC_congr (r + 1) (fun t _ => C.mul_assoc _ _ _)
          rw [hmul, h2Inner_smul_right scale (poly_mul_inH2 (hφ_poly i him) hf) (poly_mul_inH2 hraw_poly hf)]
          have hsym := congrArg C.conj (hraw_orth i him)
          rw [← h2Inner_conj_symm, show C.conj 0 = 0 from C.ext rfl R.neg_zero] at hsym
          rw [hsym, C.mul_zero]
        · rename_i hnim hjm
          have hmul : Seq.mul φ_next f = Seq.smul scale (Seq.mul raw f) := by
            funext r; unfold φ_next Seq.mul Seq.smul; rw [← finSumC_mul_left]; exact finSumC_congr (r + 1) (fun t _ => C.mul_assoc _ _ _)
          rw [hmul, h2Inner_smul_left scale (poly_mul_inH2 hraw_poly hf) (poly_mul_inH2 (hφ_poly j hjm) hf),
              hraw_orth j hjm, C.mul_zero]
        · rename_i hnim hnjm; omega
      · intro p hp
        let a := p (m + 1)
        let p_low : Seq := Seq.sub p (Seq.smul a raw)
        have hp_low : IsPoly m p_low := fun r hr => by
          unfold p_low Seq.sub Seq.smul
          by_cases hrm : r = m + 1
          · subst hrm; rw [hraw_ne, C.mul_one, C.sub_self]
          · rw [hp r (by omega), hraw_poly r (by omega), C.mul_zero, C.sub_self]
        obtain ⟨c_low, hc_low⟩ := hφ_span p_low hp_low
        let c' : Nat → C := fun j => if j ≤ m then c_low j else a * C.ofR (h2Norm (Seq.mul raw f))
        refine ⟨c', ?_⟩
        rw [seqFinSum]
        have hpref : seqFinSum (fun j => Seq.smul (c' j) (φ' j)) (m + 1) =
                     seqFinSum (fun j => Seq.smul (c_low j) (φ j)) (m + 1) := by
          have hcongr : ∀ r, r ≤ m + 1 →
              seqFinSum (fun j => Seq.smul (c' j) (φ' j)) r =
              seqFinSum (fun j => Seq.smul (c_low j) (φ j)) r := by
            intro r hr; induction r with
            | zero => rfl
            | succ t iht =>
              rw [seqFinSum, seqFinSum, iht (by omega)]
              have htm : t ≤ m := by omega
              unfold c' φ'; simp only [htm, ↓reduceIte]
          exact hcongr (m + 1) (Nat.le_refl _)
        rw [hpref, ← hc_low]
        have hlast : Seq.smul (c' (m + 1)) (φ' (m + 1)) = Seq.smul a raw := by
          unfold c' φ' φ_next; simp only [show ¬(m + 1 ≤ m) by omega, ↓reduceIte]
          funext r; unfold Seq.smul; rw [← C.mul_assoc, C.mul_assoc a]
          have hinv : C.ofR (h2Norm (Seq.mul raw f)) * scale = 1 := by
            unfold scale; apply C.ext
            · change h2Norm (Seq.mul raw f) * R.inv (h2Norm (Seq.mul raw f)) - 0 * 0 = 1
              rw [R.zero_mul, R.sub_eq_add_neg, R.neg_zero, R.add_zero]
              exact R.mul_inv_cancel (fun h => hraw_f_pos.2 (by
                have := h2Norm_mul_self (poly_mul_inH2 hraw_poly hf); rw [h, R.zero_mul] at this; exact this))
            · change h2Norm (Seq.mul raw f) * 0 + 0 * R.inv (h2Norm (Seq.mul raw f)) = 0
              rw [R.mul_zero, R.zero_mul, R.add_zero]
          rw [hinv, C.mul_one]
        rw [hlast]; funext r; unfold p_low Seq.add Seq.sub
        rw [C.sub_eq_add_neg, C.add_assoc, C.add_comm (-_), C.add_neg_cancel, C.add_zero]
  obtain ⟨φ, hφ_poly, hφ_norm, hφ_orth, hφ_span⟩ := hgs n
  -- Construct q = ∑_{j=0}^n ⟨1, φ_j f⟩ φ_j
  let q : Seq := seqFinSum (fun j => Seq.smul (h2Inner Seq.one (Seq.mul (φ j) f)) (φ j)) (n + 1)
  have hq_poly : IsPoly n q := seqFinSum_isPoly n _ (fun j hj => fun r hr => by
    unfold Seq.smul; rw [hφ_poly j (by omega) r (by omega), C.mul_zero])
  have hone_in : InH2 Seq.one := IsPoly.inH2 (n := 0) (fun k hk => by unfold Seq.one; simp only [show k ≠ 0 by omega, ↓reduceIte])
  have hq_orth_basis : ∀ j, j ≤ n → h2Inner (Seq.sub (Seq.mul q f) Seq.one) (Seq.mul (φ j) f) = 0 := fun j hj => by
    rw [h2Inner_sub_left (poly_mul_inH2 hq_poly hf) hone_in (poly_mul_inH2 (hφ_poly j hj) hf)]
    unfold q; rw [seqFinSum_mul]
    have hrec : ∀ r, r ≤ n + 1 →
        InH2 (seqFinSum (fun i => Seq.mul (Seq.smul (h2Inner Seq.one (Seq.mul (φ i) f)) (φ i)) f) r) ∧
        h2Inner (seqFinSum (fun i => Seq.mul (Seq.smul (h2Inner Seq.one (Seq.mul (φ i) f)) (φ i)) f) r) (Seq.mul (φ j) f) =
        if j < r then h2Inner Seq.one (Seq.mul (φ j) f) else 0 := by
      intro r hr; induction r with
      | zero =>
        refine ⟨InH2.zero, ?_⟩
        simp only [Nat.not_lt_zero, ↓reduceIte]
        have h0 : Seq.zero = Seq.smul 0 Seq.zero := funext fun _ => (C.zero_mul 0).symm
        change h2Inner Seq.zero _ = 0
        rw [h0, h2Inner_smul_left 0 InH2.zero (poly_mul_inH2 (hφ_poly j hj) hf), C.zero_mul]
      | succ t iht =>
        obtain ⟨ht_in, ht_eq⟩ := iht (by omega)
        have htn : t ≤ n := by omega
        have hterm_mul : Seq.mul (Seq.smul (h2Inner Seq.one (Seq.mul (φ t) f)) (φ t)) f =
                         Seq.smul (h2Inner Seq.one (Seq.mul (φ t) f)) (Seq.mul (φ t) f) := by
          funext s; unfold Seq.mul Seq.smul; rw [← finSumC_mul_left]; exact finSumC_congr (s + 1) (fun l _ => C.mul_assoc _ _ _)
        have hterm_in : InH2 (Seq.mul (Seq.smul (h2Inner Seq.one (Seq.mul (φ t) f)) (φ t)) f) := by
          rw [hterm_mul]; exact (InH2.smul _ (poly_mul_inH2 (hφ_poly t htn) hf)).1
        refine ⟨(InH2.add ht_in hterm_in).1, ?_⟩
        rw [seqFinSum, h2Inner_add_left ht_in hterm_in (poly_mul_inH2 (hφ_poly j hj) hf), ht_eq, hterm_mul,
            h2Inner_smul_left _ (poly_mul_inH2 (hφ_poly t htn) hf) (poly_mul_inH2 (hφ_poly j hj) hf)]
        by_cases hjt : j = t
        · subst hjt; simp only [Nat.lt_irrefl, Nat.lt_succ_self, ↓reduceIte, C.zero_add]
          rw [h2Inner_self (poly_mul_inH2 (hφ_poly j htn) hf), hφ_norm j htn]; exact C.mul_one _
        · rw [hφ_orth t j htn hj (Ne.symm hjt), C.mul_zero, C.add_zero]
          by_cases hlt : j < t
          · simp only [hlt, show j < t + 1 by omega, ↓reduceIte]
          · simp only [hlt, show ¬(j < t + 1) by omega, ↓reduceIte]
    have h := (hrec (n + 1) (Nat.le_refl _)).2
    simp only [show j < n + 1 by omega, ↓reduceIte] at h
    rw [h, C.sub_self]
  have hq_orth : ∀ p : Seq, IsPoly n p → h2Inner (Seq.sub (Seq.mul q f) Seq.one) (Seq.mul p f) = 0 := fun p hp => by
    obtain ⟨c, hc⟩ := hφ_span p hp
    have hpmul : Seq.mul p f = seqFinSum (fun i => Seq.mul (Seq.smul (c i) (φ i)) f) (n + 1) := by
      rw [hc, seqFinSum_mul]
    rw [hpmul]
    have hrec : ∀ r, r ≤ n + 1 →
        InH2 (seqFinSum (fun i => Seq.mul (Seq.smul (c i) (φ i)) f) r) ∧
        h2Inner (Seq.sub (Seq.mul q f) Seq.one) (seqFinSum (fun i => Seq.mul (Seq.smul (c i) (φ i)) f) r) = 0 := by
      intro r hr; induction r with
      | zero =>
        refine ⟨InH2.zero, ?_⟩
        have h0 : Seq.zero = Seq.smul 0 Seq.zero := funext fun _ => (C.zero_mul 0).symm
        change h2Inner _ Seq.zero = 0
        rw [h0, h2Inner_smul_right 0 (InH2.sub (poly_mul_inH2 hq_poly hf) hone_in).1 InH2.zero,
            show C.conj 0 = 0 from C.ext rfl R.neg_zero, C.zero_mul]
      | succ t iht =>
        obtain ⟨ht_in, ht_eq⟩ := iht (by omega)
        have htn : t ≤ n := by omega
        have hterm_mul : Seq.mul (Seq.smul (c t) (φ t)) f = Seq.smul (c t) (Seq.mul (φ t) f) := by
          funext s; unfold Seq.mul Seq.smul; rw [← finSumC_mul_left]; exact finSumC_congr (s + 1) (fun l _ => C.mul_assoc _ _ _)
        have hterm_in : InH2 (Seq.mul (Seq.smul (c t) (φ t)) f) := by
          rw [hterm_mul]; exact (InH2.smul _ (poly_mul_inH2 (hφ_poly t htn) hf)).1
        refine ⟨(InH2.add ht_in hterm_in).1, ?_⟩
        rw [seqFinSum, h2Inner_add_right (InH2.sub (poly_mul_inH2 hq_poly hf) hone_in).1 ht_in hterm_in,
            ht_eq, hterm_mul, h2Inner_smul_right _ (InH2.sub (poly_mul_inH2 hq_poly hf) hone_in).1 (poly_mul_inH2 (hφ_poly t htn) hf),
            hq_orth_basis t htn, C.mul_zero, C.add_zero]
    exact (hrec (n + 1) (Nat.le_refl _)).2
  have hpyth : ∀ p : Seq, IsPoly n p →
      h2NormSq (Seq.sub (Seq.mul p f) Seq.one) =
      h2NormSq (Seq.sub (Seq.mul q f) Seq.one) + h2NormSq (Seq.mul (Seq.sub p q) f) := fun p hp => by
    have hdp : IsPoly n (Seq.sub p q) := fun k hk => by unfold Seq.sub; rw [hp k hk, hq_poly k hk, C.sub_self]
    have heq : Seq.sub (Seq.mul p f) Seq.one = Seq.add (Seq.sub (Seq.mul q f) Seq.one) (Seq.mul (Seq.sub p q) f) := by
      funext k; rw [Seq.sub_mul]
      change Seq.mul p f k - Seq.one k = (Seq.mul q f k - Seq.one k) + (Seq.mul p f k - Seq.mul q f k)
      rw [C.sub_eq_add_neg, C.sub_eq_add_neg, C.sub_eq_add_neg, C.add_comm (Seq.mul q f k),
          C.add_assoc (-Seq.one k), ← C.add_assoc (Seq.mul q f k), C.add_comm (Seq.mul q f k) (Seq.mul p f k),
          C.add_assoc (Seq.mul p f k), C.add_neg_cancel, C.add_zero, C.add_comm]
    rw [heq, h2NormSq_add_eq (InH2.sub (poly_mul_inH2 hq_poly hf) hone_in).1 (poly_mul_inH2 hdp hf),
        hq_orth (Seq.sub p q) hdp]
    change _ + (0 + 0) = _
    rw [R.add_zero, R.add_zero]
  refine ⟨q, ⟨hq_poly, fun p hp => ?_⟩, fun q' hq' => ?_⟩
  · have hdp : IsPoly n (Seq.sub p q) := fun k hk => by unfold Seq.sub; rw [hp k hk, hq_poly k hk, C.sub_self]
    rw [hpyth p hp]
    have := R.add_le_add_left (tsum_nonneg (poly_mul_inH2 hdp hf)) (h2NormSq (Seq.sub (Seq.mul q f) Seq.one))
    rwa [R.add_zero] at this
  · have hle1 := hq'.2 q hq_poly
    have hpy := hpyth q' hq'.1
    have hdp : IsPoly n (Seq.sub q' q) := fun k hk => by unfold Seq.sub; rw [hq'.1 k hk, hq_poly k hk, C.sub_self]
    have h0 : h2NormSq (Seq.mul (Seq.sub q' q) f) = 0 := R.le_antisymm (by
      rw [hpy] at hle1
      have h1 := R.add_le_add_left hle1 (-h2NormSq (Seq.sub (Seq.mul q f) Seq.one))
      rw [← R.add_assoc, R.add_comm (-h2NormSq (Seq.sub (Seq.mul q f) Seq.one)), R.add_neg_cancel, R.zero_add] at h1
      exact h1) (tsum_nonneg (poly_mul_inH2 hdp hf))
    have hsub0 := poly_mul_eq_zero_of_f0_ne hf0 ((h2NormSq_eq_zero (poly_mul_inH2 hdp hf)).mp h0)
    funext k
    have hk : q' k - q k = 0 := congrFun hsub0 k
    have h1 := congrArg (· + q k) hk
    rwa [C.sub_eq_add_neg, C.add_assoc, C.add_comm (-q k), C.add_neg_cancel, C.add_zero, C.zero_add] at h1

/-! ### Theorem 1: Sharpness of Closed Unit Disk (`|z| > 1` for every zero of every OPA in `H^2`) -/

private theorem poly_eq_of_eval_eq (n : Nat) (p q : Seq) (hp : IsPoly n p) (hq : IsPoly n q)
    (heval : ∀ z : C, polyEval n p z = polyEval n q z) : p = q := by
  let d := Seq.sub p q
  have hd_poly : IsPoly n d := fun k hk => by unfold d Seq.sub; rw [hp k hk, hq k hk, C.sub_self]
  have hd_eval : ∀ z : C, polyEval n d z = 0 := fun z => by
    unfold d; rw [polyEval_sub, heval z, C.sub_self]
  have hd_zero : d = Seq.zero := by
    have hrec : ∀ m : Nat, ∀ s : Seq, IsPoly m s → (∀ z : C, polyEval m s z = 0) → s = Seq.zero := by
      intro m; induction m with
      | zero =>
        intro s hs hse; funext k
        cases k with
        | zero =>
          have h0 := hse 0; unfold polyEval at h0; simp only [finSumC, C.zero_add, C.pow, C.mul_one] at h0; exact h0
        | succ r => exact hs (r + 1) (Nat.succ_pos r)
      | succ k ih =>
        intro s hs hse
        -- s 0 = eval s 0 = 0, so s = z * (fun j => s (j + 1))!
        have hs0 : s 0 = 0 := by
          have h0 := hse 0
          unfold polyEval at h0
          have hsplit : ∀ (g : Nat → C) (r : Nat), finSumC g (r + 1) = g 0 + finSumC (fun j => g (j + 1)) r := by
            intro g r; induction r with | zero => simp only [finSumC, C.zero_add, C.add_zero] | succ t iht => rw [finSumC, iht, finSumC, C.add_assoc]
          rw [hsplit _ (k + 1), C.pow, C.mul_one] at h0
          have hrest : finSumC (fun j => s (j + 1) * C.pow 0 (j + 1)) (k + 1) = 0 := by
            have hz : ∀ r, finSumC (fun _ => (0 : C)) r = 0 := by
              intro r; induction r with | zero => rfl | succ t iht => rw [finSumC, iht, C.add_zero]
            rw [finSumC_congr (g := fun _ => (0 : C)) (k + 1) (fun j _ => by rw [C.pow, C.mul_zero, C.mul_zero])]; exact hz (k + 1)
          rwa [hrest, C.add_zero] at h0
        let s' : Seq := fun j => s (j + 1)
        have hs'_poly : IsPoly k s' := fun r hr => hs (r + 1) (by omega)
        have hs'_eval : ∀ z : C, polyEval k s' z = 0 := fun z => by
          have hnonzero : ∀ w : C, w ≠ 0 → polyEval k s' w = 0 := fun w hw => by
            have hse_w := hse w
            have hsplit : ∀ (g : Nat → C) (r : Nat), finSumC g (r + 1) = g 0 + finSumC (fun j => g (j + 1)) r := by
              intro g r; induction r with | zero => simp only [finSumC, C.zero_add, C.add_zero] | succ t iht => rw [finSumC, iht, finSumC, C.add_assoc]
            unfold polyEval at hse_w ⊢
            rw [hsplit _ (k + 1), hs0, C.zero_mul, C.zero_add] at hse_w
            have hfac : finSumC (fun j => s (j + 1) * C.pow w (j + 1)) (k + 1) =
                        finSumC (fun j => s' j * C.pow w j) (k + 1) * w := by
              rw [← finSumC_mul_right]
              exact finSumC_congr (k + 1) (fun j _ => by unfold s'; rw [C.pow, C.mul_assoc])
            rw [hfac] at hse_w
            have hm := congrArg (· * C.inv w) hse_w
            rwa [C.mul_assoc, C.mul_inv_cancel hw, C.mul_one, C.zero_mul] at hm
          by_cases hz0 : z = 0
          · subst hz0
            apply Classical.byContradiction; intro hs'0
            obtain ⟨w, hw_dist, hne⟩ := poly_exists_nonroot_on_interval k s' (by
              have h0 : polyEval k s' 0 = s' 0 := by
                unfold polyEval
                have hsplit : ∀ (g : Nat → C) (r : Nat), finSumC g (r + 1) = g 0 + finSumC (fun j => g (j + 1)) r := by
                  intro g r; induction r with | zero => simp only [finSumC, C.zero_add, C.add_zero] | succ t iht => rw [finSumC, iht, finSumC, C.add_assoc]
                rw [hsplit _ k, C.pow, C.mul_one]
                have hrest : finSumC (fun j => s' (j + 1) * C.pow 0 (j + 1)) k = 0 := by
                  have hz : ∀ r, finSumC (fun _ => (0 : C)) r = 0 := by
                    intro r; induction r with | zero => rfl | succ t iht => rw [finSumC, iht, C.add_zero]
                  rw [finSumC_congr (g := fun _ => (0 : C)) k (fun j _ => by rw [C.pow, C.mul_zero, C.mul_zero])]; exact hz k
                rw [hrest, C.add_zero]
              rwa [← h0]) 1 R.zero_lt_one
            have hw_ne : w ≠ 0 := fun hw0 => by
              rw [hw0, C.sub_eq_add_neg, C.zero_add, C.norm_neg] at hw_dist
              change C.norm (C.ofR 1) < 1 at hw_dist
              rw [C.norm_ofR, R.abs_of_nonneg R.zero_lt_one.1] at hw_dist
              exact hw_dist.2 rfl
            exact hne (hnonzero w hw_ne)
          · exact hnonzero z hz0
        have hs'z := ih s' hs'_poly hs'_eval
        funext r; cases r with | zero => exact hs0 | succ t => exact congrFun hs'z t
    exact hrec n d hd_poly hd_eval
  funext k; have hk : p k - q k = 0 := congrFun hd_zero k
  have h1 := congrArg (· + q k) hk
  rwa [C.sub_eq_add_neg, C.add_assoc, C.add_comm (-q k), C.add_neg_cancel, C.add_zero, C.zero_add] at h1

theorem opa_zeros_outside_closed_disk {f : Seq} (hf : InH2 f) (hf0 : f 0 ≠ 0)
    {n : Nat} {q : Seq} (hq : IsOPA f n q) {z0 : C} (hz0 : polyEval n q z0 = 0) :
    1 < C.norm z0 := by
  have hone_in : InH2 Seq.one := IsPoly.inH2 (n := 0) (fun k hk => by unfold Seq.one; simp only [show k ≠ 0 by omega, ↓reduceIte])
  -- First show q ≠ Seq.zero
  have hq_ne : q ≠ Seq.zero := fun hqz => by
    have horth := opa_orthogonality hf hq Seq.one (fun k hk => by unfold Seq.one; simp only [show k ≠ 0 by omega, ↓reduceIte])
    have hmul0 : Seq.mul q f = Seq.zero := by
      rw [hqz]; funext k; unfold Seq.mul Seq.zero
      have hz : ∀ r, finSumC (fun _ => (0 : C)) r = 0 := by
        intro r; induction r with | zero => rfl | succ t iht => rw [finSumC, iht, C.add_zero]
      rw [finSumC_congr (g := fun _ => (0 : C)) (k + 1) (fun j _ => C.zero_mul _)]; exact hz (k + 1)
    rw [hmul0, Seq.one_mul] at horth
    -- ⟨0 - 1, f⟩ = -⟨1, f⟩ = -conj(f 0) ≠ 0
    have h1f : h2Inner Seq.one f = C.conj (f 0) := by
      apply c_eq_of_approx; intro ε hε
      obtain ⟨N, hN⟩ := h2Inner_approx hone_in hf ε hε
      have hfin : finSumC (fun k => Seq.one k * C.conj (f k)) (N + 1) = C.conj (f 0) := by
        have hsplit : ∀ (g : Nat → C) (r : Nat), finSumC g (r + 1) = g 0 + finSumC (fun j => g (j + 1)) r := by
          intro g r; induction r with | zero => simp only [finSumC, C.zero_add, C.add_zero] | succ t iht => rw [finSumC, iht, finSumC, C.add_assoc]
        rw [hsplit _ N]; unfold Seq.one; simp only [↓reduceIte, C.one_mul]
        have hrest : finSumC (fun j => (if j + 1 = 0 then (1 : C) else 0) * C.conj (f (j + 1))) N = 0 := by
          have hz : ∀ r, finSumC (fun _ => (0 : C)) r = 0 := by
            intro r; induction r with | zero => rfl | succ t iht => rw [finSumC, iht, C.add_zero]
          rw [finSumC_congr (g := fun _ => (0 : C)) N (fun j _ => by simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte, C.zero_mul])]
          exact hz N
        rw [hrest, C.add_zero]
      have h1 := hN (N + 1) (Nat.le_succ N)
      rw [hfin] at h1
      have hcomm : C.norm (h2Inner Seq.one f - C.conj (f 0)) = C.norm (C.conj (f 0) - h2Inner Seq.one f) := by
        rw [← C.norm_neg]; congr 1; rw [C.sub_eq_add_neg, C.sub_eq_add_neg, C.neg_add, C.neg_neg, C.add_comm]
      rwa [hcomm]
    have hsub : Seq.sub Seq.zero Seq.one = Seq.smul (-1) Seq.one := funext fun k => by
      unfold Seq.sub Seq.zero Seq.smul; rw [C.sub_eq_add_neg, C.zero_add, C.neg_mul, C.one_mul]
    rw [hsub, h2Inner_smul_left (-1) hone_in hf, h1f, C.neg_mul, C.one_mul] at horth
    have hc0 : C.conj (f 0) = 0 := by
      have := congrArg (-·) horth; rwa [C.neg_neg, show -(0 : C) = 0 from C.ext R.neg_zero R.neg_zero] at this
    exact hf0 (C.norm_eq_zero.mp (by rw [← C.norm_conj, hc0, C.norm_eq_zero.mpr rfl]))
  cases n with
  | zero =>
    exfalso; apply hq_ne; funext k; cases k with
    | zero => unfold polyEval at hz0; simp only [finSumC, C.zero_add, C.pow, C.mul_one] at hz0; exact hz0
    | succ m => exact hq.1 (m + 1) (Nat.succ_pos m)
  | succ m =>
    obtain ⟨r, hr_poly, hr_fac⟩ := poly_factor_root (m + 1) q z0 hz0
    simp only [Nat.add_sub_cancel] at hr_poly hr_fac
    -- q = Seq.sub (Seq.shift r) (Seq.smul z0 r)
    have hq_eq : q = Seq.sub (Seq.shift r) (Seq.smul z0 r) := by
      apply poly_eq_of_eval_eq (m + 1) q (Seq.sub (Seq.shift r) (Seq.smul z0 r)) hq.1
      · intro k hk; unfold Seq.sub Seq.shift Seq.smul
        cases k with
        | zero => omega
        | succ t => dsimp only; rw [hr_poly t (by omega), hr_poly (t + 1) (by omega), C.mul_zero, C.sub_self]
      · intro z; rw [hr_fac z, polyEval_sub]
        have hsh : polyEval (m + 1) (Seq.shift r) z = z * polyEval m r z := by
          unfold polyEval
          have hsplit : ∀ (g : Nat → C) (k : Nat), finSumC g (k + 1) = g 0 + finSumC (fun j => g (j + 1)) k := by
            intro g k; induction k with | zero => simp only [finSumC, C.zero_add, C.add_zero] | succ t iht => rw [finSumC, iht, finSumC, C.add_assoc]
          rw [hsplit _ (m + 1)]; unfold Seq.shift; rw [C.zero_mul, C.zero_add, ← finSumC_mul_left]
          exact finSumC_congr (m + 1) (fun j _ => by rw [C.pow, C.mul_comm (C.pow z j) z, ← C.mul_assoc, C.mul_comm (r j) z, C.mul_assoc])
        have hsm : polyEval (m + 1) (Seq.smul z0 r) z = z0 * polyEval m r z := by
          rw [polyEval_of_mono (Nat.le_succ m) (fun k hk => by unfold Seq.smul; rw [hr_poly k hk, C.mul_zero])]
          unfold polyEval Seq.smul; rw [← finSumC_mul_left]
          exact finSumC_congr (m + 1) (fun j _ => C.mul_assoc _ _ _)
        rw [hsh, hsm, C.sub_eq_add_neg, C.sub_eq_add_neg, C.right_distrib, C.neg_mul]
    let h := Seq.mul r f
    have hh_in : InH2 h := poly_mul_inH2 hr_poly hf
    have hh_ne : h ≠ Seq.zero := fun hhz => by
      have hrz := poly_mul_eq_zero_of_f0_ne hf0 hhz
      apply hq_ne; rw [hq_eq, hrz]; funext k; cases k <;> (unfold Seq.sub Seq.shift Seq.smul Seq.zero; simp [C.mul_zero, C.sub_self])
    have hh_pos : 0 < h2NormSq h := ⟨tsum_nonneg hh_in, fun h0 => hh_ne ((h2NormSq_eq_zero hh_in).mp h0.symm)⟩
    -- Apply orthogonality to p = Seq.shift r (which has IsPoly (m + 1))
    have hsh_poly : IsPoly (m + 1) (Seq.shift r) := fun k hk => by
      cases k with | zero => omega | succ t => exact hr_poly t (by omega)
    have horth := opa_orthogonality hf hq (Seq.shift r) hsh_poly
    have hsh_mul : Seq.mul (Seq.shift r) f = Seq.shift h := by
      funext k; unfold Seq.mul Seq.shift h
      cases k with
      | zero => simp only [finSumC, C.zero_add, C.zero_mul]
      | succ t =>
        have hsplit : ∀ (g : Nat → C) (d : Nat), finSumC g (d + 1) = g 0 + finSumC (fun j => g (j + 1)) d := by
          intro g d; induction d with | zero => simp only [finSumC, C.zero_add, C.add_zero] | succ s ihs => rw [finSumC, ihs, finSumC, C.add_assoc]
        rw [hsplit _ (t + 1)]; dsimp only; rw [C.zero_mul, C.zero_add]
        exact finSumC_congr (t + 1) (fun j _ => by congr 2; omega)
    have hqf : Seq.mul q f = Seq.sub (Seq.shift h) (Seq.smul z0 h) := by
      rw [hq_eq, Seq.sub_mul, hsh_mul]
      congr 1; funext k; unfold Seq.mul Seq.smul h
      change finSumC (fun j => z0 * r j * f (k - j)) (k + 1) = z0 * finSumC (fun j => r j * f (k - j)) (k + 1)
      rw [← finSumC_mul_left]; exact finSumC_congr (k + 1) (fun j _ => C.mul_assoc _ _ _)
    rw [hqf, hsh_mul, h2Inner_sub_left (InH2.sub (InH2.shift hh_in).1 (InH2.smul z0 hh_in).1).1 hone_in (InH2.shift hh_in).1] at horth
    have h1sh : h2Inner Seq.one (Seq.shift h) = 0 := h2Inner_one_shift hh_in
    rw [h1sh, C.sub_eq_add_neg, show -(0 : C) = 0 from C.ext R.neg_zero R.neg_zero, C.add_zero,
        h2Inner_sub_left (InH2.shift hh_in).1 (InH2.smul z0 hh_in).1 (InH2.shift hh_in).1,
        h2Inner_self (InH2.shift hh_in).1, (InH2.shift hh_in).2,
        h2Inner_smul_left z0 hh_in (InH2.shift hh_in).1] at horth
    have heq_inner : C.ofR (h2NormSq h) = z0 * h2Inner h (Seq.shift h) := by
      have h1 := congrArg (· + z0 * h2Inner h (Seq.shift h)) horth
      rwa [C.sub_eq_add_neg, C.add_assoc, C.add_comm (-_), C.add_neg_cancel, C.add_zero, C.zero_add] at h1
    -- Strict Cauchy-Schwarz: |⟨h, shift h⟩| < ‖h‖^2
    have hstrict_cs : C.norm (h2Inner h (Seq.shift h)) < h2NormSq h := by
      have hle := h2Inner_cauchy_schwarz hh_in (InH2.shift hh_in).1
      have hnorm_sh : h2Norm (Seq.shift h) = h2Norm h := by unfold h2Norm; rw [(InH2.shift hh_in).2]
      rw [hnorm_sh, h2Norm_mul_self hh_in] at hle
      refine ⟨hle, fun heq => ?_⟩
      -- If |⟨h, shift h⟩| = ‖h‖^2, then ‖h - c • shift h‖^2 = 0 where c = ⟨h, shift h⟩ / ‖h‖^2
      let c : C := -(h2Inner h (Seq.shift h) * C.ofR (R.inv (h2NormSq h)))
      have hzero : h2NormSq (Seq.add h (Seq.smul c (Seq.shift h))) = 0 := by
        rw [h2NormSq_add_eq hh_in (InH2.smul c (InH2.shift hh_in).1).1,
            (InH2.smul c (InH2.shift hh_in).1).2, (InH2.shift hh_in).2,
            h2Inner_smul_right c hh_in (InH2.shift hh_in).1]
        have hns : C.normSq (h2Inner h (Seq.shift h)) = h2NormSq h * h2NormSq h := by
          rw [← C.norm_sq, heq]
        have ht1 : (C.conj c * h2Inner h (Seq.shift h)).re = -h2NormSq h := by
          unfold c
          have hconj : C.conj (-(h2Inner h (Seq.shift h) * C.ofR (R.inv (h2NormSq h)))) =
                       -(C.conj (h2Inner h (Seq.shift h)) * C.ofR (R.inv (h2NormSq h))) := by
            apply C.ext
            · change -((h2Inner h (Seq.shift h)).re * R.inv (h2NormSq h) - (h2Inner h (Seq.shift h)).im * 0) =
                     -((h2Inner h (Seq.shift h)).re * R.inv (h2NormSq h) - (-(h2Inner h (Seq.shift h)).im) * 0)
              rw [R.mul_zero, R.mul_zero]
            · change -(-((h2Inner h (Seq.shift h)).re * 0 + (h2Inner h (Seq.shift h)).im * R.inv (h2NormSq h))) =
                     -((h2Inner h (Seq.shift h)).re * 0 + (-(h2Inner h (Seq.shift h)).im) * R.inv (h2NormSq h))
              rw [R.mul_zero, R.zero_add, R.zero_add, R.neg_mul, R.neg_neg]
          rw [hconj, C.neg_mul, C.mul_comm (C.conj _), C.mul_assoc, C.mul_comm (C.conj _), C.mul_conj_self]
          change -(R.inv (h2NormSq h) * C.normSq (h2Inner h (Seq.shift h)) - 0 * 0) = _
          rw [R.zero_mul, R.sub_eq_add_neg, R.neg_zero, R.add_zero, hns, ← R.mul_assoc,
              R.mul_comm (R.inv _), R.mul_inv_cancel hh_pos.2.symm, R.one_mul]
        have ht2 : C.normSq c * h2NormSq h = h2NormSq h := by
          unfold c; rw [← C.norm_sq, C.norm_neg, C.norm_mul, C.norm_ofR,
                        R.abs_of_nonneg (R.inv_pos hh_pos).1, heq, R.mul_inv_cancel hh_pos.2.symm, R.one_mul, R.one_mul]
        rw [ht1, ht2, R.add_assoc (h2NormSq h), ← R.add_assoc (h2NormSq h) (-h2NormSq h),
            R.add_neg_cancel, R.zero_add, R.add_neg_cancel]
      have heq_seq := (h2NormSq_eq_zero (InH2.add hh_in (InH2.smul c (InH2.shift hh_in).1).1).1).mp hzero
      -- By induction on k, h k = 0 for all k!
      have hall0 : ∀ k, h k = 0 := by
        intro k; induction k with
        | zero =>
          have h0 := congrFun heq_seq 0; unfold Seq.add Seq.smul Seq.shift Seq.zero at h0
          rwa [C.mul_zero, C.add_zero] at h0
        | succ t iht =>
          have ht := congrFun heq_seq (t + 1); unfold Seq.add Seq.smul Seq.shift Seq.zero at ht
          dsimp only at ht; rwa [iht, C.mul_zero, C.add_zero] at ht
      exact hh_ne (funext hall0)
    -- Now take norms of heq_inner: ‖h‖^2 = |z0| * |⟨h, shift h⟩| < |z0| * ‖h‖^2 ⇒ 1 < |z0|
    have hnorm_eq : h2NormSq h = C.norm z0 * C.norm (h2Inner h (Seq.shift h)) := by
      have h1 := congrArg C.norm heq_inner
      rwa [C.norm_ofR, R.abs_of_nonneg hh_pos.1, C.norm_mul] at h1
    have hz0_pos : 0 < C.norm z0 := by
      refine ⟨C.norm_nonneg z0, fun h0 => ?_⟩
      rw [← h0, R.zero_mul] at hnorm_eq; exact hh_pos.2 hnorm_eq.symm
    have hlt := R.mul_lt_mul_of_pos_left hstrict_cs hz0_pos
    rw [← hnorm_eq] at hlt
    have hm := R.mul_lt_mul_of_pos_right hlt (R.inv_pos hh_pos)
    rwa [R.mul_inv_cancel hh_pos.2.symm, R.mul_assoc, R.mul_inv_cancel hh_pos.2.symm, R.mul_one] at hm

/-! ## Section 7: Resolution of Bénéteau–Centner (arXiv:2102.01725) Open Question 2 -/

/-! ### 7.1 Enumeration of Rational Open Balls in `{z ∈ C : |z| > 1}` -/

private def natUnpair (k : Nat) : Nat × Nat :=
  let rec go (fuel rem row : Nat) : Nat × Nat :=
    match fuel with
    | 0 => (0, 0)
    | fuel' + 1 =>
      if rem ≤ row then (rem, row - rem)
      else go fuel' (rem - (row + 1)) (row + 1)
  go (k + 1) k 0

private theorem natUnpair_surj (a b : Nat) : ∃ k : Nat, natUnpair k = (a, b) := by
  let row := a + b
  let k := row * (row + 1) / 2 + a
  refine ⟨k, ?_⟩
  have hgen : ∀ (d : Nat) (s fuel rem : Nat),
      rem = (s + d) * (s + d + 1) / 2 - s * (s + 1) / 2 + a →
      a ≤ s + d → d + 1 ≤ fuel →
      natUnpair.go fuel rem s = (a, s + d - a) := by
    intro d; induction d with
    | zero =>
      intro s fuel rem hrem ha hfuel
      cases fuel with
      | zero => omega
      | succ f =>
        simp only [natUnpair.go]
        have hrem' : rem = a := by simp only [Nat.add_zero, Nat.sub_self, Nat.zero_add] at hrem; exact hrem
        rw [Nat.add_zero] at ha; rw [hrem']; simp only [Nat.add_zero, ha, ↓reduceIte]
    | succ d' ih =>
      intro s fuel rem hrem ha hfuel
      cases fuel with
      | zero => omega
      | succ f =>
        simp only [natUnpair.go]
        have htri_s : (s + 1) * (s + 1 + 1) / 2 = s * (s + 1) / 2 + (s + 1) := by
          have h1 : (s + 1) * (s + 1 + 1) = s * (s + 1) + 2 * (s + 1) := by grind
          rw [h1, Nat.add_mul_div_left _ _ (by omega)]
        have hmono : s * (s + 1) / 2 + (s + 1) ≤ (s + (d' + 1)) * (s + (d' + 1) + 1) / 2 := by
          have hle : (s + 1) * (s + 1 + 1) ≤ (s + (d' + 1)) * (s + (d' + 1) + 1) :=
            Nat.mul_le_mul (by omega) (by omega)
          have := Nat.div_le_div_right (c := 2) hle; omega
        have hgt : ¬(rem ≤ s) := by omega
        simp only [hgt, ↓reduceIte]
        have heq := ih (s + 1) f (rem - (s + 1)) (by
          have e : s + 1 + d' = s + (d' + 1) := by omega
          rw [e]; omega) (by omega) (by omega)
        rwa [show s + 1 + d' = s + (d' + 1) by omega] at heq
  have hrow_le_k : row ≤ k := by
    have h1 : row * (row + 1) / 2 ≥ row := by
      cases row with
      | zero => omega
      | succ r =>
        have : 2 * (r + 1) ≤ (r + 1) * (r + 1 + 1) := by grind
        omega
    omega
  have hres := hgen row 0 (k + 1) k (by simp [k, row]) (by omega) (by omega)
  simp only [Nat.zero_add, show row - a = b by omega] at hres
  exact hres

private def natToInt (n : Nat) : Int :=
  if n % 2 = 0 then ((n / 2 : Nat) : Int) else -(((n / 2 + 1 : Nat) : Int))

private theorem natToInt_surj (z : Int) : ∃ n : Nat, natToInt n = z := by
  by_cases h : 0 ≤ z
  · refine ⟨2 * z.toNat, ?_⟩; unfold natToInt; simp; omega
  · refine ⟨2 * (-z).toNat - 1, ?_⟩; unfold natToInt
    have hpos : 1 ≤ (-z).toNat := by omega
    have hmod : (2 * (-z).toNat - 1) % 2 = 1 := by omega
    simp only [hmod, show (1 : Nat) ≠ 0 by omega, ↓reduceIte]; omega

private def natToQ (n : Nat) : Q :=
  let (a, b) := natUnpair n
  Q.mk (natToInt a) ((b + 1 : Nat) : Int) (by omega)

private theorem natToQ_surj (q : Q) : ∃ n : Nat, natToQ n = q := by
  refine Quotient.inductionOn q fun x => ?_
  obtain ⟨a, ha⟩ := natToInt_surj x.num
  have hd : 0 < x.den := x.den_pos
  let b : Nat := x.den.toNat - 1
  obtain ⟨n, hn⟩ := natUnpair_surj a b
  refine ⟨n, ?_⟩
  unfold natToQ; rw [hn]; dsimp only; rw [ha]
  exact Quotient.sound (show QPre.equiv _ _ by
    unfold QPre.equiv; dsimp; have : ((b + 1 : Nat) : Int) = x.den := by omega
    rw [← this]; simp [Int.natCast_add])

private noncomputable def targetBall (k : Nat) : C × R :=
  let (n1, n23) := natUnpair k
  let (n2, n3) := natUnpair n23
  let z : C := ⟨R.ofQ (natToQ n1), R.ofQ (natToQ n2)⟩
  let e : R := R.ofQ (natToQ n3)
  haveI := Classical.propDecidable (1 < C.norm z ∧ 0 < e)
  if 1 < C.norm z ∧ 0 < e then (z, e) else (⟨2, 0⟩, 1 / 2)

private theorem targetBall_valid (k : Nat) : 1 < C.norm (targetBall k).1 ∧ 0 < (targetBall k).2 := by
  unfold targetBall; dsimp only; split
  · assumption
  · refine ⟨?_, R.half_pos R.zero_lt_one⟩
    change 1 < C.norm (C.ofR 2)
    rw [C.norm_ofR, R.abs_of_nonneg R.zero_lt_two.1]
    exact R.ofQ_lt.mpr (by
      rw [Q.lt_iff_le_not_le]
      exact ⟨by change QPre.le ⟨1, 1, _⟩ ⟨2, 1, _⟩; unfold QPre.le; dsimp; omega,
             fun h => by change QPre.le ⟨2, 1, _⟩ ⟨1, 1, _⟩ at h; unfold QPre.le at h; dsimp at h; omega⟩)

private theorem targetBall_dense (z0 : C) (hz0 : 1 < C.norm z0) {ε : R} (hε : 0 < ε) :
    ∃ k : Nat, ∀ z : C, C.norm (z - (targetBall k).1) < (targetBall k).2 → C.norm (z - z0) < ε := by
  have hgap : 0 < C.norm z0 - 1 := by
    rw [R.lt_iff_le_not_le]; refine ⟨R.sub_nonneg.mpr hz0.1, fun hle => ?_⟩
    have := R.add_le_add_right hle 1
    rw [R.zero_add, R.sub_eq_add_neg, R.add_assoc, R.add_comm (-1), R.add_neg_cancel, R.add_zero] at this
    exact R.not_le_of_lt hz0 this
  let η := R.min (ε / 2) (C.norm z0 - 1) / 4
  have hη : 0 < η := R.mul_pos (R.lt_min (R.half_pos hε) hgap) (R.inv_pos r_zero_lt_four)
  have h4η : η + η + (η + η) = R.min (ε / 2) (C.norm z0 - 1) := by
    have h2 : (2 : R) = 1 + 1 := by
      change R.ofQ 2 = R.ofQ 1 + R.ofQ 1; rw [← R.ofQ_add]
      exact congrArg R.ofQ (Quotient.sound (show QPre.equiv _ _ by unfold QPre.equiv QPre.add; dsimp))
    have h4 : 4 * η = R.min (ε / 2) (C.norm z0 - 1) := by
      change 4 * (R.min (ε / 2) (C.norm z0 - 1) * R.inv 4) = _
      rw [R.mul_comm _ (R.inv 4), ← R.mul_assoc, R.mul_inv_cancel r_zero_lt_four.2.symm, R.one_mul]
    rw [← h4, ← r_two_plus_two, R.right_distrib, h2, R.right_distrib, R.one_mul]
  obtain ⟨qx, hqx1, hqx2⟩ := R.exists_rat_between (x := z0.re - η) (y := z0.re + η) (by
    have h1 : z0.re - η < z0.re := by
      have := R.add_lt_add_left hη (z0.re - η)
      rwa [R.add_zero, R.sub_eq_add_neg, R.add_assoc, R.add_comm (-η), R.add_neg_cancel, R.add_zero] at this
    have h2 : z0.re < z0.re + η := by have := R.add_lt_add_left hη z0.re; rwa [R.add_zero] at this
    exact R.lt_trans h1 h2)
  obtain ⟨qy, hqy1, hqy2⟩ := R.exists_rat_between (x := z0.im - η) (y := z0.im + η) (by
    have h1 : z0.im - η < z0.im := by
      have := R.add_lt_add_left hη (z0.im - η)
      rwa [R.add_zero, R.sub_eq_add_neg, R.add_assoc, R.add_comm (-η), R.add_neg_cancel, R.add_zero] at this
    have h2 : z0.im < z0.im + η := by have := R.add_lt_add_left hη z0.im; rwa [R.add_zero] at this
    exact R.lt_trans h1 h2)
  obtain ⟨qe, hqe1, hqe2⟩ := R.exists_rat_between (x := 0) (y := ε / 2) (R.half_pos hε)
  obtain ⟨n1, hn1⟩ := natToQ_surj qx
  obtain ⟨n2, hn2⟩ := natToQ_surj qy
  obtain ⟨n3, hn3⟩ := natToQ_surj qe
  obtain ⟨n23, hn23⟩ := natUnpair_surj n2 n3
  obtain ⟨k, hk⟩ := natUnpair_surj n1 n23
  let zk : C := ⟨R.ofQ qx, R.ofQ qy⟩
  have hdist_zk : C.norm (zk - z0) < η + η := by
    have htri : C.norm (zk - z0) ≤ R.abs (R.ofQ qx - z0.re) + R.abs (R.ofQ qy - z0.im) := by
      have hd : zk - z0 = C.ofR (R.ofQ qx - z0.re) + ⟨0, R.ofQ qy - z0.im⟩ :=
        C.ext (R.add_zero _).symm (R.zero_add _).symm
      have ha := C.norm_add (C.ofR (R.ofQ qx - z0.re)) ⟨0, R.ofQ qy - z0.im⟩
      have hbi : C.norm ⟨0, R.ofQ qy - z0.im⟩ = R.abs (R.ofQ qy - z0.im) := by
        unfold C.norm C.normSq; dsimp only; rw [R.zero_mul, R.zero_add]
        have hsq : R.abs (R.ofQ qy - z0.im) * R.abs (R.ofQ qy - z0.im) = (R.ofQ qy - z0.im) * (R.ofQ qy - z0.im) := by
          rw [← R.abs_mul, R.abs_of_nonneg (R.sq_nonneg _)]
        rw [← hsq, R.sqrt_sq (R.abs_nonneg _)]
      rw [C.norm_ofR, hbi, ← hd] at ha; exact ha
    have hx_lt : R.abs (R.ofQ qx - z0.re) < η := by
      unfold R.abs; split
      · have := R.add_lt_add_right hqx2 (-z0.re)
        rwa [R.add_comm z0.re η, R.add_assoc, R.add_neg_cancel, R.add_zero] at this
      · have h1 := R.add_lt_add_right hqx1 (-z0.re)
        rw [R.sub_eq_add_neg, R.add_comm z0.re (-η), R.add_assoc, R.add_neg_cancel, R.add_zero, ← R.sub_eq_add_neg] at h1
        have h2 : -(R.ofQ qx - z0.re) < η := by
          have := R.add_lt_add_left h1 (η - (R.ofQ qx - z0.re))
          have eL : η - (R.ofQ qx - z0.re) + -η = -(R.ofQ qx - z0.re) := by
            rw [R.sub_eq_add_neg, R.add_comm η, R.add_assoc, R.add_neg_cancel, R.add_zero]
          have eR : η - (R.ofQ qx - z0.re) + (R.ofQ qx - z0.re) = η := by
            rw [R.sub_eq_add_neg, R.add_assoc, R.add_comm (-(R.ofQ qx - z0.re)), R.add_neg_cancel, R.add_zero]
          rwa [eL, eR] at this
        exact h2
    have hy_lt : R.abs (R.ofQ qy - z0.im) < η := by
      unfold R.abs; split
      · have := R.add_lt_add_right hqy2 (-z0.im)
        rwa [R.add_comm z0.im η, R.add_assoc, R.add_neg_cancel, R.add_zero] at this
      · have h1 := R.add_lt_add_right hqy1 (-z0.im)
        rw [R.sub_eq_add_neg, R.add_comm z0.im (-η), R.add_assoc, R.add_neg_cancel, R.add_zero, ← R.sub_eq_add_neg] at h1
        have := R.add_lt_add_left h1 (η - (R.ofQ qy - z0.im))
        have eL : η - (R.ofQ qy - z0.im) + -η = -(R.ofQ qy - z0.im) := by
          rw [R.sub_eq_add_neg, R.add_comm η, R.add_assoc, R.add_neg_cancel, R.add_zero]
        have eR : η - (R.ofQ qy - z0.im) + (R.ofQ qy - z0.im) = η := by
          rw [R.sub_eq_add_neg, R.add_assoc, R.add_comm (-(R.ofQ qy - z0.im)), R.add_neg_cancel, R.add_zero]
        rwa [eL, eR] at this
    exact R.lt_of_le_of_lt htri (R.lt_trans (R.add_lt_add_right hx_lt _) (R.add_lt_add_left hy_lt _))
  have h2η_le : η + η < R.min (ε / 2) (C.norm z0 - 1) := by
    rw [← h4η]
    have hpos : 0 < η + η := R.lt_trans hη (by have := R.add_lt_add_left hη η; rwa [R.add_zero] at this)
    have := R.add_lt_add_left hpos (η + η); rwa [R.add_zero] at this
  have hzk_gt1 : 1 < C.norm zk := by
    have h1 := C.norm_sub_ge z0 zk
    have hcomm : C.norm (z0 - zk) = C.norm (zk - z0) := by
      rw [← C.norm_neg]; congr 1; rw [C.sub_eq_add_neg, C.sub_eq_add_neg, C.neg_add, C.neg_neg, C.add_comm]
    rw [hcomm] at h1
    have h2 : C.norm z0 - C.norm zk < C.norm z0 - 1 :=
      R.lt_of_le_of_lt h1 (R.lt_of_lt_of_le (R.lt_trans hdist_zk h2η_le) (R.min_le_right _ _))
    have h3 := R.add_lt_add_left h2 (-C.norm z0)
    rw [R.sub_eq_add_neg, R.sub_eq_add_neg, ← R.add_assoc, R.add_comm (-C.norm z0), R.add_neg_cancel, R.zero_add,
        ← R.add_assoc, R.add_comm (-C.norm z0), R.add_neg_cancel, R.zero_add] at h3
    have h4 := R.add_lt_add_left h3 (1 + C.norm zk)
    have eL : 1 + C.norm zk + -C.norm zk = 1 := by rw [R.add_assoc, R.add_neg_cancel, R.add_zero]
    have eR : 1 + C.norm zk + -1 = C.norm zk := by rw [R.add_comm 1, R.add_assoc, R.add_neg_cancel, R.add_zero]
    rwa [eL, eR] at h4
  have htb : targetBall k = (zk, R.ofQ qe) := by
    unfold targetBall; rw [hk]; dsimp only; rw [hn23]; dsimp only; rw [hn1, hn2, hn3]
    split
    · rfl
    · rename_i h; exact absurd ⟨hzk_gt1, hqe1⟩ h
  refine ⟨k, fun z hz => ?_⟩
  rw [htb] at hz; dsimp only at hz
  have e : z - z0 = (z - zk) + (zk - z0) := by
    rw [C.sub_eq_add_neg, C.sub_eq_add_neg, C.sub_eq_add_neg, C.add_assoc,
        ← C.add_assoc (-zk) zk, C.add_comm (-zk) zk, C.add_neg_cancel, C.zero_add]
  rw [e]
  have h1 := C.norm_add (z - zk) (zk - z0)
  have h2 : C.norm (z - zk) < ε / 2 := R.lt_trans hz hqe2
  have h3 : C.norm (zk - z0) < ε / 2 := R.lt_of_lt_of_le (R.lt_trans hdist_zk h2η_le) (R.min_le_left _ _)
  have hsum := R.lt_trans (R.add_lt_add_right h2 _) (R.add_lt_add_left h3 _)
  rw [R.half_add_half] at hsum
  exact R.lt_of_le_of_lt h1 hsum

/-! ### 7.2 Recursive Sparse-Series Construction -/

private structure StepData where
  deg : Nat
  coeff : C
  poly : Seq
  budget : R
  w : C
  δ : R

private def addMonomial (S : Seq) (n : Nat) (c : C) : Seq :=
  fun k => if k = n then S k + c else S k

private theorem addMonomial_poly {m n : Nat} {S : Seq} (hmn : m < n) (hS : IsPoly m S) (c : C) :
    IsPoly n (addMonomial S n c) := fun k hk => by
  unfold addMonomial; simp only [show k ≠ n by omega, ↓reduceIte]; exact hS k (by omega)

private theorem addMonomial_eval {m n : Nat} {S : Seq} (hmn : m < n) (hS : IsPoly m S) (c z : C) :
    polyEval n (addMonomial S n c) z = polyEval m S z + c * C.pow z n := by
  unfold polyEval
  cases n with
  | zero => omega
  | succ r =>
    rw [finSumC]
    have hlast : addMonomial S (r + 1) c (r + 1) = c := by
      unfold addMonomial; simp only [↓reduceIte, hS (r + 1) (by omega), C.zero_add]
    rw [hlast]
    have hpref : finSumC (fun j => addMonomial S (r + 1) c j * C.pow z j) (r + 1) = polyEval r S z := by
      unfold polyEval; exact finSumC_congr (r + 1) (fun j hj => by
        unfold addMonomial; simp only [show j ≠ r + 1 by omega, ↓reduceIte])
    rw [hpref, polyEval_of_mono (by omega) hS z]; rfl

private theorem addMonomial_deriv {m n : Nat} {S : Seq} (hmn : m < n) (hS : IsPoly m S) (c z : C) :
    polyDerivEval n (addMonomial S n c) z = polyDerivEval m S z + C.ofNat n * c * C.pow z (n - 1) := by
  unfold polyDerivEval
  cases n with
  | zero => omega
  | succ r =>
    simp only [Nat.add_sub_cancel]
    rw [finSumC]
    have hlast : addMonomial S (r + 1) c (r + 1) = c := by
      unfold addMonomial; simp only [↓reduceIte, hS (r + 1) (by omega), C.zero_add]
    rw [hlast]
    have hpref : finSumC (fun j => C.ofNat (j + 1) * addMonomial S (r + 1) c (j + 1) * C.pow z j) r = polyDerivEval r S z := by
      unfold polyDerivEval; exact finSumC_congr r (fun j hj => by
        unfold addMonomial; simp only [show j + 1 ≠ r + 1 by omega, ↓reduceIte])
    rw [hpref, polyDerivEval_of_mono (by omega) hS z]; rfl

private theorem step_exists (nPrev : Nat) (SPrev : Seq) (hSPrev_poly : IsPoly nPrev SPrev)
    (hSPrev0 : SPrev 0 = 1) (B : R) (hB : 0 < B) (zk : C) (hzk : 1 < C.norm zk) (ek : R) (hek : 0 < ek) :
    ∃ st : StepData,
      nPrev < st.deg ∧
      st.poly = addMonomial SPrev st.deg st.coeff ∧
      IsPoly st.deg st.poly ∧
      st.poly 0 = 1 ∧
      C.norm st.coeff ≤ B / 2 ∧
      0 < st.budget ∧
      st.budget ≤ B / 2 ∧
      0 < st.δ ∧
      (∀ z : C, InSquare ⟨st.w.re - st.δ, st.w.re + st.δ, st.w.im - st.δ, st.w.im + st.δ⟩ z →
        C.norm (z - zk) < ek) ∧
      polyEval st.deg st.poly st.w = 0 ∧
      (∀ z : C, InSquare ⟨st.w.re - st.δ, st.w.re + st.δ, st.w.im - st.δ, st.w.im + st.δ⟩ z →
        (z.re = st.w.re - st.δ ∨ z.re = st.w.re + st.δ ∨ z.im = st.w.im - st.δ ∨ z.im = st.w.im + st.δ) →
        st.δ / 2 ≤ C.norm (polyEval st.deg st.poly z)) ∧
      (∀ z : C, InSquare ⟨st.w.re - st.δ, st.w.re + st.δ, st.w.im - st.δ, st.w.im + st.δ⟩ z →
        1 / 2 ≤ C.norm (polyDerivEval st.deg st.poly z)) ∧
      (∀ z : C, InSquare ⟨st.w.re - st.δ, st.w.re + st.δ, st.w.im - st.δ, st.w.im + st.δ⟩ z →
        ∀ p : Seq, IsPoly st.deg p → h2Norm p ≤ R.ofNat 6 * st.budget →
          C.norm (polyEval st.deg p z) < st.δ / 4 ∧ C.norm (polyDerivEval st.deg p z) < 1 / 4) := by
  have hgap : 0 < C.norm zk - 1 := by
    rw [R.lt_iff_le_not_le]; refine ⟨R.sub_nonneg.mpr hzk.1, fun hle => ?_⟩
    have := R.add_le_add_right hle 1
    rw [R.zero_add, R.sub_eq_add_neg, R.add_assoc, R.add_comm (-1), R.add_neg_cancel, R.add_zero] at this
    exact R.not_le_of_lt hzk this
  let r := R.min (ek / 2) ((C.norm zk - 1) / 2)
  have hr : 0 < r := R.lt_min (R.half_pos hek) (R.half_pos hgap)
  have hSPrev0_ne : SPrev 0 ≠ 0 := fun h0 => R.zero_lt_one.2 (congrArg C.re (hSPrev0.symm.trans h0)).symm
  obtain ⟨w, hw_dist, hw_ne⟩ := poly_exists_nonroot_on_interval nPrev SPrev hSPrev0_ne zk hr
  have hw_gt1 : 1 < C.norm w := by
    have h1 := C.norm_sub_ge zk w
    have hcomm : C.norm (zk - w) = C.norm (w - zk) := by
      rw [← C.norm_neg]; congr 1; rw [C.sub_eq_add_neg, C.sub_eq_add_neg, C.neg_add, C.neg_neg, C.add_comm]
    rw [hcomm] at h1
    have hr_lt : r < C.norm zk - 1 := R.lt_of_le_of_lt (R.min_le_right _ _) (by
      have := R.add_lt_add_left (R.half_pos hgap) ((C.norm zk - 1) / 2); rwa [R.add_zero, R.half_add_half] at this)
    have h2 : C.norm zk - C.norm w < C.norm zk - 1 := R.lt_of_le_of_lt h1 (R.lt_trans hw_dist hr_lt)
    have h3 := R.add_lt_add_left h2 (-C.norm zk)
    rw [R.sub_eq_add_neg, R.sub_eq_add_neg, ← R.add_assoc, R.add_comm (-C.norm zk), R.add_neg_cancel, R.zero_add,
        ← R.add_assoc, R.add_comm (-C.norm zk), R.add_neg_cancel, R.zero_add] at h3
    have h4 := R.add_lt_add_left h3 (1 + C.norm w)
    have eL : 1 + C.norm w + -C.norm w = 1 := by rw [R.add_assoc, R.add_neg_cancel, R.add_zero]
    have eR : 1 + C.norm w + -1 = C.norm w := by rw [R.add_comm 1, R.add_assoc, R.add_neg_cancel, R.add_zero]
    rwa [eL, eR] at h4
  have hw_pos : 0 < C.norm w := R.lt_trans R.zero_lt_one hw_gt1
  have hw_ne0 : w ≠ 0 := fun h0 => hw_pos.2 (by rw [h0, C.norm_eq_zero.mpr rfl])
  -- Choose n > nPrev large enough for both |c| ≤ B/2 and |S'(w)| ≥ 1
  have hval_pos : 0 < C.norm (polyEval nPrev SPrev w) := C.norm_pos hw_ne
  obtain ⟨N1, hN1⟩ := R.exists_pow_gt hw_gt1 (C.norm (polyEval nPrev SPrev w) * R.inv (B / 2))
  obtain ⟨N2, hN2⟩ := R.exists_nat_gt ((C.norm (polyDerivEval nPrev SPrev w) + 1) * C.norm w * R.inv (C.norm (polyEval nPrev SPrev w)))
  let n := max (nPrev + 1) (max N1 N2)
  have hn_gt : nPrev < n := by have := Nat.le_max_left (nPrev + 1) (max N1 N2); omega
  let c : C := -(polyEval nPrev SPrev w * C.inv (C.pow w n))
  let S : Seq := addMonomial SPrev n c
  have hS_poly : IsPoly n S := addMonomial_poly hn_gt hSPrev_poly c
  have hS0 : S 0 = 1 := by unfold S addMonomial; simp only [show (0 : Nat) ≠ n by omega, ↓reduceIte]; exact hSPrev0
  have hc_le : C.norm c ≤ B / 2 := by
    unfold c; rw [C.norm_neg, C.norm_mul]
    have hpow_pos : 0 < R.pow (C.norm w) n := R.pow_pos hw_pos n
    have hinv_norm : C.norm (C.inv (C.pow w n)) = R.inv (R.pow (C.norm w) n) := by
      have hne := C.pow_ne_zero hw_ne0 n
      have h1 : C.norm (C.pow w n) * C.norm (C.inv (C.pow w n)) = 1 := by
        rw [← C.norm_mul, C.mul_inv_cancel hne]
        change C.norm (C.ofR 1) = 1; rw [C.norm_ofR, R.abs_of_nonneg R.zero_lt_one.1]
      rw [C.norm_pow] at h1
      have h2 := congrArg (R.inv (R.pow (C.norm w) n) * ·) h1
      rwa [← R.mul_assoc, R.mul_comm (R.inv _), R.mul_inv_cancel hpow_pos.2.symm, R.one_mul, R.mul_one] at h2
    rw [hinv_norm]
    have hpow_gt : C.norm (polyEval nPrev SPrev w) * R.inv (B / 2) < R.pow (C.norm w) n :=
      R.lt_of_lt_of_le hN1 (R.pow_mono_exp hw_gt1.1 (Nat.le_trans (Nat.le_max_left N1 N2) (Nat.le_max_right _ _)))
    have hm := R.mul_lt_mul_of_pos_right hpow_gt (R.mul_pos (R.half_pos hB) (R.inv_pos hpow_pos))
    have eL : C.norm (polyEval nPrev SPrev w) * R.inv (B / 2) * ((B / 2) * R.inv (R.pow (C.norm w) n)) =
              C.norm (polyEval nPrev SPrev w) * R.inv (R.pow (C.norm w) n) := by
      rw [R.mul_assoc, ← R.mul_assoc (R.inv (B / 2)), R.mul_comm (R.inv (B / 2)),
          R.mul_inv_cancel (R.half_pos hB).2.symm, R.one_mul]
    have eR : R.pow (C.norm w) n * ((B / 2) * R.inv (R.pow (C.norm w) n)) = B / 2 := by
      rw [R.mul_comm (B / 2), ← R.mul_assoc, R.mul_inv_cancel hpow_pos.2.symm, R.one_mul]
    rw [eL, eR] at hm; exact hm.1
  have hSw : polyEval n S w = 0 := by
    unfold S; rw [addMonomial_eval hn_gt hSPrev_poly c w]
    unfold c; rw [C.neg_mul, C.mul_assoc, C.mul_comm (C.inv _), C.mul_inv_cancel (C.pow_ne_zero hw_ne0 n),
                  C.mul_one, C.add_neg_cancel]
  have hSdw : 1 ≤ C.norm (polyDerivEval n S w) := by
    unfold S; rw [addMonomial_deriv hn_gt hSPrev_poly c w]
    -- C.ofNat n * c * w^(n-1) = -(C.ofNat n * SPrev(w) * w⁻¹)
    have hterm : C.ofNat n * c * C.pow w (n - 1) = -(C.ofNat n * polyEval nPrev SPrev w * C.inv w) := by
      unfold c
      have hwn : C.pow w n = C.pow w (n - 1) * w := by
        have hpos : 0 < n := by omega
        cases h : n with
        | zero => omega
        | succ m => simp only [Nat.add_sub_cancel]; rfl
      have hinv_eq : C.inv (C.pow w n) * C.pow w (n - 1) = C.inv w := by
        have h1 : C.pow w n * (C.inv (C.pow w n) * C.pow w (n - 1)) = C.pow w (n - 1) := by
          rw [← C.mul_assoc, C.mul_inv_cancel (C.pow_ne_zero hw_ne0 n), C.one_mul]
        have h1' : (C.pow w (n - 1) * w) * (C.inv (C.pow w n) * C.pow w (n - 1)) = C.pow w (n - 1) := by
          rw [← hwn]; exact h1
        rw [C.mul_assoc (C.pow w (n - 1)) w] at h1'
        have h2 := congrArg (C.inv (C.pow w (n - 1)) * ·) h1'
        rw [← C.mul_assoc, C.mul_comm (C.inv _), C.mul_inv_cancel (C.pow_ne_zero hw_ne0 (n - 1)), C.one_mul] at h2
        have h3 := congrArg (C.inv w * ·) h2
        rwa [← C.mul_assoc, C.mul_comm (C.inv w) w, C.mul_inv_cancel hw_ne0, C.one_mul, C.mul_one] at h3
      rw [C.mul_neg, C.neg_mul, C.mul_assoc (C.ofNat n), C.mul_assoc (C.ofNat n), C.mul_assoc (polyEval nPrev SPrev w), hinv_eq,
          ← C.mul_assoc (C.ofNat n)]
    rw [hterm]
    have hsub := C.norm_sub_ge (C.ofNat n * polyEval nPrev SPrev w * C.inv w) (polyDerivEval nPrev SPrev w)
    have hcomm : C.norm (polyDerivEval nPrev SPrev w + -(C.ofNat n * polyEval nPrev SPrev w * C.inv w)) =
                 C.norm (C.ofNat n * polyEval nPrev SPrev w * C.inv w - polyDerivEval nPrev SPrev w) := by
      rw [← C.norm_neg]; congr 1; rw [C.sub_eq_add_neg, C.neg_add, C.neg_neg, C.add_comm]
    rw [hcomm]
    have hbig : C.norm (polyDerivEval nPrev SPrev w) + 1 ≤ C.norm (C.ofNat n * polyEval nPrev SPrev w * C.inv w) := by
      rw [C.norm_mul, C.norm_mul]
      have hcn : C.norm (C.ofNat n) = R.ofNat n := by
        change C.norm (C.ofR (R.ofNat n)) = _; rw [C.norm_ofR, R.abs_of_nonneg (R.ofNat_le (Nat.zero_le _))]
      have hinv_w : C.norm (C.inv w) = R.inv (C.norm w) := by
        have h1 : C.norm w * C.norm (C.inv w) = 1 := by
          rw [← C.norm_mul, C.mul_inv_cancel hw_ne0]
          change C.norm (C.ofR 1) = 1; rw [C.norm_ofR, R.abs_of_nonneg R.zero_lt_one.1]
        have h2 := congrArg (R.inv (C.norm w) * ·) h1
        rwa [← R.mul_assoc, R.mul_comm (R.inv _), R.mul_inv_cancel hw_pos.2.symm, R.one_mul, R.mul_one] at h2
      rw [hcn, hinv_w]
      have hn_ge : R.ofNat N2 ≤ R.ofNat n := R.ofNat_le (Nat.le_trans (Nat.le_max_right N1 N2) (Nat.le_max_right _ _))
      have hlt := R.lt_of_lt_of_le hN2 hn_ge
      have hm := R.mul_lt_mul_of_pos_right hlt (R.mul_pos hval_pos (R.inv_pos hw_pos))
      have eL : (C.norm (polyDerivEval nPrev SPrev w) + 1) * C.norm w * R.inv (C.norm (polyEval nPrev SPrev w)) *
                (C.norm (polyEval nPrev SPrev w) * R.inv (C.norm w)) =
                C.norm (polyDerivEval nPrev SPrev w) + 1 := by
        rw [R.mul_assoc, ← R.mul_assoc (R.inv (C.norm (polyEval nPrev SPrev w))),
            R.mul_comm (R.inv (C.norm (polyEval nPrev SPrev w))),
            R.mul_inv_cancel hval_pos.2.symm, R.one_mul, R.mul_assoc, R.mul_inv_cancel hw_pos.2.symm, R.mul_one]
      rw [eL, ← R.mul_assoc] at hm; exact hm.1
    have h1 := R.add_le_add_right hbig (-C.norm (polyDerivEval nPrev SPrev w))
    rw [R.add_comm (C.norm (polyDerivEval nPrev SPrev w)) 1, R.add_assoc, R.add_neg_cancel, R.add_zero] at h1
    exact R.le_trans h1 hsub
  -- Taylor bound for S at w
  obtain ⟨M, hM1, hM⟩ := poly_taylor_bound n S w
  have hMpos : 0 < M := R.lt_of_lt_of_le R.zero_lt_one hM1
  have h8M : 0 < 8 * M := R.mul_pos (R.ofNat_lt (Nat.succ_pos 7)) hMpos
  let δ := R.min (r / 4) (R.inv (8 * M))
  have hδ : 0 < δ := R.lt_min (R.mul_pos hr (R.inv_pos r_zero_lt_four)) (R.inv_pos h8M)
  -- Define L = |w| + 2δ + 1 and next budget B'
  let L := C.norm w + (δ + δ) + 1
  have hL1 : 1 ≤ L := by
    have hnn : 0 ≤ C.norm w + (δ + δ) := R.add_le_add (C.norm_nonneg w) (R.add_le_add hδ.1 hδ.1)
    have := R.add_le_add_right hnn 1; rwa [R.zero_add] at this
  let K : R := R.ofNat (n + 1) * R.ofNat (n + 1) * R.pow L n
  have hKpos : 0 < K := R.mul_pos (R.mul_pos (R.ofNat_lt (Nat.succ_pos n)) (R.ofNat_lt (Nat.succ_pos n)))
    (R.pow_pos (R.lt_of_lt_of_le R.zero_lt_one hL1) n)
  let B' := R.min (B / 2) (R.min δ 1 * R.inv (R.ofNat 48 * K))
  have h48K : 0 < R.ofNat 48 * K := R.mul_pos (R.ofNat_lt (Nat.succ_pos 47)) hKpos
  have hB' : 0 < B' := R.lt_min (R.half_pos hB) (R.mul_pos (R.lt_min hδ R.zero_lt_one) (R.inv_pos h48K))
  have hsq_dist : ∀ z : C, InSquare ⟨w.re - δ, w.re + δ, w.im - δ, w.im + δ⟩ z → C.norm (z - w) ≤ δ + δ := by
    intro z hz
    have htri : C.norm (z - w) ≤ R.abs (z.re - w.re) + R.abs (z.im - w.im) := by
      have hd : z - w = C.ofR (z.re - w.re) + ⟨0, z.im - w.im⟩ := C.ext (R.add_zero _).symm (R.zero_add _).symm
      have ha := C.norm_add (C.ofR (z.re - w.re)) ⟨0, z.im - w.im⟩
      have hbi : C.norm ⟨0, z.im - w.im⟩ = R.abs (z.im - w.im) := by
        unfold C.norm C.normSq; dsimp only; rw [R.zero_mul, R.zero_add]
        have hsq : R.abs (z.im - w.im) * R.abs (z.im - w.im) = (z.im - w.im) * (z.im - w.im) := by
          rw [← R.abs_mul, R.abs_of_nonneg (R.sq_nonneg _)]
        rw [← hsq, R.sqrt_sq (R.abs_nonneg _)]
      rw [C.norm_ofR, hbi, ← hd] at ha; exact ha
    have hre : R.abs (z.re - w.re) ≤ δ := by
      rw [R.abs_le]; constructor
      · have := R.add_le_add_right hz.1 (-w.re)
        rwa [R.sub_eq_add_neg, R.add_comm w.re (-δ), R.add_assoc, R.add_neg_cancel, R.add_zero] at this
      · have := R.add_le_add_right hz.2.1 (-w.re)
        rwa [R.add_comm w.re δ, R.add_assoc, R.add_neg_cancel, R.add_zero] at this
    have him : R.abs (z.im - w.im) ≤ δ := by
      rw [R.abs_le]; constructor
      · have h1 : w.im - δ ≤ z.im := hz.2.2.1
        have := R.add_le_add_right h1 (-w.im)
        rwa [R.sub_eq_add_neg, R.add_comm w.im (-δ), R.add_assoc, R.add_neg_cancel, R.add_zero] at this
      · have h1 : z.im ≤ w.im + δ := hz.2.2.2
        have := R.add_le_add_right h1 (-w.im)
        rwa [R.add_comm w.im δ, R.add_assoc, R.add_neg_cancel, R.add_zero] at this
    exact R.le_trans htri (R.add_le_add hre him)
  have h2δ_le_inv4M : δ + δ ≤ R.inv (4 * M) := by
    have h1 : δ ≤ R.inv (8 * M) := R.min_le_right _ _
    have h2 : δ + δ ≤ R.inv (8 * M) + R.inv (8 * M) := R.add_le_add h1 h1
    have h4M : 0 < 4 * M := R.mul_pos r_zero_lt_four hMpos
    have h8eq : (8 : R) * M = 2 * (4 * M) := by
      rw [← R.mul_assoc]; congr 1
    have hsum_inv : R.inv (8 * M) + R.inv (8 * M) = R.inv (4 * M) := by
      have h2' : (2 : R) = 1 + 1 := by
        change R.ofQ 2 = R.ofQ 1 + R.ofQ 1; rw [← R.ofQ_add]
        exact congrArg R.ofQ (Quotient.sound (show QPre.equiv _ _ by unfold QPre.equiv QPre.add; dsimp))
      have h1' : (4 * M) * (R.inv (8 * M) + R.inv (8 * M)) = 1 := by
        have hsum2 : R.inv (8 * M) + R.inv (8 * M) = 2 * R.inv (8 * M) := by
          rw [h2', R.right_distrib, R.one_mul]
        rw [hsum2, ← R.mul_assoc, R.mul_comm (4 * M) 2, ← h8eq, R.mul_inv_cancel h8M.2.symm]
      have h3 := congrArg (R.inv (4 * M) * ·) h1'
      rwa [← R.mul_assoc, R.mul_comm (R.inv (4 * M)), R.mul_inv_cancel h4M.2.symm, R.one_mul, R.mul_one] at h3
    rwa [hsum_inv] at h2
  have h2δ_le1 : δ + δ ≤ 1 := by
    have h1lt4 : (1 : R) < 4 := R.ofNat_lt (by decide : 1 < 4)
    have h4M1 : 1 ≤ 4 * M := R.le_trans h1lt4.1 (by have := R.mul_le_mul_of_nonneg_left hM1 r_zero_lt_four.1; rwa [R.mul_one] at this)
    have hinv1 : R.inv (4 * M) ≤ 1 := by
      have hm := R.mul_le_mul_of_nonneg_left h4M1 (R.inv_pos (R.mul_pos r_zero_lt_four hMpos)).1
      rwa [R.mul_one, R.mul_comm (R.inv _), R.mul_inv_cancel (R.mul_pos r_zero_lt_four hMpos).2.symm] at hm
    exact R.le_trans h2δ_le_inv4M hinv1
  refine ⟨⟨n, c, S, B', w, δ⟩, hn_gt, rfl, hS_poly, hS0, hc_le, hB', R.min_le_left _ _, hδ, ?_, hSw, ?_, ?_, ?_⟩
  · -- z in square ⇒ |z - zk| < ek
    intro z hz
    have e : z - zk = (z - w) + (w - zk) := by
      rw [C.sub_eq_add_neg, C.sub_eq_add_neg, C.sub_eq_add_neg, C.add_assoc,
          ← C.add_assoc (-w) w, C.add_comm (-w) w, C.add_neg_cancel, C.zero_add]
    rw [e]
    have h1 := C.norm_add (z - w) (w - zk)
    have h2 : δ + δ ≤ r / 2 := by
      have hd1 : δ ≤ r / 4 := R.min_le_left _ _
      have hsum := R.add_le_add hd1 hd1
      have hr4 : r / 4 + r / 4 = r / 2 := by
        have h2' : (2 : R) = 1 + 1 := by
          change R.ofQ 2 = R.ofQ 1 + R.ofQ 1; rw [← R.ofQ_add]
          exact congrArg R.ofQ (Quotient.sound (show QPre.equiv _ _ by unfold QPre.equiv QPre.add; dsimp))
        change r * R.inv 4 + r * R.inv 4 = r * R.inv 2
        rw [← R.left_distrib]; congr 1
        have h1' : 2 * (R.inv 4 + R.inv 4) = 1 := by
          rw [R.left_distrib, ← R.right_distrib, r_two_plus_two, R.mul_inv_cancel r_zero_lt_four.2.symm]
        have h3 := congrArg (R.inv 2 * ·) h1'
        rwa [← R.mul_assoc, R.mul_comm (R.inv 2) 2, R.mul_inv_cancel R.zero_lt_two.2.symm, R.one_mul, R.mul_one] at h3
      rwa [hr4] at hsum
    have h3 : r / 2 + r ≤ ek := by
      have hr_le : r ≤ ek / 2 := R.min_le_left _ _
      have hr2_le : r / 2 ≤ ek / 2 := R.le_trans (by
        have := R.add_le_add_left (R.half_pos hr).1 (r / 2); rwa [R.add_zero, R.half_add_half] at this) hr_le
      have := R.add_le_add hr2_le hr_le; rwa [R.half_add_half] at this
    exact R.lt_of_le_of_lt h1 (R.lt_of_lt_of_le (R.lt_of_le_of_lt (R.add_le_add_right (R.le_trans (hsq_dist z hz) h2) _)
      (R.add_lt_add_left hw_dist _)) h3)
  · -- Boundary lower bound: |S(z)| ≥ δ / 2 on ∂Q(w, δ)
    intro z hz hbd
    let ζ := z - w
    have hz_eq : z = w + ζ := by
      unfold ζ; rw [C.sub_eq_add_neg, C.add_comm z, ← C.add_assoc, C.add_neg_cancel, C.zero_add]
    have hζ_le : C.norm ζ ≤ δ + δ := hsq_dist z hz
    have hζ_ge : δ ≤ C.norm ζ := by
      have hre_abs : R.abs ζ.re ≤ C.norm ζ := by
        rw [R.abs_le]; exact ⟨by have := C.re_le_norm (-ζ); rw [C.norm_neg] at this; change -ζ.re ≤ C.norm ζ at this; have h' := R.neg_le_neg this; rwa [R.neg_neg] at h', C.re_le_norm ζ⟩
      have him_abs : R.abs ζ.im ≤ C.norm ζ := by
        rw [R.abs_le]; exact ⟨by have := C.im_le_norm (-ζ); rw [C.norm_neg] at this; change -ζ.im ≤ C.norm ζ at this; have h' := R.neg_le_neg this; rwa [R.neg_neg] at h', C.im_le_norm ζ⟩
      rcases hbd with h1 | h2 | h3 | h4
      · have hre : ζ.re = -δ := by
          change z.re - w.re = -δ; rw [h1, R.sub_eq_add_neg, R.sub_eq_add_neg, R.add_comm w.re (-δ),
                                      R.add_assoc, R.add_neg_cancel, R.add_zero]
        rwa [hre, R.abs_neg, R.abs_of_nonneg hδ.1] at hre_abs
      · have hre : ζ.re = δ := by
          change z.re - w.re = δ; rw [h2, R.sub_eq_add_neg, R.add_comm w.re δ, R.add_assoc, R.add_neg_cancel, R.add_zero]
        rwa [hre, R.abs_of_nonneg hδ.1] at hre_abs
      · have him : ζ.im = -δ := by
          change z.im - w.im = -δ; rw [h3, R.sub_eq_add_neg, R.sub_eq_add_neg, R.add_comm w.im (-δ),
                                      R.add_assoc, R.add_neg_cancel, R.add_zero]
        rwa [him, R.abs_neg, R.abs_of_nonneg hδ.1] at him_abs
      · have him : ζ.im = δ := by
          change z.im - w.im = δ; rw [h4, R.sub_eq_add_neg, R.add_comm w.im δ, R.add_assoc, R.add_neg_cancel, R.add_zero]
        rwa [him, R.abs_of_nonneg hδ.1] at him_abs
    have hrem := (hM ζ (R.le_trans hζ_le h2δ_le1)).1
    rw [← hz_eq, hSw, C.zero_add] at hrem
    have hsub := C.norm_sub_ge (polyDerivEval n S w * ζ) (polyDerivEval n S w * ζ - polyEval n S z)
    have hsimp : polyDerivEval n S w * ζ - (polyDerivEval n S w * ζ - polyEval n S z) = polyEval n S z := by
      rw [C.sub_eq_add_neg, C.sub_eq_add_neg, C.neg_add, C.neg_neg, ← C.add_assoc, C.add_neg_cancel, C.zero_add]
    have hcomm : C.norm (polyDerivEval n S w * ζ - polyEval n S z) = C.norm (polyEval n S z - polyDerivEval n S w * ζ) := by
      rw [← C.norm_neg]; congr 1; rw [C.sub_eq_add_neg, C.sub_eq_add_neg, C.neg_add, C.neg_neg, C.add_comm]
    rw [hsimp, hcomm, C.norm_mul] at hsub
    have hlin : C.norm ζ ≤ C.norm (polyDerivEval n S w) * C.norm ζ := by
      have := R.mul_le_mul_of_nonneg_right hSdw (C.norm_nonneg ζ); rwa [R.one_mul] at this
    have hMζ : M * (C.norm ζ * C.norm ζ) ≤ C.norm ζ / 2 := by
      have h1 : M * C.norm ζ ≤ 1 / 2 := by
        have hm := R.mul_le_mul_of_nonneg_left (R.le_trans hζ_le h2δ_le_inv4M) hMpos.1
        have e : M * R.inv (4 * M) = 1 / 4 := by
          have h4M := R.mul_pos r_zero_lt_four hMpos
          have h1' : 4 * (M * R.inv (4 * M)) = 1 := by
            rw [← R.mul_assoc, R.mul_inv_cancel h4M.2.symm]
          have h2' := congrArg (R.inv 4 * ·) h1'
          rw [← R.mul_assoc, R.mul_comm (R.inv 4) 4, R.mul_inv_cancel r_zero_lt_four.2.symm, R.one_mul, R.mul_one] at h2'
          change M * R.inv (4 * M) = 1 * R.inv 4; rwa [R.one_mul]
        rw [e] at hm
        have h14_le_12 : (1 : R) / 4 ≤ 1 / 2 := by
          have h12 : (1 : R) / 4 + 1 / 4 = 1 / 2 := by
            change 1 * R.inv 4 + 1 * R.inv 4 = 1 * R.inv 2
            rw [R.one_mul, R.one_mul]
            have h1' : 2 * (R.inv 4 + R.inv 4) = 1 := by
              rw [R.left_distrib, ← R.right_distrib, r_two_plus_two, R.mul_inv_cancel r_zero_lt_four.2.symm]
            have h3 := congrArg (R.inv 2 * ·) h1'
            rwa [← R.mul_assoc, R.mul_comm (R.inv 2) 2, R.mul_inv_cancel R.zero_lt_two.2.symm, R.one_mul, R.mul_one] at h3
          rw [← h12]; have := R.add_le_add_left (R.mul_nonneg R.zero_lt_one.1 (R.inv_pos r_zero_lt_four).1) (1 / 4)
          rwa [R.add_zero] at this
        exact R.le_trans hm h14_le_12
      rw [← R.mul_assoc]
      have hm := R.mul_le_mul_of_nonneg_right h1 (C.norm_nonneg ζ)
      rwa [R.mul_comm (1 / 2), show C.norm ζ * (1 / 2) = C.norm ζ / 2 from by
        change C.norm ζ * (1 * R.inv 2) = C.norm ζ * R.inv 2; rw [R.one_mul]] at hm
    have hge1 : C.norm ζ / 2 ≤ C.norm (polyDerivEval n S w) * C.norm ζ - C.norm (polyEval n S z - polyDerivEval n S w * ζ) := by
      have h1 := R.add_le_add hlin (R.neg_le_neg (R.le_trans hrem hMζ))
      have eL : C.norm ζ + -(C.norm ζ / 2) = C.norm ζ / 2 := by
        have := congrArg (· + -(C.norm ζ / 2)) (R.half_add_half (C.norm ζ))
        rw [R.add_assoc, R.add_neg_cancel, R.add_zero] at this; exact this.symm
      rwa [eL] at h1
    exact R.le_trans (R.mul_le_mul_of_nonneg_right hζ_ge (R.inv_pos R.zero_lt_two).1) (R.le_trans hge1 hsub)
  · -- Derivative lower bound: |S'(z)| ≥ 1 / 2 on Q(w, δ)
    intro z hz
    let ζ := z - w
    have hz_eq : z = w + ζ := by
      unfold ζ; rw [C.sub_eq_add_neg, C.add_comm z, ← C.add_assoc, C.add_neg_cancel, C.zero_add]
    have hζ_le : C.norm ζ ≤ δ + δ := hsq_dist z hz
    have hrem := (hM ζ (R.le_trans hζ_le h2δ_le1)).2
    rw [← hz_eq] at hrem
    have hsub := C.norm_sub_ge (polyDerivEval n S w) (polyDerivEval n S w - polyDerivEval n S z)
    have hsimp : polyDerivEval n S w - (polyDerivEval n S w - polyDerivEval n S z) = polyDerivEval n S z := by
      rw [C.sub_eq_add_neg, C.sub_eq_add_neg, C.neg_add, C.neg_neg, ← C.add_assoc, C.add_neg_cancel, C.zero_add]
    have hcomm : C.norm (polyDerivEval n S w - polyDerivEval n S z) = C.norm (polyDerivEval n S z - polyDerivEval n S w) := by
      rw [← C.norm_neg]; congr 1; rw [C.sub_eq_add_neg, C.sub_eq_add_neg, C.neg_add, C.neg_neg, C.add_comm]
    rw [hsimp, hcomm] at hsub
    have hMζ : M * C.norm ζ ≤ 1 / 2 := by
      have hm := R.mul_le_mul_of_nonneg_left (R.le_trans hζ_le h2δ_le_inv4M) hMpos.1
      have e : M * R.inv (4 * M) = 1 / 4 := by
        have h4M := R.mul_pos r_zero_lt_four hMpos
        have h1' : 4 * (M * R.inv (4 * M)) = 1 := by
          rw [← R.mul_assoc, R.mul_inv_cancel h4M.2.symm]
        have h2' := congrArg (R.inv 4 * ·) h1'
        rw [← R.mul_assoc, R.mul_comm (R.inv 4) 4, R.mul_inv_cancel r_zero_lt_four.2.symm, R.one_mul, R.mul_one] at h2'
        change M * R.inv (4 * M) = 1 * R.inv 4; rwa [R.one_mul]
      rw [e] at hm
      have h14_le_12 : (1 : R) / 4 ≤ 1 / 2 := by
        have h12 : (1 : R) / 4 + 1 / 4 = 1 / 2 := by
          change 1 * R.inv 4 + 1 * R.inv 4 = 1 * R.inv 2
          rw [R.one_mul, R.one_mul]
          have h1' : 2 * (R.inv 4 + R.inv 4) = 1 := by
            rw [R.left_distrib, ← R.right_distrib, r_two_plus_two, R.mul_inv_cancel r_zero_lt_four.2.symm]
          have h3 := congrArg (R.inv 2 * ·) h1'
          rwa [← R.mul_assoc, R.mul_comm (R.inv 2) 2, R.mul_inv_cancel R.zero_lt_two.2.symm, R.one_mul, R.mul_one] at h3
        rw [← h12]; have := R.add_le_add_left (R.mul_nonneg R.zero_lt_one.1 (R.inv_pos r_zero_lt_four).1) (1 / 4)
        rwa [R.add_zero] at this
      exact R.le_trans hm h14_le_12
    have hge1 : 1 / 2 ≤ C.norm (polyDerivEval n S w) - C.norm (polyDerivEval n S z - polyDerivEval n S w) := by
      have h1 := R.add_le_add hSdw (R.neg_le_neg (R.le_trans hrem hMζ))
      have eL : (1 : R) + -(1 / 2) = 1 / 2 := by
        have := congrArg (· + -(1 / 2)) (R.half_add_half 1)
        rw [R.add_assoc, R.add_neg_cancel, R.add_zero] at this; exact this.symm
      rwa [eL] at h1
    exact R.le_trans hge1 hsub
  · -- Perturbation bound on Q(w, δ) for any polynomial p of degree ≤ n with ‖p‖_2 ≤ 6 * B'
    intro z hz p hp hp_norm
    have hzL : C.norm z ≤ L := by
      have e : z = w + (z - w) := by
        rw [C.sub_eq_add_neg, C.add_comm z, ← C.add_assoc, C.add_neg_cancel, C.zero_add]
      rw [e]
      exact R.le_trans (C.norm_add w (z - w)) (R.le_trans (R.add_le_add_left (hsq_dist z hz) (C.norm w))
        (by have := R.add_le_add_left R.zero_lt_one.1 (C.norm w + (δ + δ)); rwa [R.add_zero] at this))
    have hK_mul_6B' : K * (R.ofNat 6 * B') < R.min δ 1 / 4 := by
      have hB'le : B' ≤ R.min δ 1 * R.inv (R.ofNat 48 * K) := R.min_le_right _ _
      have h1 : K * (R.ofNat 6 * B') ≤ R.min δ 1 * (R.ofNat 6 * R.inv (R.ofNat 48)) := by
        have hm := R.mul_le_mul_of_nonneg_left hB'le (R.mul_nonneg hKpos.1 (R.ofNat_le (Nat.zero_le 6)))
        rw [R.mul_assoc K (R.ofNat 6)] at hm
        have eR : K * R.ofNat 6 * (R.min δ 1 * R.inv (R.ofNat 48 * K)) =
                  R.min δ 1 * (R.ofNat 6 * R.inv (R.ofNat 48)) := by
          have hinv_split : R.inv (R.ofNat 48 * K) = R.inv (R.ofNat 48) * R.inv K := by
            have h1' : (R.ofNat 48 * K) * (R.inv (R.ofNat 48) * R.inv K) = 1 := by
              rw [R.mul_assoc, ← R.mul_assoc K (R.inv (R.ofNat 48)), R.mul_comm K (R.inv (R.ofNat 48)),
                  R.mul_assoc (R.inv (R.ofNat 48)) K, R.mul_inv_cancel hKpos.2.symm, R.mul_one,
                  R.mul_inv_cancel (R.ofNat_lt (by omega : 0 < 48)).2.symm]
            have h2' := congrArg (R.inv (R.ofNat 48 * K) * ·) h1'
            rw [← R.mul_assoc, R.mul_comm (R.inv _), R.mul_inv_cancel h48K.2.symm, R.one_mul, R.mul_one] at h2'
            exact h2'.symm
          rw [hinv_split, R.mul_comm (R.min δ 1), ← R.mul_assoc (K * R.ofNat 6),
              R.mul_assoc K (R.ofNat 6), R.mul_comm K (R.ofNat 6 * _), R.mul_assoc (R.ofNat 6),
              R.mul_assoc (R.inv (R.ofNat 48)), R.mul_comm (R.inv K) K, R.mul_inv_cancel hKpos.2.symm,
              R.mul_one, R.mul_comm _ (R.min δ 1)]
        rwa [eR] at hm
      have h6_48 : R.ofNat 6 * R.inv (R.ofNat 48) < R.inv 4 := by
        have h48pos : 0 < R.ofNat 48 := R.ofNat_lt (by decide : 0 < 48)
        have hlt24 : R.ofNat 24 < R.ofNat 48 := R.ofNat_lt (by decide : 24 < 48)
        have hm := R.mul_lt_mul_of_pos_right hlt24 (R.mul_pos (R.inv_pos h48pos) (R.inv_pos r_zero_lt_four))
        have h24 : R.ofNat 24 = R.ofNat 6 * 4 := by change R.ofNat (6 * 4) = R.ofNat 6 * R.ofNat 4; exact R.ofNat_mul 6 4
        rw [h24] at hm
        have eL : R.ofNat 6 * 4 * (R.inv (R.ofNat 48) * R.inv 4) = R.ofNat 6 * R.inv (R.ofNat 48) := by
          rw [R.mul_assoc, ← R.mul_assoc 4, R.mul_comm 4 (R.inv (R.ofNat 48)), R.mul_assoc (R.inv (R.ofNat 48)),
              R.mul_inv_cancel r_zero_lt_four.2.symm, R.mul_one]
        have eR : R.ofNat 48 * (R.inv (R.ofNat 48) * R.inv 4) = R.inv 4 := by
          rw [← R.mul_assoc, R.mul_inv_cancel h48pos.2.symm, R.one_mul]
        rwa [eL, eR] at hm
      exact R.lt_of_le_of_lt h1 (R.mul_lt_mul_of_pos_left h6_48 (R.lt_min hδ R.zero_lt_one))
    have hK_p : K * h2Norm p < R.min δ 1 / 4 :=
      R.lt_of_le_of_lt (R.mul_le_mul_of_nonneg_left hp_norm hKpos.1) hK_mul_6B'
    have h1n : R.ofNat (n + 1) * R.pow L n ≤ K := by
      unfold K
      have hge1 : 1 ≤ R.ofNat (n + 1) := R.ofNat_le (Nat.succ_le_succ (Nat.zero_le n))
      have hnn := R.mul_nonneg (R.ofNat_le (Nat.zero_le (n + 1))) (R.pow_nonneg (R.le_trans R.zero_lt_one.1 hL1) n)
      have hm := R.mul_le_mul_of_nonneg_right hge1 hnn
      rwa [R.one_mul, ← R.mul_assoc] at hm
    constructor
    · have hb := polyEval_bound_h2 hp hL1 hzL
      have hle := R.le_trans hb (R.mul_le_mul_of_nonneg_right h1n (R.sqrt_nonneg _))
      exact R.lt_of_le_of_lt hle (R.lt_of_lt_of_le hK_p (R.mul_le_mul_of_nonneg_right (R.min_le_left _ _) (R.inv_pos r_zero_lt_four).1))
    · have hb := polyDerivEval_bound_h2 hp hL1 hzL
      exact R.lt_of_le_of_lt hb (R.lt_of_lt_of_le hK_p (R.mul_le_mul_of_nonneg_right (R.min_le_right _ _) (R.inv_pos r_zero_lt_four).1))

private noncomputable def buildSteps : Nat → { st : StepData //
    IsPoly st.deg st.poly ∧ st.poly 0 = 1 ∧ 0 < st.budget ∧ st.budget ≤ 1 / 2 }
  | 0 =>
    let tb := targetBall 0
    let htb := targetBall_valid 0
    have h1_poly : IsPoly 0 Seq.one := fun k hk => by unfold Seq.one; simp only [show k ≠ 0 by omega, ↓reduceIte]
    have hex := step_exists 0 Seq.one h1_poly rfl (1 / 2) (R.half_pos R.zero_lt_one) tb.1 htb.1 tb.2 htb.2
    let st := Classical.choose hex
    let hst := Classical.choose_spec hex
    ⟨st, hst.2.2.1, hst.2.2.2.1, hst.2.2.2.2.2.1, R.le_trans hst.2.2.2.2.2.2.1 (by
      have := R.add_le_add_left (R.half_pos (R.half_pos R.zero_lt_one)).1 ((1 / 2) / 2)
      rwa [R.add_zero, R.half_add_half] at this)⟩
  | k + 1 =>
    let prev := buildSteps k
    let tb := targetBall (k + 1)
    let htb := targetBall_valid (k + 1)
    have hex := step_exists prev.1.deg prev.1.poly prev.2.1 prev.2.2.1 prev.1.budget prev.2.2.2.1 tb.1 htb.1 tb.2 htb.2
    let st := Classical.choose hex
    let hst := Classical.choose_spec hex
    ⟨st, hst.2.2.1, hst.2.2.2.1, hst.2.2.2.2.2.1, R.le_trans hst.2.2.2.2.2.2.1 (R.le_trans (by
      have := R.add_le_add_left (R.half_pos prev.2.2.2.1).1 (prev.1.budget / 2)
      rwa [R.add_zero, R.half_add_half] at this) prev.2.2.2.2)⟩

private noncomputable def stepAt (k : Nat) : StepData := (buildSteps k).1

private theorem stepAt_spec_zero :
    let st := stepAt 0
    0 < st.deg ∧ st.poly = addMonomial Seq.one st.deg st.coeff ∧ IsPoly st.deg st.poly ∧
    st.poly 0 = 1 ∧ C.norm st.coeff ≤ (1 / 2) / 2 ∧ 0 < st.budget ∧ st.budget ≤ (1 / 2) / 2 ∧
    0 < st.δ ∧
    (∀ z : C, InSquare ⟨st.w.re - st.δ, st.w.re + st.δ, st.w.im - st.δ, st.w.im + st.δ⟩ z →
      C.norm (z - (targetBall 0).1) < (targetBall 0).2) ∧
    polyEval st.deg st.poly st.w = 0 ∧
    (∀ z : C, InSquare ⟨st.w.re - st.δ, st.w.re + st.δ, st.w.im - st.δ, st.w.im + st.δ⟩ z →
      (z.re = st.w.re - st.δ ∨ z.re = st.w.re + st.δ ∨ z.im = st.w.im - st.δ ∨ z.im = st.w.im + st.δ) →
      st.δ / 2 ≤ C.norm (polyEval st.deg st.poly z)) ∧
    (∀ z : C, InSquare ⟨st.w.re - st.δ, st.w.re + st.δ, st.w.im - st.δ, st.w.im + st.δ⟩ z →
      1 / 2 ≤ C.norm (polyDerivEval st.deg st.poly z)) ∧
    (∀ z : C, InSquare ⟨st.w.re - st.δ, st.w.re + st.δ, st.w.im - st.δ, st.w.im + st.δ⟩ z →
      ∀ p : Seq, IsPoly st.deg p → h2Norm p ≤ R.ofNat 6 * st.budget →
        C.norm (polyEval st.deg p z) < st.δ / 4 ∧ C.norm (polyDerivEval st.deg p z) < 1 / 4) := by
  have h1_poly : IsPoly 0 Seq.one := fun k hk => by unfold Seq.one; simp only [show k ≠ 0 by omega, ↓reduceIte]
  have hex := step_exists 0 Seq.one h1_poly rfl (1 / 2) (R.half_pos R.zero_lt_one) (targetBall 0).1 (targetBall_valid 0).1 (targetBall 0).2 (targetBall_valid 0).2
  exact Classical.choose_spec hex

private theorem stepAt_spec_succ (k : Nat) :
    let prev := stepAt k
    let st := stepAt (k + 1)
    prev.deg < st.deg ∧ st.poly = addMonomial prev.poly st.deg st.coeff ∧ IsPoly st.deg st.poly ∧
    st.poly 0 = 1 ∧ C.norm st.coeff ≤ prev.budget / 2 ∧ 0 < st.budget ∧ st.budget ≤ prev.budget / 2 ∧
    0 < st.δ ∧
    (∀ z : C, InSquare ⟨st.w.re - st.δ, st.w.re + st.δ, st.w.im - st.δ, st.w.im + st.δ⟩ z →
      C.norm (z - (targetBall (k + 1)).1) < (targetBall (k + 1)).2) ∧
    polyEval st.deg st.poly st.w = 0 ∧
    (∀ z : C, InSquare ⟨st.w.re - st.δ, st.w.re + st.δ, st.w.im - st.δ, st.w.im + st.δ⟩ z →
      (z.re = st.w.re - st.δ ∨ z.re = st.w.re + st.δ ∨ z.im = st.w.im - st.δ ∨ z.im = st.w.im + st.δ) →
      st.δ / 2 ≤ C.norm (polyEval st.deg st.poly z)) ∧
    (∀ z : C, InSquare ⟨st.w.re - st.δ, st.w.re + st.δ, st.w.im - st.δ, st.w.im + st.δ⟩ z →
      1 / 2 ≤ C.norm (polyDerivEval st.deg st.poly z)) ∧
    (∀ z : C, InSquare ⟨st.w.re - st.δ, st.w.re + st.δ, st.w.im - st.δ, st.w.im + st.δ⟩ z →
      ∀ p : Seq, IsPoly st.deg p → h2Norm p ≤ R.ofNat 6 * st.budget →
        C.norm (polyEval st.deg p z) < st.δ / 4 ∧ C.norm (polyDerivEval st.deg p z) < 1 / 4) := by
  have hex := step_exists (buildSteps k).1.deg (buildSteps k).1.poly (buildSteps k).2.1 (buildSteps k).2.2.1
    (buildSteps k).1.budget (buildSteps k).2.2.2.1 (targetBall (k + 1)).1 (targetBall_valid (k + 1)).1
    (targetBall (k + 1)).2 (targetBall_valid (k + 1)).2
  exact Classical.choose_spec hex

private theorem stepAt_deg_strict_mono : ∀ i j, i < j → (stepAt i).deg < (stepAt j).deg := by
  intro i j hij; induction hij with
  | refl => exact (stepAt_spec_succ i).1
  | step _ ih => rename_i m _; exact Nat.lt_trans ih (stepAt_spec_succ m).1

private theorem stepAt_deg_ge (k : Nat) : k + 1 ≤ (stepAt k).deg := by
  induction k with
  | zero => exact stepAt_spec_zero.1
  | succ m ih => have := (stepAt_spec_succ m).1; omega

private theorem stepAt_budget_pow (k : Nat) : (stepAt k).budget ≤ (1 / 2) * R.inv (R.pow 2 (k + 1)) := by
  induction k with
  | zero =>
    have h1 := stepAt_spec_zero.2.2.2.2.2.2.1
    change (stepAt 0).budget ≤ (1 / 2) * R.inv (1 * 2)
    rwa [R.one_mul]
  | succ m ih =>
    have hstep := (stepAt_spec_succ m).2.2.2.2.2.2.1
    have h1 := R.le_trans hstep (R.mul_le_mul_of_nonneg_right ih (R.inv_pos R.zero_lt_two).1)
    have hinv : ((1 / 2) * R.inv (R.pow 2 (m + 1))) * R.inv 2 = (1 / 2) * R.inv (R.pow 2 (m + 2)) := by
      rw [R.mul_assoc]; congr 1
      have hp : R.pow 2 (m + 2) ≠ 0 := (R.pow_pos R.zero_lt_two (m + 2)).2.symm
      have h2 : R.pow 2 (m + 2) * (R.inv (R.pow 2 (m + 1)) * R.inv 2) = 1 := by
        rw [R.pow, R.mul_assoc, ← R.mul_assoc 2, R.mul_comm 2 (R.inv _), R.mul_assoc (R.inv _),
            R.mul_inv_cancel R.zero_lt_two.2.symm, R.mul_one, R.mul_inv_cancel (R.pow_pos R.zero_lt_two (m + 1)).2.symm]
      have h3 := congrArg (R.inv (R.pow 2 (m + 2)) * ·) h2
      rwa [← R.mul_assoc, R.mul_comm (R.inv _), R.mul_inv_cancel hp, R.one_mul, R.mul_one] at h3
    rwa [hinv] at h1

-- The limit sequence g = 1 + h, where h(m) = (stepAt k).coeff if m = (stepAt k).deg else 0
private noncomputable def sparseH : Seq := fun m =>
  haveI := Classical.propDecidable (∃ k : Nat, (stepAt k).deg = m)
  if h : ∃ k : Nat, (stepAt k).deg = m then (stepAt (Classical.choose h)).coeff else 0

private theorem sparseH_zero : sparseH 0 = 0 := by
  unfold sparseH
  have hno : ¬ ∃ k : Nat, (stepAt k).deg = 0 := fun ⟨k, hk⟩ => by have := stepAt_deg_ge k; omega
  simp only [hno, ↓reduceDIte]

private theorem sparseH_at_deg (k : Nat) : sparseH (stepAt k).deg = (stepAt k).coeff := by
  unfold sparseH
  have hex : ∃ j : Nat, (stepAt j).deg = (stepAt k).deg := ⟨k, rfl⟩
  simp only [hex, ↓reduceDIte]
  have heq : Classical.choose hex = k := by
    have hspec := Classical.choose_spec hex
    rcases Nat.lt_trichotomy (Classical.choose hex) k with hlt | heq | hgt
    · exfalso; have := stepAt_deg_strict_mono _ _ hlt; omega
    · exact heq
    · exfalso; have := stepAt_deg_strict_mono _ _ hgt; omega
  rw [heq]

private theorem sparseG_eq_stepPoly (k m : Nat) (hm : m ≤ (stepAt k).deg) :
    Seq.add Seq.one sparseH m = (stepAt k).poly m := by
  -- Prove by induction on k that (stepAt k).poly m = Seq.one m + (if ∃ j ≤ k, deg j = m then coeff j else 0)
  have hchar : ∀ k' m', (stepAt k').poly m' =
      if m' ≤ (stepAt k').deg then Seq.add Seq.one sparseH m' else 0 := by
    intro k'; induction k' with
    | zero =>
      intro m'
      have hsp := stepAt_spec_zero
      rw [hsp.2.1]; unfold addMonomial
      by_cases hm0 : m' = (stepAt 0).deg
      · subst hm0; simp only [Nat.le_refl, ↓reduceIte]; unfold Seq.add; rw [sparseH_at_deg 0]
      · by_cases hle : m' ≤ (stepAt 0).deg
        · simp only [hm0, hle, ↓reduceIte]; unfold Seq.add
          have hno : ¬ ∃ j : Nat, (stepAt j).deg = m' := fun ⟨j, hj⟩ => by
            cases j with
            | zero => exact hm0 hj.symm
            | succ r => have := stepAt_deg_strict_mono 0 (r + 1) (Nat.succ_pos r); omega
          have hh0 : sparseH m' = 0 := by unfold sparseH; simp only [hno, ↓reduceDIte]
          rw [hh0, C.add_zero]
        · simp only [hm0, hle, ↓reduceIte]; unfold Seq.one
          have h0lt := hsp.1; simp only [show m' ≠ 0 by omega, ↓reduceIte]
    | succ r ih =>
      intro m'
      have hsp := stepAt_spec_succ r
      rw [hsp.2.1]; unfold addMonomial
      by_cases hmeq : m' = (stepAt (r + 1)).deg
      · subst hmeq; simp only [Nat.le_refl, ↓reduceIte]; rw [ih]
        have hgt : ¬((stepAt (r + 1)).deg ≤ (stepAt r).deg) := by have := hsp.1; omega
        simp only [hgt, ↓reduceIte, C.zero_add]; unfold Seq.add
        have hone0 : Seq.one (stepAt (r + 1)).deg = 0 := by
          unfold Seq.one; have := stepAt_deg_ge (r + 1); simp only [show (stepAt (r + 1)).deg ≠ 0 by omega, ↓reduceIte]
        rw [hone0, C.zero_add, sparseH_at_deg (r + 1)]
      · by_cases hle : m' ≤ (stepAt (r + 1)).deg
        · simp only [hmeq, hle, ↓reduceIte]; rw [ih]
          by_cases hler : m' ≤ (stepAt r).deg
          · simp only [hler, ↓reduceIte]
          · simp only [hler, ↓reduceIte]; unfold Seq.add
            have hone0 : Seq.one m' = 0 := by
              unfold Seq.one; have := stepAt_deg_ge r; simp only [show m' ≠ 0 by omega, ↓reduceIte]
            have hno : ¬ ∃ j : Nat, (stepAt j).deg = m' := fun ⟨j, hj⟩ => by
              by_cases hjr : j ≤ r
              · rcases Nat.eq_or_lt_of_le hjr with rfl | hlt
                · omega
                · have := stepAt_deg_strict_mono j r hlt; omega
              · have hj1 : r + 1 ≤ j := by omega
                rcases Nat.eq_or_lt_of_le hj1 with rfl | hlt
                · exact hmeq hj.symm
                · have := stepAt_deg_strict_mono (r + 1) j hlt; omega
            have hh0 : sparseH m' = 0 := by unfold sparseH; simp only [hno, ↓reduceDIte]
            rw [hone0, hh0, C.add_zero]
        · simp only [hmeq, hle, ↓reduceIte]; rw [ih]
          have hgt : ¬(m' ≤ (stepAt r).deg) := by have := hsp.1; omega
          simp only [hgt, ↓reduceIte]
  have h := hchar k m; simp only [hm, ↓reduceIte] at h; exact h.symm

-- Helper: sum of |coeff_j| for j ∈ [k0, k0 + len) is ≤ B_{k0} (where B_0 = 1/2, B_{r+1} = (stepAt r).budget)
private noncomputable def budgetAt : Nat → R
  | 0 => 1 / 2
  | r + 1 => (stepAt r).budget

private theorem budgetAt_tail_sum (k0 : Nat) :
    ∀ len : Nat, finSumR (fun i => C.norm (stepAt (k0 + i)).coeff) len + budgetAt (k0 + len) ≤ budgetAt k0 := by
  intro len; induction len with
  | zero =>
    rw [finSumR, R.zero_add, Nat.add_zero]; exact R.le_refl _
  | succ m ih =>
    rw [finSumR, R.add_assoc]
    have hstep : C.norm (stepAt (k0 + m)).coeff + budgetAt (k0 + (m + 1)) ≤ budgetAt (k0 + m) := by
      have h1 : C.norm (stepAt (k0 + m)).coeff ≤ budgetAt (k0 + m) / 2 := by
        cases h : k0 + m with
        | zero => exact stepAt_spec_zero.2.2.2.2.1
        | succ r => exact (stepAt_spec_succ r).2.2.2.2.1
      have h2 : budgetAt (k0 + (m + 1)) ≤ budgetAt (k0 + m) / 2 := by
        have e : k0 + (m + 1) = (k0 + m) + 1 := by omega
        rw [e]; unfold budgetAt
        cases h : k0 + m with
        | zero => exact stepAt_spec_zero.2.2.2.2.2.2.1
        | succ r => exact (stepAt_spec_succ r).2.2.2.2.2.2.1
      have := R.add_le_add h1 h2; rwa [R.half_add_half] at this
    exact R.le_trans (R.add_le_add_left hstep _) ih

private theorem sparseH_inL1 : InL1 sparseH ∧ l1Norm sparseH ≤ 1 / 2 := by
  have hbound : ∀ N : Nat, finSumR (fun m => C.norm (sparseH m)) N ≤ 1 / 2 := fun N => by
    -- Every m < N with sparseH m ≠ 0 has m = (stepAt j).deg for a unique j < N!
    have hle_sum : finSumR (fun m => C.norm (sparseH m)) N ≤ finSumR (fun j => C.norm (stepAt j).coeff) N := by
      have hrec : ∀ r : Nat, r ≤ N →
          finSumR (fun m => C.norm (sparseH m)) r ≤
          finSumR (fun j => if (stepAt j).deg < r then C.norm (stepAt j).coeff else 0) N := by
        intro r hr; induction r with
        | zero =>
          rw [finSumR]; exact finSumR_nonneg (fun j => by split; exact C.norm_nonneg _; exact R.le_refl 0) N
        | succ m ih =>
          rw [finSumR]
          by_cases hex : ∃ j : Nat, (stepAt j).deg = m
          · obtain ⟨j0, hj0⟩ := hex
            have hj0_lt : j0 < N := by have := stepAt_deg_ge j0; omega
            have hterm : C.norm (sparseH m) = C.norm (stepAt j0).coeff := by rw [← hj0, sparseH_at_deg j0]
            rw [hterm]
            -- Adding C.norm (stepAt j0).coeff flips entry j0 from 0 to C.norm (stepAt j0).coeff!
            have hflip : ∀ t : Nat,
                finSumR (fun j => if (stepAt j).deg < m then C.norm (stepAt j).coeff else 0) t +
                (if j0 < t then C.norm (stepAt j0).coeff else 0) =
                finSumR (fun j => if (stepAt j).deg < m + 1 then C.norm (stepAt j).coeff else 0) t := by
              intro t; induction t with
              | zero => simp only [finSumR, Nat.not_lt_zero, ↓reduceIte, R.add_zero]
              | succ s ihs =>
                rw [finSumR, finSumR]
                by_cases hjs : j0 = s
                · subst hjs
                  simp only [Nat.lt_succ_self, Nat.lt_irrefl, ↓reduceIte, hj0, R.add_zero] at ihs ⊢
                  rw [ihs]
                · have hne_deg : (stepAt s).deg ≠ m := fun heq => by
                    rw [← hj0] at heq
                    rcases Nat.lt_trichotomy j0 s with hlt | rfl | hgt
                    · have := stepAt_deg_strict_mono _ _ hlt; omega
                    · exact hjs rfl
                    · have := stepAt_deg_strict_mono _ _ hgt; omega
                  have hlt_iff : ((stepAt s).deg < m + 1) ↔ ((stepAt s).deg < m) := by omega
                  have hj_iff : (j0 < s + 1) ↔ (j0 < s) := by omega
                  simp only [hlt_iff, hj_iff]
                  rw [R.add_assoc (finSumR _ s), R.add_comm (if (stepAt s).deg < m then _ else 0), ← R.add_assoc, ihs]
            have hfN := hflip N; simp only [hj0_lt, ↓reduceIte] at hfN
            rw [← hfN]; exact R.add_le_add_right (ih (by omega)) _
          · have hh0 : sparseH m = 0 := by unfold sparseH; simp only [hex, ↓reduceDIte]
            rw [hh0, C.norm_eq_zero.mpr rfl, R.add_zero]
            refine R.le_trans (ih (by omega)) (finSumR_mono (fun j => ?_) N)
            by_cases hjm : (stepAt j).deg < m
            · simp only [hjm, show (stepAt j).deg < m + 1 by omega, ↓reduceIte]; exact R.le_refl _
            · simp only [hjm, ↓reduceIte]; split; exact C.norm_nonneg _; exact R.le_refl 0
      exact R.le_trans (hrec N (Nat.le_refl N)) (finSumR_mono (fun j => by
        split; exact R.le_refl _; exact C.norm_nonneg _) N)
    have htail := budgetAt_tail_sum 0 N
    simp only [Nat.zero_add] at htail
    have hnn : 0 ≤ budgetAt N := by
      cases N with
      | zero => exact (R.half_pos R.zero_lt_one).1
      | succ r => exact (buildSteps r).2.2.2.1.1
    have h2 : finSumR (fun j => C.norm (stepAt j).coeff) N ≤ 1 / 2 :=
      R.le_trans (by have := R.add_le_add_left hnn (finSumR (fun j => C.norm (stepAt j).coeff) N); rwa [R.add_zero] at this) htail
    exact R.le_trans hle_sum h2
  have hin : InL1 sparseH := ⟨fun _ => C.norm_nonneg _, 1 / 2, hbound⟩
  exact ⟨hin, tsum_le_of_bound hin hbound⟩

private theorem sparseG_tail_l1 (k : Nat) :
    InL1 (Seq.sub (Seq.add Seq.one sparseH) (stepAt k).poly) ∧
    l1Norm (Seq.sub (Seq.add Seq.one sparseH) (stepAt k).poly) ≤ (stepAt k).budget := by
  let tail := Seq.sub (Seq.add Seq.one sparseH) (stepAt k).poly
  have hbound : ∀ N : Nat, finSumR (fun m => C.norm (tail m)) N ≤ (stepAt k).budget := fun N => by
    -- tail m = 0 for m ≤ deg k, and tail m = sparseH m for m > deg k!
    have htail_eq : ∀ m, tail m = if (stepAt k).deg < m then sparseH m else 0 := fun m => by
      unfold tail Seq.sub
      by_cases hm : (stepAt k).deg < m
      · simp only [hm, ↓reduceIte]
        have hSm0 : (stepAt k).poly m = 0 := (buildSteps k).2.1 m hm
        have hone0 : Seq.one m = 0 := by unfold Seq.one; have := stepAt_deg_ge k; simp only [show m ≠ 0 by omega, ↓reduceIte]
        rw [hSm0, C.sub_eq_add_neg, show -(0 : C) = 0 from C.ext R.neg_zero R.neg_zero, C.add_zero]
        unfold Seq.add; rw [hone0, C.zero_add]
      · simp only [hm, ↓reduceIte]
        rw [sparseG_eq_stepPoly k m (by omega), C.sub_self]
    have hrec : ∀ r : Nat, r ≤ N →
        finSumR (fun m => C.norm (tail m)) r ≤
        finSumR (fun i => if (stepAt (k + 1 + i)).deg < r then C.norm (stepAt (k + 1 + i)).coeff else 0) N := by
      intro r hr; induction r with
      | zero =>
        rw [finSumR]; exact finSumR_nonneg (fun i => by split; exact C.norm_nonneg _; exact R.le_refl 0) N
      | succ m ih =>
        rw [finSumR, htail_eq m]
        by_cases hgt : (stepAt k).deg < m
        · simp only [hgt, ↓reduceIte]
          by_cases hex : ∃ j : Nat, (stepAt j).deg = m
          · obtain ⟨j0, hj0⟩ := hex
            have hj0_gt : k < j0 := by
              rcases Nat.lt_trichotomy k j0 with hlt | rfl | hgt'
              · exact hlt
              · omega
              · have := stepAt_deg_strict_mono _ _ hgt'; omega
            let i0 := j0 - (k + 1)
            have hi0_eq : k + 1 + i0 = j0 := by omega
            have hi0_lt : i0 < N := by have := stepAt_deg_ge j0; omega
            have hterm : C.norm (sparseH m) = C.norm (stepAt (k + 1 + i0)).coeff := by
              rw [hi0_eq, ← hj0, sparseH_at_deg j0]
            rw [hterm]
            have hflip : ∀ t : Nat,
                finSumR (fun i => if (stepAt (k + 1 + i)).deg < m then C.norm (stepAt (k + 1 + i)).coeff else 0) t +
                (if i0 < t then C.norm (stepAt (k + 1 + i0)).coeff else 0) =
                finSumR (fun i => if (stepAt (k + 1 + i)).deg < m + 1 then C.norm (stepAt (k + 1 + i)).coeff else 0) t := by
              intro t; induction t with
              | zero => simp only [finSumR, Nat.not_lt_zero, ↓reduceIte, R.add_zero]
              | succ s ihs =>
                rw [finSumR, finSumR]
                by_cases his : i0 = s
                · subst his
                  simp only [Nat.lt_succ_self, Nat.lt_irrefl, ↓reduceIte, hi0_eq, hj0, R.add_zero] at ihs ⊢
                  rw [ihs]
                · have hne_deg : (stepAt (k + 1 + s)).deg ≠ m := fun heq => by
                    rw [← hj0, ← hi0_eq] at heq
                    rcases Nat.lt_trichotomy i0 s with hlt | rfl | hgt'
                    · have := stepAt_deg_strict_mono (k + 1 + i0) (k + 1 + s) (by omega); omega
                    · exact his rfl
                    · have := stepAt_deg_strict_mono (k + 1 + s) (k + 1 + i0) (by omega); omega
                  have hlt_iff : ((stepAt (k + 1 + s)).deg < m + 1) ↔ ((stepAt (k + 1 + s)).deg < m) := by omega
                  have hi_iff : (i0 < s + 1) ↔ (i0 < s) := by omega
                  simp only [hlt_iff, hi_iff]
                  rw [R.add_assoc (finSumR _ s), R.add_comm (if (stepAt (k + 1 + s)).deg < m then _ else 0), ← R.add_assoc, ihs]
            have hfN := hflip N; simp only [hi0_lt, ↓reduceIte] at hfN
            rw [← hfN]; exact R.add_le_add_right (ih (by omega)) _
          · have hh0 : sparseH m = 0 := by unfold sparseH; simp only [hex, ↓reduceDIte]
            rw [hh0, C.norm_eq_zero.mpr rfl, R.add_zero]
            refine R.le_trans (ih (by omega)) (finSumR_mono (fun i => ?_) N)
            by_cases hjm : (stepAt (k + 1 + i)).deg < m
            · simp only [hjm, show (stepAt (k + 1 + i)).deg < m + 1 by omega, ↓reduceIte]; exact R.le_refl _
            · simp only [hjm, ↓reduceIte]; split; exact C.norm_nonneg _; exact R.le_refl 0
        · simp only [hgt, ↓reduceIte, C.norm_eq_zero.mpr rfl, R.add_zero]
          refine R.le_trans (ih (by omega)) (finSumR_mono (fun i => ?_) N)
          by_cases hjm : (stepAt (k + 1 + i)).deg < m
          · simp only [hjm, show (stepAt (k + 1 + i)).deg < m + 1 by omega, ↓reduceIte]; exact R.le_refl _
          · simp only [hjm, ↓reduceIte]; split; exact C.norm_nonneg _; exact R.le_refl 0
    have h1 := R.le_trans (hrec N (Nat.le_refl N)) (finSumR_mono (fun i => by
      split; exact R.le_refl _; exact C.norm_nonneg _) N)
    have htail := budgetAt_tail_sum (k + 1) N
    have hnn : 0 ≤ budgetAt (k + 1 + N) := by
      rw [show k + 1 + N = (k + N) + 1 by omega]; exact (buildSteps (k + N)).2.2.2.1.1
    have h2 : finSumR (fun i => C.norm (stepAt (k + 1 + i)).coeff) N ≤ (stepAt k).budget :=
      R.le_trans (by have := R.add_le_add_left hnn (finSumR (fun i => C.norm (stepAt (k + 1 + i)).coeff) N); rwa [R.add_zero] at this) htail
    exact R.le_trans h1 h2
  have hin : InL1 tail := ⟨fun _ => C.norm_nonneg _, (stepAt k).budget, hbound⟩
  exact ⟨hin, tsum_le_of_bound hin hbound⟩

/-! ### 7.3 Main Theorems Resolving Open Question 2 -/

private noncomputable def denseZeroFunc : Seq := neumannInv sparseH

/--
**Theorem 2 (Main Resolution of Bénéteau–Centner Open Question 2 — Dense Exterior Zeros)**:
There exists a cyclic function `f ∈ H^2` (with `f(0) = 1`, `f ∈ l^1 ⊂ H^2`, and `1/f ∈ l^1`)
whose optimal polynomial approximants `{q_n}` have zeros dense in the entire exterior
`{z ∈ C : |z| > 1}`.
-/
theorem dense_exterior_zeros_cyclic_H2 :
    ∃ f : Seq, IsCyclicH2 f ∧ f 0 = 1 ∧
      ∀ z0 : C, 1 < C.norm z0 → ∀ ε : R, 0 < ε →
        ∃ n : Nat, ∃ q : Seq, IsOPA f n q ∧
          ∃ zStar : C, C.norm (zStar - z0) < ε ∧ polyEval n q zStar = 0 := by
  let g := Seq.add Seq.one sparseH
  let f := denseZeroFunc
  have hneu := neumannInv_spec sparseH_zero sparseH_inL1.1 sparseH_inL1.2
  have hf0 : f 0 = 1 := hneu.1
  have hgf : Seq.mul g f = Seq.one := hneu.2.1
  have hfl1 : InL1 f := hneu.2.2.1
  have hfl1_le : l1Norm f ≤ 2 := hneu.2.2.2
  have hfh2 : InH2 f := InH2.of_InL1 hfl1
  have hgl1 : InL1 g := by
    have hone_l1 : InL1 Seq.one := IsPoly.inL1 (n := 0) (fun k hk => by unfold Seq.one; simp only [show k ≠ 0 by omega, ↓reduceIte])
    exact summable_of_le (fun k => C.norm_nonneg _) (fun k => C.norm_add (Seq.one k) (sparseH k))
      (summable_add hone_l1 sparseH_inL1.1)
  have hgl1_le : l1Norm g ≤ 1 + 1 / 2 := by
    have hone_l1 : InL1 Seq.one := IsPoly.inL1 (n := 0) (fun k hk => by unfold Seq.one; simp only [show k ≠ 0 by omega, ↓reduceIte])
    have hone_norm : l1Norm Seq.one ≤ 1 := tsum_le_of_bound hone_l1 (fun N => by
      cases N with
      | zero => exact R.zero_lt_one.1
      | succ m =>
        have hsplit : ∀ (p : Nat → R) (r : Nat), finSumR p (r + 1) = p 0 + finSumR (fun j => p (j + 1)) r := by
          intro p r; induction r with | zero => simp only [finSumR, R.zero_add, R.add_zero] | succ t iht => rw [finSumR, iht, finSumR, R.add_assoc]
        rw [hsplit _ m]; unfold Seq.one; simp only [↓reduceIte]
        have h0 : C.norm (1 : C) = 1 := by change C.norm (C.ofR 1) = 1; rw [C.norm_ofR, R.abs_of_nonneg R.zero_lt_one.1]
        have hrest : finSumR (fun j => C.norm (if j + 1 = 0 then (1 : C) else 0)) m = 0 := by
          have hz : ∀ r, finSumR (fun _ => (0 : R)) r = 0 := by
            intro r; induction r with | zero => rfl | succ t iht => rw [finSumR, iht, R.add_zero]
          rw [finSumR_congr (g := fun _ => (0 : R)) m (fun j _ => by
            simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte, C.norm_eq_zero.mpr rfl])]
          exact hz m
        rw [h0, hrest, R.add_zero]; exact R.le_refl 1)
    have hsum := tsum_mono hgl1 (summable_add hone_l1 sparseH_inL1.1) (fun k => C.norm_add (Seq.one k) (sparseH k))
    rw [tsum_add hone_l1 sparseH_inL1.1] at hsum
    exact R.le_trans hsum (R.add_le_add hone_norm sparseH_inL1.2)
  -- Key approximation estimate at step k: ‖S_k * f - 1‖_2 ≤ 2 * B_k
  have hSk_err : ∀ k : Nat, h2Norm (Seq.sub (Seq.mul (stepAt k).poly f) Seq.one) ≤ 2 * (stepAt k).budget := fun k => by
    have htail := sparseG_tail_l1 k
    have heq : Seq.sub (Seq.mul (stepAt k).poly f) Seq.one = Seq.neg (Seq.mul f (Seq.sub g (stepAt k).poly)) := by
      rw [Seq.mul_sub, Seq.mul_comm f g, hgf, Seq.mul_comm f (stepAt k).poly]
      funext m; change Seq.mul (stepAt k).poly f m - Seq.one m = -(Seq.one m - Seq.mul (stepAt k).poly f m)
      rw [C.sub_eq_add_neg, C.sub_eq_add_neg, C.neg_add, C.neg_neg, C.add_comm]
    rw [heq, (InH2.neg (InH2.mul_l1 hfl1 (InH2.of_InL1 htail.1)).1).2]
    have h1 := (InH2.mul_l1 hfl1 (InH2.of_InL1 htail.1)).2
    have h2 := h2Norm_le_l1Norm htail.1
    exact R.le_trans h1 (R.le_trans (R.mul_le_mul_of_nonneg_left (R.le_trans h2 htail.2) (tsum_nonneg hfl1))
      (R.mul_le_mul_of_nonneg_right hfl1_le (buildSteps k).2.2.2.1.1))
  -- Prove f is cyclic in H^2
  have hf_cyclic : IsCyclicH2 f := by
    refine ⟨hfh2, fun ε hε => ?_⟩
    have h1lt2 : (1 : R) < 2 := R.ofQ_lt.mpr (by
      rw [Q.lt_iff_le_not_le]
      exact ⟨by change QPre.le ⟨1, 1, _⟩ ⟨2, 1, _⟩; unfold QPre.le; dsimp; omega,
             fun h => by change QPre.le ⟨2, 1, _⟩ ⟨1, 1, _⟩ at h; unfold QPre.le at h; dsimp at h; omega⟩)
    obtain ⟨k, hk⟩ := R.exists_pow_gt h1lt2 (R.inv ε)
    refine ⟨(stepAt k).deg, (stepAt k).poly, (buildSteps k).2.1, ?_⟩
    have h1 := hSk_err k
    have h2 := stepAt_budget_pow k
    have h2k_le : 2 * ((1 / 2) * R.inv (R.pow 2 (k + 1))) < ε := by
      have h2h : (2 : R) * (1 / 2) = 1 := by
        change (2 : R) * (1 * R.inv 2) = 1; rw [R.one_mul, R.mul_inv_cancel R.zero_lt_two.2.symm]
      rw [← R.mul_assoc, h2h, R.one_mul]
      have hpow_lt : R.inv ε < R.pow 2 (k + 1) := R.lt_of_lt_of_le hk (R.pow_mono_exp h1lt2.1 (Nat.le_succ k))
      have h2pos := R.pow_pos R.zero_lt_two (k + 1)
      have hm := R.mul_lt_mul_of_pos_right hpow_lt (R.mul_pos hε (R.inv_pos h2pos))
      have eL : R.inv ε * (ε * R.inv (R.pow 2 (k + 1))) = R.inv (R.pow 2 (k + 1)) := by
        rw [← R.mul_assoc, R.mul_comm (R.inv ε), R.mul_inv_cancel hε.2.symm, R.one_mul]
      have eR : R.pow 2 (k + 1) * (ε * R.inv (R.pow 2 (k + 1))) = ε := by
        rw [R.mul_comm ε, ← R.mul_assoc, R.mul_inv_cancel h2pos.2.symm, R.one_mul]
      rwa [eL, eR] at hm
    exact R.lt_of_le_of_lt (R.le_trans h1 (R.mul_le_mul_of_nonneg_left h2 R.zero_lt_two.1)) h2k_le
  refine ⟨f, hf_cyclic, hf0, fun z0 hz0 ε hε => ?_⟩
  obtain ⟨k, hk_ball⟩ := targetBall_dense z0 hz0 hε
  let st := stepAt k
  have hf0_ne : f 0 ≠ 0 := fun h0 => R.zero_lt_one.2 (congrArg C.re (hf0.symm.trans h0)).symm
  obtain ⟨q, hq_opa, _⟩ := opa_exists_unique hfh2 hf0_ne st.deg
  refine ⟨st.deg, q, hq_opa, ?_⟩
  -- Bound ‖q - S_k‖_2 ≤ 6 * st.budget
  have hdiff_poly : IsPoly st.deg (Seq.sub q st.poly) := fun m hm => by
    unfold Seq.sub
    have hst_poly : IsPoly st.deg st.poly := (buildSteps k).2.1
    rw [hq_opa.1 m hm, hst_poly m hm, C.sub_self]
  have hdiff_h2 : h2Norm (Seq.sub q st.poly) ≤ R.ofNat 6 * st.budget := by
    -- ‖q - S_k‖_2 = ‖g * ((q - S_k) * f)‖_2 ≤ (3/2) * ‖(q - S_k) * f‖_2
    have h1 : Seq.sub q st.poly = Seq.mul g (Seq.mul (Seq.sub q st.poly) f) := by
      rw [Seq.mul_comm g, Seq.mul_assoc, Seq.mul_comm f g, hgf, Seq.mul_one]
    have hmul_in : InH2 (Seq.mul (Seq.sub q st.poly) f) := poly_mul_inH2 hdiff_poly hfh2
    have hstep1 : h2Norm (Seq.sub q st.poly) ≤ (1 + 1 / 2) * h2Norm (Seq.mul (Seq.sub q st.poly) f) := by
      have h := R.le_trans (InH2.mul_l1 hgl1 hmul_in).2 (R.mul_le_mul_of_nonneg_right hgl1_le (R.sqrt_nonneg _))
      rwa [← h1] at h
    -- ‖(q - S_k) * f‖_2 ≤ ‖q*f - 1‖_2 + ‖S_k*f - 1‖_2 ≤ 2 * ‖S_k*f - 1‖_2 ≤ 4 * st.budget
    have hsplit : Seq.mul (Seq.sub q st.poly) f =
                  Seq.sub (Seq.sub (Seq.mul q f) Seq.one) (Seq.sub (Seq.mul st.poly f) Seq.one) := by
      rw [Seq.sub_mul]; funext m; unfold Seq.sub
      rw [C.sub_eq_add_neg, C.sub_eq_add_neg, C.sub_eq_add_neg, C.sub_eq_add_neg, C.neg_add, C.neg_neg,
          C.add_assoc (Seq.mul q f m), ← C.add_assoc (-Seq.one m), C.add_comm (-Seq.one m) (-Seq.mul st.poly f m),
          C.add_assoc (-Seq.mul st.poly f m), C.add_comm (-Seq.one m), C.add_neg_cancel, C.add_zero]
    have hone_in : InH2 Seq.one := IsPoly.inH2 (n := 0) (fun m hm => by unfold Seq.one; simp only [show m ≠ 0 by omega, ↓reduceIte])
    have hq_err_le : h2Norm (Seq.sub (Seq.mul q f) Seq.one) ≤ h2Norm (Seq.sub (Seq.mul st.poly f) Seq.one) :=
      R.sqrt_le_sqrt (tsum_nonneg (InH2.sub (poly_mul_inH2 hq_opa.1 hfh2) hone_in).1) (hq_opa.2 st.poly (buildSteps k).2.1)
    have hstep2 : h2Norm (Seq.mul (Seq.sub q st.poly) f) ≤ 4 * st.budget := by
      rw [hsplit]
      have htri := (InH2.sub (InH2.sub (poly_mul_inH2 hq_opa.1 hfh2) hone_in).1
                             (InH2.sub (poly_mul_inH2 (buildSteps k).2.1 hfh2) hone_in).1).2
      have hsum := R.le_trans htri (R.add_le_add hq_err_le (R.le_refl _))
      have hsk := hSk_err k
      have h4 : 2 * st.budget + 2 * st.budget = 4 * st.budget := by rw [← R.right_distrib, r_two_plus_two]
      exact R.le_trans hsum (by rw [← h4]; exact R.add_le_add hsk hsk)
    have h32_4 : (1 + 1 / 2) * (4 * st.budget) = R.ofNat 6 * st.budget := by
      rw [← R.mul_assoc]; congr 1
      rw [R.right_distrib, R.one_mul]
      have h42 : (1 / 2 : R) * 4 = 2 := by
        change (1 * R.inv 2) * 4 = 2
        rw [R.one_mul, ← r_two_plus_two, R.left_distrib, R.mul_comm (R.inv 2) 2, R.mul_inv_cancel R.zero_lt_two.2.symm]
        change R.ofQ 1 + R.ofQ 1 = R.ofQ 2; rw [← R.ofQ_add]
        exact congrArg R.ofQ (Quotient.sound (show QPre.equiv _ _ by unfold QPre.equiv QPre.add; dsimp))
      rw [h42]
      change R.ofQ 4 + R.ofQ 2 = R.ofQ 6; rw [← R.ofQ_add]
      exact congrArg R.ofQ (Quotient.sound (show QPre.equiv _ _ by unfold QPre.equiv QPre.add; dsimp))
    have h12_nn : 0 ≤ (1 : R) + 1 / 2 := R.add_le_add R.zero_lt_one.1 (R.half_pos R.zero_lt_one).1
    exact R.le_trans hstep1 (R.le_trans (R.mul_le_mul_of_nonneg_left hstep2 h12_nn) (by rw [h32_4]; exact R.le_refl _))
  -- Apply simple_zero_perturbation to q on the square Q(st.w, st.δ)!
  have hsp_k : 0 < st.δ ∧
      (∀ z : C, InSquare ⟨st.w.re - st.δ, st.w.re + st.δ, st.w.im - st.δ, st.w.im + st.δ⟩ z →
        C.norm (z - (targetBall k).1) < (targetBall k).2) ∧
      polyEval st.deg st.poly st.w = 0 ∧
      (∀ z : C, InSquare ⟨st.w.re - st.δ, st.w.re + st.δ, st.w.im - st.δ, st.w.im + st.δ⟩ z →
        (z.re = st.w.re - st.δ ∨ z.re = st.w.re + st.δ ∨ z.im = st.w.im - st.δ ∨ z.im = st.w.im + st.δ) →
        st.δ / 2 ≤ C.norm (polyEval st.deg st.poly z)) ∧
      (∀ z : C, InSquare ⟨st.w.re - st.δ, st.w.re + st.δ, st.w.im - st.δ, st.w.im + st.δ⟩ z →
        1 / 2 ≤ C.norm (polyDerivEval st.deg st.poly z)) ∧
      (∀ z : C, InSquare ⟨st.w.re - st.δ, st.w.re + st.δ, st.w.im - st.δ, st.w.im + st.δ⟩ z →
        ∀ p : Seq, IsPoly st.deg p → h2Norm p ≤ R.ofNat 6 * st.budget →
          C.norm (polyEval st.deg p z) < st.δ / 4 ∧ C.norm (polyDerivEval st.deg p z) < 1 / 4) := by
    cases k with
    | zero => exact stepAt_spec_zero.2.2.2.2.2.2.2
    | succ r => exact (stepAt_spec_succ r).2.2.2.2.2.2.2
  obtain ⟨hδ_pos, hsq_in_ball, hSw0, hS_bdry, hSd_lb, hpert⟩ := hsp_k
  have hw_in : InSquare ⟨st.w.re - st.δ, st.w.re + st.δ, st.w.im - st.δ, st.w.im + st.δ⟩ st.w := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · change st.w.re - st.δ ≤ st.w.re; have := R.add_le_add_left (by have := R.neg_le_neg hδ_pos.1; rwa [R.neg_zero] at this) st.w.re; rwa [R.add_zero] at this
    · change st.w.re ≤ st.w.re + st.δ; have := R.add_le_add_left hδ_pos.1 st.w.re; rwa [R.add_zero] at this
    · change st.w.im - st.δ ≤ st.w.im; have := R.add_le_add_left (by have := R.neg_le_neg hδ_pos.1; rwa [R.neg_zero] at this) st.w.im; rwa [R.add_zero] at this
    · change st.w.im ≤ st.w.im + st.δ; have := R.add_le_add_left hδ_pos.1 st.w.im; rwa [R.add_zero] at this
  have hq_center : C.norm (polyEval st.deg q st.w) < st.δ / 4 := by
    have h1 := (hpert st.w hw_in (Seq.sub q st.poly) hdiff_poly hdiff_h2).1
    rwa [polyEval_sub, hSw0, C.sub_eq_add_neg, show -(0 : C) = 0 from C.ext R.neg_zero R.neg_zero, C.add_zero] at h1
  have hq_bdry : ∀ z : C, InSquare ⟨st.w.re - st.δ, st.w.re + st.δ, st.w.im - st.δ, st.w.im + st.δ⟩ z →
      (z.re = st.w.re - st.δ ∨ z.re = st.w.re + st.δ ∨ z.im = st.w.im - st.δ ∨ z.im = st.w.im + st.δ) →
      st.δ / 4 ≤ C.norm (polyEval st.deg q z) := fun z hz hbd => by
    have hS := hS_bdry z hz hbd
    have hp := (hpert z hz (Seq.sub q st.poly) hdiff_poly hdiff_h2).1
    rw [polyEval_sub] at hp
    have hsub := C.norm_sub_ge (polyEval st.deg st.poly z) (polyEval st.deg st.poly z - polyEval st.deg q z)
    have hsimp : polyEval st.deg st.poly z - (polyEval st.deg st.poly z - polyEval st.deg q z) = polyEval st.deg q z := by
      rw [C.sub_eq_add_neg, C.sub_eq_add_neg, C.neg_add, C.neg_neg, ← C.add_assoc, C.add_neg_cancel, C.zero_add]
    have hcomm : C.norm (polyEval st.deg st.poly z - polyEval st.deg q z) = C.norm (polyEval st.deg q z - polyEval st.deg st.poly z) := by
      rw [← C.norm_neg]; congr 1; rw [C.sub_eq_add_neg, C.sub_eq_add_neg, C.neg_add, C.neg_neg, C.add_comm]
    rw [hsimp, hcomm] at hsub
    have h1 := R.add_le_add hS (R.neg_le_neg hp.1)
    have eL : st.δ / 2 + -(st.δ / 4) = st.δ / 4 := by
      have h44 : st.δ / 4 + st.δ / 4 = st.δ / 2 := by
        change st.δ * R.inv 4 + st.δ * R.inv 4 = st.δ * R.inv 2
        rw [← R.left_distrib]; congr 1
        have h1' : 2 * (R.inv 4 + R.inv 4) = 1 := by
          rw [R.left_distrib, ← R.right_distrib, r_two_plus_two, R.mul_inv_cancel r_zero_lt_four.2.symm]
        have h3 := congrArg (R.inv 2 * ·) h1'
        rwa [← R.mul_assoc, R.mul_comm (R.inv 2) 2, R.mul_inv_cancel R.zero_lt_two.2.symm, R.one_mul, R.mul_one] at h3
      have := congrArg (· + -(st.δ / 4)) h44
      rw [R.add_assoc, R.add_neg_cancel, R.add_zero] at this
      exact this.symm
    rw [eL] at h1; exact R.le_trans h1 hsub
  have hq_deriv : ∀ z : C, InSquare ⟨st.w.re - st.δ, st.w.re + st.δ, st.w.im - st.δ, st.w.im + st.δ⟩ z →
      polyDerivEval st.deg q z ≠ 0 := fun z hz h0 => by
    have hSd := hSd_lb z hz
    have hpd := (hpert z hz (Seq.sub q st.poly) hdiff_poly hdiff_h2).2
    rw [polyDerivEval_sub, h0, C.sub_eq_add_neg, C.zero_add, C.norm_neg] at hpd
    have h14_lt_12 : (1 : R) / 4 < 1 / 2 := by
      have h44 : (1 : R) / 4 + 1 / 4 = 1 / 2 := by
        change 1 * R.inv 4 + 1 * R.inv 4 = 1 * R.inv 2
        rw [R.one_mul, R.one_mul]
        have h1' : 2 * (R.inv 4 + R.inv 4) = 1 := by
          rw [R.left_distrib, ← R.right_distrib, r_two_plus_two, R.mul_inv_cancel r_zero_lt_four.2.symm]
        have h3 := congrArg (R.inv 2 * ·) h1'
        rwa [← R.mul_assoc, R.mul_comm (R.inv 2) 2, R.mul_inv_cancel R.zero_lt_two.2.symm, R.one_mul, R.mul_one] at h3
      rw [← h44]; have := R.add_lt_add_left (R.mul_pos R.zero_lt_one (R.inv_pos r_zero_lt_four)) (1 / 4)
      rwa [R.add_zero] at this
    exact R.not_le_of_lt (R.lt_trans hpd h14_lt_12) hSd
  obtain ⟨zStar, hz_in, hz_zero⟩ := simple_zero_perturbation st.deg q st.w hδ_pos hq_center hq_bdry hq_deriv
  exact ⟨zStar, hk_ball zStar (hsq_in_ball zStar hz_in), hz_zero⟩

/-- Open sector with vertex `ζ`, unit direction `u`, cosine threshold `c < 1`, and radius `r0 > 0`. -/
def OpenSector (ζ u : C) (c r0 : R) (z : C) : Prop :=
  0 < C.norm (z - ζ) ∧ C.norm (z - ζ) < r0 ∧ c * C.norm (z - ζ) < ((z - ζ) * C.conj u).re

/--
**Corollary 1 (Direct Negative Answer to Open Question 2 for Sectors)**:
There exists a cyclic function `f ∈ H^2` such that for EVERY `ζ ∈ T` (`|ζ| = 1`),
EVERY direction `u ∈ T` (`|u| = 1`), EVERY cosine threshold `c < 1`, and EVERY radius `r0 > 0`,
if the open sector `OpenSector ζ u c r0` intersects `{z ∈ C : |z| > 1}` (which holds in particular
for every outward sector `0 < (u * C.conj ζ).re`), then the sector is NOT devoid of zeros of OPAs:
it contains a zero of some optimal polynomial approximant `q_n` of `1/f`.
-/
theorem no_zero_free_exterior_sector :
    ∃ f : Seq, IsCyclicH2 f ∧ f 0 = 1 ∧
      ∀ ζ u : C, C.norm ζ = 1 → C.norm u = 1 → ∀ c r0 : R, c < 1 → 0 < r0 →
        (∃ z0 : C, OpenSector ζ u c r0 z0 ∧ 1 < C.norm z0) →
        ∃ n : Nat, ∃ q : Seq, IsOPA f n q ∧
          ∃ zStar : C, OpenSector ζ u c r0 zStar ∧ polyEval n q zStar = 0 := by
  obtain ⟨f, hcyc, hf0, hdense⟩ := dense_exterior_zeros_cyclic_H2
  refine ⟨f, hcyc, hf0, fun ζ u _ hu c r0 _ _ ⟨z0, ⟨h0pos, h0r, h0ang⟩, hz0gt1⟩ => ?_⟩
  -- OpenSector ζ u c r0 is open at z0: find ε > 0 such that B(z0, ε) ⊆ OpenSector ζ u c r0
  have h1 : 0 < r0 - C.norm (z0 - ζ) := by
    rw [R.lt_iff_le_not_le]; refine ⟨R.sub_nonneg.mpr h0r.1, fun hle => ?_⟩
    have := R.add_le_add_right hle (C.norm (z0 - ζ))
    rw [R.zero_add, R.sub_eq_add_neg, R.add_assoc, R.add_comm (-_), R.add_neg_cancel, R.add_zero] at this
    exact R.not_le_of_lt h0r this
  have h2 : 0 < ((z0 - ζ) * C.conj u).re - c * C.norm (z0 - ζ) := by
    rw [R.lt_iff_le_not_le]; refine ⟨R.sub_nonneg.mpr h0ang.1, fun hle => ?_⟩
    have := R.add_le_add_right hle (c * C.norm (z0 - ζ))
    rw [R.zero_add, R.sub_eq_add_neg, R.add_assoc, R.add_comm (-_), R.add_neg_cancel, R.add_zero] at this
    exact R.not_le_of_lt h0ang this
  let K : R := R.abs c + 1
  have hK : 0 < K := R.lt_of_le_of_lt (R.abs_nonneg c) (by have := R.add_lt_add_left R.zero_lt_one (R.abs c); rwa [R.add_zero] at this)
  let ε := R.min (C.norm (z0 - ζ) / 2) (R.min ((r0 - C.norm (z0 - ζ)) / 2)
           ((((z0 - ζ) * C.conj u).re - c * C.norm (z0 - ζ)) * R.inv (2 * K)))
  have hε : 0 < ε := R.lt_min (R.half_pos h0pos) (R.lt_min (R.half_pos h1) (R.mul_pos h2 (R.inv_pos (R.mul_pos R.zero_lt_two hK))))
  obtain ⟨n, q, hq, zStar, hz_dist, hz_zero⟩ := hdense z0 hz0gt1 ε hε
  refine ⟨n, q, hq, zStar, ⟨?_, ?_, ?_⟩, hz_zero⟩
  · -- 0 < |zStar - ζ|
    have hsub := C.norm_sub_ge (z0 - ζ) (z0 - zStar)
    have hsimp : (z0 - ζ) - (z0 - zStar) = zStar - ζ := by
      rw [C.sub_eq_add_neg, C.sub_eq_add_neg, C.sub_eq_add_neg, C.sub_eq_add_neg, C.neg_add, C.neg_neg,
          C.add_comm z0 (-ζ), C.add_assoc (-ζ), ← C.add_assoc z0 (-z0), C.add_neg_cancel, C.zero_add, C.add_comm]
    have hcomm : C.norm (z0 - zStar) = C.norm (zStar - z0) := by
      rw [← C.norm_neg]; congr 1; rw [C.sub_eq_add_neg, C.sub_eq_add_neg, C.neg_add, C.neg_neg, C.add_comm]
    rw [hsimp, hcomm] at hsub
    have hlt1 : C.norm (zStar - z0) < C.norm (z0 - ζ) / 2 := R.lt_of_lt_of_le hz_dist (R.min_le_left _ _)
    have hgt : C.norm (z0 - ζ) / 2 < C.norm (z0 - ζ) - C.norm (zStar - z0) := by
      have := R.add_lt_add_left hlt1 (C.norm (z0 - ζ) / 2 - C.norm (zStar - z0))
      have eL : C.norm (z0 - ζ) / 2 - C.norm (zStar - z0) + C.norm (zStar - z0) = C.norm (z0 - ζ) / 2 := by
        rw [R.sub_eq_add_neg, R.add_assoc, R.add_comm (-_), R.add_neg_cancel, R.add_zero]
      have eR : C.norm (z0 - ζ) / 2 - C.norm (zStar - z0) + C.norm (z0 - ζ) / 2 = C.norm (z0 - ζ) - C.norm (zStar - z0) := by
        rw [R.sub_eq_add_neg, R.add_comm (C.norm (z0 - ζ) / 2) (-_), R.add_assoc, R.half_add_half, R.add_comm, ← R.sub_eq_add_neg]
      rwa [eL, eR] at this
    exact R.lt_of_lt_of_le (R.lt_trans (R.half_pos h0pos) hgt) hsub
  · -- |zStar - ζ| < r0
    have e : zStar - ζ = (zStar - z0) + (z0 - ζ) := by
      rw [C.sub_eq_add_neg, C.sub_eq_add_neg, C.sub_eq_add_neg, C.add_assoc, ← C.add_assoc (-z0) z0,
          C.add_comm (-z0) z0, C.add_neg_cancel, C.zero_add]
    rw [e]
    have hlt2 : C.norm (zStar - z0) < r0 - C.norm (z0 - ζ) :=
      R.lt_of_lt_of_le hz_dist (R.le_trans (R.min_le_right _ _) (R.le_trans (R.min_le_left _ _) (by
        have := R.add_le_add_left (R.half_pos h1).1 ((r0 - C.norm (z0 - ζ)) / 2)
        rwa [R.add_zero, R.half_add_half] at this)))
    have hsum := R.add_lt_add_right hlt2 (C.norm (z0 - ζ))
    rw [R.sub_eq_add_neg, R.add_assoc, R.add_comm (-_), R.add_neg_cancel, R.add_zero] at hsum
    exact R.lt_of_le_of_lt (C.norm_add _ _) hsum
  · -- c * |zStar - ζ| < Re((zStar - ζ) * conj u)
    have e : zStar - ζ = (z0 - ζ) + (zStar - z0) := by
      rw [C.sub_eq_add_neg, C.sub_eq_add_neg, C.sub_eq_add_neg, C.add_comm z0 (-ζ),
          C.add_assoc (-ζ), C.add_comm zStar (-z0),
          ← C.add_assoc z0 (-z0), C.add_neg_cancel, C.zero_add, C.add_comm]
    have hre_diff : ((z0 - ζ) * C.conj u).re - C.norm (zStar - z0) ≤ ((zStar - ζ) * C.conj u).re := by
      rw [e, C.right_distrib]
      change ((z0 - ζ) * C.conj u).re - C.norm (zStar - z0) ≤ ((z0 - ζ) * C.conj u).re + ((zStar - z0) * C.conj u).re
      have hbd : -C.norm (zStar - z0) ≤ ((zStar - z0) * C.conj u).re := by
        have h1 := C.re_le_norm (-((zStar - z0) * C.conj u))
        rw [C.norm_neg, C.norm_mul, C.norm_conj, hu, R.mul_one] at h1
        change -((zStar - z0) * C.conj u).re ≤ C.norm (zStar - z0) at h1
        have h2 := R.neg_le_neg h1; rwa [R.neg_neg] at h2
      exact R.add_le_add_left hbd _
    have hc_diff : c * C.norm (zStar - ζ) ≤ c * C.norm (z0 - ζ) + R.abs c * C.norm (zStar - z0) := by
      have habs : R.abs (C.norm (zStar - ζ) - C.norm (z0 - ζ)) ≤ C.norm (zStar - z0) := by
        rw [R.abs_le]; constructor
        · have h1 := C.norm_sub_ge (z0 - ζ) (z0 - zStar)
          have hsimp : (z0 - ζ) - (z0 - zStar) = zStar - ζ := by
            rw [C.sub_eq_add_neg, C.sub_eq_add_neg, C.sub_eq_add_neg, C.sub_eq_add_neg, C.neg_add, C.neg_neg,
                C.add_comm z0 (-ζ), C.add_assoc (-ζ), ← C.add_assoc z0 (-z0), C.add_neg_cancel, C.zero_add, C.add_comm]
          have hcomm : C.norm (z0 - zStar) = C.norm (zStar - z0) := by
            rw [← C.norm_neg]; congr 1; rw [C.sub_eq_add_neg, C.sub_eq_add_neg, C.neg_add, C.neg_neg, C.add_comm]
          rw [hsimp, hcomm] at h1
          have h2 := R.add_le_add_right h1 (-C.norm (z0 - ζ))
          rw [R.sub_eq_add_neg, R.add_comm (C.norm (z0 - ζ)), R.add_assoc, R.add_neg_cancel, R.add_zero, ← R.sub_eq_add_neg] at h2
          exact h2
        · have h1 := C.norm_sub_ge (zStar - ζ) (z0 - ζ)
          have hsimp : (zStar - ζ) - (z0 - ζ) = zStar - z0 := by
            rw [C.sub_eq_add_neg, C.sub_eq_add_neg, C.sub_eq_add_neg, C.sub_eq_add_neg, C.neg_add, C.neg_neg,
                C.add_assoc zStar (-ζ), ← C.add_assoc (-ζ) (-z0), C.add_comm (-ζ) (-z0),
                C.add_assoc (-z0) (-ζ), C.add_comm (-ζ) ζ, C.add_neg_cancel, C.add_zero]
          rwa [hsimp] at h1
      have hprod : c * (C.norm (zStar - ζ) - C.norm (z0 - ζ)) ≤ R.abs c * C.norm (zStar - z0) := by
        have h1 := R.le_abs_self (c * (C.norm (zStar - ζ) - C.norm (z0 - ζ)))
        rw [R.abs_mul] at h1
        exact R.le_trans h1 (R.mul_le_mul_of_nonneg_left habs (R.abs_nonneg c))
      have h2 := R.add_le_add_left hprod (c * C.norm (z0 - ζ))
      have eL : c * C.norm (z0 - ζ) + c * (C.norm (zStar - ζ) - C.norm (z0 - ζ)) = c * C.norm (zStar - ζ) := by
        rw [← R.left_distrib, R.sub_eq_add_neg, R.add_comm (C.norm (zStar - ζ)), ← R.add_assoc, R.add_neg_cancel, R.zero_add]
      rwa [eL] at h2
    have hK_lt : K * C.norm (zStar - z0) < ((z0 - ζ) * C.conj u).re - c * C.norm (z0 - ζ) := by
      have hlt3 : C.norm (zStar - z0) < (((z0 - ζ) * C.conj u).re - c * C.norm (z0 - ζ)) * R.inv (2 * K) :=
        R.lt_of_lt_of_le hz_dist (R.le_trans (R.min_le_right _ _) (R.min_le_right _ _))
      have hm := R.mul_lt_mul_of_pos_left hlt3 hK
      have eR : K * ((((z0 - ζ) * C.conj u).re - c * C.norm (z0 - ζ)) * R.inv (2 * K)) =
                (((z0 - ζ) * C.conj u).re - c * C.norm (z0 - ζ)) / 2 := by
        have hinv : R.inv (2 * K) = R.inv 2 * R.inv K := by
          have h1' : (2 * K) * (R.inv 2 * R.inv K) = 1 := by
            rw [R.mul_assoc, ← R.mul_assoc K (R.inv 2), R.mul_comm K (R.inv 2), R.mul_assoc (R.inv 2) K,
                R.mul_inv_cancel hK.2.symm, R.mul_one, R.mul_inv_cancel R.zero_lt_two.2.symm]
          have h2' := congrArg (R.inv (2 * K) * ·) h1'
          rw [← R.mul_assoc, R.mul_comm (R.inv _), R.mul_inv_cancel (R.mul_pos R.zero_lt_two hK).2.symm, R.one_mul, R.mul_one] at h2'
          exact h2'.symm
        rw [hinv, R.mul_comm ((((z0 - ζ) * C.conj u).re - c * C.norm (z0 - ζ))), ← R.mul_assoc,
            R.mul_comm (R.inv 2) (R.inv K), ← R.mul_assoc K (R.inv K), R.mul_inv_cancel hK.2.symm, R.one_mul, R.mul_comm]; rfl
      rw [eR] at hm
      exact R.lt_trans hm (by have := R.add_lt_add_left (R.half_pos h2) ((((z0 - ζ) * C.conj u).re - c * C.norm (z0 - ζ)) / 2); rwa [R.add_zero, R.half_add_half] at this)
    -- Combine: c |zStar - ζ| ≤ c |z0 - ζ| + |c| |zStar - z0| < Re((z0 - ζ) conj u) - |zStar - z0| ≤ Re((zStar - ζ) conj u)
    have hmid : c * C.norm (z0 - ζ) + R.abs c * C.norm (zStar - z0) < ((z0 - ζ) * C.conj u).re - C.norm (zStar - z0) := by
      have hKexp : K * C.norm (zStar - z0) = R.abs c * C.norm (zStar - z0) + C.norm (zStar - z0) := by
        unfold K; rw [R.right_distrib, R.one_mul]
      rw [hKexp] at hK_lt
      have h1' := R.add_lt_add_left hK_lt (c * C.norm (z0 - ζ) - C.norm (zStar - z0))
      have eL : c * C.norm (z0 - ζ) - C.norm (zStar - z0) + (R.abs c * C.norm (zStar - z0) + C.norm (zStar - z0)) =
                c * C.norm (z0 - ζ) + R.abs c * C.norm (zStar - z0) := by
        rw [R.sub_eq_add_neg, R.add_comm (R.abs c * C.norm (zStar - z0)), R.add_assoc (c * C.norm (z0 - ζ)),
            ← R.add_assoc (-C.norm (zStar - z0)), R.add_comm (-C.norm (zStar - z0)), R.add_neg_cancel, R.zero_add]
      have eR : c * C.norm (z0 - ζ) - C.norm (zStar - z0) + (((z0 - ζ) * C.conj u).re - c * C.norm (z0 - ζ)) =
                ((z0 - ζ) * C.conj u).re - C.norm (zStar - z0) := by
        rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.add_comm (c * C.norm (z0 - ζ)) (-C.norm (zStar - z0)),
            R.add_assoc (-C.norm (zStar - z0)), R.add_comm (((z0 - ζ) * C.conj u).re),
            ← R.add_assoc (c * C.norm (z0 - ζ)), R.add_neg_cancel, R.zero_add, R.add_comm, ← R.sub_eq_add_neg]
      rwa [eL, eR] at h1'
    exact R.lt_of_le_of_lt hc_diff (R.lt_of_lt_of_le hmid hre_diff)

/--
**Corollary 2 (No Nonempty Exterior Open Region Avoided)**:
For the same cyclic function `f ∈ H^2`, NO nonempty open subset `U` of `{z ∈ C : |z| > 1}`
is devoid of zeros of optimal polynomial approximants of `1/f`.
-/
theorem no_zero_free_exterior_open_region :
    ∃ f : Seq, IsCyclicH2 f ∧ f 0 = 1 ∧
      ∀ U : C → Prop, (∀ z, U z → ∃ ε : R, 0 < ε ∧ ∀ w, C.norm (w - z) < ε → U w) →
        (∃ z0 : C, U z0 ∧ 1 < C.norm z0) →
        ∃ n : Nat, ∃ q : Seq, IsOPA f n q ∧ ∃ zStar : C, U zStar ∧ polyEval n q zStar = 0 := by
  obtain ⟨f, hcyc, hf0, hdense⟩ := dense_exterior_zeros_cyclic_H2
  refine ⟨f, hcyc, hf0, fun U hopen ⟨z0, hz0U, hz0gt1⟩ => ?_⟩
  obtain ⟨ε, hε, hball⟩ := hopen z0 hz0U
  obtain ⟨n, q, hq, zStar, hdist, hzero⟩ := hdense z0 hz0gt1 ε hε
  exact ⟨n, q, hq, zStar, hball zStar hdist, hzero⟩

/-- Every outward sector (`0 < Re(u * conj ζ)`, `|ζ| = |u| = 1`, `c < 1`, `r0 > 0`) intersects `{|z| > 1}`. -/
theorem outward_sector_meets_exterior (ζ u : C) (hζ : C.norm ζ = 1) (hu : C.norm u = 1)
    {c r0 : R} (hc : c < 1) (hr0 : 0 < r0) (hout : 0 < (u * C.conj ζ).re) :
    ∃ z0 : C, OpenSector ζ u c r0 z0 ∧ 1 < C.norm z0 := by
  let t := r0 / 2
  have ht : 0 < t := R.half_pos hr0
  let z0 := ζ + C.ofR t * u
  have hsub : z0 - ζ = C.ofR t * u := by
    unfold z0; rw [C.sub_eq_add_neg, C.add_comm ζ, C.add_assoc, C.add_neg_cancel, C.add_zero]
  have hnorm_sub : C.norm (z0 - ζ) = t := by
    rw [hsub, C.norm_mul, C.norm_ofR, R.abs_of_nonneg ht.1, hu, R.mul_one]
  refine ⟨z0, ⟨by rw [hnorm_sub]; exact ht,
               by rw [hnorm_sub]; have := R.add_lt_add_left ht t; rwa [R.add_zero, R.half_add_half] at this,
               ?_⟩, ?_⟩
  · rw [hnorm_sub, hsub, C.mul_assoc, C.mul_conj_self]
    have hu2 : C.normSq u = 1 := by rw [← C.norm_sq, hu, R.one_mul]
    rw [hu2]
    change c * t < (C.ofR t * C.ofR 1).re
    have hre : (C.ofR t * C.ofR 1).re = t := by
      change t * 1 - 0 * 0 = t; rw [R.mul_one, R.zero_mul, R.sub_eq_add_neg, R.neg_zero, R.add_zero]
    rw [hre]
    have hm := R.mul_lt_mul_of_pos_right hc ht; rwa [R.one_mul] at hm
  · -- |z0|^2 = |ζ|^2 + 2 t Re(u conj ζ) + t^2 |u|^2 = 1 + 2 t Re(u conj ζ) + t^2 > 1
    have hns_gt1 : 1 < C.normSq z0 := by
      unfold z0 C.normSq
      have hζ2 : ζ.re * ζ.re + ζ.im * ζ.im = 1 := by
        change C.normSq ζ = 1; rw [← C.norm_sq, hζ, R.one_mul]
      have hu2 : u.re * u.re + u.im * u.im = 1 := by
        change C.normSq u = 1; rw [← C.norm_sq, hu, R.one_mul]
      have hre_t : (C.ofR t * u).re = t * u.re := by
        change t * u.re - 0 * u.im = _; rw [R.zero_mul, R.sub_eq_add_neg, R.neg_zero, R.add_zero]
      have him_t : (C.ofR t * u).im = t * u.im := by
        change t * u.im + 0 * u.re = _; rw [R.zero_mul, R.add_zero]
      have hre_z : (ζ + C.ofR t * u).re = ζ.re + t * u.re := by change ζ.re + (C.ofR t * u).re = _; rw [hre_t]
      have him_z : (ζ + C.ofR t * u).im = ζ.im + t * u.im := by change ζ.im + (C.ofR t * u).im = _; rw [him_t]
      rw [hre_z, him_z]
      have hcross : (u * C.conj ζ).re = u.re * ζ.re + u.im * ζ.im := by
        change u.re * ζ.re - u.im * (-ζ.im) = _; rw [R.mul_neg, R.sub_eq_add_neg, R.neg_neg]
      have hexp : (ζ.re + t * u.re) * (ζ.re + t * u.re) + (ζ.im + t * u.im) * (ζ.im + t * u.im) =
          (ζ.re * ζ.re + ζ.im * ζ.im) + t * t * (u.re * u.re + u.im * u.im) +
          (t * (u.re * ζ.re + u.im * ζ.im) + t * (u.re * ζ.re + u.im * ζ.im)) := by
        rw [R.left_distrib, R.right_distrib, R.right_distrib, R.left_distrib, R.right_distrib, R.right_distrib]
        have e1 : (t * u.re) * (t * u.re) = t * t * (u.re * u.re) := by
          rw [R.mul_assoc, ← R.mul_assoc u.re t, R.mul_comm u.re t, R.mul_assoc t u.re, ← R.mul_assoc]
        have e2 : (t * u.im) * (t * u.im) = t * t * (u.im * u.im) := by
          rw [R.mul_assoc, ← R.mul_assoc u.im t, R.mul_comm u.im t, R.mul_assoc t u.im, ← R.mul_assoc]
        have e3 : ζ.re * (t * u.re) = t * (u.re * ζ.re) := by
          rw [R.mul_comm ζ.re, R.mul_assoc, R.mul_comm u.re ζ.re]
        have e4 : (t * u.re) * ζ.re = t * (u.re * ζ.re) := R.mul_assoc t u.re ζ.re
        have e5 : ζ.im * (t * u.im) = t * (u.im * ζ.im) := by
          rw [R.mul_comm ζ.im, R.mul_assoc, R.mul_comm u.im ζ.im]
        have e6 : (t * u.im) * ζ.im = t * (u.im * ζ.im) := R.mul_assoc t u.im ζ.im
        rw [e1, e2, e3, e4, e5, e6, R.left_distrib (t * t), R.left_distrib t]
        rw [R.add_comm (t * (u.re * ζ.re)) (t * t * (u.re * u.re)),
            R.add_comm (t * (u.im * ζ.im)) (t * t * (u.im * u.im)),
            R.ring4_add (ζ.re * ζ.re), R.ring4_add (ζ.im * ζ.im),
            R.ring4_add (ζ.re * ζ.re + t * t * (u.re * u.re)),
            R.ring4_add (ζ.re * ζ.re), R.ring4_add (t * (u.re * ζ.re))]
      rw [hexp, hζ2, hu2, R.mul_one, ← hcross]
      have hpos : 0 < t * t + (t * (u * C.conj ζ).re + t * (u * C.conj ζ).re) :=
        R.lt_of_le_of_lt (R.mul_nonneg ht.1 ht.1) (by
          have hp := R.mul_pos ht hout
          have h2p : 0 < t * (u * C.conj ζ).re + t * (u * C.conj ζ).re :=
            R.lt_trans hp (by have := R.add_lt_add_left hp (t * (u * C.conj ζ).re); rwa [R.add_zero] at this)
          have := R.add_lt_add_left h2p (t * t); rwa [R.add_zero] at this)
      rw [R.add_assoc 1]
      have := R.add_lt_add_left hpos 1; rwa [R.add_zero] at this
    apply Classical.byContradiction; intro hnot
    have hle : C.norm z0 ≤ 1 := by
      apply Classical.byContradiction; intro hgt; exact hnot (R.lt_of_not_le hgt)
    have hsq : C.normSq z0 ≤ 1 := by
      rw [← C.norm_sq]; exact R.le_trans (R.mul_le_mul_of_nonneg_left hle (C.norm_nonneg z0)) (by rwa [R.mul_one])
    exact R.not_le_of_lt hns_gt1 hsq

end Form20202

#print axioms Form20202.opa_exists_unique
#print axioms Form20202.opa_zeros_outside_closed_disk
#print axioms Form20202.dense_exterior_zeros_cyclic_H2
#print axioms Form20202.no_zero_free_exterior_sector
#print axioms Form20202.no_zero_free_exterior_open_region
#print axioms Form20202.outward_sector_meets_exterior
