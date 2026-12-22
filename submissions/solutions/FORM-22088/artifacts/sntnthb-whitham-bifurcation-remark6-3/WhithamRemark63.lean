/-!
# Analytic Resolution of Remark 6.3 of Ehrnström–Wahlén (2019)
# ("On Whitham's conjecture of a highest cusped wave for a nonlocal dispersive equation",
#  Ann. Inst. H. Poincaré C, Anal. Non Linéaire 36 (2019), 1603–1637, arXiv:1602.05384)

Self-contained standalone Lean 4 (`v4.36.0`, `Init`-only, zero external imports,
complete proofs depending only on standard axioms `[propext, Classical.choice, Quot.sound]`).

We construct the complete ordered field `R` of real numbers from rational Cauchy sequences,
develop elementary real calculus (limits, continuity, derivatives, IVT, bisection monotonicity),
construct `R.sqrt`, `R.exp`, and `R.tanh` from first principles, and prove completely
analytically that for the Whitham dispersion symbol `m(ξ) = √(tanh(ξ)/ξ)` (`m(0) = 1`):

  μ₂(ξ) = 1 / (m(ξ) - 1) + 1 / (2 * (m(ξ) - m(2ξ)))

has a unique positive root `ξ₀ ∈ (244/100, 245/100)` (corresponding to critical period
`P₀ = 2π / ξ₀ ≈ 2.5708`), with:
  * `μ₂(ξ) < 0` for all `0 < ξ < ξ₀` (subcritical pitchfork for `P > k P₀`),
  * `μ₂(ξ₀) = 0`,
  * `μ₂(ξ) > 0` for all `ξ > ξ₀` (supercritical pitchfork for `P < k P₀`),
  * `μ₄(ξ₀) > 0` (degenerate supercritical pitchfork at `P = k P₀`),

and consequently `μ₂(ξ) ≠ 0 ∨ μ₄(ξ) > 0` for every `ξ > 0`, establishing unconditionally
the nondegeneracy hypothesis of Theorem 6.4 (Global bifurcation) of Ehrnström–Wahlén (2019)
for all finite periods `P > 0`.
-/

namespace WhithamBifurcation

attribute [local instance] Classical.propDecidable

-- ============================================================================
-- SECTION 1: EXACT RATIONALS (Q)
-- ============================================================================

structure QRep where
  num : Int
  den : Nat
  den_pos : 0 < den

namespace QRep

def Equiv (a b : QRep) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

theorem equiv_refl (a : QRep) : Equiv a a := rfl
theorem equiv_symm {a b : QRep} (h : Equiv a b) : Equiv b a := h.symm

theorem equiv_trans {a b c : QRep} (h1 : Equiv a b) (h2 : Equiv b c) : Equiv a c := by
  unfold Equiv at *
  have hbd : 0 < b.den := b.den_pos
  have hb : (b.den : Int) ≠ 0 := by omega
  have h : a.num * (c.den : Int) * (b.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by
    calc a.num * (c.den : Int) * (b.den : Int)
        = (a.num * (b.den : Int)) * (c.den : Int) := by ac_rfl
      _ = (b.num * (a.den : Int)) * (c.den : Int) := by rw [h1]
      _ = (b.num * (c.den : Int)) * (a.den : Int) := by ac_rfl
      _ = (c.num * (b.den : Int)) * (a.den : Int) := by rw [h2]
      _ = c.num * (a.den : Int) * (b.den : Int) := by ac_rfl
  exact Int.eq_of_mul_eq_mul_right hb h

def ofInt (n : Int) : QRep := ⟨n, 1, Nat.zero_lt_one⟩
def ofNat (n : Nat) : QRep := ⟨(n : Int), 1, Nat.zero_lt_one⟩

def add (a b : QRep) : QRep :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def neg (a : QRep) : QRep := ⟨-a.num, a.den, a.den_pos⟩

def mul (a b : QRep) : QRep :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def inv (a : QRep) : QRep :=
  if h : a.num = 0 then ofInt 0
  else if 0 < a.num then ⟨(a.den : Int), a.num.natAbs, by omega⟩
  else ⟨-(a.den : Int), a.num.natAbs, by omega⟩

def abs (a : QRep) : QRep := ⟨(a.num.natAbs : Int), a.den, a.den_pos⟩

def lt (a b : QRep) : Prop := a.num * (b.den : Int) < b.num * (a.den : Int)

theorem add_resp {a a' b b' : QRep} (ha : Equiv a a') (hb : Equiv b b') :
    Equiv (add a b) (add a' b') := by
  unfold Equiv add at *
  simp only [Int.natCast_mul]
  rw [Int.add_mul, Int.add_mul]
  have t1 : a.num * b.den * (a'.den * b'.den) = (a.num * a'.den) * (b.den * b'.den) := by ac_rfl
  have t2 : b.num * a.den * (a'.den * b'.den) = (b.num * b'.den) * (a.den * a'.den) := by ac_rfl
  have t3 : a'.num * b'.den * (a.den * b.den) = (a'.num * a.den) * (b.den * b'.den) := by ac_rfl
  have t4 : b'.num * a'.den * (a.den * b.den) = (b'.num * b.den) * (a.den * a'.den) := by ac_rfl
  rw [t1, t2, t3, t4, ha, hb]

theorem neg_resp {a a' : QRep} (ha : Equiv a a') : Equiv (neg a) (neg a') := by
  unfold Equiv neg at *; rw [Int.neg_mul, Int.neg_mul, ha]

theorem mul_resp {a a' b b' : QRep} (ha : Equiv a a') (hb : Equiv b b') :
    Equiv (mul a b) (mul a' b') := by
  unfold Equiv mul at *
  simp only [Int.natCast_mul]
  calc (a.num * b.num) * (a'.den * b'.den)
      = (a.num * a'.den) * (b.num * b'.den) := by ac_rfl
    _ = (a'.num * a.den) * (b'.num * b.den) := by rw [ha, hb]
    _ = (a'.num * b'.num) * (a.den * b.den) := by ac_rfl

theorem inv_resp {a a' : QRep} (ha : Equiv a a') : Equiv (inv a) (inv a') := by
  unfold Equiv at ha
  have had : (0 : Int) < a.den := Int.natCast_pos.mpr a.den_pos
  have ha'd : (0 : Int) < a'.den := Int.natCast_pos.mpr a'.den_pos
  unfold inv Equiv
  by_cases h0 : a.num = 0
  · have h0' : a'.num = 0 := by
      rw [h0, Int.zero_mul] at ha
      exact (Int.mul_eq_zero.mp ha.symm).resolve_right (by omega)
    simp [h0, h0', ofInt]
  · have h0' : a'.num ≠ 0 := by
      intro h
      rw [h, Int.zero_mul] at ha
      exact h0 ((Int.mul_eq_zero.mp ha).resolve_right (by omega))
    simp only [h0, h0', ↓reduceDIte]
    by_cases hp : 0 < a.num
    · have hp' : 0 < a'.num := by
        have hpos : 0 < a.num * (a'.den : Int) := Int.mul_pos hp ha'd
        rw [ha] at hpos
        exact Classical.byContradiction fun hle => by
          have : a'.num * (a.den : Int) ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
          omega
      simp only [hp, hp', ↓reduceIte]
      have h1 : (a.num.natAbs : Int) = a.num := by omega
      have h2 : (a'.num.natAbs : Int) = a'.num := by omega
      rw [h1, h2]
      calc (a.den : Int) * a'.num = a'.num * (a.den : Int) := Int.mul_comm _ _
        _ = a.num * (a'.den : Int) := ha.symm
        _ = (a'.den : Int) * a.num := Int.mul_comm _ _
    · have hn : a.num < 0 := by omega
      have hp' : ¬ (0 < a'.num) := by
        intro h
        have hpos : 0 < a'.num * (a.den : Int) := Int.mul_pos h had
        rw [← ha] at hpos
        have : a.num * (a'.den : Int) ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
        omega
      simp only [hp, hp', ↓reduceIte]
      have h1 : (a.num.natAbs : Int) = -a.num := by omega
      have h2 : (a'.num.natAbs : Int) = -a'.num := by omega
      rw [h1, h2, Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.neg_mul, Int.mul_neg, Int.neg_neg]
      calc (a.den : Int) * a'.num = a'.num * (a.den : Int) := Int.mul_comm _ _
        _ = a.num * (a'.den : Int) := ha.symm
        _ = (a'.den : Int) * a.num := Int.mul_comm _ _

theorem abs_resp {a a' : QRep} (ha : Equiv a a') : Equiv (abs a) (abs a') := by
  unfold Equiv abs at *
  have hnat : (a.num * (a'.den : Int)).natAbs = (a'.num * (a.den : Int)).natAbs := by rw [ha]
  rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at hnat
  change ((a.num.natAbs : Int) * (a'.den : Int)) = ((a'.num.natAbs : Int) * (a.den : Int))
  rw [← Int.natCast_mul, ← Int.natCast_mul, hnat]

theorem lt_resp {a a' b b' : QRep} (ha : Equiv a a') (hb : Equiv b b') :
    lt a b ↔ lt a' b' := by
  unfold Equiv lt at *
  have h1 : (0 : Int) < (a'.den : Int) * (b'.den : Int) :=
    Int.mul_pos (Int.natCast_pos.mpr a'.den_pos) (Int.natCast_pos.mpr b'.den_pos)
  have h2 : (0 : Int) < (a.den : Int) * (b.den : Int) :=
    Int.mul_pos (Int.natCast_pos.mpr a.den_pos) (Int.natCast_pos.mpr b.den_pos)
  constructor
  · intro h
    have hm := Int.mul_lt_mul_of_pos_right h h1
    have hl : a.num * b.den * (a'.den * b'.den) = a'.num * b'.den * (a.den * b.den) := by
      calc a.num * b.den * (a'.den * b'.den) = (a.num * a'.den) * (b.den * b'.den) := by ac_rfl
        _ = (a'.num * a.den) * (b.den * b'.den) := by rw [ha]
        _ = a'.num * b'.den * (a.den * b.den) := by ac_rfl
    have hr : b.num * a.den * (a'.den * b'.den) = b'.num * a'.den * (a.den * b.den) := by
      calc b.num * a.den * (a'.den * b'.den) = (b.num * b'.den) * (a.den * a'.den) := by ac_rfl
        _ = (b'.num * b.den) * (a.den * a'.den) := by rw [hb]
        _ = b'.num * a'.den * (a.den * b.den) := by ac_rfl
    rw [hl, hr] at hm
    exact Int.lt_of_mul_lt_mul_right hm (by omega)
  · intro h
    have hm := Int.mul_lt_mul_of_pos_right h h2
    have hl : a'.num * b'.den * (a.den * b.den) = a.num * b.den * (a'.den * b'.den) := by
      calc a'.num * b'.den * (a.den * b.den) = (a'.num * a.den) * (b'.den * b.den) := by ac_rfl
        _ = (a.num * a'.den) * (b'.den * b.den) := by rw [← ha]
        _ = a.num * b.den * (a'.den * b'.den) := by ac_rfl
    have hr : b'.num * a'.den * (a.den * b.den) = b.num * a.den * (a'.den * b'.den) := by
      calc b'.num * a'.den * (a.den * b.den) = (b'.num * b.den) * (a'.den * a.den) := by ac_rfl
        _ = (b.num * b'.den) * (a'.den * a.den) := by rw [← hb]
        _ = b.num * a.den * (a'.den * b'.den) := by ac_rfl
    rw [hl, hr] at hm
    exact Int.lt_of_mul_lt_mul_right hm (by omega)

end QRep

def QSetoid : Setoid QRep where
  r := QRep.Equiv
  iseqv := ⟨QRep.equiv_refl, QRep.equiv_symm, QRep.equiv_trans⟩

def Q : Type := Quotient QSetoid

namespace Q

def mk (n : Int) (d : Nat) (h : 0 < d) : Q := Quotient.mk QSetoid ⟨n, d, h⟩
def ofInt (n : Int) : Q := Quotient.mk QSetoid (QRep.ofInt n)
def ofNat (n : Nat) : Q := Quotient.mk QSetoid (QRep.ofNat n)

instance : Zero Q := ⟨ofNat 0⟩
instance : One Q := ⟨ofNat 1⟩
instance (n : Nat) : OfNat Q n := ⟨ofNat n⟩

def add : Q → Q → Q :=
  Quotient.lift₂ (fun a b => Quotient.mk QSetoid (QRep.add a b))
    (fun _ _ _ _ ha hb => Quotient.sound (QRep.add_resp ha hb))

def neg : Q → Q :=
  Quotient.lift (fun a => Quotient.mk QSetoid (QRep.neg a))
    (fun _ _ ha => Quotient.sound (QRep.neg_resp ha))

def sub (a b : Q) : Q := add a (neg b)

def mul : Q → Q → Q :=
  Quotient.lift₂ (fun a b => Quotient.mk QSetoid (QRep.mul a b))
    (fun _ _ _ _ ha hb => Quotient.sound (QRep.mul_resp ha hb))

def inv : Q → Q :=
  Quotient.lift (fun a => Quotient.mk QSetoid (QRep.inv a))
    (fun _ _ ha => Quotient.sound (QRep.inv_resp ha))

def div (a b : Q) : Q := mul a (inv b)

def abs : Q → Q :=
  Quotient.lift (fun a => Quotient.mk QSetoid (QRep.abs a))
    (fun _ _ ha => Quotient.sound (QRep.abs_resp ha))

def lt : Q → Q → Prop :=
  Quotient.lift₂ QRep.lt (fun _ _ _ _ ha hb => propext (QRep.lt_resp ha hb))

def le (a b : Q) : Prop := ¬ lt b a

instance : Add Q := ⟨add⟩
instance : Neg Q := ⟨neg⟩
instance : Sub Q := ⟨sub⟩
instance : Mul Q := ⟨mul⟩
instance : Div Q := ⟨div⟩
instance : LT Q := ⟨lt⟩
instance : LE Q := ⟨le⟩

private theorem sound {a b : QRep} (h : QRep.Equiv a b) :
    Quotient.mk QSetoid a = Quotient.mk QSetoid b := Quotient.sound h

theorem add_comm (a b : Q) : a + b = b + a := by
  induction a using Quotient.ind; induction b using Quotient.ind
  apply sound; unfold QRep.Equiv QRep.add; simp only [Int.natCast_mul]
  rw [Int.add_comm]; ac_rfl

theorem add_assoc (a b c : Q) : a + b + c = a + (b + c) := by
  induction a using Quotient.ind; induction b using Quotient.ind; induction c using Quotient.ind
  apply sound; unfold QRep.Equiv QRep.add; simp only [Int.natCast_mul]
  rw [Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul, Int.add_assoc]
  congr 1
  · ac_rfl
  · congr 1 <;> ac_rfl

theorem zero_add (a : Q) : 0 + a = a := by
  induction a using Quotient.ind
  apply sound; unfold QRep.Equiv QRep.add QRep.ofNat
  simp [Int.zero_mul, Int.zero_add, Int.mul_one, Nat.one_mul]

theorem add_zero (a : Q) : a + 0 = a := by rw [add_comm, zero_add]

theorem add_neg_cancel (a : Q) : a + (-a) = 0 := by
  induction a using Quotient.ind
  apply sound; unfold QRep.Equiv QRep.add QRep.neg QRep.ofNat
  simp [Int.neg_mul, Int.add_right_neg]

theorem neg_add_cancel (a : Q) : -a + a = 0 := by rw [add_comm, add_neg_cancel]

theorem mul_comm (a b : Q) : a * b = b * a := by
  induction a using Quotient.ind; induction b using Quotient.ind
  apply sound; unfold QRep.Equiv QRep.mul; simp only [Int.natCast_mul]; ac_rfl

theorem mul_assoc (a b c : Q) : a * b * c = a * (b * c) := by
  induction a using Quotient.ind; induction b using Quotient.ind; induction c using Quotient.ind
  apply sound; unfold QRep.Equiv QRep.mul; simp only [Int.natCast_mul]; ac_rfl

theorem one_mul (a : Q) : 1 * a = a := by
  induction a using Quotient.ind
  apply sound; unfold QRep.Equiv QRep.mul QRep.ofNat
  simp [Int.one_mul, Nat.one_mul]

theorem mul_one (a : Q) : a * 1 = a := by rw [mul_comm, one_mul]

theorem zero_mul (a : Q) : 0 * a = 0 := by
  induction a using Quotient.ind
  apply sound; unfold QRep.Equiv QRep.mul QRep.ofNat
  simp [Int.zero_mul]

theorem mul_zero (a : Q) : a * 0 = 0 := by rw [mul_comm, zero_mul]

theorem left_distrib (a b c : Q) : a * (b + c) = a * b + a * c := by
  induction a using Quotient.ind; induction b using Quotient.ind; induction c using Quotient.ind
  apply sound; unfold QRep.Equiv QRep.mul QRep.add; simp only [Int.natCast_mul]
  rw [Int.mul_add, Int.add_mul, Int.add_mul]
  congr 1 <;> ac_rfl

theorem right_distrib (a b c : Q) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem mul_inv_cancel {a : Q} (ha : a ≠ 0) : a * inv a = 1 := by
  induction a using Quotient.ind with
  | _ r =>
    have h0 : r.num ≠ 0 := by
      intro h
      apply ha; apply sound; unfold QRep.Equiv QRep.ofNat; simp [h]
    apply sound; unfold QRep.Equiv QRep.mul QRep.inv QRep.ofNat
    simp only [h0, ↓reduceDIte, Int.natCast_mul, Int.mul_one, Int.one_mul, Int.natCast_one]
    by_cases hp : 0 < r.num
    · simp only [hp, ↓reduceIte]
      have : (r.num.natAbs : Int) = r.num := by omega
      rw [this, Int.mul_comm]
    · simp only [hp, ↓reduceIte]
      have : (r.num.natAbs : Int) = -r.num := by omega
      rw [this, Int.mul_neg, Int.mul_neg, Int.mul_comm]

theorem inv_mul_cancel {a : Q} (ha : a ≠ 0) : inv a * a = 1 := by
  rw [mul_comm, mul_inv_cancel ha]

theorem lt_irrefl (a : Q) : ¬ (a < a) := by
  induction a using Quotient.ind
  change ¬ QRep.lt _ _; unfold QRep.lt; exact Int.lt_irrefl _

theorem lt_trans {a b c : Q} (h1 : a < b) (h2 : b < c) : a < c := by
  induction a using Quotient.ind with | _ ra =>
  induction b using Quotient.ind with | _ rb =>
  induction c using Quotient.ind with | _ rc =>
  change QRep.lt ra rb at h1; change QRep.lt rb rc at h2; change QRep.lt ra rc
  unfold QRep.lt at *
  have hbd : (0 : Int) < rb.den := Int.natCast_pos.mpr rb.den_pos
  have hcd : (0 : Int) < rc.den := Int.natCast_pos.mpr rc.den_pos
  have had : (0 : Int) < ra.den := Int.natCast_pos.mpr ra.den_pos
  have m1 := Int.mul_lt_mul_of_pos_right h1 hcd
  have m2 := Int.mul_lt_mul_of_pos_right h2 had
  have eq1 : rb.num * ra.den * rc.den = rb.num * rc.den * ra.den := by ac_rfl
  rw [eq1] at m1
  have m3 := Int.lt_trans m1 m2
  have eq2 : ra.num * rb.den * rc.den = (ra.num * rc.den) * rb.den := by ac_rfl
  have eq3 : rc.num * rb.den * ra.den = (rc.num * ra.den) * rb.den := by ac_rfl
  rw [eq2, eq3] at m3
  exact Int.lt_of_mul_lt_mul_right m3 (by omega)

theorem lt_trichotomy (a b : Q) : a < b ∨ a = b ∨ b < a := by
  induction a using Quotient.ind with | _ ra =>
  induction b using Quotient.ind with | _ rb =>
  change QRep.lt ra rb ∨ Quotient.mk QSetoid ra = Quotient.mk QSetoid rb ∨ QRep.lt rb ra
  unfold QRep.lt
  rcases Int.lt_trichotomy (ra.num * rb.den) (rb.num * ra.den) with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl (sound h))
  · exact Or.inr (Or.inr h)

theorem le_iff_lt_or_eq {a b : Q} : a ≤ b ↔ a < b ∨ a = b := by
  change ¬ (b < a) ↔ a < b ∨ a = b
  rcases lt_trichotomy a b with h | rfl | h
  · exact ⟨fun _ => Or.inl h, fun _ hba => lt_irrefl a (lt_trans h hba)⟩
  · exact ⟨fun _ => Or.inr rfl, fun _ => lt_irrefl a⟩
  · constructor
    · intro hn; exact False.elim (hn h)
    · rintro (hab | rfl)
      · exact False.elim (lt_irrefl a (lt_trans hab h))
      · exact False.elim (lt_irrefl a h)

theorem add_lt_add_left {a b : Q} (h : a < b) (c : Q) : c + a < c + b := by
  induction a using Quotient.ind with | _ ra =>
  induction b using Quotient.ind with | _ rb =>
  induction c using Quotient.ind with | _ rc =>
  change QRep.lt ra rb at h; change QRep.lt (QRep.add rc ra) (QRep.add rc rb)
  unfold QRep.lt QRep.add at *; simp only [Int.natCast_mul]
  have hcd : (0 : Int) < (rc.den : Int) * (rc.den : Int) :=
    Int.mul_pos (Int.natCast_pos.mpr rc.den_pos) (Int.natCast_pos.mpr rc.den_pos)
  have hm := Int.mul_lt_mul_of_pos_right h hcd
  rw [Int.add_mul, Int.add_mul]
  have e1 : rc.num * ra.den * (rc.den * rb.den) = rc.num * rb.den * (rc.den * ra.den) := by ac_rfl
  have e2 : ra.num * rc.den * (rc.den * rb.den) = ra.num * rb.den * (rc.den * rc.den) := by ac_rfl
  have e3 : rb.num * rc.den * (rc.den * ra.den) = rb.num * ra.den * (rc.den * rc.den) := by ac_rfl
  rw [e1, e2, e3]
  exact Int.add_lt_add_left hm _

theorem add_lt_add_right {a b : Q} (h : a < b) (c : Q) : a + c < b + c := by
  rw [add_comm a c, add_comm b c]; exact add_lt_add_left h c

theorem sub_pos {a b : Q} : 0 < b - a ↔ a < b := by
  constructor
  · intro h
    have h1 := add_lt_add_right h a
    rw [zero_add] at h1
    change a < (b + (-a)) + a at h1
    rw [add_assoc, neg_add_cancel, add_zero] at h1
    exact h1
  · intro h
    have h1 := add_lt_add_right h (-a)
    rw [add_neg_cancel] at h1
    exact h1

theorem mul_pos {a b : Q} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  induction a using Quotient.ind with | _ ra =>
  induction b using Quotient.ind with | _ rb =>
  change QRep.lt (QRep.ofNat 0) ra at ha
  change QRep.lt (QRep.ofNat 0) rb at hb
  change QRep.lt (QRep.ofNat 0) (QRep.mul ra rb)
  unfold QRep.lt QRep.ofNat QRep.mul at *
  simp only [Int.natCast_zero, Int.zero_mul, Int.natCast_one, Int.mul_one] at *
  exact Int.mul_pos ha hb

theorem inv_pos {a : Q} (ha : 0 < a) : 0 < inv a := by
  rcases lt_trichotomy (inv a) 0 with h | h | h
  · have h1 : 0 < -inv a := by
      have := add_lt_add_right h (-inv a)
      rw [add_neg_cancel, zero_add] at this; exact this
    have h2 : 0 < a * (-inv a) := mul_pos ha h1
    have hne : a ≠ 0 := fun heq => lt_irrefl 0 (heq ▸ ha)
    have h3 : a * (-inv a) = -(a * inv a) := by
      have : a * (-inv a) + a * inv a = 0 := by rw [← left_distrib, neg_add_cancel, mul_zero]
      have h4 := congrArg (· + -(a * inv a)) this
      rw [add_assoc, add_neg_cancel, add_zero, zero_add] at h4; exact h4
    rw [h3, mul_inv_cancel hne] at h2
    have h5 : (0 : Q) < 1 := by
      change QRep.lt (QRep.ofNat 0) (QRep.ofNat 1); unfold QRep.lt QRep.ofNat; decide
    have h6 := add_lt_add_right h2 1
    rw [zero_add, neg_add_cancel] at h6
    exact False.elim (lt_irrefl 0 (lt_trans h5 h6))
  · have hne : a ≠ 0 := fun heq => lt_irrefl 0 (heq ▸ ha)
    have h1 := mul_inv_cancel hne
    rw [h, mul_zero] at h1
    have h5 : (0 : Q) < 1 := by
      change QRep.lt (QRep.ofNat 0) (QRep.ofNat 1); unfold QRep.lt QRep.ofNat; decide
    rw [← h1] at h5
    exact False.elim (lt_irrefl 0 h5)
  · exact h

theorem div_pos {a b : Q} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := mul_pos ha (inv_pos hb)

theorem neg_neg (a : Q) : -(-a) = a := by
  have h : -(-a) + (-a) = a + (-a) := by rw [neg_add_cancel, add_neg_cancel]
  have h2 := congrArg (· + a) h
  rw [add_assoc, neg_add_cancel, add_zero, add_assoc, neg_add_cancel, add_zero] at h2
  exact h2

theorem neg_add (a b : Q) : -(a + b) = -a + -b := by
  have h : -(a + b) + (a + b) = (-a + -b) + (a + b) := by
    rw [neg_add_cancel]; symm
    calc (-a + -b) + (a + b) = (-a + a) + (-b + b) := by
          rw [add_assoc, ← add_assoc (-b) a b, add_comm (-b) a, add_assoc a (-b) b, ← add_assoc]
      _ = 0 + 0 := by rw [neg_add_cancel, neg_add_cancel]
      _ = 0 := zero_add 0
  have h2 := congrArg (· + -(a + b)) h
  rw [add_assoc, add_neg_cancel, add_zero, add_assoc, add_neg_cancel, add_zero] at h2
  exact h2

theorem neg_mul (a b : Q) : (-a) * b = -(a * b) := by
  have h : (-a) * b + a * b = 0 := by rw [← right_distrib, neg_add_cancel, zero_mul]
  have h2 := congrArg (· + -(a * b)) h
  rw [add_assoc, add_neg_cancel, add_zero, zero_add] at h2
  exact h2

theorem mul_neg (a b : Q) : a * (-b) = -(a * b) := by rw [mul_comm, neg_mul, mul_comm]

theorem sub_eq_add_neg (a b : Q) : a - b = a + -b := rfl
theorem sub_self (a : Q) : a - a = 0 := add_neg_cancel a
theorem sub_mul (a b c : Q) : (a - b) * c = a * c - b * c := by
  rw [sub_eq_add_neg, sub_eq_add_neg, right_distrib, neg_mul]
theorem mul_sub (a b c : Q) : a * (b - c) = a * b - a * c := by
  rw [sub_eq_add_neg, sub_eq_add_neg, left_distrib, mul_neg]

theorem abs_nonneg (a : Q) : 0 ≤ abs a := by
  induction a using Quotient.ind with | _ r =>
  change ¬ QRep.lt (QRep.abs r) (QRep.ofNat 0)
  unfold QRep.lt QRep.abs QRep.ofNat
  simp only [Int.natCast_one, Int.mul_one, Int.natCast_zero, Int.zero_mul]
  omega

theorem abs_of_nonneg {a : Q} (h : 0 ≤ a) : abs a = a := by
  induction a using Quotient.ind with | _ r =>
  change ¬ QRep.lt r (QRep.ofNat 0) at h
  unfold QRep.lt QRep.ofNat at h
  simp only [Int.natCast_one, Int.mul_one, Int.natCast_zero, Int.zero_mul] at h
  apply sound; unfold QRep.Equiv QRep.abs
  have : (r.num.natAbs : Int) = r.num := by omega
  rw [this]

theorem abs_of_neg {a : Q} (h : a < 0) : abs a = -a := by
  induction a using Quotient.ind with | _ r =>
  change QRep.lt r (QRep.ofNat 0) at h
  unfold QRep.lt QRep.ofNat at h
  simp only [Int.natCast_one, Int.mul_one, Int.natCast_zero, Int.zero_mul] at h
  apply sound; unfold QRep.Equiv QRep.abs QRep.neg
  have : (r.num.natAbs : Int) = -r.num := by omega
  rw [this]

theorem abs_neg (a : Q) : abs (-a) = abs a := by
  induction a using Quotient.ind with | _ r =>
  apply sound; unfold QRep.Equiv QRep.abs QRep.neg; simp [Int.natAbs_neg]

theorem abs_sub_comm (a b : Q) : abs (a - b) = abs (b - a) := by
  have : a - b = -(b - a) := by
    change a + (-b) = -(b + (-a)); rw [neg_add, neg_neg, add_comm]
  rw [this, abs_neg]

theorem abs_lt {a b : Q} : abs a < b ↔ -b < a ∧ a < b := by
  rcases lt_trichotomy a 0 with h | rfl | h
  · rw [abs_of_neg h]
    constructor
    · intro hna
      refine ⟨?_, lt_trans h (lt_trans (by
        have := add_lt_add_right h (-a); rw [add_neg_cancel, zero_add] at this; exact this) hna)⟩
      have := add_lt_add_right hna (a + -b)
      have hl : -a + (a + -b) = -b := by rw [← add_assoc, neg_add_cancel, zero_add]
      have hr : b + (a + -b) = a := by rw [add_comm a (-b), ← add_assoc, add_neg_cancel, zero_add]
      rw [hl, hr] at this; exact this
    · rintro ⟨h1, _⟩
      have := add_lt_add_right h1 (b + -a)
      have hl : -b + (b + -a) = -a := by rw [← add_assoc, neg_add_cancel, zero_add]
      have hr : a + (b + -a) = b := by rw [add_comm b (-a), ← add_assoc, add_neg_cancel, zero_add]
      rw [hl, hr] at this; exact this
  · rw [abs_of_nonneg (le_iff_lt_or_eq.mpr (Or.inr rfl))]
    constructor
    · intro hb
      refine ⟨?_, hb⟩
      have := add_lt_add_right hb (-b); rw [zero_add, add_neg_cancel] at this; exact this
    · exact fun h => h.2
  · rw [abs_of_nonneg (le_iff_lt_or_eq.mpr (Or.inl h))]
    constructor
    · intro hab
      refine ⟨?_, hab⟩
      have hnb : -b < 0 := by
        have := add_lt_add_right (lt_trans h hab) (-b)
        rw [zero_add, add_neg_cancel] at this; exact this
      exact lt_trans hnb h
    · exact fun h => h.2

theorem abs_add_le (a b : Q) : abs (a + b) ≤ abs a + abs b := by
  induction a using Quotient.ind with | _ ra =>
  induction b using Quotient.ind with | _ rb =>
  change ¬ QRep.lt (QRep.add (QRep.abs ra) (QRep.abs rb)) (QRep.abs (QRep.add ra rb))
  unfold QRep.lt QRep.add QRep.abs; simp only [Int.natCast_mul]
  have hd : (0 : Int) < (ra.den : Int) * (rb.den : Int) :=
    Int.mul_pos (Int.natCast_pos.mpr ra.den_pos) (Int.natCast_pos.mpr rb.den_pos)
  intro hlt
  have h2 := Int.lt_of_mul_lt_mul_right hlt (by omega)
  have hrad : (0 : Int) < ra.den := Int.natCast_pos.mpr ra.den_pos
  have hrbd : (0 : Int) < rb.den := Int.natCast_pos.mpr rb.den_pos
  have hA : ra.num * (rb.den : Int) ≤ (ra.num.natAbs : Int) * (rb.den : Int) :=
    Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
  have hA' : -(ra.num * (rb.den : Int)) ≤ (ra.num.natAbs : Int) * (rb.den : Int) := by
    rw [← Int.neg_mul]; exact Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
  have hB : rb.num * (ra.den : Int) ≤ (rb.num.natAbs : Int) * (ra.den : Int) :=
    Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
  have hB' : -(rb.num * (ra.den : Int)) ≤ (rb.num.natAbs : Int) * (ra.den : Int) := by
    rw [← Int.neg_mul]; exact Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
  omega

theorem abs_mul (a b : Q) : abs (a * b) = abs a * abs b := by
  induction a using Quotient.ind with | _ ra =>
  induction b using Quotient.ind with | _ rb =>
  apply sound; unfold QRep.Equiv QRep.abs QRep.mul; simp [Int.natAbs_mul]

theorem ofNat_add (m n : Nat) : ofNat (m + n) = ofNat m + ofNat n := by
  apply sound; unfold QRep.Equiv QRep.ofNat QRep.add; simp [Int.natCast_add]

theorem ofNat_mul (m n : Nat) : ofNat (m * n) = ofNat m * ofNat n := by
  apply sound; unfold QRep.Equiv QRep.ofNat QRep.mul; simp [Int.natCast_mul]

theorem ofNat_pos {n : Nat} (h : 0 < n) : (0 : Q) < ofNat n := by
  change QRep.lt (QRep.ofNat 0) (QRep.ofNat n)
  unfold QRep.lt QRep.ofNat; simp; exact h

theorem two_pos : (0 : Q) < 2 := ofNat_pos (by decide)

theorem half_pos {ε : Q} (h : 0 < ε) : 0 < ε / 2 := div_pos h two_pos

theorem half_add_half (ε : Q) : ε / 2 + ε / 2 = ε := by
  have h2 : (2 : Q) ≠ 0 := fun h => lt_irrefl 0 (h ▸ two_pos)
  calc ε / 2 + ε / 2 = ε * inv 2 + ε * inv 2 := rfl
    _ = ε * (inv 2 + inv 2) := (left_distrib _ _ _).symm
    _ = ε * ((1 + 1) * inv 2) := by rw [right_distrib, one_mul]
    _ = ε * (2 * inv 2) := by
        have : (1 : Q) + 1 = 2 := (ofNat_add 1 1).symm; rw [this]
    _ = ε * 1 := by rw [mul_inv_cancel h2]
    _ = ε := mul_one ε

theorem archimedean (a : Q) : ∃ n : Nat, a < ofNat n := by
  induction a using Quotient.ind with | _ r =>
  refine ⟨r.num.natAbs + 1, ?_⟩
  change QRep.lt r (QRep.ofNat (r.num.natAbs + 1))
  unfold QRep.lt QRep.ofNat
  simp only [Int.natCast_one, Int.mul_one, Int.natCast_add]
  have hd : (1 : Int) ≤ r.den := Int.ofNat_le.mpr r.den_pos
  have h2 : (r.num.natAbs : Int) + 1 ≤ ((r.num.natAbs : Int) + 1) * (r.den : Int) := by
    calc (r.num.natAbs : Int) + 1 = ((r.num.natAbs : Int) + 1) * 1 := (Int.mul_one _).symm
      _ ≤ ((r.num.natAbs : Int) + 1) * (r.den : Int) :=
        Int.mul_le_mul_of_nonneg_left hd (by omega)
  omega

theorem exists_inv_nat_lt {ε : Q} (h : 0 < ε) : ∃ n : Nat, inv (ofNat (n + 1)) < ε := by
  rcases archimedean (inv ε) with ⟨n, hn⟩
  refine ⟨n, ?_⟩
  have hne : ε ≠ 0 := fun heq => lt_irrefl 0 (heq ▸ h)
  have h1 : ofNat n < ofNat (n + 1) := by
    change QRep.lt (QRep.ofNat n) (QRep.ofNat (n + 1))
    unfold QRep.lt QRep.ofNat; simp only [Int.natCast_one, Int.mul_one, Int.natCast_add]; omega
  have h2 : inv ε < ofNat (n + 1) := lt_trans hn h1
  have hnp : (0 : Q) < ofNat (n + 1) := ofNat_pos (Nat.succ_pos n)
  have hnp_ne : ofNat (n + 1) ≠ 0 := fun heq => lt_irrefl 0 (heq ▸ hnp)
  have h3 := mul_pos (sub_pos.mpr h2) (mul_pos h (inv_pos hnp))
  have h4 : (ofNat (n + 1) - inv ε) * (ε * inv (ofNat (n + 1))) = ε - inv (ofNat (n + 1)) := by
    change (ofNat (n + 1) + -inv ε) * (ε * inv (ofNat (n + 1))) = ε + -inv (ofNat (n + 1))
    rw [right_distrib, neg_mul]
    have t1 : ofNat (n + 1) * (ε * inv (ofNat (n + 1))) = ε := by
      rw [mul_comm ε, ← mul_assoc, mul_inv_cancel hnp_ne, one_mul]
    have t2 : inv ε * (ε * inv (ofNat (n + 1))) = inv (ofNat (n + 1)) := by
      rw [← mul_assoc, inv_mul_cancel hne, one_mul]
    rw [t1, t2]
  rw [h4] at h3
  exact sub_pos.mp h3

end Q

-- ============================================================================
-- SECTION 2: REAL NUMBERS (R) VIA CAUCHY SEQUENCES OF Q
-- ============================================================================

structure CSeq where
  seq : Nat → Q
  cauchy : ∀ ε : Q, 0 < ε → ∃ N : Nat, ∀ m n, N ≤ m → N ≤ n → Q.abs (seq m - seq n) < ε

namespace CSeq

def Equiv (a b : CSeq) : Prop :=
  ∀ ε : Q, 0 < ε → ∃ N : Nat, ∀ n, N ≤ n → Q.abs (a.seq n - b.seq n) < ε

theorem equiv_refl (a : CSeq) : Equiv a a := by
  intro ε hε
  refine ⟨0, fun n _ => ?_⟩
  have : a.seq n - a.seq n = 0 := Q.add_neg_cancel _
  rw [this, Q.abs_of_nonneg (Q.le_iff_lt_or_eq.mpr (Or.inr rfl))]
  exact hε

theorem equiv_symm {a b : CSeq} (h : Equiv a b) : Equiv b a := by
  intro ε hε
  rcases h ε hε with ⟨N, hN⟩
  exact ⟨N, fun n hn => by rw [Q.abs_sub_comm]; exact hN n hn⟩

theorem equiv_trans {a b c : CSeq} (h1 : Equiv a b) (h2 : Equiv b c) : Equiv a c := by
  intro ε hε
  rcases h1 (ε / 2) (Q.half_pos hε) with ⟨N1, hN1⟩
  rcases h2 (ε / 2) (Q.half_pos hε) with ⟨N2, hN2⟩
  refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
  have hsplit : a.seq n - c.seq n = (a.seq n - b.seq n) + (b.seq n - c.seq n) := by
    change a.seq n + -c.seq n = (a.seq n + -b.seq n) + (b.seq n + -c.seq n)
    rw [Q.add_assoc, ← Q.add_assoc (-b.seq n), Q.neg_add_cancel, Q.zero_add]
  rw [hsplit]
  have hle := Q.abs_add_le (a.seq n - b.seq n) (b.seq n - c.seq n)
  have hlt1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have hlt2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have hsum : Q.abs (a.seq n - b.seq n) + Q.abs (b.seq n - c.seq n) < ε := by
    rw [← Q.half_add_half ε]
    exact Q.lt_trans (Q.add_lt_add_right hlt1 _) (Q.add_lt_add_left hlt2 _)
  rcases Q.le_iff_lt_or_eq.mp hle with h | h
  · exact Q.lt_trans h hsum
  · rw [h]; exact hsum

def const (q : Q) : CSeq where
  seq := fun _ => q
  cauchy := fun ε hε => ⟨0, fun _ _ _ _ => by
    have : q - q = 0 := Q.add_neg_cancel q
    rw [this, Q.abs_of_nonneg (Q.le_iff_lt_or_eq.mpr (Or.inr rfl))]
    exact hε⟩

theorem bounded (a : CSeq) : ∃ B : Q, 0 < B ∧ ∀ n, Q.abs (a.seq n) < B := by
  have h1 : (0 : Q) < 1 := Q.ofNat_pos (Nat.zero_lt_one)
  rcases a.cauchy 1 h1 with ⟨N, hN⟩
  have aux : ∀ k : Nat, ∃ M : Q, 0 < M ∧ ∀ i ≤ k, Q.abs (a.seq i) < M := by
    intro k
    induction k with
    | zero =>
      refine ⟨Q.abs (a.seq 0) + 1, ?_, fun i hi => ?_⟩
      · have hnn := Q.abs_nonneg (a.seq 0)
        rcases Q.le_iff_lt_or_eq.mp hnn with h | h
        · have hstep := Q.add_lt_add_left h1 (Q.abs (a.seq 0))
          rw [Q.add_zero] at hstep; exact Q.lt_trans h hstep
        · rw [← h, Q.zero_add]; exact h1
      · have : i = 0 := by omega
        subst this
        have hstep := Q.add_lt_add_left h1 (Q.abs (a.seq 0))
        rw [Q.add_zero] at hstep; exact hstep
    | succ k ih =>
      rcases ih with ⟨M, hM, hMk⟩
      refine ⟨M + Q.abs (a.seq (k + 1)) + 1, ?_, fun i hi => ?_⟩
      · have hnn := Q.abs_nonneg (a.seq (k + 1))
        have hM2 : 0 < M + Q.abs (a.seq (k + 1)) := by
          rcases Q.le_iff_lt_or_eq.mp hnn with h | h
          · have hstep := Q.add_lt_add_left h M; rw [Q.add_zero] at hstep; exact Q.lt_trans hM hstep
          · rw [← h, Q.add_zero]; exact hM
        have hstep := Q.add_lt_add_left h1 (M + Q.abs (a.seq (k + 1)))
        rw [Q.add_zero] at hstep; exact Q.lt_trans hM2 hstep
      · by_cases hik : i ≤ k
        · have hlt := hMk i hik
          have hnn := Q.abs_nonneg (a.seq (k + 1))
          have hstep2 : M + Q.abs (a.seq (k + 1)) < M + Q.abs (a.seq (k + 1)) + 1 := by
            have := Q.add_lt_add_left h1 (M + Q.abs (a.seq (k + 1)))
            rw [Q.add_zero] at this; exact this
          rcases Q.le_iff_lt_or_eq.mp hnn with h | h
          · have hstep1 := Q.add_lt_add_left h M; rw [Q.add_zero] at hstep1
            exact Q.lt_trans hlt (Q.lt_trans hstep1 hstep2)
          · rw [← h, Q.add_zero] at hstep2 ⊢
            exact Q.lt_trans hlt hstep2
        · have : i = k + 1 := by omega
          subst this
          have hstep1 := Q.add_lt_add_right hM (Q.abs (a.seq (k + 1)))
          rw [Q.zero_add] at hstep1
          have hstep2 := Q.add_lt_add_left h1 (M + Q.abs (a.seq (k + 1)))
          rw [Q.add_zero] at hstep2
          exact Q.lt_trans hstep1 hstep2
  rcases aux N with ⟨M, hM, hMN⟩
  have hM1 : M < M + 1 := by
    have := Q.add_lt_add_left h1 M; rw [Q.add_zero] at this; exact this
  refine ⟨M + 1, Q.lt_trans hM hM1, fun n => ?_⟩
  by_cases hn : n ≤ N
  · exact Q.lt_trans (hMN n hn) hM1
  · have hge : N ≤ n := by omega
    have hsplit : a.seq n = (a.seq n - a.seq N) + a.seq N := by
      change a.seq n = (a.seq n + -a.seq N) + a.seq N
      rw [Q.add_assoc, Q.neg_add_cancel, Q.add_zero]
    rw [hsplit]
    have hle := Q.abs_add_le (a.seq n - a.seq N) (a.seq N)
    have ht1 := hN n N hge (Nat.le_refl N)
    have ht2 := hMN N (Nat.le_refl N)
    have hsum : Q.abs (a.seq n - a.seq N) + Q.abs (a.seq N) < 1 + M :=
      Q.lt_trans (Q.add_lt_add_right ht1 _) (Q.add_lt_add_left ht2 _)
    rw [Q.add_comm 1 M] at hsum
    rcases Q.le_iff_lt_or_eq.mp hle with h | h
    · exact Q.lt_trans h hsum
    · rw [h]; exact hsum

def add (a b : CSeq) : CSeq where
  seq := fun n => a.seq n + b.seq n
  cauchy := fun ε hε => by
    rcases a.cauchy (ε / 2) (Q.half_pos hε) with ⟨N1, hN1⟩
    rcases b.cauchy (ε / 2) (Q.half_pos hε) with ⟨N2, hN2⟩
    refine ⟨Nat.max N1 N2, fun m n hm hn => ?_⟩
    have hsplit : (a.seq m + b.seq m) - (a.seq n + b.seq n) =
        (a.seq m - a.seq n) + (b.seq m - b.seq n) := by
      change (a.seq m + b.seq m) + -(a.seq n + b.seq n) =
        (a.seq m + -a.seq n) + (b.seq m + -b.seq n)
      rw [Q.neg_add]
      rw [Q.add_assoc (a.seq m), ← Q.add_assoc (b.seq m), Q.add_comm (b.seq m) (-a.seq n),
          Q.add_assoc (-a.seq n), ← Q.add_assoc (a.seq m)]
    rw [hsplit]
    have hle := Q.abs_add_le (a.seq m - a.seq n) (b.seq m - b.seq n)
    have h1 := hN1 m n (Nat.le_trans (Nat.le_max_left _ _) hm) (Nat.le_trans (Nat.le_max_left _ _) hn)
    have h2 := hN2 m n (Nat.le_trans (Nat.le_max_right _ _) hm) (Nat.le_trans (Nat.le_max_right _ _) hn)
    have hsum : Q.abs (a.seq m - a.seq n) + Q.abs (b.seq m - b.seq n) < ε := by
      rw [← Q.half_add_half ε]
      exact Q.lt_trans (Q.add_lt_add_right h1 _) (Q.add_lt_add_left h2 _)
    rcases Q.le_iff_lt_or_eq.mp hle with h | h
    · exact Q.lt_trans h hsum
    · rw [h]; exact hsum

def neg (a : CSeq) : CSeq where
  seq := fun n => -(a.seq n)
  cauchy := fun ε hε => by
    rcases a.cauchy ε hε with ⟨N, hN⟩
    refine ⟨N, fun m n hm hn => ?_⟩
    have : -(a.seq m) - -(a.seq n) = -(a.seq m - a.seq n) := by
      change -a.seq m + -(-a.seq n) = -(a.seq m + -a.seq n); rw [Q.neg_add]
    rw [this, Q.abs_neg]
    exact hN m n hm hn

def mul (a b : CSeq) : CSeq where
  seq := fun n => a.seq n * b.seq n
  cauchy := fun ε hε => by
    rcases a.bounded with ⟨Ba, hBa, haB⟩
    rcases b.bounded with ⟨Bb, hBb, hbB⟩
    have hεa : 0 < (ε / 2) / Bb := Q.div_pos (Q.half_pos hε) hBb
    have hεb : 0 < (ε / 2) / Ba := Q.div_pos (Q.half_pos hε) hBa
    rcases a.cauchy ((ε / 2) / Bb) hεa with ⟨N1, hN1⟩
    rcases b.cauchy ((ε / 2) / Ba) hεb with ⟨N2, hN2⟩
    refine ⟨Nat.max N1 N2, fun m n hm hn => ?_⟩
    have hsplit : a.seq m * b.seq m - a.seq n * b.seq n =
        (a.seq m - a.seq n) * b.seq m + a.seq n * (b.seq m - b.seq n) := by
      change a.seq m * b.seq m + -(a.seq n * b.seq n) =
        (a.seq m + -a.seq n) * b.seq m + a.seq n * (b.seq m + -b.seq n)
      rw [Q.right_distrib, Q.left_distrib, Q.neg_mul, Q.mul_neg]
      rw [Q.add_assoc, ← Q.add_assoc (-(a.seq n * b.seq m)), Q.neg_add_cancel, Q.zero_add]
    rw [hsplit]
    have hle := Q.abs_add_le ((a.seq m - a.seq n) * b.seq m) (a.seq n * (b.seq m - b.seq n))
    rw [Q.abs_mul, Q.abs_mul] at hle
    have h1 := hN1 m n (Nat.le_trans (Nat.le_max_left _ _) hm) (Nat.le_trans (Nat.le_max_left _ _) hn)
    have h2 := hN2 m n (Nat.le_trans (Nat.le_max_right _ _) hm) (Nat.le_trans (Nat.le_max_right _ _) hn)
    have ht1 : Q.abs (a.seq m - a.seq n) * Q.abs (b.seq m) < ε / 2 := by
      have hsub := Q.mul_pos (Q.sub_pos.mpr h1) hBb
      have hbb_ne : Bb ≠ 0 := fun h => Q.lt_irrefl 0 (h ▸ hBb)
      have hmul1 : Q.abs (a.seq m - a.seq n) * Bb < ε / 2 := by
        have hstep : ((ε / 2) / Bb - Q.abs (a.seq m - a.seq n)) * Bb = ε / 2 - Q.abs (a.seq m - a.seq n) * Bb := by
          change ((ε / 2) * Q.inv Bb + -Q.abs (a.seq m - a.seq n)) * Bb = ε / 2 + -(Q.abs (a.seq m - a.seq n) * Bb)
          rw [Q.right_distrib, Q.mul_assoc, Q.inv_mul_cancel hbb_ne, Q.mul_one, Q.neg_mul]
        rw [hstep] at hsub; exact Q.sub_pos.mp hsub
      have hnn := Q.abs_nonneg (a.seq m - a.seq n)
      rcases Q.le_iff_lt_or_eq.mp hnn with hp | heq
      · have hstep := Q.mul_pos hp (Q.sub_pos.mpr (hbB m))
        have hrew : Q.abs (a.seq m - a.seq n) * (Bb - Q.abs (b.seq m)) =
            Q.abs (a.seq m - a.seq n) * Bb - Q.abs (a.seq m - a.seq n) * Q.abs (b.seq m) := by
          change _ * (Bb + -_) = _ + -_; rw [Q.left_distrib, Q.mul_neg]
        rw [hrew] at hstep; exact Q.lt_trans (Q.sub_pos.mp hstep) hmul1
      · rw [← heq, Q.zero_mul]; exact Q.half_pos hε
    have ht2 : Q.abs (a.seq n) * Q.abs (b.seq m - b.seq n) < ε / 2 := by
      have hsub := Q.mul_pos hBa (Q.sub_pos.mpr h2)
      have hba_ne : Ba ≠ 0 := fun h => Q.lt_irrefl 0 (h ▸ hBa)
      have hmul2 : Ba * Q.abs (b.seq m - b.seq n) < ε / 2 := by
        have hstep : Ba * ((ε / 2) / Ba - Q.abs (b.seq m - b.seq n)) = ε / 2 - Ba * Q.abs (b.seq m - b.seq n) := by
          change Ba * ((ε / 2) * Q.inv Ba + -Q.abs (b.seq m - b.seq n)) = ε / 2 + -(Ba * Q.abs (b.seq m - b.seq n))
          rw [Q.left_distrib, Q.mul_neg, Q.mul_comm (ε / 2), ← Q.mul_assoc, Q.mul_inv_cancel hba_ne, Q.one_mul]
        rw [hstep] at hsub; exact Q.sub_pos.mp hsub
      have hnn := Q.abs_nonneg (b.seq m - b.seq n)
      rcases Q.le_iff_lt_or_eq.mp hnn with hp | heq
      · have hstep := Q.mul_pos (Q.sub_pos.mpr (haB n)) hp
        have hrew : (Ba - Q.abs (a.seq n)) * Q.abs (b.seq m - b.seq n) =
            Ba * Q.abs (b.seq m - b.seq n) - Q.abs (a.seq n) * Q.abs (b.seq m - b.seq n) := by
          change (Ba + -_) * _ = _ + -_; rw [Q.right_distrib, Q.neg_mul]
        rw [hrew] at hstep; exact Q.lt_trans (Q.sub_pos.mp hstep) hmul2
      · rw [← heq, Q.mul_zero]; exact Q.half_pos hε
    have hsum : Q.abs (a.seq m - a.seq n) * Q.abs (b.seq m) +
        Q.abs (a.seq n) * Q.abs (b.seq m - b.seq n) < ε := by
      rw [← Q.half_add_half ε]
      exact Q.lt_trans (Q.add_lt_add_right ht1 _) (Q.add_lt_add_left ht2 _)
    rcases Q.le_iff_lt_or_eq.mp hle with h | h
    · exact Q.lt_trans h hsum
    · rw [h]; exact hsum

theorem add_resp {a a' b b' : CSeq} (ha : Equiv a a') (hb : Equiv b b') :
    Equiv (add a b) (add a' b') := by
  intro ε hε
  rcases ha (ε / 2) (Q.half_pos hε) with ⟨N1, hN1⟩
  rcases hb (ε / 2) (Q.half_pos hε) with ⟨N2, hN2⟩
  refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
  have hsplit : (a.seq n + b.seq n) - (a'.seq n + b'.seq n) =
      (a.seq n - a'.seq n) + (b.seq n - b'.seq n) := by
    change (a.seq n + b.seq n) + -(a'.seq n + b'.seq n) =
      (a.seq n + -a'.seq n) + (b.seq n + -b'.seq n)
    rw [Q.neg_add, Q.add_assoc (a.seq n), ← Q.add_assoc (b.seq n),
        Q.add_comm (b.seq n) (-a'.seq n), Q.add_assoc (-a'.seq n), ← Q.add_assoc (a.seq n)]
  change Q.abs ((a.seq n + b.seq n) - (a'.seq n + b'.seq n)) < ε
  rw [hsplit]
  have hle := Q.abs_add_le (a.seq n - a'.seq n) (b.seq n - b'.seq n)
  have h1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have h2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have hsum : Q.abs (a.seq n - a'.seq n) + Q.abs (b.seq n - b'.seq n) < ε := by
    rw [← Q.half_add_half ε]
    exact Q.lt_trans (Q.add_lt_add_right h1 _) (Q.add_lt_add_left h2 _)
  rcases Q.le_iff_lt_or_eq.mp hle with h | h
  · exact Q.lt_trans h hsum
  · rw [h]; exact hsum

theorem neg_resp {a a' : CSeq} (ha : Equiv a a') : Equiv (neg a) (neg a') := by
  intro ε hε
  rcases ha ε hε with ⟨N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  change Q.abs (-a.seq n - -a'.seq n) < ε
  have : -a.seq n - -a'.seq n = -(a.seq n - a'.seq n) := by
    change -a.seq n + -(-a'.seq n) = -(a.seq n + -a'.seq n); rw [Q.neg_add]
  rw [this, Q.abs_neg]
  exact hN n hn

theorem mul_resp {a a' b b' : CSeq} (ha : Equiv a a') (hb : Equiv b b') :
    Equiv (mul a b) (mul a' b') := by
  intro ε hε
  rcases b.bounded with ⟨Bb, hBb, hbB⟩
  rcases a'.bounded with ⟨Ba', hBa', ha'B⟩
  rcases ha ((ε / 2) / Bb) (Q.div_pos (Q.half_pos hε) hBb) with ⟨N1, hN1⟩
  rcases hb ((ε / 2) / Ba') (Q.div_pos (Q.half_pos hε) hBa') with ⟨N2, hN2⟩
  refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
  change Q.abs (a.seq n * b.seq n - a'.seq n * b'.seq n) < ε
  have hsplit : a.seq n * b.seq n - a'.seq n * b'.seq n =
      (a.seq n - a'.seq n) * b.seq n + a'.seq n * (b.seq n - b'.seq n) := by
    change a.seq n * b.seq n + -(a'.seq n * b'.seq n) =
      (a.seq n + -a'.seq n) * b.seq n + a'.seq n * (b.seq n + -b'.seq n)
    rw [Q.right_distrib, Q.left_distrib, Q.neg_mul, Q.mul_neg]
    rw [Q.add_assoc, ← Q.add_assoc (-(a'.seq n * b.seq n)), Q.neg_add_cancel, Q.zero_add]
  rw [hsplit]
  have hle := Q.abs_add_le ((a.seq n - a'.seq n) * b.seq n) (a'.seq n * (b.seq n - b'.seq n))
  rw [Q.abs_mul, Q.abs_mul] at hle
  have h1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have h2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have ht1 : Q.abs (a.seq n - a'.seq n) * Q.abs (b.seq n) < ε / 2 := by
    have hbb_ne : Bb ≠ 0 := fun h => Q.lt_irrefl 0 (h ▸ hBb)
    have hsub := Q.mul_pos (Q.sub_pos.mpr h1) hBb
    have hmul1 : Q.abs (a.seq n - a'.seq n) * Bb < ε / 2 := by
      have hstep : ((ε / 2) / Bb - Q.abs (a.seq n - a'.seq n)) * Bb = ε / 2 - Q.abs (a.seq n - a'.seq n) * Bb := by
        change ((ε / 2) * Q.inv Bb + -Q.abs (a.seq n - a'.seq n)) * Bb = ε / 2 + -(Q.abs (a.seq n - a'.seq n) * Bb)
        rw [Q.right_distrib, Q.mul_assoc, Q.inv_mul_cancel hbb_ne, Q.mul_one, Q.neg_mul]
      rw [hstep] at hsub; exact Q.sub_pos.mp hsub
    rcases Q.le_iff_lt_or_eq.mp (Q.abs_nonneg (a.seq n - a'.seq n)) with hp | heq
    · have hstep := Q.mul_pos hp (Q.sub_pos.mpr (hbB n))
      have hrew : Q.abs (a.seq n - a'.seq n) * (Bb - Q.abs (b.seq n)) =
          Q.abs (a.seq n - a'.seq n) * Bb - Q.abs (a.seq n - a'.seq n) * Q.abs (b.seq n) := by
        change _ * (Bb + -_) = _ + -_; rw [Q.left_distrib, Q.mul_neg]
      rw [hrew] at hstep; exact Q.lt_trans (Q.sub_pos.mp hstep) hmul1
    · rw [← heq, Q.zero_mul]; exact Q.half_pos hε
  have ht2 : Q.abs (a'.seq n) * Q.abs (b.seq n - b'.seq n) < ε / 2 := by
    have hba_ne : Ba' ≠ 0 := fun h => Q.lt_irrefl 0 (h ▸ hBa')
    have hsub := Q.mul_pos hBa' (Q.sub_pos.mpr h2)
    have hmul2 : Ba' * Q.abs (b.seq n - b'.seq n) < ε / 2 := by
      have hstep : Ba' * ((ε / 2) / Ba' - Q.abs (b.seq n - b'.seq n)) = ε / 2 - Ba' * Q.abs (b.seq n - b'.seq n) := by
        change Ba' * ((ε / 2) * Q.inv Ba' + -Q.abs (b.seq n - b'.seq n)) = ε / 2 + -(Ba' * Q.abs (b.seq n - b'.seq n))
        rw [Q.left_distrib, Q.mul_neg, Q.mul_comm (ε / 2), ← Q.mul_assoc, Q.mul_inv_cancel hba_ne, Q.one_mul]
      rw [hstep] at hsub; exact Q.sub_pos.mp hsub
    rcases Q.le_iff_lt_or_eq.mp (Q.abs_nonneg (b.seq n - b'.seq n)) with hp | heq
    · have hstep := Q.mul_pos (Q.sub_pos.mpr (ha'B n)) hp
      have hrew : (Ba' - Q.abs (a'.seq n)) * Q.abs (b.seq n - b'.seq n) =
          Ba' * Q.abs (b.seq n - b'.seq n) - Q.abs (a'.seq n) * Q.abs (b.seq n - b'.seq n) := by
        change (Ba' + -_) * _ = _ + -_; rw [Q.right_distrib, Q.neg_mul]
      rw [hrew] at hstep; exact Q.lt_trans (Q.sub_pos.mp hstep) hmul2
    · rw [← heq, Q.mul_zero]; exact Q.half_pos hε
  have hsum : Q.abs (a.seq n - a'.seq n) * Q.abs (b.seq n) +
      Q.abs (a'.seq n) * Q.abs (b.seq n - b'.seq n) < ε := by
    rw [← Q.half_add_half ε]
    exact Q.lt_trans (Q.add_lt_add_right ht1 _) (Q.add_lt_add_left ht2 _)
  rcases Q.le_iff_lt_or_eq.mp hle with h | h
  · exact Q.lt_trans h hsum
  · rw [h]; exact hsum

def Pos (a : CSeq) : Prop :=
  ∃ c : Q, 0 < c ∧ ∃ N : Nat, ∀ n, N ≤ n → c < a.seq n

theorem pos_resp {a b : CSeq} (hab : Equiv a b) : Pos a ↔ Pos b := by
  have dir : ∀ {x y : CSeq}, Equiv x y → Pos x → Pos y := by
    intro x y hxy ⟨c, hc, N1, hN1⟩
    rcases hxy (c / 2) (Q.half_pos hc) with ⟨N2, hN2⟩
    refine ⟨c / 2, Q.half_pos hc, Nat.max N1 N2, fun n hn => ?_⟩
    have h1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
    have h2 := (Q.abs_lt.mp (hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn))).2
    have h3 := Q.add_lt_add_right h2 (y.seq n)
    change (x.seq n + -y.seq n) + y.seq n < c / 2 + y.seq n at h3
    rw [Q.add_assoc, Q.neg_add_cancel, Q.add_zero] at h3
    have h4 := Q.lt_trans h1 h3
    have h5 : c / 2 + c / 2 < c / 2 + y.seq n := by rw [Q.half_add_half]; exact h4
    have h6 := Q.add_lt_add_left h5 (-(c / 2))
    rw [← Q.add_assoc, Q.neg_add_cancel, Q.zero_add, ← Q.add_assoc, Q.neg_add_cancel, Q.zero_add] at h6
    exact h6
  exact ⟨dir hab, dir (equiv_symm hab)⟩

theorem bounded_away_of_not_equiv_zero {a : CSeq} (h : ¬ Equiv a (const 0)) :
    ∃ c : Q, 0 < c ∧ ∃ N : Nat, ∀ n, N ≤ n → c < Q.abs (a.seq n) := by
  have hex : ∃ ε : Q, 0 < ε ∧ ∀ N : Nat, ∃ n, N ≤ n ∧ ¬ (Q.abs (a.seq n - 0) < ε) := by
    exact Classical.byContradiction fun hne => h fun ε hε =>
      Classical.byContradiction fun hN => hne ⟨ε, hε, fun N =>
        Classical.byContradiction fun hn => hN ⟨N, fun n hge =>
          Classical.byContradiction fun hlt => hn ⟨n, hge, hlt⟩⟩⟩
  rcases hex with ⟨ε, hε, hinf⟩
  rcases a.cauchy (ε / 2) (Q.half_pos hε) with ⟨N, hN⟩
  rcases hinf N with ⟨m, hm, hnotlt⟩
  have hsub0 : a.seq m - 0 = a.seq m := by
    change a.seq m + -0 = a.seq m
    have : -(0 : Q) = 0 := by
      have := Q.add_neg_cancel (0 : Q); rw [Q.zero_add] at this; exact this
    rw [this, Q.add_zero]
  rw [hsub0] at hnotlt
  refine ⟨ε / 2, Q.half_pos hε, N, fun n hn => ?_⟩
  have hdiff := hN m n hm hn
  -- |a_m| ≤ |a_m - a_n| + |a_n| < ε/2 + |a_n|, and ε ≤ |a_m| => ε/2 < |a_n|
  have hsplit : a.seq m = (a.seq m - a.seq n) + a.seq n := by
    change a.seq m = (a.seq m + -a.seq n) + a.seq n
    rw [Q.add_assoc, Q.neg_add_cancel, Q.add_zero]
  have htri : Q.abs (a.seq m) ≤ Q.abs (a.seq m - a.seq n) + Q.abs (a.seq n) := by
    have := Q.abs_add_le (a.seq m - a.seq n) (a.seq n)
    rwa [← hsplit] at this
  have h1 : Q.abs (a.seq m - a.seq n) + Q.abs (a.seq n) < ε / 2 + Q.abs (a.seq n) :=
    Q.add_lt_add_right hdiff _
  have h2 : ε ≤ Q.abs (a.seq m) := hnotlt
  have h3 : ε < ε / 2 + Q.abs (a.seq n) := by
    rcases Q.le_iff_lt_or_eq.mp h2 with h2l | h2e
    · rcases Q.le_iff_lt_or_eq.mp htri with htl | hte
      · exact Q.lt_trans h2l (Q.lt_trans htl h1)
      · rw [hte] at h2l; exact Q.lt_trans h2l h1
    · rw [← h2e] at htri
      rcases Q.le_iff_lt_or_eq.mp htri with htl | hte
      · exact Q.lt_trans htl h1
      · rwa [← hte] at h1
  have h4 : ε / 2 + ε / 2 < ε / 2 + Q.abs (a.seq n) := by rw [Q.half_add_half]; exact h3
  have h5 := Q.add_lt_add_left h4 (-(ε / 2))
  rw [← Q.add_assoc, Q.neg_add_cancel, Q.zero_add, ← Q.add_assoc, Q.neg_add_cancel, Q.zero_add] at h5
  exact h5

noncomputable def inv (a : CSeq) : CSeq :=
  if h : Equiv a (const 0) then const 0
  else
    let hba := bounded_away_of_not_equiv_zero h
    let c := Classical.choose hba
    let hc := (Classical.choose_spec hba).1
    let N0 := Classical.choose (Classical.choose_spec hba).2
    let hN0 := Classical.choose_spec (Classical.choose_spec hba).2
    { seq := fun n => if n < N0 then 0 else Q.inv (a.seq n)
      cauchy := fun ε hε => by
        have hcc : 0 < c * c := Q.mul_pos hc hc
        rcases a.cauchy (ε * (c * c)) (Q.mul_pos hε hcc) with ⟨N1, hN1⟩
        refine ⟨Nat.max N0 N1, fun m n hm hn => ?_⟩
        have hm0 : ¬ (m < N0) := by have := Nat.le_trans (Nat.le_max_left N0 N1) hm; omega
        have hn0 : ¬ (n < N0) := by have := Nat.le_trans (Nat.le_max_left N0 N1) hn; omega
        simp only [hm0, hn0, ↓reduceIte]
        have ham_gt : c < Q.abs (a.seq m) := hN0 m (Nat.le_trans (Nat.le_max_left N0 N1) hm)
        have han_gt : c < Q.abs (a.seq n) := hN0 n (Nat.le_trans (Nat.le_max_left N0 N1) hn)
        have ham_pos : 0 < Q.abs (a.seq m) := Q.lt_trans hc ham_gt
        have han_pos : 0 < Q.abs (a.seq n) := Q.lt_trans hc han_gt
        have ham_ne : a.seq m ≠ 0 := by
          intro heq; rw [heq, Q.abs_of_nonneg (Q.le_iff_lt_or_eq.mpr (Or.inr rfl))] at ham_pos
          exact Q.lt_irrefl 0 ham_pos
        have han_ne : a.seq n ≠ 0 := by
          intro heq; rw [heq, Q.abs_of_nonneg (Q.le_iff_lt_or_eq.mpr (Or.inr rfl))] at han_pos
          exact Q.lt_irrefl 0 han_pos
        have hdiff_eq : Q.inv (a.seq m) - Q.inv (a.seq n) =
            (a.seq n - a.seq m) * (Q.inv (a.seq m) * Q.inv (a.seq n)) := by
          change Q.inv (a.seq m) + -Q.inv (a.seq n) =
            (a.seq n + -a.seq m) * (Q.inv (a.seq m) * Q.inv (a.seq n))
          rw [Q.right_distrib, Q.neg_mul]
          have t1 : a.seq n * (Q.inv (a.seq m) * Q.inv (a.seq n)) = Q.inv (a.seq m) := by
            rw [Q.mul_comm (Q.inv (a.seq m)), ← Q.mul_assoc, Q.mul_inv_cancel han_ne, Q.one_mul]
          have t2 : a.seq m * (Q.inv (a.seq m) * Q.inv (a.seq n)) = Q.inv (a.seq n) := by
            rw [← Q.mul_assoc, Q.mul_inv_cancel ham_ne, Q.one_mul]
          rw [t1, t2]
        rw [hdiff_eq, Q.abs_mul, Q.abs_mul, Q.abs_sub_comm]
        have habs_inv : ∀ x : Q, x ≠ 0 → Q.abs (Q.inv x) = Q.inv (Q.abs x) := by
          intro x hx
          have h1 : Q.abs x * Q.abs (Q.inv x) = 1 := by
            rw [← Q.abs_mul, Q.mul_inv_cancel hx]
            exact Q.abs_of_nonneg (Q.le_iff_lt_or_eq.mpr (Or.inl (Q.ofNat_pos Nat.zero_lt_one)))
          have hax : Q.abs x ≠ 0 := by
            intro h0
            rcases Q.lt_trichotomy x 0 with hl | rfl | hg
            · rw [Q.abs_of_neg hl] at h0
              have := congrArg (fun z => -z) h0; rw [Q.neg_neg] at this
              have hn0 : -(0 : Q) = 0 := by
                have := Q.add_neg_cancel (0 : Q); rw [Q.zero_add] at this; exact this
              rw [hn0] at this; exact hx this
            · exact hx rfl
            · rw [Q.abs_of_nonneg (Q.le_iff_lt_or_eq.mpr (Or.inl hg))] at h0; exact hx h0
          have h2 := congrArg (fun z => Q.inv (Q.abs x) * z) h1
          rw [← Q.mul_assoc, Q.inv_mul_cancel hax, Q.one_mul, Q.mul_one] at h2
          exact h2
        rw [habs_inv _ ham_ne, habs_inv _ han_ne]
        -- |a_m - a_n| < ε * (c * c), and c * c < |a_m| * |a_n|
        have hlt_num := hN1 m n (Nat.le_trans (Nat.le_max_right N0 N1) hm) (Nat.le_trans (Nat.le_max_right N0 N1) hn)
        have hcc_lt : c * c < Q.abs (a.seq m) * Q.abs (a.seq n) := by
          have s1 := Q.mul_pos (Q.sub_pos.mpr ham_gt) hc
          rw [Q.sub_mul] at s1
          have s2 := Q.mul_pos ham_pos (Q.sub_pos.mpr han_gt)
          rw [Q.mul_sub] at s2
          exact Q.lt_trans (Q.sub_pos.mp s1) (Q.sub_pos.mp s2)
        have hlt_all : Q.abs (a.seq m - a.seq n) < ε * (Q.abs (a.seq m) * Q.abs (a.seq n)) := by
          have s := Q.mul_pos hε (Q.sub_pos.mpr hcc_lt)
          rw [Q.mul_sub] at s
          exact Q.lt_trans hlt_num (Q.sub_pos.mp s)
        have hprod_pos : 0 < Q.inv (Q.abs (a.seq m)) * Q.inv (Q.abs (a.seq n)) :=
          Q.mul_pos (Q.inv_pos ham_pos) (Q.inv_pos han_pos)
        have hfin := Q.mul_pos (Q.sub_pos.mpr hlt_all) hprod_pos
        have ham_abs_ne : Q.abs (a.seq m) ≠ 0 := fun h => Q.lt_irrefl 0 (h ▸ ham_pos)
        have han_abs_ne : Q.abs (a.seq n) ≠ 0 := fun h => Q.lt_irrefl 0 (h ▸ han_pos)
        have heq : (ε * (Q.abs (a.seq m) * Q.abs (a.seq n)) - Q.abs (a.seq m - a.seq n)) *
            (Q.inv (Q.abs (a.seq m)) * Q.inv (Q.abs (a.seq n))) =
            ε - Q.abs (a.seq m - a.seq n) * (Q.inv (Q.abs (a.seq m)) * Q.inv (Q.abs (a.seq n))) := by
          rw [Q.sub_mul]
          congr 1
          calc ε * (Q.abs (a.seq m) * Q.abs (a.seq n)) * (Q.inv (Q.abs (a.seq m)) * Q.inv (Q.abs (a.seq n)))
              = ε * ((Q.abs (a.seq m) * Q.inv (Q.abs (a.seq m))) * (Q.abs (a.seq n) * Q.inv (Q.abs (a.seq n)))) := by
                rw [Q.mul_assoc ε, Q.mul_assoc (Q.abs (a.seq m)), ← Q.mul_assoc (Q.abs (a.seq n)),
                    Q.mul_comm (Q.abs (a.seq n)) (Q.inv (Q.abs (a.seq m))), Q.mul_assoc (Q.inv (Q.abs (a.seq m))),
                    ← Q.mul_assoc (Q.abs (a.seq m))]
            _ = ε * (1 * 1) := by rw [Q.mul_inv_cancel ham_abs_ne, Q.mul_inv_cancel han_abs_ne]
            _ = ε := by rw [Q.one_mul, Q.mul_one]
        rw [heq] at hfin
        exact Q.sub_pos.mp hfin }

theorem mul_inv_equiv_one {a : CSeq} (h : ¬ Equiv a (const 0)) :
    Equiv (mul a (inv a)) (const 1) := by
  unfold inv
  simp only [h, ↓reduceDIte]
  intro ε hε
  let hba := bounded_away_of_not_equiv_zero h
  let c := Classical.choose hba
  have hc : 0 < c := (Classical.choose_spec hba).1
  let N0 := Classical.choose (Classical.choose_spec hba).2
  have hN0 : ∀ n, N0 ≤ n → c < Q.abs (a.seq n) := Classical.choose_spec (Classical.choose_spec hba).2
  refine ⟨N0, fun n hn => ?_⟩
  have hnotlt : ¬ (n < N0) := by omega
  change Q.abs (a.seq n * (if n < N0 then 0 else Q.inv (a.seq n)) - 1) < ε
  simp only [hnotlt, ↓reduceIte]
  have han_pos : 0 < Q.abs (a.seq n) := Q.lt_trans hc (hN0 n hn)
  have han_ne : a.seq n ≠ 0 := by
    intro heq; rw [heq, Q.abs_of_nonneg (Q.le_iff_lt_or_eq.mpr (Or.inr rfl))] at han_pos
    exact Q.lt_irrefl 0 han_pos
  rw [Q.mul_inv_cancel han_ne, Q.sub_self, Q.abs_of_nonneg (Q.le_iff_lt_or_eq.mpr (Or.inr rfl))]
  exact hε

theorem inv_resp {a b : CSeq} (hab : Equiv a b) : Equiv (inv a) (inv b) := by
  by_cases ha : Equiv a (const 0)
  · have hb : Equiv b (const 0) := equiv_trans (equiv_symm hab) ha
    unfold inv; simp only [ha, hb, ↓reduceDIte]; exact equiv_refl _
  · have hb : ¬ Equiv b (const 0) := fun h => ha (equiv_trans hab h)
    -- inv a ≈ inv a * 1 ≈ inv a * (b * inv b) ≈ (inv a * a) * inv b ≈ 1 * inv b ≈ inv b
    have h1 : Equiv (mul (inv a) (mul b (inv b))) (inv a) := by
      intro ε hε
      have hmul := mul_resp (equiv_refl (inv a)) (mul_inv_equiv_one hb)
      rcases hmul ε hε with ⟨N, hN⟩
      refine ⟨N, fun n hn => ?_⟩
      have := hN n hn
      change Q.abs ((inv a).seq n * (b.seq n * (inv b).seq n) - (inv a).seq n * 1) < ε at this
      rw [Q.mul_one] at this; exact this
    have h2 : Equiv (mul (inv a) (mul b (inv b))) (mul (mul a (inv a)) (inv b)) := by
      have hm := mul_resp (equiv_refl (inv a)) (mul_resp (equiv_symm hab) (equiv_refl (inv b)))
      intro ε hε
      rcases hm ε hε with ⟨N, hN⟩
      refine ⟨N, fun n hn => ?_⟩
      have := hN n hn
      change Q.abs ((inv a).seq n * (b.seq n * (inv b).seq n) - (inv a).seq n * (a.seq n * (inv b).seq n)) < ε at this
      have heq : (inv a).seq n * (a.seq n * (inv b).seq n) = (a.seq n * (inv a).seq n) * (inv b).seq n := by
        rw [← Q.mul_assoc, Q.mul_comm ((inv a).seq n)]
      rw [heq] at this; exact this
    have h3 : Equiv (mul (mul a (inv a)) (inv b)) (inv b) := by
      have hm := mul_resp (mul_inv_equiv_one ha) (equiv_refl (inv b))
      intro ε hε
      rcases hm ε hε with ⟨N, hN⟩
      refine ⟨N, fun n hn => ?_⟩
      have := hN n hn
      change Q.abs ((a.seq n * (inv a).seq n) * (inv b).seq n - 1 * (inv b).seq n) < ε at this
      rw [Q.one_mul] at this; exact this
    exact equiv_trans (equiv_symm h1) (equiv_trans h2 h3)

end CSeq

def RSetoid : Setoid CSeq where
  r := CSeq.Equiv
  iseqv := ⟨CSeq.equiv_refl, CSeq.equiv_symm, CSeq.equiv_trans⟩

def R : Type := Quotient RSetoid

namespace R

def mk (c : CSeq) : R := Quotient.mk RSetoid c
def ofQ (q : Q) : R := mk (CSeq.const q)
def ofInt (n : Int) : R := ofQ (Q.ofInt n)
def ofNat (n : Nat) : R := ofQ (Q.ofNat n)

instance : Zero R := ⟨ofNat 0⟩
instance : One R := ⟨ofNat 1⟩
instance (n : Nat) : OfNat R n := ⟨ofNat n⟩

def add : R → R → R :=
  Quotient.lift₂ (fun a b => Quotient.mk RSetoid (CSeq.add a b))
    (fun _ _ _ _ ha hb => Quotient.sound (CSeq.add_resp ha hb))

def neg : R → R :=
  Quotient.lift (fun a => Quotient.mk RSetoid (CSeq.neg a))
    (fun _ _ ha => Quotient.sound (CSeq.neg_resp ha))

def sub (a b : R) : R := add a (neg b)

def mul : R → R → R :=
  Quotient.lift₂ (fun a b => Quotient.mk RSetoid (CSeq.mul a b))
    (fun _ _ _ _ ha hb => Quotient.sound (CSeq.mul_resp ha hb))

noncomputable def inv : R → R :=
  Quotient.lift (fun a => Quotient.mk RSetoid (CSeq.inv a))
    (fun _ _ ha => Quotient.sound (CSeq.inv_resp ha))

noncomputable def div (a b : R) : R := mul a (inv b)

def Pos : R → Prop :=
  Quotient.lift CSeq.Pos (fun _ _ hab => propext (CSeq.pos_resp hab))

def lt (a b : R) : Prop := Pos (sub b a)
def le (a b : R) : Prop := ¬ lt b a

instance : Add R := ⟨add⟩
instance : Neg R := ⟨neg⟩
instance : Sub R := ⟨sub⟩
instance : Mul R := ⟨mul⟩
noncomputable instance : Div R := ⟨div⟩
instance : LT R := ⟨lt⟩
instance : LE R := ⟨le⟩

private theorem sound {a b : CSeq} (h : CSeq.Equiv a b) :
    Quotient.mk RSetoid a = Quotient.mk RSetoid b := Quotient.sound h

theorem add_comm (a b : R) : a + b = b + a := by
  induction a using Quotient.ind; induction b using Quotient.ind
  apply sound; intro ε hε; refine ⟨0, fun n _ => ?_⟩
  change Q.abs ((_ + _) - (_ + _)) < ε
  rw [Q.add_comm, Q.sub_self, Q.abs_of_nonneg (Q.le_iff_lt_or_eq.mpr (Or.inr rfl))]; exact hε

theorem add_assoc (a b c : R) : a + b + c = a + (b + c) := by
  induction a using Quotient.ind; induction b using Quotient.ind; induction c using Quotient.ind
  apply sound; intro ε hε; refine ⟨0, fun n _ => ?_⟩
  change Q.abs (((_ + _) + _) - (_ + (_ + _))) < ε
  rw [Q.add_assoc, Q.sub_self, Q.abs_of_nonneg (Q.le_iff_lt_or_eq.mpr (Or.inr rfl))]; exact hε

theorem zero_add (a : R) : 0 + a = a := by
  induction a using Quotient.ind
  apply sound; intro ε hε; refine ⟨0, fun n _ => ?_⟩
  change Q.abs ((0 + _) - _) < ε
  rw [Q.zero_add, Q.sub_self, Q.abs_of_nonneg (Q.le_iff_lt_or_eq.mpr (Or.inr rfl))]; exact hε

theorem add_zero (a : R) : a + 0 = a := by rw [add_comm, zero_add]

theorem add_neg_cancel (a : R) : a + (-a) = 0 := by
  induction a using Quotient.ind
  apply sound; intro ε hε; refine ⟨0, fun n _ => ?_⟩
  change Q.abs ((_ + -_) - 0) < ε
  rw [Q.add_neg_cancel, Q.sub_self, Q.abs_of_nonneg (Q.le_iff_lt_or_eq.mpr (Or.inr rfl))]; exact hε

theorem neg_add_cancel (a : R) : -a + a = 0 := by rw [add_comm, add_neg_cancel]

theorem mul_comm (a b : R) : a * b = b * a := by
  induction a using Quotient.ind; induction b using Quotient.ind
  apply sound; intro ε hε; refine ⟨0, fun n _ => ?_⟩
  change Q.abs ((_ * _) - (_ * _)) < ε
  rw [Q.mul_comm, Q.sub_self, Q.abs_of_nonneg (Q.le_iff_lt_or_eq.mpr (Or.inr rfl))]; exact hε

theorem mul_assoc (a b c : R) : a * b * c = a * (b * c) := by
  induction a using Quotient.ind; induction b using Quotient.ind; induction c using Quotient.ind
  apply sound; intro ε hε; refine ⟨0, fun n _ => ?_⟩
  change Q.abs (((_ * _) * _) - (_ * (_ * _))) < ε
  rw [Q.mul_assoc, Q.sub_self, Q.abs_of_nonneg (Q.le_iff_lt_or_eq.mpr (Or.inr rfl))]; exact hε

theorem one_mul (a : R) : 1 * a = a := by
  induction a using Quotient.ind
  apply sound; intro ε hε; refine ⟨0, fun n _ => ?_⟩
  change Q.abs ((1 * _) - _) < ε
  rw [Q.one_mul, Q.sub_self, Q.abs_of_nonneg (Q.le_iff_lt_or_eq.mpr (Or.inr rfl))]; exact hε

theorem mul_one (a : R) : a * 1 = a := by rw [mul_comm, one_mul]

theorem zero_mul (a : R) : 0 * a = 0 := by
  induction a using Quotient.ind
  apply sound; intro ε hε; refine ⟨0, fun n _ => ?_⟩
  change Q.abs ((0 * _) - 0) < ε
  rw [Q.zero_mul, Q.sub_self, Q.abs_of_nonneg (Q.le_iff_lt_or_eq.mpr (Or.inr rfl))]; exact hε

theorem mul_zero (a : R) : a * 0 = 0 := by rw [mul_comm, zero_mul]

theorem left_distrib (a b c : R) : a * (b + c) = a * b + a * c := by
  induction a using Quotient.ind; induction b using Quotient.ind; induction c using Quotient.ind
  apply sound; intro ε hε; refine ⟨0, fun n _ => ?_⟩
  change Q.abs (_ * (_ + _) - (_ * _ + _ * _)) < ε
  rw [Q.left_distrib, Q.sub_self, Q.abs_of_nonneg (Q.le_iff_lt_or_eq.mpr (Or.inr rfl))]; exact hε

theorem right_distrib (a b c : R) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem mul_inv_cancel {a : R} (ha : a ≠ 0) : a * inv a = 1 := by
  induction a using Quotient.ind with | _ ca =>
  have hne : ¬ CSeq.Equiv ca (CSeq.const 0) := fun h => ha (sound h)
  exact sound (CSeq.mul_inv_equiv_one hne)

theorem inv_mul_cancel {a : R} (ha : a ≠ 0) : inv a * a = 1 := by
  rw [mul_comm, mul_inv_cancel ha]

theorem neg_neg (a : R) : -(-a) = a := by
  have h : -(-a) + (-a) = a + (-a) := by rw [neg_add_cancel, add_neg_cancel]
  have h2 := congrArg (· + a) h
  rw [add_assoc, neg_add_cancel, add_zero, add_assoc, neg_add_cancel, add_zero] at h2
  exact h2

theorem neg_zero : -(0 : R) = 0 := by
  have := add_neg_cancel (0 : R); rw [zero_add] at this; exact this

theorem neg_add (a b : R) : -(a + b) = -a + -b := by
  have h : -(a + b) + (a + b) = (-a + -b) + (a + b) := by
    rw [neg_add_cancel]; symm
    calc (-a + -b) + (a + b) = (-a + a) + (-b + b) := by
          rw [add_assoc, ← add_assoc (-b) a b, add_comm (-b) a, add_assoc a (-b) b, ← add_assoc]
      _ = 0 + 0 := by rw [neg_add_cancel, neg_add_cancel]
      _ = 0 := zero_add 0
  have h2 := congrArg (· + -(a + b)) h
  rw [add_assoc, add_neg_cancel, add_zero, add_assoc, add_neg_cancel, add_zero] at h2
  exact h2

theorem neg_mul (a b : R) : (-a) * b = -(a * b) := by
  have h : (-a) * b + a * b = 0 := by rw [← right_distrib, neg_add_cancel, zero_mul]
  have h2 := congrArg (· + -(a * b)) h
  rw [add_assoc, add_neg_cancel, add_zero, zero_add] at h2
  exact h2

theorem mul_neg (a b : R) : a * (-b) = -(a * b) := by rw [mul_comm, neg_mul, mul_comm]

theorem sub_eq_add_neg (a b : R) : a - b = a + -b := rfl
theorem sub_self (a : R) : a - a = 0 := add_neg_cancel a
theorem sub_zero (a : R) : a - 0 = a := by rw [sub_eq_add_neg, neg_zero, add_zero]
theorem zero_sub (a : R) : 0 - a = -a := by rw [sub_eq_add_neg, zero_add]

theorem pos_add {a b : R} (ha : Pos a) (hb : Pos b) : Pos (a + b) := by
  induction a using Quotient.ind with | _ ca =>
  induction b using Quotient.ind with | _ cb =>
  rcases ha with ⟨c1, hc1, N1, hN1⟩
  rcases hb with ⟨c2, hc2, N2, hN2⟩
  refine ⟨c1 + c2, Q.lt_trans hc1 (by
    have := Q.add_lt_add_left hc2 c1; rw [Q.add_zero] at this; exact this),
    Nat.max N1 N2, fun n hn => ?_⟩
  change c1 + c2 < ca.seq n + cb.seq n
  exact Q.lt_trans (Q.add_lt_add_right (hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)) c2)
    (Q.add_lt_add_left (hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)) _)

theorem pos_mul {a b : R} (ha : Pos a) (hb : Pos b) : Pos (a * b) := by
  induction a using Quotient.ind with | _ ca =>
  induction b using Quotient.ind with | _ cb =>
  rcases ha with ⟨c1, hc1, N1, hN1⟩
  rcases hb with ⟨c2, hc2, N2, hN2⟩
  refine ⟨c1 * c2, Q.mul_pos hc1 hc2, Nat.max N1 N2, fun n hn => ?_⟩
  change c1 * c2 < ca.seq n * cb.seq n
  have h1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have h2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have s1 := Q.mul_pos (Q.sub_pos.mpr h1) hc2
  rw [Q.sub_mul] at s1
  have s2 := Q.mul_pos (Q.lt_trans hc1 h1) (Q.sub_pos.mpr h2)
  rw [Q.mul_sub] at s2
  exact Q.lt_trans (Q.sub_pos.mp s1) (Q.sub_pos.mp s2)

theorem not_pos_zero : ¬ Pos 0 := by
  rintro ⟨c, hc, N, hN⟩
  have := hN N (Nat.le_refl N)
  change c < 0 at this
  exact Q.lt_irrefl 0 (Q.lt_trans hc this)

theorem pos_trichotomy (a : R) : Pos a ∨ a = 0 ∨ Pos (-a) := by
  induction a using Quotient.ind with | _ ca =>
  by_cases h0 : CSeq.Equiv ca (CSeq.const 0)
  · exact Or.inr (Or.inl (sound h0))
  · rcases CSeq.bounded_away_of_not_equiv_zero h0 with ⟨c, hc, N1, hN1⟩
    rcases ca.cauchy c hc with ⟨N2, hN2⟩
    let M := Nat.max N1 N2
    have hM1 : c < Q.abs (ca.seq M) := hN1 M (Nat.le_max_left _ _)
    rcases Q.lt_trichotomy (ca.seq M) 0 with hneg | heq | hpos
    · right; right
      refine ⟨c, hc, M, fun n hn => ?_⟩
      change c < -ca.seq n
      -- ca.seq M < -c since |ca.seq M| = -ca.seq M > c
      rw [Q.abs_of_neg hneg] at hM1
      -- |ca.seq n - ca.seq M| < c => ca.seq n - ca.seq M < c => ... wait use c/2!
      -- Actually ca.seq n cannot be ≥ 0 because |ca.seq n - ca.seq M| < c and ca.seq M < -c!
      have hdiff := (Q.abs_lt.mp (hN2 n M (Nat.le_trans (Nat.le_max_right _ _) hn) (Nat.le_max_right _ _))).2
      have hlt0 : ca.seq n < 0 := by
        have hstep := Q.add_lt_add_right hdiff (ca.seq M)
        change (ca.seq n + -ca.seq M) + ca.seq M < c + ca.seq M at hstep
        rw [Q.add_assoc, Q.neg_add_cancel, Q.add_zero] at hstep
        have hcM : c + ca.seq M < 0 := by
          have := Q.add_lt_add_right hM1 (ca.seq M)
          rw [Q.neg_add_cancel] at this; exact this
        exact Q.lt_trans hstep hcM
      have hnabs := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
      rw [Q.abs_of_neg hlt0] at hnabs
      exact hnabs
    · rw [heq, Q.abs_of_nonneg (Q.le_iff_lt_or_eq.mpr (Or.inr rfl))] at hM1
      exact False.elim (Q.lt_irrefl 0 (Q.lt_trans hc hM1))
    · left
      refine ⟨c, hc, M, fun n hn => ?_⟩
      rw [Q.abs_of_nonneg (Q.le_iff_lt_or_eq.mpr (Or.inl hpos))] at hM1
      have hdiff := (Q.abs_lt.mp (hN2 M n (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) hn))).2
      have hgt0 : 0 < ca.seq n := by
        have hstep := Q.add_lt_add_right hdiff (ca.seq n)
        change (ca.seq M + -ca.seq n) + ca.seq n < c + ca.seq n at hstep
        rw [Q.add_assoc, Q.neg_add_cancel, Q.add_zero] at hstep
        have hlt := Q.lt_trans hM1 hstep
        have h2 := Q.add_lt_add_left hlt (-c)
        rw [Q.neg_add_cancel, ← Q.add_assoc, Q.neg_add_cancel, Q.zero_add] at h2
        exact h2
      have hnabs := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
      rw [Q.abs_of_nonneg (Q.le_iff_lt_or_eq.mpr (Or.inl hgt0))] at hnabs
      exact hnabs

theorem lt_irrefl (a : R) : ¬ (a < a) := by
  change ¬ Pos (a - a); rw [sub_self]; exact not_pos_zero

theorem lt_trans {a b c : R} (h1 : a < b) (h2 : b < c) : a < c := by
  change Pos (c - a)
  have : c - a = (c - b) + (b - a) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, add_assoc, ← add_assoc (-b), neg_add_cancel, zero_add]
  rw [this]
  exact pos_add h2 h1

theorem lt_trichotomy (a b : R) : a < b ∨ a = b ∨ b < a := by
  rcases pos_trichotomy (b - a) with h | h | h
  · exact Or.inl h
  · right; left
    have h2 := congrArg (· + a) h
    rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero, zero_add] at h2
    exact h2.symm
  · right; right
    change Pos (a - b)
    have : -(b - a) = a - b := by
      rw [sub_eq_add_neg, neg_add, neg_neg, add_comm]; rfl
    rw [← this]; exact h

theorem le_iff_lt_or_eq {a b : R} : a ≤ b ↔ a < b ∨ a = b := by
  change ¬ (b < a) ↔ a < b ∨ a = b
  rcases lt_trichotomy a b with h | rfl | h
  · exact ⟨fun _ => Or.inl h, fun _ hba => lt_irrefl a (lt_trans h hba)⟩
  · exact ⟨fun _ => Or.inr rfl, fun _ => lt_irrefl a⟩
  · constructor
    · intro hn; exact False.elim (hn h)
    · rintro (hab | rfl)
      · exact False.elim (lt_irrefl a (lt_trans hab h))
      · exact False.elim (lt_irrefl a h)

theorem le_refl (a : R) : a ≤ a := le_iff_lt_or_eq.mpr (Or.inr rfl)
theorem le_of_lt {a b : R} (h : a < b) : a ≤ b := le_iff_lt_or_eq.mpr (Or.inl h)
theorem le_trans {a b c : R} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  rcases le_iff_lt_or_eq.mp h1 with h1 | rfl
  · rcases le_iff_lt_or_eq.mp h2 with h2 | rfl
    · exact le_of_lt (lt_trans h1 h2)
    · exact le_of_lt h1
  · exact h2
theorem lt_of_lt_of_le {a b c : R} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  rcases le_iff_lt_or_eq.mp h2 with h2 | rfl
  · exact lt_trans h1 h2
  · exact h1
theorem lt_of_le_of_lt {a b c : R} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  rcases le_iff_lt_or_eq.mp h1 with h1 | rfl
  · exact lt_trans h1 h2
  · exact h2
theorem le_antisymm {a b : R} (h1 : a ≤ b) (h2 : b ≤ a) : a = b := by
  rcases lt_trichotomy a b with h | h | h
  · exact False.elim (h2 h)
  · exact h
  · exact False.elim (h1 h)

theorem sub_pos {a b : R} : 0 < b - a ↔ a < b := by
  change Pos ((b - a) - 0) ↔ Pos (b - a); rw [sub_zero]

theorem pos_iff_zero_lt {a : R} : Pos a ↔ 0 < a := by
  change Pos a ↔ Pos (a - 0); rw [sub_zero]

theorem add_lt_add_left {a b : R} (h : a < b) (c : R) : c + a < c + b := by
  change Pos ((c + b) - (c + a))
  have : (c + b) - (c + a) = b - a := by
    rw [sub_eq_add_neg, neg_add, add_comm c b, add_assoc b c, ← add_assoc c (-c),
        add_neg_cancel, zero_add]; rfl
  rw [this]; exact h

theorem add_lt_add_right {a b : R} (h : a < b) (c : R) : a + c < b + c := by
  rw [add_comm a c, add_comm b c]; exact add_lt_add_left h c

theorem add_le_add {a b c d : R} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by
  rcases le_iff_lt_or_eq.mp h1 with h1 | rfl
  · rcases le_iff_lt_or_eq.mp h2 with h2 | rfl
    · exact le_of_lt (lt_trans (add_lt_add_right h1 c) (add_lt_add_left h2 b))
    · exact le_of_lt (add_lt_add_right h1 c)
  · rcases le_iff_lt_or_eq.mp h2 with h2 | rfl
    · exact le_of_lt (add_lt_add_left h2 a)
    · exact le_refl _

theorem mul_pos {a b : R} (ha : 0 < a) (hb : 0 < b) : 0 < a * b :=
  pos_iff_zero_lt.mp (pos_mul (pos_iff_zero_lt.mpr ha) (pos_iff_zero_lt.mpr hb))

theorem mul_nonneg {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  rcases le_iff_lt_or_eq.mp ha with ha | rfl
  · rcases le_iff_lt_or_eq.mp hb with hb | rfl
    · exact le_of_lt (mul_pos ha hb)
    · rw [mul_zero]; exact le_refl 0
  · rw [zero_mul]; exact le_refl 0

theorem mul_lt_mul_of_pos_left {a b c : R} (h : a < b) (hc : 0 < c) : c * a < c * b := by
  have h1 := mul_pos hc (sub_pos.mpr h)
  have : c * (b - a) = c * b - c * a := by
    rw [sub_eq_add_neg, left_distrib, mul_neg]; rfl
  rw [this] at h1; exact sub_pos.mp h1

theorem mul_lt_mul_of_pos_right {a b c : R} (h : a < b) (hc : 0 < c) : a * c < b * c := by
  rw [mul_comm a c, mul_comm b c]; exact mul_lt_mul_of_pos_left h hc

theorem mul_le_mul_of_nonneg_left {a b c : R} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  rcases le_iff_lt_or_eq.mp h with h | rfl
  · rcases le_iff_lt_or_eq.mp hc with hc | rfl
    · exact le_of_lt (mul_lt_mul_of_pos_left h hc)
    · rw [zero_mul, zero_mul]; exact le_refl 0
  · exact le_refl _

theorem mul_le_mul_of_nonneg_right {a b c : R} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  rw [mul_comm a c, mul_comm b c]; exact mul_le_mul_of_nonneg_left h hc

theorem neg_pos {a : R} : 0 < -a ↔ a < 0 := by
  constructor
  · intro h; have := add_lt_add_right h a; rw [zero_add, neg_add_cancel] at this; exact this
  · intro h; have := add_lt_add_right h (-a); rw [add_neg_cancel, zero_add] at this; exact this

theorem neg_lt_neg {a b : R} (h : a < b) : -b < -a := by
  have := add_lt_add_right (add_lt_add_left h (-a)) (-b)
  rw [neg_add_cancel, zero_add, add_comm (-a) b, add_assoc b (-a), add_comm (-a) (-b),
      ← add_assoc b (-b), add_neg_cancel, zero_add] at this
  exact this

theorem ofQ_add (a b : Q) : ofQ (a + b) = ofQ a + ofQ b := by
  apply sound; intro ε hε; refine ⟨0, fun _ _ => ?_⟩
  change Q.abs ((a + b) - (a + b)) < ε
  rw [Q.sub_self, Q.abs_of_nonneg (Q.le_iff_lt_or_eq.mpr (Or.inr rfl))]; exact hε

theorem ofQ_neg (a : Q) : ofQ (-a) = -ofQ a := by
  apply sound; intro ε hε; refine ⟨0, fun _ _ => ?_⟩
  change Q.abs (-a - -a) < ε
  rw [Q.sub_self, Q.abs_of_nonneg (Q.le_iff_lt_or_eq.mpr (Or.inr rfl))]; exact hε

theorem ofQ_sub (a b : Q) : ofQ (a - b) = ofQ a - ofQ b := by
  change ofQ (a + -b) = ofQ a + -ofQ b; rw [ofQ_add, ofQ_neg]

theorem ofQ_mul (a b : Q) : ofQ (a * b) = ofQ a * ofQ b := by
  apply sound; intro ε hε; refine ⟨0, fun _ _ => ?_⟩
  change Q.abs (a * b - a * b) < ε
  rw [Q.sub_self, Q.abs_of_nonneg (Q.le_iff_lt_or_eq.mpr (Or.inr rfl))]; exact hε

theorem ofQ_lt {a b : Q} : ofQ a < ofQ b ↔ a < b := by
  constructor
  · rintro ⟨c, hc, N, hN⟩
    have h1 := hN N (Nat.le_refl N)
    change c < b - a at h1
    exact Q.sub_pos.mp (Q.lt_trans hc h1)
  · intro h
    refine ⟨(b - a) / 2, Q.half_pos (Q.sub_pos.mpr h), 0, fun _ _ => ?_⟩
    change (b - a) / 2 < b - a
    have hpos := Q.half_pos (Q.sub_pos.mpr h)
    have := Q.add_lt_add_left hpos ((b - a) / 2)
    rw [Q.add_zero, Q.half_add_half] at this
    exact this

theorem ofQ_le {a b : Q} : ofQ a ≤ ofQ b ↔ a ≤ b := by
  change ¬ (ofQ b < ofQ a) ↔ ¬ (b < a)
  rw [ofQ_lt]

theorem zero_lt_one : (0 : R) < 1 := ofQ_lt.mpr (Q.ofNat_pos Nat.zero_lt_one)
theorem zero_lt_two : (0 : R) < 2 := ofQ_lt.mpr Q.two_pos

theorem inv_pos {a : R} (ha : 0 < a) : 0 < inv a := by
  have hne : a ≠ 0 := fun heq => lt_irrefl 0 (heq ▸ ha)
  rcases lt_trichotomy (inv a) 0 with h | h | h
  · have h1 := mul_pos ha (neg_pos.mpr h)
    rw [mul_neg, mul_inv_cancel hne] at h1
    exact False.elim (lt_irrefl 0 (lt_trans zero_lt_one (neg_pos.mp h1)))
  · have h1 := mul_inv_cancel hne
    rw [h, mul_zero] at h1
    exact False.elim (lt_irrefl 0 (h1 ▸ zero_lt_one))
  · exact h

theorem div_pos {a b : R} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := mul_pos ha (inv_pos hb)

theorem div_eq_mul_inv (a b : R) : a / b = a * inv b := rfl

theorem mul_div_cancel {a b : R} (hb : b ≠ 0) : a * b / b = a := by
  rw [div_eq_mul_inv, mul_assoc, mul_inv_cancel hb, mul_one]

theorem div_mul_cancel {a b : R} (hb : b ≠ 0) : a / b * b = a := by
  rw [div_eq_mul_inv, mul_assoc, inv_mul_cancel hb, mul_one]

theorem inv_lt_inv {a b : R} (ha : 0 < a) (hab : a < b) : inv b < inv a := by
  have hb : 0 < b := lt_trans ha hab
  have ha_ne : a ≠ 0 := fun h => lt_irrefl 0 (h ▸ ha)
  have hb_ne : b ≠ 0 := fun h => lt_irrefl 0 (h ▸ hb)
  have h1 := mul_lt_mul_of_pos_right hab (mul_pos (inv_pos ha) (inv_pos hb))
  have hl : a * (inv a * inv b) = inv b := by
    rw [← mul_assoc, mul_inv_cancel ha_ne, one_mul]
  have hr : b * (inv a * inv b) = inv a := by
    rw [mul_comm (inv a), ← mul_assoc, mul_inv_cancel hb_ne, one_mul]
  rw [hl, hr] at h1; exact h1

theorem ofQ_inv {a : Q} (ha : a ≠ 0) : ofQ (Q.inv a) = inv (ofQ a) := by
  have hne : ofQ a ≠ 0 := by
    intro heq
    rcases Q.lt_trichotomy a 0 with hl | rfl | hg
    · have := ofQ_lt.mpr hl; rw [heq] at this; exact lt_irrefl 0 this
    · exact ha rfl
    · have := ofQ_lt.mpr hg; rw [heq] at this; exact lt_irrefl 0 this
  have h1 : ofQ a * ofQ (Q.inv a) = 1 := by rw [← ofQ_mul, Q.mul_inv_cancel ha]; rfl
  have h2 := congrArg (inv (ofQ a) * ·) h1
  rw [← mul_assoc, inv_mul_cancel hne, one_mul, mul_one] at h2
  exact h2

noncomputable def abs (x : R) : R :=
  if 0 ≤ x then x else -x

theorem abs_of_nonneg {x : R} (h : 0 ≤ x) : abs x = x := by unfold abs; simp [h]
theorem abs_of_neg {x : R} (h : x < 0) : abs x = -x := by
  have hn : ¬ (0 ≤ x) := fun hle => hle h
  unfold abs; simp [hn]
theorem abs_nonneg (x : R) : 0 ≤ abs x := by
  unfold abs; split
  · assumption
  · rename_i h
    have hx : x < 0 := Classical.byContradiction fun hlt => h hlt
    exact le_of_lt (neg_pos.mpr hx)
theorem abs_neg (x : R) : abs (-x) = abs x := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · rw [abs_of_neg h, abs_of_nonneg (le_of_lt (neg_pos.mpr h))]
  · rw [neg_zero]
  · rw [abs_of_nonneg (le_of_lt h), abs_of_neg (by
      have := neg_lt_neg h; rw [neg_zero] at this; exact this), neg_neg]
theorem abs_sub_comm (a b : R) : abs (a - b) = abs (b - a) := by
  have : a - b = -(b - a) := by rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, add_comm]
  rw [this, abs_neg]
theorem abs_lt {a b : R} : abs a < b ↔ -b < a ∧ a < b := by
  rcases lt_trichotomy a 0 with h | rfl | h
  · rw [abs_of_neg h]
    constructor
    · intro hna
      refine ⟨by have := neg_lt_neg hna; rw [neg_neg] at this; exact this,
              lt_trans h (lt_trans (neg_pos.mpr h) hna)⟩
    · rintro ⟨h1, _⟩; have := neg_lt_neg h1; rw [neg_neg] at this; exact this
  · rw [abs_of_nonneg (le_refl 0)]
    constructor
    · intro hb; exact ⟨by have := neg_lt_neg hb; rw [neg_zero] at this; exact this, hb⟩
    · exact fun h => h.2
  · rw [abs_of_nonneg (le_of_lt h)]
    constructor
    · intro hab
      have hnb : -b < 0 := by have := neg_lt_neg (lt_trans h hab); rw [neg_zero] at this; exact this
      exact ⟨lt_trans hnb h, hab⟩
    · exact fun h => h.2
theorem abs_le {a b : R} : abs a ≤ b ↔ -b ≤ a ∧ a ≤ b := by
  rcases lt_trichotomy a 0 with h | rfl | h
  · rw [abs_of_neg h]
    constructor
    · intro hna
      have h1 : -b ≤ a := by
        rcases le_iff_lt_or_eq.mp hna with hl | rfl
        · exact le_of_lt (by have := neg_lt_neg hl; rw [neg_neg] at this; exact this)
        · rw [neg_neg]; exact le_refl a
      exact ⟨h1, le_of_lt (lt_of_lt_of_le (lt_trans h (neg_pos.mpr h)) hna)⟩
    · rintro ⟨h1, _⟩
      rcases le_iff_lt_or_eq.mp h1 with hl | heq
      · exact le_of_lt (by have := neg_lt_neg hl; rw [neg_neg] at this; exact this)
      · rw [← heq, neg_neg]; exact le_refl b
  · rw [abs_of_nonneg (le_refl 0)]
    constructor
    · intro hb
      refine ⟨?_, hb⟩
      rcases le_iff_lt_or_eq.mp hb with hl | rfl
      · exact le_of_lt (by have := neg_lt_neg hl; rw [neg_zero] at this; exact this)
      · rw [neg_zero]; exact le_refl 0
    · exact fun h => h.2
  · rw [abs_of_nonneg (le_of_lt h)]
    constructor
    · intro hab
      have hb : 0 < b := lt_of_lt_of_le h hab
      have hnb : -b < 0 := by have := neg_lt_neg hb; rw [neg_zero] at this; exact this
      exact ⟨le_of_lt (lt_trans hnb h), hab⟩
    · exact fun h => h.2

theorem le_abs_self (a : R) : a ≤ abs a := (abs_le.mp (le_refl (abs a))).2
theorem neg_le_abs (a : R) : -a ≤ abs a := by rw [← abs_neg]; exact le_abs_self (-a)

theorem abs_add_le (a b : R) : abs (a + b) ≤ abs a + abs b := by
  rw [abs_le]
  constructor
  · rw [neg_add]
    have h1 := (abs_le.mp (le_refl (abs a))).1
    have h2 := (abs_le.mp (le_refl (abs b))).1
    exact add_le_add h1 h2
  · exact add_le_add (le_abs_self a) (le_abs_self b)

theorem abs_mul (a b : R) : abs (a * b) = abs a * abs b := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rcases lt_trichotomy b 0 with hb | rfl | hb
    · rw [abs_of_neg ha, abs_of_neg hb]
      have hpos : 0 < a * b := by
        have := mul_pos (neg_pos.mpr ha) (neg_pos.mpr hb)
        rw [neg_mul, mul_neg, neg_neg] at this; exact this
      rw [abs_of_nonneg (le_of_lt hpos), neg_mul, mul_neg, neg_neg]
    · rw [mul_zero, abs_of_nonneg (le_refl 0), mul_zero]
    · rw [abs_of_neg ha, abs_of_nonneg (le_of_lt hb)]
      have hneg : a * b < 0 := by
        have := mul_pos (neg_pos.mpr ha) hb; rw [neg_mul] at this; exact neg_pos.mp this
      rw [abs_of_neg hneg, neg_mul]
  · rw [zero_mul, abs_of_nonneg (le_refl 0), zero_mul]
  · rcases lt_trichotomy b 0 with hb | rfl | hb
    · rw [abs_of_nonneg (le_of_lt ha), abs_of_neg hb]
      have hneg : a * b < 0 := by
        have := mul_pos ha (neg_pos.mpr hb); rw [mul_neg] at this; exact neg_pos.mp this
      rw [abs_of_neg hneg, mul_neg]
    · rw [mul_zero, abs_of_nonneg (le_refl 0), mul_zero]
    · rw [abs_of_nonneg (le_of_lt ha), abs_of_nonneg (le_of_lt hb),
          abs_of_nonneg (le_of_lt (mul_pos ha hb))]

theorem half_pos {ε : R} (h : 0 < ε) : 0 < ε / 2 := div_pos h zero_lt_two
theorem half_add_half (ε : R) : ε / 2 + ε / 2 = ε := by
  have h2 : (2 : R) ≠ 0 := fun h => lt_irrefl 0 (h ▸ zero_lt_two)
  have h11 : (1 : R) + 1 = 2 := by
    change ofQ (Q.ofNat 1) + ofQ (Q.ofNat 1) = ofQ (Q.ofNat 2)
    rw [← ofQ_add, ← Q.ofNat_add]
  calc ε / 2 + ε / 2 = ε * inv 2 + ε * inv 2 := rfl
    _ = ε * (inv 2 + inv 2) := (left_distrib _ _ _).symm
    _ = ε * ((1 + 1) * inv 2) := by rw [right_distrib, one_mul]
    _ = ε * (2 * inv 2) := by rw [h11]
    _ = ε * 1 := by rw [mul_inv_cancel h2]
    _ = ε := mul_one ε

theorem archimedean (x : R) : ∃ n : Nat, x < ofNat n := by
  induction x using Quotient.ind with | _ cx =>
  rcases cx.bounded with ⟨B, _, hB⟩
  rcases Q.archimedean B with ⟨n, hn⟩
  refine ⟨n, ?_⟩
  change CSeq.Pos (CSeq.add (CSeq.const (Q.ofNat n)) (CSeq.neg cx))
  refine ⟨(Q.ofNat n - B) / 2, Q.half_pos (Q.sub_pos.mpr hn), 0, fun k _ => ?_⟩
  change (Q.ofNat n - B) / 2 < Q.ofNat n + -(cx.seq k)
  have hle : cx.seq k < B := (Q.abs_lt.mp (hB k)).2
  have h1 : Q.ofNat n - B < Q.ofNat n - cx.seq k := by
    have := Q.add_lt_add_left (Q.sub_pos.mpr hle) (Q.ofNat n - B)
    rw [Q.add_zero] at this
    have heq : (Q.ofNat n - B) + (B - cx.seq k) = Q.ofNat n - cx.seq k := by
      change (Q.ofNat n + -B) + (B + -cx.seq k) = Q.ofNat n + -cx.seq k
      rw [Q.add_assoc, ← Q.add_assoc (-B), Q.neg_add_cancel, Q.zero_add]
    rw [heq] at this; exact this
  have hhalf : (Q.ofNat n - B) / 2 < Q.ofNat n - B := by
    have hp := Q.half_pos (Q.sub_pos.mpr hn)
    have := Q.add_lt_add_left hp ((Q.ofNat n - B) / 2)
    rw [Q.add_zero, Q.half_add_half] at this; exact this
  exact Q.lt_trans hhalf h1

theorem exists_ofQ_between {x y : R} (h : x < y) : ∃ q : Q, x < ofQ q ∧ ofQ q < y := by
  induction x using Quotient.ind with | _ cx =>
  induction y using Quotient.ind with | _ cy =>
  rcases h with ⟨c, hc, N1, hN1⟩
  have hc4 : 0 < (c / 2) / 2 := Q.half_pos (Q.half_pos hc)
  rcases cx.cauchy ((c / 2) / 2) hc4 with ⟨N2, hN2⟩
  rcases cy.cauchy ((c / 2) / 2) hc4 with ⟨N3, hN3⟩
  let M := Nat.max N1 (Nat.max N2 N3)
  let q := (cx.seq M + cy.seq M) / 2
  have hM1 : c < cy.seq M - cx.seq M := hN1 M (Nat.le_max_left _ _)
  refine ⟨q, ?_, ?_⟩
  · -- x < ofQ q: q - cx.seq n > c / 4 for n ≥ M
    refine ⟨(c / 2) / 2, hc4, M, fun n hn => ?_⟩
    change (c / 2) / 2 < q + -cx.seq n
    have hdiff := (Q.abs_lt.mp (hN2 n M (Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hn)
      (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)))).2
    -- q - cx.seq M = (cy.seq M - cx.seq M) / 2 > c / 2
    have hqM : q - cx.seq M = (cy.seq M - cx.seq M) / 2 := by
      have h1 : (q - cx.seq M) + (q - cx.seq M) = cy.seq M - cx.seq M := by
        have hre : (q + -cx.seq M) + (q + -cx.seq M) = (q + q) + (-cx.seq M + -cx.seq M) := by
          rw [Q.add_assoc, ← Q.add_assoc (-cx.seq M), Q.add_comm (-cx.seq M) q,
              Q.add_assoc q, ← Q.add_assoc]
        change (q + -cx.seq M) + (q + -cx.seq M) = cy.seq M + -cx.seq M
        rw [hre]
        have hqq : q + q = cx.seq M + cy.seq M := Q.half_add_half _
        rw [hqq, Q.add_assoc (cx.seq M), ← Q.add_assoc (cy.seq M) (-cx.seq M),
            Q.add_comm (cy.seq M) (-cx.seq M), Q.add_assoc (-cx.seq M), ← Q.add_assoc (cx.seq M) (-cx.seq M),
            Q.add_neg_cancel, Q.zero_add, Q.add_comm]
      have h2 := congrArg (· / 2) h1
      have hdup : ∀ z : Q, (z + z) / 2 = z := fun z => by
        change (z + z) * Q.inv 2 = z
        rw [Q.right_distrib]; exact Q.half_add_half z
      rw [hdup] at h2; exact h2
    have hgt : c / 2 < q - cx.seq M := by
      rw [hqM]
      have s := Q.mul_pos (Q.sub_pos.mpr hM1) (Q.inv_pos Q.two_pos)
      rw [Q.sub_mul] at s; exact Q.sub_pos.mp s
    have hsplit : q - cx.seq n = (q - cx.seq M) - (cx.seq n - cx.seq M) := by
      change q + -cx.seq n = (q + -cx.seq M) + -(cx.seq n + -cx.seq M)
      rw [Q.neg_add, Q.neg_neg, Q.add_assoc, ← Q.add_assoc (-cx.seq M), Q.add_comm (-cx.seq M) (-cx.seq n),
          Q.add_assoc (-cx.seq n), Q.neg_add_cancel, Q.add_zero]
    change (c / 2) / 2 < q - cx.seq n
    rw [hsplit]
    have hsub1 : (c / 2) / 2 + (cx.seq n - cx.seq M) < c / 2 := by
      have htmp := Q.add_lt_add_left hdiff ((c / 2) / 2)
      rwa [Q.half_add_half] at htmp
    have hsub2 := Q.lt_trans hsub1 hgt
    have hsub3 := Q.add_lt_add_right hsub2 (-(cx.seq n - cx.seq M))
    rw [Q.add_assoc, Q.add_neg_cancel, Q.add_zero] at hsub3
    exact hsub3
  · -- ofQ q < y: cy.seq n - q > c / 4 for n ≥ M
    refine ⟨(c / 2) / 2, hc4, M, fun n hn => ?_⟩
    change (c / 2) / 2 < cy.seq n + -q
    have hdiff := (Q.abs_lt.mp (hN3 M n (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
      (Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) hn))).2
    have hMq : cy.seq M - q = (cy.seq M - cx.seq M) / 2 := by
      have h1 : (cy.seq M - q) + (cy.seq M - q) = cy.seq M - cx.seq M := by
        have hre : (cy.seq M + -q) + (cy.seq M + -q) = (cy.seq M + cy.seq M) + -(q + q) := by
          rw [Q.neg_add, Q.add_assoc, ← Q.add_assoc (-q), Q.add_comm (-q) (cy.seq M),
              Q.add_assoc (cy.seq M), ← Q.add_assoc]
        change (cy.seq M + -q) + (cy.seq M + -q) = cy.seq M + -cx.seq M
        rw [hre]
        have hqq : q + q = cx.seq M + cy.seq M := Q.half_add_half _
        rw [hqq, Q.neg_add, Q.add_assoc (cy.seq M), ← Q.add_assoc (cy.seq M) (-cx.seq M),
            Q.add_comm (cy.seq M) (-cx.seq M), Q.add_assoc (-cx.seq M), Q.add_neg_cancel, Q.add_zero, Q.add_comm]
      have h2 := congrArg (· / 2) h1
      have hdup : ∀ z : Q, (z + z) / 2 = z := fun z => by
        change (z + z) * Q.inv 2 = z
        rw [Q.right_distrib]; exact Q.half_add_half z
      rw [hdup] at h2; exact h2
    have hgt : c / 2 < cy.seq M - q := by
      rw [hMq]
      have s := Q.mul_pos (Q.sub_pos.mpr hM1) (Q.inv_pos Q.two_pos)
      rw [Q.sub_mul] at s; exact Q.sub_pos.mp s
    have hsplit : cy.seq n - q = (cy.seq M - q) - (cy.seq M - cy.seq n) := by
      change cy.seq n + -q = (cy.seq M + -q) + -(cy.seq M + -cy.seq n)
      rw [Q.neg_add, Q.neg_neg, Q.add_comm (cy.seq M) (-q), Q.add_assoc (-q),
          ← Q.add_assoc (cy.seq M), Q.add_neg_cancel, Q.zero_add, Q.add_comm]
    change (c / 2) / 2 < cy.seq n - q
    rw [hsplit]
    have hsub1 : (c / 2) / 2 + (cy.seq M - cy.seq n) < c / 2 := by
      have htmp := Q.add_lt_add_left hdiff ((c / 2) / 2)
      rwa [Q.half_add_half] at htmp
    have hsub2 := Q.lt_trans hsub1 hgt
    have hsub3 := Q.add_lt_add_right hsub2 (-(cy.seq M - cy.seq n))
    rw [Q.add_assoc, Q.add_neg_cancel, Q.add_zero] at hsub3
    exact hsub3

-- Convergence & Cauchy completeness of R
def TendsTo (f : Nat → R) (L : R) : Prop :=
  ∀ ε : R, 0 < ε → ∃ N : Nat, ∀ n, N ≤ n → abs (f n - L) < ε

def IsCauchy (f : Nat → R) : Prop :=
  ∀ ε : R, 0 < ε → ∃ N : Nat, ∀ m n, N ≤ m → N ≤ n → abs (f m - f n) < ε

theorem ofQ_abs (q : Q) : ofQ (Q.abs q) = abs (ofQ q) := by
  rcases Q.lt_trichotomy q 0 with h | rfl | h
  · rw [Q.abs_of_neg h, ofQ_neg, abs_of_neg (ofQ_lt.mpr h)]
  · change ofQ (Q.abs 0) = abs 0
    rw [Q.abs_of_nonneg (Q.le_iff_lt_or_eq.mpr (Or.inr rfl)), abs_of_nonneg (le_refl 0)]; rfl
  · rw [Q.abs_of_nonneg (Q.le_iff_lt_or_eq.mpr (Or.inl h)), abs_of_nonneg (le_of_lt (ofQ_lt.mpr h))]

theorem cseq_tendsTo_mk (c : CSeq) : TendsTo (fun n => ofQ (c.seq n)) (mk c) := by
  intro ε hε
  rcases exists_ofQ_between hε with ⟨δ, hδ0, hδe⟩
  have hδ : 0 < δ := ofQ_lt.mp hδ0
  rcases c.cauchy (δ / 2) (Q.half_pos hδ) with ⟨N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  have hlt : abs (ofQ (c.seq n) - mk c) < ofQ δ := by
    rw [abs_lt]
    constructor
    · change CSeq.Pos (CSeq.add (CSeq.add (CSeq.const (c.seq n)) (CSeq.neg c)) (CSeq.neg (CSeq.const (-δ))))
      refine ⟨δ / 2, Q.half_pos hδ, N, fun k hk => ?_⟩
      change δ / 2 < (c.seq n + -(c.seq k)) + -(-δ)
      rw [Q.neg_neg]
      have h1 := (Q.abs_lt.mp (hN n k hn hk)).1
      have h2 := Q.add_lt_add_right h1 δ
      have h3 : -(δ / 2) + δ = δ / 2 := by
        calc -(δ / 2) + δ = -(δ / 2) + (δ / 2 + δ / 2) := by rw [Q.half_add_half]
          _ = (-(δ / 2) + δ / 2) + δ / 2 := (Q.add_assoc _ _ _).symm
          _ = 0 + δ / 2 := by rw [Q.neg_add_cancel]
          _ = δ / 2 := Q.zero_add _
      rw [h3] at h2
      exact h2
    · change CSeq.Pos (CSeq.add (CSeq.const δ) (CSeq.neg (CSeq.add (CSeq.const (c.seq n)) (CSeq.neg c))))
      refine ⟨δ / 2, Q.half_pos hδ, N, fun k hk => ?_⟩
      change δ / 2 < δ + -(c.seq n + -(c.seq k))
      rw [Q.neg_add, Q.neg_neg]
      have h1 := (Q.abs_lt.mp (hN n k hn hk)).2
      have h2 := Q.add_lt_add_left (Q.sub_pos.mpr h1) (δ / 2)
      rw [Q.add_zero] at h2
      have h3 : δ / 2 + (δ / 2 - (c.seq n - c.seq k)) = δ + (-c.seq n + c.seq k) := by
        change δ / 2 + (δ / 2 + -(c.seq n + -c.seq k)) = δ + (-c.seq n + c.seq k)
        rw [← Q.add_assoc, Q.half_add_half, Q.neg_add, Q.neg_neg]
      rw [h3] at h2; exact h2
  exact lt_trans hlt hδe

theorem cauchy_complete {f : Nat → R} (hf : IsCauchy f) : ∃ L : R, TendsTo f L := by
  have hexq : ∀ n : Nat, ∃ q : Q, f n < ofQ q ∧ ofQ q < f n + ofQ (Q.inv (Q.ofNat (n + 1))) := fun n =>
    exists_ofQ_between (by
      have hp : (0 : R) < ofQ (Q.inv (Q.ofNat (n + 1))) :=
        ofQ_lt.mpr (Q.inv_pos (Q.ofNat_pos (Nat.succ_pos n)))
      have := add_lt_add_left hp (f n); rw [add_zero] at this; exact this)
  let q : Nat → Q := fun n => Classical.choose (hexq n)
  have hq : ∀ n, abs (ofQ (q n) - f n) < ofQ (Q.inv (Q.ofNat (n + 1))) := fun n => by
    have hs1 : f n < ofQ (q n) := (Classical.choose_spec (hexq n)).1
    have hs2 : ofQ (q n) < f n + ofQ (Q.inv (Q.ofNat (n + 1))) := (Classical.choose_spec (hexq n)).2
    have hpos : 0 < ofQ (q n) - f n := sub_pos.mpr hs1
    rw [abs_of_nonneg (le_of_lt hpos)]
    have h2 := add_lt_add_right hs2 (-f n)
    have hr : f n + ofQ (Q.inv (Q.ofNat (n + 1))) + -f n = ofQ (Q.inv (Q.ofNat (n + 1))) := by
      rw [add_comm (f n), add_assoc, add_neg_cancel, add_zero]
    rw [hr] at h2
    exact h2
  let cq : CSeq := {
    seq := q
    cauchy := fun ε hε => by
      have hε3 : 0 < ε / 3 := Q.div_pos hε (Q.ofNat_pos (by decide))
      have hε3R : (0 : R) < ofQ (ε / 3) := ofQ_lt.mpr hε3
      rcases hf (ofQ (ε / 3)) hε3R with ⟨N1, hN1⟩
      rcases Q.exists_inv_nat_lt hε3 with ⟨N2, hN2⟩
      refine ⟨Nat.max N1 N2, fun m n hm hn => ?_⟩
      have htri1 : abs (ofQ (q m) - ofQ (q n)) ≤
          abs (ofQ (q m) - f m) + (abs (f m - f n) + abs (f n - ofQ (q n))) := by
        have hsp : ofQ (q m) - ofQ (q n) = (ofQ (q m) - f m) + ((f m - f n) + (f n - ofQ (q n))) := by
          rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg]
          have hinner : f m + -f n + (f n + -ofQ (q n)) = f m + -ofQ (q n) := by
            rw [add_assoc (f m), ← add_assoc (-f n), neg_add_cancel, zero_add]
          rw [hinner, add_assoc (ofQ (q m)), ← add_assoc (-f m), neg_add_cancel, zero_add]
        rw [hsp]
        exact le_trans (abs_add_le _ _) (add_le_add (le_refl _) (abs_add_le _ _))
      have hinv_mono : ∀ k, N2 ≤ k → ofQ (Q.inv (Q.ofNat (k + 1))) < ofQ (ε / 3) := by
        intro k hk
        apply ofQ_lt.mpr
        by_cases heq : k = N2
        · subst heq; exact hN2
        · have hqlt : Q.ofNat (N2 + 1) < Q.ofNat (k + 1) := by
            change QRep.lt (QRep.ofNat (N2 + 1)) (QRep.ofNat (k + 1))
            unfold QRep.lt QRep.ofNat; simp only [Int.natCast_one, Int.mul_one]; omega
          have hk_ne : Q.ofNat (k + 1) ≠ 0 := by
            intro h; have hp := Q.ofNat_pos (Nat.succ_pos k); rw [h] at hp; exact Q.lt_irrefl 0 hp
          have hN_ne : Q.ofNat (N2 + 1) ≠ 0 := by
            intro h; have hp := Q.ofNat_pos (Nat.succ_pos N2); rw [h] at hp; exact Q.lt_irrefl 0 hp
          have hinvlt : Q.inv (Q.ofNat (k + 1)) < Q.inv (Q.ofNat (N2 + 1)) := by
            have := inv_lt_inv (ofQ_lt.mpr (Q.ofNat_pos (Nat.succ_pos N2))) (ofQ_lt.mpr hqlt)
            rw [← ofQ_inv hk_ne, ← ofQ_inv hN_ne] at this
            exact ofQ_lt.mp this
          exact Q.lt_trans hinvlt hN2
      have hm1 := lt_trans (hq m) (hinv_mono m (Nat.le_trans (Nat.le_max_right _ _) hm))
      have hn1 : abs (f n - ofQ (q n)) < ofQ (ε / 3) := by
        rw [abs_sub_comm]; exact lt_trans (hq n) (hinv_mono n (Nat.le_trans (Nat.le_max_right _ _) hn))
      have hmn := hN1 m n (Nat.le_trans (Nat.le_max_left _ _) hm) (Nat.le_trans (Nat.le_max_left _ _) hn)
      have hsum : abs (ofQ (q m) - f m) + (abs (f m - f n) + abs (f n - ofQ (q n))) < ofQ ε := by
        have h3 : ofQ (ε / 3) + (ofQ (ε / 3) + ofQ (ε / 3)) = ofQ ε := by
          rw [← ofQ_add, ← ofQ_add]
          congr 1
          have h3ne : (3 : Q) ≠ 0 := by
            intro h; have hp : (0 : Q) < 3 := Q.ofNat_pos (by decide : 0 < 3); rw [h] at hp; exact Q.lt_irrefl 0 hp
          have h111 : (1 : Q) + (1 + 1) = 3 := by
            change Q.ofNat 1 + (Q.ofNat 1 + Q.ofNat 1) = Q.ofNat 3
            rw [← Q.ofNat_add, ← Q.ofNat_add]
          calc ε / 3 + (ε / 3 + ε / 3) = ε * Q.inv 3 + (ε * Q.inv 3 + ε * Q.inv 3) := rfl
            _ = ε * (Q.inv 3 + (Q.inv 3 + Q.inv 3)) := by rw [Q.left_distrib, Q.left_distrib]
            _ = ε * ((1 + (1 + 1)) * Q.inv 3) := by rw [Q.right_distrib, Q.right_distrib, Q.one_mul]
            _ = ε * (3 * Q.inv 3) := by rw [h111]
            _ = ε * 1 := by rw [Q.mul_inv_cancel h3ne]
            _ = ε := Q.mul_one ε
        rw [← h3]
        exact lt_trans (add_lt_add_right hm1 _)
          (add_lt_add_left (lt_trans (add_lt_add_right hmn _) (add_lt_add_left hn1 _)) _)
      have hltR := lt_of_le_of_lt htri1 hsum
      rw [← ofQ_sub, ← ofQ_abs] at hltR
      exact ofQ_lt.mp hltR
  }
  refine ⟨mk cq, fun ε hε => ?_⟩
  rcases cseq_tendsTo_mk cq (ε / 2) (half_pos hε) with ⟨N1, hN1⟩
  rcases exists_ofQ_between (half_pos hε) with ⟨δ, hδ0, hδe⟩
  rcases Q.exists_inv_nat_lt (ofQ_lt.mp hδ0) with ⟨N2, hN2⟩
  refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
  have hsp : f n - mk cq = (f n - ofQ (q n)) + (ofQ (q n) - mk cq) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, add_assoc, ← add_assoc (-ofQ (q n)),
        neg_add_cancel, zero_add]
  rw [hsp]
  have h1 : abs (f n - ofQ (q n)) < ε / 2 := by
    rw [abs_sub_comm]
    have hge : N2 ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
    have hinv : ofQ (Q.inv (Q.ofNat (n + 1))) ≤ ofQ (Q.inv (Q.ofNat (N2 + 1))) := by
      by_cases heq : n = N2
      · subst heq; exact le_refl _
      · have hqlt : Q.ofNat (N2 + 1) < Q.ofNat (n + 1) := by
          change QRep.lt (QRep.ofNat (N2 + 1)) (QRep.ofNat (n + 1))
          unfold QRep.lt QRep.ofNat; simp only [Int.natCast_one, Int.mul_one]; omega
        have hn_ne : Q.ofNat (n + 1) ≠ 0 := by
          intro h; have hp := Q.ofNat_pos (Nat.succ_pos n); rw [h] at hp; exact Q.lt_irrefl 0 hp
        have hN_ne : Q.ofNat (N2 + 1) ≠ 0 := by
          intro h; have hp := Q.ofNat_pos (Nat.succ_pos N2); rw [h] at hp; exact Q.lt_irrefl 0 hp
        have := inv_lt_inv (ofQ_lt.mpr (Q.ofNat_pos (Nat.succ_pos N2))) (ofQ_lt.mpr hqlt)
        rw [← ofQ_inv hn_ne, ← ofQ_inv hN_ne] at this
        exact le_of_lt this
    exact lt_trans (lt_of_lt_of_le (hq n) hinv) (lt_trans (ofQ_lt.mpr hN2) hδe)
  have h2 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have hsum : abs (f n - ofQ (q n)) + abs (ofQ (q n) - mk cq) < ε := by
    rw [← half_add_half ε]
    exact lt_trans (add_lt_add_right h1 _) (add_lt_add_left h2 _)
  exact lt_of_le_of_lt (abs_add_le _ _) hsum

-- ============================================================================
-- SECTION 3: CALCULUS PRIMITIVES ON R (LIMITS, DERIVATIVES, IVT, MONOTONICITY)
-- ============================================================================

def pow (x : R) : Nat → R
  | 0 => 1
  | n + 1 => pow x n * x

instance : HPow R Nat R := ⟨pow⟩

theorem pow_zero (x : R) : x ^ (0 : Nat) = 1 := rfl
theorem pow_succ (x : R) (n : Nat) : x ^ (n + 1) = x ^ n * x := rfl
theorem pow_one (x : R) : x ^ (1 : Nat) = x := one_mul x
theorem pow_two (x : R) : x ^ (2 : Nat) = x * x := by rw [pow_succ, pow_one]
theorem pow_pos {x : R} (hx : 0 < x) : ∀ n : Nat, 0 < x ^ n
  | 0 => zero_lt_one
  | n + 1 => mul_pos (pow_pos hx n) hx
theorem pow_nonneg {x : R} (hx : 0 ≤ x) : ∀ n : Nat, 0 ≤ x ^ n
  | 0 => le_of_lt zero_lt_one
  | n + 1 => mul_nonneg (pow_nonneg hx n) hx

theorem sub_mul (a b c : R) : (a - b) * c = a * c - b * c := by
  rw [sub_eq_add_neg, sub_eq_add_neg, right_distrib, neg_mul]
theorem mul_sub (a b c : R) : a * (b - c) = a * b - a * c := by
  rw [sub_eq_add_neg, sub_eq_add_neg, left_distrib, mul_neg]

theorem neg_le_neg {a b : R} (h : a ≤ b) : -b ≤ -a := by
  rcases le_iff_lt_or_eq.mp h with h | rfl
  · exact le_of_lt (neg_lt_neg h)
  · exact le_refl _

theorem sub_le_sub_right {a b : R} (h : a ≤ b) (c : R) : a - c ≤ b - c :=
  add_le_add h (le_refl (-c))

theorem ne_of_gt {a b : R} (h : a < b) : b ≠ a := fun heq => lt_irrefl a (heq ▸ h)
theorem ne_of_lt {a b : R} (h : a < b) : a ≠ b := fun heq => lt_irrefl a (heq ▸ h)

theorem inv_mul_eq_mul_inv (a b : R) (ha : a ≠ 0) (hb : b ≠ 0) :
    inv (a * b) = inv a * inv b := by
  have hab : a * b ≠ 0 := by
    intro h
    have h1 := congrArg (inv a * ·) h
    rw [← mul_assoc, inv_mul_cancel ha, one_mul, mul_zero] at h1
    exact hb h1
  have h1 : (a * b) * (inv a * inv b) = 1 := by
    calc (a * b) * (inv a * inv b) = (a * inv a) * (b * inv b) := by
          rw [mul_assoc a, ← mul_assoc b, mul_comm b (inv a), mul_assoc (inv a), ← mul_assoc a]
      _ = 1 * 1 := by rw [mul_inv_cancel ha, mul_inv_cancel hb]
      _ = 1 := one_mul 1
  have h2 := congrArg (inv (a * b) * ·) h1
  rw [← mul_assoc, inv_mul_cancel hab, one_mul, mul_one] at h2
  exact h2.symm

theorem abs_inv {a : R} (ha : a ≠ 0) : abs (inv a) = inv (abs a) := by
  have h1 : abs a * abs (inv a) = 1 := by
    rw [← abs_mul, mul_inv_cancel ha, abs_of_nonneg (le_of_lt zero_lt_one)]
  have hax : abs a ≠ 0 := by
    intro h0
    rcases lt_trichotomy a 0 with h | rfl | h
    · rw [abs_of_neg h] at h0
      have := congrArg (-·) h0; rw [neg_neg, neg_zero] at this; exact ha this
    · exact ha rfl
    · rw [abs_of_nonneg (le_of_lt h)] at h0; exact ha h0
  have h2 := congrArg (inv (abs a) * ·) h1
  rw [← mul_assoc, inv_mul_cancel hax, one_mul, mul_one] at h2
  exact h2

theorem abs_div {a b : R} (hb : b ≠ 0) : abs (a / b) = abs a / abs b := by
  rw [div_eq_mul_inv, abs_mul, abs_inv hb]; rfl

noncomputable def rmin (a b : R) : R := if a ≤ b then a else b
noncomputable def rmax (a b : R) : R := if a ≤ b then b else a

theorem rmin_le_left (a b : R) : rmin a b ≤ a := by
  unfold rmin; split
  · exact le_refl a
  · rename_i h; exact le_of_lt (Classical.byContradiction fun hn => h hn)
theorem rmin_le_right (a b : R) : rmin a b ≤ b := by
  unfold rmin; split
  · assumption
  · exact le_refl b
theorem lt_rmin {a b c : R} (ha : c < a) (hb : c < b) : c < rmin a b := by
  unfold rmin; split
  · exact ha
  · exact hb
theorem rmin_pos {a b : R} (ha : 0 < a) (hb : 0 < b) : 0 < rmin a b := lt_rmin ha hb

theorem ofNat_add (m n : Nat) : ofNat (m + n) = ofNat m + ofNat n := by
  unfold ofNat; rw [Q.ofNat_add, ofQ_add]
theorem ofNat_mul (m n : Nat) : ofNat (m * n) = ofNat m * ofNat n := by
  unfold ofNat; rw [Q.ofNat_mul, ofQ_mul]
theorem ofNat_lt {m n : Nat} (h : m < n) : ofNat m < ofNat n := by
  unfold ofNat; apply ofQ_lt.mpr
  change QRep.lt (QRep.ofNat m) (QRep.ofNat n)
  unfold QRep.lt QRep.ofNat; simp only [Int.natCast_one, Int.mul_one]; omega
theorem ofNat_pos {n : Nat} (h : 0 < n) : (0 : R) < ofNat n := ofNat_lt h

theorem nat_lt_pow_two : ∀ n : Nat, n < 2 ^ n
  | 0 => by decide
  | n + 1 => by
    have ih := nat_lt_pow_two n
    have hpow : 2 ^ (n + 1) = 2 ^ n * 2 := rfl
    omega

theorem pow_two_ofNat (n : Nat) : (2 : R) ^ n = ofNat (2 ^ n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, ih]
    change ofNat (2 ^ n) * ofNat 2 = ofNat (2 ^ n * 2)
    rw [ofNat_mul]

theorem sub_add_cancel (a b : R) : a - b + b = a := by
  rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero]
theorem add_sub_cancel (a b : R) : a + b - b = a := by
  rw [sub_eq_add_neg, add_assoc, add_neg_cancel, add_zero]
theorem add_sub_cancel_left (a b : R) : a + b - a = b := by
  rw [add_comm, add_sub_cancel]
theorem add_sub_self (a b : R) : a + (b - a) = b := by
  rw [add_comm, sub_add_cancel]
theorem neg_sub (a b : R) : -(a - b) = b - a := by
  rw [sub_eq_add_neg, neg_add, neg_neg, add_comm]; rfl
theorem diff_sq (a b : R) : (a - b) * (a + b) = a * a - b * b := by
  rw [sub_mul, left_distrib, left_distrib, mul_comm b a,
      sub_eq_add_neg, neg_add, add_assoc (a * a), ← add_assoc (a * b),
      add_neg_cancel, zero_add]; rfl
theorem mid_sub_left (x y : R) : (x + y) / 2 - x = (y - x) / 2 := by
  have h1 : ((x + y) / 2 - x) + ((x + y) / 2 - x) = y - x := by
    rw [sub_eq_add_neg, add_assoc ((x + y) / 2), ← add_assoc (-x), add_comm (-x) ((x + y) / 2),
        add_assoc ((x + y) / 2), ← add_assoc ((x + y) / 2), half_add_half,
        add_assoc x, ← add_assoc y (-x), add_comm y (-x), add_assoc (-x),
        ← add_assoc x (-x), add_neg_cancel, zero_add]; rfl
  have h2 := congrArg (· / 2) h1
  have hdup : ∀ z : R, (z + z) / 2 = z := fun z => by
    rw [div_eq_mul_inv, right_distrib]; exact half_add_half z
  rwa [hdup] at h2
theorem right_sub_mid (x y : R) : y - (x + y) / 2 = (y - x) / 2 := by
  have h1 : (y - (x + y) / 2) + (y - (x + y) / 2) = y - x := by
    rw [sub_eq_add_neg, add_assoc y, ← add_assoc (-((x + y) / 2)), add_comm (-((x + y) / 2)) y,
        add_assoc y, ← add_assoc y, ← neg_add, half_add_half, neg_add,
        add_assoc y, ← add_assoc y (-x), add_comm y (-x), add_assoc (-x),
        add_neg_cancel, add_zero]; rfl
  have h2 := congrArg (· / 2) h1
  have hdup : ∀ z : R, (z + z) / 2 = z := fun z => by
    rw [div_eq_mul_inv, right_distrib]; exact half_add_half z
  rwa [hdup] at h2

theorem exists_div_pow_two_lt {a ε : R} (hε : 0 < ε) :
    ∃ n : Nat, a / (2 : R) ^ n < ε := by
  rcases archimedean (a / ε) with ⟨N, hN⟩
  refine ⟨N, ?_⟩
  have h1 : ofNat N < (2 : R) ^ N := by rw [pow_two_ofNat]; exact ofNat_lt (nat_lt_pow_two N)
  have h2 : a / ε < (2 : R) ^ N := lt_trans hN h1
  have hp2 : (0 : R) < (2 : R) ^ N := pow_pos zero_lt_two N
  have h3 := mul_lt_mul_of_pos_right h2 (mul_pos hε (inv_pos hp2))
  have hl : a / ε * (ε * inv ((2 : R) ^ N)) = a / (2 : R) ^ N := by
    rw [← mul_assoc, div_mul_cancel (ne_of_gt hε)]; rfl
  have hr : (2 : R) ^ N * (ε * inv ((2 : R) ^ N)) = ε := by
    rw [mul_comm ε, ← mul_assoc, mul_inv_cancel (ne_of_gt hp2), one_mul]
  rw [hl, hr] at h3; exact h3

theorem tendsTo_unique {f : Nat → R} {L1 L2 : R} (h1 : TendsTo f L1) (h2 : TendsTo f L2) :
    L1 = L2 := by
  exact Classical.byContradiction fun hne => by
    have hpos : 0 < abs (L1 - L2) := by
      rcases lt_trichotomy (L1 - L2) 0 with hl | heq | hg
      · rw [abs_of_neg hl]; exact neg_pos.mpr hl
      · apply False.elim; apply hne
        have := congrArg (· + L2) heq
        rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero, zero_add] at this
        exact this
      · rw [abs_of_nonneg (le_of_lt hg)]; exact hg
    rcases h1 (abs (L1 - L2) / 2) (half_pos hpos) with ⟨N1, hN1⟩
    rcases h2 (abs (L1 - L2) / 2) (half_pos hpos) with ⟨N2, hN2⟩
    let n := Nat.max N1 N2
    have ha := hN1 n (Nat.le_max_left _ _)
    have hb := hN2 n (Nat.le_max_right _ _)
    have hsp : L1 - L2 = (L1 - f n) + (f n - L2) := by
      rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, add_assoc, ← add_assoc (-f n),
          neg_add_cancel, zero_add]
    have htri : abs (L1 - L2) ≤ abs (L1 - f n) + abs (f n - L2) := by
      rw [hsp]; exact abs_add_le _ _
    rw [abs_sub_comm L1 (f n)] at htri
    have hsum : abs (f n - L1) + abs (f n - L2) < abs (L1 - L2) := by
      rw [← half_add_half (abs (L1 - L2))]
      exact lt_trans (add_lt_add_right ha _) (add_lt_add_left hb _)
    exact lt_irrefl _ (lt_of_le_of_lt htri hsum)

theorem tendsTo_le_of_le {f : Nat → R} {L b : R} (hf : TendsTo f L) (hle : ∀ n, f n ≤ b) :
    L ≤ b := by
  exact Classical.byContradiction fun hnot => by
    have hlt : b < L := Classical.byContradiction fun hn => hnot hn
    rcases hf (L - b) (sub_pos.mpr hlt) with ⟨N, hN⟩
    have h1 := (abs_lt.mp (hN N (Nat.le_refl N))).1
    -- -(L - b) < f N - L => b < f N
    have h2 := add_lt_add_right h1 L
    rw [sub_eq_add_neg, neg_add, neg_neg, sub_eq_add_neg, add_assoc (-L), add_comm b L,
        ← add_assoc (-L), neg_add_cancel, zero_add, add_assoc (f N), neg_add_cancel, add_zero] at h2
    exact hle N h2

theorem tendsTo_ge_of_ge {f : Nat → R} {L a : R} (hf : TendsTo f L) (hge : ∀ n, a ≤ f n) :
    a ≤ L := by
  exact Classical.byContradiction fun hnot => by
    have hlt : L < a := Classical.byContradiction fun hn => hnot hn
    rcases hf (a - L) (sub_pos.mpr hlt) with ⟨N, hN⟩
    have h1 := (abs_lt.mp (hN N (Nat.le_refl N))).2
    have h2 := add_lt_add_right h1 L
    rw [sub_eq_add_neg, sub_eq_add_neg, add_assoc (f N), neg_add_cancel, add_zero,
        add_assoc a, neg_add_cancel, add_zero] at h2
    exact hge N h2

theorem tendsTo_sub_zero {a b : Nat → R} {L : R}
    (ha : TendsTo a L) (hdiff : TendsTo (fun n => b n - a n) 0) : TendsTo b L := by
  intro ε hε
  rcases ha (ε / 2) (half_pos hε) with ⟨N1, hN1⟩
  rcases hdiff (ε / 2) (half_pos hε) with ⟨N2, hN2⟩
  refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
  have hsp : b n - L = (b n - a n) + (a n - L) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, add_assoc, ← add_assoc (-a n),
        neg_add_cancel, zero_add]
  rw [hsp]
  have h1 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  rw [sub_zero] at h1
  have h2 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have hsum : abs (b n - a n) + abs (a n - L) < ε := by
    rw [← half_add_half ε]; exact lt_trans (add_lt_add_right h1 _) (add_lt_add_left h2 _)
  exact lt_of_le_of_lt (abs_add_le _ _) hsum

-- Continuity and differentiability
def ContinuousAt (f : R → R) (x : R) : Prop :=
  ∀ ε : R, 0 < ε → ∃ δ : R, 0 < δ ∧ ∀ y : R, abs (y - x) < δ → abs (f y - f x) < ε

def ContinuousOn (f : R → R) (a b : R) : Prop :=
  ∀ x : R, a ≤ x → x ≤ b → ContinuousAt f x

def HasDerivAt (f : R → R) (d : R) (x : R) : Prop :=
  ∀ ε : R, 0 < ε → ∃ δ : R, 0 < δ ∧ ∀ h : R, h ≠ 0 → abs h < δ → abs ((f (x + h) - f x) / h - d) < ε

theorem hasDerivAt_imp_continuousAt {f : R → R} {d x : R} (hf : HasDerivAt f d x) :
    ContinuousAt f x := by
  intro ε hε
  rcases hf 1 zero_lt_one with ⟨δ1, hδ1, hD⟩
  have hM : 0 < abs d + 1 := lt_of_le_of_lt (abs_nonneg d) (by
    have := add_lt_add_left zero_lt_one (abs d); rw [add_zero] at this; exact this)
  refine ⟨rmin δ1 (ε / (abs d + 1)), rmin_pos hδ1 (div_pos hε hM), fun y hy => ?_⟩
  by_cases heq : y = x
  · subst heq; rw [sub_self, abs_of_nonneg (le_refl 0)]; exact hε
  · have hh0 : y - x ≠ 0 := fun h0 => heq (by
      have := congrArg (· + x) h0; rwa [sub_add_cancel, zero_add] at this)
    have hyx : x + (y - x) = y := add_sub_self x y
    have hh1 : abs (y - x) < δ1 := lt_of_lt_of_le hy (rmin_le_left _ _)
    have hh2 : abs (y - x) < ε / (abs d + 1) := lt_of_lt_of_le hy (rmin_le_right _ _)
    have hq := hD (y - x) hh0 hh1
    rw [hyx] at hq
    have hq_le : abs ((f y - f x) / (y - x)) < abs d + 1 := by
      have hsp : (f y - f x) / (y - x) = ((f y - f x) / (y - x) - d) + d := (sub_add_cancel _ _).symm
      have htri := abs_add_le ((f y - f x) / (y - x) - d) d
      rw [← hsp] at htri
      have hsum := add_lt_add_right hq (abs d)
      rw [add_comm 1 (abs d)] at hsum
      exact lt_of_le_of_lt htri hsum
    have habs_h_pos : 0 < abs (y - x) := by
      rcases lt_trichotomy (y - x) 0 with hl | h0 | hg
      · rw [abs_of_neg hl]; exact neg_pos.mpr hl
      · exact False.elim (hh0 h0)
      · rw [abs_of_nonneg (le_of_lt hg)]; exact hg
    have heq2 : abs (f y - f x) = abs ((f y - f x) / (y - x)) * abs (y - x) := by
      rw [abs_div hh0, div_mul_cancel (ne_of_gt habs_h_pos)]
    rw [heq2]
    have hstep1 := mul_lt_mul_of_pos_right hq_le habs_h_pos
    have hstep2 := mul_lt_mul_of_pos_left hh2 hM
    rw [mul_comm (abs d + 1) (abs (y - x))] at hstep2
    rw [mul_comm (abs d + 1) (ε / (abs d + 1)), div_mul_cancel (ne_of_gt hM)] at hstep2
    exact lt_trans hstep1 (by rwa [mul_comm] at hstep2)

-- Intermediate Value Theorem via bisection
theorem ivt {f : R → R} {a b : R} (hab : a ≤ b) (hcont : ContinuousOn f a b)
    (ha : f a < 0) (hb : 0 < f b) : ∃ c : R, a < c ∧ c < b ∧ f c = 0 := by
  let step : R × R → R × R := fun p =>
    let m := (p.1 + p.2) / 2
    if f m ≤ 0 then (m, p.2) else (p.1, m)
  let seq : Nat → R × R := Nat.rec (a, b) (fun _ p => step p)
  have hinv : ∀ n : Nat,
      a ≤ (seq n).1 ∧ (seq n).1 ≤ (seq n).2 ∧ (seq n).2 ≤ b ∧
      f (seq n).1 ≤ 0 ∧ 0 ≤ f (seq n).2 ∧
      (seq n).2 - (seq n).1 = (b - a) / (2 : R) ^ n := by
    intro n
    induction n with
    | zero =>
      refine ⟨le_refl a, hab, le_refl b, le_of_lt ha, le_of_lt hb, ?_⟩
      change b - a = (b - a) / 1
      rw [div_eq_mul_inv]
      have : inv (1 : R) = 1 := by
        have := mul_inv_cancel (ne_of_gt zero_lt_one); rwa [one_mul] at this
      rw [this, mul_one]
    | succ n ih =>
      rcases ih with ⟨ha1, h12, h2b, hf1, hf2, hlen⟩
      have hxm : (seq n).1 ≤ ((seq n).1 + (seq n).2) / 2 := by
        have h1 : (seq n).1 + (seq n).1 ≤ (seq n).1 + (seq n).2 := add_le_add (le_refl _) h12
        have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt (inv_pos zero_lt_two))
        have hx2 : ((seq n).1 + (seq n).1) * inv 2 = (seq n).1 := by rw [right_distrib]; exact half_add_half _
        rwa [hx2] at h2
      have hmy : ((seq n).1 + (seq n).2) / 2 ≤ (seq n).2 := by
        have h1 : (seq n).1 + (seq n).2 ≤ (seq n).2 + (seq n).2 := add_le_add h12 (le_refl _)
        have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt (inv_pos zero_lt_two))
        have hy2 : ((seq n).2 + (seq n).2) * inv 2 = (seq n).2 := by rw [right_distrib]; exact half_add_half _
        rwa [hy2] at h2
      have h2p_ne : (2 : R) ^ n ≠ 0 := ne_of_gt (pow_pos zero_lt_two n)
      have h2_ne : (2 : R) ≠ 0 := ne_of_gt zero_lt_two
      have hdiv : ((seq n).2 - (seq n).1) / 2 = (b - a) / (2 : R) ^ (n + 1) := by
        rw [hlen, pow_succ, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
            mul_assoc, ← inv_mul_eq_mul_inv _ _ h2p_ne h2_ne]
      have hlen1 : (seq n).2 - ((seq n).1 + (seq n).2) / 2 = (b - a) / (2 : R) ^ (n + 1) :=
        (right_sub_mid _ _).trans hdiv
      have hlen2 : ((seq n).1 + (seq n).2) / 2 - (seq n).1 = (b - a) / (2 : R) ^ (n + 1) :=
        (mid_sub_left _ _).trans hdiv
      change a ≤ (step (seq n)).1 ∧ (step (seq n)).1 ≤ (step (seq n)).2 ∧ (step (seq n)).2 ≤ b ∧
        f (step (seq n)).1 ≤ 0 ∧ 0 ≤ f (step (seq n)).2 ∧
        (step (seq n)).2 - (step (seq n)).1 = (b - a) / (2 : R) ^ (n + 1)
      dsimp only [step]
      split
      · rename_i hfm; exact ⟨le_trans ha1 hxm, hmy, h2b, hfm, hf2, hlen1⟩
      · rename_i hfm
        have hfm_pos : 0 ≤ f (((seq n).1 + (seq n).2) / 2) := le_of_lt (Classical.byContradiction fun h => hfm h)
        exact ⟨ha1, hxm, le_trans hmy h2b, hf1, hfm_pos, hlen2⟩
  have hmono : ∀ n : Nat, (seq n).1 ≤ (seq (n + 1)).1 ∧ (seq (n + 1)).2 ≤ (seq n).2 := by
    intro n
    have h12 := (hinv n).2.1
    have hxm : (seq n).1 ≤ ((seq n).1 + (seq n).2) / 2 := by
      have h1 : (seq n).1 + (seq n).1 ≤ (seq n).1 + (seq n).2 := add_le_add (le_refl _) h12
      have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt (inv_pos zero_lt_two))
      have hx2 : ((seq n).1 + (seq n).1) * inv 2 = (seq n).1 := by rw [right_distrib]; exact half_add_half _
      rwa [hx2] at h2
    have hmy : ((seq n).1 + (seq n).2) / 2 ≤ (seq n).2 := by
      have h1 : (seq n).1 + (seq n).2 ≤ (seq n).2 + (seq n).2 := add_le_add h12 (le_refl _)
      have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt (inv_pos zero_lt_two))
      have hy2 : ((seq n).2 + (seq n).2) * inv 2 = (seq n).2 := by rw [right_distrib]; exact half_add_half _
      rwa [hy2] at h2
    change (seq n).1 ≤ (step (seq n)).1 ∧ (step (seq n)).2 ≤ (seq n).2
    dsimp only [step]
    by_cases hfm : f (((seq n).1 + (seq n).2) / 2) ≤ 0
    · simp only [hfm, ↓reduceIte]; exact ⟨hxm, le_refl _⟩
    · simp only [hfm, ↓reduceIte]; exact ⟨le_refl _, hmy⟩
  have hmono_le : ∀ m n : Nat, m ≤ n → (seq m).1 ≤ (seq n).1 ∧ (seq n).2 ≤ (seq m).2 := by
    intro m n hmn
    induction hmn with
    | refl => exact ⟨le_refl _, le_refl _⟩
    | step _ ih =>
      exact ⟨le_trans ih.1 (hmono _).1, le_trans (hmono _).2 ih.2⟩
  have hcauchy : IsCauchy (fun n => (seq n).1) := by
    intro ε hε
    rcases exists_div_pow_two_lt (a := b - a) hε with ⟨N, hN⟩
    refine ⟨N, fun m n hm hn => ?_⟩
    have hbound : ∀ k, N ≤ k → (seq N).1 ≤ (seq k).1 ∧ (seq k).1 ≤ (seq N).2 := fun k hk =>
      ⟨(hmono_le N k hk).1, le_trans (hinv k).2.1 (hmono_le N k hk).2⟩
    have hm' := hbound m hm
    have hn' := hbound n hn
    have hlenN := (hinv N).2.2.2.2.2
    have habs_le : abs ((seq m).1 - (seq n).1) ≤ (seq N).2 - (seq N).1 := by
      rw [abs_le]
      constructor
      · rw [neg_sub]; exact add_le_add hm'.1 (neg_le_neg hn'.2)
      · exact add_le_add hm'.2 (neg_le_neg hn'.1)
    rw [hlenN] at habs_le
    exact lt_of_le_of_lt habs_le hN
  rcases cauchy_complete hcauchy with ⟨c, hc⟩
  have hca : a ≤ c := tendsTo_ge_of_ge hc (fun n => (hinv n).1)
  have hcb : c ≤ b := tendsTo_le_of_le hc (fun n => le_trans (hinv n).2.1 (hinv n).2.2.1)
  have hc_right : TendsTo (fun n => (seq n).2) c := by
    apply tendsTo_sub_zero hc
    intro ε hε
    have hba_nn : 0 ≤ b - a := by
      rcases le_iff_lt_or_eq.mp hab with h | rfl
      · exact le_of_lt (sub_pos.mpr h)
      · rw [sub_self]; exact le_refl 0
    rcases exists_div_pow_two_lt (a := b - a) hε with ⟨N, hN⟩
    refine ⟨N, fun n hn => ?_⟩
    dsimp only
    rw [sub_zero, (hinv n).2.2.2.2.2, abs_of_nonneg (show 0 ≤ (b - a) / (2 : R) ^ n from
      mul_nonneg hba_nn (le_of_lt (inv_pos (pow_pos zero_lt_two n))))]
    have hle_len : (b - a) / (2 : R) ^ n ≤ (b - a) / (2 : R) ^ N := by
      have hpow_le : (2 : R) ^ N ≤ (2 : R) ^ n := by
        rw [pow_two_ofNat, pow_two_ofNat]
        have hnat : 2 ^ N ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
        rcases Nat.lt_or_eq_of_le hnat with hlt | heq
        · exact le_of_lt (ofNat_lt hlt)
        · rw [heq]; exact le_refl _
      rcases le_iff_lt_or_eq.mp hpow_le with hlt | heq
      · exact mul_le_mul_of_nonneg_left (le_of_lt (inv_lt_inv (pow_pos zero_lt_two N) hlt)) hba_nn
      · rw [heq]; exact le_refl _
    exact lt_of_le_of_lt hle_len hN
  have hfc0 : f c = 0 := by
    rcases lt_trichotomy (f c) 0 with hneg | heq | hpos
    · rcases hcont c hca hcb (-(f c)) (neg_pos.mpr hneg) with ⟨δ, hδ, hD⟩
      rcases hc_right δ hδ with ⟨N, hN⟩
      have h1 := (abs_lt.mp (hD _ (hN N (Nat.le_refl N)))).2
      have h2 := add_lt_add_right h1 (f c)
      rw [sub_add_cancel, neg_add_cancel] at h2
      exact False.elim ((hinv N).2.2.2.2.1 h2)
    · exact heq
    · rcases hcont c hca hcb (f c) hpos with ⟨δ, hδ, hD⟩
      rcases hc δ hδ with ⟨N, hN⟩
      have h1 := (abs_lt.mp (hD _ (hN N (Nat.le_refl N)))).1
      have h2 := add_lt_add_right h1 (f c)
      rw [neg_add_cancel, sub_add_cancel] at h2
      exact False.elim ((hinv N).2.2.2.1 h2)
  refine ⟨c, ?_, ?_, hfc0⟩
  · rcases le_iff_lt_or_eq.mp hca with h | rfl
    · exact h
    · rw [hfc0] at ha; exact False.elim (lt_irrefl 0 ha)
  · rcases le_iff_lt_or_eq.mp hcb with h | rfl
    · exact h
    · rw [hfc0] at hb; exact False.elim (lt_irrefl 0 hb)

-- Bisection Monotonicity: f' > 0 on [a, b] implies f a < f b!
theorem strict_mono_of_pos_deriv {f : R → R} {a b : R} (hab : a < b)
    (hderiv : ∀ x : R, a ≤ x → x ≤ b → ∃ d : R, HasDerivAt f d x ∧ 0 < d) :
    f a < f b := by
  exact Classical.byContradiction fun hnot => by
    have hfb_le : f b ≤ f a := hnot
    let step : R × R → R × R := fun p =>
      let m := (p.1 + p.2) / 2
      if f m ≤ f p.1 then (p.1, m) else (m, p.2)
    let seq : Nat → R × R := Nat.rec (a, b) (fun _ p => step p)
    have hinv : ∀ n : Nat,
        a ≤ (seq n).1 ∧ (seq n).1 < (seq n).2 ∧ (seq n).2 ≤ b ∧
        f (seq n).2 ≤ f (seq n).1 ∧
        (seq n).2 - (seq n).1 = (b - a) / (2 : R) ^ n := by
      intro n
      induction n with
      | zero =>
        refine ⟨le_refl a, hab, le_refl b, hfb_le, ?_⟩
        change b - a = (b - a) / 1
        rw [div_eq_mul_inv]
        have : inv (1 : R) = 1 := by
          have := mul_inv_cancel (ne_of_gt zero_lt_one); rwa [one_mul] at this
        rw [this, mul_one]
      | succ n ih =>
        rcases ih with ⟨ha1, h12, h2b, hf21, hlen⟩
        have hxm : (seq n).1 < ((seq n).1 + (seq n).2) / 2 := by
          have h1 : (seq n).1 + (seq n).1 < (seq n).1 + (seq n).2 := add_lt_add_left h12 _
          have h2 := mul_lt_mul_of_pos_right h1 (inv_pos zero_lt_two)
          have hx2 : ((seq n).1 + (seq n).1) * inv 2 = (seq n).1 := by rw [right_distrib]; exact half_add_half _
          rwa [hx2] at h2
        have hmy : ((seq n).1 + (seq n).2) / 2 < (seq n).2 := by
          have h1 : (seq n).1 + (seq n).2 < (seq n).2 + (seq n).2 := add_lt_add_right h12 _
          have h2 := mul_lt_mul_of_pos_right h1 (inv_pos zero_lt_two)
          have hy2 : ((seq n).2 + (seq n).2) * inv 2 = (seq n).2 := by rw [right_distrib]; exact half_add_half _
          rwa [hy2] at h2
        have h2p_ne : (2 : R) ^ n ≠ 0 := ne_of_gt (pow_pos zero_lt_two n)
        have h2_ne : (2 : R) ≠ 0 := ne_of_gt zero_lt_two
        have hdiv : ((seq n).2 - (seq n).1) / 2 = (b - a) / (2 : R) ^ (n + 1) := by
          rw [hlen, pow_succ, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
              mul_assoc, ← inv_mul_eq_mul_inv _ _ h2p_ne h2_ne]
        have hlen1 : ((seq n).1 + (seq n).2) / 2 - (seq n).1 = (b - a) / (2 : R) ^ (n + 1) :=
          (mid_sub_left _ _).trans hdiv
        have hlen2 : (seq n).2 - ((seq n).1 + (seq n).2) / 2 = (b - a) / (2 : R) ^ (n + 1) :=
          (right_sub_mid _ _).trans hdiv
        change a ≤ (step (seq n)).1 ∧ (step (seq n)).1 < (step (seq n)).2 ∧ (step (seq n)).2 ≤ b ∧
          f (step (seq n)).2 ≤ f (step (seq n)).1 ∧
          (step (seq n)).2 - (step (seq n)).1 = (b - a) / (2 : R) ^ (n + 1)
        dsimp only [step]
        split
        · rename_i hfm; exact ⟨ha1, hxm, le_trans (le_of_lt hmy) h2b, hfm, hlen1⟩
        · rename_i hfm
          have hfx_lt : f (seq n).1 < f (((seq n).1 + (seq n).2) / 2) := Classical.byContradiction fun h => hfm h
          exact ⟨le_trans ha1 (le_of_lt hxm), hmy, h2b, le_trans hf21 (le_of_lt hfx_lt), hlen2⟩
    have hmono : ∀ n : Nat, (seq n).1 ≤ (seq (n + 1)).1 ∧ (seq (n + 1)).2 ≤ (seq n).2 := by
      intro n
      have h12 := (hinv n).2.1
      have hxm : (seq n).1 < ((seq n).1 + (seq n).2) / 2 := by
        have h1 : (seq n).1 + (seq n).1 < (seq n).1 + (seq n).2 := add_lt_add_left h12 _
        have h2 := mul_lt_mul_of_pos_right h1 (inv_pos zero_lt_two)
        have hx2 : ((seq n).1 + (seq n).1) * inv 2 = (seq n).1 := by rw [right_distrib]; exact half_add_half _
        rwa [hx2] at h2
      have hmy : ((seq n).1 + (seq n).2) / 2 < (seq n).2 := by
        have h1 : (seq n).1 + (seq n).2 < (seq n).2 + (seq n).2 := add_lt_add_right h12 _
        have h2 := mul_lt_mul_of_pos_right h1 (inv_pos zero_lt_two)
        have hy2 : ((seq n).2 + (seq n).2) * inv 2 = (seq n).2 := by rw [right_distrib]; exact half_add_half _
        rwa [hy2] at h2
      change (seq n).1 ≤ (step (seq n)).1 ∧ (step (seq n)).2 ≤ (seq n).2
      dsimp only [step]
      by_cases hfm : f (((seq n).1 + (seq n).2) / 2) ≤ f (seq n).1
      · simp only [hfm, ↓reduceIte]; exact ⟨le_refl _, le_of_lt hmy⟩
      · simp only [hfm, ↓reduceIte]; exact ⟨le_of_lt hxm, le_refl _⟩
    have hmono_le : ∀ m n : Nat, m ≤ n → (seq m).1 ≤ (seq n).1 ∧ (seq n).2 ≤ (seq m).2 := by
      intro m n hmn
      induction hmn with
      | refl => exact ⟨le_refl _, le_refl _⟩
      | step _ ih => exact ⟨le_trans ih.1 (hmono _).1, le_trans (hmono _).2 ih.2⟩
    have hcauchy : IsCauchy (fun n => (seq n).1) := by
      intro ε hε
      rcases exists_div_pow_two_lt (a := b - a) hε with ⟨N, hN⟩
      refine ⟨N, fun m n hm hn => ?_⟩
      have hm' : (seq N).1 ≤ (seq m).1 ∧ (seq m).1 ≤ (seq N).2 :=
        ⟨(hmono_le N m hm).1, le_trans (le_of_lt (hinv m).2.1) (hmono_le N m hm).2⟩
      have hn' : (seq N).1 ≤ (seq n).1 ∧ (seq n).1 ≤ (seq N).2 :=
        ⟨(hmono_le N n hn).1, le_trans (le_of_lt (hinv n).2.1) (hmono_le N n hn).2⟩
      have habs_le : abs ((seq m).1 - (seq n).1) ≤ (seq N).2 - (seq N).1 := by
        rw [abs_le]
        constructor
        · rw [neg_sub]; exact add_le_add hm'.1 (neg_le_neg hn'.2)
        · exact add_le_add hm'.2 (neg_le_neg hn'.1)
      rw [(hinv N).2.2.2.2] at habs_le
      exact lt_of_le_of_lt habs_le hN
    rcases cauchy_complete hcauchy with ⟨c, hc⟩
    have hca : a ≤ c := tendsTo_ge_of_ge hc (fun n => (hinv n).1)
    have hcb : c ≤ b := tendsTo_le_of_le hc (fun n => le_trans (le_of_lt (hinv n).2.1) (hinv n).2.2.1)
    have hc_in : ∀ n : Nat, (seq n).1 ≤ c ∧ c ≤ (seq n).2 := fun n => by
      have hc1 : (seq n).1 ≤ c := by
        exact Classical.byContradiction fun hnot => by
          have hlt : c < (seq n).1 := Classical.byContradiction fun hn => hnot hn
          rcases hc ((seq n).1 - c) (sub_pos.mpr hlt) with ⟨N, hN⟩
          let k := Nat.max n N
          have h1 := (abs_lt.mp (hN k (Nat.le_max_right _ _))).2
          have h2 := add_lt_add_right h1 c
          rw [sub_add_cancel, sub_add_cancel] at h2
          exact (hmono_le n k (Nat.le_max_left _ _)).1 h2
      have hc2 : c ≤ (seq n).2 := by
        exact Classical.byContradiction fun hnot => by
          have hlt : (seq n).2 < c := Classical.byContradiction fun hn => hnot hn
          rcases hc (c - (seq n).2) (sub_pos.mpr hlt) with ⟨N, hN⟩
          let k := Nat.max n N
          have h1 := (abs_lt.mp (hN k (Nat.le_max_right _ _))).1
          have h2 := add_lt_add_right h1 c
          rw [neg_sub, sub_add_cancel, sub_add_cancel] at h2
          exact le_trans (le_of_lt (hinv k).2.1) (hmono_le n k (Nat.le_max_left _ _)).2 h2
      exact ⟨hc1, hc2⟩
    rcases hderiv c hca hcb with ⟨d, hd_deriv, hd_pos⟩
    rcases hd_deriv d hd_pos with ⟨δ, hδ, hD⟩
    rcases exists_div_pow_two_lt (a := b - a) hδ with ⟨n, hn⟩
    have hxn_lt_yn := (hinv n).2.1
    have hlen_lt : (seq n).2 - (seq n).1 < δ := by rw [(hinv n).2.2.2.2]; exact hn
    have hcx := (hc_in n).1
    have hcy := (hc_in n).2
    have hsign_gt : ∀ y : R, c < y → y - c < δ → f c < f y := by
      intro y hcy_lt hyd
      have hh_pos : 0 < y - c := sub_pos.mpr hcy_lt
      have h1 := (abs_lt.mp (hD (y - c) (ne_of_gt hh_pos) (by rwa [abs_of_nonneg (le_of_lt hh_pos)]))).1
      have hq_pos : 0 < (f (c + (y - c)) - f c) / (y - c) := by
        have := add_lt_add_right h1 d
        rwa [neg_add_cancel, sub_add_cancel] at this
      rw [add_sub_self] at hq_pos
      have hm := mul_pos hq_pos hh_pos
      rw [div_mul_cancel (ne_of_gt hh_pos)] at hm
      exact sub_pos.mp hm
    have hsign_lt : ∀ x : R, x < c → c - x < δ → f x < f c := by
      intro x hxc_lt hxd
      have hh_neg : x - c < 0 := neg_pos.mp (by rw [neg_sub]; exact sub_pos.mpr hxc_lt)
      have hh_abs : abs (x - c) = c - x := by rw [abs_of_neg hh_neg, neg_sub]
      have h1 := (abs_lt.mp (hD (x - c) (ne_of_lt hh_neg) (hh_abs ▸ hxd))).1
      have hq_pos : 0 < (f (c + (x - c)) - f c) / (x - c) := by
        have := add_lt_add_right h1 d
        rwa [neg_add_cancel, sub_add_cancel] at this
      rw [add_sub_self] at hq_pos
      have hm := mul_pos hq_pos (neg_pos.mpr hh_neg)
      rw [mul_neg, div_mul_cancel (ne_of_lt hh_neg), neg_sub] at hm
      exact sub_pos.mp hm
    have hfa_lt_fb : f (seq n).1 < f (seq n).2 := by
      rcases le_iff_lt_or_eq.mp hcx with h1 | h1
      · rcases le_iff_lt_or_eq.mp hcy with h2 | h2
        · have hd1 : c - (seq n).1 < δ := lt_of_le_of_lt (add_le_add hcy (le_refl _)) hlen_lt
          have hd2 : (seq n).2 - c < δ := lt_of_le_of_lt (add_le_add (le_refl _) (neg_le_neg hcx)) hlen_lt
          exact lt_trans (hsign_lt _ h1 hd1) (hsign_gt _ h2 hd2)
        · rw [← h2]; exact hsign_lt _ h1 (h2 ▸ hlen_lt)
      · rw [h1]; exact hsign_gt _ (h1 ▸ hxn_lt_yn) (h1 ▸ hlen_lt)
    exact (hinv n).2.2.2.1 hfa_lt_fb

-- Derivative rules
theorem hasDerivAt_const (c x : R) : HasDerivAt (fun _ => c) 0 x := by
  intro ε hε; refine ⟨1, zero_lt_one, fun h _ _ => ?_⟩
  rw [sub_self, div_eq_mul_inv, zero_mul, sub_self, abs_of_nonneg (le_refl 0)]; exact hε

theorem hasDerivAt_id (x : R) : HasDerivAt (fun t => t) 1 x := by
  intro ε hε; refine ⟨1, zero_lt_one, fun h hh _ => ?_⟩
  have heq : (x + h - x) / h = 1 := by
    rw [add_comm x h, sub_eq_add_neg, add_assoc, add_neg_cancel, add_zero, div_eq_mul_inv, mul_inv_cancel hh]
  rw [heq, sub_self, abs_of_nonneg (le_refl 0)]; exact hε

theorem hasDerivAt_add {f g : R → R} {df dg x : R}
    (hf : HasDerivAt f df x) (hg : HasDerivAt g dg x) :
    HasDerivAt (fun t => f t + g t) (df + dg) x := by
  intro ε hε
  rcases hf (ε / 2) (half_pos hε) with ⟨δ1, hδ1, hD1⟩
  rcases hg (ε / 2) (half_pos hε) with ⟨δ2, hδ2, hD2⟩
  refine ⟨rmin δ1 δ2, rmin_pos hδ1 hδ2, fun h hh hlt => ?_⟩
  have h1 := hD1 h hh (lt_of_lt_of_le hlt (rmin_le_left _ _))
  have h2 := hD2 h hh (lt_of_lt_of_le hlt (rmin_le_right _ _))
  have hsp : (f (x + h) + g (x + h) - (f x + g x)) / h - (df + dg) =
      ((f (x + h) - f x) / h - df) + ((g (x + h) - g x) / h - dg) := by
    have hnum : f (x + h) + g (x + h) - (f x + g x) = (f (x + h) - f x) + (g (x + h) - g x) := by
      rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add,
          add_assoc (f (x + h)), ← add_assoc (g (x + h)), add_comm (g (x + h)) (-f x),
          add_assoc (-f x), ← add_assoc (f (x + h))]
    rw [hnum, div_eq_mul_inv, right_distrib, sub_eq_add_neg, neg_add,
        add_assoc ((f (x + h) - f x) * inv h), ← add_assoc ((g (x + h) - g x) * inv h),
        add_comm ((g (x + h) - g x) * inv h) (-df), add_assoc (-df), ← add_assoc ((f (x + h) - f x) * inv h)]; rfl
  rw [hsp]
  have hsum : abs ((f (x + h) - f x) / h - df) + abs ((g (x + h) - g x) / h - dg) < ε := by
    rw [← half_add_half ε]; exact lt_trans (add_lt_add_right h1 _) (add_lt_add_left h2 _)
  exact lt_of_le_of_lt (abs_add_le _ _) hsum

theorem hasDerivAt_neg {f : R → R} {df x : R} (hf : HasDerivAt f df x) :
    HasDerivAt (fun t => -(f t)) (-df) x := by
  intro ε hε
  rcases hf ε hε with ⟨δ, hδ, hD⟩
  refine ⟨δ, hδ, fun h hh hlt => ?_⟩
  have heq : (-f (x + h) - -f x) / h - -df = -((f (x + h) - f x) / h - df) := by
    have hnum : -f (x + h) - -f x = -(f (x + h) - f x) := by
      rw [sub_eq_add_neg, sub_eq_add_neg, neg_add]
    rw [hnum, div_eq_mul_inv, neg_mul, sub_eq_add_neg, neg_neg, sub_eq_add_neg ((f (x + h) - f x) / h),
        neg_add, neg_neg]; rfl
  rw [heq, abs_neg]
  exact hD h hh hlt

theorem hasDerivAt_sub {f g : R → R} {df dg x : R}
    (hf : HasDerivAt f df x) (hg : HasDerivAt g dg x) :
    HasDerivAt (fun t => f t - g t) (df - dg) x :=
  hasDerivAt_add hf (hasDerivAt_neg hg)

theorem hasDerivAt_mul {f g : R → R} {df dg x : R}
    (hf : HasDerivAt f df x) (hg : HasDerivAt g dg x) :
    HasDerivAt (fun t => f t * g t) (df * g x + f x * dg) x := by
  intro ε hε
  have hcont_g := hasDerivAt_imp_continuousAt hg
  have hM1 : 0 < abs (g x) + 1 := lt_of_le_of_lt (abs_nonneg _) (by
    have := add_lt_add_left zero_lt_one (abs (g x)); rw [add_zero] at this; exact this)
  have hM2 : 0 < abs (f x) + 1 := lt_of_le_of_lt (abs_nonneg _) (by
    have := add_lt_add_left zero_lt_one (abs (f x)); rw [add_zero] at this; exact this)
  have hM3 : 0 < abs df + 1 := lt_of_le_of_lt (abs_nonneg _) (by
    have := add_lt_add_left zero_lt_one (abs df); rw [add_zero] at this; exact this)
  have hε3 : 0 < ε / 3 := div_pos hε (ofNat_pos (by decide))
  rcases hf (ε / 3 / (abs (g x) + 1)) (div_pos hε3 hM1) with ⟨δ1, hδ1, hD1⟩
  rcases hg (ε / 3 / (abs (f x) + 1)) (div_pos hε3 hM2) with ⟨δ2, hδ2, hD2⟩
  rcases hcont_g (rmin 1 (ε / 3 / (abs df + 1))) (rmin_pos zero_lt_one (div_pos hε3 hM3)) with ⟨δ3, hδ3, hC3⟩
  refine ⟨rmin δ1 (rmin δ2 δ3), rmin_pos hδ1 (rmin_pos hδ2 hδ3), fun h hh hlt => ?_⟩
  have h1 := hD1 h hh (lt_of_lt_of_le hlt (rmin_le_left _ _))
  have h2 := hD2 h hh (lt_of_lt_of_le (lt_of_lt_of_le hlt (rmin_le_right _ _)) (rmin_le_left _ _))
  have h3_arg : abs (x + h - x) < δ3 := by
    rw [add_comm x h, sub_eq_add_neg, add_assoc, add_neg_cancel, add_zero]
    exact lt_of_lt_of_le (lt_of_lt_of_le hlt (rmin_le_right _ _)) (rmin_le_right _ _)
  have h3 := hC3 (x + h) h3_arg
  have h3a : abs (g (x + h) - g x) < 1 := lt_of_lt_of_le h3 (rmin_le_left _ _)
  have h3b : abs (g (x + h) - g x) < ε / 3 / (abs df + 1) := lt_of_lt_of_le h3 (rmin_le_right _ _)
  have hgx_bound : abs (g (x + h)) < abs (g x) + 1 := by
    have hsp : g (x + h) = (g (x + h) - g x) + g x := by
      rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero]
    rw [hsp]
    have hsum := add_lt_add_right h3a (abs (g x))
    rw [add_comm 1] at hsum
    exact lt_of_le_of_lt (abs_add_le _ _) hsum
  have hsp : (f (x + h) * g (x + h) - f x * g x) / h - (df * g x + f x * dg) =
      ((f (x + h) - f x) / h - df) * g (x + h) +
      (df * (g (x + h) - g x) + f x * ((g (x + h) - g x) / h - dg)) := by
    have hnum : f (x + h) * g (x + h) - f x * g x =
        (f (x + h) - f x) * g (x + h) + f x * (g (x + h) - g x) := by
      rw [sub_mul, mul_sub, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
          add_assoc, ← add_assoc (-(f x * g (x + h))), neg_add_cancel, zero_add]
    rw [hnum, div_eq_mul_inv, right_distrib]
    have t1 : (f (x + h) - f x) * g (x + h) * inv h = (f (x + h) - f x) / h * g (x + h) := by
      rw [div_eq_mul_inv, mul_assoc, mul_comm (g (x + h)), ← mul_assoc]
    have t2 : f x * (g (x + h) - g x) * inv h = f x * ((g (x + h) - g x) / h) := by
      rw [div_eq_mul_inv, mul_assoc]
    rw [t1, t2, sub_mul, mul_sub, mul_sub]
    have hc1 : ((f (x + h) - f x) / h * g (x + h) - df * g (x + h)) + (df * g (x + h) - df * g x) =
        (f (x + h) - f x) / h * g (x + h) - df * g x := by
      rw [sub_eq_add_neg ((f (x + h) - f x) / h * g (x + h)), sub_eq_add_neg (df * g (x + h)),
          add_assoc, ← add_assoc (-(df * g (x + h))), neg_add_cancel, zero_add]; rfl
    symm
    rw [← add_assoc, hc1, sub_eq_add_neg ((f (x + h) - f x) / h * g (x + h)),
        sub_eq_add_neg (f x * ((g (x + h) - g x) / h)),
        sub_eq_add_neg ((f (x + h) - f x) / h * g (x + h) + f x * ((g (x + h) - g x) / h)),
        neg_add, add_assoc ((f (x + h) - f x) / h * g (x + h)),
        ← add_assoc (-(df * g x)), add_comm (-(df * g x)) (f x * ((g (x + h) - g x) / h)),
        add_assoc (f x * ((g (x + h) - g x) / h)), ← add_assoc]
  rw [hsp]
  have ht1 : abs (((f (x + h) - f x) / h - df) * g (x + h)) < ε / 3 := by
    rw [abs_mul]
    have hs1 := mul_le_mul_of_nonneg_left (le_of_lt hgx_bound) (abs_nonneg ((f (x + h) - f x) / h - df))
    have hs2 := mul_lt_mul_of_pos_right h1 hM1
    rw [div_mul_cancel (ne_of_gt hM1)] at hs2
    exact lt_of_le_of_lt hs1 hs2
  have ht2 : abs (df * (g (x + h) - g x)) < ε / 3 := by
    rw [abs_mul]
    have hs1 := mul_le_mul_of_nonneg_right (le_of_lt (by
      have := add_lt_add_left zero_lt_one (abs df); rw [add_zero] at this; exact this)) (abs_nonneg (g (x + h) - g x))
    have hs2 := mul_lt_mul_of_pos_left h3b hM3
    rw [mul_comm (abs df + 1) (ε / 3 / (abs df + 1)), div_mul_cancel (ne_of_gt hM3)] at hs2
    exact lt_of_le_of_lt hs1 hs2
  have ht3 : abs (f x * ((g (x + h) - g x) / h - dg)) < ε / 3 := by
    rw [abs_mul]
    have hs1 := mul_le_mul_of_nonneg_right (le_of_lt (by
      have := add_lt_add_left zero_lt_one (abs (f x)); rw [add_zero] at this; exact this)) (abs_nonneg ((g (x + h) - g x) / h - dg))
    have hs2 := mul_lt_mul_of_pos_left h2 hM2
    rw [mul_comm (abs (f x) + 1) (ε / 3 / (abs (f x) + 1)), div_mul_cancel (ne_of_gt hM2)] at hs2
    exact lt_of_le_of_lt hs1 hs2
  have htri : abs (((f (x + h) - f x) / h - df) * g (x + h) +
      (df * (g (x + h) - g x) + f x * ((g (x + h) - g x) / h - dg))) ≤
      abs (((f (x + h) - f x) / h - df) * g (x + h)) +
      (abs (df * (g (x + h) - g x)) + abs (f x * ((g (x + h) - g x) / h - dg))) :=
    le_trans (abs_add_le _ _) (add_le_add (le_refl _) (abs_add_le _ _))
  have h3sum : ε / 3 + (ε / 3 + ε / 3) = ε := by
    have h3ne : (3 : R) ≠ 0 := ne_of_gt (ofNat_pos (by decide))
    have h111 : (1 : R) + (1 + 1) = 3 := by
      change ofNat 1 + (ofNat 1 + ofNat 1) = ofNat 3
      rw [← ofNat_add, ← ofNat_add]
    calc ε / 3 + (ε / 3 + ε / 3) = ε * inv 3 + (ε * inv 3 + ε * inv 3) := rfl
      _ = ε * (inv 3 + (inv 3 + inv 3)) := by rw [left_distrib, left_distrib]
      _ = ε * ((1 + (1 + 1)) * inv 3) := by rw [right_distrib, right_distrib, one_mul]
      _ = ε * (3 * inv 3) := by rw [h111]
      _ = ε * 1 := by rw [mul_inv_cancel h3ne]
      _ = ε := mul_one ε
  have hsum : abs (((f (x + h) - f x) / h - df) * g (x + h)) +
      (abs (df * (g (x + h) - g x)) + abs (f x * ((g (x + h) - g x) / h - dg))) < ε := by
    rw [← h3sum]
    exact lt_trans (add_lt_add_right ht1 _)
      (add_lt_add_left (lt_trans (add_lt_add_right ht2 _) (add_lt_add_left ht3 _)) _)
  exact lt_of_le_of_lt htri hsum

theorem hasDerivAt_inv {f : R → R} {df x : R} (hf : HasDerivAt f df x) (hfx : f x ≠ 0) :
    HasDerivAt (fun t => inv (f t)) (-df / (f x * f x)) x := by
  intro ε hε
  have hcont := hasDerivAt_imp_continuousAt hf
  have hafx : 0 < abs (f x) := by
    rcases lt_trichotomy (f x) 0 with hl | h0 | hg
    · rw [abs_of_neg hl]; exact neg_pos.mpr hl
    · exact False.elim (hfx h0)
    · rw [abs_of_nonneg (le_of_lt hg)]; exact hg
  have hM1 : 0 < abs (f x) * abs (f x) := mul_pos hafx hafx
  have hM2 : 0 < abs df + 1 := lt_of_le_of_lt (abs_nonneg _) (by
    have := add_lt_add_left zero_lt_one (abs df); rw [add_zero] at this; exact this)
  -- Require |f(x+h) - f(x)| < |f(x)|/2 so |f(x+h)| > |f(x)|/2 > 0
  have hδc_eps : 0 < rmin (abs (f x) / 2) ((ε / 2) * (abs (f x) * (abs (f x) * (abs (f x) / 2))) / (abs df + 1)) :=
    rmin_pos (half_pos hafx) (div_pos (mul_pos (half_pos hε) (mul_pos hafx (mul_pos hafx (half_pos hafx)))) hM2)
  rcases hcont _ hδc_eps with ⟨δ1, hδ1, hC1⟩
  rcases hf ((ε / 2) * (abs (f x) * (abs (f x) / 2))) (mul_pos (half_pos hε) (mul_pos hafx (half_pos hafx))) with ⟨δ2, hδ2, hD2⟩
  refine ⟨rmin δ1 δ2, rmin_pos hδ1 hδ2, fun h hh hlt => ?_⟩
  have h1_arg : abs (x + h - x) < δ1 := by
    rw [add_comm x h, sub_eq_add_neg, add_assoc, add_neg_cancel, add_zero]
    exact lt_of_lt_of_le hlt (rmin_le_left _ _)
  have hc1 := hC1 (x + h) h1_arg
  have hc1a : abs (f (x + h) - f x) < abs (f x) / 2 := lt_of_lt_of_le hc1 (rmin_le_left _ _)
  have hc1b := lt_of_lt_of_le hc1 (rmin_le_right _ _)
  have hfxh_gt : abs (f x) / 2 < abs (f (x + h)) := by
    have hsp : f x = (f x - f (x + h)) + f (x + h) := (sub_add_cancel _ _).symm
    have htri := abs_add_le (f x - f (x + h)) (f (x + h))
    rw [← hsp, abs_sub_comm] at htri
    have hlt1 := lt_of_le_of_lt htri (add_lt_add_right hc1a (abs (f (x + h))))
    have h2 : abs (f x) / 2 + abs (f x) / 2 < abs (f x) / 2 + abs (f (x + h)) := by
      rwa [half_add_half]
    have h3 := add_lt_add_left h2 (-(abs (f x) / 2))
    rw [← add_assoc, neg_add_cancel, zero_add, ← add_assoc, neg_add_cancel, zero_add] at h3
    exact h3
  have hfxh_pos : 0 < abs (f (x + h)) := lt_trans (half_pos hafx) hfxh_gt
  have hfxh_ne : f (x + h) ≠ 0 := by
    intro h0; rw [h0, abs_of_nonneg (le_refl 0)] at hfxh_pos; exact lt_irrefl 0 hfxh_pos
  have hd2 := hD2 h hh (lt_of_lt_of_le hlt (rmin_le_right _ _))
  have hinv_diff : inv (f (x + h)) - inv (f x) = -(f (x + h) - f x) * inv (f (x + h) * f x) := by
    rw [inv_mul_eq_mul_inv _ _ hfxh_ne hfx, neg_sub, sub_mul]
    have t1 : f x * (inv (f (x + h)) * inv (f x)) = inv (f (x + h)) := by
      rw [mul_comm (inv (f (x + h))), ← mul_assoc, mul_inv_cancel hfx, one_mul]
    have t2 : f (x + h) * (inv (f (x + h)) * inv (f x)) = inv (f x) := by
      rw [← mul_assoc, mul_inv_cancel hfxh_ne, one_mul]
    rw [t1, t2]
  have hsp : (inv (f (x + h)) - inv (f x)) / h - (-df / (f x * f x)) =
      -(((f (x + h) - f x) / h - df) / (f (x + h) * f x)) +
      (df * (f (x + h) - f x)) / (f (x + h) * (f x * f x)) := by
    rw [hinv_diff]
    have hfx2_ne : f x * f x ≠ 0 := by
      intro h0
      have := congrArg (inv (f x) * ·) h0
      rw [← mul_assoc, inv_mul_cancel hfx, one_mul, mul_zero] at this; exact hfx this
    have hL : (-(f (x + h) - f x) * inv (f (x + h) * f x)) / h =
        -((f (x + h) - f x) / h) * inv (f (x + h) * f x) := by
      rw [div_eq_mul_inv, div_eq_mul_inv, neg_mul, neg_mul, mul_assoc, mul_comm (inv (f (x + h) * f x)), ← mul_assoc, neg_mul]
    rw [hL]
    have hR1 : -(((f (x + h) - f x) / h - df) / (f (x + h) * f x)) =
        -((f (x + h) - f x) / h) * inv (f (x + h) * f x) + df * inv (f (x + h) * f x) := by
      rw [div_eq_mul_inv, sub_mul, sub_eq_add_neg, neg_add, neg_neg, neg_mul]
    have hR2 : (df * (f (x + h) - f x)) / (f (x + h) * (f x * f x)) =
        df * inv (f x * f x) - df * inv (f (x + h) * f x) := by
      rw [div_eq_mul_inv, inv_mul_eq_mul_inv _ _ hfxh_ne hfx2_ne,
          inv_mul_eq_mul_inv _ _ hfxh_ne hfx, mul_sub, sub_mul]
      have s1 : df * f (x + h) * (inv (f (x + h)) * inv (f x * f x)) = df * inv (f x * f x) := by
        rw [mul_assoc df, ← mul_assoc (f (x + h)), mul_inv_cancel hfxh_ne, one_mul]
      have s2 : df * f x * (inv (f (x + h)) * inv (f x * f x)) = df * (inv (f (x + h)) * inv (f x)) := by
        rw [inv_mul_eq_mul_inv _ _ hfx hfx, mul_assoc df,
            ← mul_assoc (f x), mul_comm (f x) (inv (f (x + h))),
            mul_assoc (inv (f (x + h))), ← mul_assoc (f x), mul_inv_cancel hfx, one_mul]
      rw [s1, s2]
    rw [hR1, hR2, sub_eq_add_neg (-((f (x + h) - f x) / h) * inv (f (x + h) * f x)),
        sub_eq_add_neg (df * inv (f x * f x)), div_eq_mul_inv (-df), neg_mul df, neg_neg,
        add_assoc (-((f (x + h) - f x) / h) * inv (f (x + h) * f x)),
        add_comm (df * inv (f x * f x)), ← add_assoc (df * inv (f (x + h) * f x)),
        add_neg_cancel, zero_add]
  rw [hsp]
  have hfxhfx_ne : f (x + h) * f x ≠ 0 := by
    intro h0
    have := congrArg (inv (f (x + h)) * ·) h0
    rw [← mul_assoc, inv_mul_cancel hfxh_ne, one_mul, mul_zero] at this; exact hfx this
  have hfxhfx2_ne : f (x + h) * (f x * f x) ≠ 0 := by
    intro h0
    have := congrArg (inv (f (x + h)) * ·) h0
    rw [← mul_assoc, inv_mul_cancel hfxh_ne, one_mul, mul_zero] at this
    have h1 := congrArg (inv (f x) * ·) this
    rw [← mul_assoc, inv_mul_cancel hfx, one_mul, mul_zero] at h1; exact hfx h1
  have ht1 : abs (-(((f (x + h) - f x) / h - df) / (f (x + h) * f x))) < ε / 2 := by
    rw [abs_neg, abs_div hfxhfx_ne, abs_mul]
    have hden_gt : abs (f x) * (abs (f x) / 2) < abs (f (x + h)) * abs (f x) := by
      rw [mul_comm (abs (f (x + h)))]; exact mul_lt_mul_of_pos_left hfxh_gt hafx
    have hden_pos : 0 < abs (f (x + h)) * abs (f x) := mul_pos hfxh_pos hafx
    have hnum_lt : abs ((f (x + h) - f x) / h - df) < (ε / 2) * (abs (f (x + h)) * abs (f x)) :=
      lt_trans hd2 (mul_lt_mul_of_pos_left hden_gt (half_pos hε))
    have hfin := mul_lt_mul_of_pos_right hnum_lt (inv_pos hden_pos)
    rw [mul_assoc, mul_inv_cancel (ne_of_gt hden_pos), mul_one] at hfin
    exact hfin
  have ht2 : abs ((df * (f (x + h) - f x)) / (f (x + h) * (f x * f x))) < ε / 2 := by
    rw [abs_div hfxhfx2_ne, abs_mul, abs_mul, abs_mul]
    have hden_gt : abs (f x) * (abs (f x) * (abs (f x) / 2)) < abs (f (x + h)) * (abs (f x) * abs (f x)) := by
      rw [mul_comm (abs (f (x + h))), mul_assoc]
      exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hfxh_gt hafx) hafx
    have hden_pos : 0 < abs (f (x + h)) * (abs (f x) * abs (f x)) := mul_pos hfxh_pos hM1
    have hnum_lt1 : abs df * abs (f (x + h) - f x) ≤ (abs df + 1) * abs (f (x + h) - f x) :=
      mul_le_mul_of_nonneg_right (le_of_lt (by
        have := add_lt_add_left zero_lt_one (abs df); rw [add_zero] at this; exact this)) (abs_nonneg _)
    have hnum_lt2 : (abs df + 1) * abs (f (x + h) - f x) < (ε / 2) * (abs (f x) * (abs (f x) * (abs (f x) / 2))) := by
      have := mul_lt_mul_of_pos_left hc1b hM2
      rwa [mul_comm (abs df + 1) ((ε / 2) * (abs (f x) * (abs (f x) * (abs (f x) / 2))) / (abs df + 1)),
           div_mul_cancel (ne_of_gt hM2)] at this
    have hnum_lt3 := lt_trans (lt_of_le_of_lt hnum_lt1 hnum_lt2) (mul_lt_mul_of_pos_left hden_gt (half_pos hε))
    have hfin := mul_lt_mul_of_pos_right hnum_lt3 (inv_pos hden_pos)
    rw [mul_assoc (ε / 2), mul_inv_cancel (ne_of_gt hden_pos), mul_one] at hfin
    exact hfin
  have hsum : abs (-(((f (x + h) - f x) / h - df) / (f (x + h) * f x))) +
      abs ((df * (f (x + h) - f x)) / (f (x + h) * (f x * f x))) < ε := by
    rw [← half_add_half ε]; exact lt_trans (add_lt_add_right ht1 _) (add_lt_add_left ht2 _)
  exact lt_of_le_of_lt (abs_add_le _ _) hsum

theorem hasDerivAt_comp {f g : R → R} {df dg x : R}
    (hf : HasDerivAt f df (g x)) (hg : HasDerivAt g dg x) :
    HasDerivAt (fun t => f (g t)) (df * dg) x := by
  intro ε hε
  have hcont_g := hasDerivAt_imp_continuousAt hg
  have hM_dg : 0 < abs dg + 1 := lt_of_le_of_lt (abs_nonneg _) (by
    have := add_lt_add_left zero_lt_one (abs dg); rw [add_zero] at this; exact this)
  have hM_df : 0 < abs df + 1 := lt_of_le_of_lt (abs_nonneg _) (by
    have := add_lt_add_left zero_lt_one (abs df); rw [add_zero] at this; exact this)
  let η := (ε / 2) / (abs dg + 1)
  have hη : 0 < η := div_pos (half_pos hε) hM_dg
  rcases hf η hη with ⟨δf, hδf, hDf⟩
  rcases hcont_g δf hδf with ⟨δ1, hδ1, hCg⟩
  rcases hg (rmin 1 ((ε / 2) / (abs df + 1))) (rmin_pos zero_lt_one (div_pos (half_pos hε) hM_df)) with ⟨δ2, hδ2, hDg⟩
  refine ⟨rmin δ1 δ2, rmin_pos hδ1 hδ2, fun h hh hlt => ?_⟩
  have h1_arg : abs (x + h - x) < δ1 := by
    rw [add_comm x h, sub_eq_add_neg, add_assoc, add_neg_cancel, add_zero]
    exact lt_of_lt_of_le hlt (rmin_le_left _ _)
  have hk_lt : abs (g (x + h) - g x) < δf := hCg (x + h) h1_arg
  have hdg_lt := hDg h hh (lt_of_lt_of_le hlt (rmin_le_right _ _))
  have hdg_a : abs ((g (x + h) - g x) / h - dg) < 1 := lt_of_lt_of_le hdg_lt (rmin_le_left _ _)
  have hdg_b : abs ((g (x + h) - g x) / h - dg) < (ε / 2) / (abs df + 1) := lt_of_lt_of_le hdg_lt (rmin_le_right _ _)
  have hgxk : g x + (g (x + h) - g x) = g (x + h) := add_sub_self _ _
  by_cases hk0 : g (x + h) - g x = 0
  · have hgx_eq : g (x + h) = g x := by rw [← hgxk, hk0, add_zero]
    dsimp only
    rw [hgx_eq, sub_self, div_eq_mul_inv, zero_mul, zero_sub, abs_neg]
    have hd_zero : abs (0 - dg) < (ε / 2) / (abs df + 1) := by
      rwa [hgx_eq, sub_self, div_eq_mul_inv, zero_mul] at hdg_b
    rw [zero_sub, abs_neg] at hd_zero
    rw [abs_mul]
    have hs1 := mul_le_mul_of_nonneg_right (le_of_lt (by
      have := add_lt_add_left zero_lt_one (abs df); rw [add_zero] at this; exact this)) (abs_nonneg dg)
    have hs2 := mul_lt_mul_of_pos_left hd_zero hM_df
    rw [mul_comm (abs df + 1) ((ε / 2) / (abs df + 1)), div_mul_cancel (ne_of_gt hM_df)] at hs2
    have hhalf_lt : ε / 2 < ε := by
      have := add_lt_add_left (half_pos hε) (ε / 2); rwa [add_zero, half_add_half] at this
    exact lt_trans (lt_of_le_of_lt hs1 hs2) hhalf_lt
  · have hdf_k := hDf (g (x + h) - g x) hk0 hk_lt
    rw [hgxk] at hdf_k
    have hq_bound : abs ((g (x + h) - g x) / h) < abs dg + 1 := by
      have hsp : (g (x + h) - g x) / h = ((g (x + h) - g x) / h - dg) + dg := (sub_add_cancel _ _).symm
      rw [hsp]
      have hsum := add_lt_add_right hdg_a (abs dg)
      rw [add_comm 1] at hsum
      exact lt_of_le_of_lt (abs_add_le _ _) hsum
    have hsp : (f (g (x + h)) - f (g x)) / h - df * dg =
        ((f (g (x + h)) - f (g x)) / (g (x + h) - g x) - df) * ((g (x + h) - g x) / h) +
        df * ((g (x + h) - g x) / h - dg) := by
      rw [sub_mul, mul_sub]
      have hprod : (f (g (x + h)) - f (g x)) / (g (x + h) - g x) * ((g (x + h) - g x) / h) =
          (f (g (x + h)) - f (g x)) / h := by
        rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_assoc, ← mul_assoc (inv (g (x + h) - g x)),
            inv_mul_cancel hk0, one_mul]
      rw [hprod, sub_eq_add_neg ((f (g (x + h)) - f (g x)) / h),
          sub_eq_add_neg ((f (g (x + h)) - f (g x)) / h),
          sub_eq_add_neg (df * ((g (x + h) - g x) / h)),
          add_assoc, ← add_assoc (-(df * ((g (x + h) - g x) / h))), neg_add_cancel, zero_add]
    rw [hsp]
    have ht1 : abs (((f (g (x + h)) - f (g x)) / (g (x + h) - g x) - df) * ((g (x + h) - g x) / h)) < ε / 2 := by
      rw [abs_mul]
      have hs1 := mul_le_mul_of_nonneg_left (le_of_lt hq_bound) (abs_nonneg ((f (g (x + h)) - f (g x)) / (g (x + h) - g x) - df))
      have hs2 := mul_lt_mul_of_pos_right hdf_k hM_dg
      rw [div_mul_cancel (ne_of_gt hM_dg)] at hs2
      exact lt_of_le_of_lt hs1 hs2
    have ht2 : abs (df * ((g (x + h) - g x) / h - dg)) < ε / 2 := by
      rw [abs_mul]
      have hs1 := mul_le_mul_of_nonneg_right (le_of_lt (by
        have := add_lt_add_left zero_lt_one (abs df); rw [add_zero] at this; exact this)) (abs_nonneg ((g (x + h) - g x) / h - dg))
      have hs2 := mul_lt_mul_of_pos_left hdg_b hM_df
      rw [mul_comm (abs df + 1) ((ε / 2) / (abs df + 1)), div_mul_cancel (ne_of_gt hM_df)] at hs2
      exact lt_of_le_of_lt hs1 hs2
    have hsum : abs (((f (g (x + h)) - f (g x)) / (g (x + h) - g x) - df) * ((g (x + h) - g x) / h)) +
        abs (df * ((g (x + h) - g x) / h - dg)) < ε := by
      rw [← half_add_half ε]; exact lt_trans (add_lt_add_right ht1 _) (add_lt_add_left ht2 _)
    exact lt_of_le_of_lt (abs_add_le _ _) hsum

theorem strict_anti_of_neg_deriv {f : R → R} {a b : R} (hab : a < b)
    (hderiv : ∀ x : R, a ≤ x → x ≤ b → ∃ d : R, HasDerivAt f d x ∧ d < 0) :
    f b < f a := by
  have h1 : (fun t => -(f t)) a < (fun t => -(f t)) b :=
    strict_mono_of_pos_deriv (f := fun t => -(f t)) hab fun x hax hxb => by
      rcases hderiv x hax hxb with ⟨d, hd, hdneg⟩
      exact ⟨-d, hasDerivAt_neg hd, neg_pos.mpr hdneg⟩
  have h2 := neg_lt_neg h1
  rwa [neg_neg, neg_neg] at h2

-- ============================================================================
-- SECTION 4: SQUARE ROOT (R.sqrt)
-- ============================================================================

theorem exists_sqrt {x : R} (hx : 0 ≤ x) : ∃ y : R, 0 ≤ y ∧ y * y = x := by
  rcases le_iff_lt_or_eq.mp hx with hxpos | rfl
  · let b := x + 1
    have h0b : (0 : R) ≤ b := le_of_lt (lt_trans hxpos (by
      have := add_lt_add_left zero_lt_one x; rw [add_zero] at this; exact this))
    have hcont : ContinuousOn (fun t => t * t - x) 0 b := fun t _ _ =>
      hasDerivAt_imp_continuousAt (hasDerivAt_sub (hasDerivAt_mul (hasDerivAt_id t) (hasDerivAt_id t)) (hasDerivAt_const x t))
    have ha : (0 : R) * 0 - x < 0 := by rw [zero_mul, zero_sub]; exact neg_lt_neg hxpos |> fun h => by rwa [neg_zero] at h
    have hb : 0 < b * b - x := by
      have h1 : b * b = x * x + (x + x) + 1 := by
        calc (x + 1) * (x + 1) = (x + 1) * x + (x + 1) * 1 := left_distrib _ _ _
          _ = (x * x + 1 * x) + (x + 1) := by rw [right_distrib, mul_one]
          _ = x * x + (x + x) + 1 := by rw [one_mul, add_assoc (x * x), ← add_assoc x x 1, ← add_assoc]
      rw [h1]
      have h2 : x * x + (x + x) + 1 - x = x * x + x + 1 := by
        rw [sub_eq_add_neg, add_assoc (x * x + (x + x)), add_comm 1 (-x), ← add_assoc,
            add_assoc (x * x), add_assoc x x (-x), add_neg_cancel, add_zero]
      rw [h2]
      have hx2 : 0 < x * x + x := lt_trans hxpos (by
        have := add_lt_add_right (mul_pos hxpos hxpos) x; rwa [zero_add] at this)
      exact lt_trans hx2 (by have := add_lt_add_left zero_lt_one (x * x + x); rwa [add_zero] at this)
    rcases ivt h0b hcont ha hb with ⟨y, hy0, _, hy_eq⟩
    refine ⟨y, le_of_lt hy0, ?_⟩
    have := congrArg (· + x) hy_eq
    rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero, zero_add] at this
    exact this
  · exact ⟨0, le_refl 0, zero_mul 0⟩

noncomputable def sqrt (x : R) : R :=
  if h : 0 ≤ x then Classical.choose (exists_sqrt h) else 0

theorem sqrt_nonneg (x : R) : 0 ≤ sqrt x := by
  unfold sqrt; split
  · rename_i h; exact (Classical.choose_spec (exists_sqrt h)).1
  · exact le_refl 0

theorem sqrt_sq {x : R} (hx : 0 ≤ x) : sqrt x * sqrt x = x := by
  unfold sqrt; simp only [hx, ↓reduceDIte]
  exact (Classical.choose_spec (exists_sqrt hx)).2

theorem sqrt_pos {x : R} (hx : 0 < x) : 0 < sqrt x := by
  rcases le_iff_lt_or_eq.mp (sqrt_nonneg x) with h | heq
  · exact h
  · have hsq := sqrt_sq (le_of_lt hx)
    rw [← heq, zero_mul] at hsq
    exact False.elim (lt_irrefl 0 (hsq ▸ hx))

theorem sqrt_unique {x y : R} (hy : 0 ≤ y) (hsq : y * y = x) : sqrt x = y := by
  have hx : 0 ≤ x := hsq ▸ mul_nonneg hy hy
  have h1 : (sqrt x - y) * (sqrt x + y) = 0 := by
    rw [diff_sq, sqrt_sq hx, hsq, sub_self]
  rcases lt_trichotomy (sqrt x) y with hlt | heq | hgt
  · have hpos : 0 < sqrt x + y := by
      rcases le_iff_lt_or_eq.mp hy with hypos | rfl
      · have htmp := add_lt_add_left hypos (sqrt x)
        rw [add_zero] at htmp
        exact lt_of_le_of_lt (sqrt_nonneg x) htmp
      · exact False.elim ((sqrt_nonneg x) hlt)
    have hneg : sqrt x - y < 0 := neg_pos.mp (by
      have : -(sqrt x - y) = y - sqrt x := by rw [sub_eq_add_neg, neg_add, neg_neg, add_comm]; rfl
      rw [this]; exact sub_pos.mpr hlt)
    have hp := mul_pos (neg_pos.mpr hneg) hpos
    rw [neg_mul, h1, neg_zero] at hp; exact False.elim (lt_irrefl 0 hp)
  · exact heq
  · have hpos : 0 < sqrt x + y := by
      have hsp : 0 < sqrt x := lt_of_le_of_lt hy hgt
      have := add_le_add (le_refl (sqrt x)) hy
      rw [add_zero] at this; exact lt_of_lt_of_le hsp this
    have hp := mul_pos (sub_pos.mpr hgt) hpos
    rw [h1] at hp; exact False.elim (lt_irrefl 0 hp)

theorem sqrt_mul {x y : R} (hx : 0 ≤ x) (hy : 0 ≤ y) : sqrt (x * y) = sqrt x * sqrt y := by
  apply sqrt_unique (mul_nonneg (sqrt_nonneg x) (sqrt_nonneg y))
  calc (sqrt x * sqrt y) * (sqrt x * sqrt y) = (sqrt x * sqrt x) * (sqrt y * sqrt y) := by
        rw [mul_assoc (sqrt x), ← mul_assoc (sqrt y), mul_comm (sqrt y) (sqrt x),
            mul_assoc (sqrt x), ← mul_assoc (sqrt x)]
    _ = x * y := by rw [sqrt_sq hx, sqrt_sq hy]

theorem sqrt_div {x y : R} (hx : 0 ≤ x) (hy : 0 < y) : sqrt (x / y) = sqrt x / sqrt y := by
  apply sqrt_unique (mul_nonneg (sqrt_nonneg x) (le_of_lt (inv_pos (sqrt_pos hy))))
  rw [div_eq_mul_inv]
  calc (sqrt x * inv (sqrt y)) * (sqrt x * inv (sqrt y))
      = (sqrt x * sqrt x) * (inv (sqrt y) * inv (sqrt y)) := by
        rw [mul_assoc (sqrt x), ← mul_assoc (inv (sqrt y)), mul_comm (inv (sqrt y)) (sqrt x),
            mul_assoc (sqrt x), ← mul_assoc (sqrt x)]
    _ = x * inv (sqrt y * sqrt y) := by
        rw [sqrt_sq hx, ← inv_mul_eq_mul_inv _ _ (ne_of_gt (sqrt_pos hy)) (ne_of_gt (sqrt_pos hy))]
    _ = x * inv y := by rw [sqrt_sq (le_of_lt hy)]

theorem sqrt_strictMono {x y : R} (hx : 0 ≤ x) (hxy : x < y) : sqrt x < sqrt y := by
  have hy : 0 ≤ y := le_of_lt (lt_of_le_of_lt hx hxy)
  exact Classical.byContradiction fun hnot => by
    have hle : sqrt y ≤ sqrt x := hnot
    have hsq : sqrt y * sqrt y ≤ sqrt x * sqrt x :=
      le_trans (mul_le_mul_of_nonneg_left hle (sqrt_nonneg y))
        (mul_le_mul_of_nonneg_right hle (sqrt_nonneg x))
    rw [sqrt_sq hy, sqrt_sq hx] at hsq
    exact hsq hxy

theorem hasDerivAt_sqrt {x : R} (hx : 0 < x) :
    HasDerivAt sqrt (1 / (2 * sqrt x)) x := by
  have hsx : 0 < sqrt x := sqrt_pos hx
  have h2sx : 0 < 2 * sqrt x := mul_pos zero_lt_two hsx
  intro ε hε
  -- For |h| < min(x/2, ε * (sqrt x) * (2 * sqrt x)^2):
  -- (sqrt(x+h) - sqrt x)/h = 1/(sqrt(x+h) + sqrt x)
  -- |(sqrt(x+h)-sqrt x)/h - 1/(2*sqrt x)| = |sqrt x - sqrt(x+h)| / ((sqrt(x+h) + sqrt x) * 2 * sqrt x)
  -- = |h| / ((sqrt(x+h) + sqrt x)^2 * 2 * sqrt x) ≤ |h| / (2 * (sqrt x)^3)
  let δ := rmin (x / 2) (ε * (2 * sqrt x * (sqrt x * sqrt x)))
  have hδ : 0 < δ := rmin_pos (half_pos hx) (mul_pos hε (mul_pos h2sx (mul_pos hsx hsx)))
  refine ⟨δ, hδ, fun h hh hlt => ?_⟩
  have h1 : abs h < x / 2 := lt_of_lt_of_le hlt (rmin_le_left _ _)
  have h2 : abs h < ε * (2 * sqrt x * (sqrt x * sqrt x)) := lt_of_lt_of_le hlt (rmin_le_right _ _)
  have hxh_pos : 0 < x + h := by
    have hl := (abs_lt.mp h1).1
    have hstep := add_lt_add_left hl x
    have : x + -(x / 2) = x / 2 := by
      calc x + -(x / 2) = (x / 2 + x / 2) + -(x / 2) := by rw [half_add_half]
        _ = x / 2 + (x / 2 + -(x / 2)) := add_assoc _ _ _
        _ = x / 2 + 0 := by rw [add_neg_cancel]
        _ = x / 2 := add_zero _
    rw [this] at hstep
    exact lt_trans (half_pos hx) hstep
  have hsxh_pos : 0 < sqrt (x + h) := sqrt_pos hxh_pos
  have hsum_pos : 0 < sqrt (x + h) + sqrt x := lt_trans hsx (by
    have := add_lt_add_right hsxh_pos (sqrt x); rwa [zero_add] at this)
  have hrat : (sqrt (x + h) - sqrt x) * (sqrt (x + h) + sqrt x) = h := by
    rw [diff_sq, sqrt_sq (le_of_lt hxh_pos), sqrt_sq (le_of_lt hx), add_sub_cancel_left]
  have hquot : (sqrt (x + h) - sqrt x) / h = 1 / (sqrt (x + h) + sqrt x) := by
    have h1 := congrArg (· * (inv h * inv (sqrt (x + h) + sqrt x))) hrat
    have hl : (sqrt (x + h) - sqrt x) * (sqrt (x + h) + sqrt x) * (inv h * inv (sqrt (x + h) + sqrt x)) =
        (sqrt (x + h) - sqrt x) / h := by
      rw [mul_comm (inv h), ← mul_assoc, mul_assoc (sqrt (x + h) - sqrt x),
          mul_inv_cancel (ne_of_gt hsum_pos), mul_one]; rfl
    have hr : h * (inv h * inv (sqrt (x + h) + sqrt x)) = 1 / (sqrt (x + h) + sqrt x) := by
      rw [← mul_assoc, mul_inv_cancel hh, one_mul, div_eq_mul_inv, one_mul]
    rw [hl, hr] at h1; exact h1
  rw [hquot]
  have hdiff : 1 / (sqrt (x + h) + sqrt x) - 1 / (2 * sqrt x) =
      -h / ((sqrt (x + h) + sqrt x) * ((sqrt (x + h) + sqrt x) * (2 * sqrt x))) := by
    have h2sx_eq : 2 * sqrt x = sqrt x + sqrt x := by
      have h11 : (2 : R) = 1 + 1 := by
        change ofNat 2 = ofNat 1 + ofNat 1; rw [← ofNat_add]
      rw [h11, right_distrib, one_mul]
    have hnum_eq : 2 * sqrt x - (sqrt (x + h) + sqrt x) = -(sqrt (x + h) - sqrt x) := by
      rw [h2sx_eq, sub_eq_add_neg, neg_add, add_assoc (sqrt x),
          ← add_assoc (sqrt x) (-sqrt (x + h)), add_comm (sqrt x) (-sqrt (x + h)),
          add_assoc (-sqrt (x + h)), add_neg_cancel, add_zero, add_comm, sub_eq_add_neg, neg_add, neg_neg, add_comm]
    have hd1 : 1 / (sqrt (x + h) + sqrt x) - 1 / (2 * sqrt x) =
        -(sqrt (x + h) - sqrt x) / ((sqrt (x + h) + sqrt x) * (2 * sqrt x)) := by
      rw [← hnum_eq, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, one_mul, one_mul,
          inv_mul_eq_mul_inv _ _ (ne_of_gt hsum_pos) (ne_of_gt h2sx), sub_mul]
      have s1 : (2 * sqrt x) * (inv (sqrt (x + h) + sqrt x) * inv (2 * sqrt x)) = inv (sqrt (x + h) + sqrt x) := by
        rw [mul_comm (inv (sqrt (x + h) + sqrt x)), ← mul_assoc, mul_inv_cancel (ne_of_gt h2sx), one_mul]
      have s2 : (sqrt (x + h) + sqrt x) * (inv (sqrt (x + h) + sqrt x) * inv (2 * sqrt x)) = inv (2 * sqrt x) := by
        rw [← mul_assoc, mul_inv_cancel (ne_of_gt hsum_pos), one_mul]
      rw [s1, s2]
    rw [hd1]
    have hne_den : (sqrt (x + h) + sqrt x) * (2 * sqrt x) ≠ 0 :=
      ne_of_gt (mul_pos hsum_pos h2sx)
    rw [div_eq_mul_inv, div_eq_mul_inv, inv_mul_eq_mul_inv _ _ (ne_of_gt hsum_pos) hne_den]
    have hstep : -h * (inv (sqrt (x + h) + sqrt x) * inv ((sqrt (x + h) + sqrt x) * (2 * sqrt x))) =
        -(sqrt (x + h) - sqrt x) * inv ((sqrt (x + h) + sqrt x) * (2 * sqrt x)) := by
      calc -h * (inv (sqrt (x + h) + sqrt x) * inv ((sqrt (x + h) + sqrt x) * (2 * sqrt x)))
          = -((sqrt (x + h) - sqrt x) * (sqrt (x + h) + sqrt x)) *
            (inv (sqrt (x + h) + sqrt x) * inv ((sqrt (x + h) + sqrt x) * (2 * sqrt x))) := by rw [hrat]
        _ = -((sqrt (x + h) - sqrt x) * ((sqrt (x + h) + sqrt x) * inv (sqrt (x + h) + sqrt x)) *
            inv ((sqrt (x + h) + sqrt x) * (2 * sqrt x))) := by
            rw [neg_mul, mul_assoc (sqrt (x + h) - sqrt x), ← mul_assoc ((sqrt (x + h) + sqrt x)),
                mul_assoc (sqrt (x + h) - sqrt x)]
        _ = -(sqrt (x + h) - sqrt x) * inv ((sqrt (x + h) + sqrt x) * (2 * sqrt x)) := by
            rw [mul_inv_cancel (ne_of_gt hsum_pos), mul_one, neg_mul]
    exact hstep.symm
  rw [hdiff]
  have hden_pos : 0 < (sqrt (x + h) + sqrt x) * ((sqrt (x + h) + sqrt x) * (2 * sqrt x)) :=
    mul_pos hsum_pos (mul_pos hsum_pos h2sx)
  rw [abs_div (ne_of_gt hden_pos), abs_neg, abs_of_nonneg (le_of_lt hden_pos)]
  have hsum_gt : sqrt x < sqrt (x + h) + sqrt x := by
    have := add_lt_add_right hsxh_pos (sqrt x); rwa [zero_add] at this
  have hden_gt : 2 * sqrt x * (sqrt x * sqrt x) <
      (sqrt (x + h) + sqrt x) * ((sqrt (x + h) + sqrt x) * (2 * sqrt x)) := by
    have hsq_lt : sqrt x * sqrt x < (sqrt (x + h) + sqrt x) * (sqrt (x + h) + sqrt x) :=
      lt_trans (mul_lt_mul_of_pos_left hsum_gt hsx) (mul_lt_mul_of_pos_right hsum_gt hsum_pos)
    have hmul := mul_lt_mul_of_pos_right hsq_lt h2sx
    rw [mul_comm (sqrt x * sqrt x) (2 * sqrt x), mul_assoc (sqrt (x + h) + sqrt x)] at hmul
    exact hmul
  have hnum_lt := lt_trans h2 (mul_lt_mul_of_pos_left hden_gt hε)
  have hfin := mul_lt_mul_of_pos_right hnum_lt (inv_pos hden_pos)
  rw [mul_assoc, mul_inv_cancel (ne_of_gt hden_pos), mul_one] at hfin
  exact hfin

-- ============================================================================
-- SECTION 5: EXPONENTIAL (R.exp) AND HYPERBOLIC TANGENT (R.tanh)
-- ============================================================================

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos : ∀ n : Nat, 0 < fact n
  | 0 => Nat.zero_lt_one
  | n + 1 => Nat.mul_pos (Nat.succ_pos n) (fact_pos n)

noncomputable def expTerm (x : R) (k : Nat) : R := x ^ k / ofNat (fact k)

noncomputable def expSum (x : R) : Nat → R
  | 0 => 1
  | n + 1 => expSum x n + expTerm x (n + 1)

theorem expTerm_zero (x : R) : expTerm x 0 = 1 := by
  unfold expTerm fact; rw [pow_zero, div_eq_mul_inv, one_mul]
  have := mul_inv_cancel (ne_of_gt zero_lt_one); rwa [one_mul] at this

theorem expTerm_succ (x : R) (k : Nat) :
    expTerm x (k + 1) = expTerm x k * (x / ofNat (k + 1)) := by
  unfold expTerm
  have hfk : ofNat (fact k) ≠ 0 := ne_of_gt (ofNat_pos (fact_pos k))
  have hk1 : ofNat (k + 1) ≠ 0 := ne_of_gt (ofNat_pos (Nat.succ_pos k))
  change x ^ (k + 1) / ofNat ((k + 1) * fact k) = (x ^ k / ofNat (fact k)) * (x / ofNat (k + 1))
  rw [pow_succ, ofNat_mul, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
      inv_mul_eq_mul_inv _ _ hk1 hfk]
  calc x ^ k * x * (inv (ofNat (k + 1)) * inv (ofNat (fact k)))
      = x ^ k * (x * (inv (ofNat (fact k)) * inv (ofNat (k + 1)))) := by
        rw [mul_assoc (x ^ k), mul_comm (inv (ofNat (k + 1)))]
    _ = (x ^ k * inv (ofNat (fact k))) * (x * inv (ofNat (k + 1))) := by
        rw [← mul_assoc x, mul_comm x (inv (ofNat (fact k))), mul_assoc (inv (ofNat (fact k))), ← mul_assoc (x ^ k)]

theorem expTerm_nonneg {x : R} (hx : 0 ≤ x) (k : Nat) : 0 ≤ expTerm x k :=
  mul_nonneg (pow_nonneg hx k) (le_of_lt (inv_pos (ofNat_pos (fact_pos k))))

theorem abs_expTerm (x : R) (k : Nat) : abs (expTerm x k) = expTerm (abs x) k := by
  unfold expTerm
  have hpos : (0 : R) < ofNat (fact k) := ofNat_pos (fact_pos k)
  rw [abs_div (ne_of_gt hpos), abs_of_nonneg (le_of_lt hpos)]
  congr 1
  clear hpos
  induction k with
  | zero => rw [pow_zero, pow_zero, abs_of_nonneg (le_of_lt zero_lt_one)]
  | succ k ih => rw [pow_succ, pow_succ, abs_mul, ih]

theorem expTerm_abs_step {x : R} {N k : Nat} (hN : abs x * 2 ≤ ofNat (N + 1)) (hk : N ≤ k) :
    expTerm (abs x) (k + 1) ≤ expTerm (abs x) k / 2 := by
  rw [expTerm_succ]
  have hk1_pos : (0 : R) < ofNat (k + 1) := ofNat_pos (Nat.succ_pos k)
  have hle_k : abs x * 2 ≤ ofNat (k + 1) := by
    rcases Nat.lt_or_eq_of_le hk with hlt | rfl
    · exact le_trans hN (le_of_lt (ofNat_lt (Nat.succ_lt_succ hlt)))
    · exact hN
  have hfrac : abs x / ofNat (k + 1) ≤ inv 2 := by
    have h1 := mul_le_mul_of_nonneg_right hle_k (le_of_lt (mul_pos (inv_pos hk1_pos) (inv_pos zero_lt_two)))
    have hl : abs x * 2 * (inv (ofNat (k + 1)) * inv 2) = abs x / ofNat (k + 1) := by
      rw [mul_comm (inv (ofNat (k + 1))), ← mul_assoc (abs x * 2), mul_assoc (abs x),
          mul_inv_cancel (ne_of_gt zero_lt_two), mul_one]; rfl
    have hr : ofNat (k + 1) * (inv (ofNat (k + 1)) * inv 2) = inv 2 := by
      rw [← mul_assoc, mul_inv_cancel (ne_of_gt hk1_pos), one_mul]
    rwa [hl, hr] at h1
  exact mul_le_mul_of_nonneg_left hfrac (expTerm_nonneg (abs_nonneg x) k)

theorem expTerm_abs_geom {x : R} {N : Nat} (hN : abs x * 2 ≤ ofNat (N + 1)) :
    ∀ d : Nat, expTerm (abs x) (N + d) ≤ expTerm (abs x) N / (2 : R) ^ d
  | 0 => by
    rw [Nat.add_zero, pow_zero, div_eq_mul_inv]
    have : inv (1 : R) = 1 := by have := mul_inv_cancel (ne_of_gt zero_lt_one); rwa [one_mul] at this
    rw [this, mul_one]; exact le_refl _
  | d + 1 => by
    have ih := expTerm_abs_geom hN d
    have hstep := expTerm_abs_step hN (Nat.le_add_right N d)
    have h1 := le_trans hstep (mul_le_mul_of_nonneg_right ih (le_of_lt (inv_pos zero_lt_two)))
    have heq : expTerm (abs x) N / (2 : R) ^ d * inv 2 = expTerm (abs x) N / (2 : R) ^ (d + 1) := by
      rw [pow_succ, div_eq_mul_inv, div_eq_mul_inv, mul_assoc,
          ← inv_mul_eq_mul_inv _ _ (ne_of_gt (pow_pos zero_lt_two d)) (ne_of_gt zero_lt_two)]
    rwa [heq] at h1

theorem expSum_tail_bound {x : R} {N : Nat} (hN : abs x * 2 ≤ ofNat (N + 1)) :
    ∀ d : Nat, abs (expSum x (N + d) - expSum x N) ≤
      2 * expTerm (abs x) (N + 1) * (1 - 1 / (2 : R) ^ d)
  | 0 => by
    rw [Nat.add_zero, sub_self, abs_of_nonneg (le_refl 0), pow_zero]
    have h11 : (1 : R) / 1 = 1 := by
      rw [div_eq_mul_inv, one_mul]
      have := mul_inv_cancel (ne_of_gt zero_lt_one); rwa [one_mul] at this
    rw [h11, sub_self, mul_zero]; exact le_refl 0
  | d + 1 => by
    have ih := expSum_tail_bound hN d
    have hsp : expSum x (N + (d + 1)) - expSum x N =
        (expSum x (N + d) - expSum x N) + expTerm x (N + d + 1) := by
      change (expSum x (N + d) + expTerm x (N + d + 1)) - expSum x N = _
      rw [sub_eq_add_neg, sub_eq_add_neg, add_assoc, add_comm (expTerm x (N + d + 1)), ← add_assoc]
    rw [hsp]
    have htri := abs_add_le (expSum x (N + d) - expSum x N) (expTerm x (N + d + 1))
    rw [abs_expTerm] at htri
    have hN1 : abs x * 2 ≤ ofNat ((N + 1) + 1) :=
      le_trans hN (le_of_lt (ofNat_lt (Nat.lt_succ_self (N + 1))))
    have hterm : expTerm (abs x) (N + d + 1) ≤ expTerm (abs x) (N + 1) / (2 : R) ^ d := by
      have : N + d + 1 = (N + 1) + d := by omega
      rw [this]; exact expTerm_abs_geom hN1 d
    have hsum := add_le_add ih hterm
    have halg : 2 * expTerm (abs x) (N + 1) * (1 - 1 / (2 : R) ^ d) +
        expTerm (abs x) (N + 1) / (2 : R) ^ d =
        2 * expTerm (abs x) (N + 1) * (1 - 1 / (2 : R) ^ (d + 1)) := by
      have h2d_ne : (2 : R) ^ d ≠ 0 := ne_of_gt (pow_pos zero_lt_two d)
      have h2_ne : (2 : R) ≠ 0 := ne_of_gt zero_lt_two
      rw [mul_sub, mul_sub, mul_one]
      have ht1 : 2 * expTerm (abs x) (N + 1) * (1 / (2 : R) ^ d) =
          expTerm (abs x) (N + 1) / (2 : R) ^ d + expTerm (abs x) (N + 1) / (2 : R) ^ d := by
        have h11 : (2 : R) = 1 + 1 := by change ofNat 2 = ofNat 1 + ofNat 1; rw [← ofNat_add]
        rw [div_eq_mul_inv 1, one_mul, div_eq_mul_inv (expTerm (abs x) (N + 1)),
            mul_assoc 2, h11, right_distrib, one_mul]
      have ht2 : 2 * expTerm (abs x) (N + 1) * (1 / (2 : R) ^ (d + 1)) =
          expTerm (abs x) (N + 1) / (2 : R) ^ d := by
        rw [pow_succ, div_eq_mul_inv 1, one_mul, inv_mul_eq_mul_inv _ _ h2d_ne h2_ne,
            div_eq_mul_inv (expTerm (abs x) (N + 1))]
        calc 2 * expTerm (abs x) (N + 1) * (inv ((2 : R) ^ d) * inv 2)
            = (2 * inv 2) * (expTerm (abs x) (N + 1) * inv ((2 : R) ^ d)) := by
              rw [mul_comm (inv ((2 : R) ^ d)), ← mul_assoc (2 * expTerm (abs x) (N + 1)),
                  mul_assoc 2, mul_comm (expTerm (abs x) (N + 1)) (inv 2), ← mul_assoc 2, mul_assoc (2 * inv 2)]
          _ = 1 * (expTerm (abs x) (N + 1) * inv ((2 : R) ^ d)) := by rw [mul_inv_cancel h2_ne]
          _ = expTerm (abs x) (N + 1) * inv ((2 : R) ^ d) := one_mul _
      rw [ht1, ht2, sub_eq_add_neg, sub_eq_add_neg, neg_add, add_assoc, add_assoc,
          neg_add_cancel, add_zero]
    rw [halg] at hsum
    exact le_trans htri hsum

theorem expSum_tail_le {x : R} {N : Nat} (hN : abs x * 2 ≤ ofNat (N + 1)) (m : Nat) (hm : N ≤ m) :
    abs (expSum x m - expSum x N) ≤ 2 * expTerm (abs x) (N + 1) := by
  have heq : m = N + (m - N) := by omega
  rw [heq]
  have h1 := expSum_tail_bound hN (m - N)
  have h2 : 1 - 1 / (2 : R) ^ (m - N) ≤ 1 := by
    have hp : 0 ≤ 1 / (2 : R) ^ (m - N) := le_of_lt (div_pos zero_lt_one (pow_pos zero_lt_two (m - N)))
    have := add_le_add (le_refl (1 : R)) (neg_le_neg hp)
    rwa [neg_zero, add_zero] at this
  have hnn : 0 ≤ 2 * expTerm (abs x) (N + 1) :=
    mul_nonneg (le_of_lt zero_lt_two) (expTerm_nonneg (abs_nonneg x) (N + 1))
  have h3 := mul_le_mul_of_nonneg_left h2 hnn
  rw [mul_one] at h3
  exact le_trans h1 h3

theorem expSum_isCauchy (x : R) : IsCauchy (expSum x) := by
  rcases archimedean (abs x * 2) with ⟨N0, hN0⟩
  have hN0_le : abs x * 2 ≤ ofNat (N0 + 1) :=
    le_of_lt (lt_trans hN0 (ofNat_lt (Nat.lt_succ_self N0)))
  intro ε hε
  rcases exists_div_pow_two_lt (a := 4 * expTerm (abs x) (N0 + 1)) (half_pos hε) with ⟨d, hd⟩
  refine ⟨N0 + d, fun m n hm hn => ?_⟩
  have hNd_le : abs x * 2 ≤ ofNat (N0 + d + 1) := by
    rcases Nat.lt_or_eq_of_le (Nat.le_add_right N0 d) with hlt | heq
    · exact le_trans hN0_le (le_of_lt (ofNat_lt (Nat.succ_lt_succ hlt)))
    · rw [← heq]; exact hN0_le
  have h1 := expSum_tail_le hNd_le m hm
  have h2 := expSum_tail_le hNd_le n hn
  have hsp : expSum x m - expSum x n = (expSum x m - expSum x (N0 + d)) - (expSum x n - expSum x (N0 + d)) := by
    rw [sub_eq_add_neg (expSum x m - expSum x (N0 + d)), neg_sub,
        sub_eq_add_neg (expSum x m) (expSum x (N0 + d)), sub_eq_add_neg (expSum x (N0 + d)),
        add_assoc (expSum x m), ← add_assoc (-expSum x (N0 + d)),
        neg_add_cancel, zero_add]; rfl
  have htri : abs (expSum x m - expSum x n) ≤
      abs (expSum x m - expSum x (N0 + d)) + abs (expSum x n - expSum x (N0 + d)) := by
    rw [hsp, sub_eq_add_neg, ← abs_neg (expSum x n - expSum x (N0 + d))]
    exact abs_add_le _ _
  have hterm_le : expTerm (abs x) (N0 + d + 1) ≤ expTerm (abs x) (N0 + 1) / (2 : R) ^ d := by
    have hN1 : abs x * 2 ≤ ofNat ((N0 + 1) + 1) :=
      le_trans hN0_le (le_of_lt (ofNat_lt (Nat.lt_succ_self (N0 + 1))))
    have heq : N0 + d + 1 = (N0 + 1) + d := by omega
    rw [heq]; exact expTerm_abs_geom hN1 d
  have h4 : 2 * expTerm (abs x) (N0 + d + 1) + 2 * expTerm (abs x) (N0 + d + 1) ≤
      4 * expTerm (abs x) (N0 + 1) / (2 : R) ^ d := by
    have h22 : (2 : R) + 2 = 4 := by change ofNat 2 + ofNat 2 = ofNat 4; rw [← ofNat_add]
    have hl : 2 * expTerm (abs x) (N0 + d + 1) + 2 * expTerm (abs x) (N0 + d + 1) =
        4 * expTerm (abs x) (N0 + d + 1) := by rw [← right_distrib, h22]
    rw [hl, div_eq_mul_inv, mul_assoc 4]
    exact mul_le_mul_of_nonneg_left hterm_le (le_of_lt (ofNat_pos (by decide)))
  have hhalf_lt : ε / 2 < ε := by
    have := add_lt_add_left (half_pos hε) (ε / 2); rwa [add_zero, half_add_half] at this
  exact lt_of_le_of_lt (le_trans htri (le_trans (add_le_add h1 h2) h4)) (lt_trans hd hhalf_lt)

noncomputable def exp (x : R) : R := Classical.choose (cauchy_complete (expSum_isCauchy x))

theorem exp_tendsTo (x : R) : TendsTo (expSum x) (exp x) :=
  Classical.choose_spec (cauchy_complete (expSum_isCauchy x))

theorem exp_zero : exp 0 = 1 := by
  apply tendsTo_unique (exp_tendsTo 0)
  intro ε hε
  refine ⟨0, fun n _ => ?_⟩
  have hsum0 : ∀ k : Nat, expSum 0 k = 1 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      change expSum 0 k + expTerm 0 (k + 1) = 1
      rw [ih]; unfold expTerm; rw [pow_succ, mul_zero, div_eq_mul_inv, zero_mul, add_zero]
  rw [hsum0 n, sub_self, abs_of_nonneg (le_refl 0)]; exact hε

theorem expSum_mono_nonneg {x : R} (hx : 0 ≤ x) : ∀ m n : Nat, m ≤ n → expSum x m ≤ expSum x n := by
  intro m n hmn
  induction hmn with
  | refl => exact le_refl _
  | @step m' _ ih =>
    change expSum x m ≤ expSum x m' + expTerm x (m' + 1)
    have := add_le_add ih (expTerm_nonneg hx (m' + 1))
    rwa [add_zero] at this

theorem expSum_le_exp {x : R} (hx : 0 ≤ x) (n : Nat) : expSum x n ≤ exp x := by
  exact Classical.byContradiction fun hnot => by
    have hlt : exp x < expSum x n := Classical.byContradiction fun hn => hnot hn
    rcases exp_tendsTo x (expSum x n - exp x) (sub_pos.mpr hlt) with ⟨N, hN⟩
    let k := Nat.max n N
    have h1 := (abs_lt.mp (hN k (Nat.le_max_right _ _))).2
    have h2 := add_lt_add_right h1 (exp x)
    rw [sub_add_cancel, sub_add_cancel] at h2
    exact expSum_mono_nonneg hx n k (Nat.le_max_left _ _) h2

theorem exp_le_expSum_add {x : R} (hx : 0 ≤ x) {N : Nat} (hN : x * 2 ≤ ofNat (N + 1)) :
    exp x ≤ expSum x N + 2 * expTerm x (N + 1) := by
  have hN' : abs x * 2 ≤ ofNat (N + 1) := by rwa [abs_of_nonneg hx]
  exact Classical.byContradiction fun hnot => by
    have hlt : expSum x N + 2 * expTerm x (N + 1) < exp x := Classical.byContradiction fun hn => hnot hn
    let B := expSum x N + 2 * expTerm x (N + 1)
    rcases exp_tendsTo x (exp x - B) (sub_pos.mpr hlt) with ⟨M, hM⟩
    let k := Nat.max N M
    have h1 := (abs_lt.mp (hM k (Nat.le_max_right _ _))).1
    have h2 := add_lt_add_right h1 (exp x)
    rw [neg_sub, sub_add_cancel, sub_add_cancel] at h2
    have htail := expSum_tail_le hN' k (Nat.le_max_left _ _)
    rw [abs_of_nonneg hx] at htail
    have hle1 := (abs_le.mp htail).2
    have hle2 := add_le_add hle1 (le_refl (expSum x N))
    rw [sub_add_cancel, add_comm (2 * expTerm x (N + 1))] at hle2
    exact hle2 h2

-- Finite sums for Cauchy product proof of exp (x + y) = exp x * exp y
def finSum (f : Nat → R) : Nat → R
  | 0 => 0
  | n + 1 => finSum f n + f n

theorem finSum_add (f g : Nat → R) (n : Nat) :
    finSum (fun k => f k + g k) n = finSum f n + finSum g n := by
  induction n with
  | zero => simp [finSum, zero_add]
  | succ n ih =>
    simp only [finSum, ih]
    rw [add_assoc (finSum f n), ← add_assoc (finSum g n), add_comm (finSum g n) (f n),
        add_assoc (f n), ← add_assoc (finSum f n)]

theorem finSum_mul_left (c : R) (f : Nat → R) (n : Nat) :
    c * finSum f n = finSum (fun k => c * f k) n := by
  induction n with
  | zero => simp [finSum, mul_zero]
  | succ n ih => simp only [finSum, left_distrib, ih]

theorem finSum_mul_right (f : Nat → R) (c : R) (n : Nat) :
    finSum f n * c = finSum (fun k => f k * c) n := by
  induction n with
  | zero => simp [finSum, zero_mul]
  | succ n ih => simp only [finSum, right_distrib, ih]

theorem abs_finSum_le (f : Nat → R) (n : Nat) :
    abs (finSum f n) ≤ finSum (fun k => abs (f k)) n := by
  induction n with
  | zero => simp [finSum, abs_of_nonneg (le_refl 0), le_refl]
  | succ n ih =>
    simp only [finSum]
    exact le_trans (abs_add_le _ _) (add_le_add ih (le_refl _))

theorem finSum_le {f g : Nat → R} {n : Nat} (h : ∀ k < n, f k ≤ g k) :
    finSum f n ≤ finSum g n := by
  induction n with
  | zero => exact le_refl 0
  | succ n ih =>
    simp only [finSum]
    exact add_le_add (ih fun k hk => h k (Nat.lt_succ_of_lt hk)) (h n (Nat.lt_succ_self n))

theorem finSum_eq {f g : Nat → R} {n : Nat} (h : ∀ k < n, f k = g k) :
    finSum f n = finSum g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum, ih fun k hk => h k (Nat.lt_succ_of_lt hk), h n (Nat.lt_succ_self n)]

theorem expSum_eq_finSum (x : R) (n : Nat) : expSum x n = finSum (expTerm x) (n + 1) := by
  induction n with
  | zero => simp [expSum, finSum, zero_add, expTerm_zero]
  | succ n ih => simp only [expSum, finSum, ih]

-- Binomial identity for expTerm: expTerm (x + y) n = ∑_{k=0}^n expTerm x k * expTerm y (n - k)
theorem expTerm_add_eq (x y : R) : ∀ n : Nat,
    expTerm (x + y) n = finSum (fun k => expTerm x k * expTerm y (n - k)) (n + 1)
  | 0 => by
    simp [finSum, zero_add, expTerm_zero, mul_one]
  | n + 1 => by
    -- (x + y) * expTerm (x + y) n = (n + 1) * expTerm (x + y) (n + 1)
    have hmul : ofNat (n + 1) * expTerm (x + y) (n + 1) = (x + y) * expTerm (x + y) n := by
      rw [expTerm_succ, mul_comm (expTerm (x + y) n), ← mul_assoc, mul_comm (ofNat (n + 1)),
          div_mul_cancel (ne_of_gt (ofNat_pos (Nat.succ_pos n)))]
    have h_step : ∀ k ≤ n + 1,
        ofNat (n + 1) * (expTerm x k * expTerm y (n + 1 - k)) =
        (if k = 0 then 0 else x * (expTerm x (k - 1) * expTerm y (n + 1 - k))) +
        (if k = n + 1 then 0 else y * (expTerm x k * expTerm y (n - k))) := by
      intro k hk
      have hsplit : ofNat (n + 1) = ofNat k + ofNat (n + 1 - k) := by
        rw [← ofNat_add]; congr 1; omega
      rw [hsplit, right_distrib]
      congr 1
      · cases k with
        | zero =>
          simp only [↓reduceIte]
          exact zero_mul _
        | succ k =>
          simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
          rw [expTerm_succ x k, ← mul_assoc, mul_comm (ofNat (k + 1)), mul_assoc (expTerm x k),
              div_mul_cancel (ne_of_gt (ofNat_pos (Nat.succ_pos k))),
              mul_comm (expTerm x k) x, mul_assoc x]
      · by_cases hkn : k = n + 1
        · subst hkn; simp only [Nat.sub_self, ↓reduceIte]; exact zero_mul _
        · simp only [hkn, ↓reduceIte]
          have hsub : n + 1 - k = (n - k) + 1 := by omega
          rw [hsub, expTerm_succ y (n - k), ← mul_assoc (ofNat (n - k + 1)),
              mul_comm (ofNat (n - k + 1)), mul_assoc (expTerm x k),
              mul_comm (expTerm y (n - k)), ← mul_assoc (ofNat (n - k + 1)),
              mul_comm (ofNat (n - k + 1)), div_mul_cancel (ne_of_gt (ofNat_pos (Nat.succ_pos (n - k)))),
              mul_comm (expTerm x k), mul_assoc y, mul_comm (expTerm y (n - k))]
    have hsum_eq : ofNat (n + 1) * finSum (fun k => expTerm x k * expTerm y (n + 1 - k)) (n + 2) =
        x * finSum (fun k => expTerm x k * expTerm y (n - k)) (n + 1) +
        y * finSum (fun k => expTerm x k * expTerm y (n - k)) (n + 1) := by
      rw [finSum_mul_left]
      rw [finSum_eq (fun k hk => h_step k (Nat.lt_succ_iff.mp hk)), finSum_add]
      congr 1
      · have hshift : ∀ m : Nat, finSum (fun k => if k = 0 then 0 else x * (expTerm x (k - 1) * expTerm y (n + 1 - k))) (m + 1) =
            finSum (fun j => x * (expTerm x j * expTerm y (n - j))) m := by
          intro m
          induction m with
          | zero => simp [finSum, zero_add]
          | succ m ih =>
            change finSum (fun k => if k = 0 then 0 else x * (expTerm x (k - 1) * expTerm y (n + 1 - k))) (m + 1) +
              (if m + 1 = 0 then 0 else x * (expTerm x ((m + 1) - 1) * expTerm y (n + 1 - (m + 1)))) =
              finSum (fun j => x * (expTerm x j * expTerm y (n - j))) m + x * (expTerm x m * expTerm y (n - m))
            rw [ih]
            simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
            have : n + 1 - (m + 1) = n - m := by omega
            rw [this]
        rw [hshift (n + 1), finSum_mul_left]
      · change finSum (fun k => if k = n + 1 then 0 else y * (expTerm x k * expTerm y (n - k))) (n + 1) +
          (if n + 1 = n + 1 then 0 else y * (expTerm x (n + 1) * expTerm y (n - (n + 1)))) = _
        simp only [↓reduceIte, add_zero]
        rw [finSum_mul_left]
        apply finSum_eq; intro k hk
        have hne : k ≠ n + 1 := by omega
        simp only [hne, ↓reduceIte]
    rw [← expTerm_add_eq x y n, ← right_distrib, ← hmul] at hsum_eq
    have hn1_ne : ofNat (n + 1) ≠ 0 := ne_of_gt (ofNat_pos (Nat.succ_pos n))
    have hfin := congrArg (inv (ofNat (n + 1)) * ·) hsum_eq
    rw [← mul_assoc, inv_mul_cancel hn1_ne, one_mul, ← mul_assoc, inv_mul_cancel hn1_ne, one_mul] at hfin
    exact hfin.symm

-- Helper: ∑_{i=0}^n ∑_{j=0}^n a_i b_j = ∑_{s=0}^{2n} ∑_{i : i ≤ n, s - i ≤ n} a_i b_{s-i}
-- Even simpler: direct induction on n for `expSum x n * expSum y n - expSum (x+y) n`!
theorem diag_identity (u v : R) (n m : Nat) (hm : m ≤ n) :
    expSum (u + v) m = finSum (fun i => finSum (fun j => if i + j ≤ m then expTerm u i * expTerm v j else 0) (n + 1)) (n + 1) := by
  induction m with
  | zero =>
    rw [expSum_eq_finSum]
    have hinner : ∀ i < n + 1, finSum (fun j => if i + j ≤ 0 then expTerm u i * expTerm v j else 0) (n + 1) =
        if i = 0 then expTerm u 0 * expTerm v 0 else 0 := by
      intro i _
      have hsum_zero_ind : ∀ k : Nat,
          finSum (fun j => if i + j ≤ 0 then expTerm u i * expTerm v j else 0) (k + 1) =
          if i = 0 then expTerm u 0 * expTerm v 0 else 0 := by
        intro k
        induction k with
        | zero =>
          simp only [finSum, zero_add]
          by_cases hi : i = 0
          · subst hi; simp only [Nat.add_zero, Nat.le_refl, ↓reduceIte]
          · have hnot : ¬ (i + 0 ≤ 0) := by omega
            simp only [hi, hnot, ↓reduceIte]
        | succ k ih =>
          change finSum (fun j => if i + j ≤ 0 then expTerm u i * expTerm v j else 0) (k + 1) +
            (if i + (k + 1) ≤ 0 then expTerm u i * expTerm v (k + 1) else 0) = _
          rw [ih]
          have hnot : ¬ (i + (k + 1) ≤ 0) := by omega
          simp only [hnot, ↓reduceIte, add_zero]
      exact hsum_zero_ind n
    rw [finSum_eq hinner]
    have houter : ∀ k : Nat,
        finSum (fun i => if i = 0 then expTerm u 0 * expTerm v 0 else 0) (k + 1) =
        expTerm u 0 * expTerm v 0 := by
      intro k
      induction k with
      | zero => simp only [finSum, ↓reduceIte, zero_add]
      | succ k ih =>
        change finSum (fun i => if i = 0 then expTerm u 0 * expTerm v 0 else 0) (k + 1) +
          (if k + 1 = 0 then expTerm u 0 * expTerm v 0 else 0) = _
        rw [ih]
        have hne : k + 1 ≠ 0 := Nat.succ_ne_zero k
        simp only [hne, ↓reduceIte, add_zero]
    rw [houter n, finSum, finSum, zero_add, expTerm_zero, expTerm_zero, expTerm_zero, mul_one]
  | succ m ih =>
    have hm' : m ≤ n := Nat.le_of_succ_le hm
    change expSum (u + v) m + expTerm (u + v) (m + 1) = _
    rw [ih hm', expTerm_add_eq]
    have hsplit : ∀ i < n + 1,
        finSum (fun j => if i + j ≤ m + 1 then expTerm u i * expTerm v j else 0) (n + 1) =
        finSum (fun j => if i + j ≤ m then expTerm u i * expTerm v j else 0) (n + 1) +
        finSum (fun j => if i + j = m + 1 then expTerm u i * expTerm v j else 0) (n + 1) := by
      intro i _
      rw [← finSum_add]
      apply finSum_eq; intro j _
      by_cases h1 : i + j ≤ m
      · have h2 : i + j ≤ m + 1 := by omega
        have h3 : ¬ (i + j = m + 1) := by omega
        simp only [h1, h2, h3, ↓reduceIte, add_zero]
      · by_cases h3 : i + j = m + 1
        · have h2 : i + j ≤ m + 1 := by omega
          have e1 : (if i + j ≤ m + 1 then expTerm u i * expTerm v j else 0) = expTerm u i * expTerm v j :=
            ite_eq_left_iff.mpr (fun h => False.elim (h h2))
          have e2 : (if i + j ≤ m then expTerm u i * expTerm v j else 0) = 0 :=
            ite_eq_right_iff.mpr (fun h => False.elim (h1 h))
          have e3 : (if i + j = m + 1 then expTerm u i * expTerm v j else 0) = expTerm u i * expTerm v j :=
            ite_eq_left_iff.mpr (fun h => False.elim (h h3))
          rw [e1, e2, e3, zero_add]
        · have h2 : ¬ (i + j ≤ m + 1) := by omega
          simp only [h1, h2, h3, ↓reduceIte, add_zero]
    rw [finSum_eq hsplit, finSum_add]
    congr 1
    have hpoint : ∀ i < n + 1,
        finSum (fun j => if i + j = m + 1 then expTerm u i * expTerm v j else 0) (n + 1) =
        if i ≤ m + 1 then expTerm u i * expTerm v (m + 1 - i) else 0 := by
      intro i _
      have hpick : ∀ k : Nat,
          finSum (fun j => if i + j = m + 1 then expTerm u i * expTerm v j else 0) k =
          if i ≤ m + 1 ∧ m + 1 - i < k then expTerm u i * expTerm v (m + 1 - i) else 0 := by
        intro k
        induction k with
        | zero =>
          simp only [finSum]
          have hnot : ¬ (i ≤ m + 1 ∧ m + 1 - i < 0) := by omega
          simp only [hnot, ↓reduceIte]
        | succ k ihk =>
          simp only [finSum, ihk]
          by_cases heq : i + k = m + 1
          · have h1 : ¬ (i ≤ m + 1 ∧ m + 1 - i < k) := by omega
            have h2 : i ≤ m + 1 ∧ m + 1 - i < k + 1 := by omega
            have h3 : m + 1 - i = k := by omega
            have e1 : (if i ≤ m + 1 ∧ m + 1 - i < k then expTerm u i * expTerm v (m + 1 - i) else 0) = 0 :=
              ite_eq_right_iff.mpr (fun h => False.elim (h1 h))
            have e2 : (if i + k = m + 1 then expTerm u i * expTerm v k else 0) = expTerm u i * expTerm v k :=
              ite_eq_left_iff.mpr (fun h => False.elim (h heq))
            have e3 : (if i ≤ m + 1 ∧ m + 1 - i < k + 1 then expTerm u i * expTerm v (m + 1 - i) else 0) =
                expTerm u i * expTerm v (m + 1 - i) :=
              ite_eq_left_iff.mpr (fun h => False.elim (h h2))
            rw [e1, e2, e3, zero_add, h3]
          · have hiff : (i ≤ m + 1 ∧ m + 1 - i < k) ↔ (i ≤ m + 1 ∧ m + 1 - i < k + 1) := by omega
            simp only [heq, hiff, ↓reduceIte, add_zero]
      rw [hpick (n + 1)]
      have hiff : (i ≤ m + 1 ∧ m + 1 - i < n + 1) ↔ i ≤ m + 1 := by omega
      simp only [hiff]
    rw [finSum_eq hpoint]
    have htrunc : ∀ k : Nat, m + 1 < k →
        finSum (fun i => if i ≤ m + 1 then expTerm u i * expTerm v (m + 1 - i) else 0) k =
        finSum (fun i => expTerm u i * expTerm v (m + 1 - i)) (m + 2) := by
      intro k hk
      induction k with
      | zero => omega
      | succ k ihk =>
        by_cases hkm : k = m + 1
        · subst hkm
          apply finSum_eq; intro i hi
          have : i ≤ m + 1 := by omega
          simp only [this, ↓reduceIte]
        · have hlt : m + 1 < k := by omega
          have hnot : ¬ (k ≤ m + 1) := by omega
          simp only [finSum, ihk hlt, hnot, ↓reduceIte, add_zero]
    exact (htrunc (n + 1) (by omega)).symm

theorem exp_add_diff_bound (x y : R) (n : Nat) :
    abs (expSum x n * expSum y n - expSum (x + y) n) ≤
      expSum (abs x + abs y) (2 * n) - expSum (abs x + abs y) n := by
  have hprod : expSum x n * expSum y n =
      finSum (fun i => finSum (fun j => expTerm x i * expTerm y j) (n + 1)) (n + 1) := by
    rw [expSum_eq_finSum, expSum_eq_finSum, finSum_mul_right]
    apply finSum_eq; intro i _; exact finSum_mul_left _ _ _
  have hdiff_eq : expSum x n * expSum y n - expSum (x + y) n =
      finSum (fun i => finSum (fun j => if i + j ≤ n then 0 else expTerm x i * expTerm y j) (n + 1)) (n + 1) := by
    rw [hprod, diag_identity x y n n (Nat.le_refl n)]
    have hadd : finSum (fun i => finSum (fun j => if i + j ≤ n then expTerm x i * expTerm y j else 0) (n + 1)) (n + 1) +
        finSum (fun i => finSum (fun j => if i + j ≤ n then 0 else expTerm x i * expTerm y j) (n + 1)) (n + 1) =
        finSum (fun i => finSum (fun j => expTerm x i * expTerm y j) (n + 1)) (n + 1) := by
      rw [← finSum_add]; apply finSum_eq; intro i _
      rw [← finSum_add]; apply finSum_eq; intro j _
      by_cases h : i + j ≤ n
      · simp only [h, ↓reduceIte, add_zero]
      · simp only [h, ↓reduceIte, zero_add]
    rw [← hadd, add_sub_cancel_left]
  rw [hdiff_eq]
  have h1 : abs (finSum (fun i => finSum (fun j => if i + j ≤ n then 0 else expTerm x i * expTerm y j) (n + 1)) (n + 1)) ≤
      finSum (fun i => finSum (fun j => if i + j ≤ n then 0 else expTerm (abs x) i * expTerm (abs y) j) (n + 1)) (n + 1) := by
    apply le_trans (abs_finSum_le _ _)
    apply finSum_le; intro i _
    apply le_trans (abs_finSum_le _ _)
    apply finSum_le; intro j _
    by_cases h : i + j ≤ n
    · simp only [h, ↓reduceIte, abs_of_nonneg (le_refl 0)]; exact le_refl 0
    · simp only [h, ↓reduceIte, abs_mul, abs_expTerm]; exact le_refl _
  have h2 : finSum (fun i => finSum (fun j => if i + j ≤ n then 0 else expTerm (abs x) i * expTerm (abs y) j) (n + 1)) (n + 1) ≤
      expSum (abs x + abs y) (2 * n) - expSum (abs x + abs y) n := by
    have hprod_abs : expSum (abs x) n * expSum (abs y) n - expSum (abs x + abs y) n =
        finSum (fun i => finSum (fun j => if i + j ≤ n then 0 else expTerm (abs x) i * expTerm (abs y) j) (n + 1)) (n + 1) := by
      have hp : expSum (abs x) n * expSum (abs y) n =
          finSum (fun i => finSum (fun j => expTerm (abs x) i * expTerm (abs y) j) (n + 1)) (n + 1) := by
        rw [expSum_eq_finSum, expSum_eq_finSum, finSum_mul_right]
        apply finSum_eq; intro i _; exact finSum_mul_left _ _ _
      rw [hp, diag_identity (abs x) (abs y) n n (Nat.le_refl n)]
      have hadd : finSum (fun i => finSum (fun j => if i + j ≤ n then expTerm (abs x) i * expTerm (abs y) j else 0) (n + 1)) (n + 1) +
          finSum (fun i => finSum (fun j => if i + j ≤ n then 0 else expTerm (abs x) i * expTerm (abs y) j) (n + 1)) (n + 1) =
          finSum (fun i => finSum (fun j => expTerm (abs x) i * expTerm (abs y) j) (n + 1)) (n + 1) := by
        rw [← finSum_add]; apply finSum_eq; intro i _
        rw [← finSum_add]; apply finSum_eq; intro j _
        by_cases h : i + j ≤ n
        · simp only [h, ↓reduceIte, add_zero]
        · simp only [h, ↓reduceIte, zero_add]
      rw [← hadd, add_sub_cancel_left]
    rw [← hprod_abs]
    apply sub_le_sub_right
    rw [diag_identity (abs x) (abs y) (2 * n) (2 * n) (Nat.le_refl (2 * n))]
    rw [expSum_eq_finSum, expSum_eq_finSum, finSum_mul_right]
    have h_inner_le : ∀ i < n + 1,
        expTerm (abs x) i * finSum (expTerm (abs y)) (n + 1) ≤
        finSum (fun j => if i + j ≤ 2 * n then expTerm (abs x) i * expTerm (abs y) j else 0) (2 * n + 1) := by
      intro i hi
      rw [finSum_mul_left]
      have hgrow : ∀ k : Nat, n + 1 ≤ k →
          finSum (fun j => expTerm (abs x) i * expTerm (abs y) j) (n + 1) ≤
          finSum (fun j => if i + j ≤ 2 * n then expTerm (abs x) i * expTerm (abs y) j else 0) k := by
        intro k hk
        induction k with
        | zero => omega
        | succ k ihk =>
          by_cases heq : k = n
          · subst heq
            apply finSum_le; intro j hj
            have hle : i + j ≤ 2 * k := by omega
            simp only [hle, ↓reduceIte]; exact le_refl _
          · have hlt : n + 1 ≤ k := by omega
            simp only [finSum]
            have hnn : 0 ≤ if i + k ≤ 2 * n then expTerm (abs x) i * expTerm (abs y) k else 0 := by
              split
              · exact mul_nonneg (expTerm_nonneg (abs_nonneg x) i) (expTerm_nonneg (abs_nonneg y) k)
              · exact le_refl 0
            have := add_le_add (ihk hlt) hnn
            rwa [add_zero] at this
      exact hgrow (2 * n + 1) (by omega)
    have houter_le : ∀ k : Nat, n + 1 ≤ k →
        finSum (fun i => expTerm (abs x) i * finSum (expTerm (abs y)) (n + 1)) (n + 1) ≤
        finSum (fun i => finSum (fun j => if i + j ≤ 2 * n then expTerm (abs x) i * expTerm (abs y) j else 0) (2 * n + 1)) k := by
      intro k hk
      induction k with
      | zero => omega
      | succ k ihk =>
        by_cases heq : k = n
        · subst heq
          exact finSum_le h_inner_le
        · have hlt : n + 1 ≤ k := by omega
          simp only [finSum]
          have hnn : 0 ≤ finSum (fun j => if k + j ≤ 2 * n then expTerm (abs x) k * expTerm (abs y) j else 0) (2 * n + 1) := by
            have h0 : ∀ m : Nat, (0 : R) = finSum (fun _ => 0) m := fun m => by
              induction m with
              | zero => rfl
              | succ m ihm => simp only [finSum, ← ihm, add_zero]
            have hgoal : finSum (fun _ => (0 : R)) (2 * n + 1) ≤
                finSum (fun j => if k + j ≤ 2 * n then expTerm (abs x) k * expTerm (abs y) j else 0) (2 * n + 1) := by
              apply finSum_le; intro j _
              split
              · exact mul_nonneg (expTerm_nonneg (abs_nonneg x) k) (expTerm_nonneg (abs_nonneg y) j)
              · exact le_refl 0
            rwa [← h0 (2 * n + 1)] at hgoal
          have := add_le_add (ihk hlt) hnn
          rwa [add_zero] at this
    exact houter_le (2 * n + 1) (by omega)
  exact le_trans h1 h2

theorem tendsTo_mul {a b : Nat → R} {La Lb : R} (ha : TendsTo a La) (hb : TendsTo b Lb) :
    TendsTo (fun n => a n * b n) (La * Lb) := by
  intro ε hε
  have hMb : 0 < abs Lb + 1 := lt_of_le_of_lt (abs_nonneg Lb) (by
    have := add_lt_add_left zero_lt_one (abs Lb); rwa [add_zero] at this)
  have hMa : 0 < abs La + 1 := lt_of_le_of_lt (abs_nonneg La) (by
    have := add_lt_add_left zero_lt_one (abs La); rwa [add_zero] at this)
  rcases ha (rmin 1 ((ε / 2) / (abs Lb + 1))) (rmin_pos zero_lt_one (div_pos (half_pos hε) hMb)) with ⟨N1, hN1⟩
  rcases hb ((ε / 2) / (abs La + 1)) (div_pos (half_pos hε) hMa) with ⟨N2, hN2⟩
  refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
  have h1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have h1a : abs (a n - La) < 1 := lt_of_lt_of_le h1 (rmin_le_left _ _)
  have h1b : abs (a n - La) < (ε / 2) / (abs Lb + 1) := lt_of_lt_of_le h1 (rmin_le_right _ _)
  have h2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have han_bound : abs (a n) < abs La + 1 := by
    have hsp : a n = (a n - La) + La := (sub_add_cancel _ _).symm
    rw [hsp]
    have hsum := add_lt_add_right h1a (abs La); rw [add_comm 1] at hsum
    exact lt_of_le_of_lt (abs_add_le _ _) hsum
  have hsp : a n * b n - La * Lb = a n * (b n - Lb) + (a n - La) * Lb := by
    rw [mul_sub, sub_mul, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
        add_assoc, ← add_assoc (-(a n * Lb)), neg_add_cancel, zero_add]
  rw [hsp]
  have ht1 : abs (a n * (b n - Lb)) < ε / 2 := by
    rw [abs_mul]
    have hs1 := mul_le_mul_of_nonneg_right (le_of_lt han_bound) (abs_nonneg (b n - Lb))
    have hs2 := mul_lt_mul_of_pos_left h2 hMa
    rw [mul_comm (abs La + 1) ((ε / 2) / (abs La + 1)), div_mul_cancel (ne_of_gt hMa)] at hs2
    exact lt_of_le_of_lt hs1 hs2
  have ht2 : abs ((a n - La) * Lb) < ε / 2 := by
    rw [abs_mul]
    have hs1 := mul_le_mul_of_nonneg_left (le_of_lt (by
      have := add_lt_add_left zero_lt_one (abs Lb); rwa [add_zero] at this)) (abs_nonneg (a n - La))
    have hs2 := mul_lt_mul_of_pos_right h1b hMb
    rw [div_mul_cancel (ne_of_gt hMb)] at hs2
    exact lt_of_le_of_lt hs1 hs2
  have hsum : abs (a n * (b n - Lb)) + abs ((a n - La) * Lb) < ε := by
    rw [← half_add_half ε]; exact lt_trans (add_lt_add_right ht1 _) (add_lt_add_left ht2 _)
  exact lt_of_le_of_lt (abs_add_le _ _) hsum

theorem exp_add (x y : R) : exp (x + y) = exp x * exp y := by
  apply tendsTo_unique (exp_tendsTo (x + y))
  apply tendsTo_sub_zero (tendsTo_mul (exp_tendsTo x) (exp_tendsTo y))
  intro ε hε
  rcases expSum_isCauchy (abs x + abs y) ε hε with ⟨N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  rw [sub_zero, abs_sub_comm]
  have h1 := exp_add_diff_bound x y n
  have h2 := hN (2 * n) n (by omega) hn
  have hnn : 0 ≤ expSum (abs x + abs y) (2 * n) - expSum (abs x + abs y) n := by
    have := expSum_mono_nonneg (add_le_add (abs_nonneg x) (abs_nonneg y) |> fun h => by rwa [add_zero] at h) n (2 * n) (by omega)
    rcases le_iff_lt_or_eq.mp this with hl | heq
    · exact le_of_lt (sub_pos.mpr hl)
    · rw [heq, sub_self]; exact le_refl 0
  rw [abs_of_nonneg hnn] at h2
  exact lt_of_le_of_lt h1 h2

theorem exp_pos (x : R) : 0 < exp x := by
  have hsq : exp (x / 2) * exp (x / 2) = exp x := by
    rw [← exp_add, half_add_half]
  have hne : exp (x / 2) ≠ 0 := by
    intro h0
    have h1 := exp_add (x / 2) (-(x / 2))
    rw [add_neg_cancel, exp_zero, h0, zero_mul] at h1
    exact lt_irrefl 0 (h1 ▸ zero_lt_one)
  rw [← hsq]
  rcases lt_trichotomy (exp (x / 2)) 0 with hl | heq | hg
  · have := mul_pos (neg_pos.mpr hl) (neg_pos.mpr hl)
    rwa [neg_mul, mul_neg, neg_neg] at this
  · exact False.elim (hne heq)
  · exact mul_pos hg hg

theorem exp_gt_one {x : R} (hx : 0 < x) : 1 < exp x := by
  have h1 : expSum x 1 ≤ exp x := expSum_le_exp (le_of_lt hx) 1
  have hsum1 : expSum x 1 = 1 + x := by
    change 1 + x ^ 1 / ofNat (fact 1) = 1 + x
    have hf1 : fact 1 = 1 := rfl
    rw [hf1, pow_one, div_eq_mul_inv]
    have : inv (ofNat 1) = 1 := by have := mul_inv_cancel (ne_of_gt zero_lt_one); rwa [one_mul] at this
    rw [this, mul_one]
  rw [hsum1] at h1
  have hlt : 1 < 1 + x := by have := add_lt_add_left hx (1 : R); rwa [add_zero] at this
  exact lt_of_lt_of_le hlt h1

theorem exp_strictMono {x y : R} (hxy : x < y) : exp x < exp y := by
  have h1 : 1 < exp (y - x) := exp_gt_one (sub_pos.mpr hxy)
  have h2 := mul_lt_mul_of_pos_left h1 (exp_pos x)
  rw [mul_one, ← exp_add, add_sub_self] at h2
  exact h2

theorem hasDerivAt_exp (x : R) : HasDerivAt exp (exp x) x := by
  intro ε hε
  have hex : 0 < exp x := exp_pos x
  let δ := rmin (1 / 2) (ε / exp x)
  have hδ : 0 < δ := rmin_pos (half_pos zero_lt_one) (div_pos hε hex)
  refine ⟨δ, hδ, fun h hh hlt => ?_⟩
  have h1 : abs h < 1 / 2 := lt_of_lt_of_le hlt (rmin_le_left _ _)
  have h2 : abs h < ε / exp x := lt_of_lt_of_le hlt (rmin_le_right _ _)
  -- |exp h - (1 + h)| ≤ |h|^2 for |h| < 1/2
  have hN1 : abs h * 2 ≤ ofNat (1 + 1) := by
    have hmul := mul_lt_mul_of_pos_right h1 zero_lt_two
    rw [div_mul_cancel (ne_of_gt zero_lt_two)] at hmul
    exact le_of_lt (lt_trans hmul (ofNat_lt (by decide : 1 < 2)))
  have hexp_rem : abs (exp h - (1 + h)) ≤ abs h * abs h := by
    -- expSum h n → exp h, and for n ≥ 1, |expSum h n - (1 + h)| ≤ 2 * expTerm (abs h) 2 = |h|^2
    have hsum1 : expSum h 1 = 1 + h := by
      change 1 + h ^ 1 / ofNat (fact 1) = 1 + h
      have hf1 : fact 1 = 1 := rfl
      rw [hf1, pow_one, div_eq_mul_inv]
      have : inv (ofNat 1) = 1 := by have := mul_inv_cancel (ne_of_gt zero_lt_one); rwa [one_mul] at this
      rw [this, mul_one]
    have hterm2 : 2 * expTerm (abs h) 2 = abs h * abs h := by
      change 2 * ((abs h) ^ 2 / ofNat (fact 2)) = abs h * abs h
      have hf2 : ofNat (fact 2) = 2 := rfl
      rw [hf2, pow_two, div_eq_mul_inv, mul_comm (2 : R), mul_assoc, mul_comm (inv 2),
          mul_inv_cancel (ne_of_gt zero_lt_two), mul_one]
    have hbound_n : ∀ n : Nat, 1 ≤ n → abs (expSum h n - (1 + h)) ≤ abs h * abs h := fun n hn => by
      rw [← hsum1, ← hterm2]
      exact expSum_tail_le hN1 n hn
    -- Pass to limit as n → ∞
    exact Classical.byContradiction fun hnot => by
      have hgt : abs h * abs h < abs (exp h - (1 + h)) := Classical.byContradiction fun hn => hnot hn
      let η := abs (exp h - (1 + h)) - abs h * abs h
      rcases exp_tendsTo h η (sub_pos.mpr hgt) with ⟨M, hM⟩
      let k := Nat.max 1 M
      have hk := hM k (Nat.le_max_right _ _)
      have hsp : exp h - (1 + h) = (exp h - expSum h k) + (expSum h k - (1 + h)) := by
        rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, add_assoc, ← add_assoc (-expSum h k),
            neg_add_cancel, zero_add]
      have htri : abs (exp h - (1 + h)) ≤ abs (exp h - expSum h k) + abs (expSum h k - (1 + h)) := by
        rw [hsp]; exact abs_add_le _ _
      rw [abs_sub_comm (exp h) (expSum h k)] at htri
      have hlt_sum : abs (expSum h k - exp h) + abs (expSum h k - (1 + h)) <
          (abs (exp h - (1 + h)) - abs h * abs h) + abs h * abs h :=
        lt_of_lt_of_le (add_lt_add_right hk _) (add_le_add (le_refl _) (hbound_n k (Nat.le_max_left _ _)))
      rw [sub_add_cancel] at hlt_sum
      exact lt_irrefl _ (lt_of_le_of_lt htri hlt_sum)
  have hquot_eq : (exp (x + h) - exp x) / h - exp x = exp x * ((exp h - (1 + h)) / h) := by
    rw [exp_add]
    have h1 : exp x * exp h - exp x = exp x * (exp h - 1) := by
      rw [mul_sub, mul_one]
    rw [h1, div_eq_mul_inv, mul_assoc (exp x)]
    have h2 : exp x * ((exp h - 1) * inv h) - exp x = exp x * ((exp h - 1) * inv h - 1) := by
      rw [mul_sub, mul_one]
    rw [h2]
    congr 1
    rw [div_eq_mul_inv, sub_mul, sub_mul, one_mul, right_distrib, one_mul, mul_inv_cancel hh,
        sub_eq_add_neg (exp h * inv h) (inv h + 1), neg_add,
        sub_eq_add_neg (exp h * inv h - inv h) 1, sub_eq_add_neg (exp h * inv h) (inv h), add_assoc]
  rw [hquot_eq, abs_mul, abs_of_nonneg (le_of_lt hex), abs_div hh]
  have habs_h_pos : 0 < abs h := by
    rcases lt_trichotomy h 0 with hl | rfl | hg
    · rw [abs_of_neg hl]; exact neg_pos.mpr hl
    · exact False.elim (hh rfl)
    · rw [abs_of_nonneg (le_of_lt hg)]; exact hg
  have hdiv_le : abs (exp h - (1 + h)) / abs h ≤ abs h := by
    have := mul_le_mul_of_nonneg_right hexp_rem (le_of_lt (inv_pos habs_h_pos))
    rwa [mul_assoc, mul_inv_cancel (ne_of_gt habs_h_pos), mul_one] at this
  have hstep1 := mul_le_mul_of_nonneg_left hdiv_le (le_of_lt hex)
  have hstep2 := mul_lt_mul_of_pos_left h2 hex
  rw [mul_comm (exp x) (ε / exp x), div_mul_cancel (ne_of_gt hex)] at hstep2
  exact lt_of_le_of_lt hstep1 hstep2

-- Hyperbolic tangent: tanh x = (exp(2x) - 1) / (exp(2x) + 1)
noncomputable def tanh (x : R) : R := (exp (2 * x) - 1) / (exp (2 * x) + 1)

theorem exp_add_one_pos (x : R) : 0 < exp x + 1 :=
  lt_trans zero_lt_one (by have := add_lt_add_right (exp_pos x) (1 : R); rwa [zero_add] at this)

theorem tanh_zero : tanh 0 = 0 := by
  unfold tanh; rw [mul_zero, exp_zero, sub_self, div_eq_mul_inv, zero_mul]

theorem tanh_pos {x : R} (hx : 0 < x) : 0 < tanh x := by
  unfold tanh
  exact div_pos (sub_pos.mpr (exp_gt_one (mul_pos zero_lt_two hx))) (exp_add_one_pos (2 * x))

theorem tanh_lt_one (x : R) : tanh x < 1 := by
  unfold tanh
  have hden : 0 < exp (2 * x) + 1 := exp_add_one_pos (2 * x)
  have hlt : exp (2 * x) - 1 < exp (2 * x) + 1 := by
    have h1 : (-1 : R) < 1 := lt_trans (neg_lt_neg zero_lt_one |> fun h => by rwa [neg_zero] at h) zero_lt_one
    exact add_lt_add_left h1 (exp (2 * x))
  have hm := mul_lt_mul_of_pos_right hlt (inv_pos hden)
  rwa [mul_inv_cancel (ne_of_gt hden)] at hm

theorem tanh_strictMono {x y : R} (hxy : x < y) : tanh x < tanh y := by
  unfold tanh
  have hex : exp (2 * x) < exp (2 * y) := exp_strictMono (mul_lt_mul_of_pos_left hxy zero_lt_two)
  have hdx : 0 < exp (2 * x) + 1 := exp_add_one_pos (2 * x)
  have hdy : 0 < exp (2 * y) + 1 := exp_add_one_pos (2 * y)
  -- (ey - 1)/(ey + 1) - (ex - 1)/(ex + 1) = 2 * (ey - ex) / ((ey + 1)*(ex + 1)) > 0
  have hdiff : (exp (2 * y) - 1) / (exp (2 * y) + 1) - (exp (2 * x) - 1) / (exp (2 * x) + 1) =
      2 * (exp (2 * y) - exp (2 * x)) / ((exp (2 * y) + 1) * (exp (2 * x) + 1)) := by
    have hnum : (exp (2 * y) - 1) * (exp (2 * x) + 1) - (exp (2 * x) - 1) * (exp (2 * y) + 1) =
        2 * (exp (2 * y) - exp (2 * x)) := by
      rw [sub_mul, sub_mul, left_distrib, left_distrib (exp (2 * x)), mul_one, mul_one, one_mul, one_mul,
          mul_comm (exp (2 * x)) (exp (2 * y))]
      have h2eq : 2 * (exp (2 * y) - exp (2 * x)) = (exp (2 * y) - exp (2 * x)) + (exp (2 * y) - exp (2 * x)) := by
        have h11 : (2 : R) = 1 + 1 := by change ofNat 2 = ofNat 1 + ofNat 1; rw [← ofNat_add]
        calc 2 * (exp (2 * y) - exp (2 * x)) = (1 + 1) * (exp (2 * y) - exp (2 * x)) := by rw [h11]
          _ = 1 * (exp (2 * y) - exp (2 * x)) + 1 * (exp (2 * y) - exp (2 * x)) := right_distrib _ _ _
          _ = (exp (2 * y) - exp (2 * x)) + (exp (2 * y) - exp (2 * x)) := by rw [one_mul]
      rw [h2eq,
          sub_eq_add_neg (exp (2 * y) * exp (2 * x) + exp (2 * y)),
          sub_eq_add_neg (exp (2 * y) * exp (2 * x) + exp (2 * x)),
          sub_eq_add_neg (exp (2 * y) * exp (2 * x) + exp (2 * y) + -(exp (2 * x) + 1)),
          sub_eq_add_neg (exp (2 * y)), neg_add, neg_add, neg_add, neg_neg]
      have s1 : exp (2 * y) * exp (2 * x) + exp (2 * y) + (-exp (2 * x) + -1) =
          exp (2 * y) * exp (2 * x) + (exp (2 * y) + -exp (2 * x)) + -1 := by
        rw [add_assoc (exp (2 * y) * exp (2 * x)), ← add_assoc (exp (2 * y)), ← add_assoc]
      have s2 : -(exp (2 * y) * exp (2 * x)) + -exp (2 * x) + (exp (2 * y) + 1) =
          -(exp (2 * y) * exp (2 * x)) + (exp (2 * y) + -exp (2 * x)) + 1 := by
        rw [add_assoc (-(exp (2 * y) * exp (2 * x))), ← add_assoc (-exp (2 * x)),
            add_comm (-exp (2 * x)) (exp (2 * y)), ← add_assoc]
      rw [s1, s2]
      calc (exp (2 * y) * exp (2 * x) + (exp (2 * y) + -exp (2 * x)) + -1) +
          (-(exp (2 * y) * exp (2 * x)) + (exp (2 * y) + -exp (2 * x)) + 1)
          = ((exp (2 * y) * exp (2 * x) + (exp (2 * y) + -exp (2 * x))) +
             (-(exp (2 * y) * exp (2 * x)) + (exp (2 * y) + -exp (2 * x)))) + (-1 + 1) := by
            rw [add_assoc _ (-1), ← add_assoc (-1), add_comm (-1) (-(exp (2 * y) * exp (2 * x)) + (exp (2 * y) + -exp (2 * x))),
                add_assoc (-(exp (2 * y) * exp (2 * x)) + (exp (2 * y) + -exp (2 * x))), ← add_assoc]
        _ = (exp (2 * y) * exp (2 * x) + -(exp (2 * y) * exp (2 * x))) +
            ((exp (2 * y) + -exp (2 * x)) + (exp (2 * y) + -exp (2 * x))) := by
            rw [neg_add_cancel, add_zero, add_assoc (exp (2 * y) * exp (2 * x)),
                ← add_assoc (exp (2 * y) + -exp (2 * x)),
                add_comm (exp (2 * y) + -exp (2 * x)) (-(exp (2 * y) * exp (2 * x))),
                add_assoc (-(exp (2 * y) * exp (2 * x))), ← add_assoc (exp (2 * y) * exp (2 * x))]
        _ = (exp (2 * y) + -exp (2 * x)) + (exp (2 * y) + -exp (2 * x)) := by
            rw [add_neg_cancel, zero_add]
    rw [← hnum, div_eq_mul_inv (exp (2 * y) - 1), div_eq_mul_inv (exp (2 * x) - 1),
        div_eq_mul_inv _ ((exp (2 * y) + 1) * (exp (2 * x) + 1)),
        inv_mul_eq_mul_inv _ _ (ne_of_gt hdy) (ne_of_gt hdx),
        sub_mul ((exp (2 * y) - 1) * (exp (2 * x) + 1))]
    congr 1
    · rw [mul_assoc (exp (2 * y) - 1), ← mul_assoc (exp (2 * x) + 1),
          mul_comm (exp (2 * x) + 1), mul_assoc (inv (exp (2 * y) + 1)),
          mul_inv_cancel (ne_of_gt hdx), mul_one]
    · rw [mul_assoc (exp (2 * x) - 1), ← mul_assoc (exp (2 * y) + 1),
          mul_inv_cancel (ne_of_gt hdy), one_mul]
  exact sub_pos.mp (hdiff ▸ div_pos (mul_pos zero_lt_two (sub_pos.mpr hex)) (mul_pos hdy hdx))

theorem tanh_double (x : R) : tanh (2 * x) = 2 * tanh x / (1 + tanh x * tanh x) := by
  unfold tanh
  have he2 : exp (2 * (2 * x)) = exp (2 * x) * exp (2 * x) := by
    have h4 : 2 * (2 * x) = 2 * x + 2 * x := by
      have h11 : (2 : R) = 1 + 1 := by change ofNat 2 = ofNat 1 + ofNat 1; rw [← ofNat_add]
      calc 2 * (2 * x) = (1 + 1) * (2 * x) := by rw [h11]
        _ = 1 * (2 * x) + 1 * (2 * x) := right_distrib _ _ _
        _ = 2 * x + 2 * x := by rw [one_mul]
    rw [h4, exp_add]
  rw [he2]
  have hd : exp (2 * x) + 1 ≠ 0 := ne_of_gt (exp_add_one_pos (2 * x))
  have hd2 : exp (2 * x) * exp (2 * x) + 1 ≠ 0 := ne_of_gt (lt_trans zero_lt_one (by
    have := add_lt_add_right (mul_pos (exp_pos (2 * x)) (exp_pos (2 * x))) (1 : R); rwa [zero_add] at this))
  have h1t2 : 1 + (exp (2 * x) - 1) / (exp (2 * x) + 1) * ((exp (2 * x) - 1) / (exp (2 * x) + 1)) =
      2 * (exp (2 * x) * exp (2 * x) + 1) / ((exp (2 * x) + 1) * (exp (2 * x) + 1)) := by
    have hd_sq : (exp (2 * x) + 1) * (exp (2 * x) + 1) ≠ 0 :=
      ne_of_gt (mul_pos (exp_add_one_pos (2 * x)) (exp_add_one_pos (2 * x)))
    have hnum : (exp (2 * x) + 1) * (exp (2 * x) + 1) + (exp (2 * x) - 1) * (exp (2 * x) - 1) =
        2 * (exp (2 * x) * exp (2 * x) + 1) := by
      have h2eq : 2 * (exp (2 * x) * exp (2 * x) + 1) =
          (exp (2 * x) * exp (2 * x) + 1) + (exp (2 * x) * exp (2 * x) + 1) := by
        have h11 : (2 : R) = 1 + 1 := by change ofNat 2 = ofNat 1 + ofNat 1; rw [← ofNat_add]
        calc 2 * (exp (2 * x) * exp (2 * x) + 1) = (1 + 1) * (exp (2 * x) * exp (2 * x) + 1) := by rw [h11]
          _ = 1 * (exp (2 * x) * exp (2 * x) + 1) + 1 * (exp (2 * x) * exp (2 * x) + 1) := right_distrib _ _ _
          _ = (exp (2 * x) * exp (2 * x) + 1) + (exp (2 * x) * exp (2 * x) + 1) := by rw [one_mul]
      rw [h2eq, left_distrib, right_distrib, right_distrib, mul_one, one_mul,
          mul_sub, sub_mul, sub_mul, mul_one, one_mul, mul_one]
      have s1 : exp (2 * x) * exp (2 * x) + exp (2 * x) + (exp (2 * x) + 1) =
          (exp (2 * x) * exp (2 * x) + 1) + (exp (2 * x) + exp (2 * x)) := by
        rw [add_assoc (exp (2 * x) * exp (2 * x)), ← add_assoc (exp (2 * x)) (exp (2 * x)) 1,
            add_comm (exp (2 * x) + exp (2 * x)) 1, ← add_assoc]
      have s2 : exp (2 * x) * exp (2 * x) - exp (2 * x) - (exp (2 * x) - 1) =
          (exp (2 * x) * exp (2 * x) + 1) + -(exp (2 * x) + exp (2 * x)) := by
        rw [sub_eq_add_neg (exp (2 * x) * exp (2 * x) - exp (2 * x)),
            sub_eq_add_neg (exp (2 * x) * exp (2 * x)), sub_eq_add_neg (exp (2 * x)),
            neg_add, neg_neg, neg_add, add_assoc (exp (2 * x) * exp (2 * x)),
            ← add_assoc (-exp (2 * x)) (-exp (2 * x)) 1, add_comm (-exp (2 * x) + -exp (2 * x)) 1,
            ← add_assoc]
      rw [s1, s2, add_assoc (exp (2 * x) * exp (2 * x) + 1),
          ← add_assoc (exp (2 * x) + exp (2 * x)), add_comm (exp (2 * x) + exp (2 * x)) (exp (2 * x) * exp (2 * x) + 1),
          add_assoc (exp (2 * x) * exp (2 * x) + 1), add_neg_cancel, add_zero, ← add_assoc]
    rw [← hnum, div_eq_mul_inv _ ((exp (2 * x) + 1) * (exp (2 * x) + 1)),
        right_distrib ((exp (2 * x) + 1) * (exp (2 * x) + 1)), mul_inv_cancel hd_sq]
    congr 1
    rw [div_eq_mul_inv, inv_mul_eq_mul_inv _ _ hd hd]
    calc (exp (2 * x) - 1) * inv (exp (2 * x) + 1) * ((exp (2 * x) - 1) * inv (exp (2 * x) + 1))
        = (exp (2 * x) - 1) * (inv (exp (2 * x) + 1) * (exp (2 * x) - 1)) * inv (exp (2 * x) + 1) := by
          rw [mul_assoc (exp (2 * x) - 1), ← mul_assoc (inv (exp (2 * x) + 1)), ← mul_assoc (exp (2 * x) - 1)]
      _ = (exp (2 * x) - 1) * (exp (2 * x) - 1) * (inv (exp (2 * x) + 1) * inv (exp (2 * x) + 1)) := by
          rw [mul_comm (inv (exp (2 * x) + 1)), ← mul_assoc (exp (2 * x) - 1), mul_assoc]
  rw [h1t2]
  have h2ne : (2 : R) ≠ 0 := ne_of_gt zero_lt_two
  have hnum_eq : 2 * ((exp (2 * x) - 1) / (exp (2 * x) + 1)) =
      2 * (exp (2 * x) * exp (2 * x) - 1) / ((exp (2 * x) + 1) * (exp (2 * x) + 1)) := by
    rw [div_eq_mul_inv, div_eq_mul_inv, inv_mul_eq_mul_inv _ _ hd hd]
    have hd_sq : (exp (2 * x) - 1) * (exp (2 * x) + 1) = exp (2 * x) * exp (2 * x) - 1 := by
      rw [diff_sq, mul_one]
    rw [← hd_sq, mul_assoc 2, mul_assoc (exp (2 * x) - 1), ← mul_assoc (exp (2 * x) + 1),
        mul_inv_cancel hd, one_mul, ← mul_assoc 2]
  rw [hnum_eq]
  have hd_sq_ne : (exp (2 * x) + 1) * (exp (2 * x) + 1) ≠ 0 :=
    ne_of_gt (mul_pos (exp_add_one_pos (2 * x)) (exp_add_one_pos (2 * x)))
  have h2d2_ne : 2 * (exp (2 * x) * exp (2 * x) + 1) ≠ 0 :=
    ne_of_gt (mul_pos zero_lt_two (lt_trans zero_lt_one (by
      have := add_lt_add_right (mul_pos (exp_pos (2 * x)) (exp_pos (2 * x))) (1 : R); rwa [zero_add] at this)))
  have hinv_inv : ∀ z : R, z ≠ 0 → inv (inv z) = z := fun z hz => by
    have h1 := mul_inv_cancel (show inv z ≠ 0 from fun h => by
      have := mul_inv_cancel hz; rw [h, mul_zero] at this; exact lt_irrefl 0 (this ▸ zero_lt_one))
    have h2 := congrArg (z * ·) h1
    rw [← mul_assoc, mul_inv_cancel hz, one_mul, mul_one] at h2; exact h2
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
      inv_mul_eq_mul_inv _ _ h2d2_ne (show inv ((exp (2 * x) + 1) * (exp (2 * x) + 1)) ≠ 0 from fun h => by
        have := mul_inv_cancel hd_sq_ne; rw [h, mul_zero] at this; exact lt_irrefl 0 (this ▸ zero_lt_one)),
      hinv_inv _ hd_sq_ne, inv_mul_eq_mul_inv _ _ h2ne hd2]
  calc (exp (2 * x) * exp (2 * x) - 1) * inv (exp (2 * x) * exp (2 * x) + 1)
      = (2 * inv 2) * ((exp (2 * x) * exp (2 * x) - 1) * inv (exp (2 * x) * exp (2 * x) + 1)) *
        (inv ((exp (2 * x) + 1) * (exp (2 * x) + 1)) * ((exp (2 * x) + 1) * (exp (2 * x) + 1))) := by
        rw [mul_inv_cancel h2ne, one_mul, inv_mul_cancel hd_sq_ne, mul_one]
    _ = 2 * (exp (2 * x) * exp (2 * x) - 1) * inv ((exp (2 * x) + 1) * (exp (2 * x) + 1)) *
        (inv 2 * inv (exp (2 * x) * exp (2 * x) + 1) * ((exp (2 * x) + 1) * (exp (2 * x) + 1))) := by
        -- Purely commutative-associative rearrangement of 6 factors
        have rearrange : ∀ a b c d e f : R,
            (a * b) * (c * d) * (e * f) = a * c * e * (b * d * f) := fun a b c d e f => by
          calc (a * b) * (c * d) * (e * f)
              = a * (b * c) * d * (e * f) := by rw [mul_assoc a, ← mul_assoc b, ← mul_assoc a]
            _ = a * c * b * d * (e * f) := by rw [mul_comm b c, ← mul_assoc a]
            _ = a * c * (b * d) * e * f := by rw [mul_assoc (a * c), ← mul_assoc (a * c * (b * d))]
            _ = a * c * e * (b * d) * f := by rw [mul_assoc (a * c), mul_comm (b * d) e, ← mul_assoc (a * c)]
            _ = a * c * e * (b * d * f) := by rw [mul_assoc (a * c * e)]
        exact rearrange 2 (inv 2) (exp (2 * x) * exp (2 * x) - 1) (inv (exp (2 * x) * exp (2 * x) + 1))
          (inv ((exp (2 * x) + 1) * (exp (2 * x) + 1))) ((exp (2 * x) + 1) * (exp (2 * x) + 1))

theorem hasDerivAt_tanh (x : R) : HasDerivAt tanh (1 - tanh x * tanh x) x := by
  have h2x : HasDerivAt (fun t => 2 * t) 2 x := by
    have := hasDerivAt_mul (hasDerivAt_const 2 x) (hasDerivAt_id x)
    rwa [zero_mul, zero_add, mul_one] at this
  have he2x : HasDerivAt (fun t => exp (2 * t)) (exp (2 * x) * 2) x :=
    hasDerivAt_comp (hasDerivAt_exp (2 * x)) h2x
  have hnum : HasDerivAt (fun t => exp (2 * t) - 1) (exp (2 * x) * 2) x := by
    have := hasDerivAt_sub he2x (hasDerivAt_const 1 x); rwa [sub_zero] at this
  have hden : HasDerivAt (fun t => exp (2 * t) + 1) (exp (2 * x) * 2) x := by
    have := hasDerivAt_add he2x (hasDerivAt_const 1 x); rwa [add_zero] at this
  have hd_ne : exp (2 * x) + 1 ≠ 0 := ne_of_gt (exp_add_one_pos (2 * x))
  have hinv_den := hasDerivAt_inv hden hd_ne
  have hprod := hasDerivAt_mul hnum hinv_den
  have hd_eq : (exp (2 * x) * 2) * inv (exp (2 * x) + 1) +
      (exp (2 * x) - 1) * (-(exp (2 * x) * 2) / ((exp (2 * x) + 1) * (exp (2 * x) + 1))) =
      1 - tanh x * tanh x := by
    unfold tanh
    have hd_sq_ne : (exp (2 * x) + 1) * (exp (2 * x) + 1) ≠ 0 :=
      ne_of_gt (mul_pos (exp_add_one_pos (2 * x)) (exp_add_one_pos (2 * x)))
    -- Multiply both sides by (E+1)^2? Better: rewrite both as numerator / (E+1)^2!
    have hL : (exp (2 * x) * 2) * inv (exp (2 * x) + 1) +
        (exp (2 * x) - 1) * (-(exp (2 * x) * 2) / ((exp (2 * x) + 1) * (exp (2 * x) + 1))) =
        (4 * exp (2 * x)) * inv ((exp (2 * x) + 1) * (exp (2 * x) + 1)) := by
      have ht1 : (exp (2 * x) * 2) * inv (exp (2 * x) + 1) =
          (exp (2 * x) * 2 * (exp (2 * x) + 1)) * inv ((exp (2 * x) + 1) * (exp (2 * x) + 1)) := by
        rw [inv_mul_eq_mul_inv _ _ hd_ne hd_ne, mul_assoc (exp (2 * x) * 2),
            ← mul_assoc (exp (2 * x) + 1), mul_inv_cancel hd_ne, one_mul]
      rw [ht1, div_eq_mul_inv, ← mul_assoc, ← right_distrib]
      congr 1
      rw [mul_neg, ← sub_eq_add_neg, mul_comm (exp (2 * x) - 1), ← mul_sub]
      have hsub2 : (exp (2 * x) + 1) - (exp (2 * x) - 1) = 2 := by
        have h11 : (1 : R) + 1 = 2 := by change ofNat 1 + ofNat 1 = ofNat 2; rw [← ofNat_add]
        rw [sub_eq_add_neg (exp (2 * x) + 1), sub_eq_add_neg (exp (2 * x)), neg_add, neg_neg,
            add_assoc (exp (2 * x)), ← add_assoc 1 (-exp (2 * x)), add_comm 1 (-exp (2 * x)),
            add_assoc (-exp (2 * x)), ← add_assoc (exp (2 * x)), add_neg_cancel, zero_add, h11]
      have h22 : (2 : R) * 2 = 4 := by change ofNat 2 * ofNat 2 = ofNat 4; rw [← ofNat_mul]
      rw [hsub2, mul_assoc, h22, mul_comm]
    have hR : 1 - (exp (2 * x) - 1) / (exp (2 * x) + 1) * ((exp (2 * x) - 1) / (exp (2 * x) + 1)) =
        (4 * exp (2 * x)) * inv ((exp (2 * x) + 1) * (exp (2 * x) + 1)) := by
      have hnum_eq : (exp (2 * x) + 1) * (exp (2 * x) + 1) - (exp (2 * x) - 1) * (exp (2 * x) - 1) =
          4 * exp (2 * x) := by
        have h1 : (exp (2 * x) + 1) + (exp (2 * x) - 1) = 2 * exp (2 * x) := by
          have h2e : 2 * exp (2 * x) = exp (2 * x) + exp (2 * x) := by
            have h11 : (2 : R) = 1 + 1 := by change ofNat 2 = ofNat 1 + ofNat 1; rw [← ofNat_add]
            calc 2 * exp (2 * x) = (1 + 1) * exp (2 * x) := by rw [h11]
              _ = 1 * exp (2 * x) + 1 * exp (2 * x) := right_distrib _ _ _
              _ = exp (2 * x) + exp (2 * x) := by rw [one_mul]
          rw [h2e, sub_eq_add_neg, add_assoc (exp (2 * x)), ← add_assoc 1,
              add_comm 1 (exp (2 * x)), add_assoc (exp (2 * x)), add_neg_cancel, add_zero]
        have h2 : (exp (2 * x) + 1) - (exp (2 * x) - 1) = 2 := by
          have h11 : (1 : R) + 1 = 2 := by change ofNat 1 + ofNat 1 = ofNat 2; rw [← ofNat_add]
          rw [sub_eq_add_neg (exp (2 * x) + 1), sub_eq_add_neg (exp (2 * x)), neg_add, neg_neg,
              add_assoc (exp (2 * x)), ← add_assoc 1 (-exp (2 * x)), add_comm 1 (-exp (2 * x)),
              add_assoc (-exp (2 * x)), ← add_assoc (exp (2 * x)), add_neg_cancel, zero_add, h11]
        have h22 : (2 : R) * 2 = 4 := by change ofNat 2 * ofNat 2 = ofNat 4; rw [← ofNat_mul]
        rw [← diff_sq, h1, h2, ← mul_assoc, h22]
      rw [← hnum_eq, sub_mul, mul_inv_cancel hd_sq_ne]
      congr 1
      rw [div_eq_mul_inv, inv_mul_eq_mul_inv _ _ hd_ne hd_ne]
      calc (exp (2 * x) - 1) * inv (exp (2 * x) + 1) * ((exp (2 * x) - 1) * inv (exp (2 * x) + 1))
          = (exp (2 * x) - 1) * (inv (exp (2 * x) + 1) * (exp (2 * x) - 1)) * inv (exp (2 * x) + 1) := by
            rw [mul_assoc (exp (2 * x) - 1), ← mul_assoc (inv (exp (2 * x) + 1)), ← mul_assoc (exp (2 * x) - 1)]
        _ = (exp (2 * x) - 1) * (exp (2 * x) - 1) * (inv (exp (2 * x) + 1) * inv (exp (2 * x) + 1)) := by
            rw [mul_comm (inv (exp (2 * x) + 1)), ← mul_assoc (exp (2 * x) - 1), mul_assoc]
    rw [hL, hR]
  rw [hd_eq] at hprod
  exact hprod

theorem tanh_lt_self {x : R} (hx : 0 < x) : tanh x < x := by
  -- Apply strict_mono_of_pos_deriv to h(t) = t - tanh t on [ε, x] for ε = x / 2?
  -- Even simpler: on [0, x], h'(t) = (tanh t)^2 ≥ 0, wait: at t=0, h'(0) = 0, so we need > 0!
  -- Actually: for any δ > 0, (t + δ*t - tanh t)' = δ + (tanh t)^2 > 0 on [0, x]!
  -- So x + δ*x - tanh x > 0 for all δ > 0 => tanh x ≤ x; and on [x/2, x], h'(t) = (tanh t)^2 > 0 => h(x/2) < h(x)!
  have hle : ∀ y : R, 0 ≤ y → tanh y ≤ y := by
    intro y hy
    rcases le_iff_lt_or_eq.mp hy with hypos | rfl
    · exact Classical.byContradiction fun hnot => by
        have hlt : y < tanh y := Classical.byContradiction fun hn => hnot hn
        let δ := (tanh y - y) / y
        have hδ : 0 < δ := div_pos (sub_pos.mpr hlt) hypos
        have hmono := strict_mono_of_pos_deriv (f := fun t => (1 + δ) * t - tanh t) hypos fun t _ _ => by
          refine ⟨(1 + δ) - (1 - tanh t * tanh t), ?_, ?_⟩
          · have h1 := hasDerivAt_mul (hasDerivAt_const (1 + δ) t) (hasDerivAt_id t)
            rw [zero_mul, zero_add, mul_one] at h1
            exact hasDerivAt_sub h1 (hasDerivAt_tanh t)
          · have hsq : 0 ≤ tanh t * tanh t := by
              rcases lt_trichotomy (tanh t) 0 with hl | heq | hg
              · exact le_of_lt (by have := mul_pos (neg_pos.mpr hl) (neg_pos.mpr hl); rwa [neg_mul, mul_neg, neg_neg] at this)
              · rw [heq, zero_mul]; exact le_refl 0
              · exact le_of_lt (mul_pos hg hg)
            have heq : (1 + δ) - (1 - tanh t * tanh t) = δ + tanh t * tanh t := by
              rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, add_assoc 1 δ,
                  add_comm δ, ← add_assoc 1, ← add_assoc 1 (-1), add_neg_cancel, zero_add, add_comm]
            rw [heq]
            have := add_le_add (le_refl δ) hsq; rw [add_zero] at this; exact lt_of_lt_of_le hδ this
        rw [mul_zero, tanh_zero, sub_self, right_distrib, one_mul,
            div_mul_cancel (ne_of_gt hypos), add_sub_self, sub_self] at hmono
        exact lt_irrefl 0 hmono
    · rw [tanh_zero]; exact le_refl 0
  have h1 : x / 2 - tanh (x / 2) < x - tanh x := by
    have hlt2 : x / 2 < x := by
      have := add_lt_add_left (half_pos hx) (x / 2); rwa [add_zero, half_add_half] at this
    exact strict_mono_of_pos_deriv (f := fun t => t - tanh t) hlt2 fun t ht _ => by
      refine ⟨1 - (1 - tanh t * tanh t), hasDerivAt_sub (hasDerivAt_id t) (hasDerivAt_tanh t), ?_⟩
      have heq : 1 - (1 - tanh t * tanh t) = tanh t * tanh t := by
        rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, ← add_assoc, add_neg_cancel, zero_add]
      rw [heq]
      have ht_pos : 0 < t := lt_of_lt_of_le (half_pos hx) ht
      exact mul_pos (tanh_pos ht_pos) (tanh_pos ht_pos)
  have h0 : 0 ≤ x / 2 - tanh (x / 2) := by
    have := hle (x / 2) (le_of_lt (half_pos hx))
    rcases le_iff_lt_or_eq.mp this with hl | heq
    · exact le_of_lt (sub_pos.mpr hl)
    · rw [heq, sub_self]; exact le_refl 0
  exact sub_pos.mp (lt_of_le_of_lt h0 h1)

theorem tanh_triple (x : R) :
    tanh (3 * x) = (3 * tanh x + tanh x * tanh x * tanh x) / (1 + 3 * (tanh x * tanh x)) := by
  unfold tanh
  have hE3 : exp (2 * (3 * x)) = exp (2 * x) * exp (2 * x) * exp (2 * x) := by
    have h6 : 2 * (3 * x) = (2 * x + 2 * x) + 2 * x := by
      have h3 : (3 : R) = (1 + 1) + 1 := by
        change ofNat 3 = (ofNat 1 + ofNat 1) + ofNat 1; rw [← ofNat_add, ← ofNat_add]
      calc 2 * (3 * x) = 2 * (((1 + 1) + 1) * x) := by rw [h3]
        _ = 2 * ((x + x) + x) := by rw [right_distrib, right_distrib, one_mul]
        _ = (2 * x + 2 * x) + 2 * x := by rw [left_distrib, left_distrib]
    rw [h6, exp_add, exp_add]
  rw [hE3]
  have hE_pos : 0 < exp (2 * x) := exp_pos (2 * x)
  generalize exp (2 * x) = E at hE_pos ⊢
  have hd_pos : 0 < E + 1 := lt_trans zero_lt_one (by have := add_lt_add_right hE_pos (1 : R); rwa [zero_add] at this)
  have hd : E + 1 ≠ 0 := ne_of_gt hd_pos
  have hd3 : (E + 1) * ((E + 1) * (E + 1)) ≠ 0 :=
    ne_of_gt (mul_pos hd_pos (mul_pos hd_pos hd_pos))
  have hE3p1 : E * E * E + 1 ≠ 0 := ne_of_gt (lt_trans zero_lt_one (by
    have := add_lt_add_right (mul_pos (mul_pos hE_pos hE_pos) hE_pos) (1 : R); rwa [zero_add] at this))
  have ht_mul : (E - 1) / (E + 1) * (E + 1) = E - 1 := div_mul_cancel hd
  generalize (E - 1) / (E + 1) = t at ht_mul ⊢
  have hnum_clear : (3 * t + t * t * t) * ((E + 1) * ((E + 1) * (E + 1))) = 4 * (E * E * E - 1) := by
    have hL : (3 * t + t * t * t) * ((E + 1) * ((E + 1) * (E + 1))) =
        3 * (E - 1) * ((E + 1) * (E + 1)) + (E - 1) * ((E - 1) * (E - 1)) := by
      rw [right_distrib]
      congr 1
      · rw [mul_assoc 3 t, ← mul_assoc t (E + 1), ht_mul, ← mul_assoc 3]
      · calc t * t * t * ((E + 1) * ((E + 1) * (E + 1)))
            = (t * (E + 1)) * ((t * (E + 1)) * (t * (E + 1))) := by
              -- 6-factor rearrangement
              rw [mul_assoc (t * t), ← mul_assoc t (E + 1), ht_mul,
                  mul_comm (E - 1) ((E + 1) * (E + 1)), ← mul_assoc (t * t),
                  mul_assoc t t, ← mul_assoc t (E + 1), ht_mul,
                  mul_comm (E - 1) (E + 1), ← mul_assoc t (E + 1), ht_mul,
                  mul_assoc (E - 1)]
          _ = (E - 1) * ((E - 1) * (E - 1)) := by rw [ht_mul]
    rw [hL]
    have hfac : 3 * (E - 1) * ((E + 1) * (E + 1)) + (E - 1) * ((E - 1) * (E - 1)) =
        (E - 1) * (3 * ((E + 1) * (E + 1)) + (E - 1) * (E - 1)) := by
      rw [mul_comm 3 (E - 1), mul_assoc (E - 1) 3, ← left_distrib]
    rw [hfac]
    -- 3*(E+1)^2 + (E-1)^2 = 4*(E^2 + E + 1)
    have hmid : 3 * ((E + 1) * (E + 1)) + (E - 1) * (E - 1) = 4 * (E * E + E + 1) := by
      have hsq1 : (E + 1) * (E + 1) = E * E + 2 * E + 1 := by
        have h2e : 2 * E = E + E := by
          have h11 : (2 : R) = 1 + 1 := by change ofNat 2 = ofNat 1 + ofNat 1; rw [← ofNat_add]
          calc 2 * E = (1 + 1) * E := by rw [h11]
            _ = 1 * E + 1 * E := right_distrib _ _ _
            _ = E + E := by rw [one_mul]
        rw [left_distrib, right_distrib, right_distrib, mul_one, one_mul, mul_one, h2e,
            ← add_assoc (E * E + E), add_assoc (E * E) E E]
      have hsq2 : (E - 1) * (E - 1) = E * E - 2 * E + 1 := by
        have h2e : 2 * E = E + E := by
          have h11 : (2 : R) = 1 + 1 := by change ofNat 2 = ofNat 1 + ofNat 1; rw [← ofNat_add]
          calc 2 * E = (1 + 1) * E := by rw [h11]
            _ = 1 * E + 1 * E := right_distrib _ _ _
            _ = E + E := by rw [one_mul]
        rw [mul_sub, sub_mul, sub_mul, mul_one, one_mul, mul_one, h2e,
            sub_eq_add_neg (E * E - E), sub_eq_add_neg (E * E), sub_eq_add_neg E,
            neg_add, neg_neg, sub_eq_add_neg (E * E), neg_add,
            add_assoc (E * E), ← add_assoc (-E) (-E) 1, ← add_assoc (E * E)]
      rw [hsq1, hsq2]
      -- 3*(E^2 + 2E + 1) + (E^2 - 2E + 1) = 4*(E^2 + E + 1)
      have h31 : (3 : R) + 1 = 4 := by change ofNat 3 + ofNat 1 = ofNat 4; rw [← ofNat_add]
      have h32 : (3 : R) * 2 = 4 + 2 := by
        change ofNat 3 * ofNat 2 = ofNat 4 + ofNat 2; rw [← ofNat_mul, ← ofNat_add]
      rw [left_distrib 3, left_distrib 3, mul_one, ← mul_assoc 3 2, h32, right_distrib 4 2]
      -- Simplify (3*E^2 + (4*E + 2*E) + 3) + (E^2 - 2*E + 1) = 4*E^2 + 4*E + 4
      have hcancel : (3 * (E * E) + (4 * E + 2 * E) + 3) + (E * E - 2 * E + 1) =
          (3 * (E * E) + E * E) + 4 * E + (3 + 1) := by
        have hA : 3 * (E * E) + (4 * E + 2 * E) + 3 = (3 * (E * E) + 4 * E + 3) + 2 * E := by
          rw [← add_assoc (3 * (E * E)), add_assoc (3 * (E * E) + 4 * E),
              add_comm (2 * E) 3, ← add_assoc]
        have hB : E * E - 2 * E + 1 = (E * E + 1) + -(2 * E) := by
          rw [sub_eq_add_neg, add_assoc (E * E), add_comm (-(2 * E)) 1, ← add_assoc]
        rw [hA, hB, add_assoc (3 * (E * E) + 4 * E + 3),
            ← add_assoc (2 * E), add_comm (2 * E) (E * E + 1),
            add_assoc (E * E + 1), add_neg_cancel, add_zero]
        -- (3*E^2 + 4*E + 3) + (E^2 + 1) = (3*E^2 + E^2) + 4*E + (3 + 1)
        rw [add_assoc (3 * (E * E) + 4 * E), ← add_assoc 3 (E * E) 1,
            add_comm 3 (E * E), add_assoc (E * E) 3 1, ← add_assoc (3 * (E * E) + 4 * E),
            add_assoc (3 * (E * E)), add_comm (4 * E) (E * E), ← add_assoc (3 * (E * E))]
      have h3e : 3 * (E * E) + E * E = 4 * (E * E) := by
        calc 3 * (E * E) + E * E = 3 * (E * E) + 1 * (E * E) := by rw [one_mul]
          _ = (3 + 1) * (E * E) := (right_distrib _ _ _).symm
          _ = 4 * (E * E) := by rw [h31]
      rw [hcancel, h3e, h31, left_distrib 4, left_distrib 4, mul_one]
    rw [hmid, mul_comm (E - 1), mul_assoc 4, mul_comm (E * E + E + 1)]
    congr 1
    rw [sub_mul, one_mul, left_distrib, left_distrib, mul_one,
        sub_eq_add_neg (E * (E * E) + E * E + E), neg_add, neg_add,
        add_assoc (E * (E * E) + E * E), ← add_assoc E,
        add_comm E (-(E * E) + -E), add_assoc (-(E * E)) (-E) E, neg_add_cancel, add_zero,
        add_assoc (E * (E * E)), ← add_assoc (E * E), add_neg_cancel, zero_add,
        ← mul_assoc E E E]; rfl
  have hden_clear : (1 + 3 * (t * t)) * ((E + 1) * ((E + 1) * (E + 1))) = 4 * (E * E * E + 1) := by
    have hL : (1 + 3 * (t * t)) * ((E + 1) * ((E + 1) * (E + 1))) =
        (E + 1) * ((E + 1) * (E + 1)) + 3 * ((E - 1) * (E - 1)) * (E + 1) := by
      rw [right_distrib, one_mul]
      congr 1
      calc 3 * (t * t) * ((E + 1) * ((E + 1) * (E + 1)))
          = 3 * ((t * (E + 1)) * (t * (E + 1))) * (E + 1) := by
            rw [mul_assoc 3 (t * t), mul_assoc t t, ← mul_assoc t (E + 1), ht_mul,
                mul_comm (E - 1) ((E + 1) * (E + 1)), ← mul_assoc t,
                ← mul_assoc t (E + 1), ht_mul, mul_assoc (E - 1) (E + 1),
                mul_comm (E + 1) (E - 1), ← mul_assoc (E - 1), ← mul_assoc 3]
        _ = 3 * ((E - 1) * (E - 1)) * (E + 1) := by rw [ht_mul]
    rw [hL]
    have hfac : (E + 1) * ((E + 1) * (E + 1)) + 3 * ((E - 1) * (E - 1)) * (E + 1) =
        (E + 1) * ((E + 1) * (E + 1) + 3 * ((E - 1) * (E - 1))) := by
      rw [mul_comm (3 * ((E - 1) * (E - 1))) (E + 1), ← left_distrib]
    rw [hfac]
    have hmid : (E + 1) * (E + 1) + 3 * ((E - 1) * (E - 1)) = 4 * (E * E - E + 1) := by
      have hsq1 : (E + 1) * (E + 1) = E * E + 2 * E + 1 := by
        have h2e : 2 * E = E + E := by
          have h11 : (2 : R) = 1 + 1 := by change ofNat 2 = ofNat 1 + ofNat 1; rw [← ofNat_add]
          calc 2 * E = (1 + 1) * E := by rw [h11]
            _ = 1 * E + 1 * E := right_distrib _ _ _
            _ = E + E := by rw [one_mul]
        rw [left_distrib, right_distrib, right_distrib, mul_one, one_mul, mul_one, h2e,
            ← add_assoc (E * E + E), add_assoc (E * E) E E]
      have hsq2 : (E - 1) * (E - 1) = E * E - 2 * E + 1 := by
        have h2e : 2 * E = E + E := by
          have h11 : (2 : R) = 1 + 1 := by change ofNat 2 = ofNat 1 + ofNat 1; rw [← ofNat_add]
          calc 2 * E = (1 + 1) * E := by rw [h11]
            _ = 1 * E + 1 * E := right_distrib _ _ _
            _ = E + E := by rw [one_mul]
        rw [mul_sub, sub_mul, sub_mul, mul_one, one_mul, mul_one, h2e,
            sub_eq_add_neg (E * E - E), sub_eq_add_neg (E * E), sub_eq_add_neg E,
            neg_add, neg_neg, sub_eq_add_neg (E * E), neg_add,
            add_assoc (E * E), ← add_assoc (-E) (-E) 1, ← add_assoc (E * E)]
      rw [hsq1, hsq2]
      have h13 : (1 : R) + 3 = 4 := by change ofNat 1 + ofNat 3 = ofNat 4; rw [← ofNat_add]
      have h32 : (3 : R) * 2 = 4 + 2 := by
        change ofNat 3 * ofNat 2 = ofNat 4 + ofNat 2; rw [← ofNat_mul, ← ofNat_add]
      rw [left_distrib 3, mul_sub 3, mul_one, ← mul_assoc 3 2, h32, right_distrib 4 2]
      have hcancel : (E * E + 2 * E + 1) + (3 * (E * E) - (4 * E + 2 * E) + 3) =
          (E * E + 3 * (E * E)) - 4 * E + (1 + 3) := by
        have hA : E * E + 2 * E + 1 = (E * E + 1) + 2 * E := by
          rw [add_assoc (E * E), add_comm (2 * E) 1, ← add_assoc]
        have hB : 3 * (E * E) - (4 * E + 2 * E) + 3 = (3 * (E * E) - 4 * E + 3) + -(2 * E) := by
          rw [sub_eq_add_neg (3 * (E * E)), neg_add, ← add_assoc (3 * (E * E)),
              add_assoc (3 * (E * E) + -(4 * E)), add_comm (-(2 * E)) 3, ← add_assoc]; rfl
        rw [hA, hB, add_assoc (E * E + 1), ← add_assoc (2 * E),
            add_comm (2 * E) (3 * (E * E) - 4 * E + 3), add_assoc (3 * (E * E) - 4 * E + 3),
            add_neg_cancel, add_zero]
        rw [add_assoc (E * E) 1, ← add_assoc 1 (3 * (E * E) - 4 * E),
            add_comm 1 (3 * (E * E) - 4 * E), add_assoc (3 * (E * E) - 4 * E) 1 3,
            ← add_assoc (E * E), sub_eq_add_neg (3 * (E * E)), ← add_assoc (E * E)]; rfl
      have h1e : E * E + 3 * (E * E) = 4 * (E * E) := by
        calc E * E + 3 * (E * E) = 1 * (E * E) + 3 * (E * E) := by rw [one_mul]
          _ = (1 + 3) * (E * E) := (right_distrib _ _ _).symm
          _ = 4 * (E * E) := by rw [h13]
      rw [hcancel, h1e, h13, left_distrib 4, mul_sub 4, mul_one]
    rw [hmid, mul_comm (E + 1), mul_assoc 4, mul_comm (E * E - E + 1)]
    congr 1
    rw [right_distrib, one_mul, left_distrib, mul_sub, mul_one,
        sub_eq_add_neg (E * (E * E)), sub_eq_add_neg (E * E),
        add_assoc (E * (E * E) + -(E * E)), ← add_assoc E,
        add_comm E (E * E + -E), add_assoc (E * E) (-E) E, neg_add_cancel, add_zero,
        add_assoc (E * (E * E)), ← add_assoc (-(E * E)), neg_add_cancel, zero_add,
        ← mul_assoc E E E]
  have hden_pos : 0 < 1 + 3 * (t * t) := by
    have ht2_nn : 0 ≤ t * t := by
      rcases lt_trichotomy t 0 with hl | heq | hg
      · exact le_of_lt (by have := mul_pos (neg_pos.mpr hl) (neg_pos.mpr hl); rwa [neg_mul, mul_neg, neg_neg] at this)
      · rw [heq, zero_mul]; exact le_refl 0
      · exact le_of_lt (mul_pos hg hg)
    have h3t2 : 0 ≤ 3 * (t * t) := mul_nonneg (le_of_lt (ofNat_pos (by decide))) ht2_nn
    have := add_le_add (le_refl (1 : R)) h3t2; rw [add_zero] at this
    exact lt_of_lt_of_le zero_lt_one this
  -- (E^3 - 1) / (E^3 + 1) = (3*t + t^3) / (1 + 3*t^2)
  -- Check by cross-multiplication!
  have h4ne : (4 : R) ≠ 0 := ne_of_gt (ofNat_pos (by decide))
  have hcross : (E * E * E - 1) * (1 + 3 * (t * t)) = (3 * t + t * t * t) * (E * E * E + 1) := by
    have hmul : 4 * ((E * E * E - 1) * (1 + 3 * (t * t))) * ((E + 1) * ((E + 1) * (E + 1))) =
        4 * ((3 * t + t * t * t) * (E * E * E + 1)) * ((E + 1) * ((E + 1) * (E + 1))) := by
      calc 4 * ((E * E * E - 1) * (1 + 3 * (t * t))) * ((E + 1) * ((E + 1) * (E + 1)))
          = (4 * (E * E * E - 1)) * ((1 + 3 * (t * t)) * ((E + 1) * ((E + 1) * (E + 1)))) := by
            rw [← mul_assoc 4 (E * E * E - 1), mul_assoc (4 * (E * E * E - 1))]
        _ = ((3 * t + t * t * t) * ((E + 1) * ((E + 1) * (E + 1)))) * (4 * (E * E * E + 1)) := by
            rw [← hnum_clear, hden_clear]
        _ = 4 * ((3 * t + t * t * t) * (E * E * E + 1)) * ((E + 1) * ((E + 1) * (E + 1))) := by
            have r4 : ∀ a b c d : R, (a * b) * (c * d) = c * (a * d) * b := fun a b c d => by
              calc (a * b) * (c * d) = (c * d) * (a * b) := mul_comm _ _
                _ = c * (d * (a * b)) := mul_assoc _ _ _
                _ = c * (a * (d * b)) := by rw [← mul_assoc d a b, mul_comm d a, mul_assoc a d b]
                _ = c * ((a * d) * b) := by rw [mul_assoc a d b]
                _ = c * (a * d) * b := (mul_assoc _ _ _).symm
            exact r4 (3 * t + t * t * t) ((E + 1) * ((E + 1) * (E + 1))) 4 (E * E * E + 1)
    have h1 := congrArg (· * inv ((E + 1) * ((E + 1) * (E + 1)))) hmul
    rw [mul_assoc (4 * ((E * E * E - 1) * (1 + 3 * (t * t)))), mul_inv_cancel hd3, mul_one,
        mul_assoc (4 * ((3 * t + t * t * t) * (E * E * E + 1))), mul_inv_cancel hd3, mul_one] at h1
    have h2 := congrArg (inv 4 * ·) h1
    rw [← mul_assoc (inv 4) 4, inv_mul_cancel h4ne, one_mul, ← mul_assoc (inv 4) 4, inv_mul_cancel h4ne, one_mul] at h2
    exact h2
  have hfin := congrArg (· * (inv (E * E * E + 1) * inv (1 + 3 * (t * t)))) hcross
  have hL : (E * E * E - 1) * (1 + 3 * (t * t)) * (inv (E * E * E + 1) * inv (1 + 3 * (t * t))) =
      (E * E * E - 1) / (E * E * E + 1) := by
    rw [mul_assoc (E * E * E - 1), ← mul_assoc (1 + 3 * (t * t)),
        mul_comm (1 + 3 * (t * t)) (inv (E * E * E + 1)), mul_assoc (inv (E * E * E + 1)),
        mul_inv_cancel (ne_of_gt hden_pos), mul_one]; rfl
  have hR : (3 * t + t * t * t) * (E * E * E + 1) * (inv (E * E * E + 1) * inv (1 + 3 * (t * t))) =
      (3 * t + t * t * t) / (1 + 3 * (t * t)) := by
    rw [mul_assoc (3 * t + t * t * t), ← mul_assoc (E * E * E + 1),
        mul_inv_cancel hE3p1, one_mul]; rfl
  rw [hL, hR] at hfin
  exact hfin

end R

-- ============================================================================
-- SECTION 6: RESOLUTION OF REMARK 6.3 OF EHRNSTRÖM–WAHLÉN (2019)
-- ============================================================================

/-- The Whitham dispersion symbol `m(ξ) = √(tanh(ξ)/ξ)` for `ξ ≠ 0`, `m(0) = 1`. -/
noncomputable def whithamM (ξ : R) : R :=
  if ξ = 0 then 1 else R.sqrt (R.tanh ξ / ξ)

/-- The quadratic bifurcation coefficient `μ₂(ξ)` from Ehrnström–Wahlén (2019, eq. (6.8)). -/
noncomputable def mu2 (ξ : R) : R :=
  1 / (whithamM ξ - 1) + 1 / (2 * (whithamM ξ - whithamM (2 * ξ)))

/-- The quartic bifurcation coefficient `μ₄(ξ)` from Ehrnström–Wahlén (2019, Section 6). -/
noncomputable def mu4 (ξ : R) : R :=
  1 / (2 * (1 - whithamM ξ) * (1 - whithamM ξ)) *
    (1 / (1 - whithamM ξ) + 1 / (whithamM (2 * ξ) - whithamM ξ)) -
  1 / (4 * (whithamM (2 * ξ) - whithamM ξ) * (whithamM (2 * ξ) - whithamM ξ)) *
    (1 / (1 - whithamM ξ) + 3 / (whithamM (3 * ξ) - whithamM ξ)) +
  1 / (4 * (whithamM (2 * ξ) - whithamM ξ) * (whithamM (2 * ξ) - whithamM ξ) * (whithamM (2 * ξ) - whithamM ξ))

/-- The auxiliary function `G(ξ) = tanh(ξ) * (3 - 2 / √(1 + tanh²(ξ)))² - ξ`,
    whose sign is opposite to `μ₂(ξ)` on `(0, ∞)`. -/
noncomputable def G (ξ : R) : R :=
  R.tanh ξ * ((3 - 2 / R.sqrt (1 + R.tanh ξ * R.tanh ξ)) * (3 - 2 / R.sqrt (1 + R.tanh ξ * R.tanh ξ))) - ξ

/-- The quintic polynomial `P(u) = 9u⁵ + 54u⁴ + 114u³ + 84u² - 11u - 10` governing `G'(ξ)`. -/
def P (u : R) : R :=
  9 * u ^ (5 : Nat) + 54 * u ^ (4 : Nat) + 114 * u ^ (3 : Nat) + 84 * u ^ (2 : Nat) - 11 * u - 10

theorem whithamM_pos {ξ : R} (hξ : 0 < ξ) : 0 < whithamM ξ := by
  unfold whithamM
  have hne : ξ ≠ 0 := R.ne_of_gt hξ
  simp only [hne, ↓reduceIte]
  exact R.sqrt_pos (R.div_pos (R.tanh_pos hξ) hξ)

theorem whithamM_lt_one {ξ : R} (hξ : 0 < ξ) : whithamM ξ < 1 := by
  unfold whithamM
  have hne : ξ ≠ 0 := R.ne_of_gt hξ
  simp only [hne, ↓reduceIte]
  have hlt : R.tanh ξ / ξ < 1 := by
    have := R.mul_lt_mul_of_pos_right (R.tanh_lt_self hξ) (R.inv_pos hξ)
    rwa [R.mul_inv_cancel hne] at this
  have hsq1 : R.sqrt 1 = 1 := R.sqrt_unique (R.le_of_lt R.zero_lt_one) (R.mul_one 1)
  rw [← hsq1]
  exact R.sqrt_strictMono (R.le_of_lt (R.div_pos (R.tanh_pos hξ) hξ)) hlt

theorem whithamM_double {ξ : R} (hξ : 0 < ξ) :
    whithamM (2 * ξ) = whithamM ξ / R.sqrt (1 + R.tanh ξ * R.tanh ξ) := by
  unfold whithamM
  have hne : ξ ≠ 0 := R.ne_of_gt hξ
  have h2ne : 2 * ξ ≠ 0 := R.ne_of_gt (R.mul_pos R.zero_lt_two hξ)
  simp only [hne, h2ne, ↓reduceIte]
  have ht2 : 0 < 1 + R.tanh ξ * R.tanh ξ :=
    R.lt_trans R.zero_lt_one (by
      have := R.add_lt_add_left (R.mul_pos (R.tanh_pos hξ) (R.tanh_pos hξ)) (1 : R)
      rwa [R.add_zero] at this)
  rw [← R.sqrt_div (R.le_of_lt (R.div_pos (R.tanh_pos hξ) hξ)) ht2]
  congr 1
  rw [R.tanh_double]
  -- (2 * t / (1 + t^2)) / (2 * ξ) = (t / ξ) / (1 + t^2)
  rw [R.div_eq_mul_inv, R.div_eq_mul_inv, R.div_eq_mul_inv, R.div_eq_mul_inv,
      R.inv_mul_eq_mul_inv 2 ξ (R.ne_of_gt R.zero_lt_two) hne]
  calc 2 * R.tanh ξ * R.inv (1 + R.tanh ξ * R.tanh ξ) * (R.inv 2 * R.inv ξ)
      = (2 * R.inv 2) * (R.tanh ξ * R.inv ξ) * R.inv (1 + R.tanh ξ * R.tanh ξ) := by
        have r6 : ∀ a b c d e : R, a * b * c * (d * e) = (a * d) * (b * e) * c := fun a b c d e => by
          calc a * b * c * (d * e) = a * b * (c * (d * e)) := R.mul_assoc _ _ _
            _ = a * b * ((d * e) * c) := by rw [R.mul_comm c]
            _ = a * b * (d * e) * c := (R.mul_assoc _ _ _).symm
            _ = (a * (b * d) * e) * c := by rw [R.mul_assoc a b, ← R.mul_assoc b d e, ← R.mul_assoc a (b * d) e]
            _ = (a * (d * b) * e) * c := by rw [R.mul_comm b d]
            _ = (a * d) * (b * e) * c := by rw [← R.mul_assoc a d b, R.mul_assoc (a * d) b e]
        exact r6 2 (R.tanh ξ) (R.inv (1 + R.tanh ξ * R.tanh ξ)) (R.inv 2) (R.inv ξ)
    _ = R.tanh ξ * R.inv ξ * R.inv (1 + R.tanh ξ * R.tanh ξ) := by
        rw [R.mul_inv_cancel (R.ne_of_gt R.zero_lt_two), R.one_mul]

theorem whithamM_double_lt {ξ : R} (hξ : 0 < ξ) : whithamM (2 * ξ) < whithamM ξ := by
  rw [whithamM_double hξ]
  have hs_gt : 1 < R.sqrt (1 + R.tanh ξ * R.tanh ξ) := by
    have hsq1 : R.sqrt 1 = 1 := R.sqrt_unique (R.le_of_lt R.zero_lt_one) (R.mul_one 1)
    have hlt := R.sqrt_strictMono (R.le_of_lt R.zero_lt_one) (show 1 < 1 + R.tanh ξ * R.tanh ξ from by
      have := R.add_lt_add_left (R.mul_pos (R.tanh_pos hξ) (R.tanh_pos hξ)) (1 : R)
      rwa [R.add_zero] at this)
    rwa [hsq1] at hlt
  have hinv_lt : R.inv (R.sqrt (1 + R.tanh ξ * R.tanh ξ)) < 1 := by
    have := R.inv_lt_inv R.zero_lt_one hs_gt
    have h1 : R.inv (1 : R) = 1 := by
      have h := R.mul_inv_cancel (R.ne_of_gt R.zero_lt_one); rwa [R.one_mul] at h
    rwa [h1] at this
  have hm := R.mul_lt_mul_of_pos_left hinv_lt (whithamM_pos hξ)
  rwa [R.mul_one] at hm

theorem whithamM_triple {ξ : R} (hξ : 0 < ξ) :
    whithamM (3 * ξ) = whithamM ξ * R.sqrt ((3 + R.tanh ξ * R.tanh ξ) / (3 * (1 + 3 * (R.tanh ξ * R.tanh ξ)))) := by
  unfold whithamM
  have hne : ξ ≠ 0 := R.ne_of_gt hξ
  have h3pos : (0 : R) < 3 := R.ofNat_pos (by decide)
  have h3ne : 3 * ξ ≠ 0 := R.ne_of_gt (R.mul_pos h3pos hξ)
  simp only [hne, h3ne, ↓reduceIte]
  have ht2_pos : 0 < R.tanh ξ * R.tanh ξ := R.mul_pos (R.tanh_pos hξ) (R.tanh_pos hξ)
  have hnum_pos : 0 < 3 + R.tanh ξ * R.tanh ξ := R.lt_trans h3pos (by
    have := R.add_lt_add_left ht2_pos (3 : R); rwa [R.add_zero] at this)
  have hden_pos : 0 < 3 * (1 + 3 * (R.tanh ξ * R.tanh ξ)) := R.mul_pos h3pos (R.lt_trans R.zero_lt_one (by
    have := R.add_lt_add_left (R.mul_pos h3pos ht2_pos) (1 : R); rwa [R.add_zero] at this))
  rw [← R.sqrt_mul (R.le_of_lt (R.div_pos (R.tanh_pos hξ) hξ)) (R.le_of_lt (R.div_pos hnum_pos hden_pos))]
  congr 1
  rw [R.tanh_triple]
  generalize R.tanh ξ = t at ht2_pos ⊢
  have hfac : 3 * t + t * t * t = t * (3 + t * t) := by
    rw [R.left_distrib, R.mul_comm t 3, R.mul_assoc t t t]
  rw [hfac, R.div_eq_mul_inv, R.div_eq_mul_inv, R.div_eq_mul_inv, R.div_eq_mul_inv,
      R.inv_mul_eq_mul_inv 3 ξ (R.ne_of_gt h3pos) hne,
      R.inv_mul_eq_mul_inv 3 (1 + 3 * (t * t)) (R.ne_of_gt h3pos) (R.ne_of_gt (R.lt_trans R.zero_lt_one (by
        have := R.add_lt_add_left (R.mul_pos h3pos ht2_pos) (1 : R); rwa [R.add_zero] at this)))]
  calc t * (3 + t * t) * R.inv (1 + 3 * (t * t)) * (R.inv 3 * R.inv ξ)
      = (t * R.inv ξ) * ((3 + t * t) * (R.inv 3 * R.inv (1 + 3 * (t * t)))) := by
        have r5 : ∀ a b c d e : R, a * b * c * (d * e) = (a * e) * (b * (d * c)) := fun a b c d e => by
          calc a * b * c * (d * e) = a * b * (c * (d * e)) := R.mul_assoc _ _ _
            _ = a * b * (e * (d * c)) := by rw [R.mul_comm d e, R.mul_comm c (e * d), R.mul_assoc e d c]
            _ = a * (b * (e * (d * c))) := R.mul_assoc _ _ _
            _ = a * (e * (b * (d * c))) := by rw [← R.mul_assoc b e, R.mul_comm b e, R.mul_assoc e b]
            _ = (a * e) * (b * (d * c)) := (R.mul_assoc _ _ _).symm
        exact r5 t (3 + t * t) (R.inv (1 + 3 * (t * t))) (R.inv 3) (R.inv ξ)

theorem whithamM_triple_lt {ξ : R} (hξ : 0 < ξ) : whithamM (3 * ξ) < whithamM ξ := by
  rw [whithamM_triple hξ]
  have ht2_pos : 0 < R.tanh ξ * R.tanh ξ := R.mul_pos (R.tanh_pos hξ) (R.tanh_pos hξ)
  have h3pos : (0 : R) < 3 := R.ofNat_pos (by decide)
  have hden_pos : 0 < 3 * (1 + 3 * (R.tanh ξ * R.tanh ξ)) := R.mul_pos h3pos (R.lt_trans R.zero_lt_one (by
    have := R.add_lt_add_left (R.mul_pos h3pos ht2_pos) (1 : R); rwa [R.add_zero] at this))
  have hlt_frac : (3 + R.tanh ξ * R.tanh ξ) / (3 * (1 + 3 * (R.tanh ξ * R.tanh ξ))) < 1 := by
    have hlt_num : 3 + R.tanh ξ * R.tanh ξ < 3 * (1 + 3 * (R.tanh ξ * R.tanh ξ)) := by
      rw [R.left_distrib, R.mul_one, ← R.mul_assoc]
      have h9 : (3 : R) * 3 = 9 := by change R.ofNat 3 * R.ofNat 3 = R.ofNat 9; rw [← R.ofNat_mul]
      rw [h9]
      have h19 : (1 : R) < 9 := R.ofNat_lt (by decide)
      have hm := R.mul_lt_mul_of_pos_right h19 ht2_pos
      rw [R.one_mul] at hm
      exact R.add_lt_add_left hm 3
    have hm := R.mul_lt_mul_of_pos_right hlt_num (R.inv_pos hden_pos)
    rwa [R.mul_inv_cancel (R.ne_of_gt hden_pos)] at hm
  have hsq_lt : R.sqrt ((3 + R.tanh ξ * R.tanh ξ) / (3 * (1 + 3 * (R.tanh ξ * R.tanh ξ)))) < 1 := by
    have hsq1 : R.sqrt 1 = 1 := R.sqrt_unique (R.le_of_lt R.zero_lt_one) (R.mul_one 1)
    have hlt := R.sqrt_strictMono (R.le_of_lt (R.div_pos (R.lt_trans h3pos (by
      have := R.add_lt_add_left ht2_pos (3 : R); rwa [R.add_zero] at this)) hden_pos)) hlt_frac
    rwa [hsq1] at hlt
  have hm := R.mul_lt_mul_of_pos_left hsq_lt (whithamM_pos hξ)
  rwa [R.mul_one] at hm

/-- Exact algebraic reduction of `μ₂(ξ)` to `G(ξ)` on `(0, ∞)`. -/
theorem mu2_formula {ξ : R} (hξ : 0 < ξ) :
    mu2 ξ = (1 - (3 * whithamM ξ - 2 * whithamM (2 * ξ))) / (2 * (1 - whithamM ξ) * (whithamM ξ - whithamM (2 * ξ))) := by
  unfold mu2
  have ha : 0 < 1 - whithamM ξ := R.sub_pos.mpr (whithamM_lt_one hξ)
  have hb : 0 < whithamM ξ - whithamM (2 * ξ) := R.sub_pos.mpr (whithamM_double_lt hξ)
  generalize whithamM ξ = m1 at ha hb ⊢
  generalize whithamM (2 * ξ) = m2 at hb ⊢
  have ha_ne : 1 - m1 ≠ 0 := R.ne_of_gt ha
  have hneg_a : m1 - 1 = -(1 - m1) := (R.neg_sub 1 m1).symm
  have hden_ne : 2 * (1 - m1) * (m1 - m2) ≠ 0 := R.ne_of_gt (R.mul_pos (R.mul_pos R.zero_lt_two ha) hb)
  -- Clear denominator 2 * (1 - m1) * (m1 - m2)
  have hclear : (1 / (m1 - 1) + 1 / (2 * (m1 - m2))) * (2 * (1 - m1) * (m1 - m2)) =
      1 - (3 * m1 - 2 * m2) := by
    rw [R.right_distrib]
    have ht1 : 1 / (m1 - 1) * (2 * (1 - m1) * (m1 - m2)) = -(2 * (m1 - m2)) := by
      rw [hneg_a, R.div_eq_mul_inv, R.one_mul]
      have hinv_neg : R.inv (-(1 - m1)) = -R.inv (1 - m1) := by
        have h1 : (-(1 - m1)) * (-R.inv (1 - m1)) = 1 := by
          rw [R.neg_mul, R.mul_neg, R.neg_neg, R.mul_inv_cancel ha_ne]
        have h2 := congrArg (R.inv (-(1 - m1)) * ·) h1
        rw [← R.mul_assoc, R.inv_mul_cancel (by
          intro h0; have := congrArg (-·) h0; rw [R.neg_neg, R.neg_zero] at this; exact ha_ne this),
          R.one_mul, R.mul_one] at h2
        exact h2.symm
      rw [hinv_neg, R.neg_mul, R.mul_comm 2 (1 - m1), R.mul_assoc (1 - m1),
          ← R.mul_assoc (R.inv (1 - m1)), R.inv_mul_cancel ha_ne, R.one_mul]
    have ht2 : 1 / (2 * (m1 - m2)) * (2 * (1 - m1) * (m1 - m2)) = 1 - m1 := by
      rw [R.div_eq_mul_inv, R.one_mul, R.mul_comm 2 (1 - m1), R.mul_assoc (1 - m1),
          R.mul_comm (R.inv (2 * (m1 - m2))), R.mul_assoc (1 - m1),
          R.mul_inv_cancel (R.ne_of_gt (R.mul_pos R.zero_lt_two hb)), R.mul_one]
    rw [ht1, ht2]
    have h3 : 3 * m1 = m1 + 2 * m1 := by
      have h12 : (3 : R) = 1 + 2 := by change R.ofNat 3 = R.ofNat 1 + R.ofNat 2; rw [← R.ofNat_add]
      calc 3 * m1 = (1 + 2) * m1 := by rw [h12]
        _ = 1 * m1 + 2 * m1 := R.right_distrib _ _ _
        _ = m1 + 2 * m1 := by rw [R.one_mul]
    rw [R.mul_sub 2 m1 m2, h3, R.sub_eq_add_neg (m1 + 2 * m1) (2 * m2),
        R.sub_eq_add_neg 1 (m1 + 2 * m1 + -(2 * m2)),
        R.neg_add (m1 + 2 * m1), R.neg_add m1, R.neg_neg, R.neg_sub (2 * m1),
        R.sub_eq_add_neg (2 * m2), R.sub_eq_add_neg 1 m1, R.add_comm (2 * m2 + -(2 * m1)),
        R.add_assoc 1 (-m1), R.add_comm (2 * m2) (-(2 * m1)), ← R.add_assoc (-m1)]
  have hfin := congrArg (· * R.inv (2 * (1 - m1) * (m1 - m2))) hclear
  rw [R.mul_assoc, R.mul_inv_cancel hden_ne, R.mul_one] at hfin
  exact hfin

theorem mu2_sign_equiv_G {ξ : R} (hξ : 0 < ξ) :
    (mu2 ξ < 0 ↔ 0 < G ξ) ∧ (mu2 ξ = 0 ↔ G ξ = 0) ∧ (0 < mu2 ξ ↔ G ξ < 0) := by
  have hden_pos : 0 < 2 * (1 - whithamM ξ) * (whithamM ξ - whithamM (2 * ξ)) :=
    R.mul_pos (R.mul_pos R.zero_lt_two (R.sub_pos.mpr (whithamM_lt_one hξ))) (R.sub_pos.mpr (whithamM_double_lt hξ))
  let t := R.tanh ξ
  let s := R.sqrt (1 + t * t)
  have ht_pos : 0 < t := R.tanh_pos hξ
  have hs_gt1 : 1 < s := by
    have hsq1 : R.sqrt 1 = 1 := R.sqrt_unique (R.le_of_lt R.zero_lt_one) (R.mul_one 1)
    have hlt := R.sqrt_strictMono (R.le_of_lt R.zero_lt_one) (show 1 < 1 + t * t from by
      have := R.add_lt_add_left (R.mul_pos ht_pos ht_pos) (1 : R); rwa [R.add_zero] at this)
    rwa [hsq1] at hlt
  have hA_pos : 0 < 3 - 2 / s := by
    have h2s_lt2 : 2 / s < 2 := by
      have hinv : R.inv s < 1 := by
        have := R.inv_lt_inv R.zero_lt_one hs_gt1
        have h1 : R.inv (1 : R) = 1 := by have h := R.mul_inv_cancel (R.ne_of_gt R.zero_lt_one); rwa [R.one_mul] at h
        rwa [h1] at this
      have hm := R.mul_lt_mul_of_pos_left hinv R.zero_lt_two
      rwa [R.mul_one] at hm
    exact R.sub_pos.mpr (R.lt_trans h2s_lt2 (R.ofNat_lt (by decide : 2 < 3)))
  let f := whithamM ξ * (3 - 2 / s)
  have hf_pos : 0 < f := R.mul_pos (whithamM_pos hξ) hA_pos
  have hf_eq : 3 * whithamM ξ - 2 * whithamM (2 * ξ) = f := by
    rw [whithamM_double hξ]
    show 3 * whithamM ξ - 2 * (whithamM ξ / s) = whithamM ξ * (3 - 2 / s)
    rw [R.mul_sub, R.mul_comm (whithamM ξ) 3, R.div_eq_mul_inv, R.div_eq_mul_inv,
        R.mul_comm 2 (whithamM ξ * R.inv s), R.mul_assoc (whithamM ξ), R.mul_comm (R.inv s) 2,
        ← R.mul_assoc (whithamM ξ)]
  have hfsq : f * f - 1 = G ξ / ξ := by
    have hmsq : whithamM ξ * whithamM ξ = t / ξ := by
      unfold whithamM
      have hne : ξ ≠ 0 := R.ne_of_gt hξ
      simp only [hne, ↓reduceIte]
      exact R.sqrt_sq (R.le_of_lt (R.div_pos ht_pos hξ))
    have hf2 : f * f = (t / ξ) * ((3 - 2 / s) * (3 - 2 / s)) := by
      calc (whithamM ξ * (3 - 2 / s)) * (whithamM ξ * (3 - 2 / s))
          = (whithamM ξ * whithamM ξ) * ((3 - 2 / s) * (3 - 2 / s)) := by
            rw [R.mul_assoc (whithamM ξ), ← R.mul_assoc (3 - 2 / s),
                R.mul_comm (3 - 2 / s) (whithamM ξ), R.mul_assoc (whithamM ξ), ← R.mul_assoc (whithamM ξ)]
        _ = (t / ξ) * ((3 - 2 / s) * (3 - 2 / s)) := by rw [hmsq]
    rw [hf2]
    unfold G
    rw [R.div_eq_mul_inv (t * ((3 - 2 / s) * (3 - 2 / s)) - ξ),
        R.sub_mul (t * ((3 - 2 / s) * (3 - 2 / s))) ξ (R.inv ξ),
        R.mul_inv_cancel (R.ne_of_gt hξ), R.div_eq_mul_inv t,
        R.mul_assoc t (R.inv ξ), R.mul_comm (R.inv ξ), ← R.mul_assoc t]
  have hf1_pos : 0 < f + 1 := R.lt_trans R.zero_lt_one (by
    have := R.add_lt_add_right hf_pos (1 : R); rwa [R.zero_add] at this)
  have hprod_eq : (1 - f) * (f + 1) = -(G ξ / ξ) := by
    have h1 : (1 - f) * (f + 1) = -(f * f - 1) := by
      rw [R.neg_sub, R.add_comm f 1, R.diff_sq 1 f, R.mul_one]
    rw [h1, hfsq]
  have hmu2_eq : mu2 ξ = (1 - f) / (2 * (1 - whithamM ξ) * (whithamM ξ - whithamM (2 * ξ))) := by
    rw [mu2_formula hξ, hf_eq]
  have hsign1 : 1 - f < 0 ↔ 0 < G ξ := by
    constructor
    · intro h
      have hm := R.mul_pos (R.neg_pos.mpr h) hf1_pos
      rw [R.neg_mul, hprod_eq, R.neg_neg] at hm
      have hm2 := R.mul_pos hm hξ
      rwa [R.div_mul_cancel (R.ne_of_gt hξ)] at hm2
    · intro hG
      have hdiv : 0 < G ξ / ξ := R.div_pos hG hξ
      have hm := R.mul_pos hdiv (R.inv_pos hf1_pos)
      have h1 : -(1 - f) = (G ξ / ξ) * R.inv (f + 1) := by
        have := congrArg (fun z => -z * R.inv (f + 1)) hprod_eq
        rw [R.neg_neg, R.neg_mul, R.mul_assoc, R.mul_inv_cancel (R.ne_of_gt hf1_pos), R.mul_one] at this
        exact this
      rw [← h1] at hm
      exact R.neg_pos.mp hm
  have hsign2 : 1 - f = 0 ↔ G ξ = 0 := by
    constructor
    · intro h
      rw [h, R.zero_mul] at hprod_eq
      have h1 := congrArg (fun z => -z * ξ) hprod_eq
      rw [R.neg_zero, R.zero_mul, R.neg_neg, R.div_mul_cancel (R.ne_of_gt hξ)] at h1
      exact h1.symm
    · intro hG
      rw [hG, R.div_eq_mul_inv, R.zero_mul, R.neg_zero] at hprod_eq
      have h1 := congrArg (· * R.inv (f + 1)) hprod_eq
      rw [R.mul_assoc, R.mul_inv_cancel (R.ne_of_gt hf1_pos), R.mul_one, R.zero_mul] at h1
      exact h1
  have hsign3 : 0 < 1 - f ↔ G ξ < 0 := by
    constructor
    · intro h
      have hm := R.mul_pos h hf1_pos
      rw [hprod_eq] at hm
      have hm2 := R.mul_pos (R.neg_pos.mp hm |> fun hneg => R.neg_pos.mpr hneg) hξ
      rw [R.neg_mul, R.div_mul_cancel (R.ne_of_gt hξ)] at hm2
      exact R.neg_pos.mp hm2
    · intro hG
      have hdiv : 0 < -(G ξ / ξ) := by
        have := R.div_pos (R.neg_pos.mpr hG) hξ
        rwa [R.div_eq_mul_inv, R.neg_mul] at this
      rw [← hprod_eq] at hdiv
      have hm := R.mul_pos hdiv (R.inv_pos hf1_pos)
      rwa [R.mul_assoc, R.mul_inv_cancel (R.ne_of_gt hf1_pos), R.mul_one] at hm
  refine ⟨?_, ?_, ?_⟩
  · rw [hmu2_eq, ← hsign1]
    constructor
    · intro h
      have hm := R.mul_pos (R.neg_pos.mpr h) hden_pos
      rw [R.neg_mul, R.div_mul_cancel (R.ne_of_gt hden_pos)] at hm
      exact R.neg_pos.mp hm
    · intro h
      have hm := R.mul_pos (R.neg_pos.mpr h) (R.inv_pos hden_pos)
      rw [R.neg_mul] at hm; exact R.neg_pos.mp hm
  · rw [hmu2_eq, ← hsign2]
    constructor
    · intro h
      have h1 := congrArg (· * (2 * (1 - whithamM ξ) * (whithamM ξ - whithamM (2 * ξ)))) h
      rwa [R.div_mul_cancel (R.ne_of_gt hden_pos), R.zero_mul] at h1
    · intro h; rw [h, R.div_eq_mul_inv, R.zero_mul]
  · rw [hmu2_eq, ← hsign3]
    constructor
    · intro h
      have hm := R.mul_pos h hden_pos
      rwa [R.div_mul_cancel (R.ne_of_gt hden_pos)] at hm
    · intro h; exact R.div_pos h hden_pos

-- ============================================================================
-- SECTION 6B: UNIVARIATE POLYNOMIAL EVALUATOR, G'(ξ), UNIQUENESS & μ₄(ξ₀) > 0
-- ============================================================================

namespace Poly

def eval (p : List Int) (x : R) : R :=
  match p with
  | [] => 0
  | c :: cs => R.ofInt c + x * eval cs x

def add : List Int → List Int → List Int
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: add p q

def neg (p : List Int) : List Int := p.map (fun a => -a)

def sub (p q : List Int) : List Int := add p (neg q)

def scale (c : Int) (p : List Int) : List Int := p.map (fun a => c * a)

def mul : List Int → List Int → List Int
  | [], _ => []
  | a :: p, q => add (scale a q) (0 :: mul p q)

theorem ofInt_add (a b : Int) : R.ofInt (a + b) = R.ofInt a + R.ofInt b := by
  unfold R.ofInt
  rw [← R.ofQ_add]
  congr 1
  apply Quotient.sound
  change QRep.Equiv (QRep.ofInt (a + b)) (QRep.add (QRep.ofInt a) (QRep.ofInt b))
  unfold QRep.Equiv QRep.ofInt QRep.add
  simp [Int.mul_one]

theorem ofInt_neg (a : Int) : R.ofInt (-a) = -R.ofInt a := by
  unfold R.ofInt; rw [← R.ofQ_neg]; congr 1

theorem ofInt_mul (a b : Int) : R.ofInt (a * b) = R.ofInt a * R.ofInt b := by
  unfold R.ofInt; rw [← R.ofQ_mul]; congr 1

theorem eval_add (p q : List Int) (x : R) : eval (add p q) x = eval p x + eval q x := by
  induction p generalizing q with
  | nil => simp [add, eval, R.zero_add]
  | cons a p ih =>
    cases q with
    | nil => simp [add, eval, R.add_zero]
    | cons b q =>
      simp only [add, eval, ih, ofInt_add, R.left_distrib]
      rw [R.add_assoc (R.ofInt a), ← R.add_assoc (R.ofInt b),
          R.add_comm (R.ofInt b) (x * eval p x), R.add_assoc (x * eval p x), ← R.add_assoc (R.ofInt a)]

theorem eval_neg (p : List Int) (x : R) : eval (neg p) x = -eval p x := by
  induction p with
  | nil => simp [neg, eval, R.neg_zero]
  | cons a p ih =>
    simp only [neg, List.map_cons, eval]
    change R.ofInt (-a) + x * eval (neg p) x = -(R.ofInt a + x * eval p x)
    rw [ih, ofInt_neg, R.mul_neg, R.neg_add]

theorem eval_sub (p q : List Int) (x : R) : eval (sub p q) x = eval p x - eval q x := by
  unfold sub; rw [eval_add, eval_neg]; rfl

theorem eval_scale (c : Int) (p : List Int) (x : R) : eval (scale c p) x = R.ofInt c * eval p x := by
  induction p with
  | nil => simp [scale, eval, R.mul_zero]
  | cons a p ih =>
    simp only [scale, List.map_cons, eval]
    change R.ofInt (c * a) + x * eval (scale c p) x = R.ofInt c * (R.ofInt a + x * eval p x)
    rw [ih, ofInt_mul, R.left_distrib, ← R.mul_assoc x, R.mul_comm x (R.ofInt c), R.mul_assoc (R.ofInt c)]

theorem eval_mul (p q : List Int) (x : R) : eval (mul p q) x = eval p x * eval q x := by
  induction p with
  | nil => simp [mul, eval, R.zero_mul]
  | cons a p ih =>
    simp only [mul, eval_add, eval_scale, eval, ih, R.right_distrib]
    have h0 : R.ofInt 0 = 0 := rfl
    rw [h0, R.zero_add, R.mul_assoc x]

end Poly

private theorem G_deriv_poly_id (s u : R) (hs_u : s = u + 1) :
    (2 - s * s) * ((3 * s - 2) * (3 * s - 2)) * (s * s) +
    4 * (s * s - 1) * (2 - s * s) * (3 * s - 2) - (s * s) * (s * s) = -(u * P u) := by
  have hp_s : Poly.eval [1, 1] u = s := by
    simp only [Poly.eval, R.mul_zero, R.add_zero]
    have h1 : R.ofInt 1 = 1 := rfl
    rw [h1, R.mul_one, R.add_comm 1 u, ← hs_u]
  have hp_u : Poly.eval [0, 1] u = u := by
    simp only [Poly.eval, R.mul_zero, R.add_zero]
    have h0 : R.ofInt 0 = 0 := rfl
    have h1 : R.ofInt 1 = 1 := rfl
    rw [h0, h1, R.zero_add, R.mul_one]
  let ps : List Int := [1, 1]
  let ps2 : List Int := Poly.mul ps ps
  let p2ms2 : List Int := Poly.sub [2] ps2
  let ps2m1 : List Int := Poly.sub ps2 [1]
  let p3sm2 : List Int := Poly.sub (Poly.scale 3 ps) [2]
  let pLHS : List Int := Poly.sub
    (Poly.add (Poly.mul (Poly.mul p2ms2 (Poly.mul p3sm2 p3sm2)) ps2)
              (Poly.mul (Poly.mul (Poly.mul [4] ps2m1) p2ms2) p3sm2))
    (Poly.mul ps2 ps2)
  let pP : List Int := [-10, -11, 84, 114, 54, 9]
  let pRHS : List Int := Poly.neg (Poly.mul [0, 1] pP)
  have hpoly_eq : pLHS = pRHS := by decide
  have heval_eq : Poly.eval pLHS u = Poly.eval pRHS u := congrArg (fun p => Poly.eval p u) hpoly_eq
  have hLHS_eq : Poly.eval pLHS u =
      (2 - s * s) * ((3 * s - 2) * (3 * s - 2)) * (s * s) +
      4 * (s * s - 1) * (2 - s * s) * (3 * s - 2) - (s * s) * (s * s) := by
    simp only [pLHS, p2ms2, ps2m1, p3sm2, ps2, ps, Poly.eval_sub, Poly.eval_add, Poly.eval_mul, Poly.eval_scale, hp_s]
    have h1 : Poly.eval [1] u = 1 := by simp [Poly.eval, R.mul_zero, R.add_zero]; rfl
    have h2 : Poly.eval [2] u = 2 := by simp [Poly.eval, R.mul_zero, R.add_zero]; rfl
    have h4 : Poly.eval [4] u = 4 := by simp [Poly.eval, R.mul_zero, R.add_zero]; rfl
    have h3 : R.ofInt 3 = 3 := rfl
    rw [h1, h2, h4, h3]
  have hRHS_eq : Poly.eval pRHS u = -(u * P u) := by
    simp only [pRHS, Poly.eval_neg, Poly.eval_mul, hp_u]
    congr 2
    unfold P
    simp only [pP, Poly.eval, R.mul_zero, R.add_zero]
    have h9 : R.ofInt 9 = 9 := rfl
    have h54 : R.ofInt 54 = 54 := rfl
    have h114 : R.ofInt 114 = 114 := rfl
    have h84 : R.ofInt 84 = 84 := rfl
    have hm11 : R.ofInt (-11) = -11 := by rw [Poly.ofInt_neg]; rfl
    have hm10 : R.ofInt (-10) = -10 := by rw [Poly.ofInt_neg]; rfl
    rw [h9, h54, h114, h84, hm11, hm10]
    rw [R.left_distrib, R.left_distrib, R.left_distrib, R.left_distrib,
        R.left_distrib, R.left_distrib, R.left_distrib, R.left_distrib, R.left_distrib, R.left_distrib]
    have hp2 : ∀ c : R, u * (u * c) = c * u ^ (2 : Nat) := fun c => by
      rw [R.pow_two, R.mul_comm u c, ← R.mul_assoc u, R.mul_comm u c, R.mul_assoc c]
    have hp3 : ∀ c : R, u * (u * (u * c)) = c * u ^ (3 : Nat) := fun c => by
      rw [hp2 c, R.mul_comm u (c * u ^ (2 : Nat)), R.mul_assoc c, ← R.pow_succ]
    have hp4 : ∀ c : R, u * (u * (u * (u * c))) = c * u ^ (4 : Nat) := fun c => by
      rw [hp3 c, R.mul_comm u (c * u ^ (3 : Nat)), R.mul_assoc c, ← R.pow_succ]
    have hp5 : ∀ c : R, u * (u * (u * (u * (u * c)))) = c * u ^ (5 : Nat) := fun c => by
      rw [hp4 c, R.mul_comm u (c * u ^ (4 : Nat)), R.mul_assoc c, ← R.pow_succ]
    rw [hp2 84, hp3 114, hp4 54, hp5 9, R.mul_neg, R.mul_comm u 11]
    rw [R.sub_eq_add_neg (9 * u ^ (5 : Nat) + 54 * u ^ (4 : Nat) + 114 * u ^ (3 : Nat) + 84 * u ^ (2 : Nat) - 11 * u),
        R.sub_eq_add_neg (9 * u ^ (5 : Nat) + 54 * u ^ (4 : Nat) + 114 * u ^ (3 : Nat) + 84 * u ^ (2 : Nat)),
        R.add_comm (-10 : R), R.add_comm (-(11 * u)), R.add_comm (84 * u ^ (2 : Nat)),
        R.add_comm (114 * u ^ (3 : Nat)), R.add_comm (54 * u ^ (4 : Nat))]
  rw [← hLHS_eq, ← hRHS_eq, heval_eq]

private theorem G_deriv_alg (t s : R) (hs_pos : 0 < s) (hs_sq : s * s = 1 + t * t) :
    (1 - t * t) * ((3 - 2 / s) * (3 - 2 / s)) +
    t * (2 * (3 - 2 / s) * (2 * t * (1 - t * t) / (s * (s * s)))) - 1 =
    -((s - 1) * P (s - 1)) / s ^ (4 : Nat) := by
  have hs_ne : s ≠ 0 := R.ne_of_gt hs_pos
  have hs4_pos : 0 < s ^ (4 : Nat) := R.pow_pos hs_pos 4
  have hs4_ne : s ^ (4 : Nat) ≠ 0 := R.ne_of_gt hs4_pos
  have hs4_eq : s ^ (4 : Nat) = (s * s) * (s * s) := by
    change (((1 * s) * s) * s) * s = (s * s) * (s * s)
    rw [R.one_mul, R.mul_assoc (s * s)]
  have ht2_eq : t * t = s * s - 1 := by
    have := congrArg (· - 1) hs_sq
    rw [R.add_comm 1, R.add_sub_cancel] at this
    exact this.symm
  have h1mt2 : 1 - t * t = 2 - s * s := by
    rw [ht2_eq]
    have h11 : (1 : R) + 1 = 2 := by change R.ofNat 1 + R.ofNat 1 = R.ofNat 2; rw [← R.ofNat_add]
    rw [R.sub_eq_add_neg 1, R.neg_sub, R.sub_eq_add_neg 1 (s * s), ← R.add_assoc 1 1, h11]; rfl
  have hclear : ((1 - t * t) * ((3 - 2 / s) * (3 - 2 / s)) +
      t * (2 * (3 - 2 / s) * (2 * t * (1 - t * t) / (s * (s * s)))) - 1) *
      s ^ (4 : Nat) = -((s - 1) * P (s - 1)) := by
    have h3s : (3 - 2 / s) * s = 3 * s - 2 := by rw [R.sub_mul, R.div_mul_cancel hs_ne]
    have hT1 : (1 - t * t) * ((3 - 2 / s) * (3 - 2 / s)) * s ^ (4 : Nat) =
        (2 - s * s) * ((3 * s - 2) * (3 * s - 2)) * (s * s) := by
      rw [h1mt2, hs4_eq]
      calc (2 - s * s) * ((3 - 2 / s) * (3 - 2 / s)) * ((s * s) * (s * s))
          = (2 - s * s) * (((3 - 2 / s) * s) * ((3 - 2 / s) * s)) * (s * s) := by
            rw [R.mul_assoc (2 - s * s), ← R.mul_assoc ((3 - 2 / s) * (3 - 2 / s)) (s * s),
                ← R.mul_assoc (2 - s * s)]
            congr 2
            calc (3 - 2 / s) * (3 - 2 / s) * (s * s)
                = (3 - 2 / s) * ((3 - 2 / s) * s * s) := by rw [R.mul_assoc (3 - 2 / s), ← R.mul_assoc (3 - 2 / s) s s]
              _ = ((3 - 2 / s) * s) * ((3 - 2 / s) * s) := by
                  rw [R.mul_comm ((3 - 2 / s) * s) s, ← R.mul_assoc (3 - 2 / s) s]
        _ = (2 - s * s) * ((3 * s - 2) * (3 * s - 2)) * (s * s) := by rw [h3s]
    have hT2 : t * (2 * (3 - 2 / s) * (2 * t * (1 - t * t) / (s * (s * s)))) *
        s ^ (4 : Nat) = 4 * (s * s - 1) * (2 - s * s) * (3 * s - 2) := by
      have h4 : (2 : R) * 2 = 4 := by change R.ofNat 2 * R.ofNat 2 = R.ofNat 4; rw [← R.ofNat_mul]
      have hs3_ne : s * (s * s) ≠ 0 := R.ne_of_gt (R.mul_pos hs_pos (R.mul_pos hs_pos hs_pos))
      have hs4_31 : s ^ (4 : Nat) = (s * (s * s)) * s := by
        rw [hs4_eq, ← R.mul_assoc (s * s) s s, R.mul_comm (s * s) s]
      rw [hs4_31, ← R.mul_assoc _ (s * (s * s)) s]
      have hinner : t * (2 * (3 - 2 / s) * (2 * t * (1 - t * t) / (s * (s * s)))) *
          (s * (s * s)) = 4 * (t * t) * (1 - t * t) * (3 - 2 / s) := by
        rw [R.mul_assoc t, R.mul_assoc (2 * (3 - 2 / s)), R.div_mul_cancel hs3_ne]
        calc t * (2 * (3 - 2 / s) * (2 * t * (1 - t * t)))
            = (2 * 2) * (t * t) * (1 - t * t) * (3 - 2 / s) := by
              have r5 : ∀ a A c : R, a * (2 * A * (2 * a * c)) = (2 * 2) * (a * a) * c * A := fun a A c => by
                calc a * (2 * A * (2 * a * c))
                    = a * (2 * (A * (2 * a * c))) := by rw [R.mul_assoc 2]
                  _ = 2 * (a * (A * (2 * a * c))) := by rw [← R.mul_assoc a 2, R.mul_comm a 2, R.mul_assoc 2]
                  _ = 2 * (a * (2 * a * c * A)) := by rw [R.mul_comm A]
                  _ = 2 * (2 * (a * a) * c * A) := by
                      congr 1
                      rw [← R.mul_assoc a, ← R.mul_assoc a, ← R.mul_assoc a 2 a, R.mul_comm a 2, R.mul_assoc 2 a a]
                  _ = (2 * 2) * (a * a) * c * A := by
                      rw [← R.mul_assoc 2, ← R.mul_assoc 2, ← R.mul_assoc 2, R.mul_assoc 2 2]
              exact r5 t (3 - 2 / s) (1 - t * t)
          _ = 4 * (t * t) * (1 - t * t) * (3 - 2 / s) := by rw [h4]
      rw [hinner, h1mt2, ht2_eq, R.mul_assoc (4 * (s * s - 1) * (2 - s * s)), h3s]
    rw [R.sub_mul, R.right_distrib, R.one_mul, hT1, hT2, hs4_eq]
    exact G_deriv_poly_id s (s - 1) (R.sub_add_cancel s 1).symm
  have hfin := congrArg (· * R.inv (s ^ (4 : Nat))) hclear
  rwa [R.mul_assoc, R.mul_inv_cancel hs4_ne, R.mul_one] at hfin

/-- Exact derivative of `G(ξ)`: `G'(ξ) = -u * P(u) / s^4` where `s = √(1 + tanh²(ξ))` and `u = s - 1`. -/
theorem hasDerivAt_G (ξ : R) :
    R.HasDerivAt G (-((R.sqrt (1 + R.tanh ξ * R.tanh ξ) - 1) * P (R.sqrt (1 + R.tanh ξ * R.tanh ξ) - 1)) /
      (R.sqrt (1 + R.tanh ξ * R.tanh ξ) ^ (4 : Nat))) ξ := by
  have ht_deriv : R.HasDerivAt R.tanh (1 - R.tanh ξ * R.tanh ξ) ξ := R.hasDerivAt_tanh ξ
  have ht2_deriv : R.HasDerivAt (fun x => R.tanh x * R.tanh x)
      ((1 - R.tanh ξ * R.tanh ξ) * R.tanh ξ + R.tanh ξ * (1 - R.tanh ξ * R.tanh ξ)) ξ :=
    R.hasDerivAt_mul ht_deriv ht_deriv
  have h1t2_deriv : R.HasDerivAt (fun x => 1 + R.tanh x * R.tanh x)
      (2 * R.tanh ξ * (1 - R.tanh ξ * R.tanh ξ)) ξ := by
    have h1 := R.hasDerivAt_add (R.hasDerivAt_const 1 ξ) ht2_deriv
    have heq : 0 + ((1 - R.tanh ξ * R.tanh ξ) * R.tanh ξ + R.tanh ξ * (1 - R.tanh ξ * R.tanh ξ)) =
        2 * R.tanh ξ * (1 - R.tanh ξ * R.tanh ξ) := by
      have h2t : 2 * R.tanh ξ = R.tanh ξ + R.tanh ξ := by
        have h11 : (2 : R) = 1 + 1 := by change R.ofNat 2 = R.ofNat 1 + R.ofNat 1; rw [← R.ofNat_add]
        calc 2 * R.tanh ξ = (1 + 1) * R.tanh ξ := by rw [h11]
          _ = 1 * R.tanh ξ + 1 * R.tanh ξ := R.right_distrib _ _ _
          _ = R.tanh ξ + R.tanh ξ := by rw [R.one_mul]
      rw [R.zero_add, R.mul_comm (1 - R.tanh ξ * R.tanh ξ), h2t, R.right_distrib]
    rwa [heq] at h1
  have h1t2_pos : 0 < 1 + R.tanh ξ * R.tanh ξ := by
    have hsq : 0 ≤ R.tanh ξ * R.tanh ξ := by
      rcases R.lt_trichotomy (R.tanh ξ) 0 with hl | heq | hg
      · exact R.le_of_lt (by have := R.mul_pos (R.neg_pos.mpr hl) (R.neg_pos.mpr hl); rwa [R.neg_mul, R.mul_neg, R.neg_neg] at this)
      · rw [heq, R.zero_mul]; exact R.le_refl 0
      · exact R.le_of_lt (R.mul_pos hg hg)
    have := R.add_le_add (R.le_refl (1 : R)) hsq; rw [R.add_zero] at this
    exact R.lt_of_lt_of_le R.zero_lt_one this
  have hs_pos : 0 < R.sqrt (1 + R.tanh ξ * R.tanh ξ) := R.sqrt_pos h1t2_pos
  have hs_ne : R.sqrt (1 + R.tanh ξ * R.tanh ξ) ≠ 0 := R.ne_of_gt hs_pos
  have hs_sq : R.sqrt (1 + R.tanh ξ * R.tanh ξ) * R.sqrt (1 + R.tanh ξ * R.tanh ξ) =
      1 + R.tanh ξ * R.tanh ξ := R.sqrt_sq (R.le_of_lt h1t2_pos)
  have hs_deriv : R.HasDerivAt (fun x => R.sqrt (1 + R.tanh x * R.tanh x))
      (R.tanh ξ * (1 - R.tanh ξ * R.tanh ξ) / R.sqrt (1 + R.tanh ξ * R.tanh ξ)) ξ := by
    have hc := R.hasDerivAt_comp (f := R.sqrt) (g := fun x => 1 + R.tanh x * R.tanh x)
      (R.hasDerivAt_sqrt h1t2_pos) h1t2_deriv
    have heq : 1 / (2 * R.sqrt (1 + R.tanh ξ * R.tanh ξ)) * (2 * R.tanh ξ * (1 - R.tanh ξ * R.tanh ξ)) =
        R.tanh ξ * (1 - R.tanh ξ * R.tanh ξ) / R.sqrt (1 + R.tanh ξ * R.tanh ξ) := by
      have aux : ∀ a s : R, s ≠ 0 → 1 / (2 * s) * (2 * a) = a / s := fun a s hs => by
        rw [R.div_eq_mul_inv, R.one_mul, R.inv_mul_eq_mul_inv 2 s (R.ne_of_gt R.zero_lt_two) hs, R.div_eq_mul_inv]
        calc R.inv 2 * R.inv s * (2 * a) = (R.inv 2 * 2) * (a * R.inv s) := by
              rw [R.mul_comm (R.inv 2) (R.inv s), R.mul_assoc (R.inv s), ← R.mul_assoc (R.inv 2) 2,
                  R.mul_comm (R.inv s), R.mul_assoc (R.inv 2 * 2)]
          _ = a * R.inv s := by rw [R.inv_mul_cancel (R.ne_of_gt R.zero_lt_two), R.one_mul]
      rw [R.mul_assoc 2]
      exact aux (R.tanh ξ * (1 - R.tanh ξ * R.tanh ξ)) (R.sqrt (1 + R.tanh ξ * R.tanh ξ)) hs_ne
    rwa [heq] at hc
  have hinv_s_deriv := R.hasDerivAt_inv hs_deriv hs_ne
  have hA_deriv : R.HasDerivAt (fun x => 3 - 2 / R.sqrt (1 + R.tanh x * R.tanh x))
      (2 * R.tanh ξ * (1 - R.tanh ξ * R.tanh ξ) /
        (R.sqrt (1 + R.tanh ξ * R.tanh ξ) * (R.sqrt (1 + R.tanh ξ * R.tanh ξ) * R.sqrt (1 + R.tanh ξ * R.tanh ξ)))) ξ := by
    have h2inv := R.hasDerivAt_mul (R.hasDerivAt_const 2 ξ) hinv_s_deriv
    have hsub := R.hasDerivAt_sub (R.hasDerivAt_const 3 ξ) h2inv
    have heq : ∀ a s : R, s ≠ 0 → 0 - (0 * R.inv s + 2 * (-(a / s) / (s * s))) = 2 * a / (s * (s * s)) := by
      intro a s hs
      have hs2 : s * s ≠ 0 := by
        intro h0; have := congrArg (R.inv s * ·) h0
        rw [← R.mul_assoc, R.inv_mul_cancel hs, R.one_mul, R.mul_zero] at this; exact hs this
      rw [R.zero_mul, R.zero_add, R.zero_sub, R.div_eq_mul_inv (-(a / s)), R.neg_mul, R.mul_neg, R.neg_neg,
          R.div_eq_mul_inv a, R.div_eq_mul_inv (2 * a), R.inv_mul_eq_mul_inv s (s * s) hs hs2,
          R.mul_assoc 2, R.mul_assoc a]
    have hrewrite := heq (R.tanh ξ * (1 - R.tanh ξ * R.tanh ξ)) (R.sqrt (1 + R.tanh ξ * R.tanh ξ)) hs_ne
    rw [← R.mul_assoc 2 (R.tanh ξ)] at hrewrite
    rwa [hrewrite] at hsub
  have hA2_deriv := R.hasDerivAt_mul hA_deriv hA_deriv
  have hA2_eq : (2 * R.tanh ξ * (1 - R.tanh ξ * R.tanh ξ) /
        (R.sqrt (1 + R.tanh ξ * R.tanh ξ) * (R.sqrt (1 + R.tanh ξ * R.tanh ξ) * R.sqrt (1 + R.tanh ξ * R.tanh ξ)))) *
      (3 - 2 / R.sqrt (1 + R.tanh ξ * R.tanh ξ)) +
      (3 - 2 / R.sqrt (1 + R.tanh ξ * R.tanh ξ)) *
      (2 * R.tanh ξ * (1 - R.tanh ξ * R.tanh ξ) /
        (R.sqrt (1 + R.tanh ξ * R.tanh ξ) * (R.sqrt (1 + R.tanh ξ * R.tanh ξ) * R.sqrt (1 + R.tanh ξ * R.tanh ξ)))) =
      2 * (3 - 2 / R.sqrt (1 + R.tanh ξ * R.tanh ξ)) *
      (2 * R.tanh ξ * (1 - R.tanh ξ * R.tanh ξ) /
        (R.sqrt (1 + R.tanh ξ * R.tanh ξ) * (R.sqrt (1 + R.tanh ξ * R.tanh ξ) * R.sqrt (1 + R.tanh ξ * R.tanh ξ)))) := by
    have aux : ∀ A B : R, B * A + A * B = 2 * A * B := fun A B => by
      have h2A : 2 * A = A + A := by
        have h11 : (2 : R) = 1 + 1 := by change R.ofNat 2 = R.ofNat 1 + R.ofNat 1; rw [← R.ofNat_add]
        calc 2 * A = (1 + 1) * A := by rw [h11]
          _ = 1 * A + 1 * A := R.right_distrib _ _ _
          _ = A + A := by rw [R.one_mul]
      rw [h2A, R.right_distrib, R.mul_comm B A]
    exact aux _ _
  rw [hA2_eq] at hA2_deriv
  have hG := R.hasDerivAt_sub (R.hasDerivAt_mul ht_deriv hA2_deriv) (R.hasDerivAt_id ξ)
  rwa [G_deriv_alg (R.tanh ξ) (R.sqrt (1 + R.tanh ξ * R.tanh ξ)) hs_pos hs_sq] at hG

-- ============================================================================
-- SECTION 6C: SIGN CHART OF P, LOCALIZATION OF ξ₀, UNIQUENESS, AND μ₄(ξ₀) > 0
-- ============================================================================

theorem P_div_eq {u : R} (hu : 0 < u) :
    P u / u = 9 * u ^ (4 : Nat) + 54 * u ^ (3 : Nat) + 114 * u ^ (2 : Nat) + 84 * u - 11 - 10 / u := by
  have hne : u ≠ 0 := R.ne_of_gt hu
  unfold P
  have hmul : (9 * u ^ (4 : Nat) + 54 * u ^ (3 : Nat) + 114 * u ^ (2 : Nat) + 84 * u - 11 - 10 / u) * u =
      9 * u ^ (5 : Nat) + 54 * u ^ (4 : Nat) + 114 * u ^ (3 : Nat) + 84 * u ^ (2 : Nat) - 11 * u - 10 := by
    have h2 : u * u = u ^ (2 : Nat) := by rw [R.pow_succ, R.pow_one]
    rw [R.sub_mul, R.sub_mul, R.right_distrib, R.right_distrib, R.right_distrib,
        R.div_mul_cancel hne, R.mul_assoc 9, R.mul_assoc 54, R.mul_assoc 114, R.mul_assoc 84,
        ← R.pow_succ, ← R.pow_succ, ← R.pow_succ, h2]
  have h1 := congrArg (· * R.inv u) hmul
  rw [R.mul_assoc, R.mul_inv_cancel hne, R.mul_one] at h1
  exact h1.symm

theorem pow_strictMono {a b : R} (ha : 0 < a) (hab : a < b) : ∀ n : Nat, 0 < n → a ^ n < b ^ n
  | 0, h => False.elim (Nat.lt_irrefl 0 h)
  | 1, _ => by rwa [R.pow_one, R.pow_one]
  | n + 2, _ => by
    have ih := pow_strictMono ha hab (n + 1) (Nat.succ_pos n)
    have hb : 0 < b := R.lt_trans ha hab
    rw [R.pow_succ, R.pow_succ]
    exact R.lt_trans (R.mul_lt_mul_of_pos_right ih ha) (R.mul_lt_mul_of_pos_left hab (R.pow_pos hb (n + 1)))

theorem P_div_strictMono {u1 u2 : R} (hu1 : 0 < u1) (h12 : u1 < u2) :
    P u1 / u1 < P u2 / u2 := by
  have hu2 : 0 < u2 := R.lt_trans hu1 h12
  rw [P_div_eq hu1, P_div_eq hu2]
  have t1 : 9 * u1 ^ (4 : Nat) < 9 * u2 ^ (4 : Nat) :=
    R.mul_lt_mul_of_pos_left (pow_strictMono hu1 h12 4 (by decide)) (R.ofNat_pos (by decide))
  have t2 : 54 * u1 ^ (3 : Nat) < 54 * u2 ^ (3 : Nat) :=
    R.mul_lt_mul_of_pos_left (pow_strictMono hu1 h12 3 (by decide)) (R.ofNat_pos (by decide))
  have t3 : 114 * u1 ^ (2 : Nat) < 114 * u2 ^ (2 : Nat) :=
    R.mul_lt_mul_of_pos_left (pow_strictMono hu1 h12 2 (by decide)) (R.ofNat_pos (by decide))
  have t4 : 84 * u1 < 84 * u2 :=
    R.mul_lt_mul_of_pos_left h12 (R.ofNat_pos (by decide))
  have t5 : -(10 / u1) < -(10 / u2) :=
    R.neg_lt_neg (R.mul_lt_mul_of_pos_left (R.inv_lt_inv hu1 h12) (R.ofNat_pos (by decide)))
  have s12 := R.lt_trans (R.add_lt_add_right t1 _) (R.add_lt_add_left t2 _)
  have s123 := R.lt_trans (R.add_lt_add_right s12 _) (R.add_lt_add_left t3 _)
  have s1234 := R.lt_trans (R.add_lt_add_right s123 _) (R.add_lt_add_left t4 _)
  have s5 := R.add_lt_add_right s1234 (-11)
  exact R.lt_trans (R.add_lt_add_right s5 _) (R.add_lt_add_left t5 _)

theorem P_sign_of_root {u0 u : R} (hu0 : 0 < u0) (hu : 0 < u) (hroot : P u0 = 0) :
    (u < u0 → P u < 0) ∧ (u0 < u → 0 < P u) := by
  constructor
  · intro hlt
    have h1 := P_div_strictMono hu hlt
    rw [hroot, R.div_eq_mul_inv 0, R.zero_mul] at h1
    have h2 := R.mul_pos (R.neg_pos.mpr h1) hu
    rw [R.neg_mul, R.div_mul_cancel (R.ne_of_gt hu)] at h2
    exact R.neg_pos.mp h2
  · intro hgt
    have h1 := P_div_strictMono hu0 hgt
    rw [hroot, R.div_eq_mul_inv 0, R.zero_mul] at h1
    have h2 := R.mul_pos h1 hu
    rwa [R.div_mul_cancel (R.ne_of_gt hu)] at h2

-- Exact common-denominator evaluator for expSum at rational points Q.mk a b hb
def expSumNum (a : Int) (b : Nat) (N : Nat) : Nat → Int
  | 0 => (b : Int) ^ N * (R.fact N : Int)
  | k + 1 => expSumNum a b N k + a ^ (k + 1) * (b : Int) ^ (N - (k + 1)) * ((R.fact N / R.fact (k + 1)) : Int)

theorem fact_dvd_fact : ∀ m n : Nat, m ≤ n → R.fact m ∣ R.fact n := by
  intro m n hmn
  induction hmn with
  | refl => exact Nat.dvd_refl _
  | @step k _ ih =>
    change R.fact m ∣ (k + 1) * R.fact k
    exact Nat.dvd_trans ih (Nat.dvd_mul_left _ _)

theorem int_pow_to_R (a : Int) : ∀ k : Nat, R.ofInt (a ^ k) = R.ofInt a ^ k
  | 0 => by rw [Int.pow_zero, R.pow_zero]; rfl
  | k + 1 => by
    rw [Int.pow_succ, R.pow_succ, Poly.ofInt_mul, int_pow_to_R a k]

private theorem R_pow_div {x y : R} (hy : y ≠ 0) : ∀ m : Nat, (x / y) ^ m = x ^ m / y ^ m
  | 0 => by
    rw [R.pow_zero, R.pow_zero, R.pow_zero, R.div_eq_mul_inv, R.one_mul]
    have h := R.mul_inv_cancel (R.ne_of_gt R.zero_lt_one)
    rw [R.one_mul] at h
    exact h.symm
  | m + 1 => by
    have ihm := @R_pow_div x y hy m
    have hym : y ^ m ≠ 0 := by
      clear ihm
      induction m with
      | zero => exact R.ne_of_gt R.zero_lt_one
      | succ j ihj =>
        intro h0; rw [R.pow_succ] at h0
        have := congrArg (· * R.inv y) h0
        rw [R.mul_assoc, R.mul_inv_cancel hy, R.mul_one, R.zero_mul] at this
        exact ihj this
    rw [R.pow_succ, R.pow_succ, R.pow_succ, ihm, R.div_eq_mul_inv, R.div_eq_mul_inv, R.div_eq_mul_inv,
        R.inv_mul_eq_mul_inv (y ^ m) y hym hy]
    rw [R.mul_assoc (x ^ m), ← R.mul_assoc (R.inv (y ^ m)), R.mul_comm (R.inv (y ^ m)) x,
        R.mul_assoc x, ← R.mul_assoc (x ^ m)]

private theorem R_pow_add (x : R) (m : Nat) : ∀ n : Nat, x ^ (m + n) = x ^ m * x ^ n
  | 0 => by rw [Nat.add_zero, R.pow_zero, R.mul_one]
  | n + 1 => by rw [← Nat.add_assoc, R.pow_succ, R.pow_succ, R_pow_add x m n, R.mul_assoc]

theorem expSum_ofQ_eq (a : Int) (b : Nat) (hb : 0 < b) (N : Nat) :
    ∀ k : Nat, k ≤ N →
      R.expSum (R.ofQ (Q.mk a b hb)) k * (R.ofNat b ^ N * R.ofNat (R.fact N)) =
      R.ofInt (expSumNum a b N k) := by
  intro k hk
  induction k with
  | zero =>
    change 1 * (R.ofNat b ^ N * R.ofNat (R.fact N)) = R.ofInt ((b : Int) ^ N * (R.fact N : Int))
    rw [R.one_mul, Poly.ofInt_mul, int_pow_to_R]
    rfl
  | succ k ih =>
    have hk' : k ≤ N := Nat.le_of_succ_le hk
    change (R.expSum (R.ofQ (Q.mk a b hb)) k + R.expTerm (R.ofQ (Q.mk a b hb)) (k + 1)) *
      (R.ofNat b ^ N * R.ofNat (R.fact N)) =
      R.ofInt (expSumNum a b N k + a ^ (k + 1) * (b : Int) ^ (N - (k + 1)) * ((R.fact N / R.fact (k + 1)) : Int))
    rw [R.right_distrib, ih hk', Poly.ofInt_add]
    congr 1
    -- Show expTerm (a/b) (k+1) * (b^N * N!) = a^(k+1) * b^(N - (k+1)) * (N! / (k+1)!)
    have hq_eq : R.ofQ (Q.mk a b hb) = R.ofInt a / R.ofNat b := by
      have hb_ne : R.ofNat b ≠ 0 := R.ne_of_gt (R.ofNat_pos hb)
      have hm : R.ofQ (Q.mk a b hb) * R.ofNat b = R.ofInt a := by
        unfold R.ofNat R.ofInt
        rw [← R.ofQ_mul]
        congr 1
        apply Quotient.sound
        change QRep.Equiv (QRep.mul ⟨a, b, hb⟩ (QRep.ofNat b)) (QRep.ofInt a)
        unfold QRep.Equiv QRep.mul QRep.ofNat QRep.ofInt
        simp [Int.mul_one]
      have h1 := congrArg (· * R.inv (R.ofNat b)) hm
      rwa [R.mul_assoc, R.mul_inv_cancel hb_ne, R.mul_one] at h1
    have hb_ne : R.ofNat b ≠ 0 := R.ne_of_gt (R.ofNat_pos hb)
    have hbk_ne : R.ofNat b ^ (k + 1) ≠ 0 := R.ne_of_gt (R.pow_pos (R.ofNat_pos hb) (k + 1))
    have hfk_ne : R.ofNat (R.fact (k + 1)) ≠ 0 := R.ne_of_gt (R.ofNat_pos (R.fact_pos (k + 1)))
    have hbN : R.ofNat b ^ N = R.ofNat b ^ (k + 1) * R.ofNat b ^ (N - (k + 1)) := by
      have hsplit : N = (k + 1) + (N - (k + 1)) := by omega
      rw [← R_pow_add, ← hsplit]
    have hfN : R.ofNat (R.fact N) = R.ofNat (R.fact (k + 1)) * R.ofNat (R.fact N / R.fact (k + 1)) := by
      rw [← R.ofNat_mul]
      congr 1
      exact (Nat.mul_div_cancel' (fact_dvd_fact (k + 1) N hk)).symm
    unfold R.expTerm
    rw [hq_eq, R_pow_div hb_ne (k + 1), hbN, hfN, Poly.ofInt_mul, Poly.ofInt_mul, int_pow_to_R, int_pow_to_R]
    have hbn_eq : R.ofInt (b : Int) = R.ofNat b := rfl
    have hfn_eq : R.ofInt ((R.fact N / R.fact (k + 1)) : Int) = R.ofNat (R.fact N / R.fact (k + 1)) := rfl
    rw [hbn_eq, hfn_eq]
    rw [R.div_eq_mul_inv, R.div_eq_mul_inv]
    -- Clear R.inv (b^(k+1)) and R.inv (fact(k+1))
    have hcancel : ∀ A B C D E F : R, B ≠ 0 → D ≠ 0 →
        (A * R.inv B * R.inv D) * ((B * C) * (D * E)) = A * C * E := fun A B C D E F hB hD => by
      have h1 : (A * R.inv B * R.inv D) * ((B * C) * (D * E)) =
          A * ((R.inv B * B) * (R.inv D * D)) * C * E := by
        -- Pure commutative-associative rearrangement
        have r1 : (B * C) * (D * E) = (B * D) * (C * E) := by
          rw [R.mul_assoc B C, ← R.mul_assoc C D, R.mul_comm C D, R.mul_assoc D C, ← R.mul_assoc B D]
        rw [r1, R.mul_assoc A (R.inv B), R.mul_assoc A (R.inv B * R.inv D),
            ← R.mul_assoc (R.inv B * R.inv D) (B * D)]
        have r2 : (R.inv B * R.inv D) * (B * D) = (R.inv B * B) * (R.inv D * D) := by
          rw [R.mul_assoc (R.inv B), ← R.mul_assoc (R.inv D) B, R.mul_comm (R.inv D) B,
              R.mul_assoc B (R.inv D), ← R.mul_assoc (R.inv B) B]
        rw [r2, ← R.mul_assoc A, R.mul_assoc (A * ((R.inv B * B) * (R.inv D * D)))]
      rw [h1, R.inv_mul_cancel hB, R.inv_mul_cancel hD, R.one_mul, R.mul_one]
    exact hcancel (R.ofInt a ^ (k + 1)) (R.ofNat b ^ (k + 1)) (R.ofNat b ^ (N - (k + 1)))
      (R.ofNat (R.fact (k + 1))) (R.ofNat (R.fact N / R.fact (k + 1))) 0 hbk_ne hfk_ne

theorem exp_488_gt_130 : (130 : R) < R.exp (R.ofQ (Q.mk 122 25 (by decide))) := by
  have hx_nn : 0 ≤ R.ofQ (Q.mk 122 25 (by decide)) :=
    R.ofQ_le.mpr (by
      change ¬ QRep.lt ⟨122, 25, by decide⟩ (QRep.ofNat 0)
      unfold QRep.lt QRep.ofNat; decide)
  have hle : R.expSum (R.ofQ (Q.mk 122 25 (by decide))) 10 ≤ R.exp (R.ofQ (Q.mk 122 25 (by decide))) :=
    R.expSum_le_exp hx_nn 10
  have hD_pos : (0 : R) < R.ofNat 25 ^ (10 : Nat) * R.ofNat (R.fact 10) :=
    R.mul_pos (R.pow_pos (R.ofNat_pos (by decide)) 10) (R.ofNat_pos (R.fact_pos 10))
  have hsum_eq := expSum_ofQ_eq 122 25 (by decide) 10 10 (Nat.le_refl 10)
  have hint_lt : (130 : Int) * ((25 : Int) ^ (10 : Nat) * (R.fact 10 : Int)) < expSumNum 122 25 10 10 := by decide
  have hR_lt : R.ofInt ((130 : Int) * ((25 : Int) ^ (10 : Nat) * (R.fact 10 : Int))) <
      R.ofInt (expSumNum 122 25 10 10) := by
    unfold R.ofInt; apply R.ofQ_lt.mpr
    change QRep.lt (QRep.ofInt _) (QRep.ofInt _)
    unfold QRep.lt QRep.ofInt; simp only [Int.natCast_one, Int.mul_one]; exact hint_lt
  rw [Poly.ofInt_mul, Poly.ofInt_mul, int_pow_to_R, ← hsum_eq] at hR_lt
  have h130_lt : (130 : R) < R.expSum (R.ofQ (Q.mk 122 25 (by decide))) 10 := by
    have hm := R.mul_lt_mul_of_pos_right hR_lt (R.inv_pos hD_pos)
    have hL : R.ofInt 130 * (R.ofInt (25 : Int) ^ (10 : Nat) * R.ofInt (R.fact 10 : Int)) *
        R.inv (R.ofNat 25 ^ (10 : Nat) * R.ofNat (R.fact 10)) = 130 := by
      have heq1 : R.ofInt (25 : Int) = R.ofNat 25 := rfl
      have heq2 : R.ofInt (R.fact 10 : Int) = R.ofNat (R.fact 10) := rfl
      have heq3 : R.ofInt 130 = 130 := rfl
      rw [heq1, heq2, heq3, R.mul_assoc, R.mul_inv_cancel (R.ne_of_gt hD_pos), R.mul_one]
    rw [hL, R.mul_assoc, R.mul_inv_cancel (R.ne_of_gt hD_pos), R.mul_one] at hm
    exact hm
  exact R.lt_of_lt_of_le h130_lt hle

theorem exp_490_lt_135 : R.exp (R.ofQ (Q.mk 49 10 (by decide))) < (135 : R) := by
  have hx_nn : 0 ≤ R.ofQ (Q.mk 49 10 (by decide)) :=
    R.ofQ_le.mpr (by
      change ¬ QRep.lt ⟨49, 10, by decide⟩ (QRep.ofNat 0)
      unfold QRep.lt QRep.ofNat; decide)
  have hN10 : R.ofQ (Q.mk 49 10 (by decide)) * 2 ≤ R.ofNat (10 + 1) := by
    change R.ofQ (Q.mk 49 10 (by decide)) * R.ofQ (Q.ofNat 2) ≤ R.ofQ (Q.ofNat 11)
    rw [← R.ofQ_mul]; apply R.ofQ_le.mpr
    change ¬ QRep.lt (QRep.ofNat 11) (QRep.mul ⟨49, 10, by decide⟩ (QRep.ofNat 2))
    unfold QRep.lt QRep.mul QRep.ofNat; decide
  have hle : R.exp (R.ofQ (Q.mk 49 10 (by decide))) ≤
      R.expSum (R.ofQ (Q.mk 49 10 (by decide))) 10 + 2 * R.expTerm (R.ofQ (Q.mk 49 10 (by decide))) 11 :=
    R.exp_le_expSum_add hx_nn hN10
  -- Note expSum x 10 + 2 * expTerm x 11 = expSum x 11 + expTerm x 11
  -- Multiply by 10^11 * 11! using expSum_ofQ_eq at N = 11:
  have hD_pos : (0 : R) < R.ofNat 10 ^ (11 : Nat) * R.ofNat (R.fact 11) :=
    R.mul_pos (R.pow_pos (R.ofNat_pos (by decide)) 11) (R.ofNat_pos (R.fact_pos 11))
  have hs10 := expSum_ofQ_eq 49 10 (by decide) 11 10 (by decide)
  have hs11 := expSum_ofQ_eq 49 10 (by decide) 11 11 (Nat.le_refl 11)
  have hterm11 : R.expTerm (R.ofQ (Q.mk 49 10 (by decide))) 11 * (R.ofNat 10 ^ (11 : Nat) * R.ofNat (R.fact 11)) =
      R.ofInt (expSumNum 49 10 11 11 - expSumNum 49 10 11 10) := by
    have h1 : R.expSum (R.ofQ (Q.mk 49 10 (by decide))) 11 =
        R.expSum (R.ofQ (Q.mk 49 10 (by decide))) 10 + R.expTerm (R.ofQ (Q.mk 49 10 (by decide))) 11 := rfl
    have h2 := congrArg (· * (R.ofNat 10 ^ (11 : Nat) * R.ofNat (R.fact 11))) h1
    rw [R.right_distrib, hs11, hs10] at h2
    have h3 := congrArg (· - R.ofInt (expSumNum 49 10 11 10)) h2
    rw [R.add_sub_cancel_left] at h3
    rw [← h3, R.sub_eq_add_neg, ← Poly.ofInt_neg, ← Poly.ofInt_add]
    congr 1
  have hcomb : (R.expSum (R.ofQ (Q.mk 49 10 (by decide))) 10 + 2 * R.expTerm (R.ofQ (Q.mk 49 10 (by decide))) 11) *
      (R.ofNat 10 ^ (11 : Nat) * R.ofNat (R.fact 11)) =
      R.ofInt (expSumNum 49 10 11 10 + 2 * (expSumNum 49 10 11 11 - expSumNum 49 10 11 10)) := by
    rw [R.right_distrib, R.mul_assoc 2, hs10, hterm11, Poly.ofInt_add, Poly.ofInt_mul]
    rfl
  have hint_lt : expSumNum 49 10 11 10 + 2 * (expSumNum 49 10 11 11 - expSumNum 49 10 11 10) <
      (135 : Int) * ((10 : Int) ^ (11 : Nat) * (R.fact 11 : Int)) := by decide
  have hR_lt : R.ofInt (expSumNum 49 10 11 10 + 2 * (expSumNum 49 10 11 11 - expSumNum 49 10 11 10)) <
      R.ofInt ((135 : Int) * ((10 : Int) ^ (11 : Nat) * (R.fact 11 : Int))) := by
    unfold R.ofInt; apply R.ofQ_lt.mpr
    change QRep.lt (QRep.ofInt _) (QRep.ofInt _)
    unfold QRep.lt QRep.ofInt; simp only [Int.natCast_one, Int.mul_one]; exact hint_lt
  rw [← hcomb, Poly.ofInt_mul, Poly.ofInt_mul, int_pow_to_R] at hR_lt
  have hlt135 : R.expSum (R.ofQ (Q.mk 49 10 (by decide))) 10 + 2 * R.expTerm (R.ofQ (Q.mk 49 10 (by decide))) 11 < 135 := by
    have hm := R.mul_lt_mul_of_pos_right hR_lt (R.inv_pos hD_pos)
    have hR : R.ofInt 135 * (R.ofInt (10 : Int) ^ (11 : Nat) * R.ofInt (R.fact 11 : Int)) *
        R.inv (R.ofNat 10 ^ (11 : Nat) * R.ofNat (R.fact 11)) = 135 := by
      have heq1 : R.ofInt (10 : Int) = R.ofNat 10 := rfl
      have heq2 : R.ofInt (R.fact 11 : Int) = R.ofNat (R.fact 11) := rfl
      have heq3 : R.ofInt 135 = 135 := rfl
      rw [heq1, heq2, heq3, R.mul_assoc, R.mul_inv_cancel (R.ne_of_gt hD_pos), R.mul_one]
    rw [hR, R.mul_assoc, R.mul_inv_cancel (R.ne_of_gt hD_pos), R.mul_one] at hm
    exact hm
  exact R.lt_of_le_of_lt hle hlt135

-- Helper: (E - 1)/(E + 1) is strictly increasing in E > 0
theorem cayley_strictMono {E1 E2 : R} (hE1 : 0 < E1) (h12 : E1 < E2) :
    (E1 - 1) / (E1 + 1) < (E2 - 1) / (E2 + 1) := by
  have hd1 : 0 < E1 + 1 := R.lt_trans R.zero_lt_one (by have := R.add_lt_add_right hE1 (1 : R); rwa [R.zero_add] at this)
  have hd2 : 0 < E2 + 1 := R.lt_trans R.zero_lt_one (by have := R.add_lt_add_right (R.lt_trans hE1 h12) (1 : R); rwa [R.zero_add] at this)
  have h1 : (E1 - 1) * (E2 + 1) < (E2 - 1) * (E1 + 1) := by
    have hdiff : (E2 - 1) * (E1 + 1) - (E1 - 1) * (E2 + 1) = 2 * (E2 - E1) := by
      have h2eq : 2 * (E2 - E1) = (E2 - E1) + (E2 - E1) := by
        have h11 : (2 : R) = 1 + 1 := by change R.ofNat 2 = R.ofNat 1 + R.ofNat 1; rw [← R.ofNat_add]
        calc 2 * (E2 - E1) = (1 + 1) * (E2 - E1) := by rw [h11]
          _ = 1 * (E2 - E1) + 1 * (E2 - E1) := R.right_distrib _ _ _
          _ = (E2 - E1) + (E2 - E1) := by rw [R.one_mul]
      rw [R.sub_mul, R.sub_mul, R.left_distrib, R.left_distrib E1, R.mul_one, R.mul_one, R.one_mul, R.one_mul,
          R.mul_comm E1 E2, h2eq,
          R.sub_eq_add_neg (E2 * E1 + E2), R.sub_eq_add_neg (E2 * E1 + E1),
          R.sub_eq_add_neg (E2 * E1 + E2 + -(E1 + 1)), R.sub_eq_add_neg E2,
          R.neg_add, R.neg_add, R.neg_add, R.neg_neg]
      have s1 : E2 * E1 + E2 + (-E1 + -1) = E2 * E1 + (E2 + -E1) + -1 := by
        rw [R.add_assoc (E2 * E1), ← R.add_assoc E2, ← R.add_assoc]
      have s2 : -(E2 * E1) + -E1 + (E2 + 1) = -(E2 * E1) + (E2 + -E1) + 1 := by
        rw [R.add_assoc (-(E2 * E1)), ← R.add_assoc (-E1), R.add_comm (-E1) E2, ← R.add_assoc]
      rw [s1, s2]
      calc (E2 * E1 + (E2 + -E1) + -1) + (-(E2 * E1) + (E2 + -E1) + 1)
          = ((E2 * E1 + (E2 + -E1)) + (-(E2 * E1) + (E2 + -E1))) + (-1 + 1) := by
            rw [R.add_assoc _ (-1), ← R.add_assoc (-1), R.add_comm (-1) (-(E2 * E1) + (E2 + -E1)),
                R.add_assoc (-(E2 * E1) + (E2 + -E1)), ← R.add_assoc]
        _ = (E2 * E1 + -(E2 * E1)) + ((E2 + -E1) + (E2 + -E1)) := by
            rw [R.neg_add_cancel, R.add_zero, R.add_assoc (E2 * E1), ← R.add_assoc (E2 + -E1),
                R.add_comm (E2 + -E1) (-(E2 * E1)), R.add_assoc (-(E2 * E1)), ← R.add_assoc (E2 * E1)]
        _ = (E2 + -E1) + (E2 + -E1) := by rw [R.add_neg_cancel, R.zero_add]
    exact R.sub_pos.mp (hdiff ▸ R.mul_pos R.zero_lt_two (R.sub_pos.mpr h12))
  have hm := R.mul_lt_mul_of_pos_right h1 (R.mul_pos (R.inv_pos hd1) (R.inv_pos hd2))
  have hL : (E1 - 1) * (E2 + 1) * (R.inv (E1 + 1) * R.inv (E2 + 1)) = (E1 - 1) / (E1 + 1) := by
    rw [R.mul_assoc (E1 - 1), ← R.mul_assoc (E2 + 1), R.mul_comm (E2 + 1) (R.inv (E1 + 1)),
        R.mul_assoc (R.inv (E1 + 1)), R.mul_inv_cancel (R.ne_of_gt hd2), R.mul_one]; rfl
  have hR : (E2 - 1) * (E1 + 1) * (R.inv (E1 + 1) * R.inv (E2 + 1)) = (E2 - 1) / (E2 + 1) := by
    rw [R.mul_assoc (E2 - 1), ← R.mul_assoc (E1 + 1), R.mul_inv_cancel (R.ne_of_gt hd1), R.one_mul]; rfl
  rwa [hL, hR] at hm

theorem tanh_244_gt : R.ofQ (Q.mk 129 131 (by decide)) < R.tanh (R.ofQ (Q.mk 244 100 (by decide))) := by
  unfold R.tanh
  have h2x : 2 * R.ofQ (Q.mk 244 100 (by decide)) = R.ofQ (Q.mk 122 25 (by decide)) := by
    change R.ofQ (Q.ofNat 2) * R.ofQ (Q.mk 244 100 (by decide)) = R.ofQ (Q.mk 122 25 (by decide))
    rw [← R.ofQ_mul]; congr 1; apply Quotient.sound
    change QRep.Equiv (QRep.mul (QRep.ofNat 2) ⟨244, 100, by decide⟩) ⟨122, 25, by decide⟩
    unfold QRep.Equiv QRep.mul QRep.ofNat; decide
  rw [h2x]
  have hc := cayley_strictMono (R.ofNat_pos (by decide : 0 < 130)) exp_488_gt_130
  have heq : (R.ofNat 130 - 1) / (R.ofNat 130 + 1) = R.ofQ (Q.mk 129 131 (by decide)) := by
    have h129 : R.ofNat 130 - 1 = R.ofQ (Q.ofNat 129) := by
      change R.ofQ (Q.ofNat 130) - R.ofQ (Q.ofNat 1) = R.ofQ (Q.ofNat 129)
      rw [← R.ofQ_sub]; congr 1
    have h131 : R.ofNat 130 + 1 = R.ofQ (Q.ofNat 131) := by
      change R.ofQ (Q.ofNat 130) + R.ofQ (Q.ofNat 1) = R.ofQ (Q.ofNat 131)
      rw [← R.ofQ_add, ← Q.ofNat_add]
    rw [h129, h131, R.div_eq_mul_inv, ← R.ofQ_inv (by
      intro h; have hp : (0 : Q) < Q.ofNat 131 := Q.ofNat_pos (by decide); rw [h] at hp; exact Q.lt_irrefl 0 hp),
      ← R.ofQ_mul]; congr 1
  rwa [heq] at hc

theorem tanh_245_lt : R.tanh (R.ofQ (Q.mk 245 100 (by decide))) < R.ofQ (Q.mk 67 68 (by decide)) := by
  unfold R.tanh
  have h2x : 2 * R.ofQ (Q.mk 245 100 (by decide)) = R.ofQ (Q.mk 49 10 (by decide)) := by
    change R.ofQ (Q.ofNat 2) * R.ofQ (Q.mk 245 100 (by decide)) = R.ofQ (Q.mk 49 10 (by decide))
    rw [← R.ofQ_mul]; congr 1; apply Quotient.sound
    change QRep.Equiv (QRep.mul (QRep.ofNat 2) ⟨245, 100, by decide⟩) ⟨49, 10, by decide⟩
    unfold QRep.Equiv QRep.mul QRep.ofNat; decide
  rw [h2x]
  have hc := cayley_strictMono (R.exp_pos _) exp_490_lt_135
  have heq : ((135 : R) - 1) / ((135 : R) + 1) = R.ofQ (Q.mk 67 68 (by decide)) := by
    have h134 : (135 : R) - 1 = R.ofQ (Q.ofNat 134) := by
      change R.ofQ (Q.ofNat 135) - R.ofQ (Q.ofNat 1) = R.ofQ (Q.ofNat 134)
      rw [← R.ofQ_sub]; congr 1
    have h136 : (135 : R) + 1 = R.ofQ (Q.ofNat 136) := by
      change R.ofQ (Q.ofNat 135) + R.ofQ (Q.ofNat 1) = R.ofQ (Q.ofNat 136)
      rw [← R.ofQ_add, ← Q.ofNat_add]
    rw [h134, h136, R.div_eq_mul_inv, ← R.ofQ_inv (by
      intro h; have hp : (0 : Q) < Q.ofNat 136 := Q.ofNat_pos (by decide); rw [h] at hp; exact Q.lt_irrefl 0 hp),
      ← R.ofQ_mul]
    congr 1; apply Quotient.sound
    change QRep.Equiv (QRep.mul (QRep.ofNat 134) (QRep.inv (QRep.ofNat 136))) ⟨67, 68, by decide⟩
    unfold QRep.Equiv QRep.mul QRep.inv QRep.ofNat; decide
  rwa [heq] at hc

theorem G_244_pos : 0 < G (R.ofQ (Q.mk 244 100 (by decide))) := by
  unfold G
  have ht_gt := tanh_244_gt
  have h129_pos : (0 : R) < R.ofQ (Q.mk 129 131 (by decide)) := R.ofQ_lt.mpr (by
    change QRep.lt (QRep.ofNat 0) ⟨129, 131, by decide⟩; unfold QRep.lt QRep.ofNat; decide)
  have ht_pos : 0 < R.tanh (R.ofQ (Q.mk 244 100 (by decide))) := R.lt_trans h129_pos ht_gt
  have hs_gt : R.ofQ (Q.mk 1403 1000 (by decide)) < R.sqrt (1 + R.tanh (R.ofQ (Q.mk 244 100 (by decide))) * R.tanh (R.ofQ (Q.mk 244 100 (by decide)))) := by
    have hq_sq : R.ofQ (Q.mk 1403 1000 (by decide)) * R.ofQ (Q.mk 1403 1000 (by decide)) <
        1 + R.ofQ (Q.mk 129 131 (by decide)) * R.ofQ (Q.mk 129 131 (by decide)) := by
      change R.ofQ _ * R.ofQ _ < R.ofQ (Q.ofNat 1) + R.ofQ _ * R.ofQ _
      rw [← R.ofQ_mul, ← R.ofQ_mul, ← R.ofQ_add]
      apply R.ofQ_lt.mpr
      change QRep.lt (QRep.mul ⟨1403, 1000, by decide⟩ ⟨1403, 1000, by decide⟩)
        (QRep.add (QRep.ofNat 1) (QRep.mul ⟨129, 131, by decide⟩ ⟨129, 131, by decide⟩))
      unfold QRep.lt QRep.mul QRep.add QRep.ofNat; decide
    have ht2_gt : R.ofQ (Q.mk 129 131 (by decide)) * R.ofQ (Q.mk 129 131 (by decide)) <
        R.tanh (R.ofQ (Q.mk 244 100 (by decide))) * R.tanh (R.ofQ (Q.mk 244 100 (by decide))) :=
      R.lt_trans (R.mul_lt_mul_of_pos_right ht_gt h129_pos) (R.mul_lt_mul_of_pos_left ht_gt ht_pos)
    have hlt := R.lt_trans hq_sq (R.add_lt_add_left ht2_gt 1)
    have h1403_nn : 0 ≤ R.ofQ (Q.mk 1403 1000 (by decide)) := R.ofQ_le.mpr (by
      change ¬ QRep.lt ⟨1403, 1000, by decide⟩ (QRep.ofNat 0); unfold QRep.lt QRep.ofNat; decide)
    have hsq := R.sqrt_strictMono (R.mul_nonneg h1403_nn h1403_nn) hlt
    rwa [R.sqrt_unique h1403_nn rfl] at hsq
  have h1403_pos : (0 : R) < R.ofQ (Q.mk 1403 1000 (by decide)) := R.ofQ_lt.mpr (by
    change QRep.lt (QRep.ofNat 0) ⟨1403, 1000, by decide⟩; unfold QRep.lt QRep.ofNat; decide)
  have hA_gt : 3 - 2 / R.ofQ (Q.mk 1403 1000 (by decide)) <
      3 - 2 / R.sqrt (1 + R.tanh (R.ofQ (Q.mk 244 100 (by decide))) * R.tanh (R.ofQ (Q.mk 244 100 (by decide)))) := by
    have hinv := R.inv_lt_inv h1403_pos hs_gt
    exact R.add_lt_add_left (R.neg_lt_neg (R.mul_lt_mul_of_pos_left hinv R.zero_lt_two)) 3
  have hAq_eq : 3 - 2 / R.ofQ (Q.mk 1403 1000 (by decide)) = R.ofQ (Q.mk 2209 1403 (by decide)) := by
    change R.ofQ (Q.ofNat 3) - R.ofQ (Q.ofNat 2) * R.inv (R.ofQ (Q.mk 1403 1000 (by decide))) = _
    rw [← R.ofQ_inv (by
      intro h; have hp := R.ofQ_lt.mp h1403_pos; rw [h] at hp; exact Q.lt_irrefl 0 hp),
      ← R.ofQ_mul, ← R.ofQ_sub]; congr 1
  rw [hAq_eq] at hA_gt
  have h2209_pos : (0 : R) < R.ofQ (Q.mk 2209 1403 (by decide)) := R.ofQ_lt.mpr (by
    change QRep.lt (QRep.ofNat 0) ⟨2209, 1403, by decide⟩; unfold QRep.lt QRep.ofNat; decide)
  have hA_pos : 0 < 3 - 2 / R.sqrt (1 + R.tanh (R.ofQ (Q.mk 244 100 (by decide))) * R.tanh (R.ofQ (Q.mk 244 100 (by decide)))) :=
    R.lt_trans h2209_pos hA_gt
  have hA2_gt : R.ofQ (Q.mk 2209 1403 (by decide)) * R.ofQ (Q.mk 2209 1403 (by decide)) <
      (3 - 2 / R.sqrt (1 + R.tanh (R.ofQ (Q.mk 244 100 (by decide))) * R.tanh (R.ofQ (Q.mk 244 100 (by decide))))) *
      (3 - 2 / R.sqrt (1 + R.tanh (R.ofQ (Q.mk 244 100 (by decide))) * R.tanh (R.ofQ (Q.mk 244 100 (by decide))))) :=
    R.lt_trans (R.mul_lt_mul_of_pos_right hA_gt h2209_pos) (R.mul_lt_mul_of_pos_left hA_gt hA_pos)
  have hprod_gt : R.ofQ (Q.mk 129 131 (by decide)) * (R.ofQ (Q.mk 2209 1403 (by decide)) * R.ofQ (Q.mk 2209 1403 (by decide))) <
      R.tanh (R.ofQ (Q.mk 244 100 (by decide))) *
      ((3 - 2 / R.sqrt (1 + R.tanh (R.ofQ (Q.mk 244 100 (by decide))) * R.tanh (R.ofQ (Q.mk 244 100 (by decide))))) *
       (3 - 2 / R.sqrt (1 + R.tanh (R.ofQ (Q.mk 244 100 (by decide))) * R.tanh (R.ofQ (Q.mk 244 100 (by decide)))))) :=
    R.lt_trans (R.mul_lt_mul_of_pos_right ht_gt (R.mul_pos h2209_pos h2209_pos))
      (R.mul_lt_mul_of_pos_left hA2_gt ht_pos)
  have hq_gt : R.ofQ (Q.mk 244 100 (by decide)) <
      R.ofQ (Q.mk 129 131 (by decide)) * (R.ofQ (Q.mk 2209 1403 (by decide)) * R.ofQ (Q.mk 2209 1403 (by decide))) := by
    rw [← R.ofQ_mul, ← R.ofQ_mul]; apply R.ofQ_lt.mpr
    change QRep.lt ⟨244, 100, by decide⟩ (QRep.mul ⟨129, 131, by decide⟩ (QRep.mul ⟨2209, 1403, by decide⟩ ⟨2209, 1403, by decide⟩))
    unfold QRep.lt QRep.mul; decide
  exact R.sub_pos.mpr (R.lt_trans hq_gt hprod_gt)

theorem G_245_neg : G (R.ofQ (Q.mk 245 100 (by decide))) < 0 := by
  unfold G
  have ht_lt := tanh_245_lt
  have h245_pos : (0 : R) < R.ofQ (Q.mk 245 100 (by decide)) := R.ofQ_lt.mpr (by
    change QRep.lt (QRep.ofNat 0) ⟨245, 100, by decide⟩; unfold QRep.lt QRep.ofNat; decide)
  have ht_pos : 0 < R.tanh (R.ofQ (Q.mk 245 100 (by decide))) := R.tanh_pos h245_pos
  have h67_pos : (0 : R) < R.ofQ (Q.mk 67 68 (by decide)) := R.lt_trans ht_pos ht_lt
  have hs_lt : R.sqrt (1 + R.tanh (R.ofQ (Q.mk 245 100 (by decide))) * R.tanh (R.ofQ (Q.mk 245 100 (by decide)))) <
      R.ofQ (Q.mk 1404 1000 (by decide)) := by
    have hq_sq : 1 + R.ofQ (Q.mk 67 68 (by decide)) * R.ofQ (Q.mk 67 68 (by decide)) <
        R.ofQ (Q.mk 1404 1000 (by decide)) * R.ofQ (Q.mk 1404 1000 (by decide)) := by
      change R.ofQ (Q.ofNat 1) + R.ofQ _ * R.ofQ _ < R.ofQ _ * R.ofQ _
      rw [← R.ofQ_mul, ← R.ofQ_mul, ← R.ofQ_add]
      apply R.ofQ_lt.mpr
      change QRep.lt (QRep.add (QRep.ofNat 1) (QRep.mul ⟨67, 68, by decide⟩ ⟨67, 68, by decide⟩))
        (QRep.mul ⟨1404, 1000, by decide⟩ ⟨1404, 1000, by decide⟩)
      unfold QRep.lt QRep.mul QRep.add QRep.ofNat; decide
    have ht2_lt : R.tanh (R.ofQ (Q.mk 245 100 (by decide))) * R.tanh (R.ofQ (Q.mk 245 100 (by decide))) <
        R.ofQ (Q.mk 67 68 (by decide)) * R.ofQ (Q.mk 67 68 (by decide)) :=
      R.lt_trans (R.mul_lt_mul_of_pos_right ht_lt ht_pos) (R.mul_lt_mul_of_pos_left ht_lt h67_pos)
    have hlt := R.lt_trans (R.add_lt_add_left ht2_lt 1) hq_sq
    have h1t2_nn : 0 ≤ 1 + R.tanh (R.ofQ (Q.mk 245 100 (by decide))) * R.tanh (R.ofQ (Q.mk 245 100 (by decide))) :=
      R.le_of_lt (R.lt_trans R.zero_lt_one (by have := R.add_lt_add_left (R.mul_pos ht_pos ht_pos) (1 : R); rwa [R.add_zero] at this))
    have h1404_nn : 0 ≤ R.ofQ (Q.mk 1404 1000 (by decide)) := R.ofQ_le.mpr (by
      change ¬ QRep.lt ⟨1404, 1000, by decide⟩ (QRep.ofNat 0); unfold QRep.lt QRep.ofNat; decide)
    have hsq := R.sqrt_strictMono h1t2_nn hlt
    rwa [R.sqrt_unique h1404_nn rfl] at hsq
  have hs_pos : 0 < R.sqrt (1 + R.tanh (R.ofQ (Q.mk 245 100 (by decide))) * R.tanh (R.ofQ (Q.mk 245 100 (by decide)))) :=
    R.sqrt_pos (R.lt_trans R.zero_lt_one (by have := R.add_lt_add_left (R.mul_pos ht_pos ht_pos) (1 : R); rwa [R.add_zero] at this))
  have hA_lt : 3 - 2 / R.sqrt (1 + R.tanh (R.ofQ (Q.mk 245 100 (by decide))) * R.tanh (R.ofQ (Q.mk 245 100 (by decide)))) <
      3 - 2 / R.ofQ (Q.mk 1404 1000 (by decide)) := by
    have hinv := R.inv_lt_inv hs_pos hs_lt
    exact R.add_lt_add_left (R.neg_lt_neg (R.mul_lt_mul_of_pos_left hinv R.zero_lt_two)) 3
  have h1404_pos : (0 : R) < R.ofQ (Q.mk 1404 1000 (by decide)) := R.ofQ_lt.mpr (by
    change QRep.lt (QRep.ofNat 0) ⟨1404, 1000, by decide⟩; unfold QRep.lt QRep.ofNat; decide)
  have hAq_eq : 3 - 2 / R.ofQ (Q.mk 1404 1000 (by decide)) = R.ofQ (Q.mk 2212 1404 (by decide)) := by
    change R.ofQ (Q.ofNat 3) - R.ofQ (Q.ofNat 2) * R.inv (R.ofQ (Q.mk 1404 1000 (by decide))) = _
    rw [← R.ofQ_inv (by
      intro h; have hp := R.ofQ_lt.mp h1404_pos; rw [h] at hp; exact Q.lt_irrefl 0 hp),
      ← R.ofQ_mul, ← R.ofQ_sub]; congr 1
  rw [hAq_eq] at hA_lt
  have hA_pos : 0 < 3 - 2 / R.sqrt (1 + R.tanh (R.ofQ (Q.mk 245 100 (by decide))) * R.tanh (R.ofQ (Q.mk 245 100 (by decide)))) := by
    have hs_gt1 : 1 < R.sqrt (1 + R.tanh (R.ofQ (Q.mk 245 100 (by decide))) * R.tanh (R.ofQ (Q.mk 245 100 (by decide)))) := by
      have hsq1 : R.sqrt 1 = 1 := R.sqrt_unique (R.le_of_lt R.zero_lt_one) (R.mul_one 1)
      have hlt := R.sqrt_strictMono (R.le_of_lt R.zero_lt_one) (show 1 < 1 + R.tanh (R.ofQ (Q.mk 245 100 (by decide))) * R.tanh (R.ofQ (Q.mk 245 100 (by decide))) from by
        have := R.add_lt_add_left (R.mul_pos ht_pos ht_pos) (1 : R); rwa [R.add_zero] at this)
      rwa [hsq1] at hlt
    have hinv : R.inv (R.sqrt (1 + R.tanh (R.ofQ (Q.mk 245 100 (by decide))) * R.tanh (R.ofQ (Q.mk 245 100 (by decide))))) < 1 := by
      have := R.inv_lt_inv R.zero_lt_one hs_gt1
      have h1 : R.inv (1 : R) = 1 := by have h := R.mul_inv_cancel (R.ne_of_gt R.zero_lt_one); rwa [R.one_mul] at h
      rwa [h1] at this
    have hm := R.mul_lt_mul_of_pos_left hinv R.zero_lt_two; rw [R.mul_one] at hm
    exact R.sub_pos.mpr (R.lt_trans hm (R.ofNat_lt (by decide : 2 < 3)))
  have h2212_pos : (0 : R) < R.ofQ (Q.mk 2212 1404 (by decide)) := R.lt_trans hA_pos hA_lt
  have hA2_lt : (3 - 2 / R.sqrt (1 + R.tanh (R.ofQ (Q.mk 245 100 (by decide))) * R.tanh (R.ofQ (Q.mk 245 100 (by decide))))) *
      (3 - 2 / R.sqrt (1 + R.tanh (R.ofQ (Q.mk 245 100 (by decide))) * R.tanh (R.ofQ (Q.mk 245 100 (by decide))))) <
      R.ofQ (Q.mk 2212 1404 (by decide)) * R.ofQ (Q.mk 2212 1404 (by decide)) :=
    R.lt_trans (R.mul_lt_mul_of_pos_right hA_lt hA_pos) (R.mul_lt_mul_of_pos_left hA_lt h2212_pos)
  have hprod_lt : R.tanh (R.ofQ (Q.mk 245 100 (by decide))) *
      ((3 - 2 / R.sqrt (1 + R.tanh (R.ofQ (Q.mk 245 100 (by decide))) * R.tanh (R.ofQ (Q.mk 245 100 (by decide))))) *
       (3 - 2 / R.sqrt (1 + R.tanh (R.ofQ (Q.mk 245 100 (by decide))) * R.tanh (R.ofQ (Q.mk 245 100 (by decide)))))) <
      R.ofQ (Q.mk 67 68 (by decide)) * (R.ofQ (Q.mk 2212 1404 (by decide)) * R.ofQ (Q.mk 2212 1404 (by decide))) :=
    R.lt_trans (R.mul_lt_mul_of_pos_left hA2_lt ht_pos)
      (R.mul_lt_mul_of_pos_right ht_lt (R.mul_pos h2212_pos h2212_pos))
  have hq_lt : R.ofQ (Q.mk 67 68 (by decide)) * (R.ofQ (Q.mk 2212 1404 (by decide)) * R.ofQ (Q.mk 2212 1404 (by decide))) <
      R.ofQ (Q.mk 245 100 (by decide)) := by
    rw [← R.ofQ_mul, ← R.ofQ_mul]; apply R.ofQ_lt.mpr
    change QRep.lt (QRep.mul ⟨67, 68, by decide⟩ (QRep.mul ⟨2212, 1404, by decide⟩ ⟨2212, 1404, by decide⟩)) ⟨245, 100, by decide⟩
    unfold QRep.lt QRep.mul; decide
  have hfinal := R.lt_trans hprod_lt hq_lt
  exact R.neg_pos.mp (by rw [R.neg_sub]; exact R.sub_pos.mpr hfinal)

-- Existence, uniqueness, and sign chart of the unique positive root ξ₀ of G(ξ) = 0
theorem G_unique_root :
    ∃ ξ₀ : R,
      R.ofQ (Q.mk 244 100 (by decide)) < ξ₀ ∧
      ξ₀ < R.ofQ (Q.mk 245 100 (by decide)) ∧
      G ξ₀ = 0 ∧
      (∀ ξ : R, 0 < ξ → ξ < ξ₀ → 0 < G ξ) ∧
      (∀ ξ : R, ξ₀ < ξ → G ξ < 0) := by
  let ufun : R → R := fun x => R.sqrt (1 + R.tanh x * R.tanh x) - 1
  have hu_pos : ∀ x : R, 0 < x → 0 < ufun x := fun x hx => by
    dsimp only [ufun]
    have hsq1 : R.sqrt 1 = 1 := R.sqrt_unique (R.le_of_lt R.zero_lt_one) (R.mul_one 1)
    have hlt := R.sqrt_strictMono (R.le_of_lt R.zero_lt_one) (show 1 < 1 + R.tanh x * R.tanh x from by
      have := R.add_lt_add_left (R.mul_pos (R.tanh_pos hx) (R.tanh_pos hx)) (1 : R); rwa [R.add_zero] at this)
    rw [hsq1] at hlt; exact R.sub_pos.mpr hlt
  have hu_strictMono : ∀ x y : R, 0 ≤ x → x < y → ufun x < ufun y := fun x y hx hxy => by
    dsimp only [ufun]
    have htx_nn : 0 ≤ R.tanh x := by
      rcases R.le_iff_lt_or_eq.mp hx with hpos | rfl
      · exact R.le_of_lt (R.tanh_pos hpos)
      · rw [R.tanh_zero]; exact R.le_refl 0
    have hty_pos : 0 < R.tanh y := R.tanh_pos (R.lt_of_le_of_lt hx hxy)
    have htxy : R.tanh x < R.tanh y := R.tanh_strictMono hxy
    have ht2 : R.tanh x * R.tanh x < R.tanh y * R.tanh y :=
      R.lt_of_le_of_lt (R.mul_le_mul_of_nonneg_right (R.le_of_lt htxy) htx_nn)
        (R.mul_lt_mul_of_pos_left htxy hty_pos)
    have h1t2_nn : 0 ≤ 1 + R.tanh x * R.tanh x := R.le_of_lt (R.lt_of_lt_of_le R.zero_lt_one (by
      have := R.add_le_add (R.le_refl (1 : R)) (R.mul_nonneg htx_nn htx_nn); rwa [R.add_zero] at this))
    exact R.add_lt_add_right (R.sqrt_strictMono h1t2_nn (R.add_lt_add_left ht2 1)) (-1)
  -- Continuity of x ↦ P (ufun x) on [0, 244/100]
  have hP_cont : R.ContinuousOn (fun x => P (ufun x)) 0 (R.ofQ (Q.mk 244 100 (by decide))) := by
    intro x _ _
    have h1t2_pos : 0 < 1 + R.tanh x * R.tanh x := by
      have hsq : 0 ≤ R.tanh x * R.tanh x := by
        rcases R.lt_trichotomy (R.tanh x) 0 with hl | heq | hg
        · exact R.le_of_lt (by have := R.mul_pos (R.neg_pos.mpr hl) (R.neg_pos.mpr hl); rwa [R.neg_mul, R.mul_neg, R.neg_neg] at this)
        · rw [heq, R.zero_mul]; exact R.le_refl 0
        · exact R.le_of_lt (R.mul_pos hg hg)
      have := R.add_le_add (R.le_refl (1 : R)) hsq; rw [R.add_zero] at this
      exact R.lt_of_lt_of_le R.zero_lt_one this
    have hu_deriv : ∃ du, R.HasDerivAt ufun du x := by
      have ht := R.hasDerivAt_tanh x
      have ht2 := R.hasDerivAt_mul ht ht
      have h1t2 := R.hasDerivAt_add (R.hasDerivAt_const 1 x) ht2
      have hsq := R.hasDerivAt_comp (f := R.sqrt) (g := fun t => 1 + R.tanh t * R.tanh t) (R.hasDerivAt_sqrt h1t2_pos) h1t2
      exact ⟨_, R.hasDerivAt_sub hsq (R.hasDerivAt_const 1 x)⟩
    rcases hu_deriv with ⟨du, hdu⟩
    have hpow_d : ∀ n : Nat, ∃ d, R.HasDerivAt (fun t => ufun t ^ n) d x := by
      intro n
      induction n with
      | zero => exact ⟨0, R.hasDerivAt_const 1 x⟩
      | succ n ih => rcases ih with ⟨dn, hdn⟩; exact ⟨_, R.hasDerivAt_mul hdn hdu⟩
    rcases hpow_d 5 with ⟨d5, hd5⟩
    rcases hpow_d 4 with ⟨d4, hd4⟩
    rcases hpow_d 3 with ⟨d3, hd3⟩
    rcases hpow_d 2 with ⟨d2, hd2⟩
    have hP_d := R.hasDerivAt_sub
      (R.hasDerivAt_sub
        (R.hasDerivAt_add
          (R.hasDerivAt_add
            (R.hasDerivAt_add
              (R.hasDerivAt_mul (R.hasDerivAt_const 9 x) hd5)
              (R.hasDerivAt_mul (R.hasDerivAt_const 54 x) hd4))
            (R.hasDerivAt_mul (R.hasDerivAt_const 114 x) hd3))
          (R.hasDerivAt_mul (R.hasDerivAt_const 84 x) hd2))
        (R.hasDerivAt_mul (R.hasDerivAt_const 11 x) hdu))
      (R.hasDerivAt_const 10 x)
    exact R.hasDerivAt_imp_continuousAt hP_d
  have hP0_neg : P (ufun 0) < 0 := by
    have hu0 : ufun 0 = 0 := by
      dsimp only [ufun]; rw [R.tanh_zero, R.zero_mul, R.add_zero]
      have hsq1 : R.sqrt 1 = 1 := R.sqrt_unique (R.le_of_lt R.zero_lt_one) (R.mul_one 1)
      rw [hsq1, R.sub_self]
    rw [hu0]; unfold P
    have h0p : ∀ n : Nat, 0 < n → (0 : R) ^ n = 0 := fun n hn => by
      cases n with
      | zero => omega
      | succ n => rw [R.pow_succ, R.mul_zero]
    rw [h0p 5 (by decide), h0p 4 (by decide), h0p 3 (by decide), h0p 2 (by decide),
        R.mul_zero, R.mul_zero, R.mul_zero, R.mul_zero, R.mul_zero,
        R.add_zero, R.add_zero, R.add_zero, R.sub_zero, R.zero_sub]
    exact R.neg_lt_neg (R.ofNat_pos (by decide : 0 < 10)) |> fun h => by rwa [R.neg_zero] at h
  have hP244_pos : 0 < P (ufun (R.ofQ (Q.mk 244 100 (by decide)))) := by
    -- ufun(244/100) > 1/3 and P(1/3) = 16/27 > 0, and P(u)/u is strictly increasing on (0, ∞)!
    have hu_gt_third : R.ofQ (Q.mk 1 3 (by decide)) < ufun (R.ofQ (Q.mk 244 100 (by decide))) := by
      dsimp only [ufun]
      have ht_gt := tanh_244_gt
      have h129_pos : (0 : R) < R.ofQ (Q.mk 129 131 (by decide)) := R.ofQ_lt.mpr (by
        change QRep.lt (QRep.ofNat 0) ⟨129, 131, by decide⟩; unfold QRep.lt QRep.ofNat; decide)
      have ht_pos : 0 < R.tanh (R.ofQ (Q.mk 244 100 (by decide))) := R.lt_trans h129_pos ht_gt
      have ht2_gt : R.ofQ (Q.mk 129 131 (by decide)) * R.ofQ (Q.mk 129 131 (by decide)) <
          R.tanh (R.ofQ (Q.mk 244 100 (by decide))) * R.tanh (R.ofQ (Q.mk 244 100 (by decide))) :=
        R.lt_trans (R.mul_lt_mul_of_pos_right ht_gt h129_pos) (R.mul_lt_mul_of_pos_left ht_gt ht_pos)
      have h43_sq : R.ofQ (Q.mk 4 3 (by decide)) * R.ofQ (Q.mk 4 3 (by decide)) <
          1 + R.ofQ (Q.mk 129 131 (by decide)) * R.ofQ (Q.mk 129 131 (by decide)) := by
        change R.ofQ _ * R.ofQ _ < R.ofQ (Q.ofNat 1) + R.ofQ _ * R.ofQ _
        rw [← R.ofQ_mul, ← R.ofQ_mul, ← R.ofQ_add]; apply R.ofQ_lt.mpr
        change QRep.lt (QRep.mul ⟨4, 3, by decide⟩ ⟨4, 3, by decide⟩)
          (QRep.add (QRep.ofNat 1) (QRep.mul ⟨129, 131, by decide⟩ ⟨129, 131, by decide⟩))
        unfold QRep.lt QRep.mul QRep.add QRep.ofNat; decide
      have h43_nn : 0 ≤ R.ofQ (Q.mk 4 3 (by decide)) := R.ofQ_le.mpr (by
        change ¬ QRep.lt ⟨4, 3, by decide⟩ (QRep.ofNat 0); unfold QRep.lt QRep.ofNat; decide)
      have hs_gt : R.ofQ (Q.mk 4 3 (by decide)) < R.sqrt (1 + R.tanh (R.ofQ (Q.mk 244 100 (by decide))) * R.tanh (R.ofQ (Q.mk 244 100 (by decide)))) := by
        have hsq := R.sqrt_strictMono (R.mul_nonneg h43_nn h43_nn) (R.lt_trans h43_sq (R.add_lt_add_left ht2_gt 1))
        rwa [R.sqrt_unique h43_nn rfl] at hsq
      have h13 : R.ofQ (Q.mk 1 3 (by decide)) = R.ofQ (Q.mk 4 3 (by decide)) - 1 := by
        change R.ofQ (Q.mk 1 3 (by decide)) = R.ofQ (Q.mk 4 3 (by decide)) - R.ofQ (Q.ofNat 1)
        rw [← R.ofQ_sub]; congr 1
      rw [h13]; exact R.add_lt_add_right hs_gt (-1)
    have hthird_pos : (0 : R) < R.ofQ (Q.mk 1 3 (by decide)) := R.ofQ_lt.mpr (by
      change QRep.lt (QRep.ofNat 0) ⟨1, 3, by decide⟩; unfold QRep.lt QRep.ofNat; decide)
    have hP_third_pos : 0 < P (R.ofQ (Q.mk 1 3 (by decide))) := by
      unfold P
      have hp : ∀ k : Nat, R.ofQ (Q.mk 1 3 (by decide)) ^ k = R.ofQ (Q.mk 1 (3 ^ k) (Nat.pow_pos (by decide))) := by
        intro k
        induction k with
        | zero => rfl
        | succ k ih =>
          rw [R.pow_succ, ih, ← R.ofQ_mul]; congr 1
      rw [hp 5, hp 4, hp 3, hp 2]
      change 0 < R.ofQ (Q.ofNat 9) * R.ofQ _ + R.ofQ (Q.ofNat 54) * R.ofQ _ +
        R.ofQ (Q.ofNat 114) * R.ofQ _ + R.ofQ (Q.ofNat 84) * R.ofQ _ -
        R.ofQ (Q.ofNat 11) * R.ofQ _ - R.ofQ (Q.ofNat 10)
      rw [← R.ofQ_mul, ← R.ofQ_mul, ← R.ofQ_mul, ← R.ofQ_mul, ← R.ofQ_mul,
          ← R.ofQ_add, ← R.ofQ_add, ← R.ofQ_add, ← R.ofQ_sub, ← R.ofQ_sub]
      apply R.ofQ_lt.mpr
      change QRep.lt (QRep.ofNat 0) _
      unfold QRep.lt QRep.add QRep.neg QRep.mul QRep.ofNat; decide
    have hdiv := P_div_strictMono hthird_pos hu_gt_third
    have hdiv_pos : 0 < P (ufun (R.ofQ (Q.mk 244 100 (by decide)))) / ufun (R.ofQ (Q.mk 244 100 (by decide))) :=
      R.lt_trans (R.div_pos hP_third_pos hthird_pos) hdiv
    have hm := R.mul_pos hdiv_pos (R.lt_trans hthird_pos hu_gt_third)
    rwa [R.div_mul_cancel (R.ne_of_gt (R.lt_trans hthird_pos hu_gt_third))] at hm
  have h0_244 : (0 : R) ≤ R.ofQ (Q.mk 244 100 (by decide)) := R.ofQ_le.mpr (by
    change ¬ QRep.lt ⟨244, 100, by decide⟩ (QRep.ofNat 0); unfold QRep.lt QRep.ofNat; decide)
  rcases R.ivt h0_244 hP_cont hP0_neg hP244_pos with ⟨ξ_star, h0_star, hstar_244, hP_star⟩
  have hG_deriv_pos : ∀ x : R, 0 < x → x < ξ_star →
      0 < -((R.sqrt (1 + R.tanh x * R.tanh x) - 1) * P (R.sqrt (1 + R.tanh x * R.tanh x) - 1)) /
          (R.sqrt (1 + R.tanh x * R.tanh x) ^ (4 : Nat)) := by
    intro x hx hxs
    have hux : 0 < ufun x := hu_pos x hx
    have hus : 0 < ufun ξ_star := hu_pos ξ_star h0_star
    have hult : ufun x < ufun ξ_star := hu_strictMono x ξ_star (R.le_of_lt hx) hxs
    have hPx_neg : P (ufun x) < 0 := (P_sign_of_root hus hux hP_star).1 hult
    have hnum_pos : 0 < -(ufun x * P (ufun x)) := by
      have := R.mul_pos hux (R.neg_pos.mpr hPx_neg)
      rwa [R.mul_neg] at this
    have hs_pos : 0 < R.sqrt (1 + R.tanh x * R.tanh x) := R.sqrt_pos (R.lt_trans R.zero_lt_one (by
      have := R.add_lt_add_left (R.mul_pos (R.tanh_pos hx) (R.tanh_pos hx)) (1 : R); rwa [R.add_zero] at this))
    exact R.div_pos hnum_pos (R.pow_pos hs_pos 4)
  have hG_deriv_neg : ∀ x : R, ξ_star < x →
      -((R.sqrt (1 + R.tanh x * R.tanh x) - 1) * P (R.sqrt (1 + R.tanh x * R.tanh x) - 1)) /
          (R.sqrt (1 + R.tanh x * R.tanh x) ^ (4 : Nat)) < 0 := by
    intro x hsx
    have hx : 0 < x := R.lt_trans h0_star hsx
    have hux : 0 < ufun x := hu_pos x hx
    have hus : 0 < ufun ξ_star := hu_pos ξ_star h0_star
    have hugt : ufun ξ_star < ufun x := hu_strictMono ξ_star x (R.le_of_lt h0_star) hsx
    have hPx_pos : 0 < P (ufun x) := (P_sign_of_root hus hux hP_star).2 hugt
    have hs_pos : 0 < R.sqrt (1 + R.tanh x * R.tanh x) := R.sqrt_pos (R.lt_trans R.zero_lt_one (by
      have := R.add_lt_add_left (R.mul_pos (R.tanh_pos hx) (R.tanh_pos hx)) (1 : R); rwa [R.add_zero] at this))
    have hpos := R.div_pos (R.mul_pos hux hPx_pos) (R.pow_pos hs_pos 4)
    rw [R.div_eq_mul_inv, R.neg_mul]
    exact R.neg_pos.mp (by rw [R.neg_neg]; exact hpos)
  -- G(0) = 0, and G is strictly increasing on (0, ξ_star] => G(x) > 0 for all x ∈ (0, ξ_star]
  have hG0 : G 0 = 0 := by unfold G; rw [R.tanh_zero, R.zero_mul, R.sub_self]
  have hG_pos_le_star : ∀ x : R, 0 < x → x ≤ ξ_star → 0 < G x := by
    intro x hx hxs
    -- First show 0 < G (x / 2) ≤ G x! Even simpler: show G a < G b for 0 < a < b < ξ_star,
    -- and by continuity at 0, 0 = G 0 ≤ G (x/2) < G (3x/4) ≤ G x!
    have hinc_open : ∀ a b : R, 0 < a → a < b → b < ξ_star → G a < G b := fun a b ha hab hb =>
      R.strict_mono_of_pos_deriv hab fun t hat htb =>
        ⟨_, hasDerivAt_G t, hG_deriv_pos t (R.lt_of_lt_of_le ha hat) (R.lt_of_le_of_lt htb hb)⟩
    have h0_le : ∀ b : R, 0 < b → b < ξ_star → 0 ≤ G b := by
      intro b hb hbs
      exact Classical.byContradiction fun hnot => by
        have hGb_neg : G b < 0 := Classical.byContradiction fun hn => hnot hn
        rcases R.hasDerivAt_imp_continuousAt (hasDerivAt_G 0) (-(G b)) (R.neg_pos.mpr hGb_neg) with ⟨δ, hδ, hC⟩
        let a := R.rmin (b / 2) (δ / 2)
        have ha_pos : 0 < a := R.rmin_pos (R.half_pos hb) (R.half_pos hδ)
        have ha_lt_b : a < b := R.lt_of_le_of_lt (R.rmin_le_left _ _) (by
          have := R.add_lt_add_left (R.half_pos hb) (b / 2); rwa [R.add_zero, R.half_add_half] at this)
        have ha_lt_δ : R.abs (a - 0) < δ := by
          rw [R.sub_zero, R.abs_of_nonneg (R.le_of_lt ha_pos)]
          exact R.lt_of_le_of_lt (R.rmin_le_right _ _) (by
            have := R.add_lt_add_left (R.half_pos hδ) (δ / 2); rwa [R.add_zero, R.half_add_half] at this)
        have hGa_gt : G b < G a := by
          have h1 := (R.abs_lt.mp (hC a ha_lt_δ)).1
          rwa [hG0, R.sub_zero, R.neg_neg] at h1
        exact R.lt_irrefl _ (R.lt_trans hGa_gt (hinc_open a b ha_pos ha_lt_b hbs))
    -- Pick m = x / 2 ∈ (0, x) and m' = (x / 2 + x) / 2 ∈ (x / 2, x) ⊂ (0, ξ_star):
    have hm_pos : 0 < x / 2 := R.half_pos hx
    have hm_lt_x : x / 2 < x := by
      have := R.add_lt_add_left (R.half_pos hx) (x / 2); rwa [R.add_zero, R.half_add_half] at this
    let m' := (x / 2 + x) / 2
    have hm_lt_m' : x / 2 < m' := by
      have h1 := R.add_lt_add_left hm_lt_x (x / 2)
      have h2 := R.mul_lt_mul_of_pos_right h1 (R.inv_pos R.zero_lt_two)
      have hx2 : (x / 2 + x / 2) * R.inv 2 = x / 2 := by rw [R.right_distrib]; exact R.half_add_half _
      rwa [hx2] at h2
    have hm'_lt_x : m' < x := by
      have h1 := R.add_lt_add_right hm_lt_x x
      have h2 := R.mul_lt_mul_of_pos_right h1 (R.inv_pos R.zero_lt_two)
      have hx2 : (x + x) * R.inv 2 = x := by rw [R.right_distrib]; exact R.half_add_half _
      rwa [hx2] at h2
    have hGm'_pos : 0 < G m' := R.lt_of_le_of_lt (h0_le (x / 2) hm_pos (R.lt_of_lt_of_le hm_lt_x hxs))
      (hinc_open (x / 2) m' hm_pos hm_lt_m' (R.lt_of_lt_of_le hm'_lt_x hxs))
    have hGm'_le_Gx : G m' ≤ G x := by
      exact Classical.byContradiction fun hnot => by
        have hlt : G x < G m' := Classical.byContradiction fun hn => hnot hn
        rcases R.hasDerivAt_imp_continuousAt (hasDerivAt_G x) (G m' - G x) (R.sub_pos.mpr hlt) with ⟨δ, hδ, hC⟩
        let y := x - R.rmin ((x - m') / 2) (δ / 2)
        have hstep_pos : 0 < R.rmin ((x - m') / 2) (δ / 2) := R.rmin_pos (R.half_pos (R.sub_pos.mpr hm'_lt_x)) (R.half_pos hδ)
        have hy_lt_x : y < x := by
          exact R.sub_pos.mp (by
            have : x - (x - R.rmin ((x - m') / 2) (δ / 2)) = R.rmin ((x - m') / 2) (δ / 2) := by
              rw [R.sub_eq_add_neg x, R.neg_sub, R.add_comm x, R.sub_eq_add_neg, R.add_assoc, R.neg_add_cancel, R.add_zero]
            rw [this]; exact hstep_pos)
        have hm'_lt_y : m' < y := by
          have hlt2 : R.rmin ((x - m') / 2) (δ / 2) < x - m' := R.lt_of_le_of_lt (R.rmin_le_left _ _) (by
            have := R.add_lt_add_left (R.half_pos (R.sub_pos.mpr hm'_lt_x)) ((x - m') / 2)
            rwa [R.add_zero, R.half_add_half] at this)
          have h1 := R.add_lt_add_left (R.neg_lt_neg hlt2) x
          have hL : x + -(x - m') = m' := by
            rw [R.neg_sub, R.add_comm x, R.sub_eq_add_neg, R.add_assoc, R.neg_add_cancel, R.add_zero]
          rwa [hL] at h1
        have hy_near : R.abs (y - x) < δ := by
          have hyx : y - x = -R.rmin ((x - m') / 2) (δ / 2) := by
            dsimp only [y]
            rw [R.sub_eq_add_neg x, R.sub_eq_add_neg, R.add_comm x, R.add_assoc, R.add_neg_cancel, R.add_zero]
          rw [hyx, R.abs_neg, R.abs_of_nonneg (R.le_of_lt hstep_pos)]
          exact R.lt_of_le_of_lt (R.rmin_le_right _ _) (by
            have := R.add_lt_add_left (R.half_pos hδ) (δ / 2); rwa [R.add_zero, R.half_add_half] at this)
        have hGy_lt : G y < G m' := by
          have h1 := (R.abs_lt.mp (hC y hy_near)).2
          have h2 := R.add_lt_add_right h1 (G x)
          rwa [R.sub_add_cancel, R.sub_add_cancel] at h2
        exact R.lt_irrefl _ (R.lt_trans hGy_lt (hinc_open m' y (R.lt_trans hm_pos hm_lt_m') hm'_lt_y (R.lt_of_lt_of_le hy_lt_x hxs)))
    exact R.lt_of_lt_of_le hGm'_pos hGm'_le_Gx
  -- G is strictly decreasing on [ξ_star, ∞)
  have hG_anti_ge_star : ∀ a b : R, ξ_star ≤ a → a < b → G b < G a := by
    intro a b hsa hab
    rcases R.le_iff_lt_or_eq.mp hsa with hlt | rfl
    · exact R.strict_anti_of_neg_deriv hab fun t hat _ =>
        ⟨_, hasDerivAt_G t, hG_deriv_neg t (R.lt_of_lt_of_le hlt hat)⟩
    · -- a = ξ_star < b: use midpoint m = (ξ_star + b)/2 and continuity at ξ_star
      let m := (ξ_star + b) / 2
      have ham : ξ_star < m := by
        have h1 := R.add_lt_add_left hab ξ_star
        have h2 := R.mul_lt_mul_of_pos_right h1 (R.inv_pos R.zero_lt_two)
        have ha2 : (ξ_star + ξ_star) * R.inv 2 = ξ_star := by rw [R.right_distrib]; exact R.half_add_half _
        rwa [ha2] at h2
      have hmb : m < b := by
        have h1 := R.add_lt_add_right hab b
        have h2 := R.mul_lt_mul_of_pos_right h1 (R.inv_pos R.zero_lt_two)
        have hb2 : (b + b) * R.inv 2 = b := by rw [R.right_distrib]; exact R.half_add_half _
        rwa [hb2] at h2
      have hGb_lt_Gm : G b < G m := R.strict_anti_of_neg_deriv hmb fun t hmt _ =>
        ⟨_, hasDerivAt_G t, hG_deriv_neg t (R.lt_of_lt_of_le ham hmt)⟩
      have hGm_le_Ga : G m ≤ G ξ_star := by
        exact Classical.byContradiction fun hnot => by
          have hlt : G ξ_star < G m := Classical.byContradiction fun hn => hnot hn
          rcases R.hasDerivAt_imp_continuousAt (hasDerivAt_G ξ_star) (G m - G ξ_star) (R.sub_pos.mpr hlt) with ⟨δ, hδ, hC⟩
          let y := ξ_star + R.rmin ((m - ξ_star) / 2) (δ / 2)
          have hstep_pos : 0 < R.rmin ((m - ξ_star) / 2) (δ / 2) := R.rmin_pos (R.half_pos (R.sub_pos.mpr ham)) (R.half_pos hδ)
          have ha_lt_y : ξ_star < y := by have := R.add_lt_add_left hstep_pos ξ_star; rwa [R.add_zero] at this
          have hy_lt_m : y < m := by
            have hlt2 : R.rmin ((m - ξ_star) / 2) (δ / 2) < m - ξ_star := R.lt_of_le_of_lt (R.rmin_le_left _ _) (by
              have := R.add_lt_add_left (R.half_pos (R.sub_pos.mpr ham)) ((m - ξ_star) / 2)
              rwa [R.add_zero, R.half_add_half] at this)
            have h1 := R.add_lt_add_left hlt2 ξ_star; rwa [R.add_sub_self] at h1
          have hy_near : R.abs (y - ξ_star) < δ := by
            rw [R.add_sub_cancel_left, R.abs_of_nonneg (R.le_of_lt hstep_pos)]
            exact R.lt_of_le_of_lt (R.rmin_le_right _ _) (by
              have := R.add_lt_add_left (R.half_pos hδ) (δ / 2); rwa [R.add_zero, R.half_add_half] at this)
          have hGy_lt : G y < G m := by
            have h1 := (R.abs_lt.mp (hC y hy_near)).2
            have h2 := R.add_lt_add_right h1 (G ξ_star)
            rwa [R.sub_add_cancel, R.sub_add_cancel] at h2
          have hGm_lt_Gy : G m < G y := R.strict_anti_of_neg_deriv hy_lt_m fun t hyt _ =>
            ⟨_, hasDerivAt_G t, hG_deriv_neg t (R.lt_of_lt_of_le ha_lt_y hyt)⟩
          exact R.lt_irrefl _ (R.lt_trans hGy_lt hGm_lt_Gy)
      exact R.lt_of_lt_of_le hGb_lt_Gm hGm_le_Ga
  -- Apply IVT to -G on [244/100, 245/100]
  have h244_le_245 : R.ofQ (Q.mk 244 100 (by decide)) ≤ R.ofQ (Q.mk 245 100 (by decide)) :=
    R.ofQ_le.mpr (by
      change ¬ QRep.lt ⟨245, 100, by decide⟩ ⟨244, 100, by decide⟩; unfold QRep.lt; decide)
  have hnegG_cont : R.ContinuousOn (fun x => -(G x)) (R.ofQ (Q.mk 244 100 (by decide))) (R.ofQ (Q.mk 245 100 (by decide))) :=
    fun x _ _ => R.hasDerivAt_imp_continuousAt (R.hasDerivAt_neg (hasDerivAt_G x))
  have hneg_a : -(G (R.ofQ (Q.mk 244 100 (by decide)))) < 0 :=
    R.neg_lt_neg G_244_pos |> fun h => by rwa [R.neg_zero] at h
  have hneg_b : 0 < -(G (R.ofQ (Q.mk 245 100 (by decide)))) := R.neg_pos.mpr G_245_neg
  rcases R.ivt h244_le_245 hnegG_cont hneg_a hneg_b with ⟨ξ₀, h244_lt, hlt_245, hnegG0⟩
  have hGξ₀ : G ξ₀ = 0 := by
    have := congrArg (-·) hnegG0; rwa [R.neg_neg, R.neg_zero] at this
  refine ⟨ξ₀, h244_lt, hlt_245, hGξ₀, ?_, ?_⟩
  · intro ξ hξ hlt
    rcases R.lt_trichotomy ξ ξ_star with h1 | rfl | h1
    · exact hG_pos_le_star ξ hξ (R.le_of_lt h1)
    · exact hG_pos_le_star ξ hξ (R.le_refl ξ)
    · rw [← hGξ₀]; exact hG_anti_ge_star ξ ξ₀ (R.le_of_lt h1) hlt
  · intro ξ hgt
    rw [← hGξ₀]
    exact hG_anti_ge_star ξ₀ ξ (R.le_of_lt (R.lt_trans hstar_244 h244_lt)) hgt

-- Algebraic positivity of μ₄(ξ₀) at any root ξ₀ > 244/100 of μ₂(ξ₀) = 0
private theorem mu4_poly_pos {u : R} (hu_lo : R.ofQ (Q.mk 3 4 (by decide)) < u) (hu_hi : u < 1) :
    0 < 129600 * ((3 * u + 1) * (3 * u + 1)) * (u + 1) -
        (8 * (22 * (u * u) + 175 * u + 45)) * (8 * (22 * (u * u) + 175 * u + 45)) := by
  have hu_pos : 0 < u := R.lt_trans (R.ofQ_lt.mpr (by
    change QRep.lt (QRep.ofNat 0) ⟨3, 4, by decide⟩; unfold QRep.lt QRep.ofNat; decide)) hu_lo
  -- Polynomial identity via Poly.eval!
  let pu : List Int := [0, 1]
  let p3u1 : List Int := [1, 3]
  let pu1 : List Int := [1, 1]
  let pA : List Int := Poly.scale 8 [45, 175, 22]
  let pLHS : List Int := Poly.sub
    (Poly.mul (Poly.mul [129600] (Poly.mul p3u1 p3u1)) pu1)
    (Poly.mul pA pA)
  let pCub : List Int := [-1575, -2230, 10525, -484]
  let pRHS : List Int := Poly.mul [0, 64] pCub
  have hpoly_eq : pLHS = pRHS := by decide
  have heval := congrArg (fun p => Poly.eval p u) hpoly_eq
  have hLHS_eq : Poly.eval pLHS u =
      129600 * ((3 * u + 1) * (3 * u + 1)) * (u + 1) -
      (8 * (22 * (u * u) + 175 * u + 45)) * (8 * (22 * (u * u) + 175 * u + 45)) := by
    simp only [pLHS, pA, p3u1, pu1, Poly.eval_sub, Poly.eval_mul, Poly.eval_scale]
    simp only [Poly.eval, R.mul_zero, R.add_zero]
    have h129600 : R.ofInt 129600 = 129600 := rfl
    have h8 : R.ofInt 8 = 8 := rfl
    have h3 : R.ofInt 3 = 3 := rfl
    have h1 : R.ofInt 1 = 1 := rfl
    have h45 : R.ofInt 45 = 45 := rfl
    have h175 : R.ofInt 175 = 175 := rfl
    have h22 : R.ofInt 22 = 22 := rfl
    rw [h129600, h8, h3, h1, h45, h175, h22, R.mul_one, R.mul_comm u 3, R.add_comm 1 (3 * u),
        R.add_comm 1 u, R.left_distrib u 175, R.mul_comm u 175, R.mul_comm u 22,
        ← R.mul_assoc u 22 u, R.mul_comm u 22, R.mul_assoc 22 u u,
        R.add_comm 45, R.add_comm (175 * u)]
  have hRHS_eq : Poly.eval pRHS u =
      64 * u * (10525 * (u * u) - 484 * (u * (u * u)) - 2230 * u - 1575) := by
    simp only [pRHS, pCub, Poly.eval_mul, Poly.eval, R.mul_zero, R.add_zero]
    have h0 : R.ofInt 0 = 0 := rfl
    have h64 : R.ofInt 64 = 64 := rfl
    have hm1575 : R.ofInt (-1575) = -1575 := by rw [Poly.ofInt_neg]; rfl
    have hm2230 : R.ofInt (-2230) = -2230 := by rw [Poly.ofInt_neg]; rfl
    have h10525 : R.ofInt 10525 = 10525 := rfl
    have hm484 : R.ofInt (-484) = -484 := by rw [Poly.ofInt_neg]; rfl
    rw [h0, h64, hm1575, hm2230, h10525, hm484, R.zero_add, R.mul_comm u 64]
    congr 1
    have h484u : u * (u * (u * (-484))) = -(484 * (u * (u * u))) := by
      rw [R.mul_neg, R.mul_neg, R.mul_neg]
      congr 1
      rw [R.mul_comm u 484, ← R.mul_assoc u 484 u, R.mul_comm u 484, R.mul_assoc 484 u u,
          ← R.mul_assoc u 484 (u * u), R.mul_comm u 484, R.mul_assoc 484 u (u * u)]
    rw [R.left_distrib u (-2230), R.left_distrib u 10525, R.left_distrib u (u * 10525),
        h484u, R.mul_neg, R.mul_comm u 2230,
        R.mul_comm u 10525, ← R.mul_assoc u 10525, R.mul_comm u 10525, R.mul_assoc 10525 u u]
    rw [R.sub_eq_add_neg (10525 * (u * u) - 484 * (u * (u * u)) - 2230 * u),
        R.sub_eq_add_neg (10525 * (u * u) - 484 * (u * (u * u))),
        R.sub_eq_add_neg (10525 * (u * u)),
        R.add_comm (-1575 : R), R.add_comm (-(2230 * u))]
  rw [← hLHS_eq, heval, hRHS_eq]
  apply R.mul_pos (R.mul_pos (R.ofNat_pos (by decide)) hu_pos)
  -- For 3/4 < u < 1: 10525 * u^2 > 10525 * 9/16 > 5920 > 4289 = 484 + 2230 + 1575 > 484*u^3 + 2230*u + 1575
  have h34_pos : (0 : R) < R.ofQ (Q.mk 3 4 (by decide)) := R.ofQ_lt.mpr (by
    change QRep.lt (QRep.ofNat 0) ⟨3, 4, by decide⟩; unfold QRep.lt QRep.ofNat; decide)
  have hu2_gt : R.ofQ (Q.mk 9 16 (by decide)) < u * u := by
    have h916 : R.ofQ (Q.mk 9 16 (by decide)) = R.ofQ (Q.mk 3 4 (by decide)) * R.ofQ (Q.mk 3 4 (by decide)) := by
      rw [← R.ofQ_mul]; congr 1
    rw [h916]
    exact R.lt_trans (R.mul_lt_mul_of_pos_right hu_lo h34_pos) (R.mul_lt_mul_of_pos_left hu_lo hu_pos)
  have h10525_gt : (5920 : R) < 10525 * (u * u) := by
    have hq : (5920 : R) < 10525 * R.ofQ (Q.mk 9 16 (by decide)) := by
      change R.ofQ (Q.ofNat 5920) < R.ofQ (Q.ofNat 10525) * R.ofQ (Q.mk 9 16 (by decide))
      rw [← R.ofQ_mul]; apply R.ofQ_lt.mpr
      change QRep.lt (QRep.ofNat 5920) (QRep.mul (QRep.ofNat 10525) ⟨9, 16, by decide⟩)
      unfold QRep.lt QRep.mul QRep.ofNat; decide
    exact R.lt_trans hq (R.mul_lt_mul_of_pos_left hu2_gt (R.ofNat_pos (by decide)))
  have hu3_lt : u * (u * u) < 1 := by
    have hu2_lt : u * u < 1 := by
      have := R.mul_lt_mul_of_pos_left hu_hi hu_pos; rw [R.mul_one] at this; exact R.lt_trans this hu_hi
    have := R.mul_lt_mul_of_pos_left hu2_lt hu_pos; rw [R.mul_one] at this; exact R.lt_trans this hu_hi
  have h484_lt : 484 * (u * (u * u)) < 484 := by
    have := R.mul_lt_mul_of_pos_left hu3_lt (R.ofNat_pos (by decide : 0 < 484)); rwa [R.mul_one] at this
  have h2230_lt : 2230 * u < 2230 := by
    have := R.mul_lt_mul_of_pos_left hu_hi (R.ofNat_pos (by decide : 0 < 2230)); rwa [R.mul_one] at this
  have hsum_lt : 484 * (u * (u * u)) + 2230 * u + 1575 < 5920 := by
    have h1 := R.lt_trans (R.add_lt_add_right h484_lt _) (R.add_lt_add_left h2230_lt _)
    have h2 := R.add_lt_add_right h1 1575
    have h4289 : (484 : R) + 2230 + 1575 < 5920 := by
      change R.ofNat 484 + R.ofNat 2230 + R.ofNat 1575 < R.ofNat 5920
      rw [← R.ofNat_add, ← R.ofNat_add]; exact R.ofNat_lt (by decide)
    exact R.lt_trans h2 h4289
  have hfinal := R.sub_pos.mpr (R.lt_trans hsum_lt h10525_gt)
  have hrew : 10525 * (u * u) - (484 * (u * (u * u)) + 2230 * u + 1575) =
      10525 * (u * u) - 484 * (u * (u * u)) - 2230 * u - 1575 := by
    rw [R.sub_eq_add_neg (10525 * (u * u)), R.neg_add, R.neg_add,
        ← R.add_assoc (10525 * (u * u)), ← R.add_assoc (10525 * (u * u))]; rfl
  rwa [hrew] at hfinal

theorem mu4_pos_at_root {ξ₀ : R} (h244 : R.ofQ (Q.mk 244 100 (by decide)) < ξ₀) (hroot : mu2 ξ₀ = 0) :
    0 < mu4 ξ₀ := by
  have hξ₀ : 0 < ξ₀ := R.lt_trans (R.ofQ_lt.mpr (by
    change QRep.lt (QRep.ofNat 0) ⟨244, 100, by decide⟩; unfold QRep.lt QRep.ofNat; decide)) h244
  let m1 := whithamM ξ₀
  let m2 := whithamM (2 * ξ₀)
  let m3 := whithamM (3 * ξ₀)
  have hm1_pos : 0 < m1 := whithamM_pos hξ₀
  have hd_pos : 0 < m1 - m2 := R.sub_pos.mpr (whithamM_double_lt hξ₀)
  have he_pos : 0 < m1 - m3 := R.sub_pos.mpr (whithamM_triple_lt hξ₀)
  have ha_eq : 1 - m1 = 2 * (m1 - m2) := by
    have hmu := mu2_formula hξ₀
    rw [hroot] at hmu
    have hden_pos : 0 < 2 * (1 - m1) * (m1 - m2) :=
      R.mul_pos (R.mul_pos R.zero_lt_two (R.sub_pos.mpr (whithamM_lt_one hξ₀))) hd_pos
    have hnum0 : 1 - (3 * m1 - 2 * m2) = 0 := by
      have := congrArg (· * (2 * (1 - m1) * (m1 - m2))) hmu
      rw [R.zero_mul, R.div_mul_cancel (R.ne_of_gt hden_pos)] at this; exact this.symm
    have h3 : 3 * m1 = m1 + 2 * m1 := by
      have h12 : (3 : R) = 1 + 2 := by change R.ofNat 3 = R.ofNat 1 + R.ofNat 2; rw [← R.ofNat_add]
      calc 3 * m1 = (1 + 2) * m1 := by rw [h12]
        _ = 1 * m1 + 2 * m1 := R.right_distrib _ _ _
        _ = m1 + 2 * m1 := by rw [R.one_mul]
    have hsplit : (1 - m1) - 2 * (m1 - m2) = 1 - (3 * m1 - 2 * m2) := by
      rw [h3, R.mul_sub 2 m1 m2, R.sub_eq_add_neg (1 - m1), R.sub_eq_add_neg 1 m1,
          R.sub_eq_add_neg (m1 + 2 * m1), R.sub_eq_add_neg 1, R.neg_add (m1 + 2 * m1),
          R.neg_add m1, R.neg_neg, R.neg_sub (2 * m1), R.sub_eq_add_neg (2 * m2),
          R.add_assoc 1 (-m1), R.add_comm (2 * m2) (-(2 * m1)), ← R.add_assoc (-m1)]
    rw [← hsplit] at hnum0
    have := congrArg (· + 2 * (m1 - m2)) hnum0
    rwa [R.sub_add_cancel, R.zero_add] at this
  -- Exact identity: mu4 ξ₀ = (12 * d - 7 * e) / (16 * d^3 * e) where d = m1 - m2, e = m1 - m3
  have hmu4_eq : mu4 ξ₀ = (12 * (m1 - m2) - 7 * (m1 - m3)) / (16 * ((m1 - m2) * (m1 - m2) * (m1 - m2)) * (m1 - m3)) := by
    unfold mu4
    change 1 / (2 * (1 - m1) * (1 - m1)) * (1 / (1 - m1) + 1 / (m2 - m1)) -
      1 / (4 * (m2 - m1) * (m2 - m1)) * (1 / (1 - m1) + 3 / (m3 - m1)) +
      1 / (4 * (m2 - m1) * (m2 - m1) * (m2 - m1)) = _
    rw [ha_eq]
    have hm21 : m2 - m1 = -(m1 - m2) := (R.neg_sub m1 m2).symm
    have hm31 : m3 - m1 = -(m1 - m3) := (R.neg_sub m1 m3).symm
    rw [hm21, hm31]
    generalize (m1 - m2) = d at hd_pos ⊢
    generalize (m1 - m3) = e at he_pos ⊢
    have hd_ne : d ≠ 0 := R.ne_of_gt hd_pos
    have he_ne : e ≠ 0 := R.ne_of_gt he_pos
    have h2ne : (2 : R) ≠ 0 := R.ne_of_gt R.zero_lt_two
    have h4ne : (4 : R) ≠ 0 := R.ne_of_gt (R.ofNat_pos (by decide))
    have h16ne : (16 : R) ≠ 0 := R.ne_of_gt (R.ofNat_pos (by decide))
    have hD_pos : 0 < 16 * (d * d * d) * e := R.mul_pos (R.mul_pos (R.ofNat_pos (by decide)) (R.mul_pos (R.mul_pos hd_pos hd_pos) hd_pos)) he_pos
    have hD_ne : 16 * (d * d * d) * e ≠ 0 := R.ne_of_gt hD_pos
    have hinv_neg : ∀ z : R, z ≠ 0 → R.inv (-z) = -R.inv z := fun z hz => by
      have hnz : -z ≠ 0 := fun h0 => hz (by have := congrArg (-·) h0; rwa [R.neg_neg, R.neg_zero] at this)
      have h1 : (-z) * (-R.inv z) = 1 := by rw [R.neg_mul, R.mul_neg, R.neg_neg, R.mul_inv_cancel hz]
      have h2 := congrArg (R.inv (-z) * ·) h1
      rw [← R.mul_assoc, R.inv_mul_cancel hnz, R.one_mul, R.mul_one] at h2; exact h2.symm
    -- Multiply both sides by 16 * d^3 * e and check!
    have hclear : (1 / (2 * (2 * d) * (2 * d)) * (1 / (2 * d) + 1 / (-d)) -
        1 / (4 * (-d) * (-d)) * (1 / (2 * d) + 3 / (-e)) +
        1 / (4 * (-d) * (-d) * (-d))) * (16 * (d * d * d) * e) = 12 * d - 7 * e := by
      have h222 : 2 * (2 * d) * (2 * d) = 8 * (d * d) := by
        have h8 : (2 : R) * 2 * 2 = 8 := by change R.ofNat 2 * R.ofNat 2 * R.ofNat 2 = R.ofNat 8; rw [← R.ofNat_mul, ← R.ofNat_mul]
        calc 2 * (2 * d) * (2 * d) = (2 * 2 * 2) * (d * d) := by
              rw [← R.mul_assoc 2 2 d, R.mul_assoc (2 * 2) d, R.mul_comm d (2 * d), ← R.mul_assoc (2 * 2),
                  ← R.mul_assoc (2 * 2) 2 d, R.mul_assoc (2 * 2 * 2)]
          _ = 8 * (d * d) := by rw [h8]
      have h4neg2 : 4 * (-d) * (-d) = 4 * (d * d) := by
        rw [R.mul_neg (4 * (-d)), R.mul_neg 4, R.neg_mul, R.neg_neg, R.mul_assoc 4]
      have h4neg3 : 4 * (-d) * (-d) * (-d) = -(4 * (d * d * d)) := by
        rw [h4neg2, R.mul_neg, R.mul_assoc 4]
      rw [h222, h4neg3, h4neg2]
      have hmul4 : ∀ x y z w : R, (x * y) * (z * w) = (x * z) * (y * w) := fun x y z w => by
        rw [R.mul_assoc x y, ← R.mul_assoc y z w, R.mul_comm y z, R.mul_assoc z y w, ← R.mul_assoc x z]
      have hT1 : 1 / (8 * (d * d)) * (1 / (2 * d) + 1 / (-d)) * (16 * (d * d * d) * e) = -e := by
        have h16_eq : 16 * (d * d * d) * e = (8 * (d * d)) * ((2 * d) * e) := by
          have h82 : (8 : R) * 2 = 16 := by change R.ofNat 8 * R.ofNat 2 = R.ofNat 16; rw [← R.ofNat_mul]
          calc 16 * (d * d * d) * e = (8 * 2) * (d * d * d) * e := by rw [h82]
            _ = (8 * (d * d)) * ((2 * d) * e) := by rw [hmul4 8 2 (d * d) d, R.mul_assoc (8 * (d * d))]
        have h8d2_ne : 8 * (d * d) ≠ 0 := R.ne_of_gt (R.mul_pos (R.ofNat_pos (by decide)) (R.mul_pos hd_pos hd_pos))
        rw [h16_eq, R.div_eq_mul_inv 1 (8 * (d * d)), R.one_mul, R.mul_assoc (R.inv (8 * (d * d))),
            R.mul_comm (1 / (2 * d) + 1 / (-d)), R.mul_assoc (8 * (d * d)) ((2 * d) * e),
            ← R.mul_assoc (R.inv (8 * (d * d))) (8 * (d * d)),
            R.inv_mul_cancel h8d2_ne, R.one_mul, R.mul_comm ((2 * d) * e), R.right_distrib]
        have s1 : 1 / (2 * d) * ((2 * d) * e) = e := by
          rw [R.div_eq_mul_inv, R.one_mul, ← R.mul_assoc, R.inv_mul_cancel (R.ne_of_gt (R.mul_pos R.zero_lt_two hd_pos)), R.one_mul]
        have s2 : 1 / (-d) * ((2 * d) * e) = -(2 * e) := by
          rw [R.div_eq_mul_inv, R.one_mul, hinv_neg d hd_ne, R.neg_mul,
              ← R.mul_assoc (R.inv d), R.mul_comm (R.inv d) (2 * d), R.mul_assoc 2 d,
              R.mul_inv_cancel hd_ne, R.mul_one]
        rw [s1, s2]
        have h2e : 2 * e = e + e := by
          have h11 : (2 : R) = 1 + 1 := by change R.ofNat 2 = R.ofNat 1 + R.ofNat 1; rw [← R.ofNat_add]
          calc 2 * e = (1 + 1) * e := by rw [h11]
            _ = 1 * e + 1 * e := R.right_distrib _ _ _
            _ = e + e := by rw [R.one_mul]
        rw [h2e, R.neg_add, ← R.add_assoc, R.add_neg_cancel, R.zero_add]
      have hT2 : 1 / (4 * (d * d)) * (1 / (2 * d) + 3 / (-e)) * (16 * (d * d * d) * e) = 2 * e - 12 * d := by
        have h16_eq : 16 * (d * d * d) * e = (4 * (d * d)) * ((4 * d) * e) := by
          have h44 : (4 : R) * 4 = 16 := by change R.ofNat 4 * R.ofNat 4 = R.ofNat 16; rw [← R.ofNat_mul]
          calc 16 * (d * d * d) * e = (4 * 4) * (d * d * d) * e := by rw [h44]
            _ = (4 * (d * d)) * ((4 * d) * e) := by rw [hmul4 4 4 (d * d) d, R.mul_assoc (4 * (d * d))]
        have h4d2_ne : 4 * (d * d) ≠ 0 := R.ne_of_gt (R.mul_pos (R.ofNat_pos (by decide)) (R.mul_pos hd_pos hd_pos))
        rw [h16_eq, R.div_eq_mul_inv 1 (4 * (d * d)), R.one_mul, R.mul_assoc (R.inv (4 * (d * d))),
            R.mul_comm (1 / (2 * d) + 3 / (-e)), R.mul_assoc (4 * (d * d)) ((4 * d) * e),
            ← R.mul_assoc (R.inv (4 * (d * d))) (4 * (d * d)),
            R.inv_mul_cancel h4d2_ne, R.one_mul, R.mul_comm ((4 * d) * e), R.right_distrib]
        have s1 : 1 / (2 * d) * ((4 * d) * e) = 2 * e := by
          have h22 : (4 : R) = 2 * 2 := by change R.ofNat 4 = R.ofNat 2 * R.ofNat 2; rw [← R.ofNat_mul]
          rw [h22, R.div_eq_mul_inv, R.one_mul, R.mul_assoc 2 2 d, ← R.mul_assoc (R.inv (2 * d)),
              R.mul_comm (R.inv (2 * d)) (2 * (2 * d)), R.mul_assoc 2 (2 * d),
              R.mul_inv_cancel (R.ne_of_gt (R.mul_pos R.zero_lt_two hd_pos)), R.mul_one]
        have s2 : 3 / (-e) * ((4 * d) * e) = -(12 * d) := by
          have h34 : (3 : R) * 4 = 12 := by change R.ofNat 3 * R.ofNat 4 = R.ofNat 12; rw [← R.ofNat_mul]
          rw [R.div_eq_mul_inv, hinv_neg e he_ne, R.mul_neg, R.neg_mul, R.mul_assoc 3 (R.inv e),
              R.mul_comm (R.inv e) ((4 * d) * e), R.mul_assoc (4 * d) e, R.mul_inv_cancel he_ne, R.mul_one,
              ← R.mul_assoc 3 4 d, h34]
        rw [s1, s2]; rfl
      have hT3 : 1 / (-(4 * (d * d * d))) * (16 * (d * d * d) * e) = -(4 * e) := by
        have h4d3_ne : 4 * (d * d * d) ≠ 0 := R.ne_of_gt (R.mul_pos (R.ofNat_pos (by decide)) (R.mul_pos (R.mul_pos hd_pos hd_pos) hd_pos))
        have h16_eq : 16 * (d * d * d) * e = (4 * (d * d * d)) * (4 * e) := by
          have h44 : (4 : R) * 4 = 16 := by change R.ofNat 4 * R.ofNat 4 = R.ofNat 16; rw [← R.ofNat_mul]
          calc 16 * (d * d * d) * e = (4 * 4) * ((d * d * d) * e) := by rw [← h44, R.mul_assoc (4 * 4)]
            _ = (4 * (d * d * d)) * (4 * e) := hmul4 4 4 (d * d * d) e
        rw [h16_eq, R.div_eq_mul_inv, R.one_mul, hinv_neg _ h4d3_ne, R.neg_mul,
            ← R.mul_assoc (R.inv (4 * (d * d * d))), R.inv_mul_cancel h4d3_ne, R.one_mul]
      rw [R.right_distrib, R.sub_mul, hT1, hT2, hT3]
      -- -e - (2*e - 12*d) + -(4*e) = 12*d - 7*e
      have h7e : e + 2 * e + 4 * e = 7 * e := by
        have h12 : (1 : R) + 2 = 3 := by change R.ofNat 1 + R.ofNat 2 = R.ofNat 3; rw [← R.ofNat_add]
        have h34 : (3 : R) + 4 = 7 := by change R.ofNat 3 + R.ofNat 4 = R.ofNat 7; rw [← R.ofNat_add]
        calc e + 2 * e + 4 * e = (1 + 2) * e + 4 * e := by rw [R.right_distrib, R.one_mul]
          _ = (3 + 4) * e := by rw [h12, R.right_distrib]
          _ = 7 * e := by rw [h34]
      rw [R.sub_eq_add_neg (-e), R.neg_sub, R.sub_eq_add_neg (12 * d),
          R.add_comm (12 * d) (-(2 * e)), ← R.add_assoc (-e),
          R.add_assoc (-e + -(2 * e)), R.add_comm (12 * d) (-(4 * e)), ← R.add_assoc (-e + -(2 * e)),
          ← R.neg_add e (2 * e), ← R.neg_add (e + 2 * e) (4 * e), h7e, R.add_comm]; rfl
    have hfin := congrArg (· * R.inv (16 * (d * d * d) * e)) hclear
    rwa [R.mul_assoc, R.mul_inv_cancel hD_ne, R.mul_one] at hfin
  rw [hmu4_eq]
  have hD_pos : 0 < 16 * ((m1 - m2) * (m1 - m2) * (m1 - m2)) * (m1 - m3) :=
    R.mul_pos (R.mul_pos (R.ofNat_pos (by decide)) (R.mul_pos (R.mul_pos hd_pos hd_pos) hd_pos)) he_pos
  apply R.div_pos _ hD_pos
  -- Show 12 * (m1 - m2) - 7 * (m1 - m3) > 0, i.e., 5 * m1 + 7 * m3 > 12 * m2
  -- Using m2 = m1 / √(1+u) and m3 = m1 * √((3+u)/(3+9u)) where u = tanh²(ξ₀) ∈ (3/4, 1)!
  let u := R.tanh ξ₀ * R.tanh ξ₀
  have ht_gt : R.ofQ (Q.mk 129 131 (by decide)) < R.tanh ξ₀ :=
    R.lt_trans tanh_244_gt (R.tanh_strictMono h244)
  have h129_pos : (0 : R) < R.ofQ (Q.mk 129 131 (by decide)) := R.ofQ_lt.mpr (by
    change QRep.lt (QRep.ofNat 0) ⟨129, 131, by decide⟩; unfold QRep.lt QRep.ofNat; decide)
  have ht_pos : 0 < R.tanh ξ₀ := R.lt_trans h129_pos ht_gt
  have hu_lo : R.ofQ (Q.mk 3 4 (by decide)) < u := by
    have hq : R.ofQ (Q.mk 3 4 (by decide)) < R.ofQ (Q.mk 129 131 (by decide)) * R.ofQ (Q.mk 129 131 (by decide)) := by
      rw [← R.ofQ_mul]; apply R.ofQ_lt.mpr
      change QRep.lt ⟨3, 4, by decide⟩ (QRep.mul ⟨129, 131, by decide⟩ ⟨129, 131, by decide⟩)
      unfold QRep.lt QRep.mul; decide
    exact R.lt_trans hq (R.lt_trans (R.mul_lt_mul_of_pos_right ht_gt h129_pos) (R.mul_lt_mul_of_pos_left ht_gt ht_pos))
  have hu_hi : u < 1 := by
    have ht_lt1 : R.tanh ξ₀ < 1 := R.tanh_lt_one ξ₀
    have := R.mul_lt_mul_of_pos_left ht_lt1 ht_pos; rw [R.mul_one] at this; exact R.lt_trans this ht_lt1
  have hu_pos : 0 < u := R.mul_pos ht_pos ht_pos
  have hu1_pos : 0 < u + 1 := R.lt_trans R.zero_lt_one (by have := R.add_lt_add_right hu_pos (1 : R); rwa [R.zero_add] at this)
  have h3u1_pos : 0 < 3 * u + 1 := R.lt_trans R.zero_lt_one (by
    have := R.add_lt_add_right (R.mul_pos (R.ofNat_pos (by decide : 0 < 3)) hu_pos) (1 : R); rwa [R.zero_add] at this)
  have hfac_num : 12 * (m1 - m2) - 7 * (m1 - m3) =
      m1 * (5 + 7 * R.sqrt ((3 + u) / (3 * (3 * u + 1))) - 12 / R.sqrt (u + 1)) := by
    have hm2_eq : m2 = m1 / R.sqrt (u + 1) := by
      have := whithamM_double hξ₀; rwa [R.add_comm 1 u] at this
    have hm3_eq : m3 = m1 * R.sqrt ((3 + u) / (3 * (3 * u + 1))) := by
      have := whithamM_triple hξ₀; rwa [R.add_comm 1 (3 * u)] at this
    rw [hm2_eq, hm3_eq, R.mul_sub 12, R.mul_sub 7, R.mul_sub m1, R.left_distrib m1 5]
    have h12m7 : 12 * m1 - 7 * m1 = 5 * m1 := by
      have h57 : (5 : R) + 7 = 12 := by change R.ofNat 5 + R.ofNat 7 = R.ofNat 12; rw [← R.ofNat_add]
      rw [← h57, R.right_distrib, R.add_sub_cancel]
    have hL : 12 * m1 - 12 * (m1 / R.sqrt (u + 1)) - (7 * m1 - 7 * (m1 * R.sqrt ((3 + u) / (3 * (3 * u + 1))))) =
        (12 * m1 - 7 * m1) + 7 * (m1 * R.sqrt ((3 + u) / (3 * (3 * u + 1)))) - 12 * (m1 / R.sqrt (u + 1)) := by
      have h4 : ∀ A B C D : R, (A - B) - (C - D) = (A - C) + D - B := fun A B C D => by
        rw [R.sub_eq_add_neg (A - B), R.neg_sub, R.sub_eq_add_neg A B, R.sub_eq_add_neg D C,
            R.sub_eq_add_neg ((A - C) + D), R.sub_eq_add_neg A C,
            R.add_assoc A (-B), R.add_comm (-B) (D + -C), ← R.add_assoc A (D + -C),
            R.add_comm D (-C), ← R.add_assoc A (-C) D]
      exact h4 _ _ _ _
    rw [hL, h12m7, R.mul_comm 5 m1, ← R.mul_assoc 7 m1, R.mul_comm 7 m1, R.mul_assoc m1 7,
        R.div_eq_mul_inv m1, R.div_eq_mul_inv 12, ← R.mul_assoc 12 m1, R.mul_comm 12 m1, R.mul_assoc m1 12]
  rw [hfac_num]
  apply R.mul_pos hm1_pos
  -- Prove 5 + 7 * √((3+u)/(3*(3u+1))) > 12 / √(u+1) from mu4_poly_pos!
  have hpoly := mu4_poly_pos hu_lo hu_hi
  have hA_pos : 0 < 8 * (22 * (u * u) + 175 * u + 45) := by
    have h1 := R.mul_pos (R.ofNat_pos (by decide : 0 < 22)) (R.mul_pos hu_pos hu_pos)
    have h2 := R.mul_pos (R.ofNat_pos (by decide : 0 < 175)) hu_pos
    have h3 : (0 : R) < 45 := R.ofNat_pos (by decide)
    exact R.mul_pos (R.ofNat_pos (by decide))
      (R.lt_trans h3 (by have := R.add_lt_add_right (R.lt_trans h1 (by have := R.add_lt_add_left h2 (22 * (u * u)); rwa [R.add_zero] at this)) 45; rwa [R.zero_add] at this))
  have hden_A : 0 < 3 * (u + 1) * (3 * u + 1) := R.mul_pos (R.mul_pos (R.ofNat_pos (by decide)) hu1_pos) h3u1_pos
  -- Step 1: 120 / √(u+1) > 8*(22u^2 + 175u + 45) / (3*(u+1)*(3u+1))
  -- Square of LHS - square of RHS = (14400*(3u+1)^2*(u+1) - A^2) / (9*(u+1)^2*(3u+1)^2) > 0!
  have hstep1 : 8 * (22 * (u * u) + 175 * u + 45) / (3 * (u + 1) * (3 * u + 1)) < 120 / R.sqrt (u + 1) := by
    have hL_nn : 0 ≤ 8 * (22 * (u * u) + 175 * u + 45) / (3 * (u + 1) * (3 * u + 1)) :=
      R.le_of_lt (R.div_pos hA_pos hden_A)
    have hR_pos : 0 < 120 / R.sqrt (u + 1) := R.div_pos (R.ofNat_pos (by decide)) (R.sqrt_pos hu1_pos)
    -- Compare squares:
    have hsq_lt : (8 * (22 * (u * u) + 175 * u + 45) / (3 * (u + 1) * (3 * u + 1))) *
        (8 * (22 * (u * u) + 175 * u + 45) / (3 * (u + 1) * (3 * u + 1))) <
        (120 / R.sqrt (u + 1)) * (120 / R.sqrt (u + 1)) := by
      have hR_sq : (120 / R.sqrt (u + 1)) * (120 / R.sqrt (u + 1)) = 14400 / (u + 1) := by
        have h14400 : (120 : R) * 120 = 14400 := by change R.ofNat 120 * R.ofNat 120 = R.ofNat 14400; rw [← R.ofNat_mul]
        rw [R.div_eq_mul_inv, R.div_eq_mul_inv, R.mul_assoc 120, ← R.mul_assoc (R.inv (R.sqrt (u + 1))) 120,
            R.mul_comm (R.inv (R.sqrt (u + 1))) 120, R.mul_assoc 120 (R.inv (R.sqrt (u + 1))),
            ← R.mul_assoc 120 120, h14400,
            ← R.inv_mul_eq_mul_inv _ _ (R.ne_of_gt (R.sqrt_pos hu1_pos)) (R.ne_of_gt (R.sqrt_pos hu1_pos)),
            R.sqrt_sq (R.le_of_lt hu1_pos)]
      rw [hR_sq]
      -- Multiply hpoly by inv (9 * (u+1)^2 * (3u+1)^2)
      have h9_eq : (3 * (u + 1) * (3 * u + 1)) * (3 * (u + 1) * (3 * u + 1)) =
          9 * ((u + 1) * (u + 1)) * ((3 * u + 1) * (3 * u + 1)) := by
        have h9 : (3 : R) * 3 = 9 := by change R.ofNat 3 * R.ofNat 3 = R.ofNat 9; rw [← R.ofNat_mul]
        -- 6-factor rearrangement
        have r3 : ∀ a b c : R, (a * b * c) * (a * b * c) = (a * a) * (b * b) * (c * c) := fun a b c => by
          calc (a * b * c) * (a * b * c) = (a * b) * (c * (a * b)) * c := by
                rw [R.mul_assoc (a * b), ← R.mul_assoc c (a * b) c, ← R.mul_assoc (a * b)]
            _ = (a * b) * (a * b) * (c * c) := by rw [R.mul_comm c (a * b), ← R.mul_assoc (a * b), R.mul_assoc ((a * b) * (a * b))]
            _ = (a * a) * (b * b) * (c * c) := by
                congr 1; rw [R.mul_assoc a b, ← R.mul_assoc b a b, R.mul_comm b a, R.mul_assoc a b b, ← R.mul_assoc a a]
        rw [r3 3 (u + 1) (3 * u + 1), h9]
      have hden_sq_pos : 0 < (3 * (u + 1) * (3 * u + 1)) * (3 * (u + 1) * (3 * u + 1)) := R.mul_pos hden_A hden_A
      have hm := R.mul_pos hpoly (R.inv_pos hden_sq_pos)
      rw [R.sub_mul] at hm
      have htermR : 129600 * ((3 * u + 1) * (3 * u + 1)) * (u + 1) *
          R.inv ((3 * (u + 1) * (3 * u + 1)) * (3 * (u + 1) * (3 * u + 1))) = 14400 / (u + 1) := by
        rw [h9_eq]
        have h9_ne : (9 : R) ≠ 0 := R.ne_of_gt (R.ofNat_pos (by decide))
        have hu1_ne : u + 1 ≠ 0 := R.ne_of_gt hu1_pos
        have h3u1_ne : (3 * u + 1) * (3 * u + 1) ≠ 0 := R.ne_of_gt (R.mul_pos h3u1_pos h3u1_pos)
        have h9u1_ne : 9 * ((u + 1) * (u + 1)) ≠ 0 := R.ne_of_gt (R.mul_pos (R.ofNat_pos (by decide)) (R.mul_pos hu1_pos hu1_pos))
        have h129600_eq : (129600 : R) = 14400 * 9 := by
          change R.ofNat 129600 = R.ofNat 14400 * R.ofNat 9; rw [← R.ofNat_mul]
        rw [R.inv_mul_eq_mul_inv _ _ h9u1_ne h3u1_ne,
            R.inv_mul_eq_mul_inv 9 ((u + 1) * (u + 1)) h9_ne (R.ne_of_gt (R.mul_pos hu1_pos hu1_pos)),
            R.inv_mul_eq_mul_inv (u + 1) (u + 1) hu1_ne hu1_ne,
            R.div_eq_mul_inv 14400]
        calc 129600 * ((3 * u + 1) * (3 * u + 1)) * (u + 1) * (R.inv 9 * (R.inv (u + 1) * R.inv (u + 1)) * R.inv ((3 * u + 1) * (3 * u + 1)))
            = 129600 * (R.inv 9 * R.inv (u + 1)) * (((3 * u + 1) * (3 * u + 1)) * R.inv ((3 * u + 1) * (3 * u + 1))) *
              ((u + 1) * R.inv (u + 1)) := by
              have r6 : ∀ a b c d e f : R, a * b * c * (d * (e * e) * f) = a * (d * e) * (b * f) * (c * e) := fun a b c d e f => by
                calc a * b * c * (d * (e * e) * f)
                    = a * (b * (c * (d * (e * e) * f))) := by rw [R.mul_assoc a b, R.mul_assoc a (b * c), R.mul_assoc b c]
                  _ = a * ((d * e) * (b * f) * (c * e)) := by
                      congr 1
                      calc b * (c * (d * (e * e) * f))
                          = b * (f * (c * (d * (e * e)))) := by
                            congr 1
                            rw [R.mul_comm (d * (e * e)) f, ← R.mul_assoc c f, R.mul_comm c f, R.mul_assoc f c]
                        _ = (b * f) * (c * (d * (e * e))) := (R.mul_assoc b f _).symm
                        _ = (b * f) * ((d * e) * (c * e)) := by
                            congr 1
                            rw [R.mul_comm c (d * (e * e)), R.mul_assoc d (e * e) c,
                                R.mul_assoc e e c, R.mul_comm e c, ← R.mul_assoc d e (c * e)]
                        _ = (d * e) * (b * f) * (c * e) := by
                            rw [← R.mul_assoc (b * f) (d * e), R.mul_comm (b * f) (d * e)]
                  _ = a * (d * e) * (b * f) * (c * e) := by rw [← R.mul_assoc a, ← R.mul_assoc a]
              exact r6 129600 ((3 * u + 1) * (3 * u + 1)) (u + 1) (R.inv 9) (R.inv (u + 1)) (R.inv ((3 * u + 1) * (3 * u + 1)))
          _ = 129600 * (R.inv 9 * R.inv (u + 1)) := by
              rw [R.mul_inv_cancel h3u1_ne, R.mul_one, R.mul_inv_cancel hu1_ne, R.mul_one]
          _ = 14400 * R.inv (u + 1) := by
              rw [h129600_eq, ← R.mul_assoc (14400 * 9), R.mul_assoc 14400 9, R.mul_inv_cancel h9_ne, R.mul_one]
      have htermL : (8 * (22 * (u * u) + 175 * u + 45)) * (8 * (22 * (u * u) + 175 * u + 45)) *
          R.inv ((3 * (u + 1) * (3 * u + 1)) * (3 * (u + 1) * (3 * u + 1))) =
          (8 * (22 * (u * u) + 175 * u + 45) / (3 * (u + 1) * (3 * u + 1))) *
          (8 * (22 * (u * u) + 175 * u + 45) / (3 * (u + 1) * (3 * u + 1))) := by
        rw [R.inv_mul_eq_mul_inv _ _ (R.ne_of_gt hden_A) (R.ne_of_gt hden_A), R.div_eq_mul_inv]
        have hsq2 : ∀ A B : R, (A * A) * (B * B) = (A * B) * (A * B) := fun A B => by
          rw [R.mul_assoc A A, ← R.mul_assoc A B B, R.mul_comm A B, R.mul_assoc B A B, ← R.mul_assoc A B, R.mul_comm B A]
        exact hsq2 _ _
      rw [htermR, htermL] at hm
      exact R.sub_pos.mp hm
    have hsq := R.sqrt_strictMono (R.mul_nonneg hL_nn hL_nn) hsq_lt
    rwa [R.sqrt_unique hL_nn rfl, R.sqrt_unique (R.le_of_lt hR_pos) rfl] at hsq
  -- Step 2: Algebraic identity: 8*(22u^2+175u+45)/(3*(u+1)*(3u+1)) = 144/(u+1) + 25 - 49*(3+u)/(3*(3u+1))
  have hA_ident : 8 * (22 * (u * u) + 175 * u + 45) / (3 * (u + 1) * (3 * u + 1)) =
      144 / (u + 1) + 25 - 49 * ((3 + u) / (3 * (3 * u + 1))) := by
    have hclear : (144 / (u + 1) + 25 - 49 * ((3 + u) / (3 * (3 * u + 1)))) * (3 * (u + 1) * (3 * u + 1)) =
        8 * (22 * (u * u) + 175 * u + 45) := by
      rw [R.sub_mul, R.right_distrib]
      have s1 : 144 / (u + 1) * (3 * (u + 1) * (3 * u + 1)) = 432 * (3 * u + 1) := by
        have h432 : (144 : R) * 3 = 432 := by change R.ofNat 144 * R.ofNat 3 = R.ofNat 432; rw [← R.ofNat_mul]
        rw [R.div_eq_mul_inv, R.mul_comm 3 (u + 1), R.mul_assoc (u + 1) 3, ← R.mul_assoc (144 * R.inv (u + 1)) (u + 1),
            R.mul_assoc 144 (R.inv (u + 1)), R.inv_mul_cancel (R.ne_of_gt hu1_pos), R.mul_one, ← R.mul_assoc 144 3, h432]
      have s2 : 49 * ((3 + u) / (3 * (3 * u + 1))) * (3 * (u + 1) * (3 * u + 1)) = 49 * (3 + u) * (u + 1) := by
        have h33u1 : 3 * (u + 1) * (3 * u + 1) = (3 * (3 * u + 1)) * (u + 1) := by
          rw [R.mul_assoc 3 (u + 1), R.mul_comm (u + 1) (3 * u + 1), ← R.mul_assoc 3 (3 * u + 1)]
        have h33_ne : (3 : R) * (3 * u + 1) ≠ 0 := R.ne_of_gt (R.mul_pos (R.ofNat_pos (by decide : 0 < 3)) h3u1_pos)
        rw [h33u1, R.mul_assoc 49, ← R.mul_assoc ((3 + u) / (3 * (3 * u + 1))),
            R.div_mul_cancel h33_ne, ← R.mul_assoc 49]
      rw [s1, s2]
      -- Verify polynomial identity 432*(3u+1) + 25*(3*(u+1)*(3u+1)) - 49*(3+u)*(u+1) = 8*(22u^2+175u+45) via Poly!
      let p1 : List Int := Poly.scale 432 [1, 3]
      let p2 : List Int := Poly.scale 75 (Poly.mul [1, 1] [1, 3])
      let p3 : List Int := Poly.scale 49 (Poly.mul [3, 1] [1, 1])
      let pL : List Int := Poly.sub (Poly.add p1 p2) p3
      let pR : List Int := Poly.scale 8 [45, 175, 22]
      have hpeq : pL = pR := by decide
      have hev := congrArg (fun p => Poly.eval p u) hpeq
      have hL_ev : Poly.eval pL u = 432 * (3 * u + 1) + 25 * (3 * (u + 1) * (3 * u + 1)) - 49 * (3 + u) * (u + 1) := by
        simp only [pL, p1, p2, p3, Poly.eval_sub, Poly.eval_add, Poly.eval_scale, Poly.eval_mul]
        simp only [Poly.eval, R.mul_zero, R.add_zero]
        have h432 : R.ofInt 432 = 432 := rfl
        have h75 : R.ofInt 75 = 25 * 3 := by change R.ofNat 75 = R.ofNat 25 * R.ofNat 3; rw [← R.ofNat_mul]
        have h49 : R.ofInt 49 = 49 := rfl
        have h3 : R.ofInt 3 = 3 := rfl
        have h1 : R.ofInt 1 = 1 := rfl
        rw [h432, h75, h49, h3, h1, R.mul_one, R.mul_comm u 3, R.add_comm 1 (3 * u),
            R.add_comm 1 u, ← R.mul_assoc 49 (3 + u), R.mul_assoc 25 3, ← R.mul_assoc 3 (u + 1)]
      have hR_ev : Poly.eval pR u = 8 * (22 * (u * u) + 175 * u + 45) := by
        simp only [pR, Poly.eval_scale, Poly.eval, R.mul_zero, R.add_zero]
        have h8 : R.ofInt 8 = 8 := rfl
        have h45 : R.ofInt 45 = 45 := rfl
        have h175 : R.ofInt 175 = 175 := rfl
        have h22 : R.ofInt 22 = 22 := rfl
        rw [h8, h45, h175, h22, R.left_distrib u 175, R.mul_comm u 175, R.mul_comm u 22,
            ← R.mul_assoc u 22 u, R.mul_comm u 22, R.mul_assoc 22 u u, R.add_comm 45, R.add_comm (175 * u)]
      rw [← hL_ev, hev, hR_ev]
    have hfin := congrArg (· * R.inv (3 * (u + 1) * (3 * u + 1))) hclear
    rw [R.mul_assoc, R.mul_inv_cancel (R.ne_of_gt hden_A), R.mul_one] at hfin
    exact hfin.symm
  rw [hA_ident] at hstep1
  -- Step 3: 144/(u+1) + 25 - 120/√(u+1) < 49*(3+u)/(3*(3u+1))
  -- Notice LHS = (12/√(u+1) - 5)^2 and RHS = (7*√((3+u)/(3*(3u+1))))^2!
  have hsq_final : (12 / R.sqrt (u + 1) - 5) * (12 / R.sqrt (u + 1) - 5) <
      (7 * R.sqrt ((3 + u) / (3 * (3 * u + 1)))) * (7 * R.sqrt ((3 + u) / (3 * (3 * u + 1)))) := by
    have hL_sq : (12 / R.sqrt (u + 1) - 5) * (12 / R.sqrt (u + 1) - 5) =
        144 / (u + 1) + 25 - 120 / R.sqrt (u + 1) := by
      have h144 : (12 : R) * 12 = 144 := by change R.ofNat 12 * R.ofNat 12 = R.ofNat 144; rw [← R.ofNat_mul]
      have h25 : (5 : R) * 5 = 25 := by change R.ofNat 5 * R.ofNat 5 = R.ofNat 25; rw [← R.ofNat_mul]
      have h60 : (12 : R) * 5 = 60 := by change R.ofNat 12 * R.ofNat 5 = R.ofNat 60; rw [← R.ofNat_mul]
      have h120 : (60 : R) + 60 = 120 := by change R.ofNat 60 + R.ofNat 60 = R.ofNat 120; rw [← R.ofNat_add]
      have ht1 : (12 / R.sqrt (u + 1)) * (12 / R.sqrt (u + 1)) = 144 / (u + 1) := by
        rw [R.div_eq_mul_inv, R.div_eq_mul_inv, R.mul_assoc 12, ← R.mul_assoc (R.inv (R.sqrt (u + 1))) 12,
            R.mul_comm (R.inv (R.sqrt (u + 1))) 12, R.mul_assoc 12 (R.inv (R.sqrt (u + 1))),
            ← R.mul_assoc 12 12, h144,
            ← R.inv_mul_eq_mul_inv _ _ (R.ne_of_gt (R.sqrt_pos hu1_pos)) (R.ne_of_gt (R.sqrt_pos hu1_pos)),
            R.sqrt_sq (R.le_of_lt hu1_pos)]
      have ht2 : (12 / R.sqrt (u + 1)) * 5 = 60 / R.sqrt (u + 1) := by
        rw [R.div_eq_mul_inv, R.div_eq_mul_inv, R.mul_assoc 12, R.mul_comm (R.inv (R.sqrt (u + 1))) 5, ← R.mul_assoc 12 5, h60]
      rw [R.mul_sub, R.sub_mul, R.sub_mul, ht1, ht2, R.mul_comm 5 (12 / R.sqrt (u + 1)), ht2, h25]
      rw [R.sub_eq_add_neg (144 / (u + 1) - 60 / R.sqrt (u + 1)), R.neg_sub,
          R.sub_eq_add_neg (144 / (u + 1)), R.sub_eq_add_neg 25,
          R.add_assoc (144 / (u + 1)), ← R.add_assoc (-(60 / R.sqrt (u + 1))),
          R.add_comm (-(60 / R.sqrt (u + 1))) 25, R.add_assoc 25, ← R.add_assoc (144 / (u + 1)),
          ← R.neg_add (60 / R.sqrt (u + 1)), R.div_eq_mul_inv 60, ← R.right_distrib 60 60, h120]; rfl
    have hR_sq : (7 * R.sqrt ((3 + u) / (3 * (3 * u + 1)))) * (7 * R.sqrt ((3 + u) / (3 * (3 * u + 1)))) =
        49 * ((3 + u) / (3 * (3 * u + 1))) := by
      have h49 : (7 : R) * 7 = 49 := by change R.ofNat 7 * R.ofNat 7 = R.ofNat 49; rw [← R.ofNat_mul]
      have hfrac_nn : 0 ≤ (3 + u) / (3 * (3 * u + 1)) :=
        R.le_of_lt (R.div_pos (R.lt_trans (R.ofNat_pos (by decide : 0 < 3)) (by have := R.add_lt_add_left hu_pos (3 : R); rwa [R.add_zero] at this))
          (R.mul_pos (R.ofNat_pos (by decide : 0 < 3)) h3u1_pos))
      rw [R.mul_assoc 7, ← R.mul_assoc (R.sqrt _) 7, R.mul_comm (R.sqrt _) 7, R.mul_assoc 7 (R.sqrt _),
          ← R.mul_assoc 7 7, h49, R.sqrt_sq hfrac_nn]
    rw [hL_sq, hR_sq]
    have h1 := R.add_lt_add_right hstep1 (49 * ((3 + u) / (3 * (3 * u + 1))) - 120 / R.sqrt (u + 1))
    have hL1 : (144 / (u + 1) + 25 - 49 * ((3 + u) / (3 * (3 * u + 1)))) +
        (49 * ((3 + u) / (3 * (3 * u + 1))) - 120 / R.sqrt (u + 1)) =
        144 / (u + 1) + 25 - 120 / R.sqrt (u + 1) := by
      rw [R.sub_eq_add_neg (144 / (u + 1) + 25), R.sub_eq_add_neg (49 * ((3 + u) / (3 * (3 * u + 1)))),
          R.add_assoc (144 / (u + 1) + 25), ← R.add_assoc (-(49 * ((3 + u) / (3 * (3 * u + 1))))),
          R.neg_add_cancel, R.zero_add]; rfl
    have hR1 : 120 / R.sqrt (u + 1) + (49 * ((3 + u) / (3 * (3 * u + 1))) - 120 / R.sqrt (u + 1)) =
        49 * ((3 + u) / (3 * (3 * u + 1))) := by
      rw [R.add_comm (120 / R.sqrt (u + 1)), R.sub_add_cancel]
    rwa [hL1, hR1] at h1
  -- Take square roots (or just observe RHS > 0, so LHS < RHS whether LHS ≥ 0 or LHS < 0!):
  have hRHS_pos : 0 < 7 * R.sqrt ((3 + u) / (3 * (3 * u + 1))) :=
    R.mul_pos (R.ofNat_pos (by decide : 0 < 7)) (R.sqrt_pos (R.div_pos
      (R.lt_trans (R.ofNat_pos (by decide : 0 < 3)) (by have := R.add_lt_add_left hu_pos (3 : R); rwa [R.add_zero] at this))
      (R.mul_pos (R.ofNat_pos (by decide : 0 < 3)) h3u1_pos)))
  have hlt_main : 12 / R.sqrt (u + 1) - 5 < 7 * R.sqrt ((3 + u) / (3 * (3 * u + 1))) := by
    rcases R.lt_trichotomy (12 / R.sqrt (u + 1) - 5) 0 with hneg | h0 | hpos
    · exact R.lt_trans hneg hRHS_pos
    · rw [h0]; exact hRHS_pos
    · have hsq := R.sqrt_strictMono (R.mul_nonneg (R.le_of_lt hpos) (R.le_of_lt hpos)) hsq_final
      rwa [R.sqrt_unique (R.le_of_lt hpos) rfl, R.sqrt_unique (R.le_of_lt hRHS_pos) rfl] at hsq
  have hadd5 := R.add_lt_add_left hlt_main 5
  have hL5 : 5 + (12 / R.sqrt (u + 1) - 5) = 12 / R.sqrt (u + 1) := by
    rw [R.add_comm 5, R.sub_add_cancel]
  rw [hL5] at hadd5
  exact R.sub_pos.mpr hadd5

-- ============================================================================
-- MAIN THEOREMS: COMPLETE RESOLUTION OF REMARK 6.3 OF EHRNSTRÖM–WAHLÉN (2019)
-- ============================================================================

/--
**Main Theorem (Analytic Resolution of Remark 6.3 of Ehrnström–Wahlén, 2019, arXiv:1602.05384).**

For the Whitham equation `u_t + 2u u_x + L u_x = 0` with symbol `m(ξ) = √(tanh(ξ)/ξ)`,
there exists a **unique** critical wavenumber `ξ₀ > 0` (localized to `2.44 < ξ₀ < 2.45`,
corresponding to critical period `P₀ = 2π / ξ₀ ≈ 2.5708`) such that:
  1. `μ₂(ξ) < 0` for all `0 < ξ < ξ₀` (subcritical pitchfork bifurcation for `P > k P₀`),
  2. `μ₂(ξ₀) = 0`,
  3. `μ₂(ξ) > 0` for all `ξ > ξ₀` (supercritical pitchfork bifurcation for `P < k P₀`),
  4. `μ₄(ξ₀) > 0` (degenerate supercritical pitchfork bifurcation at `P = k P₀`).
-/
theorem ehrnstrom_wahlen_remark_6_3 :
    ∃ ξ₀ : R,
      R.ofQ (Q.mk 244 100 (by decide)) < ξ₀ ∧
      ξ₀ < R.ofQ (Q.mk 245 100 (by decide)) ∧
      (∀ ξ : R, 0 < ξ → ξ < ξ₀ → mu2 ξ < 0) ∧
      mu2 ξ₀ = 0 ∧
      (∀ ξ : R, ξ₀ < ξ → 0 < mu2 ξ) ∧
      0 < mu4 ξ₀ ∧
      (∀ ξ : R, 0 < ξ → mu2 ξ = 0 → ξ = ξ₀) := by
  rcases G_unique_root with ⟨ξ₀, h244, h245, hG0, hGpos, hGneg⟩
  have hξ₀_pos : 0 < ξ₀ := R.lt_trans (R.ofQ_lt.mpr (by
    change QRep.lt (QRep.ofNat 0) ⟨244, 100, by decide⟩; unfold QRep.lt QRep.ofNat; decide)) h244
  have hmu2_0 : mu2 ξ₀ = 0 := (mu2_sign_equiv_G hξ₀_pos).2.1.mpr hG0
  have hmu2_lt : ∀ ξ : R, 0 < ξ → ξ < ξ₀ → mu2 ξ < 0 := fun ξ hξ hlt =>
    (mu2_sign_equiv_G hξ).1.mpr (hGpos ξ hξ hlt)
  have hmu2_gt : ∀ ξ : R, ξ₀ < ξ → 0 < mu2 ξ := fun ξ hgt =>
    (mu2_sign_equiv_G (R.lt_trans hξ₀_pos hgt)).2.2.mpr (hGneg ξ hgt)
  have hmu4_pos : 0 < mu4 ξ₀ := mu4_pos_at_root h244 hmu2_0
  have huniq : ∀ ξ : R, 0 < ξ → mu2 ξ = 0 → ξ = ξ₀ := fun ξ hξ h0 => by
    rcases R.lt_trichotomy ξ ξ₀ with hlt | heq | hgt
    · exact False.elim (R.lt_irrefl 0 (h0 ▸ hmu2_lt ξ hξ hlt))
    · exact heq
    · exact False.elim (R.lt_irrefl 0 (h0 ▸ hmu2_gt ξ hgt))
  exact ⟨ξ₀, h244, h245, hmu2_lt, hmu2_0, hmu2_gt, hmu4_pos, huniq⟩

/--
**Corollary (Unconditional Nondegeneracy for Theorem 6.4 of Ehrnström–Wahlén, 2019).**

For every positive wavenumber `ξ = 2π k / P > 0`, either `μ''(0) = 2 μ₂(ξ) ≠ 0` or
`μ⁽⁴⁾(0) = 24 μ₄(ξ) > 0`. Thus the analytic global bifurcation hypothesis
`∃ j ∈ ℕ, μ_{P,1}^{(j)}(0) ≠ 0` of Theorem 6.4 (`thm:global_whit`) holds unconditionally
for every finite period `P > 0`.
-/
theorem global_bifurcation_nondegeneracy :
    ∀ ξ : R, 0 < ξ → mu2 ξ ≠ 0 ∨ 0 < mu4 ξ := by
  rcases ehrnstrom_wahlen_remark_6_3 with ⟨ξ₀, _, _, hlt, _, hgt, hmu4, _⟩
  intro ξ hξ
  rcases R.lt_trichotomy ξ ξ₀ with h | rfl | h
  · exact Or.inl (R.ne_of_lt (hlt ξ hξ h))
  · exact Or.inr hmu4
  · exact Or.inl (R.ne_of_gt (hgt ξ h))

end WhithamBifurcation

#print axioms WhithamBifurcation.ehrnstrom_wahlen_remark_6_3
#print axioms WhithamBifurcation.global_bifurcation_nondegeneracy

