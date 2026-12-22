/-
  Resolution of Open Question 6 from:
  Daniel Gerth and Bernd Hofmann (2022),
  "A Note on Open Questions Asked to Analysis and Numerics Concerning the
   Hausdorff Moment Problem", arXiv:2206.04127.

  Main Result:
  Let H : l^2(N) -> l^2(N) be the infinite Hilbert matrix operator with entries
  H_{i,j} = 1 / (i + j + 1) (0-indexed, equivalent to 1 / (i + j - 1) for i,j >= 1),
  and let H_n : l^2(N) -> l^2(N) be its n x n leading truncation extended by zeros.
  Then for EVERY n : Nat,
      ||H - H_n||_{L(l^2, l^2)} = pi = ||H||_{L(l^2, l^2)}.

  Standalone pure Lean 4 (v4.36.0, Init-only, zero imports, zero custom axioms).
-/

namespace HilbertRemainder

/-! ## Section 1: Rational Numbers `Q` -/

/-- Raw rational representation `(num, denPred)` representing `num / (denPred + 1)`. -/
structure PreQ where
  num : Int
  denPred : Nat
  deriving DecidableEq

namespace PreQ

def den (q : PreQ) : Int := (q.denPred : Int) + 1

theorem den_pos (q : PreQ) : (0 : Int) < q.den := by
  unfold den; omega

def equiv (p q : PreQ) : Prop := p.num * q.den = q.num * p.den

instance decidableEquiv (p q : PreQ) : Decidable (equiv p q) :=
  inferInstanceAs (Decidable (p.num * q.den = q.num * p.den))

theorem equiv_refl (p : PreQ) : equiv p p := rfl
theorem equiv_symm {p q : PreQ} (h : equiv p q) : equiv q p := h.symm

theorem equiv_trans {p q r : PreQ} (hpq : equiv p q) (hqr : equiv q r) : equiv p r := by
  unfold equiv at *
  have hq : q.den ≠ 0 := Int.ne_of_gt q.den_pos
  have h1 : (p.num * r.den) * q.den = (r.num * p.den) * q.den := by grind
  exact Int.eq_of_mul_eq_mul_right hq h1

instance setoid : Setoid PreQ where
  r := equiv
  iseqv := ⟨equiv_refl, equiv_symm, equiv_trans⟩

def zero : PreQ := ⟨0, 0⟩
def one : PreQ := ⟨1, 0⟩
def ofInt (z : Int) : PreQ := ⟨z, 0⟩
def ofNat (n : Nat) : PreQ := ⟨(n : Int), 0⟩

def neg (p : PreQ) : PreQ := ⟨-p.num, p.denPred⟩

def add (p q : PreQ) : PreQ :=
  ⟨p.num * q.den + q.num * p.den, (p.denPred + 1) * (q.denPred + 1) - 1⟩

def mul (p q : PreQ) : PreQ :=
  ⟨p.num * q.num, (p.denPred + 1) * (q.denPred + 1) - 1⟩

def inv (p : PreQ) : PreQ :=
  if p.num > 0 then ⟨p.den, p.num.natAbs - 1⟩
  else if p.num < 0 then ⟨-p.den, p.num.natAbs - 1⟩
  else zero

def le (p q : PreQ) : Prop := p.num * q.den ≤ q.num * p.den

instance decidableLe (p q : PreQ) : Decidable (le p q) :=
  inferInstanceAs (Decidable (p.num * q.den ≤ q.num * p.den))

theorem den_mul_aux (a b : Nat) :
    (((a + 1) * (b + 1) - 1 : Nat) : Int) + 1 = ((a : Int) + 1) * ((b : Int) + 1) := by
  have h1 : 1 ≤ (a + 1) * (b + 1) := Nat.mul_pos (Nat.succ_pos a) (Nat.succ_pos b)
  have h2 : ((a + 1) * (b + 1) - 1) + 1 = (a + 1) * (b + 1) := Nat.sub_add_cancel h1
  have h3 : ((((a + 1) * (b + 1) - 1 : Nat) : Int) + 1) = (((a + 1) * (b + 1) : Nat) : Int) := by
    omega
  rw [h3]
  simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one]

theorem den_add (p q : PreQ) : (add p q).den = p.den * q.den := by
  unfold add den; exact den_mul_aux p.denPred q.denPred

theorem den_mul (p q : PreQ) : (mul p q).den = p.den * q.den := by
  unfold mul den; exact den_mul_aux p.denPred q.denPred

theorem num_add (p q : PreQ) : (add p q).num = p.num * q.den + q.num * p.den := rfl
theorem num_mul (p q : PreQ) : (mul p q).num = p.num * q.num := rfl

theorem neg_respects {p p' : PreQ} (h : equiv p p') : equiv (neg p) (neg p') := by
  unfold equiv neg den at *; grind

theorem add_respects {p p' q q' : PreQ} (hp : equiv p p') (hq : equiv q q') :
    equiv (add p q) (add p' q') := by
  unfold equiv at *
  rw [den_add, den_add]
  dsimp only [add]
  grind

theorem mul_respects {p p' q q' : PreQ} (hp : equiv p p') (hq : equiv q q') :
    equiv (mul p q) (mul p' q') := by
  unfold equiv at *
  rw [den_mul, den_mul]
  dsimp only [mul]
  grind

theorem inv_respects {p p' : PreQ} (h : equiv p p') : equiv (inv p) (inv p') := by
  unfold equiv at *
  have hdp := p.den_pos
  have hdp' := p'.den_pos
  unfold inv
  by_cases hp0 : p.num > 0
  · have hp'0 : p'.num > 0 := by
      have : p'.num * p.den > 0 := by rw [← h]; exact Int.mul_pos hp0 hdp'
      by_cases hle : p'.num ≤ 0
      · have := Int.mul_nonpos_of_nonpos_of_nonneg hle (Int.le_of_lt hdp); omega
      · omega
    simp only [hp0, hp'0, ↓reduceIte]
    have h1 : (⟨p.den, p.num.natAbs - 1⟩ : PreQ).den = p.num := by dsimp [den]; omega
    have h2 : (⟨p'.den, p'.num.natAbs - 1⟩ : PreQ).den = p'.num := by dsimp [den]; omega
    rw [h1, h2]; grind
  · by_cases hpneg : p.num < 0
    · have hp'notpos : ¬ (p'.num > 0) := by
        intro hc
        have h1 : p.num * p'.den < 0 := Int.mul_neg_of_neg_of_pos hpneg hdp'
        have h2 : p'.num * p.den > 0 := Int.mul_pos hc hdp
        omega
      have hp'neg : p'.num < 0 := by
        have h1 : p.num * p'.den < 0 := Int.mul_neg_of_neg_of_pos hpneg hdp'
        by_cases hge : 0 ≤ p'.num
        · have := Int.mul_nonneg hge (Int.le_of_lt hdp); omega
        · omega
      simp only [hp0, hpneg, hp'notpos, hp'neg, ↓reduceIte]
      have h1 : (⟨-p.den, p.num.natAbs - 1⟩ : PreQ).den = -p.num := by dsimp [den]; omega
      have h2 : (⟨-p'.den, p'.num.natAbs - 1⟩ : PreQ).den = -p'.num := by dsimp [den]; omega
      rw [h1, h2]; grind
    · have hpz : p.num = 0 := by omega
      have hp'z : p'.num = 0 := by
        have h1 : p'.num * p.den = 0 := by rw [← h, hpz, Int.zero_mul]
        rcases Int.mul_eq_zero.mp h1 with h2 | h2
        · exact h2
        · omega
      simp only [hpz, hp'z, show ¬((0 : Int) > 0) by omega, ↓reduceIte]

theorem le_respects {p p' q q' : PreQ} (hp : equiv p p') (hq : equiv q q') :
    le p q ↔ le p' q' := by
  unfold le equiv at *
  have hdp := p.den_pos
  have hdp' := p'.den_pos
  have hdq := q.den_pos
  have hdq' := q'.den_pos
  have hprod_pos : 0 < p'.den * q'.den := Int.mul_pos hdp' hdq'
  have hprod_pos2 : 0 < p.den * q.den := Int.mul_pos hdp hdq
  constructor
  · intro hle
    have hmul : (p.num * q.den) * (p'.den * q'.den) ≤ (q.num * p.den) * (p'.den * q'.den) :=
      Int.mul_le_mul_of_nonneg_right hle (Int.le_of_lt hprod_pos)
    have hL : (p.num * q.den) * (p'.den * q'.den) = (p'.num * q'.den) * (p.den * q.den) := by grind
    have hR : (q.num * p.den) * (p'.den * q'.den) = (q'.num * p'.den) * (p.den * q.den) := by grind
    rw [hL, hR] at hmul
    exact Int.le_of_mul_le_mul_right hmul hprod_pos2
  · intro hle
    have hmul : (p'.num * q'.den) * (p.den * q.den) ≤ (q'.num * p'.den) * (p.den * q.den) :=
      Int.mul_le_mul_of_nonneg_right hle (Int.le_of_lt hprod_pos2)
    have hL : (p'.num * q'.den) * (p.den * q.den) = (p.num * q.den) * (p'.den * q'.den) := by grind
    have hR : (q'.num * p'.den) * (p.den * q.den) = (q.num * p.den) * (p'.den * q'.den) := by grind
    rw [hL, hR] at hmul
    exact Int.le_of_mul_le_mul_right hmul hprod_pos

end PreQ

/-- The ordered field of rational numbers `Q`. -/
def Q : Type := Quotient PreQ.setoid

namespace Q

abbrev mk (p : PreQ) : Q := Quotient.mk PreQ.setoid p
def ofInt (z : Int) : Q := mk (PreQ.ofInt z)
def ofNat (n : Nat) : Q := mk (PreQ.ofNat n)
def zero : Q := ofNat 0
def one : Q := ofNat 1

instance : Zero Q := ⟨zero⟩
instance : One Q := ⟨one⟩
instance (n : Nat) : OfNat Q n := ⟨ofNat n⟩

def neg : Q → Q :=
  Quotient.lift (fun p => mk (PreQ.neg p)) (fun _ _ h => Quotient.sound (PreQ.neg_respects h))

def add : Q → Q → Q :=
  Quotient.lift₂ (fun p q => mk (PreQ.add p q))
    (fun _ _ _ _ hp hq => Quotient.sound (PreQ.add_respects hp hq))

def mul : Q → Q → Q :=
  Quotient.lift₂ (fun p q => mk (PreQ.mul p q))
    (fun _ _ _ _ hp hq => Quotient.sound (PreQ.mul_respects hp hq))

def inv : Q → Q :=
  Quotient.lift (fun p => mk (PreQ.inv p)) (fun _ _ h => Quotient.sound (PreQ.inv_respects h))

def sub (x y : Q) : Q := add x (neg y)
def div (x y : Q) : Q := mul x (inv y)

instance : Neg Q := ⟨neg⟩
instance : Add Q := ⟨add⟩
instance : Sub Q := ⟨sub⟩
instance : Mul Q := ⟨mul⟩
instance : Div Q := ⟨div⟩

def le : Q → Q → Prop :=
  Quotient.lift₂ PreQ.le (fun _ _ _ _ hp hq => propext (PreQ.le_respects hp hq))

def lt (x y : Q) : Prop := le x y ∧ x ≠ y

instance : LE Q := ⟨le⟩
instance : LT Q := ⟨lt⟩

instance decidableEq : DecidableEq Q := fun x y =>
  Quotient.recOnSubsingleton₂ x y fun p q =>
    if h : PreQ.equiv p q then isTrue (Quotient.sound h)
    else isFalse (fun heq => h (Quotient.exact heq))

instance decidableLe (x y : Q) : Decidable (x ≤ y) :=
  Quotient.recOnSubsingleton₂ x y fun p q => PreQ.decidableLe p q

instance decidableLt (x y : Q) : Decidable (x < y) :=
  inferInstanceAs (Decidable (x ≤ y ∧ x ≠ y))

def abs (x : Q) : Q := if (0 : Q) ≤ x then x else -x

theorem mk_add (p q : PreQ) : mk p + mk q = mk (PreQ.add p q) := rfl
theorem mk_mul (p q : PreQ) : mk p * mk q = mk (PreQ.mul p q) := rfl
theorem mk_neg (p : PreQ) : -mk p = mk (PreQ.neg p) := rfl
theorem mk_inv (p : PreQ) : inv (mk p) = mk (PreQ.inv p) := rfl
theorem mk_le (p q : PreQ) : (mk p ≤ mk q) ↔ PreQ.le p q := Iff.rfl

theorem add_comm (x y : Q) : x + y = y + x :=
  Quotient.inductionOn₂ x y fun p q => Quotient.sound <| by
    change PreQ.equiv (PreQ.add p q) (PreQ.add q p)
    unfold PreQ.equiv; rw [PreQ.den_add, PreQ.den_add]; dsimp [PreQ.add]; grind

theorem add_assoc (x y z : Q) : (x + y) + z = x + (y + z) :=
  Quotient.inductionOn₃ x y z fun p q r => Quotient.sound <| by
    change PreQ.equiv (PreQ.add (PreQ.add p q) r) (PreQ.add p (PreQ.add q r))
    unfold PreQ.equiv; simp only [PreQ.den_add, PreQ.num_add]; grind

theorem zero_add (x : Q) : 0 + x = x :=
  Quotient.inductionOn x fun p => Quotient.sound <| by
    change PreQ.equiv (PreQ.add (PreQ.ofNat 0) p) p
    unfold PreQ.equiv; rw [PreQ.den_add]; dsimp [PreQ.add, PreQ.ofNat, PreQ.den]; grind

theorem add_zero (x : Q) : x + 0 = x := by rw [add_comm, zero_add]

theorem add_neg_cancel (x : Q) : x + (-x) = 0 :=
  Quotient.inductionOn x fun p => Quotient.sound <| by
    change PreQ.equiv (PreQ.add p (PreQ.neg p)) (PreQ.ofNat 0)
    unfold PreQ.equiv; rw [PreQ.den_add]; dsimp [PreQ.add, PreQ.neg, PreQ.ofNat, PreQ.den]; grind

theorem mul_comm (x y : Q) : x * y = y * x :=
  Quotient.inductionOn₂ x y fun p q => Quotient.sound <| by
    change PreQ.equiv (PreQ.mul p q) (PreQ.mul q p)
    unfold PreQ.equiv; rw [PreQ.den_mul, PreQ.den_mul]; dsimp [PreQ.mul]; grind

theorem mul_assoc (x y z : Q) : (x * y) * z = x * (y * z) :=
  Quotient.inductionOn₃ x y z fun p q r => Quotient.sound <| by
    change PreQ.equiv (PreQ.mul (PreQ.mul p q) r) (PreQ.mul p (PreQ.mul q r))
    unfold PreQ.equiv; simp only [PreQ.den_mul]; dsimp only [PreQ.mul]; grind

theorem one_mul (x : Q) : 1 * x = x :=
  Quotient.inductionOn x fun p => Quotient.sound <| by
    change PreQ.equiv (PreQ.mul (PreQ.ofNat 1) p) p
    unfold PreQ.equiv; rw [PreQ.den_mul]; dsimp [PreQ.mul, PreQ.ofNat, PreQ.den]; grind

theorem mul_one (x : Q) : x * 1 = x := by rw [mul_comm, one_mul]

theorem left_distrib (x y z : Q) : x * (y + z) = x * y + x * z :=
  Quotient.inductionOn₃ x y z fun p q r => Quotient.sound <| by
    change PreQ.equiv (PreQ.mul p (PreQ.add q r)) (PreQ.add (PreQ.mul p q) (PreQ.mul p r))
    unfold PreQ.equiv; simp only [PreQ.den_mul, PreQ.den_add, PreQ.num_mul, PreQ.num_add]; grind

theorem right_distrib (x y z : Q) : (x + y) * z = x * z + y * z := by
  rw [mul_comm, left_distrib, mul_comm z x, mul_comm z y]

theorem mul_inv_cancel {x : Q} (hx : x ≠ 0) : x * inv x = 1 := by
  induction x using Quotient.inductionOn with
  | h p =>
    have hpz : p.num ≠ 0 := by
      intro h0
      apply hx
      apply Quotient.sound
      change PreQ.equiv p (PreQ.ofNat 0)
      unfold PreQ.equiv; dsimp [PreQ.ofNat, PreQ.den]; rw [h0]; simp
    apply Quotient.sound
    change PreQ.equiv (PreQ.mul p (PreQ.inv p)) (PreQ.ofNat 1)
    unfold PreQ.equiv; rw [PreQ.den_mul]; dsimp [PreQ.mul, PreQ.inv, PreQ.ofNat]
    have h1den : (PreQ.ofNat 1).den = 1 := rfl
    by_cases hpos : p.num > 0
    · simp only [hpos, ↓reduceIte]
      have hden : (⟨p.den, p.num.natAbs - 1⟩ : PreQ).den = p.num := by dsimp [PreQ.den]; omega
      rw [hden]; dsimp [PreQ.den]; grind
    · have hneg : p.num < 0 := by omega
      simp only [hpos, hneg, ↓reduceIte]
      have hden : (⟨-p.den, p.num.natAbs - 1⟩ : PreQ).den = -p.num := by dsimp [PreQ.den]; omega
      rw [hden]; dsimp [PreQ.den]; grind

theorem zero_mul (x : Q) : 0 * x = 0 := by
  have h : 0 * x + 0 * x = 0 * x := by rw [← right_distrib, zero_add]
  have h2 := congrArg (· + -(0 * x)) h
  rw [add_assoc, add_neg_cancel, add_zero] at h2
  exact h2

theorem mul_zero (x : Q) : x * 0 = 0 := by rw [mul_comm, zero_mul]

theorem neg_mul (x y : Q) : (-x) * y = -(x * y) := by
  have h : x * y + (-x) * y = 0 := by rw [← right_distrib, add_neg_cancel, zero_mul]
  have h2 := congrArg (-(x * y) + ·) h
  rw [← add_assoc, add_comm (-(x * y)), add_neg_cancel, zero_add, add_zero] at h2
  exact h2

theorem mul_neg (x y : Q) : x * (-y) = -(x * y) := by rw [mul_comm, neg_mul, mul_comm]

theorem neg_neg (x : Q) : -(-x) = x := by
  have h := add_neg_cancel (-x)
  have h2 := congrArg (x + ·) h
  rw [← add_assoc, add_neg_cancel, zero_add, add_zero] at h2
  exact h2

theorem neg_add (x y : Q) : -(x + y) = -x + -y := by
  have h : (x + y) + (-x + -y) = 0 := by
    rw [add_assoc, ← add_assoc y (-x), add_comm y (-x), add_assoc (-x) y,
        add_neg_cancel, add_zero, add_neg_cancel]
  have h2 := congrArg (-(x + y) + ·) h
  rw [← add_assoc, add_comm (-(x + y)), add_neg_cancel, zero_add, add_zero] at h2
  exact h2.symm

theorem sub_eq_add_neg (x y : Q) : x - y = x + (-y) := rfl

theorem le_refl (x : Q) : x ≤ x :=
  Quotient.inductionOn x fun _ => Int.le_refl _

theorem le_trans {x y z : Q} (h1 : x ≤ y) (h2 : y ≤ z) : x ≤ z := by
  induction x, y, z using Quotient.inductionOn₃ with
  | h p q r =>
    rw [mk_le] at h1 h2 ⊢
    unfold PreQ.le at *
    have hA : p.num * q.den * r.den ≤ q.num * p.den * r.den :=
      Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt r.den_pos)
    have hB : q.num * r.den * p.den ≤ r.num * q.den * p.den :=
      Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt p.den_pos)
    have hC : p.num * r.den * q.den ≤ r.num * p.den * q.den := by grind
    exact Int.le_of_mul_le_mul_right hC q.den_pos

theorem le_antisymm {x y : Q} (h1 : x ≤ y) (h2 : y ≤ x) : x = y := by
  induction x, y using Quotient.inductionOn₂ with
  | h p q =>
    rw [mk_le] at h1 h2
    exact Quotient.sound (Int.le_antisymm h1 h2)

theorem le_total (x y : Q) : x ≤ y ∨ y ≤ x :=
  Quotient.inductionOn₂ x y fun _ _ => Int.le_total _ _

theorem add_le_add_left {x y : Q} (h : x ≤ y) (z : Q) : z + x ≤ z + y := by
  induction x, y, z using Quotient.inductionOn₃ with
  | h p q r =>
    rw [mk_le] at h
    rw [mk_add, mk_add, mk_le]
    unfold PreQ.le at *
    rw [PreQ.den_add, PreQ.den_add]
    dsimp only [PreQ.add]
    have hrr : 0 ≤ r.den * r.den :=
      Int.mul_nonneg (Int.le_of_lt r.den_pos) (Int.le_of_lt r.den_pos)
    have hm := Int.mul_le_mul_of_nonneg_right h hrr
    grind

theorem mul_nonneg {x y : Q} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ x * y := by
  induction x, y using Quotient.inductionOn₂ with
  | h p q =>
    change PreQ.le (PreQ.ofNat 0) p at hx
    change PreQ.le (PreQ.ofNat 0) q at hy
    change PreQ.le (PreQ.ofNat 0) (PreQ.mul p q)
    unfold PreQ.le at *
    dsimp [PreQ.ofNat, PreQ.mul, PreQ.den] at *
    have hxp : 0 ≤ p.num := by omega
    have hyp : 0 ≤ q.num := by omega
    have hmul : 0 ≤ p.num * q.num := Int.mul_nonneg hxp hyp
    omega

theorem le_of_lt {x y : Q} (h : x < y) : x ≤ y := h.1
theorem not_le_of_lt {x y : Q} (h : x < y) : ¬ (y ≤ x) := fun hyx => h.2 (le_antisymm h.1 hyx)

theorem lt_of_not_le {x y : Q} (h : ¬ (y ≤ x)) : x < y := by
  rcases le_total x y with hxy | hyx
  · exact ⟨hxy, fun heq => h (heq ▸ le_refl x)⟩
  · exact absurd hyx h

theorem ofNat_add (m n : Nat) : ofNat (m + n) = ofNat m + ofNat n :=
  Quotient.sound <| by
    change PreQ.equiv (PreQ.ofNat (m + n)) (PreQ.add (PreQ.ofNat m) (PreQ.ofNat n))
    unfold PreQ.equiv; rw [PreQ.den_add]; dsimp [PreQ.add, PreQ.ofNat, PreQ.den]; omega

theorem ofNat_mul (m n : Nat) : ofNat (m * n) = ofNat m * ofNat n :=
  Quotient.sound <| by
    change PreQ.equiv (PreQ.ofNat (m * n)) (PreQ.mul (PreQ.ofNat m) (PreQ.ofNat n))
    unfold PreQ.equiv; rw [PreQ.den_mul, PreQ.num_mul]; dsimp [PreQ.ofNat, PreQ.den]

theorem ofNat_le_ofNat {m n : Nat} : ofNat m ≤ ofNat n ↔ m ≤ n := by
  change PreQ.le (PreQ.ofNat m) (PreQ.ofNat n) ↔ m ≤ n
  unfold PreQ.le; dsimp [PreQ.ofNat, PreQ.den]; omega

theorem ofNat_pos (n : Nat) : (0 : Q) < ofNat (n + 1) := by
  refine ⟨ofNat_le_ofNat.mpr (Nat.zero_le _), ?_⟩
  intro h
  have he : PreQ.equiv (PreQ.ofNat 0) (PreQ.ofNat (n + 1)) := Quotient.exact h
  unfold PreQ.equiv at he; dsimp [PreQ.ofNat, PreQ.den] at he; omega

theorem archimedean (x : Q) : ∃ n : Nat, x < ofNat n := by
  induction x using Quotient.inductionOn with
  | h p =>
    refine ⟨p.num.natAbs + 1, lt_of_not_le ?_⟩
    intro hle
    change PreQ.le (PreQ.ofNat (p.num.natAbs + 1)) p at hle
    unfold PreQ.le at hle; dsimp [PreQ.ofNat, PreQ.den] at hle
    have h1 : ((p.num.natAbs : Int) + 1) * 1 ≤
              ((p.num.natAbs : Int) + 1) * ((p.denPred : Int) + 1) :=
      Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega

theorem add_le_add_right {x y : Q} (h : x ≤ y) (z : Q) : x + z ≤ y + z := by
  rw [add_comm x z, add_comm y z]; exact add_le_add_left h z

theorem add_le_add {a b c d : Q} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  le_trans (add_le_add_right h1 c) (add_le_add_left h2 b)

theorem neg_le_neg {x y : Q} (h : x ≤ y) : -y ≤ -x := by
  have h1 := add_le_add_left h (-x + -y)
  have hL : (-x + -y) + x = -y := by
    rw [add_comm (-x), add_assoc, add_comm (-x) x, add_neg_cancel, add_zero]
  have hR : (-x + -y) + y = -x := by
    rw [add_assoc, add_comm (-y) y, add_neg_cancel, add_zero]
  rw [hL, hR] at h1; exact h1

theorem sub_nonneg {x y : Q} : (0 : Q) ≤ x - y ↔ y ≤ x := by
  constructor
  · intro h
    have h1 := add_le_add_right h y
    rw [zero_add, sub_eq_add_neg, add_assoc, add_comm (-y) y, add_neg_cancel, add_zero] at h1
    exact h1
  · intro h
    have h1 := add_le_add_right h (-y)
    rw [add_neg_cancel] at h1
    exact h1

theorem mul_le_mul_of_nonneg_left {a b c : Q} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  have hba : 0 ≤ b - a := sub_nonneg.mpr h
  have hm : 0 ≤ c * (b - a) := mul_nonneg hc hba
  have heq : c * (b - a) = c * b - c * a := by
    rw [sub_eq_add_neg, left_distrib, mul_neg]; rfl
  rw [heq] at hm
  exact sub_nonneg.mp hm

theorem mul_le_mul_of_nonneg_right {a b c : Q} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  rw [mul_comm a c, mul_comm b c]; exact mul_le_mul_of_nonneg_left h hc

theorem lt_trans {x y z : Q} (h1 : x < y) (h2 : y < z) : x < z :=
  ⟨le_trans h1.1 h2.1, fun heq => h1.2 (le_antisymm h1.1 (heq ▸ h2.1))⟩

theorem lt_of_le_of_lt {x y z : Q} (h1 : x ≤ y) (h2 : y < z) : x < z :=
  ⟨le_trans h1 h2.1, fun heq => h2.2 (le_antisymm h2.1 (heq ▸ h1))⟩

theorem lt_of_lt_of_le {x y z : Q} (h1 : x < y) (h2 : y ≤ z) : x < z :=
  ⟨le_trans h1.1 h2, fun heq => h1.2 (le_antisymm h1.1 (heq ▸ h2))⟩

theorem add_lt_add_left {x y : Q} (h : x < y) (z : Q) : z + x < z + y := by
  refine ⟨add_le_add_left h.1 z, fun heq => h.2 ?_⟩
  have h2 := congrArg (-z + ·) heq
  rw [← add_assoc, ← add_assoc, add_comm (-z) z, add_neg_cancel, zero_add, zero_add] at h2
  exact h2

theorem add_lt_add_right {x y : Q} (h : x < y) (z : Q) : x + z < y + z := by
  rw [add_comm x z, add_comm y z]; exact add_lt_add_left h z

theorem add_lt_add {a b c d : Q} (h1 : a < b) (h2 : c < d) : a + c < b + d :=
  lt_trans (add_lt_add_right h1 c) (add_lt_add_left h2 b)

theorem mul_pos {x y : Q} (hx : 0 < x) (hy : 0 < y) : 0 < x * y := by
  refine ⟨mul_nonneg hx.1 hy.1, fun heq => ?_⟩
  have h1 : x * inv x = 1 := mul_inv_cancel (Ne.symm hx.2)
  have h2 : y = 0 := by
    have := congrArg (inv x * ·) heq.symm
    rw [← mul_assoc, mul_comm (inv x) x, h1, one_mul, mul_zero] at this
    exact this
  exact hy.2 h2.symm

theorem inv_pos {x : Q} (hx : 0 < x) : 0 < inv x := by
  apply lt_of_not_le
  intro hle
  have hneg : 0 ≤ -inv x := by
    have := neg_le_neg hle
    have hz : -(0 : Q) = 0 := by
      have h := add_neg_cancel (0 : Q); rw [zero_add] at h; exact h
    rw [hz] at this; exact this
  have h1 : 0 ≤ x * (-inv x) := mul_nonneg hx.1 hneg
  rw [mul_neg, mul_inv_cancel (Ne.symm hx.2)] at h1
  have h01 : (0 : Q) < 1 := ofNat_pos 0
  have h2 : (1 : Q) ≤ 0 := by
    have := neg_le_neg h1
    rw [neg_neg] at this
    have hz : -(0 : Q) = 0 := by
      have h := add_neg_cancel (0 : Q); rw [zero_add] at h; exact h
    rw [hz] at this; exact this
  exact not_le_of_lt h01 h2

theorem mul_lt_mul_of_pos_left {a b c : Q} (h : a < b) (hc : 0 < c) : c * a < c * b := by
  refine ⟨mul_le_mul_of_nonneg_left h.1 hc.1, fun heq => h.2 ?_⟩
  have h1 := congrArg (inv c * ·) heq
  rw [← mul_assoc, ← mul_assoc, mul_comm (inv c) c, mul_inv_cancel (Ne.symm hc.2),
      one_mul, one_mul] at h1
  exact h1

theorem mul_lt_mul_of_pos_right {a b c : Q} (h : a < b) (hc : 0 < c) : a * c < b * c := by
  rw [mul_comm a c, mul_comm b c]; exact mul_lt_mul_of_pos_left h hc

theorem inv_le_inv {a b : Q} (ha : 0 < a) (hab : a ≤ b) : inv b ≤ inv a := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have h1 : a * inv b ≤ b * inv b := mul_le_mul_of_nonneg_right hab (inv_pos hb).1
  rw [mul_inv_cancel (Ne.symm hb.2)] at h1
  have h2 : inv a * (a * inv b) ≤ inv a * 1 := mul_le_mul_of_nonneg_left h1 (inv_pos ha).1
  rw [← mul_assoc, mul_comm (inv a) a, mul_inv_cancel (Ne.symm ha.2), one_mul, mul_one] at h2
  exact h2

theorem abs_nonneg (x : Q) : 0 ≤ abs x := by
  unfold abs
  split
  · assumption
  · rename_i h
    have hlt : x < 0 := lt_of_not_le h
    have := neg_le_neg hlt.1
    have hz : -(0 : Q) = 0 := by
      have h0 := add_neg_cancel (0 : Q); rw [zero_add] at h0; exact h0
    rw [hz] at this; exact this

theorem le_abs_self (x : Q) : x ≤ abs x := by
  unfold abs
  split
  · exact le_refl x
  · rename_i h
    have hlt : x < 0 := lt_of_not_le h
    have hneg : 0 ≤ -x := by
      have := neg_le_neg hlt.1
      have hz : -(0 : Q) = 0 := by
        have h0 := add_neg_cancel (0 : Q); rw [zero_add] at h0; exact h0
      rw [hz] at this; exact this
    exact le_trans hlt.1 hneg

theorem neg_le_abs (x : Q) : -x ≤ abs x := by
  unfold abs
  split
  · rename_i h
    have hneg : -x ≤ 0 := by
      have := neg_le_neg h
      have hz : -(0 : Q) = 0 := by
        have h0 := add_neg_cancel (0 : Q); rw [zero_add] at h0; exact h0
      rw [hz] at this; exact this
    exact le_trans hneg h
  · exact le_refl (-x)

theorem abs_le {x y : Q} : abs x ≤ y ↔ (-y ≤ x ∧ x ≤ y) := by
  constructor
  · intro h
    refine ⟨?_, le_trans (le_abs_self x) h⟩
    have := neg_le_neg (le_trans (neg_le_abs x) h)
    rw [neg_neg] at this; exact this
  · rintro ⟨h1, h2⟩
    unfold abs
    split
    · exact h2
    · have := neg_le_neg h1; rw [neg_neg] at this; exact this

theorem abs_neg (x : Q) : abs (-x) = abs x := by
  apply le_antisymm
  · exact abs_le.mpr ⟨neg_le_neg (le_abs_self x), neg_le_abs x⟩
  · refine abs_le.mpr ⟨?_, ?_⟩
    · have h1 := neg_le_neg (le_abs_self (-x))
      rw [neg_neg] at h1; exact h1
    · have h2 := neg_le_abs (-x)
      rw [neg_neg] at h2; exact h2

theorem abs_add (x y : Q) : abs (x + y) ≤ abs x + abs y := by
  apply abs_le.mpr
  constructor
  · rw [neg_add]
    have hx := neg_le_neg (neg_le_abs x); rw [neg_neg] at hx
    have hy := neg_le_neg (neg_le_abs y); rw [neg_neg] at hy
    exact add_le_add hx hy
  · exact add_le_add (le_abs_self x) (le_abs_self y)

theorem abs_mul (x y : Q) : abs (x * y) = abs x * abs y := by
  unfold abs
  by_cases hx : (0 : Q) ≤ x <;> by_cases hy : (0 : Q) ≤ y
  · have hxy : 0 ≤ x * y := mul_nonneg hx hy
    simp only [hx, hy, hxy, ↓reduceIte]
  · have hy' : 0 ≤ -y := by
      have := neg_le_neg (lt_of_not_le hy).1
      have hz : -(0 : Q) = 0 := by have h0 := add_neg_cancel (0 : Q); rw [zero_add] at h0; exact h0
      rw [hz] at this; exact this
    have hxy : 0 ≤ -(x * y) := by rw [← mul_neg]; exact mul_nonneg hx hy'
    simp only [hx, hy, ↓reduceIte, mul_neg]
    split
    · rename_i hpos
      have h0 : x * y = 0 := le_antisymm (by
        have := neg_le_neg hxy; rw [neg_neg] at this
        have hz : -(0 : Q) = 0 := by have h0 := add_neg_cancel (0 : Q); rw [zero_add] at h0; exact h0
        rw [hz] at this; exact this) hpos
      rw [h0]
      have hz : -(0 : Q) = 0 := by have h0 := add_neg_cancel (0 : Q); rw [zero_add] at h0; exact h0
      exact hz.symm
    · rfl
  · have hx' : 0 ≤ -x := by
      have := neg_le_neg (lt_of_not_le hx).1
      have hz : -(0 : Q) = 0 := by have h0 := add_neg_cancel (0 : Q); rw [zero_add] at h0; exact h0
      rw [hz] at this; exact this
    have hxy : 0 ≤ -(x * y) := by rw [← neg_mul]; exact mul_nonneg hx' hy
    simp only [hx, hy, ↓reduceIte, neg_mul]
    split
    · rename_i hpos
      have h0 : x * y = 0 := le_antisymm (by
        have := neg_le_neg hxy; rw [neg_neg] at this
        have hz : -(0 : Q) = 0 := by have h0 := add_neg_cancel (0 : Q); rw [zero_add] at h0; exact h0
        rw [hz] at this; exact this) hpos
      rw [h0]
      have hz : -(0 : Q) = 0 := by have h0 := add_neg_cancel (0 : Q); rw [zero_add] at h0; exact h0
      exact hz.symm
    · rfl
  · have hx' : 0 ≤ -x := by
      have := neg_le_neg (lt_of_not_le hx).1
      have hz : -(0 : Q) = 0 := by have h0 := add_neg_cancel (0 : Q); rw [zero_add] at h0; exact h0
      rw [hz] at this; exact this
    have hy' : 0 ≤ -y := by
      have := neg_le_neg (lt_of_not_le hy).1
      have hz : -(0 : Q) = 0 := by have h0 := add_neg_cancel (0 : Q); rw [zero_add] at h0; exact h0
      rw [hz] at this; exact this
    have hxy : 0 ≤ x * y := by
      have := mul_nonneg hx' hy'
      rw [neg_mul, mul_neg, neg_neg] at this; exact this
    simp only [hx, hy, hxy, ↓reduceIte, neg_mul, mul_neg, neg_neg]

theorem abs_sub_comm (x y : Q) : abs (x - y) = abs (y - x) := by
  have : -(x - y) = y - x := by
    rw [sub_eq_add_neg, neg_add, neg_neg, add_comm]; rfl
  rw [← abs_neg, this]

theorem exists_inv_nat_lt {eps : Q} (heps : 0 < eps) : ∃ k : Nat, inv (ofNat (k + 1)) < eps := by
  obtain ⟨n, hn⟩ := archimedean (inv eps)
  refine ⟨n, ?_⟩
  have h1 : inv eps < ofNat (n + 1) :=
    lt_of_lt_of_le hn (ofNat_le_ofNat.mpr (Nat.le_succ n))
  have hpos : 0 < inv eps := inv_pos heps
  have h2 := mul_lt_mul_of_pos_right h1 heps
  rw [mul_comm (inv eps) eps, mul_inv_cancel (Ne.symm heps.2)] at h2
  have h3 := mul_lt_mul_of_pos_left h2 (inv_pos (ofNat_pos n))
  rw [mul_one, ← mul_assoc, mul_comm (inv (ofNat (n + 1))),
      mul_inv_cancel (Ne.symm (ofNat_pos n).2), one_mul] at h3
  exact h3

instance : Trans (· ≤ · : Q → Q → Prop) (· ≤ · : Q → Q → Prop) (· ≤ · : Q → Q → Prop) where
  trans := le_trans

instance : Trans (· < · : Q → Q → Prop) (· < · : Q → Q → Prop) (· < · : Q → Q → Prop) where
  trans := lt_trans

instance : Trans (· ≤ · : Q → Q → Prop) (· < · : Q → Q → Prop) (· < · : Q → Q → Prop) where
  trans := lt_of_le_of_lt

instance : Trans (· < · : Q → Q → Prop) (· ≤ · : Q → Q → Prop) (· < · : Q → Q → Prop) where
  trans := lt_of_lt_of_le

end Q

/-! ## Section 2: Real Numbers `R` (Cauchy Completion of `Q`) -/

/-- A sequence of rationals is Cauchy. -/
def IsCauchy (a : Nat → Q) : Prop :=
  ∀ eps : Q, 0 < eps → ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n → Q.abs (a m - a n) < eps

/-- Raw real number: a Cauchy sequence of rationals. -/
structure PreR where
  seq : Nat → Q
  cauchy : IsCauchy seq

namespace PreR

def equiv (a b : PreR) : Prop :=
  ∀ eps : Q, 0 < eps → ∃ N : Nat, ∀ n : Nat, N ≤ n → Q.abs (a.seq n - b.seq n) < eps

theorem equiv_refl (a : PreR) : equiv a a := fun eps heps => ⟨0, fun n _ => by
  have h0 : a.seq n - a.seq n = 0 := Q.add_neg_cancel (a.seq n)
  rw [h0]
  have ha0 : Q.abs (0 : Q) = 0 := by unfold Q.abs; simp [Q.le_refl]
  rw [ha0]; exact heps⟩

theorem equiv_symm {a b : PreR} (h : equiv a b) : equiv b a := fun eps heps => by
  obtain ⟨N, hN⟩ := h eps heps
  exact ⟨N, fun n hn => by rw [Q.abs_sub_comm]; exact hN n hn⟩

theorem half_pos {eps : Q} (heps : 0 < eps) : 0 < eps * Q.inv (Q.ofNat 2) :=
  Q.mul_pos heps (Q.inv_pos (Q.ofNat_pos 1))

theorem half_add_half (eps : Q) : eps * Q.inv (Q.ofNat 2) + eps * Q.inv (Q.ofNat 2) = eps := by
  rw [← Q.left_distrib]
  have h1 : Q.inv (Q.ofNat 2) + Q.inv (Q.ofNat 2) = Q.ofNat 2 * Q.inv (Q.ofNat 2) := by
    have h2 : Q.ofNat 2 = 1 + 1 := Q.ofNat_add 1 1
    rw [h2, Q.right_distrib, Q.one_mul]
  rw [h1, Q.mul_inv_cancel (Ne.symm (Q.ofNat_pos 1).2), Q.mul_one]

theorem equiv_trans {a b c : PreR} (hab : equiv a b) (hbc : equiv b c) : equiv a c :=
  fun eps heps => by
    have he2 := half_pos heps
    obtain ⟨N1, hN1⟩ := hab _ he2
    obtain ⟨N2, hN2⟩ := hbc _ he2
    refine ⟨max N1 N2, fun n hn => ?_⟩
    have h1 := hN1 n (Nat.le_trans (Nat.le_max_left N1 N2) hn)
    have h2 := hN2 n (Nat.le_trans (Nat.le_max_right N1 N2) hn)
    have hsplit : a.seq n - c.seq n = (a.seq n - b.seq n) + (b.seq n - c.seq n) := by
      simp only [Q.sub_eq_add_neg]
      rw [Q.add_assoc, ← Q.add_assoc (-b.seq n), Q.add_comm (-b.seq n) (b.seq n),
          Q.add_neg_cancel, Q.zero_add]
    rw [hsplit]
    have htri := Q.abs_add (a.seq n - b.seq n) (b.seq n - c.seq n)
    have hsum := Q.add_lt_add h1 h2
    rw [half_add_half] at hsum
    exact Q.lt_of_le_of_lt htri hsum

instance setoid : Setoid PreR where
  r := equiv
  iseqv := ⟨equiv_refl, equiv_symm, equiv_trans⟩

def ofQ (q : Q) : PreR :=
  ⟨fun _ => q, fun eps heps => ⟨0, fun _ _ _ _ => by
    rw [Q.sub_eq_add_neg, Q.add_neg_cancel]
    have ha0 : Q.abs (0 : Q) = 0 := by unfold Q.abs; simp [Q.le_refl]
    rw [ha0]; exact heps⟩⟩

theorem cauchy_bounded (a : PreR) : ∃ B : Q, 0 < B ∧ ∀ n : Nat, Q.abs (a.seq n) ≤ B := by
  obtain ⟨N, hN⟩ := a.cauchy 1 (Q.ofNat_pos 0)
  -- Take B = max over i ≤ N of |a_i| + 1
  suffices ∀ k : Nat, ∃ B : Q, 0 < B ∧ ∀ i : Nat, i ≤ k → Q.abs (a.seq i) ≤ B by
    obtain ⟨B0, hB0pos, hB0⟩ := this N
    refine ⟨B0 + 1, Q.lt_trans hB0pos (by
      have := Q.add_lt_add_left (Q.ofNat_pos 0) B0; rw [Q.add_zero] at this; exact this), fun n => ?_⟩
    by_cases hn : n ≤ N
    · exact Q.le_trans (hB0 n hn) (by
        have := Q.add_le_add_left (Q.ofNat_pos 0).1 B0; rw [Q.add_zero] at this; exact this)
    · have hge : N ≤ n := by omega
      have hdiff := hN n N hge (Nat.le_refl N)
      have hsplit : a.seq n = a.seq N + (a.seq n - a.seq N) := by
        rw [Q.sub_eq_add_neg, Q.add_comm (a.seq n), ← Q.add_assoc, Q.add_neg_cancel, Q.zero_add]
      rw [hsplit]
      exact Q.le_trans (Q.abs_add _ _) (Q.add_le_add (hB0 N (Nat.le_refl N)) hdiff.1)
  intro k
  induction k with
  | zero =>
    refine ⟨Q.abs (a.seq 0) + 1, ?_, fun i hi => ?_⟩
    · exact Q.lt_of_le_of_lt (Q.abs_nonneg _) (by
        have := Q.add_lt_add_left (Q.ofNat_pos 0) (Q.abs (a.seq 0)); rw [Q.add_zero] at this; exact this)
    · have : i = 0 := by omega
      rw [this]
      have := Q.add_le_add_left (Q.ofNat_pos 0).1 (Q.abs (a.seq 0)); rw [Q.add_zero] at this; exact this
  | succ k ih =>
    obtain ⟨B, hBpos, hB⟩ := ih
    refine ⟨B + Q.abs (a.seq (k + 1)), ?_, fun i hi => ?_⟩
    · exact Q.lt_of_lt_of_le hBpos (by
        have := Q.add_le_add_left (Q.abs_nonneg (a.seq (k + 1))) B; rw [Q.add_zero] at this; exact this)
    · by_cases hik : i ≤ k
      · exact Q.le_trans (hB i hik) (by
          have := Q.add_le_add_left (Q.abs_nonneg (a.seq (k + 1))) B; rw [Q.add_zero] at this; exact this)
      · have : i = k + 1 := by omega
        rw [this]
        have := Q.add_le_add_right hBpos.1 (Q.abs (a.seq (k + 1))); rw [Q.zero_add] at this; exact this

def neg (a : PreR) : PreR :=
  ⟨fun n => -a.seq n, fun eps heps => by
    obtain ⟨N, hN⟩ := a.cauchy eps heps
    refine ⟨N, fun m n hm hn => ?_⟩
    have : -a.seq m - -a.seq n = -(a.seq m - a.seq n) := by
      rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add]
    rw [this, Q.abs_neg]
    exact hN m n hm hn⟩

def add (a b : PreR) : PreR :=
  ⟨fun n => a.seq n + b.seq n, fun eps heps => by
    have he2 := half_pos heps
    obtain ⟨N1, hN1⟩ := a.cauchy _ he2
    obtain ⟨N2, hN2⟩ := b.cauchy _ he2
    refine ⟨max N1 N2, fun m n hm hn => ?_⟩
    have hsplit : (a.seq m + b.seq m) - (a.seq n + b.seq n) =
                  (a.seq m - a.seq n) + (b.seq m - b.seq n) := by
      simp only [Q.sub_eq_add_neg, Q.neg_add]
      rw [Q.add_assoc, ← Q.add_assoc (b.seq m), Q.add_comm (b.seq m) (-a.seq n),
          Q.add_assoc (-a.seq n), ← Q.add_assoc]
    rw [hsplit]
    have h1 := hN1 m n (Nat.le_trans (Nat.le_max_left _ _) hm) (Nat.le_trans (Nat.le_max_left _ _) hn)
    have h2 := hN2 m n (Nat.le_trans (Nat.le_max_right _ _) hm) (Nat.le_trans (Nat.le_max_right _ _) hn)
    have hsum := Q.add_lt_add h1 h2
    rw [half_add_half] at hsum
    exact Q.lt_of_le_of_lt (Q.abs_add _ _) hsum⟩

def mul (a b : PreR) : PreR :=
  ⟨fun n => a.seq n * b.seq n, fun eps heps => by
    obtain ⟨Ba, hBa_pos, hBa⟩ := cauchy_bounded a
    obtain ⟨Bb, hBb_pos, hBb⟩ := cauchy_bounded b
    have he2 := half_pos heps
    have hea : 0 < (eps * Q.inv (Q.ofNat 2)) * Q.inv Bb := Q.mul_pos he2 (Q.inv_pos hBb_pos)
    have heb : 0 < (eps * Q.inv (Q.ofNat 2)) * Q.inv Ba := Q.mul_pos he2 (Q.inv_pos hBa_pos)
    obtain ⟨N1, hN1⟩ := a.cauchy _ hea
    obtain ⟨N2, hN2⟩ := b.cauchy _ heb
    refine ⟨max N1 N2, fun m n hm hn => ?_⟩
    have hsplit : a.seq m * b.seq m - a.seq n * b.seq n =
                  (a.seq m - a.seq n) * b.seq m + a.seq n * (b.seq m - b.seq n) := by
      simp only [Q.sub_eq_add_neg, Q.right_distrib, Q.left_distrib, Q.neg_mul, Q.mul_neg]
      rw [Q.add_assoc, ← Q.add_assoc (-(a.seq n * b.seq m)),
          Q.add_comm (-(a.seq n * b.seq m)) (a.seq n * b.seq m), Q.add_neg_cancel, Q.zero_add]
    rw [hsplit]
    have h1 : Q.abs ((a.seq m - a.seq n) * b.seq m) < eps * Q.inv (Q.ofNat 2) := by
      rw [Q.abs_mul]
      have ha := hN1 m n (Nat.le_trans (Nat.le_max_left _ _) hm) (Nat.le_trans (Nat.le_max_left _ _) hn)
      have h1a := Q.mul_le_mul_of_nonneg_left (hBb m) (Q.abs_nonneg (a.seq m - a.seq n))
      have h1b := Q.mul_lt_mul_of_pos_right ha hBb_pos
      rw [Q.mul_assoc, Q.mul_comm (Q.inv Bb) Bb, Q.mul_inv_cancel (Ne.symm hBb_pos.2), Q.mul_one] at h1b
      exact Q.lt_of_le_of_lt h1a h1b
    have h2 : Q.abs (a.seq n * (b.seq m - b.seq n)) < eps * Q.inv (Q.ofNat 2) := by
      rw [Q.abs_mul]
      have hb := hN2 m n (Nat.le_trans (Nat.le_max_right _ _) hm) (Nat.le_trans (Nat.le_max_right _ _) hn)
      have h2a := Q.mul_le_mul_of_nonneg_right (hBa n) (Q.abs_nonneg (b.seq m - b.seq n))
      have h2b := Q.mul_lt_mul_of_pos_right hb hBa_pos
      rw [Q.mul_assoc, Q.mul_comm (Q.inv Ba) Ba, Q.mul_inv_cancel (Ne.symm hBa_pos.2),
          Q.mul_one, Q.mul_comm _ Ba] at h2b
      exact Q.lt_of_le_of_lt h2a h2b
    have hsum := Q.add_lt_add h1 h2
    rw [half_add_half] at hsum
    exact Q.lt_of_le_of_lt (Q.abs_add _ _) hsum⟩

def le (a b : PreR) : Prop :=
  ∀ eps : Q, 0 < eps → ∃ N : Nat, ∀ n : Nat, N ≤ n → a.seq n ≤ b.seq n + eps

theorem neg_respects {a a' : PreR} (h : equiv a a') : equiv (neg a) (neg a') :=
  fun eps heps => by
    obtain ⟨N, hN⟩ := h eps heps
    refine ⟨N, fun n hn => ?_⟩
    have : -a.seq n - -a'.seq n = -(a.seq n - a'.seq n) := by
      rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add]
    dsimp [neg]; rw [this, Q.abs_neg]; exact hN n hn

theorem add_respects {a a' b b' : PreR} (ha : equiv a a') (hb : equiv b b') :
    equiv (add a b) (add a' b') := fun eps heps => by
  have he2 := half_pos heps
  obtain ⟨N1, hN1⟩ := ha _ he2
  obtain ⟨N2, hN2⟩ := hb _ he2
  refine ⟨max N1 N2, fun n hn => ?_⟩
  dsimp [add]
  have hsplit : (a.seq n + b.seq n) - (a'.seq n + b'.seq n) =
                (a.seq n - a'.seq n) + (b.seq n - b'.seq n) := by
    simp only [Q.sub_eq_add_neg, Q.neg_add]
    rw [Q.add_assoc, ← Q.add_assoc (b.seq n), Q.add_comm (b.seq n) (-a'.seq n),
        Q.add_assoc (-a'.seq n), ← Q.add_assoc]
  rw [hsplit]
  have h1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have h2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have hsum := Q.add_lt_add h1 h2
  rw [half_add_half] at hsum
  exact Q.lt_of_le_of_lt (Q.abs_add _ _) hsum

theorem mul_respects {a a' b b' : PreR} (ha : equiv a a') (hb : equiv b b') :
    equiv (mul a b) (mul a' b') := fun eps heps => by
  obtain ⟨Ba', hBa'_pos, hBa'⟩ := cauchy_bounded a'
  obtain ⟨Bb, hBb_pos, hBb⟩ := cauchy_bounded b
  have he2 := half_pos heps
  have hea : 0 < (eps * Q.inv (Q.ofNat 2)) * Q.inv Bb := Q.mul_pos he2 (Q.inv_pos hBb_pos)
  have heb : 0 < (eps * Q.inv (Q.ofNat 2)) * Q.inv Ba' := Q.mul_pos he2 (Q.inv_pos hBa'_pos)
  obtain ⟨N1, hN1⟩ := ha _ hea
  obtain ⟨N2, hN2⟩ := hb _ heb
  refine ⟨max N1 N2, fun n hn => ?_⟩
  dsimp [mul]
  have hsplit : a.seq n * b.seq n - a'.seq n * b'.seq n =
                (a.seq n - a'.seq n) * b.seq n + a'.seq n * (b.seq n - b'.seq n) := by
    simp only [Q.sub_eq_add_neg, Q.right_distrib, Q.left_distrib, Q.neg_mul, Q.mul_neg]
    rw [Q.add_assoc, ← Q.add_assoc (-(a'.seq n * b.seq n)),
        Q.add_comm (-(a'.seq n * b.seq n)) (a'.seq n * b.seq n), Q.add_neg_cancel, Q.zero_add]
  rw [hsplit]
  have h1 : Q.abs ((a.seq n - a'.seq n) * b.seq n) < eps * Q.inv (Q.ofNat 2) := by
    rw [Q.abs_mul]
    have h1a := Q.mul_le_mul_of_nonneg_left (hBb n) (Q.abs_nonneg (a.seq n - a'.seq n))
    have h1b := Q.mul_lt_mul_of_pos_right (hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)) hBb_pos
    rw [Q.mul_assoc, Q.mul_comm (Q.inv Bb) Bb, Q.mul_inv_cancel (Ne.symm hBb_pos.2), Q.mul_one] at h1b
    exact Q.lt_of_le_of_lt h1a h1b
  have h2 : Q.abs (a'.seq n * (b.seq n - b'.seq n)) < eps * Q.inv (Q.ofNat 2) := by
    rw [Q.abs_mul]
    have h2a := Q.mul_le_mul_of_nonneg_right (hBa' n) (Q.abs_nonneg (b.seq n - b'.seq n))
    have h2b := Q.mul_lt_mul_of_pos_right (hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)) hBa'_pos
    rw [Q.mul_assoc, Q.mul_comm (Q.inv Ba') Ba', Q.mul_inv_cancel (Ne.symm hBa'_pos.2),
        Q.mul_one, Q.mul_comm _ Ba'] at h2b
    exact Q.lt_of_le_of_lt h2a h2b
  have hsum := Q.add_lt_add h1 h2
  rw [half_add_half] at hsum
  exact Q.lt_of_le_of_lt (Q.abs_add _ _) hsum

theorem le_respects_aux {a a' b b' : PreR} (ha : equiv a a') (hb : equiv b b') (h : le a b) :
    le a' b' := fun eps heps => by
  have he3 : 0 < eps * Q.inv (Q.ofNat 3) := Q.mul_pos heps (Q.inv_pos (Q.ofNat_pos 2))
  obtain ⟨N1, hN1⟩ := ha _ he3
  obtain ⟨N2, hN2⟩ := hb _ he3
  obtain ⟨N3, hN3⟩ := h _ he3
  refine ⟨max N1 (max N2 N3), fun n hn => ?_⟩
  have h1 := Q.abs_le.mp (hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)).1
  have h2 := Q.abs_le.mp (hN2 n (Nat.le_trans (Nat.le_trans (Nat.le_max_left N2 N3) (Nat.le_max_right N1 _)) hn)).1
  have h3 := hN3 n (Nat.le_trans (Nat.le_trans (Nat.le_max_right N2 N3) (Nat.le_max_right N1 _)) hn)
  have ha' : a'.seq n ≤ a.seq n + eps * Q.inv (Q.ofNat 3) := by
    have := Q.add_le_add_right h1.1 (a'.seq n + eps * Q.inv (Q.ofNat 3))
    have hL : -(eps * Q.inv (Q.ofNat 3)) + (a'.seq n + eps * Q.inv (Q.ofNat 3)) = a'.seq n := by
      rw [Q.add_comm (a'.seq n), ← Q.add_assoc, Q.add_comm (-(eps * Q.inv (Q.ofNat 3))),
          Q.add_neg_cancel, Q.zero_add]
    have hR : (a.seq n - a'.seq n) + (a'.seq n + eps * Q.inv (Q.ofNat 3)) =
              a.seq n + eps * Q.inv (Q.ofNat 3) := by
      rw [Q.sub_eq_add_neg, Q.add_assoc, ← Q.add_assoc (-a'.seq n), Q.add_comm (-a'.seq n) (a'.seq n),
          Q.add_neg_cancel, Q.zero_add]
    rw [hL, hR] at this; exact this
  have hb' : b.seq n ≤ b'.seq n + eps * Q.inv (Q.ofNat 3) := by
    have := Q.add_le_add_right h2.2 (b'.seq n)
    rw [Q.sub_eq_add_neg, Q.add_assoc, Q.add_comm (-b'.seq n) (b'.seq n), Q.add_neg_cancel,
        Q.add_zero, Q.add_comm] at this
    exact this
  have h3sum : eps * Q.inv (Q.ofNat 3) + eps * Q.inv (Q.ofNat 3) + eps * Q.inv (Q.ofNat 3) = eps := by
    rw [← Q.left_distrib, ← Q.left_distrib]
    have h3q : Q.ofNat 3 = 1 + 1 + 1 := by
      change Q.ofNat 3 = Q.ofNat 1 + Q.ofNat 1 + Q.ofNat 1
      rw [← Q.ofNat_add, ← Q.ofNat_add]
    have hi3 : Q.inv (Q.ofNat 3) + Q.inv (Q.ofNat 3) + Q.inv (Q.ofNat 3) =
               Q.ofNat 3 * Q.inv (Q.ofNat 3) := by
      rw [h3q, Q.right_distrib, Q.right_distrib, Q.one_mul]
    rw [hi3, Q.mul_inv_cancel (Ne.symm (Q.ofNat_pos 2).2), Q.mul_one]
  calc a'.seq n
      ≤ a.seq n + eps * Q.inv (Q.ofNat 3) := ha'
    _ ≤ (b.seq n + eps * Q.inv (Q.ofNat 3)) + eps * Q.inv (Q.ofNat 3) := Q.add_le_add_right h3 _
    _ ≤ ((b'.seq n + eps * Q.inv (Q.ofNat 3)) + eps * Q.inv (Q.ofNat 3)) + eps * Q.inv (Q.ofNat 3) :=
        Q.add_le_add_right (Q.add_le_add_right hb' _) _
    _ = b'.seq n + (eps * Q.inv (Q.ofNat 3) + eps * Q.inv (Q.ofNat 3) + eps * Q.inv (Q.ofNat 3)) := by
        rw [Q.add_assoc, Q.add_assoc, Q.add_assoc]
    _ = b'.seq n + eps := by rw [h3sum]

theorem le_respects {a a' b b' : PreR} (ha : equiv a a') (hb : equiv b b') :
    le a b ↔ le a' b' :=
  ⟨le_respects_aux ha hb, le_respects_aux (equiv_symm ha) (equiv_symm hb)⟩

theorem not_equiv_zero_away {a : PreR} (h : ¬ equiv a (ofQ 0)) :
    ∃ c : Q, 0 < c ∧ ∃ N : Nat, ∀ n : Nat, N ≤ n → c ≤ Q.abs (a.seq n) := by
  have h1 : ∃ eps : Q, 0 < eps ∧ ∀ N : Nat, ∃ n : Nat, N ≤ n ∧ ¬ (Q.abs (a.seq n - 0) < eps) := by
    apply Classical.byContradiction
    intro hcon
    apply h
    intro eps heps
    apply Classical.byContradiction
    intro hno
    apply hcon
    refine ⟨eps, heps, fun N => ?_⟩
    apply Classical.byContradiction
    intro hall
    apply hno
    refine ⟨N, fun n hn => ?_⟩
    apply Classical.byContradiction
    intro hlt
    exact hall ⟨n, hn, hlt⟩
  obtain ⟨eps, heps, hinf⟩ := h1
  have he2 := half_pos heps
  obtain ⟨N0, hN0⟩ := a.cauchy _ he2
  obtain ⟨n0, hn0_ge, hn0_big⟩ := hinf N0
  refine ⟨eps * Q.inv (Q.ofNat 2), he2, N0, fun n hn => ?_⟩
  have hsub0 : a.seq n0 - 0 = a.seq n0 := by
    rw [Q.sub_eq_add_neg]
    have hz : -(0 : Q) = 0 := by have h0 := Q.add_neg_cancel (0 : Q); rw [Q.zero_add] at h0; exact h0
    rw [hz, Q.add_zero]
  rw [hsub0] at hn0_big
  have hge : eps ≤ Q.abs (a.seq n0) := by
    apply Classical.byContradiction
    intro hnot
    exact hn0_big (Q.lt_of_not_le hnot)
  have hdiff := hN0 n0 n hn0_ge hn
  have hsplit : a.seq n0 = a.seq n + (a.seq n0 - a.seq n) := by
    rw [Q.sub_eq_add_neg, Q.add_comm (a.seq n0), ← Q.add_assoc, Q.add_neg_cancel, Q.zero_add]
  have htri : Q.abs (a.seq n0) ≤ Q.abs (a.seq n) + Q.abs (a.seq n0 - a.seq n) := by
    conv => lhs; rw [hsplit]
    exact Q.abs_add _ _
  have hlt : eps ≤ Q.abs (a.seq n) + eps * Q.inv (Q.ofNat 2) :=
    Q.le_trans hge (Q.le_trans htri (Q.add_le_add_left hdiff.1 _))
  have hsub := Q.add_le_add_right hlt (-(eps * Q.inv (Q.ofNat 2)))
  rw [Q.add_assoc, Q.add_neg_cancel, Q.add_zero] at hsub
  have hhalf : eps + -(eps * Q.inv (Q.ofNat 2)) = eps * Q.inv (Q.ofNat 2) := by
    have h1 := congrArg (· + -(eps * Q.inv (Q.ofNat 2))) (half_add_half eps).symm
    rw [Q.add_assoc, Q.add_neg_cancel, Q.add_zero] at h1
    exact h1
  rw [hhalf] at hsub
  exact hsub

noncomputable def inv (a : PreR) : PreR := by
  classical exact
  if h : equiv a (ofQ 0) then ofQ 0
  else
    let hex := not_equiv_zero_away h
    let c := Classical.choose hex
    let hc := (Classical.choose_spec hex).1
    let N0 := Classical.choose (Classical.choose_spec hex).2
    let hN0 := Classical.choose_spec (Classical.choose_spec hex).2
    ⟨fun n => if N0 ≤ n then Q.inv (a.seq n) else 0, fun eps heps => by
      have hcc : 0 < c * c := Q.mul_pos hc hc
      obtain ⟨N1, hN1⟩ := a.cauchy (eps * (c * c)) (Q.mul_pos heps hcc)
      refine ⟨max N0 N1, fun m n hm hn => ?_⟩
      have hm0 : N0 ≤ m := Nat.le_trans (Nat.le_max_left _ _) hm
      have hn0 : N0 ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
      have hm1 : N1 ≤ m := Nat.le_trans (Nat.le_max_right _ _) hm
      have hn1 : N1 ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
      simp only [hm0, hn0, ↓reduceIte]
      have ham_nz : a.seq m ≠ 0 := by
        intro hz
        have hc0 := hN0 m hm0
        rw [hz] at hc0
        have ha0 : Q.abs (0 : Q) = 0 := by unfold Q.abs; simp [Q.le_refl]
        rw [ha0] at hc0
        exact Q.not_le_of_lt hc hc0
      have han_nz : a.seq n ≠ 0 := by
        intro hz
        have hc0 := hN0 n hn0
        rw [hz] at hc0
        have ha0 : Q.abs (0 : Q) = 0 := by unfold Q.abs; simp [Q.le_refl]
        rw [ha0] at hc0
        exact Q.not_le_of_lt hc hc0
      have hdiff_eq : Q.inv (a.seq m) - Q.inv (a.seq n) =
                      (a.seq n - a.seq m) * (Q.inv (a.seq m) * Q.inv (a.seq n)) := by
        rw [Q.sub_eq_add_neg (a.seq n), Q.right_distrib, Q.neg_mul,
            ← Q.mul_assoc (a.seq n), Q.mul_comm (a.seq n) (Q.inv (a.seq m)), Q.mul_assoc,
            Q.mul_inv_cancel han_nz, Q.mul_one,
            ← Q.mul_assoc (a.seq m), Q.mul_inv_cancel ham_nz, Q.one_mul, Q.sub_eq_add_neg]
      rw [hdiff_eq, Q.abs_mul, Q.abs_mul]
      have habs_inv : ∀ x : Q, x ≠ 0 → Q.abs (Q.inv x) = Q.inv (Q.abs x) := by
        intro x hx
        have hpos : 0 < Q.abs x := by
          refine ⟨Q.abs_nonneg x, fun heq => hx ?_⟩
          have hle : Q.abs x ≤ 0 := heq.symm ▸ Q.le_refl (0 : Q)
          have hle' := Q.abs_le.mp hle
          have hz : -(0 : Q) = 0 := by have h0 := Q.add_neg_cancel (0 : Q); rw [Q.zero_add] at h0; exact h0
          rw [hz] at hle'
          exact Q.le_antisymm hle'.2 hle'.1
        have h1 : Q.abs x * Q.abs (Q.inv x) = 1 := by
          rw [← Q.abs_mul, Q.mul_inv_cancel hx]
          unfold Q.abs
          have h01 : (0 : Q) ≤ 1 := (Q.ofNat_pos 0).1
          simp only [h01, ↓reduceIte]
        have h2 := congrArg (Q.inv (Q.abs x) * ·) h1
        rw [← Q.mul_assoc, Q.mul_comm (Q.inv (Q.abs x)), Q.mul_inv_cancel (Ne.symm hpos.2),
            Q.one_mul, Q.mul_one] at h2
        exact h2
      rw [habs_inv _ ham_nz, habs_inv _ han_nz]
      have him : Q.inv (Q.abs (a.seq m)) ≤ Q.inv c := Q.inv_le_inv hc (hN0 m hm0)
      have hin : Q.inv (Q.abs (a.seq n)) ≤ Q.inv c := Q.inv_le_inv hc (hN0 n hn0)
      have hprod_le : Q.inv (Q.abs (a.seq m)) * Q.inv (Q.abs (a.seq n)) ≤ Q.inv c * Q.inv c :=
        Q.le_trans (Q.mul_le_mul_of_nonneg_right him (Q.inv_pos (Q.lt_of_lt_of_le hc (hN0 n hn0))).1)
                   (Q.mul_le_mul_of_nonneg_left hin (Q.inv_pos hc).1)
      have h1 := Q.mul_le_mul_of_nonneg_left hprod_le (Q.abs_nonneg (a.seq n - a.seq m))
      have h2 := Q.mul_lt_mul_of_pos_right (hN1 n m hn1 hm1) (Q.mul_pos (Q.inv_pos hc) (Q.inv_pos hc))
      have hcc_cancel : (eps * (c * c)) * (Q.inv c * Q.inv c) = eps := by
        rw [Q.mul_assoc, Q.mul_assoc c c, ← Q.mul_assoc c (Q.inv c),
            Q.mul_inv_cancel (Ne.symm hc.2), Q.one_mul,
            Q.mul_inv_cancel (Ne.symm hc.2), Q.mul_one]
      rw [hcc_cancel] at h2
      exact Q.lt_of_le_of_lt h1 h2⟩

theorem mul_inv_cancel {a : PreR} (h : ¬ equiv a (ofQ 0)) : equiv (mul a (inv a)) (ofQ 1) := by
  unfold inv
  split
  · rename_i h0; exact absurd h0 h
  · intro eps heps
    let hex := not_equiv_zero_away h
    let c := Classical.choose hex
    let hc := (Classical.choose_spec hex).1
    let N0 := Classical.choose (Classical.choose_spec hex).2
    let hN0 := Classical.choose_spec (Classical.choose_spec hex).2
    refine ⟨N0, fun n hn => ?_⟩
    dsimp [mul, ofQ]
    split
    · have han_nz : a.seq n ≠ 0 := by
        intro hz
        have hc0 := hN0 n hn
        rw [hz] at hc0
        have ha0 : Q.abs (0 : Q) = 0 := by unfold Q.abs; simp [Q.le_refl]
        rw [ha0] at hc0
        exact Q.not_le_of_lt hc hc0
      rw [Q.mul_inv_cancel han_nz, Q.sub_eq_add_neg, Q.add_neg_cancel]
      have ha0 : Q.abs (0 : Q) = 0 := by unfold Q.abs; simp [Q.le_refl]
      rw [ha0]; exact heps
    · rename_i hnot; exact absurd hn hnot

theorem inv_respects {a b : PreR} (hab : equiv a b) : equiv (inv a) (inv b) := by
  by_cases ha : equiv a (ofQ 0)
  · have hb : equiv b (ofQ 0) := equiv_trans (equiv_symm hab) ha
    unfold inv; simp only [ha, hb, ↓reduceDIte]; exact equiv_refl _
  · have hb : ¬ equiv b (ofQ 0) := fun hb0 => ha (equiv_trans hab hb0)
    have h1 : equiv (mul (inv a) (mul a (inv b))) (mul (inv a) (ofQ 1)) := by
      have hmb : equiv (mul a (inv b)) (ofQ 1) :=
        equiv_trans (mul_respects hab (equiv_refl (inv b))) (mul_inv_cancel hb)
      exact mul_respects (equiv_refl (inv a)) hmb
    have h2 : equiv (mul (inv a) (mul a (inv b))) (inv b) := by
      have hassoc : equiv (mul (inv a) (mul a (inv b))) (mul (mul a (inv a)) (inv b)) :=
        fun eps heps => ⟨0, fun n _ => by
          dsimp [mul]
          rw [← Q.mul_assoc, Q.mul_comm ((inv a).seq n) (a.seq n)]
          rw [Q.sub_eq_add_neg, Q.add_neg_cancel]
          have ha0 : Q.abs (0 : Q) = 0 := by unfold Q.abs; simp [Q.le_refl]
          rw [ha0]; exact heps⟩
      have hmul1 : equiv (mul (mul a (inv a)) (inv b)) (mul (ofQ 1) (inv b)) :=
        mul_respects (mul_inv_cancel ha) (equiv_refl (inv b))
      have hone : equiv (mul (ofQ 1) (inv b)) (inv b) :=
        fun eps heps => ⟨0, fun n _ => by
          dsimp [mul, ofQ]; rw [Q.one_mul, Q.sub_eq_add_neg, Q.add_neg_cancel]
          have ha0 : Q.abs (0 : Q) = 0 := by unfold Q.abs; simp [Q.le_refl]
          rw [ha0]; exact heps⟩
      exact equiv_trans hassoc (equiv_trans hmul1 hone)
    have h3 : equiv (mul (inv a) (ofQ 1)) (inv a) :=
      fun eps heps => ⟨0, fun n _ => by
        dsimp [mul, ofQ]; rw [Q.mul_one, Q.sub_eq_add_neg, Q.add_neg_cancel]
        have ha0 : Q.abs (0 : Q) = 0 := by unfold Q.abs; simp [Q.le_refl]
        rw [ha0]; exact heps⟩
    exact equiv_trans (equiv_symm h3) (equiv_trans (equiv_symm h1) h2)

end PreR

/-- The complete ordered field of real numbers `R`. -/
def R : Type := Quotient PreR.setoid

namespace R

abbrev mk (a : PreR) : R := Quotient.mk PreR.setoid a
def ofQ (q : Q) : R := mk (PreR.ofQ q)
def ofNat (n : Nat) : R := ofQ (Q.ofNat n)
def ofInt (z : Int) : R := ofQ (Q.ofInt z)
def zero : R := ofNat 0
def one : R := ofNat 1

instance : Zero R := ⟨zero⟩
instance : One R := ⟨one⟩
instance (n : Nat) : OfNat R n := ⟨ofNat n⟩

def neg : R → R :=
  Quotient.lift (fun a => mk (PreR.neg a)) (fun _ _ h => Quotient.sound (PreR.neg_respects h))

def add : R → R → R :=
  Quotient.lift₂ (fun a b => mk (PreR.add a b))
    (fun _ _ _ _ ha hb => Quotient.sound (PreR.add_respects ha hb))

def mul : R → R → R :=
  Quotient.lift₂ (fun a b => mk (PreR.mul a b))
    (fun _ _ _ _ ha hb => Quotient.sound (PreR.mul_respects ha hb))

noncomputable def inv : R → R :=
  Quotient.lift (fun a => mk (PreR.inv a)) (fun _ _ h => Quotient.sound (PreR.inv_respects h))

def sub (x y : R) : R := add x (neg y)
noncomputable def div (x y : R) : R := mul x (inv y)

instance : Neg R := ⟨neg⟩
instance : Add R := ⟨add⟩
instance : Sub R := ⟨sub⟩
instance : Mul R := ⟨mul⟩
noncomputable instance : Div R := ⟨div⟩

def le : R → R → Prop :=
  Quotient.lift₂ PreR.le (fun _ _ _ _ ha hb => propext (PreR.le_respects ha hb))

def lt (x y : R) : Prop := le x y ∧ x ≠ y

instance : LE R := ⟨le⟩
instance : LT R := ⟨lt⟩

noncomputable def abs (x : R) : R := by
  classical exact if (0 : R) ≤ x then x else -x

theorem mk_eq_of_pointwise {a b : PreR} (h : ∀ n, a.seq n = b.seq n) : mk a = mk b :=
  Quotient.sound fun eps heps => ⟨0, fun n _ => by
    rw [h n, Q.sub_eq_add_neg, Q.add_neg_cancel]
    have ha0 : Q.abs (0 : Q) = 0 := by unfold Q.abs; simp [Q.le_refl]
    rw [ha0]; exact heps⟩

theorem add_comm (x y : R) : x + y = y + x :=
  Quotient.inductionOn₂ x y fun a b => mk_eq_of_pointwise fun n => Q.add_comm (a.seq n) (b.seq n)

theorem add_assoc (x y z : R) : (x + y) + z = x + (y + z) :=
  Quotient.inductionOn₃ x y z fun a b c => mk_eq_of_pointwise fun n => Q.add_assoc (a.seq n) (b.seq n) (c.seq n)

theorem zero_add (x : R) : 0 + x = x :=
  Quotient.inductionOn x fun a => mk_eq_of_pointwise fun n => Q.zero_add (a.seq n)

theorem add_zero (x : R) : x + 0 = x := by rw [add_comm, zero_add]

theorem add_neg_cancel (x : R) : x + (-x) = 0 :=
  Quotient.inductionOn x fun a => mk_eq_of_pointwise fun n => Q.add_neg_cancel (a.seq n)

theorem mul_comm (x y : R) : x * y = y * x :=
  Quotient.inductionOn₂ x y fun a b => mk_eq_of_pointwise fun n => Q.mul_comm (a.seq n) (b.seq n)

theorem mul_assoc (x y z : R) : (x * y) * z = x * (y * z) :=
  Quotient.inductionOn₃ x y z fun a b c => mk_eq_of_pointwise fun n => Q.mul_assoc (a.seq n) (b.seq n) (c.seq n)

theorem one_mul (x : R) : 1 * x = x :=
  Quotient.inductionOn x fun a => mk_eq_of_pointwise fun n => Q.one_mul (a.seq n)

theorem mul_one (x : R) : x * 1 = x := by rw [mul_comm, one_mul]

theorem left_distrib (x y z : R) : x * (y + z) = x * y + x * z :=
  Quotient.inductionOn₃ x y z fun a b c => mk_eq_of_pointwise fun n => Q.left_distrib (a.seq n) (b.seq n) (c.seq n)

theorem right_distrib (x y z : R) : (x + y) * z = x * z + y * z := by
  rw [mul_comm, left_distrib, mul_comm z x, mul_comm z y]

theorem mul_inv_cancel {x : R} (hx : x ≠ 0) : x * inv x = 1 := by
  induction x using Quotient.inductionOn with
  | h a =>
    have ha : ¬ PreR.equiv a (PreR.ofQ 0) := fun h0 => hx (Quotient.sound h0)
    exact Quotient.sound (PreR.mul_inv_cancel ha)

theorem zero_mul (x : R) : 0 * x = 0 := by
  have h : 0 * x + 0 * x = 0 * x := by rw [← right_distrib, zero_add]
  have h2 := congrArg (· + -(0 * x)) h
  rw [add_assoc, add_neg_cancel, add_zero] at h2
  exact h2

theorem mul_zero (x : R) : x * 0 = 0 := by rw [mul_comm, zero_mul]

theorem neg_mul (x y : R) : (-x) * y = -(x * y) := by
  have h : x * y + (-x) * y = 0 := by rw [← right_distrib, add_neg_cancel, zero_mul]
  have h2 := congrArg (-(x * y) + ·) h
  rw [← add_assoc, add_comm (-(x * y)), add_neg_cancel, zero_add, add_zero] at h2
  exact h2

theorem mul_neg (x y : R) : x * (-y) = -(x * y) := by rw [mul_comm, neg_mul, mul_comm]

theorem neg_neg (x : R) : -(-x) = x := by
  have h := add_neg_cancel (-x)
  have h2 := congrArg (x + ·) h
  rw [← add_assoc, add_neg_cancel, zero_add, add_zero] at h2
  exact h2

theorem neg_add (x y : R) : -(x + y) = -x + -y := by
  have h : (x + y) + (-x + -y) = 0 := by
    rw [add_assoc, ← add_assoc y (-x), add_comm y (-x), add_assoc (-x) y,
        add_neg_cancel, add_zero, add_neg_cancel]
  have h2 := congrArg (-(x + y) + ·) h
  rw [← add_assoc, add_comm (-(x + y)), add_neg_cancel, zero_add, add_zero] at h2
  exact h2.symm

theorem neg_zero : -(0 : R) = 0 := by
  have h := add_neg_cancel (0 : R); rw [zero_add] at h; exact h

theorem sub_eq_add_neg (x y : R) : x - y = x + (-y) := rfl
theorem div_eq_mul_inv (x y : R) : x / y = x * inv y := rfl

theorem le_refl (x : R) : x ≤ x :=
  Quotient.inductionOn x fun a eps heps => ⟨0, fun n _ => by
    have := Q.add_le_add_left heps.1 (a.seq n); rw [Q.add_zero] at this; exact this⟩

theorem le_trans {x y z : R} (h1 : x ≤ y) (h2 : y ≤ z) : x ≤ z := by
  induction x, y, z using Quotient.inductionOn₃ with
  | h a b c =>
    intro eps heps
    have he2 := PreR.half_pos heps
    obtain ⟨N1, hN1⟩ := h1 _ he2
    obtain ⟨N2, hN2⟩ := h2 _ he2
    refine ⟨max N1 N2, fun n hn => ?_⟩
    have ha := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
    have hb := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
    calc a.seq n
        ≤ b.seq n + eps * Q.inv (Q.ofNat 2) := ha
      _ ≤ (c.seq n + eps * Q.inv (Q.ofNat 2)) + eps * Q.inv (Q.ofNat 2) := Q.add_le_add_right hb _
      _ = c.seq n + (eps * Q.inv (Q.ofNat 2) + eps * Q.inv (Q.ofNat 2)) := Q.add_assoc _ _ _
      _ = c.seq n + eps := by rw [PreR.half_add_half]

theorem le_antisymm {x y : R} (h1 : x ≤ y) (h2 : y ≤ x) : x = y := by
  induction x, y using Quotient.inductionOn₂ with
  | h a b =>
    apply Quotient.sound
    intro eps heps
    have he2 := PreR.half_pos heps
    obtain ⟨N1, hN1⟩ := h1 _ he2
    obtain ⟨N2, hN2⟩ := h2 _ he2
    refine ⟨max N1 N2, fun n hn => ?_⟩
    have hab := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
    have hba := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
    have hle : Q.abs (a.seq n - b.seq n) ≤ eps * Q.inv (Q.ofNat 2) := by
      apply Q.abs_le.mpr
      constructor
      · have := Q.add_le_add_right hba (-b.seq n + -(eps * Q.inv (Q.ofNat 2)))
        have hL : b.seq n + (-b.seq n + -(eps * Q.inv (Q.ofNat 2))) = -(eps * Q.inv (Q.ofNat 2)) := by
          rw [← Q.add_assoc, Q.add_neg_cancel, Q.zero_add]
        have hR : (a.seq n + eps * Q.inv (Q.ofNat 2)) + (-b.seq n + -(eps * Q.inv (Q.ofNat 2))) =
                  a.seq n - b.seq n := by
          rw [Q.sub_eq_add_neg, Q.add_assoc, Q.add_comm (-b.seq n), ← Q.add_assoc (eps * Q.inv (Q.ofNat 2)),
              Q.add_neg_cancel, Q.zero_add]
        rw [hL, hR] at this; exact this
      · have := Q.add_le_add_right hab (-b.seq n)
        rw [Q.add_comm (b.seq n), Q.add_assoc, Q.add_neg_cancel, Q.add_zero] at this
        exact this
    have hlt : eps * Q.inv (Q.ofNat 2) < eps := by
      conv => rhs; rw [← PreR.half_add_half eps]
      have := Q.add_lt_add_left he2 (eps * Q.inv (Q.ofNat 2))
      rw [Q.add_zero] at this; exact this
    exact Q.lt_of_le_of_lt hle hlt

theorem le_total (x y : R) : x ≤ y ∨ y ≤ x := by
  induction x, y using Quotient.inductionOn₂ with
  | h a b =>
    by_cases h : PreR.le a b
    · exact Or.inl h
    · right
      -- If ¬ (a ≤ b), then there is eps0 > 0 such that infinitely often b n + eps0 < a n
      have hinf : ∃ eps0 : Q, 0 < eps0 ∧ ∀ N : Nat, ∃ n : Nat, N ≤ n ∧ b.seq n + eps0 < a.seq n := by
        apply Classical.byContradiction
        intro hcon
        apply h
        intro eps heps
        apply Classical.byContradiction
        intro hno
        apply hcon
        refine ⟨eps, heps, fun N => ?_⟩
        apply Classical.byContradiction
        intro hall
        apply hno
        refine ⟨N, fun n hn => ?_⟩
        apply Classical.byContradiction
        intro hnot
        exact hall ⟨n, hn, Q.lt_of_not_le hnot⟩
      obtain ⟨eps0, heps0, hbig⟩ := hinf
      have he4 := PreR.half_pos (PreR.half_pos heps0)
      obtain ⟨Na, hNa⟩ := a.cauchy _ he4
      obtain ⟨Nb, hNb⟩ := b.cauchy _ he4
      obtain ⟨n0, hn0_ge, hn0_lt⟩ := hbig (max Na Nb)
      intro eps heps
      refine ⟨max Na Nb, fun n hn => ?_⟩
      have ha_diff := Q.abs_le.mp (hNa n0 n (Nat.le_trans (Nat.le_max_left _ _) hn0_ge)
                                             (Nat.le_trans (Nat.le_max_left _ _) hn)).1
      have hb_diff := Q.abs_le.mp (hNb n n0 (Nat.le_trans (Nat.le_max_right _ _) hn)
                                             (Nat.le_trans (Nat.le_max_right _ _) hn0_ge)).1
      have ha_le : a.seq n0 ≤ a.seq n + eps0 * Q.inv (Q.ofNat 2) * Q.inv (Q.ofNat 2) := by
        have := Q.add_le_add_right ha_diff.2 (a.seq n)
        rw [Q.sub_eq_add_neg, Q.add_assoc, Q.add_comm (-a.seq n) (a.seq n), Q.add_neg_cancel,
            Q.add_zero, Q.add_comm] at this
        exact this
      have hb_le : b.seq n ≤ b.seq n0 + eps0 * Q.inv (Q.ofNat 2) * Q.inv (Q.ofNat 2) := by
        have := Q.add_le_add_right hb_diff.2 (b.seq n0)
        rw [Q.sub_eq_add_neg, Q.add_assoc, Q.add_comm (-b.seq n0) (b.seq n0), Q.add_neg_cancel,
            Q.add_zero, Q.add_comm] at this
        exact this
      have hba : b.seq n ≤ a.seq n := by
        have hsum : b.seq n + eps0 ≤ a.seq n + eps0 * Q.inv (Q.ofNat 2) := by
          calc b.seq n + eps0
              ≤ (b.seq n0 + eps0 * Q.inv (Q.ofNat 2) * Q.inv (Q.ofNat 2)) + eps0 := Q.add_le_add_right hb_le eps0
            _ = (b.seq n0 + eps0) + eps0 * Q.inv (Q.ofNat 2) * Q.inv (Q.ofNat 2) := by
                rw [Q.add_assoc, Q.add_comm _ eps0, ← Q.add_assoc]
            _ ≤ a.seq n0 + eps0 * Q.inv (Q.ofNat 2) * Q.inv (Q.ofNat 2) := Q.add_le_add_right hn0_lt.1 _
            _ ≤ (a.seq n + eps0 * Q.inv (Q.ofNat 2) * Q.inv (Q.ofNat 2)) + eps0 * Q.inv (Q.ofNat 2) * Q.inv (Q.ofNat 2) :=
                Q.add_le_add_right ha_le _
            _ = a.seq n + eps0 * Q.inv (Q.ofNat 2) := by rw [Q.add_assoc, PreR.half_add_half]
        have hhalf_le : eps0 * Q.inv (Q.ofNat 2) ≤ eps0 := by
          conv => rhs; rw [← PreR.half_add_half eps0]
          have := Q.add_le_add_left (PreR.half_pos heps0).1 (eps0 * Q.inv (Q.ofNat 2))
          rw [Q.add_zero] at this; exact this
        have h1 := Q.le_trans hsum (Q.add_le_add_left hhalf_le (a.seq n))
        have h2 := Q.add_le_add_right h1 (-eps0)
        rw [Q.add_assoc, Q.add_assoc, Q.add_neg_cancel, Q.add_zero, Q.add_zero] at h2
        exact h2
      exact Q.le_trans hba (by
        have := Q.add_le_add_left heps.1 (a.seq n); rw [Q.add_zero] at this; exact this)

theorem add_le_add_left {x y : R} (h : x ≤ y) (z : R) : z + x ≤ z + y := by
  induction x, y, z using Quotient.inductionOn₃ with
  | h a b c =>
    intro eps heps
    obtain ⟨N, hN⟩ := h eps heps
    refine ⟨N, fun n hn => ?_⟩
    dsimp [PreR.add]
    rw [Q.add_assoc]
    exact Q.add_le_add_left (hN n hn) (c.seq n)

theorem mul_nonneg {x y : R} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ x * y := by
  induction x, y using Quotient.inductionOn₂ with
  | h a b =>
    obtain ⟨Ba, hBa_pos, hBa⟩ := PreR.cauchy_bounded a
    obtain ⟨Bb, hBb_pos, hBb⟩ := PreR.cauchy_bounded b
    intro eps heps
    have he3 : 0 < eps * Q.inv (Q.ofNat 3) := Q.mul_pos heps (Q.inv_pos (Q.ofNat_pos 2))
    -- Pick delta > 0 such that delta * Bb ≤ eps/3, delta * Ba ≤ eps/3, delta * delta ≤ eps/3
    have hd1 : 0 < (eps * Q.inv (Q.ofNat 3)) * Q.inv (Bb + Ba + 1) :=
      Q.mul_pos he3 (Q.inv_pos (Q.lt_of_lt_of_le (Q.ofNat_pos 0) (by
        have h0 := Q.add_le_add hBb_pos.1 hBa_pos.1; rw [Q.zero_add] at h0
        have := Q.add_le_add_right h0 1; rw [Q.zero_add] at this; exact this)))
    let d := if hd1_le : (eps * Q.inv (Q.ofNat 3)) * Q.inv (Bb + Ba + 1) ≤ 1 then
               (eps * Q.inv (Q.ofNat 3)) * Q.inv (Bb + Ba + 1)
             else 1
    have hd_pos : 0 < d := by
      dsimp only [d]; split
      · exact hd1
      · exact Q.ofNat_pos 0
    have hd_le1 : d ≤ 1 := by
      dsimp only [d]; split
      · assumption
      · exact Q.le_refl 1
    have hd_le_frac : d ≤ (eps * Q.inv (Q.ofNat 3)) * Q.inv (Bb + Ba + 1) := by
      dsimp only [d]; split
      · exact Q.le_refl _
      · rename_i hnot; exact (Q.lt_of_not_le hnot).1
    obtain ⟨Na, hNa⟩ := hx d hd_pos
    obtain ⟨Nb, hNb⟩ := hy d hd_pos
    refine ⟨max Na Nb, fun n hn => ?_⟩
    have ha := hNa n (Nat.le_trans (Nat.le_max_left _ _) hn)
    have hb := hNb n (Nat.le_trans (Nat.le_max_right _ _) hn)
    dsimp [PreR.ofQ, PreR.mul] at ha hb ⊢
    -- 0 ≤ (a_n + d) * (b_n + d) = a_n*b_n + d*b_n + d*a_n + d*d
    have hprod : 0 ≤ (a.seq n + d) * (b.seq n + d) := Q.mul_nonneg ha hb
    have hexpand : (a.seq n + d) * (b.seq n + d) =
                   a.seq n * b.seq n + (d * b.seq n + d * a.seq n + d * d) := by
      rw [Q.right_distrib, Q.left_distrib, Q.left_distrib, Q.mul_comm (a.seq n) d,
          Q.add_assoc (a.seq n * b.seq n), ← Q.add_assoc (d * a.seq n),
          Q.add_comm (d * a.seq n) (d * b.seq n)]
    rw [hexpand] at hprod
    have hden_pos : 0 < Bb + Ba + 1 := Q.lt_of_lt_of_le (Q.ofNat_pos 0) (by
      have h0 := Q.add_le_add hBb_pos.1 hBa_pos.1; rw [Q.zero_add] at h0
      have := Q.add_le_add_right h0 1; rw [Q.zero_add] at this; exact this)
    have hrem : d * b.seq n + d * a.seq n + d * d ≤ eps := by
      have h1 : d * b.seq n ≤ d * Bb :=
        Q.mul_le_mul_of_nonneg_left (Q.le_trans (Q.le_abs_self _) (hBb n)) hd_pos.1
      have h2 : d * a.seq n ≤ d * Ba :=
        Q.mul_le_mul_of_nonneg_left (Q.le_trans (Q.le_abs_self _) (hBa n)) hd_pos.1
      have h3 : d * d ≤ d * 1 := Q.mul_le_mul_of_nonneg_left hd_le1 hd_pos.1
      have hsum : d * b.seq n + d * a.seq n + d * d ≤ d * (Bb + Ba + 1) := by
        rw [Q.left_distrib, Q.left_distrib]
        exact Q.add_le_add (Q.add_le_add h1 h2) h3
      have hmul : d * (Bb + Ba + 1) ≤ eps * Q.inv (Q.ofNat 3) := by
        have := Q.mul_le_mul_of_nonneg_right hd_le_frac hden_pos.1
        rw [Q.mul_assoc, Q.mul_comm (Q.inv (Bb + Ba + 1)),
            Q.mul_inv_cancel (Ne.symm hden_pos.2), Q.mul_one] at this
        exact this
      have he3_le : eps * Q.inv (Q.ofNat 3) ≤ eps := by
        have h3q : Q.ofNat 3 = 1 + 1 + 1 := by
          change Q.ofNat 3 = Q.ofNat 1 + Q.ofNat 1 + Q.ofNat 1
          rw [← Q.ofNat_add, ← Q.ofNat_add]
        have h3sum : eps * Q.inv (Q.ofNat 3) + (eps * Q.inv (Q.ofNat 3) + eps * Q.inv (Q.ofNat 3)) = eps := by
          rw [← Q.add_assoc, ← Q.left_distrib, ← Q.left_distrib]
          have hi3 : Q.inv (Q.ofNat 3) + Q.inv (Q.ofNat 3) + Q.inv (Q.ofNat 3) =
                     Q.ofNat 3 * Q.inv (Q.ofNat 3) := by
            rw [h3q, Q.right_distrib, Q.right_distrib, Q.one_mul]
          rw [hi3, Q.mul_inv_cancel (Ne.symm (Q.ofNat_pos 2).2), Q.mul_one]
        conv => rhs; rw [← h3sum]
        have := Q.add_le_add_left (Q.add_le_add he3.1 he3.1) (eps * Q.inv (Q.ofNat 3))
        rw [Q.zero_add, Q.add_zero] at this; exact this
      exact Q.le_trans hsum (Q.le_trans hmul he3_le)
    exact Q.le_trans hprod (Q.add_le_add_left hrem (a.seq n * b.seq n))

-- Standard ordered-field consequences on R
theorem le_of_lt {x y : R} (h : x < y) : x ≤ y := h.1
theorem not_le_of_lt {x y : R} (h : x < y) : ¬ (y ≤ x) := fun hyx => h.2 (le_antisymm h.1 hyx)

theorem lt_of_not_le {x y : R} (h : ¬ (y ≤ x)) : x < y := by
  rcases le_total x y with hxy | hyx
  · exact ⟨hxy, fun heq => h (heq ▸ le_refl x)⟩
  · exact absurd hyx h

theorem lt_trans {x y z : R} (h1 : x < y) (h2 : y < z) : x < z :=
  ⟨le_trans h1.1 h2.1, fun heq => h1.2 (le_antisymm h1.1 (heq ▸ h2.1))⟩

theorem lt_of_le_of_lt {x y z : R} (h1 : x ≤ y) (h2 : y < z) : x < z :=
  ⟨le_trans h1 h2.1, fun heq => h2.2 (le_antisymm h2.1 (heq ▸ h1))⟩

theorem lt_of_lt_of_le {x y z : R} (h1 : x < y) (h2 : y ≤ z) : x < z :=
  ⟨le_trans h1.1 h2, fun heq => h1.2 (le_antisymm h1.1 (heq ▸ h2))⟩

instance : Trans (· ≤ · : R → R → Prop) (· ≤ · : R → R → Prop) (· ≤ · : R → R → Prop) where
  trans := le_trans
instance : Trans (· < · : R → R → Prop) (· < · : R → R → Prop) (· < · : R → R → Prop) where
  trans := lt_trans
instance : Trans (· ≤ · : R → R → Prop) (· < · : R → R → Prop) (· < · : R → R → Prop) where
  trans := lt_of_le_of_lt
instance : Trans (· < · : R → R → Prop) (· ≤ · : R → R → Prop) (· < · : R → R → Prop) where
  trans := lt_of_lt_of_le

theorem add_le_add_right {x y : R} (h : x ≤ y) (z : R) : x + z ≤ y + z := by
  rw [add_comm x z, add_comm y z]; exact add_le_add_left h z

theorem add_le_add {a b c d : R} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  le_trans (add_le_add_right h1 c) (add_le_add_left h2 b)

theorem neg_le_neg {x y : R} (h : x ≤ y) : -y ≤ -x := by
  have h1 := add_le_add_left h (-x + -y)
  have hL : (-x + -y) + x = -y := by
    rw [add_comm (-x), add_assoc, add_comm (-x) x, add_neg_cancel, add_zero]
  have hR : (-x + -y) + y = -x := by
    rw [add_assoc, add_comm (-y) y, add_neg_cancel, add_zero]
  rw [hL, hR] at h1; exact h1

theorem sub_nonneg {x y : R} : (0 : R) ≤ x - y ↔ y ≤ x := by
  constructor
  · intro h
    have h1 := add_le_add_right h y
    rw [zero_add, sub_eq_add_neg, add_assoc, add_comm (-y) y, add_neg_cancel, add_zero] at h1
    exact h1
  · intro h
    have h1 := add_le_add_right h (-y)
    rw [add_neg_cancel] at h1; exact h1

theorem sub_pos {x y : R} : (0 : R) < x - y ↔ y < x := by
  constructor
  · intro h
    refine ⟨sub_nonneg.mp h.1, fun heq => h.2 ?_⟩
    rw [heq, sub_eq_add_neg, add_neg_cancel]
  · intro h
    refine ⟨sub_nonneg.mpr h.1, fun heq => h.2 ?_⟩
    have h1 := congrArg (· + y) heq.symm
    rw [sub_eq_add_neg, add_assoc, add_comm (-y) y, add_neg_cancel, add_zero, zero_add] at h1
    exact h1.symm

theorem mul_le_mul_of_nonneg_left {a b c : R} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  have hba : 0 ≤ b - a := sub_nonneg.mpr h
  have hm : 0 ≤ c * (b - a) := mul_nonneg hc hba
  have heq : c * (b - a) = c * b - c * a := by rw [sub_eq_add_neg, left_distrib, mul_neg]; rfl
  rw [heq] at hm; exact sub_nonneg.mp hm

theorem mul_le_mul_of_nonneg_right {a b c : R} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  rw [mul_comm a c, mul_comm b c]; exact mul_le_mul_of_nonneg_left h hc

theorem add_lt_add_left {x y : R} (h : x < y) (z : R) : z + x < z + y := by
  refine ⟨add_le_add_left h.1 z, fun heq => h.2 ?_⟩
  have h2 := congrArg (-z + ·) heq
  rw [← add_assoc, ← add_assoc, add_comm (-z) z, add_neg_cancel, zero_add, zero_add] at h2
  exact h2

theorem add_lt_add_right {x y : R} (h : x < y) (z : R) : x + z < y + z := by
  rw [add_comm x z, add_comm y z]; exact add_lt_add_left h z

theorem add_lt_add {a b c d : R} (h1 : a < b) (h2 : c < d) : a + c < b + d :=
  lt_trans (add_lt_add_right h1 c) (add_lt_add_left h2 b)

theorem ofQ_add (p q : Q) : ofQ (p + q) = ofQ p + ofQ q := mk_eq_of_pointwise fun _ => rfl
theorem ofQ_mul (p q : Q) : ofQ (p * q) = ofQ p * ofQ q := mk_eq_of_pointwise fun _ => rfl
theorem ofQ_neg (p : Q) : ofQ (-p) = -ofQ p := mk_eq_of_pointwise fun _ => rfl

theorem ofQ_le {p q : Q} : ofQ p ≤ ofQ q ↔ p ≤ q := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hnot
    have hlt : q < p := Q.lt_of_not_le hnot
    have hdiff : 0 < p - q := by
      refine ⟨Q.sub_nonneg.mpr hlt.1, fun heq => hlt.2 ?_⟩
      have h1 := congrArg (· + q) heq.symm
      rw [Q.sub_eq_add_neg, Q.add_assoc, Q.add_comm (-q) q, Q.add_neg_cancel, Q.add_zero, Q.zero_add] at h1
      exact h1.symm
    obtain ⟨N, hN⟩ := h ((p - q) * Q.inv (Q.ofNat 2)) (PreR.half_pos hdiff)
    have hle := hN N (Nat.le_refl N)
    dsimp [PreR.ofQ] at hle
    have h1 : p - q ≤ (p - q) * Q.inv (Q.ofNat 2) := by
      have := Q.add_le_add_right hle (-q)
      rw [Q.add_comm q, Q.add_assoc, Q.add_neg_cancel, Q.add_zero] at this
      exact this
    have h2 : (p - q) * Q.inv (Q.ofNat 2) < p - q := by
      conv => rhs; rw [← PreR.half_add_half (p - q)]
      have := Q.add_lt_add_left (PreR.half_pos hdiff) ((p - q) * Q.inv (Q.ofNat 2))
      rw [Q.add_zero] at this; exact this
    exact Q.not_le_of_lt h2 h1
  · intro h eps heps
    refine ⟨0, fun _ _ => Q.le_trans h ?_⟩
    have := Q.add_le_add_left heps.1 q; rw [Q.add_zero] at this; exact this

theorem ofQ_lt {p q : Q} : ofQ p < ofQ q ↔ p < q := by
  constructor
  · intro h
    refine ⟨ofQ_le.mp h.1, fun heq => h.2 (by rw [heq])⟩
  · intro h
    refine ⟨ofQ_le.mpr h.1, fun heq => h.2 (Q.le_antisymm h.1 (ofQ_le.mp (heq ▸ le_refl _)))⟩

theorem ofNat_add (m n : Nat) : ofNat (m + n) = ofNat m + ofNat n := by
  unfold ofNat; rw [Q.ofNat_add, ofQ_add]

theorem ofNat_mul (m n : Nat) : ofNat (m * n) = ofNat m * ofNat n := by
  unfold ofNat; rw [Q.ofNat_mul, ofQ_mul]

theorem ofNat_le {m n : Nat} : ofNat m ≤ ofNat n ↔ m ≤ n := by
  unfold ofNat; rw [ofQ_le, Q.ofNat_le_ofNat]

theorem ofNat_pos (n : Nat) : (0 : R) < ofNat (n + 1) :=
  ofQ_lt.mpr (Q.ofNat_pos n)

theorem zero_lt_one : (0 : R) < 1 := ofNat_pos 0

theorem mul_pos {x y : R} (hx : 0 < x) (hy : 0 < y) : 0 < x * y := by
  refine ⟨mul_nonneg hx.1 hy.1, fun heq => ?_⟩
  have h1 : x * inv x = 1 := mul_inv_cancel (Ne.symm hx.2)
  have h2 : y = 0 := by
    have := congrArg (inv x * ·) heq.symm
    rw [← mul_assoc, mul_comm (inv x) x, h1, one_mul, mul_zero] at this
    exact this
  exact hy.2 h2.symm

theorem inv_pos {x : R} (hx : 0 < x) : 0 < inv x := by
  apply lt_of_not_le
  intro hle
  have hneg : 0 ≤ -inv x := by
    have := neg_le_neg hle; rw [neg_zero] at this; exact this
  have h1 : 0 ≤ x * (-inv x) := mul_nonneg hx.1 hneg
  rw [mul_neg, mul_inv_cancel (Ne.symm hx.2)] at h1
  have h2 : (1 : R) ≤ 0 := by
    have := neg_le_neg h1; rw [neg_neg, neg_zero] at this; exact this
  exact not_le_of_lt zero_lt_one h2

theorem mul_lt_mul_of_pos_left {a b c : R} (h : a < b) (hc : 0 < c) : c * a < c * b := by
  refine ⟨mul_le_mul_of_nonneg_left h.1 hc.1, fun heq => h.2 ?_⟩
  have h1 := congrArg (inv c * ·) heq
  rw [← mul_assoc, ← mul_assoc, mul_comm (inv c) c, mul_inv_cancel (Ne.symm hc.2),
      one_mul, one_mul] at h1
  exact h1

theorem mul_lt_mul_of_pos_right {a b c : R} (h : a < b) (hc : 0 < c) : a * c < b * c := by
  rw [mul_comm a c, mul_comm b c]; exact mul_lt_mul_of_pos_left h hc

theorem inv_le_inv {a b : R} (ha : 0 < a) (hab : a ≤ b) : inv b ≤ inv a := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have h1 : a * inv b ≤ b * inv b := mul_le_mul_of_nonneg_right hab (inv_pos hb).1
  rw [mul_inv_cancel (Ne.symm hb.2)] at h1
  have h2 : inv a * (a * inv b) ≤ inv a * 1 := mul_le_mul_of_nonneg_left h1 (inv_pos ha).1
  rw [← mul_assoc, mul_comm (inv a) a, mul_inv_cancel (Ne.symm ha.2), one_mul, mul_one] at h2
  exact h2

theorem div_le_div_of_nonneg_right {a b c : R} (h : a ≤ b) (hc : 0 ≤ c) : a / c ≤ b / c := by
  by_cases hc0 : c = 0
  · subst hc0
    have hinv0 : inv (0 : R) = 0 := Quotient.sound <| by
      unfold PreR.inv
      split
      · exact PreR.equiv_refl _
      · rename_i hne; exact absurd (PreR.equiv_refl _) hne
    rw [div_eq_mul_inv, div_eq_mul_inv, hinv0, mul_zero, mul_zero]; exact le_refl 0
  · have hcpos : 0 < c := ⟨hc, Ne.symm hc0⟩
    exact mul_le_mul_of_nonneg_right h (inv_pos hcpos).1

theorem abs_nonneg (x : R) : 0 ≤ abs x := by
  unfold abs; split
  · assumption
  · rename_i h; have := neg_le_neg (lt_of_not_le h).1; rw [neg_zero] at this; exact this

theorem le_abs_self (x : R) : x ≤ abs x := by
  unfold abs; split
  · exact le_refl x
  · rename_i h
    have hlt := lt_of_not_le h
    have hneg : 0 ≤ -x := by have := neg_le_neg hlt.1; rw [neg_zero] at this; exact this
    exact le_trans hlt.1 hneg

theorem neg_le_abs (x : R) : -x ≤ abs x := by
  unfold abs; split
  · rename_i h
    have hneg : -x ≤ 0 := by have := neg_le_neg h; rw [neg_zero] at this; exact this
    exact le_trans hneg h
  · exact le_refl (-x)

theorem abs_le {x y : R} : abs x ≤ y ↔ (-y ≤ x ∧ x ≤ y) := by
  constructor
  · intro h
    refine ⟨?_, le_trans (le_abs_self x) h⟩
    have := neg_le_neg (le_trans (neg_le_abs x) h); rw [neg_neg] at this; exact this
  · rintro ⟨h1, h2⟩
    unfold abs; split
    · exact h2
    · have := neg_le_neg h1; rw [neg_neg] at this; exact this

theorem abs_add (x y : R) : abs (x + y) ≤ abs x + abs y := by
  apply abs_le.mpr
  constructor
  · rw [neg_add]
    have hx := neg_le_neg (neg_le_abs x); rw [neg_neg] at hx
    have hy := neg_le_neg (neg_le_abs y); rw [neg_neg] at hy
    exact add_le_add hx hy
  · exact add_le_add (le_abs_self x) (le_abs_self y)

theorem abs_of_nonneg {x : R} (hx : 0 ≤ x) : abs x = x := by
  unfold abs; split
  · rfl
  · rename_i h; exact absurd hx h

theorem abs_mul (x y : R) : abs (x * y) = abs x * abs y := by
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hx, abs_of_nonneg hy, abs_of_nonneg (mul_nonneg hx hy)]
  · have hy' : 0 ≤ -y := by have := neg_le_neg hy; rw [neg_zero] at this; exact this
    have haby : abs y = -y := by
      apply le_antisymm
      · exact abs_le.mpr ⟨by rw [neg_neg]; exact le_refl y, le_trans hy hy'⟩
      · exact neg_le_abs y
    have hxy : 0 ≤ -(x * y) := by rw [← mul_neg]; exact mul_nonneg hx hy'
    have habxy : abs (x * y) = -(x * y) := by
      apply le_antisymm
      · exact abs_le.mpr ⟨by rw [neg_neg]; exact le_refl _, le_trans (by
          have := neg_le_neg hxy; rw [neg_neg, neg_zero] at this; exact this) hxy⟩
      · exact neg_le_abs _
    rw [abs_of_nonneg hx, haby, habxy, mul_neg]
  · have hx' : 0 ≤ -x := by have := neg_le_neg hx; rw [neg_zero] at this; exact this
    have habx : abs x = -x := by
      apply le_antisymm
      · exact abs_le.mpr ⟨by rw [neg_neg]; exact le_refl x, le_trans hx hx'⟩
      · exact neg_le_abs x
    have hxy : 0 ≤ -(x * y) := by rw [← neg_mul]; exact mul_nonneg hx' hy
    have habxy : abs (x * y) = -(x * y) := by
      apply le_antisymm
      · exact abs_le.mpr ⟨by rw [neg_neg]; exact le_refl _, le_trans (by
          have := neg_le_neg hxy; rw [neg_neg, neg_zero] at this; exact this) hxy⟩
      · exact neg_le_abs _
    rw [habx, abs_of_nonneg hy, habxy, neg_mul]
  · have hx' : 0 ≤ -x := by have := neg_le_neg hx; rw [neg_zero] at this; exact this
    have hy' : 0 ≤ -y := by have := neg_le_neg hy; rw [neg_zero] at this; exact this
    have habx : abs x = -x := by
      apply le_antisymm
      · exact abs_le.mpr ⟨by rw [neg_neg]; exact le_refl x, le_trans hx hx'⟩
      · exact neg_le_abs x
    have haby : abs y = -y := by
      apply le_antisymm
      · exact abs_le.mpr ⟨by rw [neg_neg]; exact le_refl y, le_trans hy hy'⟩
      · exact neg_le_abs y
    have hxy : 0 ≤ x * y := by
      have := mul_nonneg hx' hy'; rw [neg_mul, mul_neg, neg_neg] at this; exact this
    rw [habx, haby, abs_of_nonneg hxy, neg_mul, mul_neg, neg_neg]

theorem sq_nonneg (x : R) : 0 ≤ x * x := by
  rcases le_total 0 x with hx | hx
  · exact mul_nonneg hx hx
  · have hx' : 0 ≤ -x := by have := neg_le_neg hx; rw [neg_zero] at this; exact this
    have := mul_nonneg hx' hx'; rw [neg_mul, mul_neg, neg_neg] at this; exact this

theorem archimedean (x : R) : ∃ n : Nat, x < ofNat n := by
  induction x using Quotient.inductionOn with
  | h a =>
    obtain ⟨B, _, hB⟩ := PreR.cauchy_bounded a
    obtain ⟨n, hn⟩ := Q.archimedean (B + 1)
    refine ⟨n, ?_⟩
    have hle : mk a ≤ ofQ (B + 1) := by
      intro eps heps
      refine ⟨0, fun k _ => ?_⟩
      dsimp [PreR.ofQ]
      have h1 : a.seq k ≤ B := Q.le_trans (Q.le_abs_self _) (hB k)
      have h2 : B ≤ B + 1 := by
        have := Q.add_le_add_left (Q.ofNat_pos 0).1 B; rw [Q.add_zero] at this; exact this
      have h3 : B + 1 ≤ (B + 1) + eps := by
        have := Q.add_le_add_left heps.1 (B + 1); rw [Q.add_zero] at this; exact this
      exact Q.le_trans h1 (Q.le_trans h2 h3)
    exact lt_of_le_of_lt hle (ofQ_lt.mpr hn)

theorem exists_inv_nat_lt {eps : R} (heps : 0 < eps) : ∃ k : Nat, inv (ofNat (k + 1)) < eps := by
  obtain ⟨n, hn⟩ := archimedean (inv eps)
  refine ⟨n, ?_⟩
  have h1 : inv eps < ofNat (n + 1) := lt_of_lt_of_le hn (ofNat_le.mpr (Nat.le_succ n))
  have h2 := mul_lt_mul_of_pos_right h1 heps
  rw [mul_comm (inv eps) eps, mul_inv_cancel (Ne.symm heps.2)] at h2
  have h3 := mul_lt_mul_of_pos_left h2 (inv_pos (ofNat_pos n))
  rw [mul_one, ← mul_assoc, mul_comm (inv (ofNat (n + 1))),
      mul_inv_cancel (Ne.symm (ofNat_pos n).2), one_mul] at h3
  exact h3

/-- Helper: every bounded-above nonempty predicate on `Int` has a maximum element. -/
theorem exists_max_int (P : Int → Prop) (hne : ∃ z, P z) (hub : ∃ U : Int, ∀ z, P z → z ≤ U) :
    ∃ m : Int, P m ∧ ∀ z, P z → z ≤ m := by
  obtain ⟨z0, hz0⟩ := hne
  obtain ⟨U, hU⟩ := hub
  -- Induct on the gap `k = (U - z0).natAbs`
  suffices ∀ k : Nat, ∀ a : Int, P a → (∀ z, P z → z ≤ a + k) → ∃ m : Int, P m ∧ ∀ z, P z → z ≤ m by
    have hle : z0 ≤ U := hU z0 hz0
    exact this (U - z0).natAbs z0 hz0 (fun z hz => by have := hU z hz; omega)
  intro k
  induction k with
  | zero =>
    intro a ha hbound
    exact ⟨a, ha, fun z hz => by have := hbound z hz; omega⟩
  | succ k ih =>
    intro a ha hbound
    by_cases htop : P (a + (k + 1 : Nat))
    · exact ⟨a + (k + 1 : Nat), htop, hbound⟩
    · exact ih a ha fun z hz => by
        have h1 := hbound z hz
        have hne : z ≠ a + (k + 1 : Nat) := fun heq => htop (heq ▸ hz)
        omega

/-- Dyadic rational `z / 2^k`. -/
def pow2 (k : Nat) : Nat := 2 ^ k

theorem pow2_pos (k : Nat) : 0 < pow2 k := by
  unfold pow2
  induction k with
  | zero => exact Nat.zero_lt_one
  | succ k ih => rw [Nat.pow_succ]; omega

theorem ofNat_pow2_pos (k : Nat) : (0 : Q) < Q.ofNat (pow2 k) := by
  have h := pow2_pos k
  have : pow2 k = (pow2 k - 1) + 1 := by omega
  rw [this]; exact Q.ofNat_pos _

def dyadic (z : Int) (k : Nat) : Q := Q.ofInt z * Q.inv (Q.ofNat (pow2 k))

theorem ofInt_add (a b : Int) : Q.ofInt (a + b) = Q.ofInt a + Q.ofInt b :=
  Quotient.sound <| by
    change PreQ.equiv (PreQ.ofInt (a + b)) (PreQ.add (PreQ.ofInt a) (PreQ.ofInt b))
    unfold PreQ.equiv; rw [PreQ.den_add, PreQ.num_add]; dsimp [PreQ.ofInt, PreQ.den]; omega

theorem ofInt_le {a b : Int} : Q.ofInt a ≤ Q.ofInt b ↔ a ≤ b := by
  change PreQ.le (PreQ.ofInt a) (PreQ.ofInt b) ↔ a ≤ b
  unfold PreQ.le; dsimp [PreQ.ofInt, PreQ.den]; omega

theorem ofInt_ofNat (n : Nat) : Q.ofInt (n : Int) = Q.ofNat n := rfl

theorem ofInt_mul (a b : Int) : Q.ofInt (a * b) = Q.ofInt a * Q.ofInt b :=
  Quotient.sound <| by
    change PreQ.equiv (PreQ.ofInt (a * b)) (PreQ.mul (PreQ.ofInt a) (PreQ.ofInt b))
    unfold PreQ.equiv; rw [PreQ.den_mul, PreQ.num_mul]; dsimp [PreQ.ofInt, PreQ.den]

theorem pow2_gt (k : Nat) : k < pow2 k := by
  unfold pow2
  induction k with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ]; omega

/-- Dedekind completeness: every nonempty bounded-above subset of `R` has a least upper bound. -/
theorem exists_sSup (P : R → Prop) (hne : ∃ x, P x) (hub : ∃ B, ∀ x, P x → x ≤ B) :
    ∃ s : R, (∀ x, P x → x ≤ s) ∧ (∀ M, (∀ x, P x → x ≤ M) → s ≤ M) := by
  obtain ⟨x0, hx0⟩ := hne
  obtain ⟨B, hB⟩ := hub
  -- For each k, define m_k = max { z : Int | ∃ x, P x ∧ ofQ (dyadic z k) ≤ x }
  have hm_ex : ∀ k : Nat, ∃ m : Int,
      (∃ x, P x ∧ ofQ (dyadic m k) ≤ x) ∧
      (∀ z : Int, (∃ x, P x ∧ ofQ (dyadic z k) ≤ x) → z ≤ m) := by
    intro k
    apply exists_max_int
    · obtain ⟨n0, hn0⟩ := archimedean (-x0)
      refine ⟨-(n0 * pow2 k : Int), x0, hx0, ?_⟩
      have h1 : x0 > -ofNat n0 := by
        have := neg_le_neg hn0.1; rw [neg_neg] at this
        refine ⟨this, fun heq => hn0.2 ?_⟩
        rw [← heq, neg_neg]
      have hdy : dyadic (-(n0 * pow2 k : Int)) k = -Q.ofNat n0 := by
        unfold dyadic
        have hneg : Q.ofInt (-(n0 * pow2 k : Int)) = -(Q.ofNat n0 * Q.ofNat (pow2 k)) := by
          have h0 : Q.ofInt (-(n0 * pow2 k : Int)) + Q.ofInt ((n0 * pow2 k : Int)) = 0 := by
            rw [← ofInt_add, Int.add_left_neg]; rfl
          have hm : Q.ofInt ((n0 * pow2 k : Int)) = Q.ofNat n0 * Q.ofNat (pow2 k) := by
            rw [ofInt_mul, ofInt_ofNat, ofInt_ofNat]
          rw [hm] at h0
          have h2 := congrArg (· + -(Q.ofNat n0 * Q.ofNat (pow2 k))) h0
          rw [Q.add_assoc, Q.add_neg_cancel, Q.add_zero, Q.zero_add] at h2
          exact h2
        rw [hneg, Q.neg_mul, Q.mul_assoc, Q.mul_inv_cancel (Ne.symm (ofNat_pow2_pos k).2), Q.mul_one]
      rw [hdy, ofQ_neg]; exact h1.1
    · obtain ⟨nB, hnB⟩ := archimedean B
      refine ⟨(nB * pow2 k : Int), fun z ⟨x, hx, hzx⟩ => ?_⟩
      have hle : ofQ (dyadic z k) ≤ ofNat nB := le_trans hzx (le_trans (hB x hx) hnB.1)
      have hq : dyadic z k ≤ Q.ofNat nB := ofQ_le.mp hle
      have hmul := Q.mul_le_mul_of_nonneg_right hq (ofNat_pow2_pos k).1
      unfold dyadic at hmul
      rw [Q.mul_assoc, Q.mul_comm (Q.inv _), Q.mul_inv_cancel (Ne.symm (ofNat_pow2_pos k).2),
          Q.mul_one, ← ofInt_ofNat, ← ofInt_ofNat, ← ofInt_mul] at hmul
      exact ofInt_le.mp hmul
  let m : Nat → Int := fun k => Classical.choose (hm_ex k)
  have hm_mem : ∀ k, ∃ x, P x ∧ ofQ (dyadic (m k) k) ≤ x := fun k => (Classical.choose_spec (hm_ex k)).1
  have hm_max : ∀ k z, (∃ x, P x ∧ ofQ (dyadic z k) ≤ x) → z ≤ m k := fun k => (Classical.choose_spec (hm_ex k)).2
  -- Key relation: for all k, dyadic (m k) k ≤ dyadic (m (k + 1)) (k + 1) ≤ dyadic (m k + 1) k
  have hstep : ∀ k l : Nat, k ≤ l →
      dyadic (m k) k ≤ dyadic (m l) l ∧
      dyadic (m l) l ≤ dyadic (m k + 1) k := by
    intro k l hkl
    have hpow : pow2 l = pow2 k * pow2 (l - k) := by
      unfold pow2; rw [← Nat.pow_add, Nat.add_sub_cancel' hkl]
    have hdy_eq : ∀ z : Int, dyadic z k = dyadic (z * (pow2 (l - k) : Int)) l := by
      intro z; unfold dyadic
      rw [ofInt_mul, ofInt_ofNat, hpow, Q.ofNat_mul]
      have hp1 := Ne.symm (ofNat_pow2_pos k).2
      have hp2 := Ne.symm (ofNat_pow2_pos (l - k)).2
      have hinv_mul : Q.inv (Q.ofNat (pow2 k) * Q.ofNat (pow2 (l - k))) =
                      Q.inv (Q.ofNat (pow2 k)) * Q.inv (Q.ofNat (pow2 (l - k))) := by
        have h1 : (Q.ofNat (pow2 k) * Q.ofNat (pow2 (l - k))) *
                  (Q.inv (Q.ofNat (pow2 k)) * Q.inv (Q.ofNat (pow2 (l - k)))) = 1 := by
          rw [Q.mul_assoc, ← Q.mul_assoc (Q.ofNat (pow2 (l - k))),
              Q.mul_comm (Q.ofNat (pow2 (l - k))) (Q.inv (Q.ofNat (pow2 k))),
              Q.mul_assoc (Q.inv (Q.ofNat (pow2 k))), Q.mul_inv_cancel hp2, Q.mul_one,
              Q.mul_inv_cancel hp1]
        have h2 := congrArg (Q.inv (Q.ofNat (pow2 k) * Q.ofNat (pow2 (l - k))) * ·) h1
        have hp12 : Q.ofNat (pow2 k) * Q.ofNat (pow2 (l - k)) ≠ 0 :=
          Ne.symm (Q.mul_pos (ofNat_pow2_pos k) (ofNat_pow2_pos (l - k))).2
        rw [← Q.mul_assoc, Q.mul_comm (Q.inv _), Q.mul_inv_cancel hp12, Q.one_mul, Q.mul_one] at h2
        exact h2.symm
      rw [hinv_mul, Q.mul_assoc, Q.mul_comm (Q.inv (Q.ofNat (pow2 k))),
          ← Q.mul_assoc (Q.ofNat (pow2 (l - k))), Q.mul_inv_cancel hp2, Q.one_mul]
    constructor
    · rw [hdy_eq (m k)]
      have hle : m k * (pow2 (l - k) : Int) ≤ m l := by
        apply hm_max l
        obtain ⟨x, hx, hxk⟩ := hm_mem k
        exact ⟨x, hx, by rw [← hdy_eq (m k)]; exact hxk⟩
      exact Q.mul_le_mul_of_nonneg_right (ofInt_le.mpr hle) (Q.inv_pos (ofNat_pow2_pos l)).1
    · rw [hdy_eq (m k + 1)]
      have hlt : m l ≤ (m k + 1) * (pow2 (l - k) : Int) := by
        apply Classical.byContradiction
        intro hnot
        have hgt : (m k + 1) * (pow2 (l - k) : Int) ≤ m l := by omega
        have hmk1 : m k + 1 ≤ m k := by
          apply hm_max k
          obtain ⟨x, hx, hxl⟩ := hm_mem l
          refine ⟨x, hx, le_trans ?_ hxl⟩
          rw [hdy_eq (m k + 1)]
          exact ofQ_le.mpr (Q.mul_le_mul_of_nonneg_right (ofInt_le.mpr hgt) (Q.inv_pos (ofNat_pow2_pos l)).1)
        omega
      exact Q.mul_le_mul_of_nonneg_right (ofInt_le.mpr hlt) (Q.inv_pos (ofNat_pow2_pos l)).1
  have hdy_step : ∀ z k, dyadic (z + 1) k - dyadic z k = Q.inv (Q.ofNat (pow2 k)) := by
    intro z k; unfold dyadic
    have h1q : Q.ofInt 1 = 1 := rfl
    rw [ofInt_add, h1q, Q.right_distrib, Q.one_mul, Q.sub_eq_add_neg, Q.add_comm _ (Q.inv _),
        Q.add_assoc, Q.add_neg_cancel, Q.add_zero]
  -- So q_k = dyadic (m k) k is Cauchy!
  let pre : PreR := ⟨fun k => dyadic (m k) k, fun eps heps => by
    obtain ⟨N, hN⟩ := Q.exists_inv_nat_lt heps
    refine ⟨N + 1, fun j l hj hl => ?_⟩
    have hbound : ∀ a b : Nat, N + 1 ≤ a → a ≤ b →
        Q.abs (dyadic (m b) b - dyadic (m a) a) < eps := by
      intro a b ha hab
      have hs := hstep a b hab
      have h0 : (0 : Q) ≤ dyadic (m b) b - dyadic (m a) a := Q.sub_nonneg.mpr hs.1
      have hle : dyadic (m b) b - dyadic (m a) a ≤ Q.inv (Q.ofNat (pow2 a)) := by
        rw [← hdy_step (m a) a]
        exact Q.add_le_add_right hs.2 _
      have habs : Q.abs (dyadic (m b) b - dyadic (m a) a) = dyadic (m b) b - dyadic (m a) a := by
        unfold Q.abs; simp only [h0, ↓reduceIte]
      rw [habs]
      have hpa : N + 1 ≤ pow2 a := Nat.le_trans ha (Nat.le_of_lt (pow2_gt a))
      have hinv_le : Q.inv (Q.ofNat (pow2 a)) ≤ Q.inv (Q.ofNat (N + 1)) :=
        Q.inv_le_inv (Q.ofNat_pos N) (Q.ofNat_le_ofNat.mpr hpa)
      exact Q.lt_of_le_of_lt (Q.le_trans hle hinv_le) hN
    rcases Nat.le_total j l with hjl | hlj
    · rw [Q.abs_sub_comm]; exact hbound j l hj hjl
    · exact hbound l j hl hlj⟩
  refine ⟨mk pre, ?_, ?_⟩
  · -- Every x with P x satisfies x ≤ mk pre
    intro x hx
    apply Classical.byContradiction
    intro hnot
    have hlt : mk pre < x := lt_of_not_le hnot
    have hdiff : 0 < x - mk pre := sub_pos.mpr hlt
    obtain ⟨k, hk⟩ := exists_inv_nat_lt hdiff
    have hpk : k + 1 ≤ pow2 (k + 1) := Nat.le_of_lt (pow2_gt (k + 1))
    -- mk pre ≤ ofQ (dyadic (m (k + 1) + 1) (k + 1))
    have hpre_le : mk pre ≤ ofQ (dyadic (m (k + 1) + 1) (k + 1)) := by
      intro eps heps
      refine ⟨k + 1, fun l hl => ?_⟩
      dsimp [pre, PreR.ofQ]
      exact Q.le_trans (hstep (k + 1) l hl).2 (by
        have := Q.add_le_add_left heps.1 (dyadic (m (k + 1) + 1) (k + 1))
        rw [Q.add_zero] at this; exact this)
    have hgap : ofQ (dyadic (m (k + 1) + 1) (k + 1)) - ofQ (dyadic (m (k + 1)) (k + 1)) ≤ inv (ofNat (k + 1)) := by
      have hsub : ofQ (dyadic (m (k + 1) + 1) (k + 1)) - ofQ (dyadic (m (k + 1)) (k + 1)) =
                  ofQ (Q.inv (Q.ofNat (pow2 (k + 1)))) := by
        rw [sub_eq_add_neg, ← ofQ_neg, ← ofQ_add]; exact congrArg ofQ (hdy_step _ _)
      rw [hsub]
      have hinvq : ofQ (Q.inv (Q.ofNat (k + 1))) = inv (ofNat (k + 1)) := by
        have h1 : ofNat (k + 1) * ofQ (Q.inv (Q.ofNat (k + 1))) = 1 := by
          unfold ofNat; rw [← ofQ_mul, Q.mul_inv_cancel (Ne.symm (Q.ofNat_pos k).2)]; rfl
        have h2 := congrArg (inv (ofNat (k + 1)) * ·) h1
        rw [← mul_assoc, mul_comm (inv _), mul_inv_cancel (Ne.symm (ofNat_pos k).2),
            one_mul, mul_one] at h2
        exact h2
      rw [← hinvq]
      exact ofQ_le.mpr (Q.inv_le_inv (Q.ofNat_pos k) (Q.ofNat_le_ofNat.mpr hpk))
    -- Wait: we also have ofQ (dyadic (m (k+1)) (k+1)) ≤ mk pre, so dyadic (m(k+1)+1) (k+1) ≤ mk pre + 1/(k+1) < x!
    have hpre_ge : ofQ (dyadic (m (k + 1)) (k + 1)) ≤ mk pre := by
      intro eps heps
      refine ⟨k + 1, fun l hl => ?_⟩
      dsimp [pre, PreR.ofQ]
      exact Q.le_trans (hstep (k + 1) l hl).1 (by
        have := Q.add_le_add_left heps.1 (dyadic (m l) l); rw [Q.add_zero] at this; exact this)
    have hx_big : ofQ (dyadic (m (k + 1) + 1) (k + 1)) < x := by
      have h1 : ofQ (dyadic (m (k + 1) + 1) (k + 1)) ≤ mk pre + inv (ofNat (k + 1)) := by
        have := add_le_add hpre_ge hgap
        have hL : ofQ (dyadic (m (k + 1)) (k + 1)) +
                  (ofQ (dyadic (m (k + 1) + 1) (k + 1)) - ofQ (dyadic (m (k + 1)) (k + 1))) =
                  ofQ (dyadic (m (k + 1) + 1) (k + 1)) := by
          rw [sub_eq_add_neg, add_comm (ofQ (dyadic (m (k + 1) + 1) (k + 1))),
              ← add_assoc, add_neg_cancel, zero_add]
        rw [hL] at this; exact this
      have h2 : mk pre + inv (ofNat (k + 1)) < x := by
        have := add_lt_add_left hk (mk pre)
        have hR : mk pre + (x - mk pre) = x := by
          rw [sub_eq_add_neg, add_comm x, ← add_assoc, add_neg_cancel, zero_add]
        rw [hR] at this; exact this
      exact lt_of_le_of_lt h1 h2
    have hmax := hm_max (k + 1) (m (k + 1) + 1) ⟨x, hx, hx_big.1⟩
    omega
  · -- Every upper bound M of P satisfies mk pre ≤ M
    intro M hM
    -- For every k, ofQ (dyadic (m k) k) ≤ M (since there is x with P x and dyadic (m k) k ≤ x ≤ M)
    have hmk_le : ∀ k, ofQ (dyadic (m k) k) ≤ M := by
      intro k
      obtain ⟨x, hx, hxk⟩ := hm_mem k
      exact le_trans hxk (hM x hx)
    apply Classical.byContradiction
    intro hnot
    have hlt : M < mk pre := lt_of_not_le hnot
    have hdiff : 0 < mk pre - M := sub_pos.mpr hlt
    obtain ⟨k, hk⟩ := exists_inv_nat_lt hdiff
    have hpk : k + 1 ≤ pow2 (k + 1) := Nat.le_of_lt (pow2_gt (k + 1))
    have hpre_le : mk pre ≤ ofQ (dyadic (m (k + 1) + 1) (k + 1)) := by
      intro eps heps
      refine ⟨k + 1, fun l hl => ?_⟩
      dsimp [pre, PreR.ofQ]
      exact Q.le_trans (hstep (k + 1) l hl).2 (by
        have := Q.add_le_add_left heps.1 (dyadic (m (k + 1) + 1) (k + 1))
        rw [Q.add_zero] at this; exact this)
    have hgap : ofQ (dyadic (m (k + 1) + 1) (k + 1)) - ofQ (dyadic (m (k + 1)) (k + 1)) ≤ inv (ofNat (k + 1)) := by
      have hsub : ofQ (dyadic (m (k + 1) + 1) (k + 1)) - ofQ (dyadic (m (k + 1)) (k + 1)) =
                  ofQ (Q.inv (Q.ofNat (pow2 (k + 1)))) := by
        rw [sub_eq_add_neg, ← ofQ_neg, ← ofQ_add]; exact congrArg ofQ (hdy_step _ _)
      rw [hsub]
      have hinvq : ofQ (Q.inv (Q.ofNat (k + 1))) = inv (ofNat (k + 1)) := by
        have h1 : ofNat (k + 1) * ofQ (Q.inv (Q.ofNat (k + 1))) = 1 := by
          unfold ofNat; rw [← ofQ_mul, Q.mul_inv_cancel (Ne.symm (Q.ofNat_pos k).2)]; rfl
        have h2 := congrArg (inv (ofNat (k + 1)) * ·) h1
        rw [← mul_assoc, mul_comm (inv _), mul_inv_cancel (Ne.symm (ofNat_pos k).2),
            one_mul, mul_one] at h2
        exact h2
      rw [← hinvq]
      exact ofQ_le.mpr (Q.inv_le_inv (Q.ofNat_pos k) (Q.ofNat_le_ofNat.mpr hpk))
    have hM_big : mk pre ≤ M + inv (ofNat (k + 1)) := by
      have h1 := add_le_add (hmk_le (k + 1)) hgap
      have hL : ofQ (dyadic (m (k + 1)) (k + 1)) +
                (ofQ (dyadic (m (k + 1) + 1) (k + 1)) - ofQ (dyadic (m (k + 1)) (k + 1))) =
                ofQ (dyadic (m (k + 1) + 1) (k + 1)) := by
        rw [sub_eq_add_neg, add_comm (ofQ (dyadic (m (k + 1) + 1) (k + 1))),
            ← add_assoc, add_neg_cancel, zero_add]
      rw [hL] at h1
      exact le_trans hpre_le h1
    have hlt2 : M + inv (ofNat (k + 1)) < mk pre := by
      have := add_lt_add_left hk M
      have hR : M + (mk pre - M) = mk pre := by
        rw [sub_eq_add_neg, add_comm (mk pre), ← add_assoc, add_neg_cancel, zero_add]
      rw [hR] at this; exact this
    exact not_le_of_lt hlt2 hM_big

/-- Supremum of a nonempty bounded-above predicate on `R` (0 otherwise). -/
noncomputable def sSup (P : R → Prop) : R := by
  classical exact
  if h : (∃ x, P x) ∧ (∃ B, ∀ x, P x → x ≤ B) then
    Classical.choose (exists_sSup P h.1 h.2)
  else 0

theorem le_sSup {P : R → Prop} (hub : ∃ B, ∀ x, P x → x ≤ B) {x : R} (hx : P x) :
    x ≤ sSup P := by
  unfold sSup
  split
  · rename_i h; exact (Classical.choose_spec (exists_sSup P h.1 h.2)).1 x hx
  · rename_i h; exact absurd ⟨⟨x, hx⟩, hub⟩ h

theorem sSup_le {P : R → Prop} (hne : ∃ x, P x) {M : R} (hM : ∀ x, P x → x ≤ M) :
    sSup P ≤ M := by
  unfold sSup
  split
  · rename_i h; exact (Classical.choose_spec (exists_sSup P h.1 h.2)).2 M hM
  · rename_i h; exact absurd ⟨hne, ⟨M, hM⟩⟩ h

/-! ## Section 3: Finite Sums, `sqrt`, `arctan`, and `pi` -/

/-- Finite sum `∑_{i=0}^{n-1} f i`. -/
def finSum : Nat → (Nat → R) → R
  | 0, _ => 0
  | n + 1, f => finSum n f + f n

theorem finSum_zero (f : Nat → R) : finSum 0 f = 0 := rfl
theorem finSum_succ (n : Nat) (f : Nat → R) : finSum (n + 1) f = finSum n f + f n := rfl

theorem ofNat_zero : ofNat 0 = 0 := rfl
theorem ofNat_one : ofNat 1 = 1 := rfl

theorem finSum_zeros (n : Nat) : finSum n (fun _ => (0 : R)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [finSum_succ, ih, add_zero]

theorem finSum_add (n : Nat) (f g : Nat → R) :
    finSum n (fun i => f i + g i) = finSum n f + finSum n g := by
  induction n with
  | zero => simp only [finSum_zero, add_zero]
  | succ n ih =>
    rw [finSum_succ, finSum_succ, finSum_succ, ih]
    rw [add_assoc, ← add_assoc (finSum n g), add_comm (finSum n g) (f n),
        add_assoc (f n), ← add_assoc]

theorem finSum_sub (n : Nat) (f g : Nat → R) :
    finSum n (fun i => f i - g i) = finSum n f - finSum n g := by
  induction n with
  | zero => simp only [finSum_zero, sub_eq_add_neg, neg_zero, add_zero]
  | succ n ih =>
    rw [finSum_succ, finSum_succ, finSum_succ, ih]
    simp only [sub_eq_add_neg, neg_add]
    rw [add_assoc, ← add_assoc (-finSum n g), add_comm (-finSum n g) (f n),
        add_assoc (f n), ← add_assoc]

theorem finSum_mul_left (n : Nat) (c : R) (f : Nat → R) :
    finSum n (fun i => c * f i) = c * finSum n f := by
  induction n with
  | zero => simp only [finSum_zero, mul_zero]
  | succ n ih => rw [finSum_succ, finSum_succ, ih, left_distrib]

theorem finSum_mul_right (n : Nat) (c : R) (f : Nat → R) :
    finSum n (fun i => f i * c) = finSum n f * c := by
  induction n with
  | zero => simp only [finSum_zero, zero_mul]
  | succ n ih => rw [finSum_succ, finSum_succ, ih, right_distrib]

theorem finSum_le {n : Nat} {f g : Nat → R} (h : ∀ i, i < n → f i ≤ g i) :
    finSum n f ≤ finSum n g := by
  induction n with
  | zero => exact le_refl 0
  | succ n ih =>
    rw [finSum_succ, finSum_succ]
    exact add_le_add (ih fun i hi => h i (Nat.lt_succ_of_lt hi)) (h n (Nat.lt_succ_self n))

theorem finSum_congr {n : Nat} {f g : Nat → R} (h : ∀ i, i < n → f i = g i) :
    finSum n f = finSum n g :=
  le_antisymm (finSum_le fun i hi => (h i hi) ▸ le_refl _)
              (finSum_le fun i hi => (h i hi) ▸ le_refl _)

theorem finSum_nonneg {n : Nat} {f : Nat → R} (h : ∀ i, i < n → 0 ≤ f i) :
    0 ≤ finSum n f := by
  have h0 : ∀ m, finSum m (fun _ => (0 : R)) = 0 := by
    intro m; induction m with
    | zero => rfl
    | succ m ih => rw [finSum_succ, ih, add_zero]
  rw [← h0 n]; exact finSum_le h

theorem abs_finSum_le (n : Nat) (f : Nat → R) :
    abs (finSum n f) ≤ finSum n (fun i => abs (f i)) := by
  induction n with
  | zero =>
    rw [finSum_zero, finSum_zero, abs_of_nonneg (le_refl 0)]; exact le_refl 0
  | succ n ih =>
    rw [finSum_succ, finSum_succ]
    exact le_trans (abs_add _ _) (add_le_add ih (le_refl _))

theorem finSum_comm (m n : Nat) (f : Nat → Nat → R) :
    finSum m (fun i => finSum n (fun j => f i j)) =
    finSum n (fun j => finSum m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [finSum_zero]
    induction n with
    | zero => rfl
    | succ n ih => rw [finSum_succ, ← ih, add_zero]
  | succ m ih =>
    rw [finSum_succ, ih, ← finSum_add]
    exact finSum_congr fun j _ => (finSum_succ m (fun i => f i j)).symm

theorem finSum_telescope (n : Nat) (g : Nat → R) :
    finSum n (fun i => g (i + 1) - g i) = g n - g 0 := by
  induction n with
  | zero => rw [finSum_zero, sub_eq_add_neg, add_neg_cancel]
  | succ n ih =>
    rw [finSum_succ, ih]
    simp only [sub_eq_add_neg]
    rw [add_comm (g (n + 1)), add_assoc, ← add_assoc (-g 0), add_comm (-g 0) (-g n),
        ← add_assoc, ← add_assoc, add_neg_cancel, zero_add, add_comm]

theorem finSum_split (m n : Nat) (hmn : m ≤ n) (f : Nat → R) :
    finSum n f = finSum m f + finSum (n - m) (fun k => f (m + k)) := by
  obtain ⟨d, rfl⟩ : ∃ d, n = m + d := ⟨n - m, (Nat.add_sub_cancel' hmn).symm⟩
  rw [Nat.add_sub_cancel_left]
  clear hmn
  induction d with
  | zero => rw [Nat.add_zero, finSum_zero, add_zero]
  | succ d ih =>
    rw [← Nat.add_assoc, finSum_succ, finSum_succ, ih, add_assoc]

theorem finSum_mono_len {m n : Nat} (hmn : m ≤ n) {f : Nat → R} (hf : ∀ i, 0 ≤ f i) :
    finSum m f ≤ finSum n f := by
  rw [finSum_split m n hmn f]
  have h0 := finSum_nonneg (n := n - m) (f := fun k => f (m + k)) (fun k _ => hf (m + k))
  have := add_le_add_left h0 (finSum m f); rw [add_zero] at this; exact this

/-- Cauchy-Schwarz inequality for finite sums: `(∑ a_i b_i)^2 ≤ (∑ a_i^2)(∑ b_i^2)`. -/
theorem cauchy_schwarz_finSum (n : Nat) (a b : Nat → R) :
    finSum n (fun i => a i * b i) * finSum n (fun i => a i * b i) ≤
    finSum n (fun i => a i * a i) * finSum n (fun i => b i * b i) := by
  -- 0 ≤ ∑_i ∑_j (a_i b_j - a_j b_i)^2 = 2 (∑ a_i^2)(∑ b_j^2) - 2 (∑ a_i b_i)^2
  have hnn : 0 ≤ finSum n (fun i => finSum n (fun j => (a i * b j - a j * b i) * (a i * b j - a j * b i))) :=
    finSum_nonneg fun i _ => finSum_nonneg fun j _ => sq_nonneg _
  have hexpand : ∀ i j,
      (a i * b j - a j * b i) * (a i * b j - a j * b i) =
      ((a i * a i) * (b j * b j) + (a j * a j) * (b i * b i)) -
      ((a i * b i) * (a j * b j) + (a i * b i) * (a j * b j)) := by
    intro i j
    simp only [sub_eq_add_neg, left_distrib, right_distrib, neg_mul, mul_neg, neg_neg, neg_add]
    have h1 : a i * b j * (a i * b j) = a i * a i * (b j * b j) := by
      rw [mul_assoc, ← mul_assoc (b j) (a i), mul_comm (b j) (a i), mul_assoc (a i), ← mul_assoc]
    have h2 : a j * b i * (a j * b i) = a j * a j * (b i * b i) := by
      rw [mul_assoc, ← mul_assoc (b i) (a j), mul_comm (b i) (a j), mul_assoc (a j), ← mul_assoc]
    have h3 : a i * b j * (a j * b i) = a i * b i * (a j * b j) := by
      rw [mul_assoc, ← mul_assoc (b j) (a j), mul_comm (b j) (a j), mul_assoc (a j),
          mul_comm (b j) (b i), ← mul_assoc (a j), mul_comm (a j) (b i),
          mul_assoc (b i), ← mul_assoc]
    have h4 : a j * b i * (a i * b j) = a i * b i * (a j * b j) := by
      rw [mul_comm (a j * b i), h3]
    rw [h1, h2, h3, h4]
    rw [add_assoc, add_assoc, add_comm (-(a i * b i * (a j * b j))),
        ← add_assoc (a j * a j * (b i * b i)), add_comm (a j * a j * (b i * b i)),
        ← add_assoc, ← add_assoc]
  have hsum_eq :
      finSum n (fun i => finSum n (fun j => (a i * b j - a j * b i) * (a i * b j - a j * b i))) =
      (finSum n (fun i => a i * a i) * finSum n (fun j => b j * b j) +
       finSum n (fun i => a i * a i) * finSum n (fun j => b j * b j)) -
      (finSum n (fun i => a i * b i) * finSum n (fun j => a j * b j) +
       finSum n (fun i => a i * b i) * finSum n (fun j => a j * b j)) := by
    have hstep1 : finSum n (fun i => finSum n (fun j => (a i * b j - a j * b i) * (a i * b j - a j * b i))) =
                  finSum n (fun i => finSum n (fun j =>
                    ((a i * a i) * (b j * b j) + (a j * a j) * (b i * b i)) -
                    ((a i * b i) * (a j * b j) + (a i * b i) * (a j * b j)))) :=
      finSum_congr fun i _ => finSum_congr fun j _ => hexpand i j
    rw [hstep1]
    simp only [finSum_sub, finSum_add, finSum_mul_left, finSum_mul_right]
  rw [hsum_eq] at hnn
  have h2le := sub_nonneg.mp hnn
  -- 2 * X ≤ 2 * Y → X ≤ Y
  have htwo_pos : (0 : R) < ofNat 2 := ofNat_pos 1
  have h2eq : ∀ x : R, x + x = ofNat 2 * x := fun x => by
    have h2 : ofNat 2 = 1 + 1 := ofNat_add 1 1
    rw [h2, right_distrib, one_mul]
  rw [h2eq, h2eq] at h2le
  have hmul := mul_le_mul_of_nonneg_left h2le (inv_pos htwo_pos).1
  rw [← mul_assoc (inv (ofNat 2)), ← mul_assoc (inv (ofNat 2)),
      mul_comm (inv (ofNat 2)) (ofNat 2),
      mul_inv_cancel (Ne.symm htwo_pos.2), one_mul, one_mul] at hmul
  exact hmul

/-- Square root on `R` for `0 ≤ x` (0 for `x < 0`). -/
noncomputable def sqrt (x : R) : R :=
  sSup (fun t => 0 ≤ t ∧ t * t ≤ x)

theorem sqrt_nonneg (x : R) : 0 ≤ sqrt x := by
  by_cases hx : 0 ≤ x
  · apply le_sSup
    · refine ⟨x + 1, fun t ⟨ht0, htsq⟩ => ?_⟩
      rcases le_total t 1 with ht1 | h1t
      · exact le_trans ht1 (by
          have := add_le_add_right hx 1; rw [zero_add] at this; exact this)
      · have htle : t ≤ t * t := by
          have := mul_le_mul_of_nonneg_left h1t ht0; rw [mul_one] at this; exact this
        exact le_trans (le_trans htle htsq) (by
          have := add_le_add_left zero_lt_one.1 x; rw [add_zero] at this; exact this)
    · exact ⟨le_refl 0, by rw [mul_zero]; exact hx⟩
  · unfold sqrt sSup
    split
    · rename_i h
      obtain ⟨t, ht0, htsq⟩ := h.1
      exact absurd (le_trans (sq_nonneg t) htsq) hx
    · exact le_refl 0

theorem sqrt_mul_sqrt {x : R} (hx : 0 ≤ x) : sqrt x * sqrt x = x := by
  have hub : ∃ B, ∀ t, (0 ≤ t ∧ t * t ≤ x) → t ≤ B :=
    ⟨x + 1, fun t ⟨ht0, htsq⟩ => by
      rcases le_total t 1 with ht1 | h1t
      · exact le_trans ht1 (by have := add_le_add_right hx 1; rw [zero_add] at this; exact this)
      · have htle : t ≤ t * t := by
          have := mul_le_mul_of_nonneg_left h1t ht0; rw [mul_one] at this; exact this
        exact le_trans (le_trans htle htsq) (by
          have := add_le_add_left zero_lt_one.1 x; rw [add_zero] at this; exact this)⟩
  have hne : ∃ t, 0 ≤ t ∧ t * t ≤ x := ⟨0, le_refl 0, by rw [mul_zero]; exact hx⟩
  let s := sqrt x
  change s * s = x
  have hs0 : 0 ≤ s := sqrt_nonneg x
  apply le_antisymm
  · -- s * s ≤ x
    apply Classical.byContradiction
    intro hnot
    have hgt : x < s * s := lt_of_not_le hnot
    have hs_pos : 0 < s := by
      refine ⟨hs0, fun heq => ?_⟩
      rw [← heq, mul_zero] at hgt
      exact not_le_of_lt hgt hx
    have hdiff : 0 < s * s - x := sub_pos.mpr hgt
    -- Pick eps > 0 with eps < s and 2 * s * eps < s * s - x
    have h2s_pos : 0 < ofNat 2 * s := mul_pos (ofNat_pos 1) hs_pos
    let e1 := (s * s - x) * inv (ofNat 2 * s) * inv (ofNat 2)
    have he1_pos : 0 < e1 := mul_pos (mul_pos hdiff (inv_pos h2s_pos)) (inv_pos (ofNat_pos 1))
    let eps := by classical exact if e1 ≤ s * inv (ofNat 2) then e1 else s * inv (ofNat 2)
    have heps_pos : 0 < eps := by
      dsimp only [eps]; split
      · exact he1_pos
      · exact mul_pos hs_pos (inv_pos (ofNat_pos 1))
    have heps_le_e1 : eps ≤ e1 := by
      dsimp only [eps]; split
      · exact le_refl _
      · rename_i hle; exact (lt_of_not_le hle).1
    have heps_lt_s : eps < s := by
      have hs2 : s * inv (ofNat 2) < s := by
        have hhalf : s * inv (ofNat 2) + s * inv (ofNat 2) = s := by
          rw [← left_distrib]
          have h2 : ofNat 2 = 1 + 1 := ofNat_add 1 1
          have hi : inv (ofNat 2) + inv (ofNat 2) = ofNat 2 * inv (ofNat 2) := by
            rw [h2, right_distrib, one_mul]
          rw [hi, mul_inv_cancel (Ne.symm (ofNat_pos 1).2), mul_one]
        conv => rhs; rw [← hhalf]
        have := add_lt_add_left (mul_pos hs_pos (inv_pos (ofNat_pos 1))) (s * inv (ofNat 2))
        rw [add_zero] at this; exact this
      dsimp only [eps]; split
      · rename_i hle; exact lt_of_le_of_lt hle hs2
      · exact hs2
    -- Then (s - eps) is an upper bound of {t | 0 ≤ t ∧ t*t ≤ x}, contradicting s = sSup!
    have hub2 : ∀ t, (0 ≤ t ∧ t * t ≤ x) → t ≤ s - eps := by
      intro t ⟨ht0, htsq⟩
      apply Classical.byContradiction
      intro hnt
      have htgt : s - eps < t := lt_of_not_le hnt
      have hse_nn : 0 ≤ s - eps := sub_nonneg.mpr heps_lt_s.1
      have hsq_lt : (s - eps) * (s - eps) < t * t := by
        have h1 := mul_le_mul_of_nonneg_left htgt.1 hse_nn
        have h2 := mul_lt_mul_of_pos_right htgt (lt_of_le_of_lt hse_nn htgt)
        exact lt_of_le_of_lt h1 h2
      -- (s - eps)^2 = s^2 - 2*s*eps + eps^2 ≥ s^2 - 2*s*eps > x
      have hexp : (s - eps) * (s - eps) = s * s - ofNat 2 * s * eps + eps * eps := by
        have h2 : ofNat 2 = 1 + 1 := ofNat_add 1 1
        simp only [sub_eq_add_neg, left_distrib, right_distrib, neg_mul, mul_neg, neg_neg, h2, one_mul, neg_add]
        rw [mul_comm eps s, add_assoc (s * s), ← add_assoc (-(s * eps)) (-(s * eps)),
            ← add_assoc]
      have h2se_lt : ofNat 2 * s * eps < s * s - x := by
        have h1 : ofNat 2 * s * eps ≤ ofNat 2 * s * e1 := mul_le_mul_of_nonneg_left heps_le_e1 h2s_pos.1
        have h2 : ofNat 2 * s * e1 = (s * s - x) * inv (ofNat 2) := by
          dsimp only [e1]
          rw [← mul_assoc, ← mul_assoc, mul_comm (ofNat 2 * s) (s * s - x),
              mul_assoc (s * s - x), mul_inv_cancel (Ne.symm h2s_pos.2), mul_one]
        have h3 : (s * s - x) * inv (ofNat 2) < s * s - x := by
          have hhalf : (s * s - x) * inv (ofNat 2) + (s * s - x) * inv (ofNat 2) = s * s - x := by
            rw [← left_distrib]
            have h2' : ofNat 2 = 1 + 1 := ofNat_add 1 1
            have hi : inv (ofNat 2) + inv (ofNat 2) = ofNat 2 * inv (ofNat 2) := by
              rw [h2', right_distrib, one_mul]
            rw [hi, mul_inv_cancel (Ne.symm (ofNat_pos 1).2), mul_one]
          conv => rhs; rw [← hhalf]
          have := add_lt_add_left (mul_pos hdiff (inv_pos (ofNat_pos 1))) ((s * s - x) * inv (ofNat 2))
          rw [add_zero] at this; exact this
        rw [h2] at h1; exact lt_of_le_of_lt h1 h3
      have hx_lt : x < (s - eps) * (s - eps) := by
        rw [hexp]
        have h1 : x < s * s - ofNat 2 * s * eps := by
          have := add_lt_add_right h2se_lt (x - ofNat 2 * s * eps)
          have hL : ofNat 2 * s * eps + (x - ofNat 2 * s * eps) = x := by
            rw [sub_eq_add_neg, add_comm x, ← add_assoc, add_neg_cancel, zero_add]
          have hR : (s * s - x) + (x - ofNat 2 * s * eps) = s * s - ofNat 2 * s * eps := by
            simp only [sub_eq_add_neg]
            rw [add_assoc, ← add_assoc (-x) x, add_comm (-x) x, add_neg_cancel, zero_add]
          rw [hL, hR] at this; exact this
        exact lt_of_lt_of_le h1 (by
          have := add_le_add_left (sq_nonneg eps) (s * s - ofNat 2 * s * eps)
          rw [add_zero] at this; exact this)
      exact not_le_of_lt (lt_trans hx_lt hsq_lt) htsq
    have hs_le : s ≤ s - eps := sSup_le hne hub2
    have hlt_se : s - eps < s := by
      have := add_lt_add_left heps_pos (s - eps)
      rw [add_zero, sub_eq_add_neg, add_assoc, add_comm (-eps) eps, add_neg_cancel, add_zero] at this
      exact this
    exact not_le_of_lt hlt_se hs_le
  · -- x ≤ s * s
    apply Classical.byContradiction
    intro hnot
    have hlt : s * s < x := lt_of_not_le hnot
    have hdiff : 0 < x - s * s := sub_pos.mpr hlt
    have hden_pos : 0 < ofNat 2 * s + 1 := by
      have := add_le_add_right (mul_nonneg (ofNat_pos 1).1 hs0) 1
      rw [zero_add] at this; exact lt_of_lt_of_le zero_lt_one this
    let e1 := (x - s * s) * inv (ofNat 2 * s + 1) * inv (ofNat 2)
    have he1_pos : 0 < e1 := mul_pos (mul_pos hdiff (inv_pos hden_pos)) (inv_pos (ofNat_pos 1))
    let eps := by classical exact if e1 ≤ 1 then e1 else 1
    have heps_pos : 0 < eps := by
      dsimp only [eps]; split
      · exact he1_pos
      · exact zero_lt_one
    have heps_le1 : eps ≤ 1 := by
      dsimp only [eps]; split
      · assumption
      · exact le_refl 1
    have heps_le_e1 : eps ≤ e1 := by
      dsimp only [eps]; split
      · exact le_refl _
      · rename_i hle; exact (lt_of_not_le hle).1
    -- Show (s + eps)^2 ≤ x, contradicting s + eps ≤ s
    have hsq_le : (s + eps) * (s + eps) ≤ x := by
      have hexp : (s + eps) * (s + eps) = s * s + (ofNat 2 * s + eps) * eps := by
        have h2 : ofNat 2 = 1 + 1 := ofNat_add 1 1
        simp only [left_distrib, right_distrib, h2, one_mul]
        rw [mul_comm eps s, add_assoc (s * s), ← add_assoc (s * eps) (s * eps)]
      rw [hexp]
      have h1 : (ofNat 2 * s + eps) * eps ≤ (ofNat 2 * s + 1) * eps :=
        mul_le_mul_of_nonneg_right (add_le_add_left heps_le1 (ofNat 2 * s)) heps_pos.1
      have h2 : (ofNat 2 * s + 1) * eps ≤ (ofNat 2 * s + 1) * e1 :=
        mul_le_mul_of_nonneg_left heps_le_e1 hden_pos.1
      have h3 : (ofNat 2 * s + 1) * e1 = (x - s * s) * inv (ofNat 2) := by
        dsimp only [e1]
        rw [← mul_assoc, ← mul_assoc, mul_comm (ofNat 2 * s + 1) (x - s * s),
            mul_assoc (x - s * s), mul_inv_cancel (Ne.symm hden_pos.2), mul_one]
      have h4 : (x - s * s) * inv (ofNat 2) ≤ x - s * s := by
        have hhalf : (x - s * s) * inv (ofNat 2) + (x - s * s) * inv (ofNat 2) = x - s * s := by
          rw [← left_distrib]
          have h2' : ofNat 2 = 1 + 1 := ofNat_add 1 1
          have hi : inv (ofNat 2) + inv (ofNat 2) = ofNat 2 * inv (ofNat 2) := by
            rw [h2', right_distrib, one_mul]
          rw [hi, mul_inv_cancel (Ne.symm (ofNat_pos 1).2), mul_one]
        conv => rhs; rw [← hhalf]
        have := add_le_add_left (mul_pos hdiff (inv_pos (ofNat_pos 1))).1 ((x - s * s) * inv (ofNat 2))
        rw [add_zero] at this; exact this
      have hrem : (ofNat 2 * s + eps) * eps ≤ x - s * s := le_trans h1 (le_trans h2 (h3 ▸ h4))
      have := add_le_add_left hrem (s * s)
      have hR : s * s + (x - s * s) = x := by
        rw [sub_eq_add_neg, add_comm x, ← add_assoc, add_neg_cancel, zero_add]
      rw [hR] at this; exact this
    have hmem : s + eps ≤ s := le_sSup hub ⟨add_le_add hs0 heps_pos.1 |> fun h => by rw [zero_add] at h; exact h, hsq_le⟩
    have hlt_se : s < s + eps := by
      have := add_lt_add_left heps_pos s; rw [add_zero] at this; exact this
    exact not_le_of_lt hlt_se hmem

theorem sqrt_sq {x : R} (hx : 0 ≤ x) : sqrt (x * x) = x := by
  have h1 : sqrt (x * x) * sqrt (x * x) = x * x := sqrt_mul_sqrt (sq_nonneg x)
  have h0 : (sqrt (x * x) - x) * (sqrt (x * x) + x) = 0 := by
    rw [sub_eq_add_neg, right_distrib, left_distrib, left_distrib, neg_mul, neg_mul,
        mul_comm x (sqrt (x * x)), add_assoc, ← add_assoc (sqrt (x * x) * x),
        add_neg_cancel, zero_add, h1, add_neg_cancel]
  by_cases hsum : sqrt (x * x) + x = 0
  · have hnn := sqrt_nonneg (x * x)
    have hle : x ≤ 0 := by
      have := add_le_add_right hnn x; rw [zero_add, hsum] at this; exact this
    have hx0 : x = 0 := le_antisymm hle hx
    rw [hx0, add_zero] at hsum; rw [hx0, hsum]
  · have hsub : sqrt (x * x) - x = 0 := by
      have := congrArg (· * inv (sqrt (x * x) + x)) h0
      rw [mul_assoc, mul_inv_cancel hsum, mul_one, zero_mul] at this
      exact this
    have := congrArg (· + x) hsub
    rw [sub_eq_add_neg, add_assoc, add_comm (-x) x, add_neg_cancel, add_zero, zero_add] at this
    exact this

theorem sqrt_pos {x : R} (hx : 0 < x) : 0 < sqrt x := by
  refine ⟨sqrt_nonneg x, fun heq => ?_⟩
  have := sqrt_mul_sqrt hx.1
  rw [← heq, mul_zero] at this
  exact hx.2 this

theorem sqrt_le_sqrt {x y : R} (hxy : x ≤ y) : sqrt x ≤ sqrt y := by
  by_cases hx : 0 ≤ x
  · apply Classical.byContradiction
    intro hnot
    have hlt : sqrt y < sqrt x := lt_of_not_le hnot
    have hsq : sqrt y * sqrt y < sqrt x * sqrt x := by
      have h1 := mul_le_mul_of_nonneg_left hlt.1 (sqrt_nonneg y)
      have h2 := mul_lt_mul_of_pos_right hlt (lt_of_le_of_lt (sqrt_nonneg y) hlt)
      exact lt_of_le_of_lt h1 h2
    rw [sqrt_mul_sqrt hx, sqrt_mul_sqrt (le_trans hx hxy)] at hsq
    exact not_le_of_lt hsq hxy
  · have hsx : sqrt x = 0 := by
      unfold sqrt sSup; split
      · rename_i h; obtain ⟨t, _, htsq⟩ := h.1; exact absurd (le_trans (sq_nonneg t) htsq) hx
      · rfl
    rw [hsx]; exact sqrt_nonneg y

theorem sqrt_mul {x y : R} (hx : 0 ≤ x) (hy : 0 ≤ y) : sqrt (x * y) = sqrt x * sqrt y := by
  have h1 : (sqrt x * sqrt y) * (sqrt x * sqrt y) = x * y := by
    rw [mul_assoc, ← mul_assoc (sqrt y) (sqrt x), mul_comm (sqrt y) (sqrt x),
        mul_assoc (sqrt x), ← mul_assoc, sqrt_mul_sqrt hx, sqrt_mul_sqrt hy]
  rw [← h1, sqrt_sq (mul_nonneg (sqrt_nonneg x) (sqrt_nonneg y))]

theorem sqrt_inv {x : R} (hx : 0 < x) : sqrt (inv x) = inv (sqrt x) := by
  have h1 : sqrt x * sqrt (inv x) = 1 := by
    rw [← sqrt_mul hx.1 (inv_pos hx).1, mul_inv_cancel (Ne.symm hx.2)]
    have : (1 : R) = 1 * 1 := (mul_one 1).symm
    conv => lhs; rw [this]
    exact sqrt_sq zero_lt_one.1
  have h2 := congrArg (inv (sqrt x) * ·) h1
  rw [← mul_assoc, mul_comm (inv (sqrt x)), mul_inv_cancel (Ne.symm (sqrt_pos hx).2),
      one_mul, mul_one] at h2
  exact h2

/-! ### `arctan` and `pi` via Darboux sums of `1 / (1 + u^2)` -/

/-- The integrand `1 / (1 + u^2)`. -/
noncomputable def invOnePlusSq (u : R) : R := inv (1 + u * u)

theorem one_plus_sq_pos (u : R) : 0 < 1 + u * u :=
  lt_of_lt_of_le zero_lt_one (by
    have := add_le_add_left (sq_nonneg u) 1; rw [add_zero] at this; exact this)

theorem invOnePlusSq_pos (u : R) : 0 < invOnePlusSq u :=
  inv_pos (one_plus_sq_pos u)

theorem invOnePlusSq_le_one (u : R) : invOnePlusSq u ≤ 1 := by
  have h1 : (1 : R) ≤ 1 + u * u := by
    have := add_le_add_left (sq_nonneg u) 1; rw [add_zero] at this; exact this
  have h2 := inv_le_inv zero_lt_one h1
  have hinv1 : inv (1 : R) = 1 := by
    have := mul_inv_cancel (Ne.symm zero_lt_one.2); rw [one_mul] at this; exact this
  rw [hinv1] at h2; exact h2

theorem invOnePlusSq_anti {u v : R} (hu : 0 ≤ u) (huv : u ≤ v) :
    invOnePlusSq v ≤ invOnePlusSq u := by
  have hsq : u * u ≤ v * v :=
    le_trans (mul_le_mul_of_nonneg_left huv hu) (mul_le_mul_of_nonneg_right huv (le_trans hu huv))
  exact inv_le_inv (one_plus_sq_pos u) (add_le_add_left hsq 1)

/-- A finite partition of `[a, b]` (for `a ≤ b`). -/
inductive Partition : R → R → Type
  | single (a b : R) (h : a ≤ b) : Partition a b
  | cons (a c b : R) (hac : a ≤ c) (rest : Partition c b) : Partition a b

namespace Partition

theorem endpoints_le {a b : R} (P : Partition a b) : a ≤ b := by
  induction P with
  | single _ _ h => exact h
  | cons _ _ _ hac _ ih => exact le_trans hac ih

noncomputable def lowerSum {a b : R} : Partition a b → R
  | single a b _ => (b - a) * invOnePlusSq b
  | cons a c _ _ rest => (c - a) * invOnePlusSq c + lowerSum rest

noncomputable def upperSum {a b : R} : Partition a b → R
  | single a b _ => (b - a) * invOnePlusSq a
  | cons a c _ _ rest => (c - a) * invOnePlusSq a + upperSum rest

def append {a b c : R} : Partition a b → Partition b c → Partition a c
  | single a b h, Q => cons a b c h Q
  | cons a d b had rest, Q => cons a d c had (append rest Q)

theorem lowerSum_append {a b c : R} (P : Partition a b) (Q : Partition b c) :
    lowerSum (append P Q) = lowerSum P + lowerSum Q := by
  induction P with
  | single _ _ _ => rfl
  | cons _ _ _ _ _ ih => dsimp [append, lowerSum]; rw [ih, add_assoc]

theorem upperSum_append {a b c : R} (P : Partition a b) (Q : Partition b c) :
    upperSum (append P Q) = upperSum P + upperSum Q := by
  induction P with
  | single _ _ _ => rfl
  | cons _ _ _ _ _ ih => dsimp [append, upperSum]; rw [ih, add_assoc]

/-- Split a partition of `[a, c]` at an intermediate point `b` (`a ≤ b ≤ c`). -/
noncomputable def splitAt {a c : R} : Partition a c → (b : R) → a ≤ b → b ≤ c →
    Partition a b × Partition b c
  | single a c _, b, hab, hbc => (single a b hab, single b c hbc)
  | cons a d c had rest, b, hab, hbc =>
    by classical exact
    if hbd : b ≤ d then
      (single a b hab, cons b d c hbd rest)
    else
      let (p1, p2) := splitAt rest b (lt_of_not_le hbd).1 hbc
      (cons a d b had p1, p2)

theorem lowerSum_le_splitAt {a c : R} (ha : 0 ≤ a) (P : Partition a c) (b : R) (hab : a ≤ b) (hbc : b ≤ c) :
    lowerSum P ≤ lowerSum (splitAt P b hab hbc).1 + lowerSum (splitAt P b hab hbc).2 := by
  induction P with
  | single a c _ =>
    dsimp [splitAt, lowerSum]
    have h1 : (b - a) * invOnePlusSq c ≤ (b - a) * invOnePlusSq b :=
      mul_le_mul_of_nonneg_left (invOnePlusSq_anti (le_trans ha hab) hbc) (sub_nonneg.mpr hab)
    have hsum : (c - a) * invOnePlusSq c = (b - a) * invOnePlusSq c + (c - b) * invOnePlusSq c := by
      rw [← right_distrib]
      congr 1
      simp only [sub_eq_add_neg]
      rw [add_assoc, ← add_assoc (-a) c, add_comm (-a) c, add_assoc c (-a),
          add_comm (-a) (-b), ← add_assoc, add_comm b c, add_assoc,
          ← add_assoc b (-b), add_neg_cancel, zero_add]
    rw [hsum]
    exact add_le_add_right h1 _
  | cons a d c had rest ih =>
    dsimp only [splitAt]
    split
    · rename_i hbd
      dsimp only [lowerSum]
      rw [← add_assoc]
      apply add_le_add_right
      have h1 : (b - a) * invOnePlusSq d ≤ (b - a) * invOnePlusSq b :=
        mul_le_mul_of_nonneg_left (invOnePlusSq_anti (le_trans ha hab) hbd) (sub_nonneg.mpr hab)
      have hsum : (d - a) * invOnePlusSq d = (b - a) * invOnePlusSq d + (d - b) * invOnePlusSq d := by
        rw [← right_distrib]
        congr 1
        simp only [sub_eq_add_neg]
        rw [add_assoc, ← add_assoc (-a) d, add_comm (-a) d, add_assoc d (-a),
            add_comm (-a) (-b), ← add_assoc, add_comm b d, add_assoc,
            ← add_assoc b (-b), add_neg_cancel, zero_add]
      rw [hsum]
      exact add_le_add_right h1 _
    · rename_i hnot
      have hdb : d ≤ b := (lt_of_not_le hnot).1
      dsimp only [lowerSum]
      rw [add_assoc]
      exact add_le_add_left (ih (le_trans ha had) hdb hbc) _

theorem upperSum_splitAt_le {a c : R} (ha : 0 ≤ a) (P : Partition a c) (b : R) (hab : a ≤ b) (hbc : b ≤ c) :
    upperSum (splitAt P b hab hbc).1 + upperSum (splitAt P b hab hbc).2 ≤ upperSum P := by
  induction P with
  | single a c _ =>
    dsimp [splitAt, upperSum]
    have h1 : (c - b) * invOnePlusSq b ≤ (c - b) * invOnePlusSq a :=
      mul_le_mul_of_nonneg_left (invOnePlusSq_anti ha hab) (sub_nonneg.mpr hbc)
    have hsum : (c - a) * invOnePlusSq a = (b - a) * invOnePlusSq a + (c - b) * invOnePlusSq a := by
      rw [← right_distrib]
      congr 1
      simp only [sub_eq_add_neg]
      rw [add_assoc, ← add_assoc (-a) c, add_comm (-a) c, add_assoc c (-a),
          add_comm (-a) (-b), ← add_assoc, add_comm b c, add_assoc,
          ← add_assoc b (-b), add_neg_cancel, zero_add]
    rw [hsum]
    exact add_le_add_left h1 _
  | cons a d c had rest ih =>
    dsimp only [splitAt]
    split
    · rename_i hbd
      dsimp only [upperSum]
      rw [← add_assoc]
      apply add_le_add_right
      have h1 : (d - b) * invOnePlusSq b ≤ (d - b) * invOnePlusSq a :=
        mul_le_mul_of_nonneg_left (invOnePlusSq_anti ha hab) (sub_nonneg.mpr hbd)
      have hsum : (d - a) * invOnePlusSq a = (b - a) * invOnePlusSq a + (d - b) * invOnePlusSq a := by
        rw [← right_distrib]
        congr 1
        simp only [sub_eq_add_neg]
        rw [add_assoc, ← add_assoc (-a) d, add_comm (-a) d, add_assoc d (-a),
            add_comm (-a) (-b), ← add_assoc, add_comm b d, add_assoc,
            ← add_assoc b (-b), add_neg_cancel, zero_add]
      rw [hsum]
      exact add_le_add_left h1 _
    · rename_i hnot
      have hdb : d ≤ b := (lt_of_not_le hnot).1
      dsimp only [upperSum]
      rw [add_assoc]
      exact add_le_add_left (ih (le_trans ha had) hdb hbc) _

theorem lowerSum_single_le_upperSum {a b : R} (ha : 0 ≤ a) (hab : a ≤ b) (Q : Partition a b) :
    (b - a) * invOnePlusSq b ≤ upperSum Q := by
  induction Q with
  | single a b _ =>
    dsimp [upperSum]
    exact mul_le_mul_of_nonneg_left (invOnePlusSq_anti ha hab) (sub_nonneg.mpr hab)
  | cons a c b hac rest ih =>
    dsimp [upperSum]
    have hcb : c ≤ b := rest.endpoints_le
    have h1 : (c - a) * invOnePlusSq b ≤ (c - a) * invOnePlusSq a :=
      mul_le_mul_of_nonneg_left (invOnePlusSq_anti ha hab) (sub_nonneg.mpr hac)
    have h2 : (b - c) * invOnePlusSq b ≤ upperSum rest := ih (le_trans ha hac) hcb
    have hsum : (b - a) * invOnePlusSq b = (c - a) * invOnePlusSq b + (b - c) * invOnePlusSq b := by
      rw [← right_distrib]
      congr 1
      simp only [sub_eq_add_neg]
      rw [add_assoc, ← add_assoc (-a) b, add_comm (-a) b, add_assoc b (-a),
          add_comm (-a) (-c), ← add_assoc, add_comm c b, add_assoc,
          ← add_assoc c (-c), add_neg_cancel, zero_add]
    rw [hsum]
    exact add_le_add h1 h2

/-- Every lower Darboux sum is ≤ every upper Darboux sum on `[a, b]`. -/
theorem lowerSum_le_upperSum {a b : R} (ha : 0 ≤ a) (P Q : Partition a b) :
    lowerSum P ≤ upperSum Q := by
  induction P with
  | single a b hab => exact lowerSum_single_le_upperSum ha hab Q
  | cons a c b hac rest ih =>
    dsimp [lowerSum]
    have hcb : c ≤ b := rest.endpoints_le
    let sp := splitAt Q c hac hcb
    have h1 : (c - a) * invOnePlusSq c ≤ upperSum sp.1 :=
      lowerSum_single_le_upperSum ha hac sp.1
    have h2 : lowerSum rest ≤ upperSum sp.2 := ih (le_trans ha hac) sp.2
    exact le_trans (add_le_add h1 h2) (upperSum_splitAt_le ha Q c hac hcb)

/-- Cast the right endpoint of a partition along an equality. -/
def castRight {a b b' : R} (h : b = b') (P : Partition a b) : Partition a b' := h ▸ P

/-- Pointwise mesh bound: every subinterval in `P` has length ≤ `δ`. -/
def meshLe (δ : R) : {a b : R} → Partition a b → Prop
  | a, b, single _ _ _ => b - a ≤ δ
  | a, _, cons _ c _ _ rest => c - a ≤ δ ∧ meshLe δ rest

theorem meshLe_castRight {a b b' δ : R} (h : b = b') (P : Partition a b) :
    meshLe δ (castRight h P) ↔ meshLe δ P := by
  subst h; exact Iff.rfl

/-- Uniform partition of `[a, b]` into `m + 1` equal subintervals. -/
noncomputable def uniformAux (a d : R) (hd : 0 ≤ d) : (k : Nat) → Partition a (a + ofNat (k + 1) * d)
  | 0 => single a (a + ofNat 1 * d) (by
      have h0 : 0 ≤ ofNat 1 * d := mul_nonneg (ofNat_pos 0).1 hd
      have := add_le_add_left h0 a; rw [add_zero] at this; exact this)
  | k + 1 =>
    have h1 : a ≤ a + d := by
      have := add_le_add_left hd a; rw [add_zero] at this; exact this
    have heq : (a + d) + ofNat (k + 1) * d = a + ofNat (k + 2) * d := by
      rw [add_assoc, show ofNat (k + 2) = 1 + ofNat (k + 1) from by
            rw [show k + 2 = 1 + (k + 1) by omega, ofNat_add]; rfl,
          right_distrib, one_mul]
    cons a (a + d) (a + ofNat (k + 2) * d) h1 (castRight heq (uniformAux (a + d) d hd k))

theorem uniformAux_meshLe (a d : R) (hd : 0 ≤ d) (k : Nat) :
    meshLe d (uniformAux a d hd k) := by
  induction k generalizing a with
  | zero =>
    dsimp [uniformAux, meshLe]
    have h1 : ofNat 1 = 1 := rfl
    rw [h1, one_mul, sub_eq_add_neg, add_comm a d, add_assoc, add_neg_cancel, add_zero]
    exact le_refl d
  | succ k ih =>
    dsimp only [uniformAux, meshLe]
    constructor
    · rw [sub_eq_add_neg, add_comm a d, add_assoc, add_neg_cancel, add_zero]; exact le_refl d
    · rw [meshLe_castRight]; exact ih (a + d)

/-- Reciprocal partition: maps a partition of `[a, b]` (`0 < a`) to a partition of `[inv b, inv a]`. -/
noncomputable def recip {a b : R} (ha : 0 < a) : Partition a b → Partition (inv b) (inv a)
  | single a b hab => single (inv b) (inv a) (inv_le_inv ha hab)
  | cons a c b hac rest =>
    append (recip (lt_of_lt_of_le ha hac) rest) (single (inv c) (inv a) (inv_le_inv ha hac))

theorem inv_one_plus_sq_recip {u : R} (hu : 0 < u) :
    invOnePlusSq (inv u) = (u * u) * invOnePlusSq u := by
  unfold invOnePlusSq
  have h1 : (1 + inv u * inv u) * ((u * u) * inv (1 + u * u)) = 1 := by
    have hmul : (1 + inv u * inv u) * (u * u) = 1 + u * u := by
      rw [right_distrib, one_mul, mul_assoc (inv u), ← mul_assoc (inv u) u,
          mul_comm (inv u) u, mul_inv_cancel (Ne.symm hu.2), one_mul,
          mul_comm (inv u) u, mul_inv_cancel (Ne.symm hu.2), add_comm]
    rw [← mul_assoc, hmul, mul_inv_cancel (Ne.symm (one_plus_sq_pos u).2)]
  have h2 := congrArg (inv (1 + inv u * inv u) * ·) h1
  rw [← mul_assoc, mul_comm (inv _), mul_inv_cancel (Ne.symm (one_plus_sq_pos (inv u)).2),
      one_mul, mul_one] at h2
  exact h2.symm

theorem recip_single_bounds {u v δ : R} (hu : 1 ≤ u) (huv : u ≤ v) (hδ : 0 ≤ δ) (hmesh : v - u ≤ δ) :
    (v - u) * invOnePlusSq u ≤ (1 + δ) * ((inv u - inv v) * invOnePlusSq (inv u)) ∧
    (inv u - inv v) * invOnePlusSq (inv v) ≤ (1 + δ) * ((v - u) * invOnePlusSq v) := by
  have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu
  have hv_pos : 0 < v := lt_of_lt_of_le hu_pos huv
  have hsub : inv u - inv v = (v - u) * (inv u * inv v) := by
    rw [sub_eq_add_neg v u, right_distrib, neg_mul,
        ← mul_assoc v, mul_comm v (inv u), mul_assoc (inv u),
        mul_inv_cancel (Ne.symm hv_pos.2), mul_one,
        ← mul_assoc u, mul_inv_cancel (Ne.symm hu_pos.2), one_mul, sub_eq_add_neg]
  have hv_le : v ≤ (1 + δ) * u := by
    have h1 : v ≤ u + δ := by
      have := add_le_add_right hmesh u
      rw [sub_eq_add_neg, add_assoc, add_comm (-u) u, add_neg_cancel, add_zero, add_comm] at this
      exact this
    have h2 : δ ≤ δ * u := by
      have := mul_le_mul_of_nonneg_left hu hδ; rw [mul_one] at this; exact this
    rw [right_distrib, one_mul]
    exact le_trans h1 (add_le_add_left h2 u)
  constructor
  · have hid : (inv u - inv v) * invOnePlusSq (inv u) = (u * inv v) * ((v - u) * invOnePlusSq u) := by
      rw [hsub, inv_one_plus_sq_recip hu_pos]
      have hcancel : (inv u * inv v) * (u * u) = u * inv v := by
        rw [mul_comm (inv u) (inv v), mul_assoc (inv v), ← mul_assoc (inv u) u,
            mul_comm (inv u) u, mul_inv_cancel (Ne.symm hu_pos.2), one_mul, mul_comm]
      calc (v - u) * (inv u * inv v) * (u * u * invOnePlusSq u)
          = (v - u) * ((inv u * inv v) * (u * u)) * invOnePlusSq u := by
              rw [mul_assoc (v - u), ← mul_assoc (inv u * inv v) (u * u), ← mul_assoc (v - u)]
        _ = (v - u) * (u * inv v) * invOnePlusSq u := by rw [hcancel]
        _ = (u * inv v) * ((v - u) * invOnePlusSq u) := by
              rw [mul_comm (v - u) (u * inv v), mul_assoc]
    rw [hid]
    have h1le : 1 ≤ (1 + δ) * (u * inv v) := by
      have := mul_le_mul_of_nonneg_right hv_le (inv_pos hv_pos).1
      rw [mul_inv_cancel (Ne.symm hv_pos.2), mul_assoc] at this; exact this
    have := mul_le_mul_of_nonneg_right h1le (mul_nonneg (sub_nonneg.mpr huv) (invOnePlusSq_pos u).1)
    rw [one_mul, mul_assoc] at this; exact this
  · have hid : (inv u - inv v) * invOnePlusSq (inv v) = (v * inv u) * ((v - u) * invOnePlusSq v) := by
      rw [hsub, inv_one_plus_sq_recip hv_pos]
      have hcancel : (inv u * inv v) * (v * v) = v * inv u := by
        rw [mul_assoc (inv u), ← mul_assoc (inv v) v,
            mul_comm (inv v) v, mul_inv_cancel (Ne.symm hv_pos.2), one_mul, mul_comm]
      calc (v - u) * (inv u * inv v) * (v * v * invOnePlusSq v)
          = (v - u) * ((inv u * inv v) * (v * v)) * invOnePlusSq v := by
              rw [mul_assoc (v - u), ← mul_assoc (inv u * inv v) (v * v), ← mul_assoc (v - u)]
        _ = (v - u) * (v * inv u) * invOnePlusSq v := by rw [hcancel]
        _ = (v * inv u) * ((v - u) * invOnePlusSq v) := by
              rw [mul_comm (v - u) (v * inv u), mul_assoc]
    rw [hid]
    have hle : v * inv u ≤ 1 + δ := by
      have := mul_le_mul_of_nonneg_right hv_le (inv_pos hu_pos).1
      rw [mul_assoc, mul_inv_cancel (Ne.symm hu_pos.2), mul_one] at this; exact this
    exact mul_le_mul_of_nonneg_right hle (mul_nonneg (sub_nonneg.mpr huv) (invOnePlusSq_pos v).1)

theorem recip_both_bounds {a b : R} (ha : 1 ≤ a) (P : Partition a b) (δ : R) (hδ : 0 ≤ δ)
    (hmesh : meshLe δ P) :
    upperSum P ≤ (1 + δ) * lowerSum (recip (lt_of_lt_of_le zero_lt_one ha) P) ∧
    upperSum (recip (lt_of_lt_of_le zero_lt_one ha) P) ≤ (1 + δ) * lowerSum P := by
  induction P with
  | single a b hab =>
    dsimp [recip, lowerSum, upperSum, meshLe] at hmesh ⊢
    exact recip_single_bounds ha hab hδ hmesh
  | cons a c b hac rest ih =>
    have ⟨hmesh1, hmesh2⟩ := hmesh
    have hrec := ih (le_trans ha hac) hmesh2
    have hhead := recip_single_bounds ha hac hδ hmesh1
    dsimp only [recip, lowerSum, upperSum]
    rw [lowerSum_append, upperSum_append,
        add_comm (lowerSum (recip _ rest)), add_comm (upperSum (recip _ rest))]
    dsimp only [lowerSum, upperSum]
    rw [left_distrib, left_distrib]
    exact ⟨add_le_add hhead.1 hrec.1, add_le_add hhead.2 hrec.2⟩

end Partition

/-- The Riemann integral `∫_a^b du / (1 + u^2)` for `0 ≤ a ≤ b`. -/
noncomputable def intInv (a b : R) : R :=
  sSup (fun y => ∃ P : Partition a b, y = Partition.lowerSum P)

theorem intInv_ge_lower {a b : R} (ha : 0 ≤ a) (P : Partition a b) :
    Partition.lowerSum P ≤ intInv a b := by
  apply le_sSup
  · refine ⟨Partition.upperSum P, fun y ⟨Q, hy⟩ => hy ▸ Partition.lowerSum_le_upperSum ha Q P⟩
  · exact ⟨P, rfl⟩

theorem intInv_le_upper {a b : R} (ha : 0 ≤ a) (P : Partition a b) :
    intInv a b ≤ Partition.upperSum P := by
  apply sSup_le
  · exact ⟨Partition.lowerSum P, P, rfl⟩
  · rintro y ⟨Q, rfl⟩; exact Partition.lowerSum_le_upperSum ha Q P

theorem intInv_ge_single {a b : R} (ha : 0 ≤ a) (hab : a ≤ b) :
    (b - a) * invOnePlusSq b ≤ intInv a b :=
  intInv_ge_lower ha (Partition.single a b hab)

theorem intInv_le_single {a b : R} (ha : 0 ≤ a) (hab : a ≤ b) :
    intInv a b ≤ (b - a) * invOnePlusSq a :=
  intInv_le_upper ha (Partition.single a b hab)

theorem intInv_nonneg {a b : R} (ha : 0 ≤ a) (hab : a ≤ b) : 0 ≤ intInv a b :=
  le_trans (mul_nonneg (sub_nonneg.mpr hab) (invOnePlusSq_pos b).1) (intInv_ge_single ha hab)

theorem intInv_add {a b c : R} (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) :
    intInv a b + intInv b c = intInv a c := by
  have hb : 0 ≤ b := le_trans ha hab
  apply le_antisymm
  · -- intInv a b + intInv b c ≤ intInv a c
    -- First fix Q : Partition b c, show intInv a b + lowerSum Q ≤ intInv a c
    have h1 : ∀ Q : Partition b c, intInv a b ≤ intInv a c - Partition.lowerSum Q := by
      intro Q
      apply sSup_le ⟨Partition.lowerSum (Partition.single a b hab), Partition.single a b hab, rfl⟩
      rintro y ⟨P, rfl⟩
      have hle : Partition.lowerSum P + Partition.lowerSum Q ≤ intInv a c := by
        rw [← Partition.lowerSum_append]
        exact intInv_ge_lower ha (Partition.append P Q)
      have := add_le_add_right hle (-Partition.lowerSum Q)
      rw [add_assoc, add_neg_cancel, add_zero] at this
      exact this
    have h2 : intInv b c ≤ intInv a c - intInv a b := by
      apply sSup_le ⟨Partition.lowerSum (Partition.single b c hbc), Partition.single b c hbc, rfl⟩
      rintro y ⟨Q, rfl⟩
      have := add_le_add_right (h1 Q) (Partition.lowerSum Q - intInv a b)
      have hL : intInv a b + (Partition.lowerSum Q - intInv a b) = Partition.lowerSum Q := by
        rw [sub_eq_add_neg, add_comm (Partition.lowerSum Q), ← add_assoc, add_neg_cancel, zero_add]
      have hR : (intInv a c - Partition.lowerSum Q) + (Partition.lowerSum Q - intInv a b) =
                intInv a c - intInv a b := by
        simp only [sub_eq_add_neg]
        rw [add_assoc, ← add_assoc (-Partition.lowerSum Q), add_comm (-Partition.lowerSum Q),
            add_neg_cancel, zero_add]
      rw [hL, hR] at this; exact this
    have := add_le_add_left h2 (intInv a b)
    have hR : intInv a b + (intInv a c - intInv a b) = intInv a c := by
      rw [sub_eq_add_neg, add_comm (intInv a c), ← add_assoc, add_neg_cancel, zero_add]
    rw [hR] at this; exact this
  · -- intInv a c ≤ intInv a b + intInv b c
    apply sSup_le ⟨Partition.lowerSum (Partition.single a c (le_trans hab hbc)),
                   Partition.single a c (le_trans hab hbc), rfl⟩
    rintro y ⟨P, rfl⟩
    let sp := Partition.splitAt P b hab hbc
    exact le_trans (Partition.lowerSum_le_splitAt ha P b hab hbc)
      (add_le_add (intInv_ge_lower ha sp.1) (intInv_ge_lower hb sp.2))

theorem intInv_recip {x : R} (hx : 1 ≤ x) : intInv 1 x = intInv (inv x) 1 := by
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hinv_pos : 0 < inv x := inv_pos hx_pos
  have hbound : ∀ k : Nat,
      intInv 1 x ≤ (1 + (x - 1) * inv (ofNat (k + 1))) * intInv (inv x) 1 ∧
      intInv (inv x) 1 ≤ (1 + (x - 1) * inv (ofNat (k + 1))) * intInv 1 x := by
    intro k
    let d := (x - 1) * inv (ofNat (k + 1))
    have hd : 0 ≤ d := mul_nonneg (sub_nonneg.mpr hx) (inv_pos (ofNat_pos k)).1
    have hend : 1 + ofNat (k + 1) * d = x := by
      dsimp only [d]
      rw [← mul_assoc, mul_comm (ofNat (k + 1)) (x - 1), mul_assoc (x - 1),
          mul_inv_cancel (Ne.symm (ofNat_pos k).2), mul_one,
          sub_eq_add_neg, add_comm x, ← add_assoc, add_neg_cancel, zero_add]
    let P : Partition 1 x := Partition.castRight hend (Partition.uniformAux 1 d hd k)
    have hmesh : Partition.meshLe d P :=
      (Partition.meshLe_castRight hend _).mpr (Partition.uniformAux_meshLe 1 d hd k)
    have hrec := Partition.recip_both_bounds (le_refl 1) P d hd hmesh
    have h1d_nn : 0 ≤ 1 + d := by
      have := add_le_add_left hd 1; rw [add_zero] at this; exact le_trans zero_lt_one.1 this
    have hinv1 : inv (1 : R) = 1 := by
      have h := mul_inv_cancel (Ne.symm zero_lt_one.2); rw [one_mul] at h; exact h
    have hR_ge : Partition.lowerSum (Partition.recip zero_lt_one P) ≤ intInv (inv x) 1 := by
      have h := intInv_ge_lower hinv_pos.1 (Partition.recip zero_lt_one P)
      have heq : intInv (inv x) (inv 1) = intInv (inv x) 1 := congrArg (intInv (inv x)) hinv1
      exact heq ▸ h
    have hR_le : intInv (inv x) 1 ≤ Partition.upperSum (Partition.recip zero_lt_one P) := by
      have h := intInv_le_upper hinv_pos.1 (Partition.recip zero_lt_one P)
      have heq : intInv (inv x) (inv 1) = intInv (inv x) 1 := congrArg (intInv (inv x)) hinv1
      exact heq ▸ h
    constructor
    · exact le_trans (intInv_le_upper zero_lt_one.1 P)
        (le_trans hrec.1 (mul_le_mul_of_nonneg_left hR_ge h1d_nn))
    · exact le_trans hR_le
        (le_trans hrec.2 (mul_le_mul_of_nonneg_left (intInv_ge_lower zero_lt_one.1 P) h1d_nn))
  have hle_of_mul : ∀ A B : R, 0 ≤ B → (∀ k : Nat, A ≤ (1 + (x - 1) * inv (ofNat (k + 1))) * B) → A ≤ B := by
    intro A B hB hall
    apply Classical.byContradiction
    intro hnot
    have hdiff : 0 < A - B := sub_pos.mpr (lt_of_not_le hnot)
    have hden : 0 < (x - 1) * B + 1 :=
      lt_of_lt_of_le zero_lt_one (by
        have := add_le_add_right (mul_nonneg (sub_nonneg.mpr hx) hB) 1; rw [zero_add] at this; exact this)
    obtain ⟨k, hk⟩ := exists_inv_nat_lt (mul_pos hdiff (inv_pos hden))
    have h1 := hall k
    rw [right_distrib, one_mul] at h1
    have h2 : A - B ≤ (x - 1) * inv (ofNat (k + 1)) * B := by
      have := add_le_add_right h1 (-B)
      rw [add_comm B, add_assoc, add_neg_cancel, add_zero] at this; exact this
    have h3 : (x - 1) * inv (ofNat (k + 1)) * B < A - B := by
      have hmul := mul_lt_mul_of_pos_right hk hden
      rw [mul_assoc, mul_comm (inv ((x - 1) * B + 1)), mul_inv_cancel (Ne.symm hden.2), mul_one] at hmul
      have hle_den : (x - 1) * B ≤ (x - 1) * B + 1 := by
        have := add_le_add_left zero_lt_one.1 ((x - 1) * B); rw [add_zero] at this; exact this
      have h4 : (x - 1) * inv (ofNat (k + 1)) * B = inv (ofNat (k + 1)) * ((x - 1) * B) := by
        rw [mul_comm (x - 1), mul_assoc]
      rw [h4]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hle_den (inv_pos (ofNat_pos k)).1) hmul
    exact not_le_of_lt h3 h2
  have hinv_le1 : inv x ≤ 1 := by
    have := inv_le_inv zero_lt_one hx
    have hinv1 : inv (1 : R) = 1 := by
      have h := mul_inv_cancel (Ne.symm zero_lt_one.2); rw [one_mul] at h; exact h
    rw [hinv1] at this; exact this
  exact le_antisymm
    (hle_of_mul _ _ (intInv_nonneg hinv_pos.1 hinv_le1) (fun k => (hbound k).1))
    (hle_of_mul _ _ (intInv_nonneg zero_lt_one.1 hx) (fun k => (hbound k).2))

/-- `arctan x = ∫_0^x du / (1 + u^2)` for `x ≥ 0`. -/
noncomputable def arctan (x : R) : R := intInv 0 x

/-- `pi = 4 * arctan 1 = 4 * ∫_0^1 du / (1 + u^2)`. -/
noncomputable def pi : R := ofNat 4 * arctan 1

theorem arctan_zero : arctan 0 = 0 := by
  apply le_antisymm
  · have := intInv_le_single (le_refl 0) (le_refl 0)
    rw [sub_eq_add_neg, add_neg_cancel, zero_mul] at this; exact this
  · exact intInv_nonneg (le_refl 0) (le_refl 0)

theorem arctan_nonneg {x : R} (hx : 0 ≤ x) : 0 ≤ arctan x :=
  intInv_nonneg (le_refl 0) hx

theorem arctan_sub_eq {u v : R} (hu : 0 ≤ u) (huv : u ≤ v) :
    arctan v - arctan u = intInv u v := by
  have h := intInv_add (le_refl 0) hu huv
  have h2 := congrArg (· + -arctan u) h.symm
  unfold arctan at h2 ⊢
  rw [add_comm (intInv 0 u), add_assoc, add_neg_cancel, add_zero] at h2
  exact h2

theorem arctan_sub_ge {u v : R} (hu : 0 ≤ u) (huv : u ≤ v) :
    (v - u) * invOnePlusSq v ≤ arctan v - arctan u := by
  rw [arctan_sub_eq hu huv]; exact intInv_ge_single hu huv

theorem arctan_sub_le {u v : R} (hu : 0 ≤ u) (huv : u ≤ v) :
    arctan v - arctan u ≤ (v - u) * invOnePlusSq u := by
  rw [arctan_sub_eq hu huv]; exact intInv_le_single hu huv

theorem arctan_mono {u v : R} (hu : 0 ≤ u) (huv : u ≤ v) : arctan u ≤ arctan v := by
  have h := sub_nonneg.mp (le_trans (mul_nonneg (sub_nonneg.mpr huv) (invOnePlusSq_pos v).1)
                                    (arctan_sub_ge hu huv))
  exact h

theorem arctan_le_self {x : R} (hx : 0 ≤ x) : arctan x ≤ x := by
  have h := intInv_le_single (le_refl 0) hx
  have h0 : x - 0 = x := by rw [sub_eq_add_neg, neg_zero, add_zero]
  have h1 : invOnePlusSq 0 = 1 := by
    unfold invOnePlusSq; rw [mul_zero, add_zero]
    have := mul_inv_cancel (Ne.symm zero_lt_one.2); rw [one_mul] at this; exact this
  rw [h0, h1, mul_one] at h; exact h

theorem arctan_add_arctan_inv {x : R} (hx : 0 < x) :
    arctan x + arctan (inv x) = ofNat 2 * arctan 1 := by
  have h2a : ofNat 2 * arctan 1 = arctan 1 + arctan 1 := by
    have h2 : ofNat 2 = 1 + 1 := ofNat_add 1 1
    rw [h2, right_distrib, one_mul]
  rw [h2a]
  have hcase : ∀ y : R, 1 ≤ y → arctan y + arctan (inv y) = arctan 1 + arctan 1 := by
    intro y hy
    have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_one hy
    have hinv_le1 : inv y ≤ 1 := by
      have := inv_le_inv zero_lt_one hy
      have hinv1 : inv (1 : R) = 1 := by
        have h := mul_inv_cancel (Ne.symm zero_lt_one.2); rw [one_mul] at h; exact h
      rw [hinv1] at this; exact this
    unfold arctan
    rw [← intInv_add (le_refl 0) zero_lt_one.1 hy,
        intInv_recip hy, add_assoc, add_comm (intInv (inv y) 1),
        intInv_add (le_refl 0) (inv_pos hy_pos).1 hinv_le1]
  rcases le_total 1 x with h1x | hx1
  · exact hcase x h1x
  · have h1inv : 1 ≤ inv x := by
      have := inv_le_inv hx hx1
      have hinv1 : inv (1 : R) = 1 := by
        have h := mul_inv_cancel (Ne.symm zero_lt_one.2); rw [one_mul] at h; exact h
      rw [hinv1] at this; exact this
    have hinv_inv : inv (inv x) = x := by
      have h1 : inv x * x = 1 := by rw [mul_comm]; exact mul_inv_cancel (Ne.symm hx.2)
      have h2 := congrArg (inv (inv x) * ·) h1
      rw [← mul_assoc, mul_comm (inv (inv x)), mul_inv_cancel (Ne.symm (inv_pos hx).2),
          one_mul, mul_one] at h2
      exact h2.symm
    rw [add_comm, ← hinv_inv]
    have := hcase (inv x) h1inv
    rw [hinv_inv] at this
    rw [hinv_inv]
    exact this

theorem two_mul_arctan_add_inv {x : R} (hx : 0 < x) :
    ofNat 2 * arctan x + ofNat 2 * arctan (inv x) = pi := by
  rw [← left_distrib, arctan_add_arctan_inv hx, ← mul_assoc]
  unfold pi
  rw [← ofNat_mul]

theorem two_mul_arctan_le_pi {x : R} (hx : 0 ≤ x) : ofNat 2 * arctan x ≤ pi := by
  by_cases hx0 : x = 0
  · subst hx0; rw [arctan_zero, mul_zero]
    unfold pi
    exact mul_nonneg (ofNat_pos 3).1 (arctan_nonneg zero_lt_one.1)
  · have hxpos : 0 < x := ⟨hx, Ne.symm hx0⟩
    rw [← two_mul_arctan_add_inv hxpos]
    have hnn := mul_nonneg (ofNat_pos 1).1 (arctan_nonneg (inv_pos hxpos).1)
    have := add_le_add_left hnn (ofNat 2 * arctan x); rw [add_zero] at this; exact this

theorem two_le_pi : ofNat 2 ≤ pi := by
  unfold pi arctan
  have hge := intInv_ge_single (le_refl 0) zero_lt_one.1
  have h10 : (1 : R) - 0 = 1 := by rw [sub_eq_add_neg, neg_zero, add_zero]
  have h11 : invOnePlusSq 1 = inv (ofNat 2) := by
    unfold invOnePlusSq; rw [mul_one]
    have : (1 : R) + 1 = ofNat 2 := (ofNat_add 1 1).symm
    rw [this]
  rw [h10, h11, one_mul] at hge
  have hmul := mul_le_mul_of_nonneg_left hge (ofNat_pos 3).1
  have h42 : ofNat 4 * inv (ofNat 2) = ofNat 2 := by
    have h4 : ofNat 4 = ofNat 2 * ofNat 2 := ofNat_mul 2 2
    rw [h4, mul_assoc, mul_inv_cancel (Ne.symm (ofNat_pos 1).2), mul_one]
  rw [h42] at hmul; exact hmul

theorem pi_pos : 0 < pi := lt_of_lt_of_le (ofNat_pos 1) two_le_pi

/-! ## Section 4: Schur's Test and Hilbert's Inequality -/

/-- Auxiliary kernel `f_a(t) = sqrt(a) / ((a + t) * sqrt(t))` for `a > 0, t > 0`. -/
noncomputable def schurKern (a t : R) : R := sqrt a * inv ((a + t) * sqrt t)

theorem schurKern_nonneg {a t : R} (ha : 0 < a) (ht : 0 < t) : 0 ≤ schurKern a t := by
  unfold schurKern
  have hden : 0 < (a + t) * sqrt t :=
    mul_pos (lt_trans ha (by have := add_lt_add_left ht a; rw [add_zero] at this; exact this)) (sqrt_pos ht)
  exact mul_nonneg (sqrt_pos ha).1 (inv_pos hden).1

theorem schurKern_midpoint_convex {a m h : R} (ha : 0 < a) (hh : 0 < h) (hm : h < m) :
    ofNat 2 * schurKern a m ≤ schurKern a (m - h) + schurKern a (m + h) := by
  have hm_pos : 0 < m := lt_trans hh hm
  have hmh_pos : 0 < m - h := sub_pos.mpr hm
  have hmph_pos : 0 < m + h := lt_trans hm_pos (by have := add_lt_add_left hh m; rw [add_zero] at this; exact this)
  have ham_pos : 0 < a + m := lt_trans ha (by have := add_lt_add_left hm_pos a; rw [add_zero] at this; exact this)
  have hamh_pos : 0 < a + (m - h) := lt_trans ha (by have := add_lt_add_left hmh_pos a; rw [add_zero] at this; exact this)
  have hamph_pos : 0 < a + (m + h) := lt_trans ha (by have := add_lt_add_left hmph_pos a; rw [add_zero] at this; exact this)
  -- Step 1: g(t) = inv(a + t) is decreasing and midpoint-convex
  let g1 := inv (a + (m - h))
  let g2 := inv (a + (m + h))
  let gm := inv (a + m)
  have hg_dec : g2 ≤ g1 := by
    apply inv_le_inv hamh_pos
    apply add_le_add_left
    have hmh_le : m - h ≤ m := by
      have := add_le_add_left (neg_le_neg hh.1) m; rw [neg_zero, add_zero] at this; exact this
    have hm_le : m ≤ m + h := by
      have := add_le_add_left hh.1 m; rw [add_zero] at this; exact this
    exact le_trans hmh_le hm_le
  have hg_conv : ofNat 2 * gm ≤ g1 + g2 := by
    have hden_pos : 0 < (a + (m - h)) * (a + (m + h)) := mul_pos hamh_pos hamph_pos
    have hsum_num : (a + (m + h)) + (a + (m - h)) = ofNat 2 * (a + m) := by
      have h2 : ofNat 2 = 1 + 1 := ofNat_add 1 1
      rw [h2, right_distrib, one_mul, sub_eq_add_neg, ← add_assoc a m h, ← add_assoc a m (-h)]
      rw [add_assoc (a + m) h, ← add_assoc h (a + m), add_comm h (a + m),
          add_assoc (a + m) h, add_neg_cancel, add_zero]
    have hprod_le : (a + (m - h)) * (a + (m + h)) ≤ (a + m) * (a + m) := by
      have hid : (a + (m - h)) * (a + (m + h)) = (a + m) * (a + m) - h * h := by
        have hL : a + (m - h) = (a + m) - h := by rw [sub_eq_add_neg, sub_eq_add_neg, add_assoc]
        have hR : a + (m + h) = (a + m) + h := by rw [add_assoc]
        have hdiffsq : ∀ u v : R, (u - v) * (u + v) = u * u - v * v := fun u v => by
          rw [sub_eq_add_neg, right_distrib, left_distrib, neg_mul, left_distrib, neg_add,
              mul_comm v u, add_assoc, ← add_assoc (u * v), add_neg_cancel, zero_add, ← sub_eq_add_neg]
        rw [hL, hR]; exact hdiffsq (a + m) h
      rw [hid]
      have := add_le_add_left (neg_le_neg (sq_nonneg h)) ((a + m) * (a + m))
      rw [neg_zero, add_zero] at this; exact this
    have hmul : ofNat 2 * ((a + (m - h)) * (a + (m + h))) ≤ ofNat 2 * ((a + m) * (a + m)) :=
      mul_le_mul_of_nonneg_left hprod_le (ofNat_pos 1).1
    have hdiv := mul_le_mul_of_nonneg_right hmul (inv_pos (mul_pos ham_pos hden_pos)).1
    -- Rewrite both sides
    have hLHS : ofNat 2 * ((a + (m - h)) * (a + (m + h))) * inv ((a + m) * ((a + (m - h)) * (a + (m + h)))) =
                ofNat 2 * gm := by
      have hinv_mul : ∀ x y : R, 0 < x → 0 < y → inv (x * y) = inv x * inv y := by
        intro x y hx hy
        have h1 : (x * y) * (inv x * inv y) = 1 := by
          rw [mul_assoc, ← mul_assoc y (inv x), mul_comm y (inv x), mul_assoc (inv x),
              mul_inv_cancel (Ne.symm hy.2), mul_one, mul_inv_cancel (Ne.symm hx.2)]
        have h2 := congrArg (inv (x * y) * ·) h1
        rw [← mul_assoc, mul_comm (inv (x * y)), mul_inv_cancel (Ne.symm (mul_pos hx hy).2),
            one_mul, mul_one] at h2
        exact h2.symm
      rw [hinv_mul _ _ ham_pos hden_pos, mul_assoc (ofNat 2),
          mul_comm (inv (a + m)) (inv _), ← mul_assoc ((a + (m - h)) * (a + (m + h))),
          mul_inv_cancel (Ne.symm hden_pos.2), one_mul]
    have hRHS : ofNat 2 * ((a + m) * (a + m)) * inv ((a + m) * ((a + (m - h)) * (a + (m + h)))) = g1 + g2 := by
      have hinv_mul : ∀ x y : R, 0 < x → 0 < y → inv (x * y) = inv x * inv y := by
        intro x y hx hy
        have h1 : (x * y) * (inv x * inv y) = 1 := by
          rw [mul_assoc, ← mul_assoc y (inv x), mul_comm y (inv x), mul_assoc (inv x),
              mul_inv_cancel (Ne.symm hy.2), mul_one, mul_inv_cancel (Ne.symm hx.2)]
        have h2 := congrArg (inv (x * y) * ·) h1
        rw [← mul_assoc, mul_comm (inv (x * y)), mul_inv_cancel (Ne.symm (mul_pos hx hy).2),
            one_mul, mul_one] at h2
        exact h2.symm
      rw [hinv_mul _ _ ham_pos hden_pos, hinv_mul _ _ hamh_pos hamph_pos]
      rw [← mul_assoc (ofNat 2) (a + m) (a + m), mul_assoc (ofNat 2 * (a + m)),
          ← mul_assoc (a + m) (inv (a + m)), mul_inv_cancel (Ne.symm ham_pos.2), one_mul,
          ← hsum_num, right_distrib]
      have ht1 : (a + (m + h)) * (g1 * g2) = g1 := by
        dsimp only [g2]; rw [mul_comm g1, ← mul_assoc, mul_inv_cancel (Ne.symm hamph_pos.2), one_mul]
      have ht2 : (a + (m - h)) * (g1 * g2) = g2 := by
        dsimp only [g1]; rw [← mul_assoc, mul_inv_cancel (Ne.symm hamh_pos.2), one_mul]
      rw [ht1, ht2]
    rw [hLHS, hRHS] at hdiv; exact hdiv
  -- Step 2: r(t) = inv(sqrt t) is decreasing and midpoint-convex
  let r1 := inv (sqrt (m - h))
  let r2 := inv (sqrt (m + h))
  let rm := inv (sqrt m)
  have hr_dec : r2 ≤ r1 := by
    apply inv_le_inv (sqrt_pos hmh_pos) (sqrt_le_sqrt _)
    have hmh_le : m - h ≤ m := by
      have := add_le_add_left (neg_le_neg hh.1) m; rw [neg_zero, add_zero] at this; exact this
    have hm_le : m ≤ m + h := by
      have := add_le_add_left hh.1 m; rw [add_zero] at this; exact this
    exact le_trans hmh_le hm_le
  have hr_conv : ofNat 2 * rm ≤ r1 + r2 := by
    -- By AM-GM: (r1 - r2)^2 ≥ 0 → (r1 + r2)^2 ≥ 4 * r1 * r2 = 4 / sqrt(m^2 - h^2) ≥ 4 / m = (2 * rm)^2!
    have h4 : ofNat 4 * (r1 * r2) ≤ (r1 + r2) * (r1 + r2) := by
      have hsq : 0 ≤ (r1 - r2) * (r1 - r2) := sq_nonneg _
      have hid : (r1 + r2) * (r1 + r2) - ofNat 4 * (r1 * r2) = (r1 - r2) * (r1 - r2) := by
        have h4eq : ofNat 4 = 1 + 1 + 1 + 1 := by
          change ofNat 4 = ofNat 1 + ofNat 1 + ofNat 1 + ofNat 1
          rw [← ofNat_add, ← ofNat_add, ← ofNat_add]
        simp only [sub_eq_add_neg, left_distrib, right_distrib, neg_mul, mul_neg, neg_neg, h4eq, one_mul, neg_add]
        rw [mul_comm r2 r1]
        -- Group r1*r1, r2*r2, and the four r1*r2 terms
        have hc : (r1 * r1 + r1 * r2 + (r1 * r2 + r2 * r2)) +
                  (-(r1 * r2) + -(r1 * r2) + -(r1 * r2) + -(r1 * r2)) =
                  (r1 * r1 + -(r1 * r2)) + (-(r1 * r2) + r2 * r2) := by
          let x := r1 * r1; let y := r1 * r2; let z := r2 * r2
          change (x + y + (y + z)) + (-y + -y + -y + -y) = (x + -y) + (-y + z)
          have h1 : x + y + (y + z) = (x + z) + (y + y) := by
            rw [add_assoc x y, ← add_assoc y y z, add_comm (y + y) z, ← add_assoc]
          have h2 : (-y + -y + -y + -y) = (-y + -y) + (-y + -y) := by rw [add_assoc (-y + -y)]
          rw [h1, h2, add_assoc (x + z), ← add_assoc (y + y) (-y + -y)]
          have hcan : (y + y) + (-y + -y) = 0 := by
            rw [add_assoc y y, ← add_assoc y (-y), add_neg_cancel, zero_add, add_neg_cancel]
          rw [hcan, zero_add, add_assoc x (-y), ← add_assoc (-y) (-y) z,
              add_comm (-y + -y) z, add_assoc x z]
        exact hc
      exact sub_nonneg.mp (hid.symm ▸ hsq)
    have hprod_ge : rm * rm ≤ r1 * r2 := by
      have hsq_le : (m - h) * (m + h) ≤ m * m := by
        have hid : (m - h) * (m + h) = m * m - h * h := by
          rw [sub_eq_add_neg, right_distrib, left_distrib, left_distrib, neg_mul, neg_mul,
              mul_comm h m, add_assoc, ← add_assoc (m * h), add_neg_cancel, zero_add]; rfl
        rw [hid]
        have := add_le_add_left (neg_le_neg (sq_nonneg h)) (m * m)
        rw [neg_zero, add_zero] at this; exact this
      have hsqrt_le : sqrt (m - h) * sqrt (m + h) ≤ sqrt m * sqrt m := by
        rw [← sqrt_mul hmh_pos.1 hmph_pos.1, sqrt_mul_sqrt hm_pos.1]
        have := sqrt_le_sqrt hsq_le
        rw [sqrt_sq hm_pos.1] at this; exact this
      have hinv_mul : ∀ x y : R, 0 < x → 0 < y → inv x * inv y = inv (x * y) := by
        intro x y hx hy
        have h1 : (x * y) * (inv x * inv y) = 1 := by
          rw [mul_assoc, ← mul_assoc y (inv x), mul_comm y (inv x), mul_assoc (inv x),
              mul_inv_cancel (Ne.symm hy.2), mul_one, mul_inv_cancel (Ne.symm hx.2)]
        have h2 := congrArg (inv (x * y) * ·) h1
        rw [← mul_assoc, mul_comm (inv (x * y)), mul_inv_cancel (Ne.symm (mul_pos hx hy).2),
            one_mul, mul_one] at h2
        exact h2
      dsimp only [rm, r1, r2]
      rw [hinv_mul _ _ (sqrt_pos hm_pos) (sqrt_pos hm_pos),
          hinv_mul _ _ (sqrt_pos hmh_pos) (sqrt_pos hmph_pos)]
      exact inv_le_inv (mul_pos (sqrt_pos hmh_pos) (sqrt_pos hmph_pos)) hsqrt_le
    have hsq_final : (ofNat 2 * rm) * (ofNat 2 * rm) ≤ (r1 + r2) * (r1 + r2) := by
      have h22 : (ofNat 2 * rm) * (ofNat 2 * rm) = ofNat 4 * (rm * rm) := by
        have h4 : ofNat 4 = ofNat 2 * ofNat 2 := ofNat_mul 2 2
        rw [h4, mul_assoc, ← mul_assoc rm (ofNat 2), mul_comm rm (ofNat 2),
            mul_assoc (ofNat 2), ← mul_assoc]
      rw [h22]
      exact le_trans (mul_le_mul_of_nonneg_left hprod_ge (ofNat_pos 3).1) h4
    have hnn1 : 0 ≤ ofNat 2 * rm := mul_nonneg (ofNat_pos 1).1 (inv_pos (sqrt_pos hm_pos)).1
    have hnn2 : 0 ≤ r1 + r2 := by
      have := add_le_add (inv_pos (sqrt_pos hmh_pos)).1 (inv_pos (sqrt_pos hmph_pos)).1
      rw [add_zero] at this; exact this
    have := sqrt_le_sqrt hsq_final
    rw [sqrt_sq hnn1, sqrt_sq hnn2] at this
    exact this
  -- Step 3: Chebyshev inequality: (g1 - g2) * (r1 - r2) ≥ 0
  have hcheb : (g1 + g2) * (r1 + r2) ≤ ofNat 2 * (g1 * r1 + g2 * r2) := by
    have hnn : 0 ≤ (g1 - g2) * (r1 - r2) := mul_nonneg (sub_nonneg.mpr hg_dec) (sub_nonneg.mpr hr_dec)
    have hid : ofNat 2 * (g1 * r1 + g2 * r2) - (g1 + g2) * (r1 + r2) = (g1 - g2) * (r1 - r2) := by
      have h2 : ofNat 2 = 1 + 1 := ofNat_add 1 1
      let a1 := g1 * r1; let a2 := g1 * r2; let b1 := g2 * r1; let b2 := g2 * r2
      have hLHS : ofNat 2 * (g1 * r1 + g2 * r2) = (a1 + b2) + (a1 + b2) := by
        rw [h2, right_distrib, one_mul]
      have hMID : (g1 + g2) * (r1 + r2) = (a1 + b2) + (a2 + b1) := by
        rw [right_distrib, left_distrib, left_distrib]
        change (a1 + a2) + (b1 + b2) = (a1 + b2) + (a2 + b1)
        rw [add_assoc a1 a2, ← add_assoc a2 b1 b2, add_comm (a2 + b1) b2, ← add_assoc]
      have hRHS : (g1 - g2) * (r1 - r2) = (a1 + b2) - (a2 + b1) := by
        simp only [sub_eq_add_neg, right_distrib, left_distrib, neg_mul, mul_neg, neg_neg, neg_add]
        change (a1 + -b1) + (-a2 + b2) = (a1 + b2) + (-a2 + -b1)
        rw [add_assoc a1 (-b1), ← add_assoc (-b1) (-a2) b2, add_comm (-b1 + -a2) b2,
            add_comm (-b1) (-a2), ← add_assoc]
      rw [hLHS, hMID, hRHS, sub_eq_add_neg, neg_add, add_assoc (a1 + b2),
          ← add_assoc (a1 + b2) (-(a1 + b2)), add_neg_cancel, zero_add, ← sub_eq_add_neg]
    exact sub_nonneg.mp (hid.symm ▸ hnn)
  -- Combine Steps 1, 2, 3: 4 * gm * rm ≤ (2 gm)(2 rm) ≤ (g1 + g2)(r1 + r2) ≤ 2 (g1 r1 + g2 r2)
  have hcomb : ofNat 2 * (ofNat 2 * (gm * rm)) ≤ ofNat 2 * (g1 * r1 + g2 * r2) := by
    have h1 : (ofNat 2 * gm) * (ofNat 2 * rm) ≤ (g1 + g2) * (r1 + r2) :=
      le_trans (mul_le_mul_of_nonneg_right hg_conv (mul_nonneg (ofNat_pos 1).1 (inv_pos (sqrt_pos hm_pos)).1))
               (mul_le_mul_of_nonneg_left hr_conv (by
                 have := add_le_add (inv_pos hamh_pos).1 (inv_pos hamph_pos).1; rw [add_zero] at this; exact this))
    have h2 : ofNat 2 * (ofNat 2 * (gm * rm)) = (ofNat 2 * gm) * (ofNat 2 * rm) := by
      rw [mul_assoc (ofNat 2), ← mul_assoc (ofNat 2) gm, mul_comm (ofNat 2) gm,
          mul_assoc gm (ofNat 2), ← mul_assoc]
    rw [h2]; exact le_trans h1 hcheb
  -- Divide by 2 and multiply by sqrt a
  have hdiv2 : ofNat 2 * (gm * rm) ≤ g1 * r1 + g2 * r2 := by
    have h2pos : (0 : R) < ofNat 2 := ofNat_pos 1
    have h := mul_le_mul_of_nonneg_left hcomb (inv_pos h2pos).1
    rw [← mul_assoc (inv (ofNat 2)), ← mul_assoc (inv (ofNat 2)),
        mul_comm (inv (ofNat 2)) (ofNat 2),
        mul_inv_cancel (Ne.symm h2pos.2), one_mul, one_mul] at h
    exact h
  have hinv_mul : ∀ x y : R, 0 < x → 0 < y → inv (x * y) = inv x * inv y := by
    intro x y hx hy
    have h1 : (x * y) * (inv x * inv y) = 1 := by
      rw [mul_assoc, ← mul_assoc y (inv x), mul_comm y (inv x), mul_assoc (inv x),
          mul_inv_cancel (Ne.symm hy.2), mul_one, mul_inv_cancel (Ne.symm hx.2)]
    have h2 := congrArg (inv (x * y) * ·) h1
    rw [← mul_assoc, mul_comm (inv (x * y)), mul_inv_cancel (Ne.symm (mul_pos hx hy).2),
        one_mul, mul_one] at h2
    exact h2.symm
  have hmul_a := mul_le_mul_of_nonneg_left hdiv2 (sqrt_pos ha).1
  unfold schurKern
  rw [hinv_mul _ _ ham_pos (sqrt_pos hm_pos),
      hinv_mul _ _ hamh_pos (sqrt_pos hmh_pos),
      hinv_mul _ _ hamph_pos (sqrt_pos hmph_pos)]
  rw [left_distrib, ← mul_assoc, mul_comm (sqrt a) (ofNat 2), mul_assoc (ofNat 2)] at hmul_a
  exact hmul_a

/-- One-step telescoping bound: `f_a(t1) * (t1 - t0) ≤ 2 * (arctan(sqrt(t1/a)) - arctan(sqrt(t0/a)))`. -/
theorem schurKern_step_le_arctan {a t0 t1 : R} (ha : 0 < a) (ht0 : 0 ≤ t0) (ht1 : 0 < t1) (hle : t0 ≤ t1) :
    schurKern a t1 * (t1 - t0) ≤ ofNat 2 * (arctan (sqrt (t1 * inv a)) - arctan (sqrt (t0 * inv a))) := by
  let w0 := sqrt (t0 * inv a)
  let w1 := sqrt (t1 * inv a)
  have hw0_nn : 0 ≤ w0 := sqrt_nonneg _
  have hw1_pos : 0 < w1 := sqrt_pos (mul_pos ht1 (inv_pos ha))
  have hw0_le_w1 : w0 ≤ w1 := sqrt_le_sqrt (mul_le_mul_of_nonneg_right hle (inv_pos ha).1)
  have h1 : (w1 - w0) * invOnePlusSq w1 ≤ arctan w1 - arctan w0 := arctan_sub_ge hw0_nn hw0_le_w1
  have h2 : ofNat 2 * ((w1 - w0) * invOnePlusSq w1) ≤ ofNat 2 * (arctan w1 - arctan w0) :=
    mul_le_mul_of_nonneg_left h1 (ofNat_pos 1).1
  -- Show schurKern a t1 * (t1 - t0) = ((w1 + w0) * inv w1) * ((w1 - w0) * invOnePlusSq w1)
  have ht0_eq : t0 = a * (w0 * w0) := by
    dsimp only [w0]; rw [sqrt_mul_sqrt (mul_nonneg ht0 (inv_pos ha).1),
                         mul_comm t0, ← mul_assoc, mul_inv_cancel (Ne.symm ha.2), one_mul]
  have ht1_eq : t1 = a * (w1 * w1) := by
    dsimp only [w1]; rw [sqrt_mul_sqrt (mul_nonneg ht1.1 (inv_pos ha).1),
                         mul_comm t1, ← mul_assoc, mul_inv_cancel (Ne.symm ha.2), one_mul]
  have hsqrt_t1 : sqrt t1 = sqrt a * w1 := by
    rw [ht1_eq, sqrt_mul ha.1 (sq_nonneg w1), sqrt_sq hw1_pos.1]
  have hdiff_t : t1 - t0 = a * ((w1 + w0) * (w1 - w0)) := by
    rw [ht1_eq, ht0_eq, sub_eq_add_neg, ← mul_neg, ← left_distrib]
    congr 1
    rw [sub_eq_add_neg, left_distrib, right_distrib, right_distrib, mul_neg, mul_neg,
        mul_comm w0 w1, add_assoc (w1 * w1), ← add_assoc (w1 * w0), add_neg_cancel, zero_add]
  have hat1 : a + t1 = a * (1 + w1 * w1) := by
    conv => lhs; rw [ht1_eq]
    rw [left_distrib, mul_one]
  have hLHS : schurKern a t1 * (t1 - t0) = ((w1 + w0) * inv w1) * ((w1 - w0) * invOnePlusSq w1) := by
    unfold schurKern invOnePlusSq
    rw [hat1, hsqrt_t1, hdiff_t]
    have hden_eq : a * (1 + w1 * w1) * (sqrt a * w1) = (a * sqrt a) * ((1 + w1 * w1) * w1) := by
      rw [mul_assoc a, ← mul_assoc (1 + w1 * w1) (sqrt a), mul_comm (1 + w1 * w1) (sqrt a),
          mul_assoc (sqrt a), ← mul_assoc]
    rw [hden_eq]
    have hinv_mul : ∀ x y : R, 0 < x → 0 < y → inv (x * y) = inv x * inv y := by
      intro x y hx hy
      have h1' : (x * y) * (inv x * inv y) = 1 := by
        rw [mul_assoc, ← mul_assoc y (inv x), mul_comm y (inv x), mul_assoc (inv x),
            mul_inv_cancel (Ne.symm hy.2), mul_one, mul_inv_cancel (Ne.symm hx.2)]
      have h2' := congrArg (inv (x * y) * ·) h1'
      rw [← mul_assoc, mul_comm (inv (x * y)), mul_inv_cancel (Ne.symm (mul_pos hx hy).2),
          one_mul, mul_one] at h2'
      exact h2'.symm
    have ha_sa : 0 < a * sqrt a := mul_pos ha (sqrt_pos ha)
    have h1w : 0 < (1 + w1 * w1) * w1 := mul_pos (one_plus_sq_pos w1) hw1_pos
    rw [hinv_mul _ _ ha_sa h1w, hinv_mul _ _ ha (sqrt_pos ha),
        hinv_mul _ _ (one_plus_sq_pos w1) hw1_pos]
    -- Cancel sqrt a with inv (sqrt a) and a with inv a!
    have hca : sqrt a * (inv a * inv (sqrt a)) = inv a := by
      rw [mul_comm (inv a), ← mul_assoc, mul_inv_cancel (Ne.symm (sqrt_pos ha).2), one_mul]
    rw [← mul_assoc (sqrt a), hca]
    -- Now: inv a * (inv (1 + w1*w1) * inv w1) * (a * ((w1 + w0) * (w1 - w0)))
    have hca2 : inv a * (inv (1 + w1 * w1) * inv w1) * (a * ((w1 + w0) * (w1 - w0))) =
                ((w1 + w0) * inv w1) * ((w1 - w0) * inv (1 + w1 * w1)) := by
      have h1' : inv a * (inv (1 + w1 * w1) * inv w1) * (a * ((w1 + w0) * (w1 - w0))) =
                 (inv a * a) * ((inv (1 + w1 * w1) * inv w1) * ((w1 + w0) * (w1 - w0))) := by
        rw [mul_assoc (inv a), ← mul_assoc (inv (1 + w1 * w1) * inv w1) a,
            mul_comm (inv (1 + w1 * w1) * inv w1) a, mul_assoc a, ← mul_assoc]
      rw [h1', mul_comm (inv a) a, mul_inv_cancel (Ne.symm ha.2), one_mul]
      rw [mul_comm (inv (1 + w1 * w1)) (inv w1), mul_assoc (inv w1),
          mul_comm (inv (1 + w1 * w1)), mul_assoc (w1 + w0) (w1 - w0),
          ← mul_assoc (inv w1) (w1 + w0), mul_comm (inv w1) (w1 + w0)]
    exact hca2
  rw [hLHS]
  -- (w1 + w0) * inv w1 ≤ 2 since w0 ≤ w1
  have hratio : (w1 + w0) * inv w1 ≤ ofNat 2 := by
    have hsum : w1 + w0 ≤ ofNat 2 * w1 := by
      have h2' : ofNat 2 = 1 + 1 := ofNat_add 1 1
      rw [h2', right_distrib, one_mul]; exact add_le_add_left hw0_le_w1 w1
    have hmul := mul_le_mul_of_nonneg_right hsum (inv_pos hw1_pos).1
    rw [mul_assoc, mul_inv_cancel (Ne.symm hw1_pos.2), mul_one] at hmul
    exact hmul
  have hterm_nn : 0 ≤ (w1 - w0) * invOnePlusSq w1 :=
    mul_nonneg (sub_nonneg.mpr hw0_le_w1) (invOnePlusSq_pos w1).1
  exact le_trans (mul_le_mul_of_nonneg_right hratio hterm_nn) h2

/-- Helper: reversing a finite sum leaves it unchanged. -/
theorem finSum_rev (n : Nat) (f : Nat → R) :
    finSum n (fun k => f (n - 1 - k)) = finSum n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [finSum_succ]
    have hlast : n - (n) = 0 := Nat.sub_self n
    have hfront : finSum n (fun k => f (n - k)) = finSum n (fun k => f (k + 1)) := by
      have := ih (fun k => f (k + 1))
      rw [← this]
      exact finSum_congr fun k hk => by
        congr 1; omega
    have hshift : ∀ m, finSum (m + 1) f = f 0 + finSum m (fun k => f (k + 1)) := by
      intro m; induction m with
      | zero => rw [finSum_succ, finSum_zero, finSum_zero, zero_add, add_zero]
      | succ m ihm =>
        rw [finSum_succ (m + 1) f, ihm, finSum_succ m (fun k => f (k + 1)), add_assoc]
    have h0 : n + 1 - 1 - n = 0 := by omega
    have h1 : finSum n (fun k => f (n + 1 - 1 - k)) = finSum n (fun k => f (n - k)) :=
      finSum_congr fun k _ => by congr 1
    rw [h1, hfront, h0, add_comm, hshift n]

/-- Unit-interval midpoint bound: `f_a(j + 1/2) ≤ 2 * (arctan(sqrt((j+1)/a)) - arctan(sqrt(j/a)))`. -/
theorem schurKern_unit_le {a : R} (ha : 0 < a) (j : Nat) :
    schurKern a (ofNat j + inv (ofNat 2)) ≤
    ofNat 2 * (arctan (sqrt (ofNat (j + 1) * inv a)) - arctan (sqrt (ofNat j * inv a))) := by
  let mid := ofNat j + inv (ofNat 2)
  let RHS := ofNat 2 * (arctan (sqrt (ofNat (j + 1) * inv a)) - arctan (sqrt (ofNat j * inv a)))
  have hhalf_pos : (0 : R) < inv (ofNat 2) := inv_pos (ofNat_pos 1)
  have hmid_pos : 0 < mid := lt_of_lt_of_le hhalf_pos (by
    have := add_le_add_right (ofNat_le.mpr (Nat.zero_le j)) (inv (ofNat 2))
    rw [ofNat_zero, zero_add] at this; exact this)
  have h2half : ofNat 2 * inv (ofNat 2) = 1 := mul_inv_cancel (Ne.symm (ofNat_pos 1).2)
  -- Show for every M : Nat (m = M + 1), (1 - 1 / m) * schurKern a mid ≤ RHS
  have happrox : ∀ M : Nat, (1 - inv (ofNat (M + 1))) * schurKern a mid ≤ RHS := by
    intro M
    let m := M + 1
    have hm_pos : (0 : R) < ofNat m := ofNat_pos M
    have h2m_pos : (0 : R) < ofNat (2 * m) := by
      have : 2 * m = (2 * M + 1) + 1 := by omega
      rw [this]; exact ofNat_pos _
    have h4m_pos : (0 : R) < ofNat (4 * m) := by
      have : 4 * m = (4 * M + 3) + 1 := by omega
      rw [this]; exact ofNat_pos _
    let eps := inv (ofNat (4 * m))
    have heps_pos : 0 < eps := inv_pos h4m_pos
    have h2eps : ofNat 2 * eps = inv (ofNat (2 * m)) := by
      have h4m : ofNat (4 * m) = ofNat 2 * ofNat (2 * m) := by
        rw [← ofNat_mul]; congr 1; omega
      have h1 : ofNat (2 * m) * (ofNat 2 * eps) = 1 := by
        rw [← mul_assoc, mul_comm (ofNat (2 * m)), ← h4m, mul_inv_cancel (Ne.symm h4m_pos.2)]
      have h2 := congrArg (inv (ofNat (2 * m)) * ·) h1
      rw [← mul_assoc, mul_comm (inv _), mul_inv_cancel (Ne.symm h2m_pos.2), one_mul, mul_one] at h2
      exact h2
    have h1_sub_2eps_pos : 0 < 1 - ofNat 2 * eps := by
      rw [h2eps, sub_pos]
      have h1lt : (1 : R) < ofNat (2 * m) := by
        have h1le : ofNat 1 ≤ ofNat (2 * m) := ofNat_le.mpr (by omega)
        refine ⟨h1le, fun heq => ?_⟩
        have h2le : ofNat 2 ≤ ofNat (2 * m) := ofNat_le.mpr (by omega)
        rw [← heq] at h2le
        have := ofNat_le.mp (show ofNat 2 ≤ ofNat 1 from h2le); omega
      have h := mul_lt_mul_of_pos_right h1lt (inv_pos h2m_pos)
      rw [one_mul, mul_inv_cancel (Ne.symm h2m_pos.2)] at h
      exact h
    let Δ := (1 - ofNat 2 * eps) * inv (ofNat (2 * m))
    have hΔ_pos : 0 < Δ := mul_pos h1_sub_2eps_pos (inv_pos h2m_pos)
    let t : Nat → R := fun k => ofNat j + eps + ofNat k * Δ
    have ht_pos : ∀ k, 0 < t k := fun k =>
      lt_of_lt_of_le (lt_of_lt_of_le heps_pos (by
        have := add_le_add_right (ofNat_le.mpr (Nat.zero_le j)) eps
        rw [ofNat_zero, zero_add] at this; exact this))
        (by
          have := add_le_add_left (mul_nonneg (ofNat_le.mpr (Nat.zero_le k)) hΔ_pos.1) (ofNat j + eps)
          rw [add_zero] at this; exact this)
    have ht_step : ∀ k, t (k + 1) - t k = Δ := fun k => by
      dsimp only [t]
      rw [ofNat_add k 1, ofNat_one, right_distrib, one_mul, ← add_assoc (ofNat j + eps)]
      rw [sub_eq_add_neg, add_comm _ Δ, add_assoc, add_neg_cancel, add_zero]
    have ht_le : ∀ k, t k ≤ t (k + 1) := fun k => sub_nonneg.mp ((ht_step k).symm ▸ hΔ_pos.1)
    -- Telescoping sum of schurKern a (t (k + 1)) * Δ over k = 0..2m-1
    have htele : Δ * finSum (2 * m) (fun k => schurKern a (t (k + 1))) ≤ RHS := by
      rw [← finSum_mul_left]
      have h1 : finSum (2 * m) (fun k => Δ * schurKern a (t (k + 1))) ≤
                finSum (2 * m) (fun k => ofNat 2 * (arctan (sqrt (t (k + 1) * inv a)) - arctan (sqrt (t k * inv a)))) := by
        apply finSum_le; intro k _
        rw [mul_comm Δ, ← ht_step k]
        exact schurKern_step_le_arctan ha (ht_pos k).1 (ht_pos (k + 1)) (ht_le k)
      rw [finSum_mul_left (2 * m) (ofNat 2),
          finSum_telescope (2 * m) (fun k => arctan (sqrt (t k * inv a)))] at h1
      -- Compare t 0 ≥ j and t (2*m) ≤ j + 1
      have ht0_ge : ofNat j ≤ t 0 := by
        dsimp only [t]
        have h0 : ofNat 0 * Δ = 0 := zero_mul Δ
        rw [h0, add_zero]
        have := add_le_add_left heps_pos.1 (ofNat j); rw [add_zero] at this; exact this
      have ht2m_le : t (2 * m) ≤ ofNat (j + 1) := by
        dsimp only [t, Δ]
        rw [← mul_assoc, mul_comm (ofNat (2 * m)), mul_assoc (1 - ofNat 2 * eps),
            mul_inv_cancel (Ne.symm h2m_pos.2), mul_one]
        rw [ofNat_add j 1, sub_eq_add_neg, add_assoc (ofNat j) eps,
            add_comm (1 : R) (-(ofNat 2 * eps)), ← add_assoc eps, ← add_assoc (ofNat j),
            add_assoc (ofNat j)]
        -- eps + (- (2 * eps) + 1) = 1 - eps ≤ 1
        have hle1 : eps + (-(ofNat 2 * eps) + 1) ≤ 1 := by
          have h2e : ofNat 2 * eps = eps + eps := by
            have h2 : ofNat 2 = 1 + 1 := ofNat_add 1 1
            rw [h2, right_distrib, one_mul]
          rw [h2e, neg_add, ← add_assoc, ← add_assoc, add_neg_cancel, zero_add]
          have := add_le_add_right (neg_le_neg heps_pos.1) 1; rw [neg_zero, zero_add] at this; exact this
        rw [ofNat_one, add_assoc eps]
        exact add_le_add_left hle1 (ofNat j)
      have ha1 : arctan (sqrt (t (2 * m) * inv a)) ≤ arctan (sqrt (ofNat (j + 1) * inv a)) :=
        arctan_mono (sqrt_nonneg _) (sqrt_le_sqrt (mul_le_mul_of_nonneg_right ht2m_le (inv_pos ha).1))
      have ha0 : arctan (sqrt (ofNat j * inv a)) ≤ arctan (sqrt (t 0 * inv a)) :=
        arctan_mono (sqrt_nonneg _) (sqrt_le_sqrt (mul_le_mul_of_nonneg_right ht0_ge (inv_pos ha).1))
      have hdiff : arctan (sqrt (t (2 * m) * inv a)) - arctan (sqrt (t 0 * inv a)) ≤
                   arctan (sqrt (ofNat (j + 1) * inv a)) - arctan (sqrt (ofNat j * inv a)) :=
        add_le_add ha1 (neg_le_neg ha0)
      exact le_trans h1 (mul_le_mul_of_nonneg_left hdiff (ofNat_pos 1).1)
    -- Drop the last term k = 2m - 1 (nonneg) and pair k with 2m - 2 - k in finSum (2m - 1)
    have hdrop : finSum (2 * m - 1) (fun k => schurKern a (t (k + 1))) ≤
                 finSum (2 * m) (fun k => schurKern a (t (k + 1))) :=
      finSum_mono_len (by omega) (fun k => schurKern_nonneg ha (ht_pos (k + 1)))
    -- Symmetry: t (k + 1) + t (2 * m - 1 - k) = 2 * mid for all k < 2 * m - 1
    have hsym : ∀ k, k < 2 * m - 1 → t (k + 1) + t (2 * m - 1 - k) = ofNat 2 * mid := by
      intro k hk
      dsimp only [t, mid]
      have hsum_idx : ofNat (k + 1) + ofNat (2 * m - 1 - k) = ofNat (2 * m) := by
        rw [← ofNat_add]; congr 1; omega
      have h2mΔ : ofNat (2 * m) * Δ = 1 - ofNat 2 * eps := by
        dsimp only [Δ]
        rw [← mul_assoc, mul_comm (ofNat (2 * m)), mul_assoc (1 - ofNat 2 * eps),
            mul_inv_cancel (Ne.symm h2m_pos.2), mul_one]
      have h2mid : ofNat 2 * (ofNat j + inv (ofNat 2)) = ofNat j + ofNat j + 1 := by
        have h2 : ofNat 2 = 1 + 1 := ofNat_add 1 1
        rw [left_distrib, h2half, h2, right_distrib, one_mul]
      rw [h2mid]
      calc (ofNat j + eps + ofNat (k + 1) * Δ) + (ofNat j + eps + ofNat (2 * m - 1 - k) * Δ)
          = (ofNat j + ofNat j) + ((eps + eps) + (ofNat (k + 1) + ofNat (2 * m - 1 - k)) * Δ) := by
              rw [right_distrib]
              -- Rearrange purely by add_assoc / add_comm
              have hre1 : (ofNat j + eps + ofNat (k + 1) * Δ) + (ofNat j + eps + ofNat (2 * m - 1 - k) * Δ) =
                          ((ofNat j + eps) + (ofNat j + eps)) + (ofNat (k + 1) * Δ + ofNat (2 * m - 1 - k) * Δ) := by
                rw [add_assoc (ofNat j + eps), ← add_assoc (ofNat (k + 1) * Δ) (ofNat j + eps),
                    add_comm (ofNat (k + 1) * Δ) (ofNat j + eps), add_assoc (ofNat j + eps),
                    ← add_assoc (ofNat j + eps)]
              have hre2 : (ofNat j + eps) + (ofNat j + eps) = (ofNat j + ofNat j) + (eps + eps) := by
                rw [add_assoc (ofNat j) eps, ← add_assoc eps (ofNat j) eps, add_comm eps (ofNat j),
                    add_assoc (ofNat j) eps eps, ← add_assoc]
              rw [hre1, hre2, add_assoc]
        _ = (ofNat j + ofNat j) + (ofNat 2 * eps + (1 - ofNat 2 * eps)) := by
              have h2e : eps + eps = ofNat 2 * eps := by
                have h2 : ofNat 2 = 1 + 1 := ofNat_add 1 1
                rw [h2, right_distrib, one_mul]
              rw [h2e, hsum_idx, h2mΔ]
        _ = ofNat j + ofNat j + 1 := by
              rw [sub_eq_add_neg, add_comm (1 : R), ← add_assoc (ofNat 2 * eps), add_neg_cancel, zero_add]
    -- Pairing inequality: for each k < 2 * m - 1,
    -- 2 * schurKern a mid ≤ schurKern a (t (k + 1)) + schurKern a (t (2 * m - 1 - k))
    have hpair : ∀ k, k < 2 * m - 1 →
        ofNat 2 * schurKern a mid ≤ schurKern a (t (k + 1)) + schurKern a (t (2 * m - 1 - k)) := by
      intro k hk
      have hs := hsym k hk
      have h2m_eq : ofNat 2 * mid = mid + mid := by
        have h2 : ofNat 2 = 1 + 1 := ofNat_add 1 1
        rw [h2, right_distrib, one_mul]
      rcases le_total (t (k + 1)) mid with hle | hge
      · by_cases heq : t (k + 1) = mid
        · have heq2 : t (2 * m - 1 - k) = mid := by
            rw [heq, h2m_eq] at hs
            have := congrArg (-mid + ·) hs
            rw [← add_assoc (-mid) mid, ← add_assoc (-mid) mid, add_comm (-mid) mid,
                add_neg_cancel, zero_add, zero_add] at this
            exact this
          rw [heq, heq2]
          have h2 : ofNat 2 = 1 + 1 := ofNat_add 1 1
          rw [h2, right_distrib, one_mul]; exact le_refl _
        · have hlt : t (k + 1) < mid := ⟨hle, heq⟩
          let h := mid - t (k + 1)
          have hh_pos : 0 < h := sub_pos.mpr hlt
          have hh_lt : h < mid := by
            have := add_lt_add_left (ht_pos (k + 1)) h
            have hL : h + t (k + 1) = mid := by
              dsimp only [h]; rw [sub_eq_add_neg, add_assoc, add_comm (-t (k + 1)), add_neg_cancel, add_zero]
            rw [hL] at this
            have h0 : h + 0 = h := add_zero h
            rw [← h0]; exact add_lt_add_left (ht_pos (k + 1)) h |> fun h' => by rw [hL] at h'; exact h'
          have hmh : mid - h = t (k + 1) := by
            dsimp only [h]; rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg,
                                ← add_assoc, add_neg_cancel, zero_add]
          have hph : mid + h = t (2 * m - 1 - k) := by
            rw [h2m_eq] at hs
            have := congrArg (· + -t (k + 1)) hs
            rw [add_comm (t (k + 1)), add_assoc (t (2 * m - 1 - k)), add_neg_cancel, add_zero,
                add_assoc mid mid] at this
            exact this.symm
          rw [← hmh, ← hph]
          exact schurKern_midpoint_convex ha hh_pos hh_lt
      · by_cases heq : mid = t (k + 1)
        · have heq2 : t (2 * m - 1 - k) = mid := by
            rw [← heq, h2m_eq] at hs
            have := congrArg (-mid + ·) hs
            rw [← add_assoc (-mid) mid, ← add_assoc (-mid) mid, add_comm (-mid) mid,
                add_neg_cancel, zero_add, zero_add] at this
            exact this
          rw [← heq, heq2]
          have h2 : ofNat 2 = 1 + 1 := ofNat_add 1 1
          rw [h2, right_distrib, one_mul]; exact le_refl _
        · have hlt : mid < t (k + 1) := ⟨hge, heq⟩
          let h := t (k + 1) - mid
          have hh_pos : 0 < h := sub_pos.mpr hlt
          have hmh : mid - h = t (2 * m - 1 - k) := by
            rw [h2m_eq] at hs
            have := congrArg (· + -t (k + 1)) hs
            rw [add_comm (t (k + 1)), add_assoc (t (2 * m - 1 - k)), add_neg_cancel, add_zero] at this
            dsimp only [h]
            rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, ← add_assoc, add_comm mid (-t (k + 1)),
                add_assoc (-t (k + 1)), add_comm (-t (k + 1)), add_comm mid mid]
            exact this.symm
          have hph : mid + h = t (k + 1) := by
            dsimp only [h]; rw [sub_eq_add_neg, add_comm (t (k + 1)), ← add_assoc, add_neg_cancel, zero_add]
          have hh_lt : h < mid := by
            have hpos := ht_pos (2 * m - 1 - k)
            rw [← hmh] at hpos
            exact sub_pos.mp hpos
          rw [add_comm, ← hmh, ← hph]
          exact schurKern_midpoint_convex ha hh_pos hh_lt
    -- Sum hpair over k = 0..2m-2
    have hsum_pair :
        ofNat (2 * m - 1) * (ofNat 2 * schurKern a mid) ≤
        ofNat 2 * finSum (2 * m - 1) (fun k => schurKern a (t (k + 1))) := by
      have hconst : ∀ n c, finSum n (fun _ => c) = ofNat n * c := by
        intro n c; induction n with
        | zero => rw [finSum_zero, ofNat_zero, zero_mul]
        | succ n ih => rw [finSum_succ, ih, ofNat_add, ofNat_one, right_distrib, one_mul]
      rw [← hconst (2 * m - 1) (ofNat 2 * schurKern a mid)]
      have h2sum : ofNat 2 * finSum (2 * m - 1) (fun k => schurKern a (t (k + 1))) =
                   finSum (2 * m - 1) (fun k => schurKern a (t (k + 1)) + schurKern a (t (2 * m - 1 - k))) := by
        rw [finSum_add]
        have hrev : finSum (2 * m - 1) (fun k => schurKern a (t (2 * m - 1 - k))) =
                    finSum (2 * m - 1) (fun k => schurKern a (t (k + 1))) := by
          have := finSum_rev (2 * m - 1) (fun k => schurKern a (t (k + 1)))
          rw [← this]
          exact finSum_congr fun k hk => by congr 2; omega
        rw [hrev]
        have h2 : ofNat 2 = 1 + 1 := ofNat_add 1 1
        rw [h2, right_distrib, one_mul]
      rw [h2sum]
      exact finSum_le hpair
    -- Divide by 2
    have hsum_mid : ofNat (2 * m - 1) * schurKern a mid ≤
                    finSum (2 * m - 1) (fun k => schurKern a (t (k + 1))) := by
      have h2pos : (0 : R) < ofNat 2 := ofNat_pos 1
      have hmul := mul_le_mul_of_nonneg_left hsum_pair (inv_pos h2pos).1
      rw [← mul_assoc (inv (ofNat 2)), mul_comm (inv (ofNat 2)) (ofNat (2 * m - 1)),
          mul_assoc (ofNat (2 * m - 1)), ← mul_assoc (inv (ofNat 2)) (ofNat 2),
          mul_comm (inv (ofNat 2)) (ofNat 2), mul_inv_cancel (Ne.symm h2pos.2), one_mul] at hmul
      rw [← mul_assoc (inv (ofNat 2)), mul_comm (inv (ofNat 2)) (ofNat 2),
          mul_inv_cancel (Ne.symm h2pos.2), one_mul] at hmul
      exact hmul
    -- Multiply by Δ and chain with hdrop and htele
    have hΔ_bound : (ofNat (2 * m - 1) * Δ) * schurKern a mid ≤ RHS := by
      have h1 := mul_le_mul_of_nonneg_left (le_trans hsum_mid hdrop) hΔ_pos.1
      rw [← mul_assoc Δ, mul_comm Δ (ofNat (2 * m - 1))] at h1
      exact le_trans h1 htele
    -- Show 1 - 1 / m ≤ (2m - 1) * Δ
    have hcoef : 1 - inv (ofNat m) ≤ ofNat (2 * m - 1) * Δ := by
      -- (2m - 1) * Δ = (1 - 1/(2m)) * (1 - 1/(2m)) = 1 - 1/m + 1/(4m^2) ≥ 1 - 1/m
      have hfac : ofNat (2 * m - 1) * inv (ofNat (2 * m)) = 1 - inv (ofNat (2 * m)) := by
        have hadd : ofNat (2 * m - 1) + 1 = ofNat (2 * m) := by
          have : (2 * m - 1) + 1 = 2 * m := by omega
          rw [← ofNat_one, ← ofNat_add, this]
        have h1 : (ofNat (2 * m - 1) + 1) * inv (ofNat (2 * m)) = 1 := by
          rw [hadd, mul_inv_cancel (Ne.symm h2m_pos.2)]
        rw [right_distrib, one_mul] at h1
        have h2 := congrArg (· + -inv (ofNat (2 * m))) h1
        rw [add_assoc, add_neg_cancel, add_zero] at h2
        exact h2
      have hΔ_eq : ofNat (2 * m - 1) * Δ = (1 - inv (ofNat (2 * m))) * (1 - inv (ofNat (2 * m))) := by
        dsimp only [Δ]; rw [h2eps, ← mul_assoc, mul_comm (ofNat (2 * m - 1)), mul_assoc, hfac]
      rw [hΔ_eq]
      have h2inv : inv (ofNat (2 * m)) + inv (ofNat (2 * m)) = inv (ofNat m) := by
        have h2m_eq : ofNat (2 * m) = ofNat 2 * ofNat m := ofNat_mul 2 m
        have h1 : ofNat m * (inv (ofNat (2 * m)) + inv (ofNat (2 * m))) = 1 := by
          have h2 : ofNat 2 = 1 + 1 := ofNat_add 1 1
          have hsum : inv (ofNat (2 * m)) + inv (ofNat (2 * m)) = ofNat 2 * inv (ofNat (2 * m)) := by
            rw [h2, right_distrib, one_mul]
          rw [hsum, ← mul_assoc, mul_comm (ofNat m), ← h2m_eq, mul_inv_cancel (Ne.symm h2m_pos.2)]
        have h2 := congrArg (inv (ofNat m) * ·) h1
        rw [← mul_assoc, mul_comm (inv (ofNat m)), mul_inv_cancel (Ne.symm hm_pos.2), one_mul, mul_one] at h2
        exact h2
      -- (1 - u)^2 = 1 - 2u + u^2 ≥ 1 - 2u
      let u := inv (ofNat (2 * m))
      have hexp : (1 - u) * (1 - u) = (1 - (u + u)) + u * u := by
        simp only [sub_eq_add_neg, left_distrib, right_distrib, one_mul, mul_one,
                   neg_mul, mul_neg, neg_neg, neg_add]
        rw [add_assoc (1 : R) (-u), ← add_assoc (-u) (-u), ← add_assoc]
      rw [hexp, h2inv]
      have := add_le_add_left (sq_nonneg u) (1 - inv (ofNat m))
      rw [add_zero] at this; exact this
    exact le_trans (mul_le_mul_of_nonneg_right hcoef (schurKern_nonneg ha hmid_pos)) hΔ_bound
  -- Take M → ∞: since (1 - 1/(M+1)) * A ≤ RHS for all M, A ≤ RHS!
  apply Classical.byContradiction
  intro hnot
  have hdiff : 0 < schurKern a mid - RHS := sub_pos.mpr (lt_of_not_le hnot)
  have hA_pos : 0 < schurKern a mid := lt_of_le_of_lt (by
    have hnn := mul_nonneg (ofNat_pos 1).1
      (sub_nonneg.mpr (arctan_mono (sqrt_nonneg _)
        (sqrt_le_sqrt (mul_le_mul_of_nonneg_right (ofNat_le.mpr (Nat.le_succ j)) (inv_pos ha).1))))
    exact hnn) (lt_of_not_le hnot)
  obtain ⟨M, hM⟩ := exists_inv_nat_lt (mul_pos hdiff (inv_pos hA_pos))
  have h1 := happrox M
  rw [sub_eq_add_neg, right_distrib, one_mul, neg_mul] at h1
  have h2 : schurKern a mid - RHS ≤ inv (ofNat (M + 1)) * schurKern a mid := by
    have := add_le_add_right h1 (inv (ofNat (M + 1)) * schurKern a mid - RHS)
    have hL : (schurKern a mid + -(inv (ofNat (M + 1)) * schurKern a mid)) +
              (inv (ofNat (M + 1)) * schurKern a mid - RHS) = schurKern a mid - RHS := by
      simp only [sub_eq_add_neg]
      rw [add_assoc (schurKern a mid), ← add_assoc (-(inv (ofNat (M + 1)) * schurKern a mid)),
          add_comm (-(inv (ofNat (M + 1)) * schurKern a mid)), add_neg_cancel, zero_add]
    have hR : RHS + (inv (ofNat (M + 1)) * schurKern a mid - RHS) =
              inv (ofNat (M + 1)) * schurKern a mid := by
      rw [sub_eq_add_neg, add_comm (inv (ofNat (M + 1)) * schurKern a mid),
          ← add_assoc, add_neg_cancel, zero_add]
    rw [hL, hR] at this; exact this
  have h3 : inv (ofNat (M + 1)) * schurKern a mid < schurKern a mid - RHS := by
    have := mul_lt_mul_of_pos_right hM hA_pos
    rw [mul_assoc, mul_comm (inv (schurKern a mid)), mul_inv_cancel (Ne.symm hA_pos.2), mul_one] at this
    exact this
  exact not_le_of_lt h3 h2

/-- Schur's row-sum bound: `∑_{j=0}^{K-1} f_{i+1/2}(j + 1/2) ≤ pi`. -/
theorem schur_row_sum_le_pi (i K : Nat) :
    finSum K (fun j => schurKern (ofNat i + inv (ofNat 2)) (ofNat j + inv (ofNat 2))) ≤ pi := by
  let a := ofNat i + inv (ofNat 2)
  have ha : 0 < a := lt_of_lt_of_le (inv_pos (ofNat_pos 1)) (by
    have := add_le_add_right (ofNat_le.mpr (Nat.zero_le i)) (inv (ofNat 2))
    rw [ofNat_zero, zero_add] at this; exact this)
  have h1 : finSum K (fun j => schurKern a (ofNat j + inv (ofNat 2))) ≤
            finSum K (fun j => ofNat 2 * (arctan (sqrt (ofNat (j + 1) * inv a)) - arctan (sqrt (ofNat j * inv a)))) :=
    finSum_le fun j _ => schurKern_unit_le ha j
  rw [finSum_mul_left K (ofNat 2),
      finSum_telescope K (fun j => arctan (sqrt (ofNat j * inv a)))] at h1
  have h0 : sqrt (ofNat 0 * inv a) = 0 := by
    have hz : ofNat 0 * inv a = 0 := zero_mul _
    rw [hz]
    have h00 : (0 : R) = 0 * 0 := (mul_zero 0).symm
    conv => lhs; rw [h00]
    exact sqrt_sq (le_refl 0)
  rw [h0, arctan_zero, sub_eq_add_neg, neg_zero, add_zero] at h1
  exact le_trans h1 (two_mul_arctan_le_pi (sqrt_nonneg _))

/-- Hilbert's Inequality for finite double sums:
    `∑_{i=0}^{M-1} ∑_{j=0}^{K-1} |u_i| |v_j| / (i + j + 1) ≤ pi * sqrt(∑ u_i^2) * sqrt(∑ v_j^2)`. -/
theorem hilbert_inequality_finSum (M K : Nat) (u v : Nat → R) :
    finSum M (fun i => finSum K (fun j => abs (u i) * abs (v j) * inv (ofNat (i + j + 1)))) ≤
    pi * sqrt (finSum M (fun i => u i * u i)) * sqrt (finSum K (fun j => v j * v j)) := by
  -- First prove the unnormalized AM-GM version:
  -- 2 * ∑∑ |a_i| |b_j| / (i + j + 1) ≤ pi * (∑ a_i^2 + ∑ b_j^2)
  have hamgm : ∀ a b : Nat → R,
      ofNat 2 * finSum M (fun i => finSum K (fun j => abs (a i) * abs (b j) * inv (ofNat (i + j + 1)))) ≤
      pi * (finSum M (fun i => a i * a i) + finSum K (fun j => b j * b j)) := by
    intro a b
    -- For each i, j:
    -- 2 * |a_i| * |b_j| / (i + j + 1) ≤ a_i^2 * f_{i+1/2}(j+1/2) + b_j^2 * f_{j+1/2}(i+1/2)
    have hpt : ∀ i j : Nat,
        ofNat 2 * (abs (a i) * abs (b j) * inv (ofNat (i + j + 1))) ≤
        (a i * a i) * schurKern (ofNat i + inv (ofNat 2)) (ofNat j + inv (ofNat 2)) +
        (b j * b j) * schurKern (ofNat j + inv (ofNat 2)) (ofNat i + inv (ofNat 2)) := by
      intro i j
      let p := ofNat i + inv (ofNat 2)
      let q := ofNat j + inv (ofNat 2)
      have hp : 0 < p := lt_of_lt_of_le (inv_pos (ofNat_pos 1)) (by
        have := add_le_add_right (ofNat_le.mpr (Nat.zero_le i)) (inv (ofNat 2))
        rw [ofNat_zero, zero_add] at this; exact this)
      have hq : 0 < q := lt_of_lt_of_le (inv_pos (ofNat_pos 1)) (by
        have := add_le_add_right (ofNat_le.mpr (Nat.zero_le j)) (inv (ofNat 2))
        rw [ofNat_zero, zero_add] at this; exact this)
      have hpq : p + q = ofNat (i + j + 1) := by
        dsimp only [p, q]
        have hhalf2 : inv (ofNat 2) + inv (ofNat 2) = 1 := by
          have h2 : ofNat 2 = 1 + 1 := ofNat_add 1 1
          have : inv (ofNat 2) + inv (ofNat 2) = ofNat 2 * inv (ofNat 2) := by
            rw [h2, right_distrib, one_mul]
          rw [this, mul_inv_cancel (Ne.symm (ofNat_pos 1).2)]
        rw [ofNat_add (i + j) 1, ofNat_one, ofNat_add i j]
        rw [add_assoc (ofNat i) (inv (ofNat 2)), ← add_assoc (inv (ofNat 2)) (ofNat j),
            add_comm (inv (ofNat 2)) (ofNat j), add_assoc (ofNat j) (inv (ofNat 2)),
            hhalf2, ← add_assoc]
      have hqp : q + p = ofNat (i + j + 1) := by rw [add_comm, hpq]
      -- Set X = |a_i| * (p / q)^{1/4}, Y = |b_j| * (q / p)^{1/4}, use 2 X Y ≤ X^2 + Y^2!
      let w := sqrt (sqrt p * inv (sqrt q))
      have hw_pos : 0 < w := sqrt_pos (mul_pos (sqrt_pos hp) (inv_pos (sqrt_pos hq)))
      let X := abs (a i) * w
      let Y := abs (b j) * inv w
      have hXY_amgm : ofNat 2 * (X * Y) ≤ X * X + Y * Y := by
        have hsq := sq_nonneg (X - Y)
        have hid : X * X + Y * Y - ofNat 2 * (X * Y) = (X - Y) * (X - Y) := by
          have h2 : ofNat 2 = 1 + 1 := ofNat_add 1 1
          simp only [sub_eq_add_neg, left_distrib, right_distrib, neg_mul, mul_neg, neg_neg, h2, one_mul, neg_add]
          rw [mul_comm Y X, add_assoc (X * X) (Y * Y), add_comm (Y * Y) (-(X * Y) + -(X * Y)),
              ← add_assoc (X * X), add_assoc (X * X) (-(X * Y)), add_assoc (X * X), add_assoc (-(X * Y))]
        exact sub_nonneg.mp (hid.symm ▸ hsq)
      have hXY : X * Y = abs (a i) * abs (b j) := by
        dsimp only [X, Y]
        rw [mul_assoc (abs (a i)), ← mul_assoc w (abs (b j)), mul_comm w (abs (b j)),
            mul_assoc (abs (b j)), mul_inv_cancel (Ne.symm hw_pos.2), mul_one]
      have hX2 : X * X = (a i * a i) * (sqrt p * inv (sqrt q)) := by
        dsimp only [X, w]
        have habs2 : abs (a i) * abs (a i) = a i * a i := by
          rw [← abs_mul, abs_of_nonneg (sq_nonneg (a i))]
        rw [mul_assoc (abs (a i)), ← mul_assoc _ (abs (a i)), mul_comm _ (abs (a i)),
            mul_assoc (abs (a i)), ← mul_assoc (abs (a i)), habs2,
            sqrt_mul_sqrt (mul_nonneg (sqrt_pos hp).1 (inv_pos (sqrt_pos hq)).1)]
      have hY2 : Y * Y = (b j * b j) * (sqrt q * inv (sqrt p)) := by
        dsimp only [Y]
        have habs2 : abs (b j) * abs (b j) = b j * b j := by
          rw [← abs_mul, abs_of_nonneg (sq_nonneg (b j))]
        have hwinv2 : inv w * inv w = sqrt q * inv (sqrt p) := by
          have h1 : (sqrt p * inv (sqrt q)) * (sqrt q * inv (sqrt p)) = 1 := by
            rw [mul_assoc (sqrt p), ← mul_assoc (inv (sqrt q)) (sqrt q),
                mul_comm (inv (sqrt q)), mul_inv_cancel (Ne.symm (sqrt_pos hq).2), one_mul,
                mul_inv_cancel (Ne.symm (sqrt_pos hp).2)]
          have hw2 : w * w = sqrt p * inv (sqrt q) :=
            sqrt_mul_sqrt (mul_nonneg (sqrt_pos hp).1 (inv_pos (sqrt_pos hq)).1)
          have h2 : (w * w) * (inv w * inv w) = 1 := by
            rw [mul_assoc w, ← mul_assoc w (inv w), mul_inv_cancel (Ne.symm hw_pos.2), one_mul,
                mul_inv_cancel (Ne.symm hw_pos.2)]
          rw [hw2] at h2
          have h3 := congrArg ((sqrt q * inv (sqrt p)) * ·) h2
          rw [← mul_assoc, mul_comm (sqrt q * inv (sqrt p)), h1, one_mul, mul_one] at h3
          exact h3
        rw [mul_assoc (abs (b j)), ← mul_assoc (inv w) (abs (b j)), mul_comm (inv w) (abs (b j)),
            mul_assoc (abs (b j)), ← mul_assoc (abs (b j)), habs2, hwinv2]
      rw [hXY, hX2, hY2] at hXY_amgm
      have hmul := mul_le_mul_of_nonneg_right hXY_amgm (inv_pos (ofNat_pos (i + j))).1
      rw [mul_assoc (ofNat 2), right_distrib, mul_assoc (a i * a i), mul_assoc (b j * b j)] at hmul
      -- Identify (sqrt p * inv (sqrt q)) * inv (p + q) = schurKern p q
      have hinv_mul : ∀ x y : R, 0 < x → 0 < y → inv (x * y) = inv x * inv y := by
        intro x y hx hy
        have h1' : (x * y) * (inv x * inv y) = 1 := by
          rw [mul_assoc, ← mul_assoc y (inv x), mul_comm y (inv x), mul_assoc (inv x),
              mul_inv_cancel (Ne.symm hy.2), mul_one, mul_inv_cancel (Ne.symm hx.2)]
        have h2' := congrArg (inv (x * y) * ·) h1'
        rw [← mul_assoc, mul_comm (inv (x * y)), mul_inv_cancel (Ne.symm (mul_pos hx hy).2),
            one_mul, mul_one] at h2'
        exact h2'.symm
      have hsk1 : (sqrt p * inv (sqrt q)) * inv (ofNat (i + j + 1)) = schurKern p q := by
        unfold schurKern
        rw [hpq, hinv_mul _ _ (ofNat_pos (i + j)) (sqrt_pos hq), mul_assoc,
            mul_comm (inv (sqrt q)) (inv (ofNat (i + j + 1)))]
      have hsk2 : (sqrt q * inv (sqrt p)) * inv (ofNat (i + j + 1)) = schurKern q p := by
        unfold schurKern
        rw [hqp, hinv_mul _ _ (ofNat_pos (i + j)) (sqrt_pos hp), mul_assoc,
            mul_comm (inv (sqrt p)) (inv (ofNat (i + j + 1)))]
      rw [hsk1, hsk2] at hmul
      exact hmul
    -- Sum hpt over i and j
    rw [← finSum_mul_left]
    have hsum1 : finSum M (fun i => ofNat 2 * finSum K (fun j => abs (a i) * abs (b j) * inv (ofNat (i + j + 1)))) ≤
                 finSum M (fun i => finSum K (fun j =>
                   (a i * a i) * schurKern (ofNat i + inv (ofNat 2)) (ofNat j + inv (ofNat 2)) +
                   (b j * b j) * schurKern (ofNat j + inv (ofNat 2)) (ofNat i + inv (ofNat 2)))) := by
      apply finSum_le; intro i _
      rw [← finSum_mul_left]
      exact finSum_le fun j _ => hpt i j
    have hsplit :
        finSum M (fun i => finSum K (fun j =>
          (a i * a i) * schurKern (ofNat i + inv (ofNat 2)) (ofNat j + inv (ofNat 2)) +
          (b j * b j) * schurKern (ofNat j + inv (ofNat 2)) (ofNat i + inv (ofNat 2)))) =
        finSum M (fun i => (a i * a i) * finSum K (fun j => schurKern (ofNat i + inv (ofNat 2)) (ofNat j + inv (ofNat 2)))) +
        finSum K (fun j => (b j * b j) * finSum M (fun i => schurKern (ofNat j + inv (ofNat 2)) (ofNat i + inv (ofNat 2)))) := by
      have h1 := finSum_congr (n := M) fun i _ => finSum_add K
        (fun j => (a i * a i) * schurKern (ofNat i + inv (ofNat 2)) (ofNat j + inv (ofNat 2)))
        (fun j => (b j * b j) * schurKern (ofNat j + inv (ofNat 2)) (ofNat i + inv (ofNat 2)))
      rw [h1, finSum_add]
      congr 1
      · exact finSum_congr fun i _ => finSum_mul_left K (a i * a i) _
      · rw [finSum_comm]
        exact finSum_congr fun j _ => finSum_mul_left M (b j * b j) _
    rw [hsplit] at hsum1
    have hboundA : finSum M (fun i => (a i * a i) * finSum K (fun j => schurKern (ofNat i + inv (ofNat 2)) (ofNat j + inv (ofNat 2)))) ≤
                   pi * finSum M (fun i => a i * a i) := by
      rw [← finSum_mul_left]
      exact finSum_le fun i _ => by
        rw [mul_comm pi]
        exact mul_le_mul_of_nonneg_left (schur_row_sum_le_pi i K) (sq_nonneg (a i))
    have hboundB : finSum K (fun j => (b j * b j) * finSum M (fun i => schurKern (ofNat j + inv (ofNat 2)) (ofNat i + inv (ofNat 2)))) ≤
                   pi * finSum K (fun j => b j * b j) := by
      rw [← finSum_mul_left]
      exact finSum_le fun j _ => by
        rw [mul_comm pi]
        exact mul_le_mul_of_nonneg_left (schur_row_sum_le_pi j M) (sq_nonneg (b j))
    rw [left_distrib]
    exact le_trans hsum1 (add_le_add hboundA hboundB)
  -- Now normalize u and v (handle the 0 cases first)
  let nu := sqrt (finSum M (fun i => u i * u i))
  let nv := sqrt (finSum K (fun j => v j * v j))
  have hnu_nn : 0 ≤ nu := sqrt_nonneg _
  have hnv_nn : 0 ≤ nv := sqrt_nonneg _
  have hsum_u_nn : 0 ≤ finSum M (fun i => u i * u i) := finSum_nonneg fun i _ => sq_nonneg _
  have hsum_v_nn : 0 ≤ finSum K (fun j => v j * v j) := finSum_nonneg fun j _ => sq_nonneg _
  by_cases hnu0 : nu = 0
  · -- Then every u i = 0 for i < M
    have hsu0 : finSum M (fun i => u i * u i) = 0 := by
      have h1 : nu * nu = finSum M (fun i => u i * u i) := sqrt_mul_sqrt hsum_u_nn
      rw [hnu0, mul_zero] at h1; exact h1.symm
    have hui0 : ∀ i, i < M → u i = 0 := by
      intro i hi
      apply Classical.byContradiction; intro hne
      have hpos : 0 < u i * u i := by
        rcases le_total 0 (u i) with h | h
        · exact mul_pos ⟨h, Ne.symm hne⟩ ⟨h, Ne.symm hne⟩
        · have hn : 0 < -u i := ⟨by have := neg_le_neg h; rw [neg_zero] at this; exact this,
            fun heq => hne (by have := congrArg (- ·) heq.symm; rw [neg_neg, neg_zero] at this; exact this)⟩
          have := mul_pos hn hn; rw [neg_mul, mul_neg, neg_neg] at this; exact this
      have hge : u i * u i ≤ finSum M (fun k => u k * u k) := by
        have h1 : finSum (i + 1) (fun k => u k * u k) ≤ finSum M (fun k => u k * u k) :=
          finSum_mono_len (by omega) (fun k => sq_nonneg (u k))
        rw [finSum_succ] at h1
        have hnn := finSum_nonneg (n := i) (f := fun k => u k * u k) (fun k _ => sq_nonneg _)
        have h2 := add_le_add_right hnn (u i * u i); rw [zero_add] at h2
        exact le_trans h2 h1
      rw [hsu0] at hge; exact not_le_of_lt hpos hge
    have hLHS0 : finSum M (fun i => finSum K (fun j => abs (u i) * abs (v j) * inv (ofNat (i + j + 1)))) = 0 := by
      rw [← finSum_zeros M]
      apply finSum_congr; intro i hi
      rw [← finSum_zeros K]
      apply finSum_congr; intro j _
      rw [hui0 i hi, abs_of_nonneg (le_refl 0), zero_mul, zero_mul]
    rw [hLHS0]
    change 0 ≤ pi * nu * nv
    rw [hnu0, mul_zero, zero_mul]; exact le_refl 0
  · by_cases hnv0 : nv = 0
    · have hsv0 : finSum K (fun j => v j * v j) = 0 := by
        have h1 : nv * nv = finSum K (fun j => v j * v j) := sqrt_mul_sqrt hsum_v_nn
        rw [hnv0, mul_zero] at h1; exact h1.symm
      have hvj0 : ∀ j, j < K → v j = 0 := by
        intro j hj
        apply Classical.byContradiction; intro hne
        have hpos : 0 < v j * v j := by
          rcases le_total 0 (v j) with h | h
          · exact mul_pos ⟨h, Ne.symm hne⟩ ⟨h, Ne.symm hne⟩
          · have hn : 0 < -v j := ⟨by have := neg_le_neg h; rw [neg_zero] at this; exact this,
              fun heq => hne (by have := congrArg (- ·) heq.symm; rw [neg_neg, neg_zero] at this; exact this)⟩
            have := mul_pos hn hn; rw [neg_mul, mul_neg, neg_neg] at this; exact this
        have hge : v j * v j ≤ finSum K (fun k => v k * v k) := by
          have h1 : finSum (j + 1) (fun k => v k * v k) ≤ finSum K (fun k => v k * v k) :=
            finSum_mono_len (by omega) (fun k => sq_nonneg (v k))
          rw [finSum_succ] at h1
          have hnn := finSum_nonneg (n := j) (f := fun k => v k * v k) (fun k _ => sq_nonneg _)
          have h2 := add_le_add_right hnn (v j * v j); rw [zero_add] at h2
          exact le_trans h2 h1
        rw [hsv0] at hge; exact not_le_of_lt hpos hge
      have hLHS0 : finSum M (fun i => finSum K (fun j => abs (u i) * abs (v j) * inv (ofNat (i + j + 1)))) = 0 := by
        rw [← finSum_zeros M]
        apply finSum_congr; intro i _
        rw [← finSum_zeros K]
        apply finSum_congr; intro j hj
        rw [hvj0 j hj, abs_of_nonneg (le_refl 0), mul_zero, zero_mul]
      rw [hLHS0]
      change 0 ≤ pi * nu * nv
      rw [hnv0, mul_zero]; exact le_refl 0
    · -- Both nu > 0 and nv > 0: apply hamgm to a_i = u_i * inv nu, b_j = v_j * inv nv!
      have hnu_pos : 0 < nu := ⟨hnu_nn, Ne.symm hnu0⟩
      have hnv_pos : 0 < nv := ⟨hnv_nn, Ne.symm hnv0⟩
      have h := hamgm (fun i => u i * inv nu) (fun j => v j * inv nv)
      have hnormA : finSum M (fun i => (u i * inv nu) * (u i * inv nu)) = 1 := by
        have h1 : finSum M (fun i => (u i * inv nu) * (u i * inv nu)) =
                  finSum M (fun i => u i * u i) * (inv nu * inv nu) := by
          rw [← finSum_mul_right]
          exact finSum_congr fun i _ => by
            rw [mul_assoc (u i), ← mul_assoc (inv nu) (u i), mul_comm (inv nu) (u i),
                mul_assoc (u i), ← mul_assoc]
        rw [h1, ← sqrt_mul_sqrt hsum_u_nn]
        change (nu * nu) * (inv nu * inv nu) = 1
        rw [mul_assoc nu, ← mul_assoc nu (inv nu), mul_inv_cancel hnu0, one_mul, mul_inv_cancel hnu0]
      have hnormB : finSum K (fun j => (v j * inv nv) * (v j * inv nv)) = 1 := by
        have h1 : finSum K (fun j => (v j * inv nv) * (v j * inv nv)) =
                  finSum K (fun j => v j * v j) * (inv nv * inv nv) := by
          rw [← finSum_mul_right]
          exact finSum_congr fun j _ => by
            rw [mul_assoc (v j), ← mul_assoc (inv nv) (v j), mul_comm (inv nv) (v j),
                mul_assoc (v j), ← mul_assoc]
        rw [h1, ← sqrt_mul_sqrt hsum_v_nn]
        change (nv * nv) * (inv nv * inv nv) = 1
        rw [mul_assoc nv, ← mul_assoc nv (inv nv), mul_inv_cancel hnv0, one_mul, mul_inv_cancel hnv0]
      rw [hnormA, hnormB] at h
      have h11 : (1 : R) + 1 = ofNat 2 := (ofNat_add 1 1).symm
      rw [h11, mul_comm pi (ofNat 2)] at h
      -- Pull out inv nu * inv nv from LHS
      have hpull : finSum M (fun i => finSum K (fun j =>
                     abs (u i * inv nu) * abs (v j * inv nv) * inv (ofNat (i + j + 1)))) =
                   (inv nu * inv nv) * finSum M (fun i => finSum K (fun j =>
                     abs (u i) * abs (v j) * inv (ofNat (i + j + 1)))) := by
        rw [← finSum_mul_left]
        apply finSum_congr; intro i _
        rw [← finSum_mul_left]
        apply finSum_congr; intro j _
        rw [abs_mul, abs_mul, abs_of_nonneg (inv_pos hnu_pos).1, abs_of_nonneg (inv_pos hnv_pos).1]
        rw [mul_assoc (abs (u i)) (inv nu), ← mul_assoc (inv nu) (abs (v j)),
            mul_comm (inv nu) (abs (v j)), mul_assoc (abs (v j)), ← mul_assoc (abs (u i)),
            mul_comm (abs (u i) * abs (v j)), mul_assoc (inv nu * inv nv)]
      rw [hpull] at h
      -- Cancel ofNat 2 and multiply by nu * nv
      have h2pos : (0 : R) < ofNat 2 := ofNat_pos 1
      have hdiv2 := mul_le_mul_of_nonneg_left h (inv_pos h2pos).1
      rw [← mul_assoc (inv (ofNat 2)), ← mul_assoc (inv (ofNat 2)),
          mul_comm (inv (ofNat 2)) (ofNat 2), mul_inv_cancel (Ne.symm h2pos.2),
          one_mul, one_mul] at hdiv2
      have hmul := mul_le_mul_of_nonneg_left hdiv2 (mul_pos hnu_pos hnv_pos).1
      have hcancel : (nu * nv) * (inv nu * inv nv) = 1 := by
        rw [mul_assoc nu, ← mul_assoc nv (inv nu), mul_comm nv (inv nu),
            mul_assoc (inv nu), mul_inv_cancel hnv0, mul_one, mul_inv_cancel hnu0]
      rw [← mul_assoc (nu * nv), hcancel, one_mul, mul_comm (nu * nv) pi, ← mul_assoc pi] at hmul
      exact hmul

end R

/-! ## Section 5: The Hilbert Space `l^2(N)`, Operators `H`, `H_n`, `H - H_n`, and Main Theorems -/

open R

/-- The real Hilbert space `l^2(N)` of square-summable sequences. -/
structure L2 where
  seq : Nat → R
  bounded : ∃ B : R, ∀ N : Nat, finSum N (fun i => seq i * seq i) ≤ B

namespace L2

/-- Squared `l^2` norm `‖x‖_2^2 = ∑_{i=0}^∞ x_i^2`. -/
noncomputable def normSq (x : L2) : R :=
  sSup (fun y => ∃ N : Nat, y = finSum N (fun i => x.seq i * x.seq i))

/-- The `l^2` norm `‖x‖_2 = sqrt(‖x‖_2^2)`. -/
noncomputable def norm (x : L2) : R := sqrt (normSq x)

theorem finSum_sq_le_normSq (x : L2) (N : Nat) :
    finSum N (fun i => x.seq i * x.seq i) ≤ normSq x := by
  apply le_sSup
  · obtain ⟨B, hB⟩ := x.bounded
    exact ⟨B, fun y ⟨M, hM⟩ => hM ▸ hB M⟩
  · exact ⟨N, rfl⟩

theorem normSq_le {x : L2} {M : R} (hM : ∀ N : Nat, finSum N (fun i => x.seq i * x.seq i) ≤ M) :
    normSq x ≤ M := by
  apply sSup_le
  · exact ⟨0, 0, rfl⟩
  · rintro y ⟨N, rfl⟩; exact hM N

theorem normSq_nonneg (x : L2) : 0 ≤ normSq x :=
  le_trans (le_refl 0) (finSum_sq_le_normSq x 0)

theorem norm_nonneg (x : L2) : 0 ≤ norm x := sqrt_nonneg _

theorem norm_mul_norm (x : L2) : norm x * norm x = normSq x :=
  sqrt_mul_sqrt (normSq_nonneg x)

theorem sqrt_finSum_sq_le_norm (x : L2) (N : Nat) :
    sqrt (finSum N (fun i => x.seq i * x.seq i)) ≤ norm x :=
  sqrt_le_sqrt (finSum_sq_le_normSq x N)

/-- Pointwise subtraction of two `L2` vectors. -/
def sub (x y : L2) : L2 where
  seq := fun i => x.seq i - y.seq i
  bounded := by
    obtain ⟨Bx, hBx⟩ := x.bounded
    obtain ⟨By, hBy⟩ := y.bounded
    refine ⟨ofNat 2 * (Bx + By), fun N => ?_⟩
    have hpt : ∀ i, (x.seq i - y.seq i) * (x.seq i - y.seq i) ≤
                    ofNat 2 * (x.seq i * x.seq i + y.seq i * y.seq i) := by
      intro i
      have hnn := sq_nonneg (x.seq i + y.seq i)
      have hid : ofNat 2 * (x.seq i * x.seq i + y.seq i * y.seq i) -
                 (x.seq i - y.seq i) * (x.seq i - y.seq i) =
                 (x.seq i + y.seq i) * (x.seq i + y.seq i) := by
        let a := x.seq i; let b := y.seq i
        have h2 : ofNat 2 = 1 + 1 := ofNat_add 1 1
        have hL : ofNat 2 * (a * a + b * b) = (a * a + b * b) + (a * a + b * b) := by
          rw [h2, right_distrib, one_mul]
        have hM : (a - b) * (a - b) = (a * a + b * b) - (a * b + a * b) := by
          simp only [sub_eq_add_neg, left_distrib, right_distrib, neg_mul, mul_neg, neg_neg, neg_add]
          rw [mul_comm b a, add_assoc (a * a) (-(a * b)), ← add_assoc (-(a * b)) (-(a * b)),
              add_comm (-(a * b) + -(a * b)) (b * b), ← add_assoc (a * a)]
        have hR : (a + b) * (a + b) = (a * a + b * b) + (a * b + a * b) := by
          simp only [left_distrib, right_distrib]
          rw [mul_comm b a, add_assoc (a * a) (a * b), ← add_assoc (a * b) (a * b),
              add_comm (a * b + a * b) (b * b), ← add_assoc (a * a)]
        rw [hL, hM, hR, sub_eq_add_neg (a * a + b * b) (a * b + a * b),
            sub_eq_add_neg, neg_add, neg_neg, add_assoc (a * a + b * b),
            ← add_assoc (a * a + b * b) (-(a * a + b * b)), add_neg_cancel, zero_add]
      exact R.sub_nonneg.mp (hid.symm ▸ hnn)
    have h1 := finSum_le (n := N) (fun i _ => hpt i)
    rw [finSum_mul_left, finSum_add] at h1
    exact le_trans h1 (mul_le_mul_of_nonneg_left (add_le_add (hBx N) (hBy N)) (ofNat_pos 1).1)

end L2

/-- Entry `(i, j)` of the infinite Hilbert matrix `H` (0-indexed: `1 / (i + j + 1)`). -/
noncomputable def hilbertEntry (i j : Nat) : R := inv (ofNat (i + j + 1))

/-- Entry `(i, j)` of the `n x n` truncated Hilbert matrix `H_n` extended by zeros. -/
noncomputable def truncHilbertEntry (n i j : Nat) : R :=
  if i < n ∧ j < n then hilbertEntry i j else 0

/-- Entry `(i, j)` of the remainder operator `H - H_n`. -/
noncomputable def remHilbertEntry (n i j : Nat) : R :=
  hilbertEntry i j - truncHilbertEntry n i j

theorem hilbertEntry_pos (i j : Nat) : 0 < hilbertEntry i j := inv_pos (ofNat_pos (i + j))

theorem remHilbertEntry_nonneg (n i j : Nat) : 0 ≤ remHilbertEntry n i j := by
  unfold remHilbertEntry truncHilbertEntry
  split
  · rw [sub_eq_add_neg, add_neg_cancel]; exact le_refl 0
  · rw [sub_eq_add_neg, neg_zero, add_zero]; exact (hilbertEntry_pos i j).1

theorem remHilbertEntry_le_hilbert (n i j : Nat) : remHilbertEntry n i j ≤ hilbertEntry i j := by
  unfold remHilbertEntry truncHilbertEntry
  split
  · rw [sub_eq_add_neg, add_neg_cancel]; exact (hilbertEntry_pos i j).1
  · rw [sub_eq_add_neg, neg_zero, add_zero]; exact le_refl _

/-- Positive and negative parts of a real number. -/
noncomputable def posPart (r : R) : R := by classical exact if 0 ≤ r then r else 0
noncomputable def negPart (r : R) : R := by classical exact if 0 ≤ r then 0 else -r

theorem posPart_nonneg (r : R) : 0 ≤ posPart r := by
  unfold posPart; split
  · assumption
  · exact le_refl 0

theorem negPart_nonneg (r : R) : 0 ≤ negPart r := by
  unfold negPart; split
  · exact le_refl 0
  · rename_i h; have := neg_le_neg (lt_of_not_le h).1; rw [neg_zero] at this; exact this

theorem posPart_sub_negPart (r : R) : posPart r - negPart r = r := by
  unfold posPart negPart; split
  · rw [sub_eq_add_neg, neg_zero, add_zero]
  · rw [sub_eq_add_neg, neg_neg, zero_add]

theorem posPart_le_abs (r : R) : posPart r ≤ abs r := by
  unfold posPart; split
  · exact le_abs_self r
  · exact abs_nonneg r

theorem negPart_le_abs (r : R) : negPart r ≤ abs r := by
  unfold negPart; split
  · exact abs_nonneg r
  · exact neg_le_abs r

/-- Infinite series `∑_{j=0}^∞ (H - H_n)_{i,j} x_j` defined via positive/negative parts. -/
noncomputable def remCoordPos (n : Nat) (x : L2) (i : Nat) : R :=
  sSup (fun y => ∃ K : Nat, y = finSum K (fun j => remHilbertEntry n i j * posPart (x.seq j)))

noncomputable def remCoordNeg (n : Nat) (x : L2) (i : Nat) : R :=
  sSup (fun y => ∃ K : Nat, y = finSum K (fun j => remHilbertEntry n i j * negPart (x.seq j)))

noncomputable def remCoord (n : Nat) (x : L2) (i : Nat) : R :=
  remCoordPos n x i - remCoordNeg n x i

/-- Each row partial sum of `remHilbertEntry n i j * |x_j|` is bounded by `pi * ‖x‖_2`. -/
theorem row_partial_bounded (n : Nat) (x : L2) (i K : Nat) :
    finSum K (fun j => remHilbertEntry n i j * abs (x.seq j)) ≤ pi * L2.norm x := by
  -- Use hilbert_inequality_finSum with u = e_i (length i + 1) and v = x.seq (length K)!
  let e : Nat → R := fun k => if k = i then 1 else 0
  have h1 := hilbert_inequality_finSum (i + 1) K e x.seq
  have hnorm_e : finSum (i + 1) (fun k => e k * e k) = 1 := by
    rw [finSum_succ]
    have hfront : finSum i (fun k => e k * e k) = 0 := by
      rw [← finSum_zeros i]
      apply finSum_congr; intro k hk
      have hne : k ≠ i := by omega
      dsimp only [e]; simp only [hne, ↓reduceIte, zero_mul]
    rw [hfront, zero_add]
    dsimp only [e]; simp only [↓reduceIte, mul_one]
  have hsqrt1 : sqrt 1 = 1 := by
    have : (1 : R) = 1 * 1 := (mul_one 1).symm
    conv => lhs; rw [this]
    exact sqrt_sq zero_lt_one.1
  rw [hnorm_e, hsqrt1, mul_one] at h1
  have hLHS : finSum (i + 1) (fun k => finSum K (fun j => abs (e k) * abs (x.seq j) * inv (ofNat (k + j + 1)))) =
              finSum K (fun j => hilbertEntry i j * abs (x.seq j)) := by
    rw [finSum_succ]
    have hfront : finSum i (fun k => finSum K (fun j => abs (e k) * abs (x.seq j) * inv (ofNat (k + j + 1)))) = 0 := by
      rw [← finSum_zeros i]
      apply finSum_congr; intro k hk
      rw [← finSum_zeros K]
      apply finSum_congr; intro j _
      have hne : k ≠ i := by omega
      dsimp only [e]; simp only [hne, ↓reduceIte]
      rw [abs_of_nonneg (le_refl 0), zero_mul, zero_mul]
    rw [hfront, zero_add]
    apply finSum_congr; intro j _
    dsimp only [e]; simp only [↓reduceIte]
    rw [abs_of_nonneg zero_lt_one.1, one_mul, mul_comm]; rfl
  rw [hLHS] at h1
  have hdom : finSum K (fun j => remHilbertEntry n i j * abs (x.seq j)) ≤
              finSum K (fun j => hilbertEntry i j * abs (x.seq j)) :=
    finSum_le fun j _ => mul_le_mul_of_nonneg_right (remHilbertEntry_le_hilbert n i j) (abs_nonneg _)
  exact le_trans hdom (le_trans h1 (mul_le_mul_of_nonneg_left (L2.sqrt_finSum_sq_le_norm x K) pi_pos.1))

/-- Partial sums of `remHilbertEntry n i j * x_j` converge to `remCoord n x i`. -/
theorem remCoord_approx (n : Nat) (x : L2) (i : Nat) (eps : R) (heps : 0 < eps) :
    ∃ K0 : Nat, ∀ K : Nat, K0 ≤ K →
      abs (remCoord n x i - finSum K (fun j => remHilbertEntry n i j * x.seq j)) ≤ eps := by
  have he2 : 0 < eps * inv (ofNat 2) := mul_pos heps (inv_pos (ofNat_pos 1))
  have h2half : eps * inv (ofNat 2) + eps * inv (ofNat 2) = eps := by
    rw [← left_distrib]
    have h2 : ofNat 2 = 1 + 1 := ofNat_add 1 1
    have hi : inv (ofNat 2) + inv (ofNat 2) = ofNat 2 * inv (ofNat 2) := by
      rw [h2, right_distrib, one_mul]
    rw [hi, mul_inv_cancel (Ne.symm (ofNat_pos 1).2), mul_one]
  -- Bound for posPart and negPart
  have hub_pos : ∃ B, ∀ y, (∃ K, y = finSum K (fun j => remHilbertEntry n i j * posPart (x.seq j))) → y ≤ B :=
    ⟨pi * L2.norm x, fun y ⟨K, hK⟩ => hK ▸ le_trans
      (finSum_le fun j _ => mul_le_mul_of_nonneg_left (posPart_le_abs _) (remHilbertEntry_nonneg n i j))
      (row_partial_bounded n x i K)⟩
  have hub_neg : ∃ B, ∀ y, (∃ K, y = finSum K (fun j => remHilbertEntry n i j * negPart (x.seq j))) → y ≤ B :=
    ⟨pi * L2.norm x, fun y ⟨K, hK⟩ => hK ▸ le_trans
      (finSum_le fun j _ => mul_le_mul_of_nonneg_left (negPart_le_abs _) (remHilbertEntry_nonneg n i j))
      (row_partial_bounded n x i K)⟩
  -- Exists K1 with remCoordPos - eps/2 ≤ finSum K1 pos
  have hex_pos : ∃ K1 : Nat, remCoordPos n x i - eps * inv (ofNat 2) ≤
      finSum K1 (fun j => remHilbertEntry n i j * posPart (x.seq j)) := by
    apply Classical.byContradiction; intro hno
    have hub2 : remCoordPos n x i ≤ remCoordPos n x i - eps * inv (ofNat 2) := by
      apply sSup_le ⟨0, 0, rfl⟩
      rintro y ⟨K, rfl⟩
      apply Classical.byContradiction; intro hnot
      exact hno ⟨K, (lt_of_not_le hnot).1⟩
    have hlt : remCoordPos n x i - eps * inv (ofNat 2) < remCoordPos n x i := by
      have := add_lt_add_left he2 (remCoordPos n x i - eps * inv (ofNat 2))
      rw [add_zero, sub_eq_add_neg, add_assoc, add_comm (-(eps * inv (ofNat 2))), add_neg_cancel, add_zero] at this
      exact this
    exact not_le_of_lt hlt hub2
  have hex_neg : ∃ K2 : Nat, remCoordNeg n x i - eps * inv (ofNat 2) ≤
      finSum K2 (fun j => remHilbertEntry n i j * negPart (x.seq j)) := by
    apply Classical.byContradiction; intro hno
    have hub2 : remCoordNeg n x i ≤ remCoordNeg n x i - eps * inv (ofNat 2) := by
      apply sSup_le ⟨0, 0, rfl⟩
      rintro y ⟨K, rfl⟩
      apply Classical.byContradiction; intro hnot
      exact hno ⟨K, (lt_of_not_le hnot).1⟩
    have hlt : remCoordNeg n x i - eps * inv (ofNat 2) < remCoordNeg n x i := by
      have := add_lt_add_left he2 (remCoordNeg n x i - eps * inv (ofNat 2))
      rw [add_zero, sub_eq_add_neg, add_assoc, add_comm (-(eps * inv (ofNat 2))), add_neg_cancel, add_zero] at this
      exact this
    exact not_le_of_lt hlt hub2
  obtain ⟨K1, hK1⟩ := hex_pos
  obtain ⟨K2, hK2⟩ := hex_neg
  refine ⟨max K1 K2, fun K hK => ?_⟩
  have hK1_le : finSum K1 (fun j => remHilbertEntry n i j * posPart (x.seq j)) ≤
                finSum K (fun j => remHilbertEntry n i j * posPart (x.seq j)) :=
    finSum_mono_len (Nat.le_trans (Nat.le_max_left _ _) hK)
      (fun j => mul_nonneg (remHilbertEntry_nonneg n i j) (posPart_nonneg _))
  have hK2_le : finSum K2 (fun j => remHilbertEntry n i j * negPart (x.seq j)) ≤
                finSum K (fun j => remHilbertEntry n i j * negPart (x.seq j)) :=
    finSum_mono_len (Nat.le_trans (Nat.le_max_right _ _) hK)
      (fun j => mul_nonneg (remHilbertEntry_nonneg n i j) (negPart_nonneg _))
  have hpos_le : finSum K (fun j => remHilbertEntry n i j * posPart (x.seq j)) ≤ remCoordPos n x i :=
    le_sSup hub_pos ⟨K, rfl⟩
  have hneg_le : finSum K (fun j => remHilbertEntry n i j * negPart (x.seq j)) ≤ remCoordNeg n x i :=
    le_sSup hub_neg ⟨K, rfl⟩
  have hdp : remCoordPos n x i - finSum K (fun j => remHilbertEntry n i j * posPart (x.seq j)) ≤ eps * inv (ofNat 2) := by
    have h := le_trans hK1 hK1_le
    have := add_le_add_right h (eps * inv (ofNat 2) - finSum K (fun j => remHilbertEntry n i j * posPart (x.seq j)))
    have hL : (remCoordPos n x i - eps * inv (ofNat 2)) +
              (eps * inv (ofNat 2) - finSum K (fun j => remHilbertEntry n i j * posPart (x.seq j))) =
              remCoordPos n x i - finSum K (fun j => remHilbertEntry n i j * posPart (x.seq j)) := by
      simp only [sub_eq_add_neg]
      rw [add_assoc (remCoordPos n x i), ← add_assoc (-(eps * inv (ofNat 2))),
          add_comm (-(eps * inv (ofNat 2))), add_neg_cancel, zero_add]
    have hR : finSum K (fun j => remHilbertEntry n i j * posPart (x.seq j)) +
              (eps * inv (ofNat 2) - finSum K (fun j => remHilbertEntry n i j * posPart (x.seq j))) =
              eps * inv (ofNat 2) := by
      rw [sub_eq_add_neg, add_comm (eps * inv (ofNat 2)), ← add_assoc, add_neg_cancel, zero_add]
    rw [hL, hR] at this; exact this
  have hdn : remCoordNeg n x i - finSum K (fun j => remHilbertEntry n i j * negPart (x.seq j)) ≤ eps * inv (ofNat 2) := by
    have h := le_trans hK2 hK2_le
    have := add_le_add_right h (eps * inv (ofNat 2) - finSum K (fun j => remHilbertEntry n i j * negPart (x.seq j)))
    have hL : (remCoordNeg n x i - eps * inv (ofNat 2)) +
              (eps * inv (ofNat 2) - finSum K (fun j => remHilbertEntry n i j * negPart (x.seq j))) =
              remCoordNeg n x i - finSum K (fun j => remHilbertEntry n i j * negPart (x.seq j)) := by
      simp only [sub_eq_add_neg]
      rw [add_assoc (remCoordNeg n x i), ← add_assoc (-(eps * inv (ofNat 2))),
          add_comm (-(eps * inv (ofNat 2))), add_neg_cancel, zero_add]
    have hR : finSum K (fun j => remHilbertEntry n i j * negPart (x.seq j)) +
              (eps * inv (ofNat 2) - finSum K (fun j => remHilbertEntry n i j * negPart (x.seq j))) =
              eps * inv (ofNat 2) := by
      rw [sub_eq_add_neg, add_comm (eps * inv (ofNat 2)), ← add_assoc, add_neg_cancel, zero_add]
    rw [hL, hR] at this; exact this
  have hsplit : remCoord n x i - finSum K (fun j => remHilbertEntry n i j * x.seq j) =
                (remCoordPos n x i - finSum K (fun j => remHilbertEntry n i j * posPart (x.seq j))) +
                (-(remCoordNeg n x i - finSum K (fun j => remHilbertEntry n i j * negPart (x.seq j)))) := by
    have hx_split : finSum K (fun j => remHilbertEntry n i j * x.seq j) =
                    finSum K (fun j => remHilbertEntry n i j * posPart (x.seq j)) -
                    finSum K (fun j => remHilbertEntry n i j * negPart (x.seq j)) := by
      rw [← finSum_sub]
      apply finSum_congr; intro j _
      rw [sub_eq_add_neg, ← mul_neg, ← left_distrib, ← sub_eq_add_neg, posPart_sub_negPart]
    rw [hx_split]; unfold remCoord
    simp only [sub_eq_add_neg, neg_add, neg_neg]
    rw [add_assoc (remCoordPos n x i), ← add_assoc (-remCoordNeg n x i),
        add_comm (-remCoordNeg n x i) (-finSum K _), add_assoc (-finSum K _), ← add_assoc]
  rw [hsplit]
  have habs_p : abs (remCoordPos n x i - finSum K (fun j => remHilbertEntry n i j * posPart (x.seq j))) ≤
                eps * inv (ofNat 2) := by
    rw [abs_of_nonneg (sub_nonneg.mpr hpos_le)]; exact hdp
  have habs_n : abs (-(remCoordNeg n x i - finSum K (fun j => remHilbertEntry n i j * negPart (x.seq j)))) ≤
                eps * inv (ofNat 2) := by
    have hnn := sub_nonneg.mpr hneg_le
    apply abs_le.mpr
    constructor
    · exact neg_le_neg hdn
    · exact le_trans (by have := neg_le_neg hnn; rw [neg_zero] at this; exact this) he2.1
  exact le_trans (abs_add _ _) (by rw [← h2half]; exact add_le_add habs_p habs_n)

/-- Bilinear bound for `remCoord`:
    `|∑_{i=0}^{M-1} y_i * (H - H_n)x_i| ≤ pi * sqrt(∑ y_i^2) * ‖x‖_2`. -/
theorem remCoord_bilinear_le (n M : Nat) (x : L2) (y : Nat → R) :
    abs (finSum M (fun i => y i * remCoord n x i)) ≤
    pi * sqrt (finSum M (fun i => y i * y i)) * L2.norm x := by
  let B := pi * sqrt (finSum M (fun i => y i * y i)) * L2.norm x
  -- Show for every eps > 0, abs (...) ≤ B + eps
  suffices ∀ eps : R, 0 < eps → abs (finSum M (fun i => y i * remCoord n x i)) ≤ B + eps by
    apply Classical.byContradiction; intro hnot
    have hdiff : 0 < abs (finSum M (fun i => y i * remCoord n x i)) - B := sub_pos.mpr (lt_of_not_le hnot)
    have h1 := this ((abs (finSum M (fun i => y i * remCoord n x i)) - B) * inv (ofNat 2))
                    (mul_pos hdiff (inv_pos (ofNat_pos 1)))
    have hlt : B + (abs (finSum M (fun i => y i * remCoord n x i)) - B) * inv (ofNat 2) <
               abs (finSum M (fun i => y i * remCoord n x i)) := by
      have hhalf : (abs (finSum M (fun i => y i * remCoord n x i)) - B) * inv (ofNat 2) <
                   abs (finSum M (fun i => y i * remCoord n x i)) - B := by
        have hsum : (abs (finSum M (fun i => y i * remCoord n x i)) - B) * inv (ofNat 2) +
                    (abs (finSum M (fun i => y i * remCoord n x i)) - B) * inv (ofNat 2) =
                    abs (finSum M (fun i => y i * remCoord n x i)) - B := by
          rw [← left_distrib]
          have h2 : ofNat 2 = 1 + 1 := ofNat_add 1 1
          have hi : inv (ofNat 2) + inv (ofNat 2) = ofNat 2 * inv (ofNat 2) := by
            rw [h2, right_distrib, one_mul]
          rw [hi, mul_inv_cancel (Ne.symm (ofNat_pos 1).2), mul_one]
        conv => rhs; rw [← hsum]
        have := add_lt_add_left (mul_pos hdiff (inv_pos (ofNat_pos 1)))
                                ((abs (finSum M (fun i => y i * remCoord n x i)) - B) * inv (ofNat 2))
        rw [add_zero] at this; exact this
      have := add_lt_add_left hhalf B
      have hR : B + (abs (finSum M (fun i => y i * remCoord n x i)) - B) =
                abs (finSum M (fun i => y i * remCoord n x i)) := by
        rw [sub_eq_add_neg, add_comm (abs _), ← add_assoc, add_neg_cancel, zero_add]
      rw [hR] at this; exact this
    exact not_le_of_lt hlt h1
  intro eps heps
  -- Pick K large enough for all i < M simultaneously
  let Ysum := finSum M (fun i => abs (y i)) + 1
  have hYpos : 0 < Ysum := lt_of_lt_of_le zero_lt_one (by
    have := add_le_add_right (finSum_nonneg (n := M) (f := fun i => abs (y i)) (fun i _ => abs_nonneg _)) 1
    rw [zero_add] at this; exact this)
  have hdelta_pos : 0 < eps * inv Ysum := mul_pos heps (inv_pos hYpos)
  have hexK : ∀ m : Nat, ∃ K0 : Nat, ∀ K : Nat, K0 ≤ K → ∀ i, i < m →
      abs (remCoord n x i - finSum K (fun j => remHilbertEntry n i j * x.seq j)) ≤ eps * inv Ysum := by
    intro m; induction m with
    | zero => exact ⟨0, fun _ _ i hi => absurd hi (Nat.not_lt_zero i)⟩
    | succ m ih =>
      obtain ⟨K1, hK1⟩ := ih
      obtain ⟨K2, hK2⟩ := remCoord_approx n x m (eps * inv Ysum) hdelta_pos
      refine ⟨max K1 K2, fun K hK i hi => ?_⟩
      by_cases him : i < m
      · exact hK1 K (Nat.le_trans (Nat.le_max_left _ _) hK) i him
      · have heq : i = m := by omega
        rw [heq]; exact hK2 K (Nat.le_trans (Nat.le_max_right _ _) hK)
  obtain ⟨K, hK⟩ := hexK M
  have hK' := hK K (Nat.le_refl K)
  -- Split finSum M (y_i * remCoord) = finSum M (y_i * finSum K ...) + finSum M (y_i * (remCoord - finSum K ...))
  have hsplit : finSum M (fun i => y i * remCoord n x i) =
                finSum M (fun i => y i * finSum K (fun j => remHilbertEntry n i j * x.seq j)) +
                finSum M (fun i => y i * (remCoord n x i - finSum K (fun j => remHilbertEntry n i j * x.seq j))) := by
    rw [← finSum_add]
    apply finSum_congr; intro i _
    rw [← left_distrib, sub_eq_add_neg, add_comm (remCoord n x i), ← add_assoc, add_neg_cancel, zero_add]
  rw [hsplit]
  have hpart1 : abs (finSum M (fun i => y i * finSum K (fun j => remHilbertEntry n i j * x.seq j))) ≤ B := by
    have h1 := abs_finSum_le M (fun i => y i * finSum K (fun j => remHilbertEntry n i j * x.seq j))
    have h2 : finSum M (fun i => abs (y i * finSum K (fun j => remHilbertEntry n i j * x.seq j))) ≤
              finSum M (fun i => finSum K (fun j => abs (y i) * abs (x.seq j) * inv (ofNat (i + j + 1)))) := by
      apply finSum_le; intro i _
      rw [abs_mul]
      have h3 := mul_le_mul_of_nonneg_left
        (abs_finSum_le K (fun j => remHilbertEntry n i j * x.seq j)) (abs_nonneg (y i))
      rw [← finSum_mul_left] at h3
      refine le_trans h3 (finSum_le fun j _ => ?_)
      rw [abs_mul, abs_of_nonneg (remHilbertEntry_nonneg n i j)]
      have hdom := mul_le_mul_of_nonneg_right (remHilbertEntry_le_hilbert n i j) (abs_nonneg (x.seq j))
      have hmul := mul_le_mul_of_nonneg_left hdom (abs_nonneg (y i))
      have hre : abs (y i) * (hilbertEntry i j * abs (x.seq j)) =
                 abs (y i) * abs (x.seq j) * inv (ofNat (i + j + 1)) := by
        unfold hilbertEntry; rw [mul_comm (inv _), ← mul_assoc]
      rw [hre] at hmul; exact hmul
    have h3 := hilbert_inequality_finSum M K y x.seq
    have h4 : pi * sqrt (finSum M (fun i => y i * y i)) * sqrt (finSum K (fun j => x.seq j * x.seq j)) ≤ B :=
      mul_le_mul_of_nonneg_left (L2.sqrt_finSum_sq_le_norm x K) (mul_nonneg pi_pos.1 (sqrt_nonneg _))
    exact le_trans h1 (le_trans h2 (le_trans h3 h4))
  have hpart2 : abs (finSum M (fun i => y i * (remCoord n x i - finSum K (fun j => remHilbertEntry n i j * x.seq j)))) ≤ eps := by
    have h1 := abs_finSum_le M (fun i => y i * (remCoord n x i - finSum K (fun j => remHilbertEntry n i j * x.seq j)))
    have h2 : finSum M (fun i => abs (y i * (remCoord n x i - finSum K (fun j => remHilbertEntry n i j * x.seq j)))) ≤
              finSum M (fun i => abs (y i) * (eps * inv Ysum)) := by
      apply finSum_le; intro i hi
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hK' i hi) (abs_nonneg (y i))
    rw [finSum_mul_right] at h2
    have h3 : finSum M (fun i => abs (y i)) * (eps * inv Ysum) ≤ Ysum * (eps * inv Ysum) :=
      mul_le_mul_of_nonneg_right (by
        dsimp only [Ysum]; have := add_le_add_left zero_lt_one.1 (finSum M (fun i => abs (y i)))
        rw [add_zero] at this; exact this) hdelta_pos.1
    have h4 : Ysum * (eps * inv Ysum) = eps := by
      rw [mul_comm eps, ← mul_assoc, mul_inv_cancel (Ne.symm hYpos.2), one_mul]
    rw [h4] at h3
    exact le_trans h1 (le_trans h2 h3)
  exact le_trans (abs_add _ _) (add_le_add hpart1 hpart2)

/-- The remainder operator `H - H_n : l^2(N) → l^2(N)`. -/
noncomputable def remHilbertOp (n : Nat) (x : L2) : L2 where
  seq := remCoord n x
  bounded := by
    refine ⟨(pi * L2.norm x) * (pi * L2.norm x), fun M => ?_⟩
    have hbil := remCoord_bilinear_le n M x (remCoord n x)
    have hnn : 0 ≤ finSum M (fun i => remCoord n x i * remCoord n x i) :=
      finSum_nonneg fun i _ => sq_nonneg _
    rw [abs_of_nonneg hnn] at hbil
    let s := sqrt (finSum M (fun i => remCoord n x i * remCoord n x i))
    have hs_le : s ≤ pi * L2.norm x := by
      by_cases hs0 : s = 0
      · rw [hs0]; exact mul_nonneg pi_pos.1 (L2.norm_nonneg x)
      · have hs_pos : 0 < s := ⟨sqrt_nonneg _, Ne.symm hs0⟩
        have hsq : s * s = finSum M (fun i => remCoord n x i * remCoord n x i) := sqrt_mul_sqrt hnn
        rw [← hsq, sqrt_sq hs_pos.1] at hbil
        have hmul := mul_le_mul_of_nonneg_left hbil (inv_pos hs_pos).1
        have hL : inv s * (s * s) = s := by
          rw [← mul_assoc, mul_comm (inv s) s, mul_inv_cancel hs0, one_mul]
        have hR : inv s * (pi * s * L2.norm x) = pi * L2.norm x := by
          rw [← mul_assoc, mul_comm pi s, ← mul_assoc (inv s) s,
              mul_comm (inv s) s, mul_inv_cancel hs0, one_mul]
        rw [hL, hR] at hmul; exact hmul
    have hsq_le : s * s ≤ (pi * L2.norm x) * (pi * L2.norm x) :=
      le_trans (mul_le_mul_of_nonneg_left hs_le (sqrt_nonneg _))
               (mul_le_mul_of_nonneg_right hs_le (mul_nonneg pi_pos.1 (L2.norm_nonneg x)))
    rw [sqrt_mul_sqrt hnn] at hsq_le
    exact hsq_le

/-- **Upper Bound**: For every `n : Nat` and `x ∈ l^2(N)`, `‖(H - H_n) x‖_2 ≤ pi * ‖x‖_2`. -/
theorem remHilbertOp_norm_le (n : Nat) (x : L2) :
    L2.norm (remHilbertOp n x) ≤ pi * L2.norm x := by
  have hsq : L2.normSq (remHilbertOp n x) ≤ (pi * L2.norm x) * (pi * L2.norm x) := by
    apply L2.normSq_le
    intro M
    have hbil := remCoord_bilinear_le n M x (remCoord n x)
    have hnn : 0 ≤ finSum M (fun i => remCoord n x i * remCoord n x i) :=
      finSum_nonneg fun i _ => sq_nonneg _
    rw [abs_of_nonneg hnn] at hbil
    let s := sqrt (finSum M (fun i => remCoord n x i * remCoord n x i))
    have hs_le : s ≤ pi * L2.norm x := by
      by_cases hs0 : s = 0
      · rw [hs0]; exact mul_nonneg pi_pos.1 (L2.norm_nonneg x)
      · have hs_pos : 0 < s := ⟨sqrt_nonneg _, Ne.symm hs0⟩
        have hsq' : s * s = finSum M (fun i => remCoord n x i * remCoord n x i) := sqrt_mul_sqrt hnn
        rw [← hsq', sqrt_sq hs_pos.1] at hbil
        have hmul := mul_le_mul_of_nonneg_left hbil (inv_pos hs_pos).1
        have hL : inv s * (s * s) = s := by
          rw [← mul_assoc, mul_comm (inv s) s, mul_inv_cancel hs0, one_mul]
        have hR : inv s * (pi * s * L2.norm x) = pi * L2.norm x := by
          rw [← mul_assoc, mul_comm pi s, ← mul_assoc (inv s) s,
              mul_comm (inv s) s, mul_inv_cancel hs0, one_mul]
        rw [hL, hR] at hmul; exact hmul
    have hsq_le : s * s ≤ (pi * L2.norm x) * (pi * L2.norm x) :=
      le_trans (mul_le_mul_of_nonneg_left hs_le (sqrt_nonneg _))
               (mul_le_mul_of_nonneg_right hs_le (mul_nonneg pi_pos.1 (L2.norm_nonneg x)))
    rw [sqrt_mul_sqrt hnn] at hsq_le
    exact hsq_le
  have := sqrt_le_sqrt hsq
  rw [sqrt_sq (mul_nonneg pi_pos.1 (L2.norm_nonneg x))] at this
  exact this

/-- The full infinite Hilbert operator `H : l^2(N) → l^2(N)` (coincides with `remHilbertOp 0`). -/
noncomputable def hilbertOp (x : L2) : L2 := remHilbertOp 0 x

/-- The `n x n` truncated Hilbert operator `H_n : l^2(N) → l^2(N)` extended by zeros. -/
noncomputable def truncHilbertOp (n : Nat) (x : L2) : L2 where
  seq := fun i => if i < n then finSum n (fun j => hilbertEntry i j * x.seq j) else 0
  bounded := by
    refine ⟨finSum n (fun i => (finSum n (fun j => hilbertEntry i j * x.seq j)) *
                               (finSum n (fun j => hilbertEntry i j * x.seq j))), fun N => ?_⟩
    have hle : ∀ i, (if i < n then finSum n (fun j => hilbertEntry i j * x.seq j) else 0) *
                    (if i < n then finSum n (fun j => hilbertEntry i j * x.seq j) else 0) =
                    if i < n then (finSum n (fun j => hilbertEntry i j * x.seq j)) *
                                  (finSum n (fun j => hilbertEntry i j * x.seq j)) else 0 := by
      intro i; split <;> simp [zero_mul]
    have hN : finSum N (fun i => (if i < n then finSum n (fun j => hilbertEntry i j * x.seq j) else 0) *
                                 (if i < n then finSum n (fun j => hilbertEntry i j * x.seq j) else 0)) ≤
              finSum (max N n) (fun i => if i < n then (finSum n (fun j => hilbertEntry i j * x.seq j)) *
                                                       (finSum n (fun j => hilbertEntry i j * x.seq j)) else 0) := by
      have h1 : finSum N (fun i => (if i < n then finSum n (fun j => hilbertEntry i j * x.seq j) else 0) *
                                   (if i < n then finSum n (fun j => hilbertEntry i j * x.seq j) else 0)) =
                finSum N (fun i => if i < n then (finSum n (fun j => hilbertEntry i j * x.seq j)) *
                                                 (finSum n (fun j => hilbertEntry i j * x.seq j)) else 0) :=
        finSum_congr fun i _ => hle i
      rw [h1]
      exact finSum_mono_len (Nat.le_max_left N n) (fun i => by split; exact sq_nonneg _; exact le_refl 0)
    have hsplit := finSum_split n (max N n) (Nat.le_max_right N n)
      (fun i => if i < n then (finSum n (fun j => hilbertEntry i j * x.seq j)) *
                              (finSum n (fun j => hilbertEntry i j * x.seq j)) else 0)
    have htail : finSum (max N n - n) (fun k => if n + k < n then (finSum n (fun j => hilbertEntry (n + k) j * x.seq j)) *
                                                                  (finSum n (fun j => hilbertEntry (n + k) j * x.seq j)) else 0) = 0 := by
      have hcongr : finSum (max N n - n) (fun k => if n + k < n then (finSum n (fun j => hilbertEntry (n + k) j * x.seq j)) *
                                                                    (finSum n (fun j => hilbertEntry (n + k) j * x.seq j)) else 0) =
                    finSum (max N n - n) (fun _ => (0 : R)) :=
        finSum_congr fun k _ => by
          have hnot : ¬ (n + k < n) := by omega
          simp only [hnot, ↓reduceIte]
      rw [hcongr, finSum_zeros]
    have hhead : finSum n (fun i => if i < n then (finSum n (fun j => hilbertEntry i j * x.seq j)) *
                                                  (finSum n (fun j => hilbertEntry i j * x.seq j)) else 0) =
                 finSum n (fun i => (finSum n (fun j => hilbertEntry i j * x.seq j)) *
                                    (finSum n (fun j => hilbertEntry i j * x.seq j))) :=
      finSum_congr fun i hi => by simp only [hi, ↓reduceIte]
    rw [hsplit, htail, hhead, add_zero] at hN
    exact hN

/-- Verification that `remHilbertOp n x` equals `hilbertOp x - truncHilbertOp n x` coordinatewise. -/
theorem remHilbertOp_eq_sub (n : Nat) (x : L2) (i : Nat) :
    (remHilbertOp n x).seq i = (L2.sub (hilbertOp x) (truncHilbertOp n x)).seq i := by
  -- Both sides are limits of their K-th partial sums, which are identical for all K ≥ n!
  have hdiff_small : ∀ eps : R, 0 < eps →
      abs ((remHilbertOp n x).seq i - (L2.sub (hilbertOp x) (truncHilbertOp n x)).seq i) ≤ eps := by
    intro eps heps
    have he2 : 0 < eps * inv (ofNat 2) := mul_pos heps (inv_pos (ofNat_pos 1))
    obtain ⟨K1, hK1⟩ := remCoord_approx n x i (eps * inv (ofNat 2)) he2
    obtain ⟨K2, hK2⟩ := remCoord_approx 0 x i (eps * inv (ofNat 2)) he2
    let K := max n (max K1 K2)
    have hKn : n ≤ K := Nat.le_max_left _ _
    have h1 := hK1 K (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
    have h2 := hK2 K (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
    -- For K ≥ n, finSum K (remHilbertEntry n i j * x_j) = finSum K (remHilbertEntry 0 i j * x_j) - (truncHilbertOp n x).seq i
    have hpartial : finSum K (fun j => remHilbertEntry n i j * x.seq j) =
                    finSum K (fun j => remHilbertEntry 0 i j * x.seq j) - (truncHilbertOp n x).seq i := by
      have h0 : finSum K (fun j => remHilbertEntry 0 i j * x.seq j) =
                finSum K (fun j => hilbertEntry i j * x.seq j) :=
        finSum_congr fun j _ => by
          unfold remHilbertEntry truncHilbertEntry
          simp only [Nat.not_lt_zero, false_and, ↓reduceIte, sub_eq_add_neg, neg_zero, add_zero]
      rw [h0]
      have hsub : finSum K (fun j => remHilbertEntry n i j * x.seq j) =
                  finSum K (fun j => hilbertEntry i j * x.seq j) -
                  finSum K (fun j => truncHilbertEntry n i j * x.seq j) := by
        rw [← finSum_sub]
        apply finSum_congr; intro j _
        unfold remHilbertEntry; rw [sub_eq_add_neg, right_distrib, neg_mul]; rfl
      rw [hsub]; congr 1
      dsimp only [truncHilbertOp]
      by_cases hin : i < n
      · simp only [hin, ↓reduceIte]
        rw [finSum_split n K hKn]
        have htail : finSum (K - n) (fun k => truncHilbertEntry n i (n + k) * x.seq (n + k)) = 0 := by
          rw [← finSum_zeros (K - n)]
          apply finSum_congr; intro k _
          unfold truncHilbertEntry
          have hnot : ¬ (n + k < n) := by omega
          simp only [hnot, and_false, ↓reduceIte, zero_mul]
        have hhead : finSum n (fun j => truncHilbertEntry n i j * x.seq j) =
                     finSum n (fun j => hilbertEntry i j * x.seq j) :=
          finSum_congr fun j hj => by unfold truncHilbertEntry; simp only [hin, hj, and_self, ↓reduceIte]
        rw [htail, hhead, add_zero]
      · simp only [hin, ↓reduceIte]
        rw [← finSum_zeros K]
        apply finSum_congr; intro j _
        unfold truncHilbertEntry; simp only [hin, false_and, ↓reduceIte, zero_mul]
    -- Combine h1, h2, hpartial via triangle inequality
    have hsplit : (remHilbertOp n x).seq i - (L2.sub (hilbertOp x) (truncHilbertOp n x)).seq i =
                  (remCoord n x i - finSum K (fun j => remHilbertEntry n i j * x.seq j)) +
                  (-(remCoord 0 x i - finSum K (fun j => remHilbertEntry 0 i j * x.seq j))) := by
      dsimp only [remHilbertOp, hilbertOp, L2.sub]
      rw [hpartial]
      simp only [sub_eq_add_neg, neg_add, neg_neg]
      let a := remCoord n x i
      let b := remCoord 0 x i
      let c := (truncHilbertOp n x).seq i
      let s := finSum K (fun j => remHilbertEntry 0 i j * x.seq j)
      change a + (-b + c) = (a + (-s + c)) + (-b + s)
      rw [add_assoc a (-s + c), ← add_assoc (-s + c) (-b), add_comm (-s + c) (-b),
          add_assoc (-b) (-s + c), add_assoc (-s) c s, add_comm c s, ← add_assoc (-s) s c,
          add_comm (-s) s, add_neg_cancel, zero_add]
    rw [hsplit]
    have h2' : abs (-(remCoord 0 x i - finSum K (fun j => remHilbertEntry 0 i j * x.seq j))) ≤
               eps * inv (ofNat 2) := by
      have habs_neg : ∀ z : R, abs (-z) = abs z := fun z => by
        apply le_antisymm
        · exact abs_le.mpr ⟨neg_le_neg (le_abs_self z), neg_le_abs z⟩
        · exact abs_le.mpr ⟨by have := neg_le_neg (le_abs_self (-z)); rw [neg_neg] at this; exact this,
                            by have := neg_le_abs (-z); rw [neg_neg] at this; exact this⟩
      rw [habs_neg]; exact h2
    have h2half : eps * inv (ofNat 2) + eps * inv (ofNat 2) = eps := by
      rw [← left_distrib]
      have h2f : ofNat 2 = 1 + 1 := ofNat_add 1 1
      have hi : inv (ofNat 2) + inv (ofNat 2) = ofNat 2 * inv (ofNat 2) := by
        rw [h2f, right_distrib, one_mul]
      rw [hi, mul_inv_cancel (Ne.symm (ofNat_pos 1).2), mul_one]
    exact le_trans (abs_add _ _) (by rw [← h2half]; exact add_le_add h1 h2')
  apply Classical.byContradiction; intro hne
  have hpos : 0 < abs ((remHilbertOp n x).seq i - (L2.sub (hilbertOp x) (truncHilbertOp n x)).seq i) := by
    refine ⟨abs_nonneg _, fun heq => hne ?_⟩
    have hle0 : abs ((remHilbertOp n x).seq i - (L2.sub (hilbertOp x) (truncHilbertOp n x)).seq i) ≤ 0 :=
      heq.symm ▸ le_refl 0
    have hle := abs_le.mp hle0
    rw [neg_zero] at hle
    have h0 := le_antisymm hle.2 hle.1
    have := congrArg (· + (L2.sub (hilbertOp x) (truncHilbertOp n x)).seq i) h0
    rw [sub_eq_add_neg, add_assoc, add_comm (-_), add_neg_cancel, add_zero, zero_add] at this
    exact this
  have hsmall := hdiff_small _ (mul_pos hpos (inv_pos (ofNat_pos 1)))
  have hlt : abs ((remHilbertOp n x).seq i - (L2.sub (hilbertOp x) (truncHilbertOp n x)).seq i) * inv (ofNat 2) <
             abs ((remHilbertOp n x).seq i - (L2.sub (hilbertOp x) (truncHilbertOp n x)).seq i) := by
    have hsum : abs ((remHilbertOp n x).seq i - (L2.sub (hilbertOp x) (truncHilbertOp n x)).seq i) * inv (ofNat 2) +
                abs ((remHilbertOp n x).seq i - (L2.sub (hilbertOp x) (truncHilbertOp n x)).seq i) * inv (ofNat 2) =
                abs ((remHilbertOp n x).seq i - (L2.sub (hilbertOp x) (truncHilbertOp n x)).seq i) := by
      rw [← left_distrib]
      have h2f : ofNat 2 = 1 + 1 := ofNat_add 1 1
      have hi : inv (ofNat 2) + inv (ofNat 2) = ofNat 2 * inv (ofNat 2) := by
        rw [h2f, right_distrib, one_mul]
      rw [hi, mul_inv_cancel (Ne.symm (ofNat_pos 1).2), mul_one]
    conv => rhs; rw [← hsum]
    have := add_lt_add_left (mul_pos hpos (inv_pos (ofNat_pos 1)))
                            (abs ((remHilbertOp n x).seq i - (L2.sub (hilbertOp x) (truncHilbertOp n x)).seq i) * inv (ofNat 2))
    rw [add_zero] at this; exact this
  exact not_le_of_lt hlt hsmall

/-! ### Lower Bound and Resolution of Open Question 6 -/

theorem inv_sqrt_mul_inv_sqrt {a : R} (ha : 0 < a) : inv (sqrt a) * inv (sqrt a) = inv a := by
  have hs := sqrt_pos ha
  have h1 : (sqrt a * sqrt a) * (inv (sqrt a) * inv (sqrt a)) = 1 := by
    rw [mul_assoc (sqrt a), ← mul_assoc (sqrt a) (inv (sqrt a)),
        mul_inv_cancel (Ne.symm hs.2), one_mul, mul_inv_cancel (Ne.symm hs.2)]
  rw [sqrt_mul_sqrt ha.1] at h1
  have h2 := congrArg (inv a * ·) h1
  rw [← mul_assoc, mul_comm (inv a) a, mul_inv_cancel (Ne.symm ha.2), one_mul, mul_one] at h2
  exact h2

theorem inv_mul_sqrt {a : R} (ha : 0 < a) : inv a * sqrt a = inv (sqrt a) := by
  rw [← inv_sqrt_mul_inv_sqrt ha, mul_assoc, mul_comm (inv (sqrt a)) (sqrt a),
      mul_inv_cancel (Ne.symm (sqrt_pos ha).2), mul_one]

/-- Explicit finitely supported test vector `x^{(n,N)}_i = 1 / sqrt(i + 1)` for `n ≤ i < N`. -/
noncomputable def testVec (n N : Nat) : L2 where
  seq := fun i => if n ≤ i ∧ i < N then inv (sqrt (ofNat (i + 1))) else 0
  bounded := by
    refine ⟨finSum N (fun i => inv (ofNat (i + 1))), fun M => ?_⟩
    have hpt : ∀ i, (if n ≤ i ∧ i < N then inv (sqrt (ofNat (i + 1))) else 0) *
                    (if n ≤ i ∧ i < N then inv (sqrt (ofNat (i + 1))) else 0) ≤
                    if i < N then inv (ofNat (i + 1)) else 0 := by
      intro i
      by_cases h : n ≤ i ∧ i < N
      · simp only [h, and_self, ↓reduceIte]
        rw [inv_sqrt_mul_inv_sqrt (ofNat_pos i)]; exact le_refl _
      · simp only [h, ↓reduceIte, zero_mul]
        split
        · exact (inv_pos (ofNat_pos i)).1
        · exact le_refl 0
    have h1 : finSum M (fun i => (if n ≤ i ∧ i < N then inv (sqrt (ofNat (i + 1))) else 0) *
                                 (if n ≤ i ∧ i < N then inv (sqrt (ofNat (i + 1))) else 0)) ≤
              finSum (max M N) (fun i => if i < N then inv (ofNat (i + 1)) else 0) :=
      le_trans (finSum_le fun i _ => hpt i)
               (finSum_mono_len (Nat.le_max_left M N) (fun i => by
                 split; exact (inv_pos (ofNat_pos i)).1; exact le_refl 0))
    rw [finSum_split N (max M N) (Nat.le_max_right M N)] at h1
    have htail : finSum (max M N - N) (fun k => if N + k < N then inv (ofNat (N + k + 1)) else 0) = 0 := by
      have hc : finSum (max M N - N) (fun k => if N + k < N then inv (ofNat (N + k + 1)) else 0) =
                finSum (max M N - N) (fun _ => (0 : R)) :=
        finSum_congr fun k _ => by
          have hnot : ¬ (N + k < N) := by omega
          simp only [hnot, ↓reduceIte]
      rw [hc, finSum_zeros]
    have hhead : finSum N (fun i => if i < N then inv (ofNat (i + 1)) else 0) =
                 finSum N (fun i => inv (ofNat (i + 1))) :=
      finSum_congr fun i hi => by simp only [hi, ↓reduceIte]
    rw [htail, hhead, add_zero] at h1
    exact h1

/-- Exact squared norm of `testVec n N` for `n ≤ N`. -/
theorem testVec_normSq {n N : Nat} (hnN : n ≤ N) :
    L2.normSq (testVec n N) = finSum (N - n) (fun k => inv (ofNat (n + k + 1))) := by
  have hsq_eq : ∀ i, (testVec n N).seq i * (testVec n N).seq i =
                     if n ≤ i ∧ i < N then inv (ofNat (i + 1)) else 0 := by
    intro i; dsimp only [testVec]
    by_cases h : n ≤ i ∧ i < N
    · simp only [h, and_self, ↓reduceIte]; exact inv_sqrt_mul_inv_sqrt (ofNat_pos i)
    · simp only [h, ↓reduceIte, zero_mul]
  have hN_sum : finSum N (fun i => (testVec n N).seq i * (testVec n N).seq i) =
                finSum (N - n) (fun k => inv (ofNat (n + k + 1))) := by
    rw [finSum_split n N hnN]
    have hfront : finSum n (fun i => (testVec n N).seq i * (testVec n N).seq i) = 0 := by
      have hc : finSum n (fun i => (testVec n N).seq i * (testVec n N).seq i) = finSum n (fun _ => (0 : R)) :=
        finSum_congr fun i hi => by
          rw [hsq_eq i]
          have hnot : ¬ (n ≤ i ∧ i < N) := by omega
          simp only [hnot, ↓reduceIte]
      rw [hc, finSum_zeros]
    have hback : finSum (N - n) (fun k => (testVec n N).seq (n + k) * (testVec n N).seq (n + k)) =
                 finSum (N - n) (fun k => inv (ofNat (n + k + 1))) :=
      finSum_congr fun k hk => by
        rw [hsq_eq (n + k)]
        have hok : n ≤ n + k ∧ n + k < N := by omega
        simp only [hok, and_self, ↓reduceIte]
    rw [hfront, hback, zero_add]
  apply le_antisymm
  · apply L2.normSq_le; intro M
    by_cases hMN : M ≤ N
    · rw [← hN_sum]; exact finSum_mono_len hMN (fun i => sq_nonneg _)
    · have hNM : N ≤ M := by omega
      rw [finSum_split N M hNM, hN_sum]
      have htail : finSum (M - N) (fun k => (testVec n N).seq (N + k) * (testVec n N).seq (N + k)) = 0 := by
        have hc : finSum (M - N) (fun k => (testVec n N).seq (N + k) * (testVec n N).seq (N + k)) =
                  finSum (M - N) (fun _ => (0 : R)) :=
          finSum_congr fun k _ => by
            rw [hsq_eq (N + k)]
            have hnot : ¬ (n ≤ N + k ∧ N + k < N) := by omega
            simp only [hnot, ↓reduceIte]
        rw [hc, finSum_zeros]
      rw [htail, add_zero]; exact le_refl _
  · rw [← hN_sum]; exact L2.finSum_sq_le_normSq (testVec n N) N

/-- For a finitely supported vector `testVec n N`, `(remHilbertOp n (testVec n N)).seq i`
    reduces to the finite sum over `j ∈ [n, N)`. -/
theorem remHilbertOp_testVec_coord {n N i : Nat} (hnN : n ≤ N) (hni : n ≤ i) :
    (remHilbertOp n (testVec n N)).seq i =
    finSum (N - n) (fun k => hilbertEntry i (n + k) * inv (sqrt (ofNat (n + k + 1)))) := by
  -- Every coordinate of testVec is ≥ 0 and vanishes for j ≥ N
  have hnn : ∀ j, 0 ≤ (testVec n N).seq j := fun j => by
    dsimp only [testVec]; split
    · exact (inv_pos (sqrt_pos (ofNat_pos j))).1
    · exact le_refl 0
  have hneg0 : remCoordNeg n (testVec n N) i = 0 := by
    have hK0 : ∀ K, finSum K (fun j => remHilbertEntry n i j * negPart ((testVec n N).seq j)) = 0 := by
      intro K
      have hc : finSum K (fun j => remHilbertEntry n i j * negPart ((testVec n N).seq j)) =
                finSum K (fun _ => (0 : R)) :=
        finSum_congr fun j _ => by
          unfold negPart; simp only [hnn j, ↓reduceIte, mul_zero]
      rw [hc, finSum_zeros]
    apply le_antisymm
    · apply sSup_le ⟨0, 0, rfl⟩; rintro y ⟨K, rfl⟩; rw [hK0 K]; exact le_refl 0
    · apply le_sSup ⟨0, fun y ⟨K, hK⟩ => hK ▸ (hK0 K ▸ le_refl 0)⟩; exact ⟨0, (hK0 0).symm⟩
  have hpos_val : ∀ K, N ≤ K →
      finSum K (fun j => remHilbertEntry n i j * posPart ((testVec n N).seq j)) =
      finSum (N - n) (fun k => hilbertEntry i (n + k) * inv (sqrt (ofNat (n + k + 1)))) := by
    intro K hNK
    rw [finSum_split N K hNK, finSum_split n N hnN]
    have h1 : finSum n (fun j => remHilbertEntry n i j * posPart ((testVec n N).seq j)) = 0 := by
      have hc : finSum n (fun j => remHilbertEntry n i j * posPart ((testVec n N).seq j)) =
                finSum n (fun _ => (0 : R)) :=
        finSum_congr fun j hj => by
          unfold posPart; simp only [hnn j, ↓reduceIte]
          dsimp only [testVec]
          have hnot : ¬ (n ≤ j ∧ j < N) := by omega
          simp only [hnot, ↓reduceIte, mul_zero]
      rw [hc, finSum_zeros]
    have h3 : finSum (K - N) (fun k => remHilbertEntry n i (N + k) * posPart ((testVec n N).seq (N + k))) = 0 := by
      have hc : finSum (K - N) (fun k => remHilbertEntry n i (N + k) * posPart ((testVec n N).seq (N + k))) =
                finSum (K - N) (fun _ => (0 : R)) :=
        finSum_congr fun k _ => by
          unfold posPart; simp only [hnn (N + k), ↓reduceIte]
          dsimp only [testVec]
          have hnot : ¬ (n ≤ N + k ∧ N + k < N) := by omega
          simp only [hnot, ↓reduceIte, mul_zero]
      rw [hc, finSum_zeros]
    have h2 : finSum (N - n) (fun k => remHilbertEntry n i (n + k) * posPart ((testVec n N).seq (n + k))) =
              finSum (N - n) (fun k => hilbertEntry i (n + k) * inv (sqrt (ofNat (n + k + 1)))) :=
      finSum_congr fun k hk => by
        unfold posPart remHilbertEntry truncHilbertEntry
        simp only [hnn (n + k), ↓reduceIte]
        have hnoti : ¬ (i < n) := by omega
        simp only [hnoti, false_and, ↓reduceIte, sub_eq_add_neg, neg_zero, add_zero]
        dsimp only [testVec]
        have hok : n ≤ n + k ∧ n + k < N := by omega
        simp only [hok, and_self, ↓reduceIte]
    rw [h1, h2, h3, zero_add, add_zero]
  have hpos_eq : remCoordPos n (testVec n N) i =
                 finSum (N - n) (fun k => hilbertEntry i (n + k) * inv (sqrt (ofNat (n + k + 1)))) := by
    apply le_antisymm
    · apply sSup_le ⟨0, 0, rfl⟩
      rintro y ⟨K, rfl⟩
      have hmono := finSum_mono_len (Nat.le_max_left K N)
        (f := fun j => remHilbertEntry n i j * posPart ((testVec n N).seq j))
        (fun j => mul_nonneg (remHilbertEntry_nonneg n i j) (posPart_nonneg _))
      rw [hpos_val (max K N) (Nat.le_max_right K N)] at hmono
      exact hmono
    · rw [← hpos_val N (Nat.le_refl N)]
      apply le_sSup
      · refine ⟨finSum (N - n) (fun k => hilbertEntry i (n + k) * inv (sqrt (ofNat (n + k + 1)))), ?_⟩
        rintro y ⟨K, rfl⟩
        have hmono := finSum_mono_len (Nat.le_max_left K N)
          (f := fun j => remHilbertEntry n i j * posPart ((testVec n N).seq j))
          (fun j => mul_nonneg (remHilbertEntry_nonneg n i j) (posPart_nonneg _))
        rw [hpos_val (max K N) (Nat.le_max_right K N)] at hmono
        exact hmono
      · exact ⟨N, rfl⟩
  dsimp only [remHilbertOp, remCoord]
  rw [hpos_eq, hneg0, sub_eq_add_neg, neg_zero, add_zero]

/-- Elementary step bound for the lower bound:
    `2 * (arctan(sqrt((j+2)/(i+1))) - arctan(sqrt((j+1)/(i+1)))) ≤ sqrt(i+1) / ((i+j+1) * sqrt(j+1))`. -/
theorem lower_step_bound (i j : Nat) :
    ofNat 2 * (arctan (sqrt (ofNat (j + 2) * inv (ofNat (i + 1)))) -
               arctan (sqrt (ofNat (j + 1) * inv (ofNat (i + 1))))) ≤
    sqrt (ofNat (i + 1)) * hilbertEntry i j * inv (sqrt (ofNat (j + 1))) := by
  let a := ofNat (i + 1)
  have ha : 0 < a := ofNat_pos i
  let u := sqrt (ofNat (j + 1) * inv a)
  let v := sqrt (ofNat (j + 2) * inv a)
  have hu_pos : 0 < u := sqrt_pos (mul_pos (ofNat_pos j) (inv_pos ha))
  have huv : u ≤ v := sqrt_le_sqrt (mul_le_mul_of_nonneg_right (ofNat_le.mpr (Nat.le_succ _)) (inv_pos ha).1)
  have h1 : arctan v - arctan u ≤ (v - u) * invOnePlusSq u := arctan_sub_le hu_pos.1 huv
  have h2 := mul_le_mul_of_nonneg_left h1 (ofNat_pos 1).1
  -- Show 2 * (v - u) ≤ inv (sqrt (ofNat (j + 1))) * inv (sqrt a)
  have hdiff_v_u : ofNat 2 * (v - u) ≤ inv (sqrt (ofNat (j + 1))) * inv (sqrt a) := by
    have hv_eq : v = sqrt (ofNat (j + 2)) * inv (sqrt a) := by
      dsimp only [v]; rw [sqrt_mul (ofNat_pos (j + 1)).1 (inv_pos ha).1, sqrt_inv ha]
    have hu_eq : u = sqrt (ofNat (j + 1)) * inv (sqrt a) := by
      dsimp only [u]; rw [sqrt_mul (ofNat_pos j).1 (inv_pos ha).1, sqrt_inv ha]
    rw [hv_eq, hu_eq, sub_eq_add_neg, ← neg_mul, ← right_distrib, ← mul_assoc]
    -- Show 2 * (sqrt(j+2) - sqrt(j+1)) ≤ inv (sqrt (j+1))
    have hsq_diff : (sqrt (ofNat (j + 2)) - sqrt (ofNat (j + 1))) *
                    (sqrt (ofNat (j + 2)) + sqrt (ofNat (j + 1))) = 1 := by
      rw [sub_eq_add_neg, right_distrib, left_distrib, neg_mul, left_distrib, neg_add,
          mul_comm (sqrt (ofNat (j + 1))) (sqrt (ofNat (j + 2))), add_assoc,
          ← add_assoc (sqrt (ofNat (j + 2)) * sqrt (ofNat (j + 1))), add_neg_cancel, zero_add,
          sqrt_mul_sqrt (ofNat_pos (j + 1)).1, sqrt_mul_sqrt (ofNat_pos j).1,
          ofNat_add (j + 1) 1, ofNat_one, add_comm (ofNat (j + 1)) 1, add_assoc, add_neg_cancel, add_zero]
    have hsum_ge : ofNat 2 * sqrt (ofNat (j + 1)) ≤ sqrt (ofNat (j + 2)) + sqrt (ofNat (j + 1)) := by
      have h2f : ofNat 2 = 1 + 1 := ofNat_add 1 1
      rw [h2f, right_distrib, one_mul]
      exact add_le_add_right (sqrt_le_sqrt (ofNat_le.mpr (Nat.le_succ _))) _
    have h2s_pos : 0 < ofNat 2 * sqrt (ofNat (j + 1)) := mul_pos (ofNat_pos 1) (sqrt_pos (ofNat_pos j))
    have hsub_nn : 0 ≤ sqrt (ofNat (j + 2)) - sqrt (ofNat (j + 1)) :=
      sub_nonneg.mpr (sqrt_le_sqrt (ofNat_le.mpr (Nat.le_succ _)))
    have hmul1 : (sqrt (ofNat (j + 2)) - sqrt (ofNat (j + 1))) * (ofNat 2 * sqrt (ofNat (j + 1))) ≤ 1 := by
      rw [← hsq_diff]
      exact mul_le_mul_of_nonneg_left hsum_ge hsub_nn
    have hmul2 := mul_le_mul_of_nonneg_right hmul1 (inv_pos (sqrt_pos (ofNat_pos j))).1
    rw [one_mul, mul_assoc (sqrt (ofNat (j + 2)) - sqrt (ofNat (j + 1))),
        mul_assoc (ofNat 2), mul_inv_cancel (Ne.symm (sqrt_pos (ofNat_pos j)).2),
        mul_one, mul_comm _ (ofNat 2)] at hmul2
    exact mul_le_mul_of_nonneg_right hmul2 (inv_pos (sqrt_pos ha)).1
  -- Show invOnePlusSq u = a * inv (ofNat (i + j + 2)) ≤ a * hilbertEntry i j
  have h1u : invOnePlusSq u ≤ a * hilbertEntry i j := by
    unfold invOnePlusSq hilbertEntry
    have hu2 : 1 + u * u = ofNat (i + j + 2) * inv a := by
      dsimp only [u]; rw [sqrt_mul_sqrt (mul_nonneg (ofNat_pos j).1 (inv_pos ha).1)]
      have h1a : (1 : R) = a * inv a := (mul_inv_cancel (Ne.symm ha.2)).symm
      rw [h1a, ← right_distrib]; congr 1
      dsimp only [a]; rw [← ofNat_add]; congr 1; omega
    have hinv_u2 : inv (1 + u * u) = a * inv (ofNat (i + j + 2)) := by
      rw [hu2]
      have h1' : (ofNat (i + j + 2) * inv a) * (a * inv (ofNat (i + j + 2))) = 1 := by
        rw [mul_assoc (ofNat (i + j + 2)), ← mul_assoc (inv a) a, mul_comm (inv a) a,
            mul_inv_cancel (Ne.symm ha.2), one_mul, mul_inv_cancel (Ne.symm (ofNat_pos (i + j + 1)).2)]
      have h2' := congrArg (inv (ofNat (i + j + 2) * inv a) * ·) h1'
      have hpos' := mul_pos (ofNat_pos (i + j + 1)) (inv_pos ha)
      rw [← mul_assoc, mul_comm (inv _), mul_inv_cancel (Ne.symm hpos'.2), one_mul, mul_one] at h2'
      exact h2'.symm
    rw [hinv_u2]
    exact mul_le_mul_of_nonneg_left (inv_le_inv (ofNat_pos (i + j)) (ofNat_le.mpr (by omega))) ha.1
  -- Combine hdiff_v_u and h1u
  have hcomb : ofNat 2 * ((v - u) * invOnePlusSq u) ≤
               (inv (sqrt (ofNat (j + 1))) * inv (sqrt a)) * (a * hilbertEntry i j) := by
    rw [← mul_assoc]
    exact le_trans (mul_le_mul_of_nonneg_right hdiff_v_u (invOnePlusSq_pos u).1)
                   (mul_le_mul_of_nonneg_left h1u (mul_nonneg (inv_pos (sqrt_pos (ofNat_pos j))).1 (inv_pos (sqrt_pos ha)).1))
  have hsimp : (inv (sqrt (ofNat (j + 1))) * inv (sqrt a)) * (a * hilbertEntry i j) =
               sqrt a * hilbertEntry i j * inv (sqrt (ofNat (j + 1))) := by
    have hca : inv (sqrt a) * a = sqrt a := by
      have h1 : inv (sqrt a) * (sqrt a * sqrt a) = sqrt a := by
        rw [← mul_assoc, mul_comm (inv (sqrt a)), mul_inv_cancel (Ne.symm (sqrt_pos ha).2), one_mul]
      rw [sqrt_mul_sqrt ha.1] at h1; exact h1
    rw [mul_assoc (inv (sqrt (ofNat (j + 1)))), ← mul_assoc (inv (sqrt a)) a, hca,
        mul_comm (inv (sqrt (ofNat (j + 1))))]
  rw [hsimp] at hcomb
  exact le_trans h2 hcomb

/-- Row lower bound for `remHilbertOp n (testVec n N)` at index `i ≥ n`. -/
theorem row_lower_bound {n N i : Nat} (hnN : n ≤ N) (hni : n ≤ i) :
    pi - ofNat 2 * sqrt (ofNat (i + 1) * inv (ofNat (N + 1))) -
         ofNat 2 * sqrt (ofNat (n + 1) * inv (ofNat (i + 1))) ≤
    sqrt (ofNat (i + 1)) * (remHilbertOp n (testVec n N)).seq i := by
  rw [remHilbertOp_testVec_coord hnN hni, ← finSum_mul_left]
  have h1 : finSum (N - n) (fun k =>
              ofNat 2 * (arctan (sqrt (ofNat (n + (k + 1) + 1) * inv (ofNat (i + 1)))) -
                         arctan (sqrt (ofNat (n + k + 1) * inv (ofNat (i + 1)))))) ≤
            finSum (N - n) (fun k =>
              sqrt (ofNat (i + 1)) * (hilbertEntry i (n + k) * inv (sqrt (ofNat (n + k + 1))))) :=
    finSum_le fun k _ => by
      have heq : n + (k + 1) + 1 = n + k + 2 := by omega
      rw [heq, ← mul_assoc]; exact lower_step_bound i (n + k)
  rw [finSum_mul_left (N - n) (ofNat 2),
      finSum_telescope (N - n) (fun k => arctan (sqrt (ofNat (n + k + 1) * inv (ofNat (i + 1)))))] at h1
  have hNn : n + (N - n) + 1 = N + 1 := by omega
  have hn0 : n + 0 + 1 = n + 1 := by omega
  rw [hNn, hn0] at h1
  -- Rewrite 2 * arctan(sqrt((N+1)/(i+1))) = pi - 2 * arctan(sqrt((i+1)/(N+1)))
  have hinv_arg : inv (sqrt (ofNat (N + 1) * inv (ofNat (i + 1)))) =
                  sqrt (ofNat (i + 1) * inv (ofNat (N + 1))) := by
    have hpos1 := mul_pos (ofNat_pos N) (inv_pos (ofNat_pos i))
    rw [← sqrt_inv hpos1]
    congr 1
    have h1' : (ofNat (N + 1) * inv (ofNat (i + 1))) * (ofNat (i + 1) * inv (ofNat (N + 1))) = 1 := by
      rw [mul_assoc (ofNat (N + 1)), ← mul_assoc (inv (ofNat (i + 1))),
          mul_comm (inv (ofNat (i + 1))), mul_inv_cancel (Ne.symm (ofNat_pos i).2), one_mul,
          mul_inv_cancel (Ne.symm (ofNat_pos N).2)]
    have h2' := congrArg (inv (ofNat (N + 1) * inv (ofNat (i + 1))) * ·) h1'
    rw [← mul_assoc, mul_comm (inv _), mul_inv_cancel (Ne.symm hpos1.2), one_mul, mul_one] at h2'
    exact h2'.symm
  have hpi_eq : ofNat 2 * arctan (sqrt (ofNat (N + 1) * inv (ofNat (i + 1)))) =
                pi - ofNat 2 * arctan (sqrt (ofNat (i + 1) * inv (ofNat (N + 1)))) := by
    have h := two_mul_arctan_add_inv (sqrt_pos (mul_pos (ofNat_pos N) (inv_pos (ofNat_pos i))))
    rw [hinv_arg] at h
    have h2 := congrArg (· + -(ofNat 2 * arctan (sqrt (ofNat (i + 1) * inv (ofNat (N + 1)))))) h
    rw [add_assoc, add_neg_cancel, add_zero] at h2
    exact h2
  rw [sub_eq_add_neg (arctan (sqrt (ofNat (N + 1) * inv (ofNat (i + 1))))),
      left_distrib, mul_neg, hpi_eq] at h1
  have hb1 : arctan (sqrt (ofNat (i + 1) * inv (ofNat (N + 1)))) ≤
             sqrt (ofNat (i + 1) * inv (ofNat (N + 1))) := arctan_le_self (sqrt_nonneg _)
  have hb2 : arctan (sqrt (ofNat (n + 1) * inv (ofNat (i + 1)))) ≤
             sqrt (ofNat (n + 1) * inv (ofNat (i + 1))) := arctan_le_self (sqrt_nonneg _)
  have hge : pi - ofNat 2 * sqrt (ofNat (i + 1) * inv (ofNat (N + 1))) -
             ofNat 2 * sqrt (ofNat (n + 1) * inv (ofNat (i + 1))) ≤
             pi - ofNat 2 * arctan (sqrt (ofNat (i + 1) * inv (ofNat (N + 1)))) +
             -(ofNat 2 * arctan (sqrt (ofNat (n + 1) * inv (ofNat (i + 1))))) := by
    apply add_le_add
    · exact add_le_add_left (neg_le_neg (mul_le_mul_of_nonneg_left hb1 (ofNat_pos 1).1)) pi
    · exact neg_le_neg (mul_le_mul_of_nonneg_left hb2 (ofNat_pos 1).1)
  exact le_trans hge h1

/-- Elementary telescoping bound: `∑_{k=0}^{N-1} 1 / sqrt(k + 1) ≤ 2 * sqrt(N + 1)`. -/
theorem sum_inv_sqrt_le (N : Nat) :
    finSum N (fun k => inv (sqrt (ofNat (k + 1)))) ≤ ofNat 2 * sqrt (ofNat (N + 1)) := by
  have hstep : ∀ k : Nat, inv (sqrt (ofNat (k + 1))) ≤ ofNat 2 * (sqrt (ofNat (k + 1)) - sqrt (ofNat k)) := by
    intro k
    have hsq_diff : (sqrt (ofNat (k + 1)) - sqrt (ofNat k)) *
                    (sqrt (ofNat (k + 1)) + sqrt (ofNat k)) = 1 := by
      rw [sub_eq_add_neg, right_distrib, left_distrib, neg_mul, left_distrib, neg_add,
          mul_comm (sqrt (ofNat k)) (sqrt (ofNat (k + 1))), add_assoc,
          ← add_assoc (sqrt (ofNat (k + 1)) * sqrt (ofNat k)), add_neg_cancel, zero_add,
          sqrt_mul_sqrt (ofNat_pos k).1, sqrt_mul_sqrt (ofNat_le.mpr (Nat.zero_le k)),
          ofNat_add k 1, ofNat_one, add_comm (ofNat k) 1, add_assoc, add_neg_cancel, add_zero]
    have hsum_le : sqrt (ofNat (k + 1)) + sqrt (ofNat k) ≤ ofNat 2 * sqrt (ofNat (k + 1)) := by
      have h2f : ofNat 2 = 1 + 1 := ofNat_add 1 1
      rw [h2f, right_distrib, one_mul]
      exact add_le_add_left (sqrt_le_sqrt (ofNat_le.mpr (Nat.le_succ k))) _
    have hsub_nn : 0 ≤ sqrt (ofNat (k + 1)) - sqrt (ofNat k) :=
      sub_nonneg.mpr (sqrt_le_sqrt (ofNat_le.mpr (Nat.le_succ k)))
    have h1 : 1 ≤ (sqrt (ofNat (k + 1)) - sqrt (ofNat k)) * (ofNat 2 * sqrt (ofNat (k + 1))) := by
      rw [← hsq_diff]; exact mul_le_mul_of_nonneg_left hsum_le hsub_nn
    have h2 := mul_le_mul_of_nonneg_right h1 (inv_pos (sqrt_pos (ofNat_pos k))).1
    rw [one_mul, mul_assoc (sqrt (ofNat (k + 1)) - sqrt (ofNat k)), mul_assoc (ofNat 2),
        mul_inv_cancel (Ne.symm (sqrt_pos (ofNat_pos k)).2), mul_one, mul_comm _ (ofNat 2)] at h2
    exact h2
  have h1 := finSum_le (n := N) (fun k _ => hstep k)
  rw [finSum_mul_left N (ofNat 2), finSum_telescope N (fun k => sqrt (ofNat k))] at h1
  have hs0 : sqrt (ofNat 0) = 0 := by
    rw [ofNat_zero]
    have h00 : (0 : R) = 0 * 0 := (mul_zero 0).symm
    conv => lhs; rw [h00]
    exact sqrt_sq (le_refl 0)
  rw [hs0, sub_eq_add_neg, neg_zero, add_zero] at h1
  exact le_trans h1 (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (ofNat_le.mpr (Nat.le_succ N))) (ofNat_pos 1).1)

/-- Elementary telescoping bound for `k ≥ 1`:
    `1 / ((k + 1) * sqrt(k + 1)) ≤ 2 * (1 / sqrt k - 1 / sqrt(k + 1))`. -/
theorem inv_three_halves_step (k : Nat) (hk : 1 ≤ k) :
    inv (ofNat (k + 1)) * inv (sqrt (ofNat (k + 1))) ≤
    ofNat 2 * (inv (sqrt (ofNat k)) - inv (sqrt (ofNat (k + 1)))) := by
  have hk_pos : (0 : R) < ofNat k := by
    have : k = (k - 1) + 1 := by omega
    rw [this]; exact ofNat_pos _
  have hk1_pos : (0 : R) < ofNat (k + 1) := ofNat_pos k
  have hsk_pos : 0 < sqrt (ofNat k) := sqrt_pos hk_pos
  have hsk1_pos : 0 < sqrt (ofNat (k + 1)) := sqrt_pos hk1_pos
  -- inv(sqrt k) - inv(sqrt(k+1)) = (sqrt(k+1) - sqrt k) * inv(sqrt k) * inv(sqrt(k+1))
  have hdiff : inv (sqrt (ofNat k)) - inv (sqrt (ofNat (k + 1))) =
               (sqrt (ofNat (k + 1)) - sqrt (ofNat k)) * (inv (sqrt (ofNat k)) * inv (sqrt (ofNat (k + 1)))) := by
    rw [sub_eq_add_neg (sqrt (ofNat (k + 1))), right_distrib, neg_mul,
        ← mul_assoc (sqrt (ofNat (k + 1))), mul_comm (sqrt (ofNat (k + 1))) (inv (sqrt (ofNat k))),
        mul_assoc (inv (sqrt (ofNat k))), mul_inv_cancel (Ne.symm hsk1_pos.2), mul_one,
        ← mul_assoc (sqrt (ofNat k)), mul_inv_cancel (Ne.symm hsk_pos.2), one_mul, sub_eq_add_neg]
  -- And 2 * (sqrt(k+1) - sqrt k) ≥ inv(sqrt(k+1))
  have hsq_diff : (sqrt (ofNat (k + 1)) - sqrt (ofNat k)) *
                  (sqrt (ofNat (k + 1)) + sqrt (ofNat k)) = 1 := by
    rw [sub_eq_add_neg, right_distrib, left_distrib, neg_mul, left_distrib, neg_add,
        mul_comm (sqrt (ofNat k)) (sqrt (ofNat (k + 1))), add_assoc,
        ← add_assoc (sqrt (ofNat (k + 1)) * sqrt (ofNat k)), add_neg_cancel, zero_add,
        sqrt_mul_sqrt hk1_pos.1, sqrt_mul_sqrt hk_pos.1,
        ofNat_add k 1, ofNat_one, add_comm (ofNat k) 1, add_assoc, add_neg_cancel, add_zero]
  have hsum_le : sqrt (ofNat (k + 1)) + sqrt (ofNat k) ≤ ofNat 2 * sqrt (ofNat (k + 1)) := by
    have h2f : ofNat 2 = 1 + 1 := ofNat_add 1 1
    rw [h2f, right_distrib, one_mul]
    exact add_le_add_left (sqrt_le_sqrt (ofNat_le.mpr (Nat.le_succ k))) _
  have hsub_nn : 0 ≤ sqrt (ofNat (k + 1)) - sqrt (ofNat k) :=
    sub_nonneg.mpr (sqrt_le_sqrt (ofNat_le.mpr (Nat.le_succ k)))
  have hge1 : inv (sqrt (ofNat (k + 1))) ≤ ofNat 2 * (sqrt (ofNat (k + 1)) - sqrt (ofNat k)) := by
    have h1 : 1 ≤ (sqrt (ofNat (k + 1)) - sqrt (ofNat k)) * (ofNat 2 * sqrt (ofNat (k + 1))) := by
      rw [← hsq_diff]; exact mul_le_mul_of_nonneg_left hsum_le hsub_nn
    have h2 := mul_le_mul_of_nonneg_right h1 (inv_pos hsk1_pos).1
    rw [one_mul, mul_assoc (sqrt (ofNat (k + 1)) - sqrt (ofNat k)), mul_assoc (ofNat 2),
        mul_inv_cancel (Ne.symm hsk1_pos.2), mul_one, mul_comm _ (ofNat 2)] at h2
    exact h2
  have hge2 : inv (sqrt (ofNat (k + 1))) ≤ inv (sqrt (ofNat k)) :=
    inv_le_inv hsk_pos (sqrt_le_sqrt (ofNat_le.mpr (Nat.le_succ k)))
  have hinv_sq : inv (sqrt (ofNat (k + 1))) * inv (sqrt (ofNat (k + 1))) = inv (ofNat (k + 1)) :=
    inv_sqrt_mul_inv_sqrt hk1_pos
  rw [hdiff, ← mul_assoc (ofNat 2)]
  have hstep1 : inv (sqrt (ofNat (k + 1))) * (inv (sqrt (ofNat (k + 1))) * inv (sqrt (ofNat (k + 1)))) ≤
                (ofNat 2 * (sqrt (ofNat (k + 1)) - sqrt (ofNat k))) * (inv (sqrt (ofNat k)) * inv (sqrt (ofNat (k + 1)))) :=
    le_trans (mul_le_mul_of_nonneg_right hge1 (mul_nonneg (inv_pos hsk1_pos).1 (inv_pos hsk1_pos).1))
             (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hge2 (inv_pos hsk1_pos).1)
               (mul_nonneg (ofNat_pos 1).1 hsub_nn))
  rw [← mul_assoc (inv (sqrt (ofNat (k + 1)))), hinv_sq] at hstep1
  exact hstep1

/-- Second error term bound: `sqrt(n + 1) * ∑_{k=0}^{N-n-1} 1 / ((n+k+1) * sqrt(n+k+1)) ≤ 4`. -/
theorem sum_inv_three_halves_le {n N : Nat} (hnN : n ≤ N) :
    sqrt (ofNat (n + 1)) * finSum (N - n) (fun k => inv (ofNat (n + k + 1)) * inv (sqrt (ofNat (n + k + 1)))) ≤
    ofNat 4 := by
  by_cases hn0 : n = 0
  · subst hn0
    rw [Nat.sub_zero]
    have hs1 : sqrt (ofNat 1) = 1 := by
      rw [ofNat_one]
      have h11 : (1 : R) = 1 * 1 := (mul_one 1).symm
      conv => lhs; rw [h11]
      exact sqrt_sq zero_lt_one.1
    rw [hs1, one_mul]
    cases N with
    | zero => rw [finSum_zero]; exact (ofNat_pos 3).1
    | succ M =>
      rw [finSum_split 1 (M + 1) (by omega)]
      have hfirst : finSum 1 (fun k => inv (ofNat (0 + k + 1)) * inv (sqrt (ofNat (0 + k + 1)))) = 1 := by
        rw [finSum_succ, finSum_zero, zero_add, Nat.zero_add, hs1, ofNat_one]
        have hinv1 : inv (1 : R) = 1 := by
          have := mul_inv_cancel (Ne.symm zero_lt_one.2); rw [one_mul] at this; exact this
        rw [hinv1, mul_one]
      have hrest : finSum (M + 1 - 1) (fun k => inv (ofNat (0 + (1 + k) + 1)) * inv (sqrt (ofNat (0 + (1 + k) + 1)))) ≤
                   ofNat 2 := by
        have h1 : finSum (M + 1 - 1) (fun k => inv (ofNat (0 + (1 + k) + 1)) * inv (sqrt (ofNat (0 + (1 + k) + 1)))) ≤
                  finSum (M + 1 - 1) (fun k => ofNat 2 * (inv (sqrt (ofNat (1 + k))) - inv (sqrt (ofNat (1 + k + 1))))) :=
          finSum_le fun k _ => by
            have heq : 0 + (1 + k) + 1 = (1 + k) + 1 := by omega
            rw [heq]; exact inv_three_halves_step (1 + k) (by omega)
        rw [finSum_mul_left (M + 1 - 1) (ofNat 2)] at h1
        -- Negated telescope: ∑ (g k - g (k+1)) = g 0 - g m ≤ g 0 = 1
        have htele : finSum (M + 1 - 1) (fun k => inv (sqrt (ofNat (1 + k))) - inv (sqrt (ofNat (1 + k + 1)))) =
                     inv (sqrt (ofNat 1)) - inv (sqrt (ofNat (1 + (M + 1 - 1)))) := by
          have hneg : finSum (M + 1 - 1) (fun k => inv (sqrt (ofNat (1 + k))) - inv (sqrt (ofNat (1 + k + 1)))) =
                      -(finSum (M + 1 - 1) (fun k => inv (sqrt (ofNat (1 + (k + 1)))) - inv (sqrt (ofNat (1 + k))))) := by
            have hsum0 : finSum (M + 1 - 1) (fun k => inv (sqrt (ofNat (1 + k))) - inv (sqrt (ofNat (1 + k + 1)))) +
                         finSum (M + 1 - 1) (fun k => inv (sqrt (ofNat (1 + (k + 1)))) - inv (sqrt (ofNat (1 + k)))) = 0 := by
              rw [← finSum_add, ← finSum_zeros (M + 1 - 1)]
              apply finSum_congr; intro k _
              have heq : 1 + (k + 1) = 1 + k + 1 := by omega
              rw [heq]; simp only [sub_eq_add_neg]
              rw [add_assoc, ← add_assoc (-inv (sqrt (ofNat (1 + k + 1)))),
                  add_comm (-inv (sqrt (ofNat (1 + k + 1)))), add_neg_cancel, zero_add, add_neg_cancel]
            have h2 := congrArg (· + -(finSum (M + 1 - 1) (fun k => inv (sqrt (ofNat (1 + (k + 1)))) - inv (sqrt (ofNat (1 + k)))))) hsum0
            rw [add_assoc, add_neg_cancel, add_zero, zero_add] at h2; exact h2
          rw [hneg, finSum_telescope (M + 1 - 1) (fun k => inv (sqrt (ofNat (1 + k))))]
          rw [sub_eq_add_neg, neg_add, neg_neg, add_comm]; rfl
        rw [htele, hs1] at h1
        have hinv1 : inv (1 : R) = 1 := by
          have := mul_inv_cancel (Ne.symm zero_lt_one.2); rw [one_mul] at this; exact this
        rw [hinv1] at h1
        have hle1 : 1 - inv (sqrt (ofNat (1 + (M + 1 - 1)))) ≤ 1 := by
          have hpos' : 0 < ofNat (1 + (M + 1 - 1)) := by
            have : 1 + (M + 1 - 1) = M + 1 := by omega
            rw [this]; exact ofNat_pos M
          have := add_le_add_left (neg_le_neg (inv_pos (sqrt_pos hpos')).1) 1
          rw [neg_zero, add_zero] at this; exact this
        have h2 := mul_le_mul_of_nonneg_left hle1 (ofNat_pos 1).1
        rw [mul_one] at h2
        exact le_trans h1 h2
      rw [hfirst]
      have h34 : 1 + ofNat 2 ≤ ofNat 4 := by
        rw [← ofNat_one, ← ofNat_add]; exact ofNat_le.mpr (by omega)
      exact le_trans (add_le_add_left hrest 1) h34
  · have hn1 : 1 ≤ n := by omega
    have h1 : finSum (N - n) (fun k => inv (ofNat (n + k + 1)) * inv (sqrt (ofNat (n + k + 1)))) ≤
              finSum (N - n) (fun k => ofNat 2 * (inv (sqrt (ofNat (n + k))) - inv (sqrt (ofNat (n + k + 1))))) :=
      finSum_le fun k _ => inv_three_halves_step (n + k) (by omega)
    rw [finSum_mul_left (N - n) (ofNat 2)] at h1
    have htele : finSum (N - n) (fun k => inv (sqrt (ofNat (n + k))) - inv (sqrt (ofNat (n + k + 1)))) =
                 inv (sqrt (ofNat n)) - inv (sqrt (ofNat (n + (N - n)))) := by
      have hneg : finSum (N - n) (fun k => inv (sqrt (ofNat (n + k))) - inv (sqrt (ofNat (n + k + 1)))) =
                  -(finSum (N - n) (fun k => inv (sqrt (ofNat (n + (k + 1)))) - inv (sqrt (ofNat (n + k))))) := by
        have hsum0 : finSum (N - n) (fun k => inv (sqrt (ofNat (n + k))) - inv (sqrt (ofNat (n + k + 1)))) +
                     finSum (N - n) (fun k => inv (sqrt (ofNat (n + (k + 1)))) - inv (sqrt (ofNat (n + k)))) = 0 := by
          rw [← finSum_add, ← finSum_zeros (N - n)]
          apply finSum_congr; intro k _
          have heq : n + (k + 1) = n + k + 1 := by omega
          rw [heq]; simp only [sub_eq_add_neg]
          rw [add_assoc, ← add_assoc (-inv (sqrt (ofNat (n + k + 1)))),
              add_comm (-inv (sqrt (ofNat (n + k + 1)))), add_neg_cancel, zero_add, add_neg_cancel]
        have h2 := congrArg (· + -(finSum (N - n) (fun k => inv (sqrt (ofNat (n + (k + 1)))) - inv (sqrt (ofNat (n + k)))))) hsum0
        rw [add_assoc, add_neg_cancel, add_zero, zero_add] at h2; exact h2
      rw [hneg, finSum_telescope (N - n) (fun k => inv (sqrt (ofNat (n + k))))]
      rw [sub_eq_add_neg, neg_add, neg_neg, add_comm]; rfl
    rw [htele] at h1
    have hnn_end : 0 ≤ inv (sqrt (ofNat (n + (N - n)))) := by
      have hpos' : (0 : R) < ofNat (n + (N - n)) := by
        have : n + (N - n) = (n + (N - n) - 1) + 1 := by omega
        rw [this]; exact ofNat_pos _
      exact (inv_pos (sqrt_pos hpos')).1
    have hle_sn : inv (sqrt (ofNat n)) - inv (sqrt (ofNat (n + (N - n)))) ≤ inv (sqrt (ofNat n)) := by
      have := add_le_add_left (neg_le_neg hnn_end) (inv (sqrt (ofNat n)))
      rw [neg_zero, add_zero] at this; exact this
    have hsum_le := le_trans h1 (mul_le_mul_of_nonneg_left hle_sn (ofNat_pos 1).1)
    have hmul := mul_le_mul_of_nonneg_left hsum_le (sqrt_pos (ofNat_pos n)).1
    -- sqrt(n + 1) * (2 * inv(sqrt n)) ≤ 4, since sqrt(n + 1) ≤ 2 * sqrt n (i.e. n + 1 ≤ 4 * n)
    have hsn_le : sqrt (ofNat (n + 1)) ≤ ofNat 2 * sqrt (ofNat n) := by
      have hsq : ofNat (n + 1) ≤ (ofNat 2 * sqrt (ofNat n)) * (ofNat 2 * sqrt (ofNat n)) := by
        have h4n : (ofNat 2 * sqrt (ofNat n)) * (ofNat 2 * sqrt (ofNat n)) = ofNat (4 * n) := by
          rw [mul_assoc (ofNat 2), ← mul_assoc (sqrt (ofNat n)) (ofNat 2),
              mul_comm (sqrt (ofNat n)) (ofNat 2), mul_assoc (ofNat 2), ← mul_assoc (ofNat 2),
              sqrt_mul_sqrt (ofNat_le.mpr (Nat.zero_le n)), ← ofNat_mul, ← ofNat_mul]
        rw [h4n]; exact ofNat_le.mpr (by omega)
      have := sqrt_le_sqrt hsq
      rw [sqrt_sq (mul_nonneg (ofNat_pos 1).1 (sqrt_nonneg _))] at this
      exact this
    have hn_pos : (0 : R) < ofNat n := by
      have : n = (n - 1) + 1 := by omega
      rw [this]; exact ofNat_pos _
    have hbound4 : sqrt (ofNat (n + 1)) * (ofNat 2 * inv (sqrt (ofNat n))) ≤ ofNat 4 := by
      have h := mul_le_mul_of_nonneg_right hsn_le (mul_nonneg (ofNat_pos 1).1 (inv_pos (sqrt_pos hn_pos)).1)
      have hL : (ofNat 2 * sqrt (ofNat n)) * (ofNat 2 * inv (sqrt (ofNat n))) = ofNat 4 := by
        rw [mul_assoc (ofNat 2), ← mul_assoc (sqrt (ofNat n)) (ofNat 2),
            mul_comm (sqrt (ofNat n)) (ofNat 2), mul_assoc (ofNat 2),
            mul_inv_cancel (Ne.symm (sqrt_pos hn_pos).2), mul_one, ← ofNat_mul]
      rw [hL] at h; exact h
    exact le_trans hmul hbound4

/-- Quantitative Rayleigh-quotient lower bound for `remHilbertOp n` on `testVec n N`:
    `pi * ‖x‖_2^2 - 12 ≤ ∑_{i=n}^{N-1} x_i * ((H - H_n) x)_i`. -/
theorem rayleigh_lower_bound {n N : Nat} (hnN : n ≤ N) :
    pi * L2.normSq (testVec n N) - ofNat 12 ≤
    finSum N (fun i => (testVec n N).seq i * (remHilbertOp n (testVec n N)).seq i) := by
  -- Rewrite LHS sum over [n, N)
  have hRHS_eq : finSum N (fun i => (testVec n N).seq i * (remHilbertOp n (testVec n N)).seq i) =
                 finSum (N - n) (fun k => inv (ofNat (n + k + 1)) *
                   (sqrt (ofNat (n + k + 1)) * (remHilbertOp n (testVec n N)).seq (n + k))) := by
    rw [finSum_split n N hnN]
    have hfront : finSum n (fun i => (testVec n N).seq i * (remHilbertOp n (testVec n N)).seq i) = 0 := by
      have hc : finSum n (fun i => (testVec n N).seq i * (remHilbertOp n (testVec n N)).seq i) =
                finSum n (fun _ => (0 : R)) :=
        finSum_congr fun i hi => by
          dsimp only [testVec]; have hnot : ¬ (n ≤ i ∧ i < N) := by omega
          simp only [hnot, ↓reduceIte, zero_mul]
      rw [hc, finSum_zeros]
    rw [hfront, zero_add]
    apply finSum_congr; intro k hk
    dsimp only [testVec]
    have hok : n ≤ n + k ∧ n + k < N := by omega
    simp only [hok, and_self, ↓reduceIte]
    rw [← mul_assoc]
    congr 1
    exact (inv_mul_sqrt (ofNat_pos (n + k))).symm
  rw [hRHS_eq]
  have h1 : finSum (N - n) (fun k =>
              inv (ofNat (n + k + 1)) *
                (pi - ofNat 2 * sqrt (ofNat (n + k + 1) * inv (ofNat (N + 1))) -
                      ofNat 2 * sqrt (ofNat (n + 1) * inv (ofNat (n + k + 1))))) ≤
            finSum (N - n) (fun k =>
              inv (ofNat (n + k + 1)) *
                (sqrt (ofNat (n + k + 1)) * (remHilbertOp n (testVec n N)).seq (n + k))) :=
    finSum_le fun k _ => mul_le_mul_of_nonneg_left (row_lower_bound hnN (by omega)) (inv_pos (ofNat_pos (n + k))).1
  -- Split the LHS into 3 sums
  have hsplit : finSum (N - n) (fun k =>
                  inv (ofNat (n + k + 1)) *
                    (pi - ofNat 2 * sqrt (ofNat (n + k + 1) * inv (ofNat (N + 1))) -
                          ofNat 2 * sqrt (ofNat (n + 1) * inv (ofNat (n + k + 1))))) =
                pi * L2.normSq (testVec n N) -
                ofNat 2 * inv (sqrt (ofNat (N + 1))) *
                  finSum (N - n) (fun k => inv (sqrt (ofNat (n + k + 1)))) -
                ofNat 2 * (sqrt (ofNat (n + 1)) *
                  finSum (N - n) (fun k => inv (ofNat (n + k + 1)) * inv (sqrt (ofNat (n + k + 1))))) := by
    rw [testVec_normSq hnN]
    have hterm : ∀ k, inv (ofNat (n + k + 1)) *
                        (pi - ofNat 2 * sqrt (ofNat (n + k + 1) * inv (ofNat (N + 1))) -
                              ofNat 2 * sqrt (ofNat (n + 1) * inv (ofNat (n + k + 1)))) =
                      pi * inv (ofNat (n + k + 1)) -
                      (ofNat 2 * inv (sqrt (ofNat (N + 1)))) * inv (sqrt (ofNat (n + k + 1))) -
                      (ofNat 2 * sqrt (ofNat (n + 1))) * (inv (ofNat (n + k + 1)) * inv (sqrt (ofNat (n + k + 1)))) := by
      intro k
      have hk_pos := ofNat_pos (n + k)
      have hN_pos := ofNat_pos N
      have hn_pos := ofNat_pos n
      simp only [sub_eq_add_neg, left_distrib, mul_neg]
      congr 1
      · congr 1
        · exact mul_comm _ pi
        · congr 1
          rw [sqrt_mul hk_pos.1 (inv_pos hN_pos).1, sqrt_inv hN_pos]
          have hinv_s : inv (ofNat (n + k + 1)) * sqrt (ofNat (n + k + 1)) = inv (sqrt (ofNat (n + k + 1))) :=
            inv_mul_sqrt hk_pos
          rw [← mul_assoc (inv (ofNat (n + k + 1))) (ofNat 2),
              mul_comm (inv (ofNat (n + k + 1))) (ofNat 2), mul_assoc (ofNat 2),
              ← mul_assoc (inv (ofNat (n + k + 1))) (sqrt (ofNat (n + k + 1))), hinv_s,
              mul_comm (inv (sqrt (ofNat (n + k + 1)))), ← mul_assoc (ofNat 2)]
      · congr 1
        rw [sqrt_mul hn_pos.1 (inv_pos hk_pos).1, sqrt_inv hk_pos]
        rw [← mul_assoc (inv (ofNat (n + k + 1))) (ofNat 2),
            mul_comm (inv (ofNat (n + k + 1))) (ofNat 2), mul_assoc (ofNat 2),
            ← mul_assoc (inv (ofNat (n + k + 1))) (sqrt (ofNat (n + 1))),
            mul_comm (inv (ofNat (n + k + 1))) (sqrt (ofNat (n + 1))),
            mul_assoc (sqrt (ofNat (n + 1))), ← mul_assoc (ofNat 2)]
    rw [finSum_congr (fun k _ => hterm k), finSum_sub, finSum_sub,
        finSum_mul_left, finSum_mul_left, finSum_mul_left, mul_assoc (ofNat 2) (sqrt (ofNat (n + 1)))]
  rw [hsplit] at h1
  -- Bound the two error terms: first ≤ 4, second ≤ 8, total ≤ 12!
  have herr1 : ofNat 2 * inv (sqrt (ofNat (N + 1))) *
               finSum (N - n) (fun k => inv (sqrt (ofNat (n + k + 1)))) ≤ ofNat 4 := by
    have htail_le : finSum (N - n) (fun k => inv (sqrt (ofNat (n + k + 1)))) ≤
                    finSum N (fun i => inv (sqrt (ofNat (i + 1)))) := by
      rw [finSum_split n N hnN (fun i => inv (sqrt (ofNat (i + 1))))]
      have hnn := finSum_nonneg (n := n) (f := fun i => inv (sqrt (ofNat (i + 1))))
                    (fun i _ => (inv_pos (sqrt_pos (ofNat_pos i))).1)
      have := add_le_add_right hnn (finSum (N - n) (fun k => inv (sqrt (ofNat (n + k + 1)))))
      rw [zero_add] at this; exact this
    have hsum := le_trans htail_le (sum_inv_sqrt_le N)
    have hmul := mul_le_mul_of_nonneg_left hsum (mul_nonneg (ofNat_pos 1).1 (inv_pos (sqrt_pos (ofNat_pos N))).1)
    have hR : ofNat 2 * inv (sqrt (ofNat (N + 1))) * (ofNat 2 * sqrt (ofNat (N + 1))) = ofNat 4 := by
      rw [mul_assoc (ofNat 2), ← mul_assoc (inv (sqrt (ofNat (N + 1)))) (ofNat 2),
          mul_comm (inv (sqrt (ofNat (N + 1)))) (ofNat 2), mul_assoc (ofNat 2),
          mul_comm (inv (sqrt (ofNat (N + 1)))),
          mul_inv_cancel (Ne.symm (sqrt_pos (ofNat_pos N)).2), mul_one, ← ofNat_mul]
    rw [hR] at hmul; exact hmul
  have herr2 : ofNat 2 * (sqrt (ofNat (n + 1)) *
               finSum (N - n) (fun k => inv (ofNat (n + k + 1)) * inv (sqrt (ofNat (n + k + 1))))) ≤ ofNat 8 := by
    have h := mul_le_mul_of_nonneg_left (sum_inv_three_halves_le hnN) (ofNat_pos 1).1
    rw [← ofNat_mul] at h; exact h
  have h12 : ofNat 12 = ofNat 4 + ofNat 8 := (ofNat_add 4 8).symm
  have hge : pi * L2.normSq (testVec n N) - ofNat 12 ≤
             pi * L2.normSq (testVec n N) -
             ofNat 2 * inv (sqrt (ofNat (N + 1))) *
               finSum (N - n) (fun k => inv (sqrt (ofNat (n + k + 1)))) -
             ofNat 2 * (sqrt (ofNat (n + 1)) *
               finSum (N - n) (fun k => inv (ofNat (n + k + 1)) * inv (sqrt (ofNat (n + k + 1))))) := by
    rw [h12, sub_eq_add_neg, neg_add, ← add_assoc]
    exact add_le_add (add_le_add_left (neg_le_neg herr1) _) (neg_le_neg herr2)
  exact le_trans hge h1

/-- Divergence of the harmonic tail: for every `n : Nat` and `B : R`,
    there exists `N > n` with `B < ∑_{k=0}^{N-n-1} 1 / (n + k + 1)`. -/
theorem harmonic_tail_unbounded (n : Nat) (B : R) :
    ∃ N : Nat, n < N ∧ B < finSum (N - n) (fun k => inv (ofNat (n + k + 1))) := by
  -- Prove by induction on m: for M_m = (n + 1) * 2^m, ∑_{k=0}^{M_m - n - 1} 1/(n+k+1) ≥ m / 2
  have hblock : ∀ m : Nat,
      ofNat m * inv (ofNat 2) ≤
      finSum ((n + 1) * pow2 m - n) (fun k => inv (ofNat (n + k + 1))) := by
    intro m; induction m with
    | zero =>
      rw [ofNat_zero, zero_mul]
      exact finSum_nonneg fun k _ => (inv_pos (ofNat_pos (n + k))).1
    | succ m ih =>
      let L := (n + 1) * pow2 m
      have hL_ge : n < L := by
        have hp : 1 ≤ pow2 m := pow2_pos m
        dsimp only [L]
        have : n + 1 ≤ (n + 1) * pow2 m := Nat.le_mul_of_pos_right (n + 1) hp
        omega
      have h2L : (n + 1) * pow2 (m + 1) = L + L := by
        dsimp only [L, pow2]; rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_two]
      have hlen : (n + 1) * pow2 (m + 1) - n = (L - n) + L := by omega
      rw [hlen, finSum_split (L - n) ((L - n) + L) (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      -- The added block has L terms, each ≥ 1 / (2 * L), so sum ≥ L * (1 / (2 * L)) = 1 / 2!
      have hhalf : inv (ofNat 2) ≤
                   finSum L (fun k => inv (ofNat (n + ((L - n) + k) + 1))) := by
        have hconst : finSum L (fun _ => inv (ofNat (2 * L))) = inv (ofNat 2) := by
          have hc : ∀ r c, finSum r (fun _ => c) = ofNat r * c := by
            intro r c; induction r with
            | zero => rw [finSum_zero, ofNat_zero, zero_mul]
            | succ r ihr => rw [finSum_succ, ihr, ofNat_add, ofNat_one, right_distrib, one_mul]
          rw [hc L, ofNat_mul 2 L]
          have hL_pos : (0 : R) < ofNat L := by
            have : L = (L - 1) + 1 := by omega
            rw [this]; exact ofNat_pos _
          have h2L_pos := mul_pos (ofNat_pos 1) hL_pos
          have h1 : ofNat 2 * (ofNat L * inv (ofNat 2 * ofNat L)) = 1 := by
            rw [← mul_assoc, mul_inv_cancel (Ne.symm h2L_pos.2)]
          have h2 := congrArg (inv (ofNat 2) * ·) h1
          rw [← mul_assoc, mul_comm (inv (ofNat 2)), mul_inv_cancel (Ne.symm (ofNat_pos 1).2),
              one_mul, mul_one] at h2
          exact h2
        rw [← hconst]
        apply finSum_le; intro k hk
        apply inv_le_inv (ofNat_pos _)
        exact ofNat_le.mpr (by omega)
      rw [ofNat_add m 1, ofNat_one, right_distrib, one_mul]
      exact add_le_add ih hhalf
  obtain ⟨m, hm⟩ := archimedean (ofNat 2 * B + 1)
  refine ⟨(n + 1) * pow2 (m + 1), ?_, ?_⟩
  · have hp : 2 ≤ pow2 (m + 1) := by
      unfold pow2; rw [Nat.pow_succ]; have := pow2_pos m; unfold pow2 at this; omega
    have : (n + 1) * 2 ≤ (n + 1) * pow2 (m + 1) := Nat.mul_le_mul_left (n + 1) hp
    omega
  · have h1 := hblock (m + 1)
    have hlt : B < ofNat (m + 1) * inv (ofNat 2) := by
      have hB2 : ofNat 2 * B < ofNat (m + 1) := by
        have hlt1 : ofNat 2 * B < ofNat 2 * B + 1 := by
          have := add_lt_add_left zero_lt_one (ofNat 2 * B); rw [add_zero] at this; exact this
        exact lt_of_lt_of_le (lt_trans hlt1 hm) (ofNat_le.mpr (Nat.le_succ m))
      have hmul := mul_lt_mul_of_pos_right hB2 (inv_pos (ofNat_pos 1))
      rw [mul_comm (ofNat 2) B, mul_assoc B, mul_inv_cancel (Ne.symm (ofNat_pos 1).2), mul_one] at hmul
      exact hmul
    exact lt_of_lt_of_le hlt h1

/-- **Lower Bound**: For every `n : Nat` and `eps > 0`, there exists `x ∈ l^2(N)` with `‖x‖_2 > 0`
    and `(pi - eps) * ‖x‖_2 < ‖(H - H_n) x‖_2`. -/
theorem remHilbertOp_norm_gt (n : Nat) (eps : R) (heps : 0 < eps) :
    ∃ x : L2, 0 < L2.norm x ∧ (pi - eps) * L2.norm x < L2.norm (remHilbertOp n x) := by
  obtain ⟨N, hnN, hbig⟩ := harmonic_tail_unbounded n (ofNat 12 * inv eps)
  let x := testVec n N
  have hnormSq_eq : L2.normSq x = finSum (N - n) (fun k => inv (ofNat (n + k + 1))) :=
    testVec_normSq (Nat.le_of_lt hnN)
  have hnormSq_pos : 0 < L2.normSq x := by
    rw [hnormSq_eq]
    exact lt_of_le_of_lt (mul_nonneg (ofNat_pos 11).1 (inv_pos heps).1) hbig
  have hnorm_pos : 0 < L2.norm x := sqrt_pos hnormSq_pos
  refine ⟨x, hnorm_pos, ?_⟩
  -- From hbig: 12 < eps * normSq x, so (pi - eps) * normSq x < pi * normSq x - 12 ≤ ∑ x_i * (T x)_i ≤ ‖x‖ * ‖T x‖
  have h12_lt : ofNat 12 < eps * L2.normSq x := by
    rw [hnormSq_eq]
    have hmul := mul_lt_mul_of_pos_left hbig heps
    rw [mul_comm eps (ofNat 12 * inv eps), mul_assoc (ofNat 12), mul_comm (inv eps) eps,
        mul_inv_cancel (Ne.symm heps.2), mul_one] at hmul
    exact hmul
  have hray_lt : (pi - eps) * L2.normSq x <
                 finSum N (fun i => x.seq i * (remHilbertOp n x).seq i) := by
    have hlt : (pi - eps) * L2.normSq x < pi * L2.normSq x - ofNat 12 := by
      rw [sub_eq_add_neg, right_distrib, neg_mul, sub_eq_add_neg]
      apply add_lt_add_left
      -- - (eps * normSq x) < - 12
      refine ⟨neg_le_neg h12_lt.1, fun heq => h12_lt.2 ?_⟩
      have := congrArg (- ·) heq; rw [neg_neg, neg_neg] at this; exact this.symm
    exact lt_of_lt_of_le hlt (rayleigh_lower_bound (Nat.le_of_lt hnN))
  -- Cauchy-Schwarz: finSum N (x_i * (T x)_i) ≤ ‖x‖ * ‖T x‖
  have hcs : finSum N (fun i => x.seq i * (remHilbertOp n x).seq i) ≤
             L2.norm x * L2.norm (remHilbertOp n x) := by
    have hsq := cauchy_schwarz_finSum N x.seq (remHilbertOp n x).seq
    have hprod_le : finSum N (fun i => x.seq i * x.seq i) *
                    finSum N (fun i => (remHilbertOp n x).seq i * (remHilbertOp n x).seq i) ≤
                    L2.normSq x * L2.normSq (remHilbertOp n x) :=
      le_trans (mul_le_mul_of_nonneg_right (L2.finSum_sq_le_normSq x N)
                 (finSum_nonneg fun i _ => sq_nonneg _))
               (mul_le_mul_of_nonneg_left (L2.finSum_sq_le_normSq (remHilbertOp n x) N)
                 (L2.normSq_nonneg x))
    have hsqrt := sqrt_le_sqrt (le_trans hsq hprod_le)
    rw [sqrt_mul (L2.normSq_nonneg x) (L2.normSq_nonneg (remHilbertOp n x))] at hsqrt
    have hle_sqrt : finSum N (fun i => x.seq i * (remHilbertOp n x).seq i) ≤
                    sqrt (finSum N (fun i => x.seq i * (remHilbertOp n x).seq i) *
                          finSum N (fun i => x.seq i * (remHilbertOp n x).seq i)) := by
      rcases le_total 0 (finSum N (fun i => x.seq i * (remHilbertOp n x).seq i)) with h | h
      · rw [sqrt_sq h]; exact le_refl _
      · exact le_trans h (sqrt_nonneg _)
    exact le_trans hle_sqrt hsqrt
  have hlt_prod : (pi - eps) * (L2.norm x * L2.norm x) < L2.norm x * L2.norm (remHilbertOp n x) := by
    rw [L2.norm_mul_norm]; exact lt_of_lt_of_le hray_lt hcs
  have hmul := mul_lt_mul_of_pos_left hlt_prod (inv_pos hnorm_pos)
  have hL : inv (L2.norm x) * ((pi - eps) * (L2.norm x * L2.norm x)) = (pi - eps) * L2.norm x := by
    rw [← mul_assoc (inv (L2.norm x)), mul_comm (inv (L2.norm x)) (pi - eps),
        mul_assoc (pi - eps), ← mul_assoc (inv (L2.norm x)) (L2.norm x),
        mul_comm (inv (L2.norm x)) (L2.norm x), mul_inv_cancel (Ne.symm hnorm_pos.2), one_mul]
  have hR : inv (L2.norm x) * (L2.norm x * L2.norm (remHilbertOp n x)) = L2.norm (remHilbertOp n x) := by
    rw [← mul_assoc, mul_comm (inv (L2.norm x)), mul_inv_cancel (Ne.symm hnorm_pos.2), one_mul]
  rw [hL, hR] at hmul; exact hmul

/-- Operator norm `‖T‖_{L(l^2, l^2)} = sup { ‖T x‖_2 / ‖x‖_2 | x ∈ l^2, ‖x‖_2 > 0 }`. -/
noncomputable def opNorm (T : L2 → L2) : R :=
  sSup (fun y => ∃ x : L2, 0 < L2.norm x ∧ y = L2.norm (T x) * inv (L2.norm x))

/-- **MAIN THEOREM (Complete Resolution of Gerth & Hofmann 2022, Open Question 6)**:
    For every `n : Nat`, the operator norm of the remainder `H - H_n` on `l^2(N)` is
    identically equal to `pi`:
        `‖H - H_n‖_{L(l^2, l^2)} = pi`. -/
theorem open_question_6_exact_opNorm (n : Nat) :
    opNorm (remHilbertOp n) = pi := by
  -- Nonempty witness: e_0 = testVec 0 1 has norm 1 > 0
  have he0_pos : 0 < L2.norm (testVec 0 1) := by
    apply sqrt_pos
    rw [testVec_normSq (Nat.zero_le 1)]
    rw [Nat.sub_zero, finSum_succ, finSum_zero, zero_add]
    exact inv_pos (ofNat_pos 0)
  have hne : ∃ y, ∃ x : L2, 0 < L2.norm x ∧ y = L2.norm (remHilbertOp n x) * inv (L2.norm x) :=
    ⟨L2.norm (remHilbertOp n (testVec 0 1)) * inv (L2.norm (testVec 0 1)), testVec 0 1, he0_pos, rfl⟩
  have hub : ∀ y, (∃ x : L2, 0 < L2.norm x ∧ y = L2.norm (remHilbertOp n x) * inv (L2.norm x)) → y ≤ pi := by
    rintro y ⟨x, hxpos, rfl⟩
    have h := mul_le_mul_of_nonneg_right (remHilbertOp_norm_le n x) (inv_pos hxpos).1
    rw [mul_assoc, mul_inv_cancel (Ne.symm hxpos.2), mul_one] at h
    exact h
  apply le_antisymm
  · exact sSup_le hne hub
  · apply Classical.byContradiction; intro hnot
    have hdiff : 0 < pi - opNorm (remHilbertOp n) := sub_pos.mpr (lt_of_not_le hnot)
    obtain ⟨x, hxpos, hgt⟩ := remHilbertOp_norm_gt n (pi - opNorm (remHilbertOp n)) hdiff
    have hsub : pi - (pi - opNorm (remHilbertOp n)) = opNorm (remHilbertOp n) := by
      rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, ← add_assoc, add_neg_cancel, zero_add]
    rw [hsub] at hgt
    have hdiv := mul_lt_mul_of_pos_right hgt (inv_pos hxpos)
    rw [mul_assoc, mul_inv_cancel (Ne.symm hxpos.2), mul_one] at hdiv
    have hmem : L2.norm (remHilbertOp n x) * inv (L2.norm x) ≤ opNorm (remHilbertOp n) :=
      le_sSup ⟨pi, hub⟩ ⟨x, hxpos, rfl⟩
    exact not_le_of_lt hdiv hmem

/-- **COROLLARY 1**: For every `n : Nat`, `‖H - H_n‖_{L(l^2, l^2)} = ‖H‖_{L(l^2, l^2)} = pi`.
    In particular, the remainder norm is constant as a function of `n`. -/
theorem open_question_6_constant_in_n (n : Nat) :
    opNorm (remHilbertOp n) = opNorm hilbertOp := by
  unfold hilbertOp
  rw [open_question_6_exact_opNorm n, open_question_6_exact_opNorm 0]

/-- **COROLLARY 2 (Finite-Dimensional Truncation Limit, cf. Figure 4 of Gerth & Hofmann 2022)**:
    For every fixed `n : Nat` and every `eps > 0`, there exists `N > n` such that the
    finite-dimensional difference `H_N - H_n` already attains norm strictly greater than `pi - eps`,
    while `‖H_N - H_n‖ ≤ pi` for all `N`. -/
theorem open_question_6_finite_truncation_limit (n : Nat) (eps : R) (heps : 0 < eps) :
    ∃ N : Nat, n < N ∧ ∃ x : L2, 0 < L2.norm x ∧
      (pi - eps) * L2.norm x < L2.norm (L2.sub (truncHilbertOp N x) (truncHilbertOp n x)) := by
  obtain ⟨N, hnN, hbig⟩ := harmonic_tail_unbounded n (ofNat 12 * inv eps)
  let x := testVec n N
  have hnormSq_eq : L2.normSq x = finSum (N - n) (fun k => inv (ofNat (n + k + 1))) :=
    testVec_normSq (Nat.le_of_lt hnN)
  have hnormSq_pos : 0 < L2.normSq x := by
    rw [hnormSq_eq]
    exact lt_of_le_of_lt (mul_nonneg (ofNat_pos 11).1 (inv_pos heps).1) hbig
  have hnorm_pos : 0 < L2.norm x := sqrt_pos hnormSq_pos
  refine ⟨N, hnN, x, hnorm_pos, ?_⟩
  -- For n ≤ i < N, (H_N x - H_n x)_i = ((H - H_n) x)_i!
  have hcoord_eq : ∀ i, n ≤ i → i < N →
      (L2.sub (truncHilbertOp N x) (truncHilbertOp n x)).seq i = (remHilbertOp n x).seq i := by
    intro i hni hiN
    rw [remHilbertOp_testVec_coord (Nat.le_of_lt hnN) hni]
    dsimp only [L2.sub, truncHilbertOp]
    have hnotn : ¬ (i < n) := by omega
    simp only [hiN, hnotn, ↓reduceIte, sub_eq_add_neg, neg_zero, add_zero]
    rw [finSum_split n N (Nat.le_of_lt hnN)]
    have hfront : finSum n (fun j => hilbertEntry i j * x.seq j) = 0 := by
      have hc : finSum n (fun j => hilbertEntry i j * x.seq j) = finSum n (fun _ => (0 : R)) :=
        finSum_congr fun j hj => by
          dsimp only [x, testVec]; have hnot : ¬ (n ≤ j ∧ j < N) := by omega
          simp only [hnot, ↓reduceIte, mul_zero]
      rw [hc, finSum_zeros]
    have hback : finSum (N - n) (fun k => hilbertEntry i (n + k) * x.seq (n + k)) =
                 finSum (N - n) (fun k => hilbertEntry i (n + k) * inv (sqrt (ofNat (n + k + 1)))) :=
      finSum_congr fun k hk => by
        dsimp only [x, testVec]; have hok : n ≤ n + k ∧ n + k < N := by omega
        simp only [hok, and_self, ↓reduceIte]
    rw [hfront, hback, zero_add]
  -- Hence the Rayleigh quotient on [0, N) is identical!
  have hray_eq : finSum N (fun i => x.seq i * (L2.sub (truncHilbertOp N x) (truncHilbertOp n x)).seq i) =
                 finSum N (fun i => x.seq i * (remHilbertOp n x).seq i) := by
    apply finSum_congr; intro i hi
    by_cases hni : n ≤ i
    · rw [hcoord_eq i hni hi]
    · dsimp only [x, testVec]
      have hnot : ¬ (n ≤ i ∧ i < N) := by omega
      simp only [hnot, ↓reduceIte, zero_mul]
  have h12_lt : ofNat 12 < eps * L2.normSq x := by
    rw [hnormSq_eq]
    have hmul := mul_lt_mul_of_pos_left hbig heps
    rw [mul_comm eps (ofNat 12 * inv eps), mul_assoc (ofNat 12), mul_comm (inv eps) eps,
        mul_inv_cancel (Ne.symm heps.2), mul_one] at hmul
    exact hmul
  have hray_lt : (pi - eps) * L2.normSq x <
                 finSum N (fun i => x.seq i * (L2.sub (truncHilbertOp N x) (truncHilbertOp n x)).seq i) := by
    rw [hray_eq]
    have hlt : (pi - eps) * L2.normSq x < pi * L2.normSq x - ofNat 12 := by
      rw [sub_eq_add_neg, right_distrib, neg_mul, sub_eq_add_neg]
      apply add_lt_add_left
      refine ⟨neg_le_neg h12_lt.1, fun heq => h12_lt.2 ?_⟩
      have := congrArg (- ·) heq; rw [neg_neg, neg_neg] at this; exact this.symm
    exact lt_of_lt_of_le hlt (rayleigh_lower_bound (Nat.le_of_lt hnN))
  let y := L2.sub (truncHilbertOp N x) (truncHilbertOp n x)
  have hcs : finSum N (fun i => x.seq i * y.seq i) ≤ L2.norm x * L2.norm y := by
    have hsq := cauchy_schwarz_finSum N x.seq y.seq
    have hprod_le : finSum N (fun i => x.seq i * x.seq i) *
                    finSum N (fun i => y.seq i * y.seq i) ≤
                    L2.normSq x * L2.normSq y :=
      le_trans (mul_le_mul_of_nonneg_right (L2.finSum_sq_le_normSq x N)
                 (finSum_nonneg fun i _ => sq_nonneg _))
               (mul_le_mul_of_nonneg_left (L2.finSum_sq_le_normSq y N)
                 (L2.normSq_nonneg x))
    have hsqrt := sqrt_le_sqrt (le_trans hsq hprod_le)
    rw [sqrt_mul (L2.normSq_nonneg x) (L2.normSq_nonneg y)] at hsqrt
    have hle_sqrt : finSum N (fun i => x.seq i * y.seq i) ≤
                    sqrt (finSum N (fun i => x.seq i * y.seq i) * finSum N (fun i => x.seq i * y.seq i)) := by
      rcases le_total 0 (finSum N (fun i => x.seq i * y.seq i)) with h | h
      · rw [sqrt_sq h]; exact le_refl _
      · exact le_trans h (sqrt_nonneg _)
    exact le_trans hle_sqrt hsqrt
  have hlt_prod : (pi - eps) * (L2.norm x * L2.norm x) < L2.norm x * L2.norm y := by
    rw [L2.norm_mul_norm]; exact lt_of_lt_of_le hray_lt hcs
  have hmul := mul_lt_mul_of_pos_left hlt_prod (inv_pos hnorm_pos)
  have hL : inv (L2.norm x) * ((pi - eps) * (L2.norm x * L2.norm x)) = (pi - eps) * L2.norm x := by
    rw [← mul_assoc (inv (L2.norm x)), mul_comm (inv (L2.norm x)) (pi - eps),
        mul_assoc (pi - eps), ← mul_assoc (inv (L2.norm x)) (L2.norm x),
        mul_comm (inv (L2.norm x)) (L2.norm x), mul_inv_cancel (Ne.symm hnorm_pos.2), one_mul]
  have hR : inv (L2.norm x) * (L2.norm x * L2.norm y) = L2.norm y := by
    rw [← mul_assoc, mul_comm (inv (L2.norm x)), mul_inv_cancel (Ne.symm hnorm_pos.2), one_mul]
  rw [hL, hR] at hmul; exact hmul

end HilbertRemainder

#print axioms HilbertRemainder.open_question_6_exact_opNorm
#print axioms HilbertRemainder.open_question_6_constant_in_n
#print axioms HilbertRemainder.open_question_6_finite_truncation_limit
#print axioms HilbertRemainder.remHilbertOp_eq_sub

