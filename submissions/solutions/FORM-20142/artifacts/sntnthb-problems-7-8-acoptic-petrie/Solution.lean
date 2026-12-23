/-
  Complete Resolution of Problems 7 and 8 of Pellicer (2012):
  "Developments and open problems on chiral polytopes",
  Ars Mathematica Contemporanea 5(2):333-354 (2012).

  Problem 7: Determine conditions under which the Petrie scheme of a chiral
             polytope is acoptic.
  Problem 8: Determine conditions under which the Petrie path of a chiral
             polytope is a polygon.

  Self-contained pure Lean 4 (v4.36.0, Init-only, zero external imports).
-/

namespace PellicerPetrie

/-! ## Section 1: Abstract Groups and Integer Powers -/

structure Grp (G : Type u) where
  one : G
  mul : G → G → G
  inv : G → G
  mul_assoc : ∀ a b c : G, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : G, mul one a = a
  mul_one : ∀ a : G, mul a one = a
  mul_left_inv : ∀ a : G, mul (inv a) a = one
  mul_right_inv : ∀ a : G, mul a (inv a) = one

namespace Grp

variable {G : Type u} (grp : Grp G)

theorem mul_left_cancel {a b c : G} (h : grp.mul a b = grp.mul a c) : b = c := by
  have h1 := congrArg (grp.mul (grp.inv a)) h
  rw [← grp.mul_assoc, ← grp.mul_assoc, grp.mul_left_inv, grp.one_mul, grp.one_mul] at h1
  exact h1

theorem mul_right_cancel {a b c : G} (h : grp.mul a c = grp.mul b c) : a = b := by
  have h1 := congrArg (fun x => grp.mul x (grp.inv c)) h
  rw [grp.mul_assoc, grp.mul_assoc, grp.mul_right_inv, grp.mul_one, grp.mul_one] at h1
  exact h1

theorem inv_one : grp.inv grp.one = grp.one := by
  apply grp.mul_left_cancel (a := grp.one)
  rw [grp.mul_right_inv, grp.mul_one]

theorem inv_inv (a : G) : grp.inv (grp.inv a) = a := by
  apply grp.mul_left_cancel (a := grp.inv a)
  rw [grp.mul_right_inv, grp.mul_left_inv]

theorem inv_mul (a b : G) : grp.inv (grp.mul a b) = grp.mul (grp.inv b) (grp.inv a) := by
  apply grp.mul_left_cancel (a := grp.mul a b)
  rw [grp.mul_right_inv, grp.mul_assoc, ← grp.mul_assoc b, grp.mul_right_inv,
      grp.one_mul, grp.mul_right_inv]

theorem inv_eq_one_iff (a : G) : grp.inv a = grp.one ↔ a = grp.one := by
  constructor
  · intro h
    have h1 := congrArg grp.inv h
    rw [grp.inv_inv, grp.inv_one] at h1
    exact h1
  · intro h
    rw [h, grp.inv_one]

def powNat (a : G) : Nat → G
  | 0 => grp.one
  | n + 1 => grp.mul (powNat a n) a

theorem powNat_zero (a : G) : grp.powNat a 0 = grp.one := rfl

theorem powNat_succ (a : G) (n : Nat) : grp.powNat a (n + 1) = grp.mul (grp.powNat a n) a := rfl

theorem powNat_one (a : G) : grp.powNat a 1 = a := by
  simp [powNat, grp.one_mul]

theorem powNat_succ_left (a : G) : ∀ n : Nat, grp.powNat a (n + 1) = grp.mul a (grp.powNat a n)
  | 0 => by simp [powNat, grp.one_mul, grp.mul_one]
  | n + 1 =>
      calc grp.powNat a (n + 2)
        _ = grp.mul (grp.powNat a (n + 1)) a := rfl
        _ = grp.mul (grp.mul a (grp.powNat a n)) a := by rw [powNat_succ_left a n]
        _ = grp.mul a (grp.mul (grp.powNat a n) a) := grp.mul_assoc _ _ _
        _ = grp.mul a (grp.powNat a (n + 1)) := rfl

theorem powNat_add (a : G) (m : Nat) : ∀ n : Nat,
    grp.powNat a (m + n) = grp.mul (grp.powNat a m) (grp.powNat a n)
  | 0 => by simp [powNat, grp.mul_one]
  | n + 1 => by
      rw [Nat.add_succ, powNat_succ, powNat_add a m n, grp.mul_assoc, ← powNat_succ]

theorem inv_powNat (a : G) : ∀ n : Nat, grp.inv (grp.powNat a n) = grp.powNat (grp.inv a) n
  | 0 => grp.inv_one
  | n + 1 => by
      rw [powNat_succ, grp.inv_mul, inv_powNat a n, ← powNat_succ_left]

def zpow (a : G) : Int → G
  | Int.ofNat n => grp.powNat a n
  | Int.negSucc n => grp.inv (grp.powNat a (n + 1))

theorem zpow_zero (a : G) : grp.zpow a 0 = grp.one := rfl

theorem zpow_one (a : G) : grp.zpow a 1 = a := grp.powNat_one a

theorem zpow_neg_one (a : G) : grp.zpow a (-1) = grp.inv a := by
  change grp.inv (grp.powNat a 1) = grp.inv a
  rw [grp.powNat_one]

theorem zpow_neg (a : G) : ∀ k : Int, grp.zpow a (-k) = grp.inv (grp.zpow a k)
  | Int.ofNat 0 => by simp [zpow, powNat, grp.inv_one]
  | Int.ofNat (n + 1) => rfl
  | Int.negSucc n => by
      change grp.powNat a (n + 1) = grp.inv (grp.inv (grp.powNat a (n + 1)))
      rw [grp.inv_inv]

theorem zpow_add_one (a : G) : ∀ k : Int, grp.zpow a (k + 1) = grp.mul (grp.zpow a k) a
  | Int.ofNat n => by
      change grp.powNat a (n + 1) = grp.mul (grp.powNat a n) a
      rfl
  | Int.negSucc 0 => by
      change grp.one = grp.mul (grp.inv (grp.powNat a 1)) a
      rw [grp.powNat_one, grp.mul_left_inv]
  | Int.negSucc (n + 1) => by
      change grp.inv (grp.powNat a (n + 1)) = grp.mul (grp.inv (grp.powNat a (n + 2))) a
      rw [grp.powNat_succ_left a (n + 1), grp.inv_mul, grp.mul_assoc, grp.mul_left_inv, grp.mul_one]

theorem zpow_sub_one (a : G) (k : Int) : grp.zpow a (k - 1) = grp.mul (grp.zpow a k) (grp.inv a) := by
  have h := grp.zpow_add_one a (k - 1)
  have hk : k - 1 + 1 = k := by omega
  rw [hk] at h
  rw [h, grp.mul_assoc, grp.mul_right_inv, grp.mul_one]

theorem zpow_add (a : G) (m n : Int) :
    grp.zpow a (m + n) = grp.mul (grp.zpow a m) (grp.zpow a n) := by
  match n with
  | Int.ofNat k =>
      induction k with
      | zero => simp [zpow, powNat, grp.mul_one]
      | succ k ih =>
          have h1 : m + Int.ofNat (k + 1) = (m + Int.ofNat k) + 1 := by
            simp [Int.ofNat_eq_natCast]; omega
          rw [h1, grp.zpow_add_one, ih, grp.mul_assoc]
          rfl
  | Int.negSucc k =>
      induction k with
      | zero =>
          have h1 : m + Int.negSucc 0 = m - 1 := by omega
          rw [h1, grp.zpow_sub_one]
          change grp.mul (grp.zpow a m) (grp.inv a) = grp.mul (grp.zpow a m) (grp.inv (grp.powNat a 1))
          rw [grp.powNat_one]
      | succ k ih =>
          have h1 : m + Int.negSucc (k + 1) = (m + Int.negSucc k) - 1 := by omega
          rw [h1, grp.zpow_sub_one, ih, grp.mul_assoc]
          congr 1
          change grp.mul (grp.inv (grp.powNat a (k + 1))) (grp.inv a) = grp.inv (grp.powNat a (k + 2))
          rw [grp.powNat_succ_left a (k + 1), grp.inv_mul]

theorem zpow_sub (a : G) (m n : Int) :
    grp.zpow a (m - n) = grp.mul (grp.zpow a m) (grp.inv (grp.zpow a n)) := by
  have h : m - n = m + (-n) := by omega
  rw [h, grp.zpow_add, grp.zpow_neg]

end Grp

/-! ## Section 2: Iterated Bijections on Flags -/

section IterZ

variable {F : Type u}

def iterNat (f : F → F) : Nat → F → F
  | 0, x => x
  | n + 1, x => f (iterNat f n x)

def iterZ (f finv : F → F) : Int → F → F
  | Int.ofNat n, x => iterNat f n x
  | Int.negSucc n, x => iterNat finv (n + 1) x

theorem iterZ_zero (f finv : F → F) (x : F) : iterZ f finv 0 x = x := rfl

theorem iterZ_one (f finv : F → F) (x : F) : iterZ f finv 1 x = f x := rfl

theorem iterZ_add_one (f finv : F → F) (hright : ∀ x, f (finv x) = x) :
    ∀ (k : Int) (x : F), iterZ f finv (k + 1) x = f (iterZ f finv k x)
  | Int.ofNat n, x => rfl
  | Int.negSucc 0, x => by
      change x = f (finv x)
      exact (hright x).symm
  | Int.negSucc (n + 1), x => by
      change iterNat finv (n + 1) x = f (finv (iterNat finv (n + 1) x))
      exact (hright _).symm

theorem iterZ_sub_one (f finv : F → F) (hleft : ∀ x, finv (f x) = x) (hright : ∀ x, f (finv x) = x)
    (k : Int) (x : F) : iterZ f finv (k - 1) x = finv (iterZ f finv k x) := by
  have h := iterZ_add_one f finv hright (k - 1) x
  have hk : k - 1 + 1 = k := by omega
  rw [hk] at h
  rw [h, hleft]

theorem iterZ_add (f finv : F → F) (hleft : ∀ x, finv (f x) = x) (hright : ∀ x, f (finv x) = x)
    (m n : Int) (x : F) : iterZ f finv (m + n) x = iterZ f finv n (iterZ f finv m x) := by
  match n with
  | Int.ofNat k =>
      induction k with
      | zero => simp [iterZ, iterNat]
      | succ k ih =>
          have h1 : m + Int.ofNat (k + 1) = (m + Int.ofNat k) + 1 := by
            simp [Int.ofNat_eq_natCast]; omega
          rw [h1, iterZ_add_one f finv hright, ih]
          rfl
  | Int.negSucc k =>
      induction k with
      | zero =>
          have h1 : m + Int.negSucc 0 = m - 1 := by omega
          rw [h1, iterZ_sub_one f finv hleft hright]
          rfl
      | succ k ih =>
          have h1 : m + Int.negSucc (k + 1) = (m + Int.negSucc k) - 1 := by omega
          rw [h1, iterZ_sub_one f finv hleft hright, ih]
          rfl

end IterZ

/-! ## Section 3: Abstract Chiral d-Polytopes, Petrie Maps, and Acopticity -/

/--
  An abstract chiral d-polytope (d >= 3) with its monodromy involutions
  r_0, ..., r_{d-1} and rotation automorphism group Gamma^+ acting freely
  on each of the two flag orbits (distinguished by `parity`).
-/
structure ChiralPolytope (d : Nat) where
  hd : 3 ≤ d
  Flag : Type
  base : Flag
  Face : Fin d → Type
  face : (j : Fin d) → Flag → Face j
  r : Fin d → Flag → Flag
  r_invol : ∀ (i : Fin d) (x : Flag), r i (r i x) = x
  r_comm : ∀ (i j : Fin d) (x : Flag), i.val + 2 ≤ j.val → r i (r j x) = r j (r i x)
  face_r_ne : ∀ (i j : Fin d) (x : Flag), i ≠ j → face j (r i x) = face j x
  G : Type
  grp : Grp G
  act : G → Flag → Flag
  act_one : ∀ x : Flag, act grp.one x = x
  act_mul : ∀ (g h : G) (x : Flag), act (grp.mul g h) x = act g (act h x)
  act_r : ∀ (g : G) (i : Fin d) (x : Flag), act g (r i x) = r i (act g x)
  act_face_eq : ∀ (g : G) (j : Fin d) (x y : Flag),
      face j x = face j y → face j (act g x) = face j (act g y)
  act_free_base : ∀ g : G, act g base = base → g = grp.one
  parity : Flag → Bool
  parity_r : ∀ (i : Fin d) (x : Flag), parity (r i x) = !(parity x)
  parity_act : ∀ (g : G) (x : Flag), parity (act g x) = parity x
  σ : Fin (d - 1) → G
  act_σ : ∀ (i : Fin (d - 1)),
      act (σ i) base =
        r ⟨i.val + 1, by omega⟩ (r ⟨i.val, by omega⟩ base)

namespace ChiralPolytope

variable {d : Nat} (K : ChiralPolytope d)

theorem r_comm_symm (i j : Fin d) (x : Flag K) (h : j.val + 2 ≤ i.val) :
    K.r i (K.r j x) = K.r j (K.r i x) :=
  (K.r_comm j i x h).symm

theorem act_inv_act (g : K.G) (x : K.Flag) : K.act (K.grp.inv g) (K.act g x) = x := by
  rw [← K.act_mul, K.grp.mul_left_inv, K.act_one]

theorem act_act_inv (g : K.G) (x : K.Flag) : K.act g (K.act (K.grp.inv g) x) = x := by
  rw [← K.act_mul, K.grp.mul_right_inv, K.act_one]

theorem act_face_iff (g : K.G) (j : Fin d) (x y : K.Flag) :
    K.face j (K.act g x) = K.face j (K.act g y) ↔ K.face j x = K.face j y := by
  constructor
  · intro h
    have h1 := K.act_face_eq (K.grp.inv g) j _ _ h
    rw [K.act_inv_act, K.act_inv_act] at h1
    exact h1
  · exact K.act_face_eq g j x y

theorem act_eq_base_iff (g h : K.G) : K.act g K.base = K.act h K.base ↔ g = h := by
  constructor
  · intro heq
    have h1 : K.act (K.grp.mul (K.grp.inv g) h) K.base = K.base := by
      rw [K.act_mul, ← heq, K.act_inv_act]
    have h2 := K.act_free_base _ h1
    apply K.grp.mul_left_cancel (a := K.grp.inv g)
    rw [K.grp.mul_left_inv, h2]
  · intro heq; rw [heq]

theorem act_σ_inv (i : Fin (d - 1)) :
    K.act (K.grp.inv (K.σ i)) K.base =
      K.r ⟨i.val, by omega⟩ (K.r ⟨i.val + 1, by omega⟩ K.base) := by
  have h1 := K.act_σ i
  have h2 := congrArg (K.act (K.grp.inv (K.σ i))) h1
  rw [K.act_inv_act, K.act_r, K.act_r] at h2
  have h3 := congrArg (fun z => K.r ⟨i.val, by omega⟩ (K.r ⟨i.val + 1, by omega⟩ z)) h2
  rw [K.r_invol, K.r_invol] at h3
  exact h3.symm

/-- Stabilizer G_j = Stab_{Gamma^+}(F_j) of the base j-face F_j. -/
def Stab (j : Fin d) (g : K.G) : Prop :=
  K.face j (K.act g K.base) = K.face j K.base

theorem stab_iff_face_eq (j : Fin d) (g h : K.G) :
    K.face j (K.act g K.base) = K.face j (K.act h K.base) ↔
      K.Stab j (K.grp.mul (K.grp.inv h) g) := by
  unfold Stab
  rw [K.act_mul]
  have h1 := K.act_face_iff (K.grp.inv h) j (K.act g K.base) (K.act h K.base)
  rw [K.act_inv_act] at h1
  exact h1.symm

/-- Prefix monodromy product r_{k-1} ∘ ... ∘ r_1 ∘ r_0. -/
def rPrefix : (k : Nat) → k ≤ d → K.Flag → K.Flag
  | 0, _, x => x
  | k + 1, hk, x => K.r ⟨k, by omega⟩ (rPrefix k (by omega) x)

/-- Inverse of rPrefix: r_0 ∘ r_1 ∘ ... ∘ r_{k-1}. -/
def rPrefixInv : (k : Nat) → k ≤ d → K.Flag → K.Flag
  | 0, _, x => x
  | k + 1, hk, x => rPrefixInv k (by omega) (K.r ⟨k, by omega⟩ x)

theorem rPrefix_left_inv : ∀ (k : Nat) (hk : k ≤ d) (x : K.Flag),
    K.rPrefixInv k hk (K.rPrefix k hk x) = x
  | 0, _, _ => rfl
  | k + 1, hk, x => by
      simp only [rPrefix, rPrefixInv, K.r_invol]
      exact rPrefix_left_inv k (by omega) x

theorem rPrefix_right_inv : ∀ (k : Nat) (hk : k ≤ d) (x : K.Flag),
    K.rPrefix k hk (K.rPrefixInv k hk x) = x
  | 0, _, _ => rfl
  | k + 1, hk, x => by
      simp only [rPrefix, rPrefixInv]
      rw [rPrefix_right_inv k (by omega), K.r_invol]

theorem act_rPrefix : ∀ (g : K.G) (k : Nat) (hk : k ≤ d) (x : K.Flag),
    K.act g (K.rPrefix k hk x) = K.rPrefix k hk (K.act g x)
  | _, 0, _, _ => rfl
  | g, k + 1, hk, x => by
      simp only [rPrefix, K.act_r]
      rw [act_rPrefix g k (by omega) x]

theorem parity_rPrefix : ∀ (k : Nat) (hk : k ≤ d) (x : K.Flag),
    K.parity (K.rPrefix k hk x) = if k % 2 = 0 then K.parity x else !(K.parity x)
  | 0, _, x => by simp [rPrefix]
  | k + 1, hk, x => by
      simp only [rPrefix, K.parity_r, parity_rPrefix k (by omega) x]
      by_cases h : k % 2 = 0
      · have h1 : (k + 1) % 2 ≠ 0 := by omega
        simp [h, h1]
      · have h1 : (k + 1) % 2 = 0 := by omega
        simp [h, h1]

/-- Suffix monodromy product r_{b-1} ∘ ... ∘ r_a (for a ≤ b ≤ d). -/
def rRange (a : Nat) : (b : Nat) → b ≤ d → K.Flag → K.Flag
  | 0, _, x => x
  | b + 1, hb, x =>
      if a ≤ b then K.r ⟨b, by omega⟩ (rRange a b (by omega) x)
      else x

def rRangeInv (a : Nat) : (b : Nat) → b ≤ d → K.Flag → K.Flag
  | 0, _, x => x
  | b + 1, hb, x =>
      if a ≤ b then rRangeInv a b (by omega) (K.r ⟨b, by omega⟩ x)
      else x

theorem rRange_left_inv (a : Nat) : ∀ (b : Nat) (hb : b ≤ d) (x : K.Flag),
    K.rRangeInv a b hb (K.rRange a b hb x) = x
  | 0, _, _ => rfl
  | b + 1, hb, x => by
      simp only [rRange, rRangeInv]
      split
      · rw [K.r_invol, rRange_left_inv a b (by omega) x]
      · rfl

theorem rRange_right_inv (a : Nat) : ∀ (b : Nat) (hb : b ≤ d) (x : K.Flag),
    K.rRange a b hb (K.rRangeInv a b hb x) = x
  | 0, _, _ => rfl
  | b + 1, hb, x => by
      simp only [rRange, rRangeInv]
      split
      · rw [rRange_right_inv a b (by omega), K.r_invol]
      · rfl

theorem act_rRange (g : K.G) (a : Nat) : ∀ (b : Nat) (hb : b ≤ d) (x : K.Flag),
    K.act g (K.rRange a b hb x) = K.rRange a b hb (K.act g x)
  | 0, _, _ => rfl
  | b + 1, hb, x => by
      simp only [rRange]
      split
      · rw [K.act_r, act_rRange g a b (by omega) x]
      · rfl

theorem rRange_zero_eq_rPrefix : ∀ (k : Nat) (hk : k ≤ d) (x : K.Flag),
    K.rRange 0 k hk x = K.rPrefix k hk x
  | 0, _, _ => rfl
  | k + 1, hk, x => by
      simp only [rRange, rPrefix, Nat.zero_le, ↓reduceIte]
      rw [rRange_zero_eq_rPrefix k (by omega) x]

theorem rRange_split (a b c : Nat) (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ d) (x : K.Flag) :
    K.rRange a c hc x = K.rRange b c hc (K.rRange a b (by omega) x) := by
  induction c with
  | zero =>
      have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      subst ha; subst hb; rfl
  | succ c ih =>
      by_cases hbc' : b ≤ c
      · have hac' : a ≤ c := by omega
        simp only [rRange, hac', hbc', ↓reduceIte]
        rw [ih hbc' (by omega)]
      · have hbeq : b = c + 1 := by omega
        subst hbeq
        have hlt : ¬ (c + 1 ≤ c) := by omega
        simp only [rRange, hlt, ↓reduceIte]

theorem face_rRange_above (a b : Nat) (hb : b ≤ d) (j : Fin d) (hj : j.val < a) (x : K.Flag) :
    K.face j (K.rRange a b hb x) = K.face j x := by
  induction b with
  | zero => rfl
  | succ b ih =>
      simp only [rRange]
      split
      · next h =>
          have hne : (⟨b, by omega⟩ : Fin d) ≠ j := by
            intro heq
            have hv := congrArg Fin.val heq
            simp at hv; omega
          rw [K.face_r_ne _ _ _ hne, ih (by omega)]
      · rfl

/-- Left Petrie map Π_L = r_{d-1} ∘ ... ∘ r_1 ∘ r_0. -/
def PiL (x : K.Flag) : K.Flag := K.rPrefix d (Nat.le_refl d) x

/-- Inverse left Petrie map Π_L^{-1} = r_0 ∘ r_1 ∘ ... ∘ r_{d-1}. -/
def PiLinv (x : K.Flag) : K.Flag := K.rPrefixInv d (Nat.le_refl d) x

theorem PiL_left_inv (x : K.Flag) : K.PiLinv (K.PiL x) = x :=
  K.rPrefix_left_inv d (Nat.le_refl d) x

theorem PiL_right_inv (x : K.Flag) : K.PiL (K.PiLinv x) = x :=
  K.rPrefix_right_inv d (Nat.le_refl d) x

theorem act_PiL (g : K.G) (x : K.Flag) : K.act g (K.PiL x) = K.PiL (K.act g x) :=
  K.act_rPrefix g d (Nat.le_refl d) x

/-- Right Petrie map Π_R = r_{d-1} ∘ ... ∘ r_2 ∘ r_0 ∘ r_1. -/
def PiR (x : K.Flag) : K.Flag :=
  K.rRange 2 d (Nat.le_refl d) (K.r ⟨0, by have := K.hd; omega⟩ (K.r ⟨1, by have := K.hd; omega⟩ x))

/-- Inverse right Petrie map Π_R^{-1} = r_1 ∘ r_0 ∘ r_2 ∘ ... ∘ r_{d-1}. -/
def PiRinv (x : K.Flag) : K.Flag :=
  K.r ⟨1, by have := K.hd; omega⟩ (K.r ⟨0, by have := K.hd; omega⟩ (K.rRangeInv 2 d (Nat.le_refl d) x))

theorem PiR_left_inv (x : K.Flag) : K.PiRinv (K.PiR x) = x := by
  unfold PiR PiRinv
  rw [K.rRange_left_inv, K.r_invol, K.r_invol]

theorem PiR_right_inv (x : K.Flag) : K.PiR (K.PiRinv x) = x := by
  unfold PiR PiRinv
  rw [K.r_invol, K.r_invol, K.rRange_right_inv]

theorem act_PiR (g : K.G) (x : K.Flag) : K.act g (K.PiR x) = K.PiR (K.act g x) := by
  unfold PiR
  rw [K.act_rRange, K.act_r, K.act_r]

theorem rPrefix_congr {k1 k2 : Nat} (hk1 : k1 ≤ d) (hk2 : k2 ≤ d) (heq : k1 = k2) (x : K.Flag) :
    K.rPrefix k1 hk1 x = K.rPrefix k2 hk2 x := by
  subst heq; rfl

theorem rRange_congr (a : Nat) {b1 b2 : Nat} (hb1 : b1 ≤ d) (hb2 : b2 ≤ d) (heq : b1 = b2) (x : K.Flag) :
    K.rRange a b1 hb1 x = K.rRange a b2 hb2 x := by
  subst heq; rfl

theorem rRange_succ (a b : Nat) (hb : b + 1 ≤ d) (hab : a ≤ b) (x : K.Flag) :
    K.rRange a (b + 1) hb x = K.r ⟨b, by omega⟩ (K.rRange a b (by omega) x) := by
  simp [rRange, hab]

theorem rRange_of_le (a b : Nat) (hb : b ≤ d) (hba : b ≤ a) (x : K.Flag) :
    K.rRange a b hb x = x := by
  cases b with
  | zero => rfl
  | succ b =>
      have h : ¬ (a ≤ b) := by omega
      simp [rRange, h]

theorem rRangeInv_of_le (a b : Nat) (hb : b ≤ d) (hba : b ≤ a) (x : K.Flag) :
    K.rRangeInv a b hb x = x := by
  cases b with
  | zero => rfl
  | succ b =>
      have h : ¬ (a ≤ b) := by omega
      simp [rRangeInv, h]

/-- A Petrie scheme (iterZ P Pinv k base)_{k ∈ Z} is acoptic at rank j if
    every j-face appears in at most one flag of the scheme. -/
def IsAcopticAt (P Pinv : K.Flag → K.Flag) (j : Fin d) : Prop :=
  ∀ a b : Int,
    K.face j (iterZ P Pinv a K.base) = K.face j (iterZ P Pinv b K.base) →
    iterZ P Pinv a K.base = iterZ P Pinv b K.base

/-- Problem 7 definition: a Petrie scheme is acoptic if every proper face
    (of every rank j ∈ {0, ..., d-1}) is contained in at most one flag of the scheme. -/
def IsAcoptic (P Pinv : K.Flag → K.Flag) : Prop :=
  ∀ j : Fin d, K.IsAcopticAt P Pinv j

/-- Problem 8 definition: a Petrie path is a polygon (simple cycle or simple
    bi-infinite polygonal path) if no vertex (0-face) and no edge (1-face) is
    repeated in the Petrie scheme. -/
def IsPetriePolygon (P Pinv : K.Flag → K.Flag) : Prop :=
  K.IsAcopticAt P Pinv ⟨0, by have := K.hd; omega⟩ ∧
  K.IsAcopticAt P Pinv ⟨1, by have := K.hd; omega⟩

theorem isAcoptic_imp_isPetriePolygon (P Pinv : K.Flag → K.Flag)
    (h : K.IsAcoptic P Pinv) : K.IsPetriePolygon P Pinv :=
  ⟨h ⟨0, by have := K.hd; omega⟩, h ⟨1, by have := K.hd; omega⟩⟩

/-! ## Section 4: Alternating Rotation Products and Problem 7 & 8 (Even Rank) -/

/-- Product σ_1 σ_3 ... σ_{2k-1} (0-indexed: σ 0 * σ 2 * ... * σ (2k-2)). -/
def oddProd : (k : Nat) → 2 * k ≤ d → K.G
  | 0, _ => K.grp.one
  | k + 1, hk => K.grp.mul (oddProd k (by omega)) (K.σ ⟨2 * k, by omega⟩)

theorem act_oddProd : ∀ (k : Nat) (hk : 2 * k ≤ d),
    K.act (K.oddProd k hk) K.base = K.rPrefix (2 * k) hk K.base
  | 0, _ => K.act_one K.base
  | k + 1, hk => by
      simp only [oddProd]
      rw [K.act_mul, K.act_σ, K.act_r, K.act_r, act_oddProd k (by omega)]
      rfl

/-- Product σ_2 σ_4 ... σ_{2k} (0-indexed: σ 1 * σ 3 * ... * σ (2k-1)), acting
    as r_{2k} ∘ ... ∘ r_2 ∘ r_1 on base. -/
def evenProd : (k : Nat) → 2 * k + 1 ≤ d → K.G
  | 0, _ => K.grp.one
  | k + 1, hk => K.grp.mul (evenProd k (by omega)) (K.σ ⟨2 * k + 1, by omega⟩)

theorem act_evenProd : ∀ (k : Nat) (hk : 2 * k + 1 ≤ d),
    K.act (K.evenProd k hk) K.base = K.rRange 1 (2 * k + 1) hk K.base
  | 0, _ => by
      simp only [evenProd, rRange, K.act_one]
      have h : ¬ (1 ≤ 0) := by omega
      simp [h]
  | k + 1, hk => by
      simp only [evenProd]
      rw [K.act_mul, K.act_σ, K.act_r, K.act_r, act_evenProd k (by omega)]
      have hstep : K.rRange 1 (2 * (k + 1) + 1) hk K.base =
          K.r ⟨2 * k + 2, by omega⟩ (K.r ⟨2 * k + 1, by omega⟩ (K.rRange 1 (2 * k + 1) (by omega) K.base)) := by
        rw [K.rRange_congr 1 hk (by omega : 2 * k + 3 ≤ d) (by omega)]
        have h1 : 1 ≤ 2 * k + 2 := by omega
        have h2 : 1 ≤ 2 * k + 1 := by omega
        simp only [rRange, h1, h2, ↓reduceIte]
      rw [hstep]

/-- Product σ_3 σ_5 ... σ_{2k-1} (0-indexed: σ 2 * σ 4 * ... * σ (2k-2)) for k ≥ 1. -/
def oddProdFrom2 : (k : Nat) → 2 * k ≤ d → K.G
  | 0, _ => K.grp.one
  | 1, _ => K.grp.one
  | k + 2, hk => K.grp.mul (oddProdFrom2 (k + 1) (by omega)) (K.σ ⟨2 * k + 2, by omega⟩)

theorem act_oddProdFrom2 : ∀ (k : Nat) (hk : 2 * k ≤ d), 1 ≤ k →
    K.act (K.oddProdFrom2 k hk) K.base = K.rRange 2 (2 * k) hk K.base
  | 0, _, h1 => by omega
  | 1, hk, _ => by
      simp only [oddProdFrom2, K.act_one, rRange]
      have h0 : ¬ (2 ≤ 1) := by omega
      simp [h0]
  | k + 2, hk, _ => by
      simp only [oddProdFrom2]
      rw [K.act_mul, K.act_σ, K.act_r, K.act_r, act_oddProdFrom2 (k + 1) (by omega) (by omega)]
      have hstep : K.rRange 2 (2 * (k + 2)) hk K.base =
          K.r ⟨2 * k + 3, by omega⟩ (K.r ⟨2 * k + 2, by omega⟩ (K.rRange 2 (2 * (k + 1)) (by omega) K.base)) := by
        rw [K.rRange_congr 2 hk (by omega : 2 * k + 4 ≤ d) (by omega),
            K.rRange_succ 2 (2 * k + 3) (by omega) (by omega),
            K.rRange_succ 2 (2 * k + 2) (by omega) (by omega)]
        congr 2
      rw [hstep]

/-- Left Petrie automorphism ψ_L = σ_1 σ_3 ... σ_{d-1} for even rank d. -/
def ψL (heven : d % 2 = 0) : K.G :=
  K.oddProd (d / 2) (by omega)

/-- Right Petrie automorphism ψ_R = σ_1^{-1} σ_3 ... σ_{d-1} for even rank d. -/
def ψR (heven : d % 2 = 0) : K.G :=
  K.grp.mul (K.grp.inv (K.σ ⟨0, by have := K.hd; omega⟩)) (K.oddProdFrom2 (d / 2) (by omega))

theorem act_ψL (heven : d % 2 = 0) : K.act (K.ψL heven) K.base = K.PiL K.base := by
  unfold ψL PiL
  rw [K.act_oddProd (d / 2) (by omega)]
  exact K.rPrefix_congr (by omega) (Nat.le_refl d) (by omega) K.base

theorem act_ψR (heven : d % 2 = 0) : K.act (K.ψR heven) K.base = K.PiR K.base := by
  unfold ψR PiR
  have hm : 1 ≤ d / 2 := by have := K.hd; omega
  rw [K.act_mul, K.act_oddProdFrom2 (d / 2) (by omega) hm, K.act_rRange, K.act_σ_inv]
  exact K.rRange_congr 2 (by omega) (Nat.le_refl d) (by omega) _

theorem iterZ_eq_act_zpow (P Pinv : K.Flag → K.Flag)
    (hleft : ∀ x, Pinv (P x) = x) (hright : ∀ x, P (Pinv x) = x)
    (hcomm : ∀ (g : K.G) (x : K.Flag), K.act g (P x) = P (K.act g x))
    (ψ : K.G) (hψ : K.act ψ K.base = P K.base) :
    ∀ k : Int, iterZ P Pinv k K.base = K.act (K.grp.zpow ψ k) K.base := by
  have hinv_base : K.act (K.grp.inv ψ) K.base = Pinv K.base := by
    have h1 := congrArg (K.act (K.grp.inv ψ)) hψ
    rw [K.act_inv_act, hcomm] at h1
    have h2 := congrArg Pinv h1
    rw [hleft] at h2
    exact h2.symm
  have hcomm_inv : ∀ (g : K.G) (x : K.Flag), K.act g (Pinv x) = Pinv (K.act g x) := by
    intro g x
    have h1 := hcomm g (Pinv x)
    rw [hright] at h1
    have h2 := congrArg Pinv h1
    rw [hleft] at h2
    exact h2.symm
  intro k
  match k with
  | Int.ofNat n =>
      induction n with
      | zero => exact (K.act_one K.base).symm
      | succ n ih =>
          have ih' : iterNat P n K.base = K.act (K.grp.powNat ψ n) K.base := ih
          change P (iterNat P n K.base) = K.act (K.grp.powNat ψ (n + 1)) K.base
          rw [ih', K.grp.powNat_succ, K.act_mul, hψ, hcomm]
  | Int.negSucc n =>
      induction n with
      | zero =>
          change Pinv K.base = K.act (K.grp.inv (K.grp.powNat ψ 1)) K.base
          rw [K.grp.powNat_one, hinv_base]
      | succ n ih =>
          have ih' : iterNat Pinv (n + 1) K.base = K.act (K.grp.inv (K.grp.powNat ψ (n + 1))) K.base := ih
          change Pinv (iterNat Pinv (n + 1) K.base) = K.act (K.grp.inv (K.grp.powNat ψ (n + 2))) K.base
          rw [ih', ← hcomm_inv, ← hinv_base, ← K.act_mul, ← K.grp.inv_mul, ← K.grp.powNat_succ_left]

/-- General even-rank acopticity criterion for any Petrie map acting like ψ ∈ Γ^+. -/
theorem acopticAt_iff_of_act (P Pinv : K.Flag → K.Flag)
    (hleft : ∀ x, Pinv (P x) = x) (hright : ∀ x, P (Pinv x) = x)
    (hcomm : ∀ (g : K.G) (x : K.Flag), K.act g (P x) = P (K.act g x))
    (ψ : K.G) (hψ : K.act ψ K.base = P K.base) (j : Fin d) :
    K.IsAcopticAt P Pinv j ↔
      ∀ k : Int, K.Stab j (K.grp.zpow ψ k) → K.grp.zpow ψ k = K.grp.one := by
  have hiter := K.iterZ_eq_act_zpow P Pinv hleft hright hcomm ψ hψ
  constructor
  · intro hac k hstab
    have hface : K.face j (iterZ P Pinv k K.base) = K.face j (iterZ P Pinv 0 K.base) := by
      rw [hiter k, hiter 0, K.grp.zpow_zero, K.act_one]
      exact hstab
    have heq := hac k 0 hface
    rw [hiter k, hiter 0, K.grp.zpow_zero, K.act_one] at heq
    exact K.act_free_base _ heq
  · intro hcond a b hface
    rw [hiter a, hiter b] at hface ⊢
    rw [K.stab_iff_face_eq] at hface
    have hsub : K.grp.mul (K.grp.inv (K.grp.zpow ψ b)) (K.grp.zpow ψ a) = K.grp.zpow ψ (a - b) := by
      rw [← K.grp.zpow_neg, ← K.grp.zpow_add]
      congr 1; omega
    rw [hsub] at hface
    have hone := hcond (a - b) hface
    rw [← hsub] at hone
    have hab : K.grp.zpow ψ a = K.grp.zpow ψ b := by
      apply K.grp.mul_left_cancel (a := K.grp.inv (K.grp.zpow ψ b))
      rw [K.grp.mul_left_inv, hone]
    rw [hab]

/-- **Theorem 1A (Problem 7, Even Rank — Left Petrie Scheme)**:
    For any chiral d-polytope of even rank d ≥ 4, the left Petrie scheme is acoptic
    if and only if ⟨ψ_L⟩ ∩ G_j = {1} for every proper rank j ∈ {0, ..., d-1}. -/
theorem problem7_even_left (heven : d % 2 = 0) :
    K.IsAcoptic K.PiL K.PiLinv ↔
      ∀ (j : Fin d) (k : Int),
        K.Stab j (K.grp.zpow (K.ψL heven) k) → K.grp.zpow (K.ψL heven) k = K.grp.one := by
  constructor
  · intro h j
    exact (K.acopticAt_iff_of_act K.PiL K.PiLinv K.PiL_left_inv K.PiL_right_inv
      K.act_PiL (K.ψL heven) (K.act_ψL heven) j).mp (h j)
  · intro h j
    exact (K.acopticAt_iff_of_act K.PiL K.PiLinv K.PiL_left_inv K.PiL_right_inv
      K.act_PiL (K.ψL heven) (K.act_ψL heven) j).mpr (h j)

/-- **Theorem 1B (Problem 7, Even Rank — Right Petrie Scheme)**:
    For any chiral d-polytope of even rank d ≥ 4, the right Petrie scheme is acoptic
    if and only if ⟨ψ_R⟩ ∩ G_j = {1} for every proper rank j ∈ {0, ..., d-1}. -/
theorem problem7_even_right (heven : d % 2 = 0) :
    K.IsAcoptic K.PiR K.PiRinv ↔
      ∀ (j : Fin d) (k : Int),
        K.Stab j (K.grp.zpow (K.ψR heven) k) → K.grp.zpow (K.ψR heven) k = K.grp.one := by
  constructor
  · intro h j
    exact (K.acopticAt_iff_of_act K.PiR K.PiRinv K.PiR_left_inv K.PiR_right_inv
      K.act_PiR (K.ψR heven) (K.act_ψR heven) j).mp (h j)
  · intro h j
    exact (K.acopticAt_iff_of_act K.PiR K.PiRinv K.PiR_left_inv K.PiR_right_inv
      K.act_PiR (K.ψR heven) (K.act_ψR heven) j).mpr (h j)

/-- **Corollary 1A (Problem 8, Even Rank — Left Petrie Path)**:
    For any chiral d-polytope of even rank d ≥ 4, the left Petrie path is a polygon
    if and only if ⟨ψ_L⟩ ∩ G_0 = {1} and ⟨ψ_L⟩ ∩ G_1 = {1}. -/
theorem problem8_even_left (heven : d % 2 = 0) :
    K.IsPetriePolygon K.PiL K.PiLinv ↔
      (∀ k : Int, K.Stab ⟨0, by have := K.hd; omega⟩ (K.grp.zpow (K.ψL heven) k) →
          K.grp.zpow (K.ψL heven) k = K.grp.one) ∧
      (∀ k : Int, K.Stab ⟨1, by have := K.hd; omega⟩ (K.grp.zpow (K.ψL heven) k) →
          K.grp.zpow (K.ψL heven) k = K.grp.one) := by
  unfold IsPetriePolygon
  rw [K.acopticAt_iff_of_act K.PiL K.PiLinv K.PiL_left_inv K.PiL_right_inv
        K.act_PiL (K.ψL heven) (K.act_ψL heven),
      K.acopticAt_iff_of_act K.PiL K.PiLinv K.PiL_left_inv K.PiL_right_inv
        K.act_PiL (K.ψL heven) (K.act_ψL heven)]

/-- **Corollary 1B (Problem 8, Even Rank — Right Petrie Path)**:
    For any chiral d-polytope of even rank d ≥ 4, the right Petrie path is a polygon
    if and only if ⟨ψ_R⟩ ∩ G_0 = {1} and ⟨ψ_R⟩ ∩ G_1 = {1}. -/
theorem problem8_even_right (heven : d % 2 = 0) :
    K.IsPetriePolygon K.PiR K.PiRinv ↔
      (∀ k : Int, K.Stab ⟨0, by have := K.hd; omega⟩ (K.grp.zpow (K.ψR heven) k) →
          K.grp.zpow (K.ψR heven) k = K.grp.one) ∧
      (∀ k : Int, K.Stab ⟨1, by have := K.hd; omega⟩ (K.grp.zpow (K.ψR heven) k) →
          K.grp.zpow (K.ψR heven) k = K.grp.one) := by
  unfold IsPetriePolygon
  rw [K.acopticAt_iff_of_act K.PiR K.PiRinv K.PiR_left_inv K.PiR_right_inv
        K.act_PiR (K.ψR heven) (K.act_ψR heven),
      K.acopticAt_iff_of_act K.PiR K.PiRinv K.PiR_left_inv K.PiR_right_inv
        K.act_PiR (K.ψR heven) (K.act_ψR heven)]

/-! ## Section 5: Problem 7 & 8 (Odd Rank d = 2m + 1 ≥ 3) -/

/-- Full sequential product σ_1 σ_2 ... σ_k (0-indexed: σ 0 * σ 1 * ... * σ (k-1)). -/
def seqProd : (k : Nat) → k ≤ d - 1 → K.G
  | 0, _ => K.grp.one
  | 1, hk => K.σ ⟨0, by omega⟩
  | k + 2, hk => K.grp.mul (seqProd (k + 1) (by omega)) (K.σ ⟨k + 1, by omega⟩)

theorem act_seqProd : ∀ (k : Nat) (hk : k ≤ d - 1), 1 ≤ k →
    K.act (K.seqProd k hk) K.base = K.r ⟨k, by have := K.hd; omega⟩ (K.r ⟨0, by have := K.hd; omega⟩ K.base)
  | 0, _, h1 => by omega
  | 1, hk, _ => K.act_σ ⟨0, by omega⟩
  | k + 2, hk, _ => by
      simp only [seqProd]
      rw [K.act_mul, K.act_σ, K.act_r, K.act_r, act_seqProd (k + 1) (by omega) (by omega),
          K.r_invol]

/-- Two-step left Petrie automorphism α_L = (σ_1 σ_3 ... σ_{d-2})(σ_1 σ_2 ... σ_{d-1})(σ_2 σ_4 ... σ_{d-1})
    for odd rank d = 2m + 1 ≥ 3. -/
def αL (hodd : d % 2 = 1) : K.G :=
  K.grp.mul
    (K.grp.mul (K.oddProd (d / 2) (by omega)) (K.seqProd (d - 1) (Nat.le_refl _)))
    (K.evenProd (d / 2) (by omega))

theorem act_αL (hodd : d % 2 = 1) : K.act (K.αL hodd) K.base = K.PiL (K.PiL K.base) := by
  unfold αL PiL
  have hd3 := K.hd
  have hm : 2 * (d / 2) + 1 = d := by omega
  have h1 : 1 ≤ d - 1 := by omega
  rw [K.act_mul, K.act_evenProd (d / 2) (by omega), K.act_rRange,
      K.act_mul, K.act_seqProd (d - 1) (Nat.le_refl _) h1, K.act_r, K.act_r,
      K.act_oddProd (d / 2) (by omega)]
  have hcomm0 : K.r ⟨d - 1, by omega⟩ (K.r ⟨0, by omega⟩ (K.rPrefix (2 * (d / 2)) (by omega) K.base)) =
      K.r ⟨0, by omega⟩ (K.r ⟨d - 1, by omega⟩ (K.rPrefix (2 * (d / 2)) (by omega) K.base)) := by
    exact K.r_comm_symm ⟨d - 1, by omega⟩ ⟨0, by omega⟩ _ (by simp; omega)
  rw [hcomm0]
  -- Now RHS is rPrefix d (rPrefix d base) = rRange 1 d (r 0 (r (d-1) (rPrefix (d-1) base)))
  have hsplit : ∀ x, K.rPrefix d (Nat.le_refl d) x =
      K.rRange 1 d (Nat.le_refl d) (K.r ⟨0, by omega⟩ x) := by
    intro x
    rw [← K.rRange_zero_eq_rPrefix d (Nat.le_refl d) x,
        K.rRange_split 0 1 d (by omega) (by omega) (Nat.le_refl d) x]
    simp only [rRange, Nat.le_refl, ↓reduceIte]
  rw [hsplit (K.rPrefix d (Nat.le_refl d) K.base)]
  have hstep : K.rPrefix d (Nat.le_refl d) K.base =
      K.r ⟨d - 1, by omega⟩ (K.rPrefix (2 * (d / 2)) (by omega) K.base) := by
    rw [K.rPrefix_congr (Nat.le_refl d) (by omega : 2 * (d / 2) + 1 ≤ d) (by omega)]
    change K.r ⟨2 * (d / 2), by omega⟩ (K.rPrefix (2 * (d / 2)) (by omega) K.base) = _
    congr 1; apply Fin.ext; simp; omega
  rw [hstep]
  exact K.rRange_congr 1 (by omega) (Nat.le_refl d) hm _

theorem parity_PiL_odd (hodd : d % 2 = 1) (x : K.Flag) :
    K.parity (K.PiL x) = !(K.parity x) := by
  unfold PiL
  rw [K.parity_rPrefix d (Nat.le_refl d) x]
  have h : d % 2 ≠ 0 := by omega
  simp [h]

theorem iterZ_PiL_two_mul (hodd : d % 2 = 1) (k : Int) :
    iterZ K.PiL K.PiLinv (2 * k) K.base = K.act (K.grp.zpow (K.αL hodd) k) K.base := by
  have h2left : ∀ x, K.PiLinv (K.PiLinv (K.PiL (K.PiL x))) = x := by
    intro x; rw [K.PiL_left_inv, K.PiL_left_inv]
  have h2right : ∀ x, K.PiL (K.PiL (K.PiLinv (K.PiLinv x))) = x := by
    intro x; rw [K.PiL_right_inv, K.PiL_right_inv]
  have h2comm : ∀ (g : K.G) (x : K.Flag), K.act g (K.PiL (K.PiL x)) = K.PiL (K.PiL (K.act g x)) := by
    intro g x; rw [K.act_PiL, K.act_PiL]
  have hiter2 := K.iterZ_eq_act_zpow (fun x => K.PiL (K.PiL x)) (fun x => K.PiLinv (K.PiLinv x))
    h2left h2right h2comm (K.αL hodd) (K.act_αL hodd) k
  rw [← hiter2]
  -- Prove iterZ PiL PiLinv (2*k) x = iterZ (PiL∘PiL) (PiLinv∘PiLinv) k x
  have hdouble : ∀ (m : Int) (x : K.Flag),
      iterZ K.PiL K.PiLinv (2 * m) x =
        iterZ (fun y => K.PiL (K.PiL y)) (fun y => K.PiLinv (K.PiLinv y)) m x := by
    intro m
    match m with
    | Int.ofNat n =>
        induction n with
        | zero => intro x; rfl
        | succ n ih =>
            intro x
            have h1 : (2 : Int) * Int.ofNat (n + 1) = (2 * Int.ofNat n) + 1 + 1 := by
              simp [Int.ofNat_eq_natCast]; omega
            rw [h1, iterZ_add_one K.PiL K.PiLinv K.PiL_right_inv,
                iterZ_add_one K.PiL K.PiLinv K.PiL_right_inv, ih x]
            rfl
    | Int.negSucc n =>
        induction n with
        | zero =>
            intro x
            have h1 : (2 : Int) * Int.negSucc 0 = (0 : Int) - 1 - 1 := by omega
            rw [h1, iterZ_sub_one K.PiL K.PiLinv K.PiL_left_inv K.PiL_right_inv,
                iterZ_sub_one K.PiL K.PiLinv K.PiL_left_inv K.PiL_right_inv]
            rfl
        | succ n ih =>
            intro x
            have h1 : (2 : Int) * Int.negSucc (n + 1) = (2 * Int.negSucc n) - 1 - 1 := by omega
            rw [h1, iterZ_sub_one K.PiL K.PiLinv K.PiL_left_inv K.PiL_right_inv,
                iterZ_sub_one K.PiL K.PiLinv K.PiL_left_inv K.PiL_right_inv, ih x]
            rfl
  exact hdouble k K.base

theorem iterZ_PiL_two_mul_add_one (hodd : d % 2 = 1) (k : Int) :
    iterZ K.PiL K.PiLinv (2 * k + 1) K.base = K.act (K.grp.zpow (K.αL hodd) k) (K.PiL K.base) := by
  rw [iterZ_add_one K.PiL K.PiLinv K.PiL_right_inv, K.iterZ_PiL_two_mul hodd k, K.act_PiL]

theorem odd_even_flags_ne (hodd : d % 2 = 1) (a b : Int) :
    iterZ K.PiL K.PiLinv (2 * a) K.base ≠ iterZ K.PiL K.PiLinv (2 * b + 1) K.base := by
  intro heq
  have hp := congrArg K.parity heq
  rw [K.iterZ_PiL_two_mul hodd a, K.iterZ_PiL_two_mul_add_one hodd b,
      K.parity_act, K.parity_act, K.parity_PiL_odd hodd] at hp
  cases h : K.parity K.base <;> simp [h] at hp

/-- Explicit odd-step face-shift element γ_j^L ∈ Γ^+ satisfying
    face_j(Π_L(base)) = face_j(γ_j^L · base) for every proper rank j ∈ Fin d (d odd). -/
def γL (hodd : d % 2 = 1) (j : Fin d) : K.G :=
  if hlast : j.val = d - 1 then
    K.grp.mul (K.oddProd (d / 2) (by omega)) (K.grp.inv (K.σ ⟨d - 2, by have := K.hd; omega⟩))
  else if hpar : j.val % 2 = 1 then
    K.oddProd ((j.val + 1) / 2) (by omega)
  else
    K.oddProd ((j.val + 2) / 2) (by omega)

theorem face_PiL_base_eq (hodd : d % 2 = 1) (j : Fin d) :
    K.face j (K.PiL K.base) = K.face j (K.act (K.γL hodd j) K.base) := by
  unfold γL PiL
  split
  · next hlast =>
      have hm : 2 * (d / 2) = d - 1 := by omega
      rw [K.act_mul, K.act_σ_inv, K.act_r, K.act_r, K.act_oddProd (d / 2) (by omega)]
      have hne : (⟨d - 2, by have := K.hd; omega⟩ : Fin d) ≠ j := by
        intro heq; have := congrArg Fin.val heq; simp at this; have := K.hd; omega
      rw [K.face_r_ne _ _ _ hne]
      have hidx : (⟨d - 2 + 1, by have := K.hd; omega⟩ : Fin d) = ⟨d - 1, by have := K.hd; omega⟩ := by
        apply Fin.ext; simp; omega
      rw [hidx]
      have hstep : K.rPrefix d (Nat.le_refl d) K.base =
          K.r ⟨d - 1, by have := K.hd; omega⟩ (K.rPrefix (2 * (d / 2)) (by omega) K.base) := by
        rw [K.rPrefix_congr (Nat.le_refl d) (by omega : 2 * (d / 2) + 1 ≤ d) (by omega)]
        change K.r ⟨2 * (d / 2), by omega⟩ (K.rPrefix (2 * (d / 2)) (by omega) K.base) = _
        congr 1; apply Fin.ext; simp; omega
      rw [hstep]
  · next hlast =>
      split
      · next hpar =>
          rw [K.act_oddProd ((j.val + 1) / 2) (by omega)]
          have hk : 2 * ((j.val + 1) / 2) = j.val + 1 := by omega
          rw [← K.rRange_zero_eq_rPrefix d (Nat.le_refl d),
              K.rRange_split 0 (2 * ((j.val + 1) / 2)) d (by omega) (by omega) (Nat.le_refl d),
              K.face_rRange_above _ _ _ j (by omega),
              K.rRange_zero_eq_rPrefix]
      · next hpar =>
          rw [K.act_oddProd ((j.val + 2) / 2) (by omega)]
          have hk : 2 * ((j.val + 2) / 2) = j.val + 2 := by omega
          rw [← K.rRange_zero_eq_rPrefix d (Nat.le_refl d),
              K.rRange_split 0 (2 * ((j.val + 2) / 2)) d (by omega) (by omega) (Nat.le_refl d),
              K.face_rRange_above _ _ _ j (by omega),
              K.rRange_zero_eq_rPrefix]

theorem γL_zero (hodd : d % 2 = 1) :
    K.γL hodd ⟨0, by have := K.hd; omega⟩ = K.σ ⟨0, by have := K.hd; omega⟩ := by
  unfold γL
  have h1 : ¬ ((0 : Nat) = d - 1) := by have := K.hd; omega
  have h2 : ¬ ((0 : Nat) % 2 = 1) := by omega
  simp only [h1, h2, ↓reduceDIte]
  change K.oddProd 1 (by have := K.hd; omega) = K.σ ⟨0, by have := K.hd; omega⟩
  simp [oddProd, K.grp.one_mul]

theorem γL_one (hodd : d % 2 = 1) :
    K.γL hodd ⟨1, by have := K.hd; omega⟩ = K.σ ⟨0, by have := K.hd; omega⟩ := by
  unfold γL
  have h1 : ¬ ((1 : Nat) = d - 1) := by have := K.hd; omega
  have h2 : (1 : Nat) % 2 = 1 := by omega
  simp only [h1, h2, ↓reduceDIte]
  change K.oddProd 1 (by have := K.hd; omega) = K.σ ⟨0, by have := K.hd; omega⟩
  simp [oddProd, K.grp.one_mul]

/-- Exact rank-by-rank characterization of acopticity for odd rank d = 2m + 1 ≥ 3. -/
theorem acopticAt_odd_left_iff (hodd : d % 2 = 1) (j : Fin d) :
    K.IsAcopticAt K.PiL K.PiLinv j ↔
      (∀ k : Int, K.Stab j (K.grp.zpow (K.αL hodd) k) → K.grp.zpow (K.αL hodd) k = K.grp.one) ∧
      (∀ k : Int, K.Stab j (K.grp.mul (K.grp.mul (K.grp.inv (K.γL hodd j)) (K.grp.zpow (K.αL hodd) k)) (K.γL hodd j)) →
          K.grp.zpow (K.αL hodd) k = K.grp.one) ∧
      (∀ k : Int, ¬ K.Stab j (K.grp.mul (K.grp.inv (K.γL hodd j)) (K.grp.zpow (K.αL hodd) k))) := by
  have hγ := K.face_PiL_base_eq hodd j
  constructor
  · intro hac
    refine ⟨?_, ?_, ?_⟩
    · -- Even-even: ⟨α_L⟩ ∩ G_j = {1}
      intro k hstab
      have hface : K.face j (iterZ K.PiL K.PiLinv (2 * k) K.base) =
          K.face j (iterZ K.PiL K.PiLinv 0 K.base) := by
        rw [K.iterZ_PiL_two_mul hodd k, iterZ_zero]
        exact hstab
      have heq := hac (2 * k) 0 hface
      rw [K.iterZ_PiL_two_mul hodd k, iterZ_zero] at heq
      exact K.act_free_base _ heq
    · -- Odd-odd: ⟨α_L⟩ ∩ γ_j G_j γ_j^{-1} = {1}
      intro k hstab
      have hface : K.face j (iterZ K.PiL K.PiLinv (2 * k + 1) K.base) =
          K.face j (iterZ K.PiL K.PiLinv 1 K.base) := by
        rw [K.iterZ_PiL_two_mul_add_one hodd k, iterZ_one]
        rw [K.act_face_eq _ j _ _ hγ, hγ, ← K.act_mul, K.stab_iff_face_eq]
        rw [← K.grp.mul_assoc]
        exact hstab
      have heq := hac (2 * k + 1) 1 hface
      rw [K.iterZ_PiL_two_mul_add_one hodd k, iterZ_one] at heq
      have h2 := congrArg K.PiLinv heq
      rw [K.act_PiL, K.PiL_left_inv, K.PiL_left_inv] at h2
      exact K.act_free_base _ h2
    · -- Even-odd: ⟨α_L⟩ ∩ γ_j G_j = ∅
      intro k hstab
      have hface : K.face j (iterZ K.PiL K.PiLinv (2 * k) K.base) =
          K.face j (iterZ K.PiL K.PiLinv 1 K.base) := by
        rw [K.iterZ_PiL_two_mul hodd k, iterZ_one, hγ, K.stab_iff_face_eq]
        exact hstab
      have heq := hac (2 * k) 1 hface
      exact K.odd_even_flags_ne hodd k 0 heq
  · rintro ⟨hee, hoo, heo⟩ a b hface
    have hdivA : a = 2 * (a / 2) ∨ a = 2 * (a / 2) + 1 := by omega
    have hdivB : b = 2 * (b / 2) ∨ b = 2 * (b / 2) + 1 := by omega
    rcases hdivA with ha | ha <;> rcases hdivB with hb | hb
    · -- Both even
      rw [ha, hb, K.iterZ_PiL_two_mul hodd, K.iterZ_PiL_two_mul hodd] at hface ⊢
      rw [K.stab_iff_face_eq] at hface
      have hsub : K.grp.mul (K.grp.inv (K.grp.zpow (K.αL hodd) (b / 2)))
          (K.grp.zpow (K.αL hodd) (a / 2)) = K.grp.zpow (K.αL hodd) (a / 2 - b / 2) := by
        rw [← K.grp.zpow_neg, ← K.grp.zpow_add]; congr 1; omega
      rw [hsub] at hface
      have hone := hee (a / 2 - b / 2) hface
      rw [← hsub] at hone
      have heqG : K.grp.zpow (K.αL hodd) (a / 2) = K.grp.zpow (K.αL hodd) (b / 2) := by
        apply K.grp.mul_left_cancel (a := K.grp.inv (K.grp.zpow (K.αL hodd) (b / 2)))
        rw [K.grp.mul_left_inv, hone]
      rw [heqG]
    · -- a even, b odd: impossible by heo
      rw [ha, hb, K.iterZ_PiL_two_mul hodd, K.iterZ_PiL_two_mul_add_one hodd] at hface
      have h1 : K.face j (K.act (K.grp.zpow (K.αL hodd) (a / 2)) K.base) =
          K.face j (K.act (K.grp.mul (K.grp.zpow (K.αL hodd) (b / 2)) (K.γL hodd j)) K.base) := by
        rw [K.act_mul, ← K.act_face_eq _ j _ _ hγ]
        exact hface
      rw [K.stab_iff_face_eq, K.grp.inv_mul, K.grp.mul_assoc] at h1
      have hsub : K.grp.mul (K.grp.inv (K.grp.zpow (K.αL hodd) (b / 2)))
          (K.grp.zpow (K.αL hodd) (a / 2)) = K.grp.zpow (K.αL hodd) (a / 2 - b / 2) := by
        rw [← K.grp.zpow_neg, ← K.grp.zpow_add]; congr 1; omega
      rw [hsub] at h1
      exact False.elim (heo (a / 2 - b / 2) h1)
    · -- a odd, b even: impossible by heo
      rw [ha, hb, K.iterZ_PiL_two_mul_add_one hodd, K.iterZ_PiL_two_mul hodd] at hface
      have hface' := hface.symm
      have h1 : K.face j (K.act (K.grp.zpow (K.αL hodd) (b / 2)) K.base) =
          K.face j (K.act (K.grp.mul (K.grp.zpow (K.αL hodd) (a / 2)) (K.γL hodd j)) K.base) := by
        rw [K.act_mul, ← K.act_face_eq _ j _ _ hγ]
        exact hface'
      rw [K.stab_iff_face_eq, K.grp.inv_mul, K.grp.mul_assoc] at h1
      have hsub : K.grp.mul (K.grp.inv (K.grp.zpow (K.αL hodd) (a / 2)))
          (K.grp.zpow (K.αL hodd) (b / 2)) = K.grp.zpow (K.αL hodd) (b / 2 - a / 2) := by
        rw [← K.grp.zpow_neg, ← K.grp.zpow_add]; congr 1; omega
      rw [hsub] at h1
      exact False.elim (heo (b / 2 - a / 2) h1)
    · -- Both odd
      rw [ha, hb, K.iterZ_PiL_two_mul_add_one hodd, K.iterZ_PiL_two_mul_add_one hodd] at hface ⊢
      have h1 : K.face j (K.act (K.grp.mul (K.grp.zpow (K.αL hodd) (a / 2)) (K.γL hodd j)) K.base) =
          K.face j (K.act (K.grp.mul (K.grp.zpow (K.αL hodd) (b / 2)) (K.γL hodd j)) K.base) := by
        rw [K.act_mul, K.act_mul, ← K.act_face_eq _ j _ _ hγ, ← K.act_face_eq _ j _ _ hγ]
        exact hface
      rw [K.stab_iff_face_eq, K.grp.inv_mul] at h1
      have hsub : K.grp.mul (K.grp.inv (K.grp.zpow (K.αL hodd) (b / 2)))
          (K.grp.zpow (K.αL hodd) (a / 2)) = K.grp.zpow (K.αL hodd) (a / 2 - b / 2) := by
        rw [← K.grp.zpow_neg, ← K.grp.zpow_add]; congr 1; omega
      have hreassoc : K.grp.mul (K.grp.mul (K.grp.inv (K.γL hodd j)) (K.grp.inv (K.grp.zpow (K.αL hodd) (b / 2))))
          (K.grp.mul (K.grp.zpow (K.αL hodd) (a / 2)) (K.γL hodd j)) =
          K.grp.mul (K.grp.mul (K.grp.inv (K.γL hodd j)) (K.grp.zpow (K.αL hodd) (a / 2 - b / 2))) (K.γL hodd j) := by
        rw [K.grp.mul_assoc, ← K.grp.mul_assoc (K.grp.inv (K.grp.zpow _ _)), hsub, ← K.grp.mul_assoc]
      rw [hreassoc] at h1
      have hone := hoo (a / 2 - b / 2) h1
      rw [← hsub] at hone
      have heqG : K.grp.zpow (K.αL hodd) (a / 2) = K.grp.zpow (K.αL hodd) (b / 2) := by
        apply K.grp.mul_left_cancel (a := K.grp.inv (K.grp.zpow (K.αL hodd) (b / 2)))
        rw [K.grp.mul_left_inv, hone]
      rw [heqG]

/-- **Theorem 2 (Problem 7, Odd Rank — Left Petrie Scheme)**:
    For any chiral d-polytope of odd rank d = 2m + 1 ≥ 3, the left Petrie scheme is acoptic
    if and only if for every proper rank j ∈ {0, ..., d-1}:
      (1) ⟨α_L⟩ ∩ G_j = {1},
      (2) ⟨α_L⟩ ∩ γ_j^L G_j (γ_j^L)^{-1} = {1}, and
      (3) ⟨α_L⟩ ∩ γ_j^L G_j = ∅. -/
theorem problem7_odd_left (hodd : d % 2 = 1) :
    K.IsAcoptic K.PiL K.PiLinv ↔
      ∀ j : Fin d,
        (∀ k : Int, K.Stab j (K.grp.zpow (K.αL hodd) k) → K.grp.zpow (K.αL hodd) k = K.grp.one) ∧
        (∀ k : Int, K.Stab j (K.grp.mul (K.grp.mul (K.grp.inv (K.γL hodd j)) (K.grp.zpow (K.αL hodd) k)) (K.γL hodd j)) →
            K.grp.zpow (K.αL hodd) k = K.grp.one) ∧
        (∀ k : Int, ¬ K.Stab j (K.grp.mul (K.grp.inv (K.γL hodd j)) (K.grp.zpow (K.αL hodd) k))) := by
  constructor
  · intro h j; exact (K.acopticAt_odd_left_iff hodd j).mp (h j)
  · intro h j; exact (K.acopticAt_odd_left_iff hodd j).mpr (h j)

/-- **Corollary 2 (Problem 8, Odd Rank — Left Petrie Path)**:
    For any chiral d-polytope of odd rank d = 2m + 1 ≥ 3, the left Petrie path is a polygon
    if and only if conditions (1)-(3) hold for j = 0 and j = 1 (with γ_0^L = γ_1^L = σ_1). -/
theorem problem8_odd_left (hodd : d % 2 = 1) :
    K.IsPetriePolygon K.PiL K.PiLinv ↔
      ((∀ k : Int, K.Stab ⟨0, by have := K.hd; omega⟩ (K.grp.zpow (K.αL hodd) k) →
          K.grp.zpow (K.αL hodd) k = K.grp.one) ∧
       (∀ k : Int, K.Stab ⟨0, by have := K.hd; omega⟩
          (K.grp.mul (K.grp.mul (K.grp.inv (K.σ ⟨0, by have := K.hd; omega⟩)) (K.grp.zpow (K.αL hodd) k))
            (K.σ ⟨0, by have := K.hd; omega⟩)) →
          K.grp.zpow (K.αL hodd) k = K.grp.one) ∧
       (∀ k : Int, ¬ K.Stab ⟨0, by have := K.hd; omega⟩
          (K.grp.mul (K.grp.inv (K.σ ⟨0, by have := K.hd; omega⟩)) (K.grp.zpow (K.αL hodd) k)))) ∧
      ((∀ k : Int, K.Stab ⟨1, by have := K.hd; omega⟩ (K.grp.zpow (K.αL hodd) k) →
          K.grp.zpow (K.αL hodd) k = K.grp.one) ∧
       (∀ k : Int, K.Stab ⟨1, by have := K.hd; omega⟩
          (K.grp.mul (K.grp.mul (K.grp.inv (K.σ ⟨0, by have := K.hd; omega⟩)) (K.grp.zpow (K.αL hodd) k))
            (K.σ ⟨0, by have := K.hd; omega⟩)) →
          K.grp.zpow (K.αL hodd) k = K.grp.one) ∧
       (∀ k : Int, ¬ K.Stab ⟨1, by have := K.hd; omega⟩
          (K.grp.mul (K.grp.inv (K.σ ⟨0, by have := K.hd; omega⟩)) (K.grp.zpow (K.αL hodd) k)))) := by
  unfold IsPetriePolygon
  rw [K.acopticAt_odd_left_iff hodd ⟨0, by have := K.hd; omega⟩,
      K.acopticAt_odd_left_iff hodd ⟨1, by have := K.hd; omega⟩,
      K.γL_zero hodd, K.γL_one hodd]

/-! ## Section 6: Rank 3 Left-Right Symmetry of Acopticity and Polygonality -/

section Rank3

variable (K3 : ChiralPolytope 3)

theorem rank3_PiL_eq (x : K3.Flag) :
    K3.PiL x = K3.r ⟨2, by omega⟩ (K3.r ⟨1, by omega⟩ (K3.r ⟨0, by omega⟩ x)) := rfl

theorem rank3_PiLinv_eq (x : K3.Flag) :
    K3.PiLinv x = K3.r ⟨0, by omega⟩ (K3.r ⟨1, by omega⟩ (K3.r ⟨2, by omega⟩ x)) := rfl

theorem rank3_PiR_eq (x : K3.Flag) :
    K3.PiR x = K3.r ⟨2, by omega⟩ (K3.r ⟨0, by omega⟩ (K3.r ⟨1, by omega⟩ x)) := by
  unfold PiR
  rw [K3.rRange_succ 2 2 (Nat.le_refl 3) (Nat.le_refl 2),
      K3.rRange_of_le 2 2 (by omega) (Nat.le_refl 2)]

theorem rank3_PiRinv_eq (x : K3.Flag) :
    K3.PiRinv x = K3.r ⟨1, by omega⟩ (K3.r ⟨0, by omega⟩ (K3.r ⟨2, by omega⟩ x)) := by
  unfold PiRinv
  have hstep : K3.rRangeInv 2 3 (Nat.le_refl 3) x = K3.r ⟨2, by omega⟩ x := by
    simp only [rRangeInv, Nat.le_refl, ↓reduceIte]
    exact K3.rRangeInv_of_le 2 2 (by omega) (Nat.le_refl 2) _
  rw [hstep]

theorem rank3_PiR_r2 (x : K3.Flag) :
    K3.PiR (K3.r ⟨2, by omega⟩ x) = K3.r ⟨2, by omega⟩ (K3.PiLinv x) := by
  rw [K3.rank3_PiR_eq, K3.rank3_PiLinv_eq]

theorem rank3_PiRinv_r2 (x : K3.Flag) :
    K3.PiRinv (K3.r ⟨2, by omega⟩ x) = K3.r ⟨2, by omega⟩ (K3.PiL x) := by
  rw [K3.rank3_PiRinv_eq, K3.rank3_PiL_eq, K3.r_invol, K3.r_invol]

/-- Fundamental Rank-3 Left-Right Identity:
    σ_1 · (Π_R^k Φ) = r_2 (Π_L^{1 - k} Φ) for all k ∈ Z. -/
theorem rank3_left_right_identity (k : Int) :
    K3.act (K3.σ ⟨0, by omega⟩) (iterZ K3.PiR K3.PiRinv k K3.base) =
      K3.r ⟨2, by omega⟩ (iterZ K3.PiL K3.PiLinv (1 - k) K3.base) := by
  have hbase : K3.act (K3.σ ⟨0, by omega⟩) K3.base =
      K3.r ⟨2, by omega⟩ (iterZ K3.PiL K3.PiLinv 1 K3.base) := by
    rw [K3.act_σ ⟨0, by omega⟩, iterZ_one, K3.rank3_PiL_eq, K3.r_invol]
  match k with
  | Int.ofNat n =>
      induction n with
      | zero => exact hbase
      | succ n ih =>
          have h1 : Int.ofNat (n + 1) = Int.ofNat n + 1 := by
            simp [Int.ofNat_eq_natCast]
          have h2 : (1 : Int) - (Int.ofNat n + 1) = (1 - Int.ofNat n) - 1 := by omega
          rw [h1, iterZ_add_one K3.PiR K3.PiRinv K3.PiR_right_inv, K3.act_PiR, ih,
              K3.rank3_PiR_r2, h2, iterZ_sub_one K3.PiL K3.PiLinv K3.PiL_left_inv K3.PiL_right_inv]
  | Int.negSucc n =>
      induction n with
      | zero =>
          have h1 : Int.negSucc 0 = (0 : Int) - 1 := by omega
          have h2 : (1 : Int) - ((0 : Int) - 1) = (1 : Int) + 1 := by omega
          rw [h1, iterZ_sub_one K3.PiR K3.PiRinv K3.PiR_left_inv K3.PiR_right_inv, iterZ_zero]
          have hcomm_inv : K3.act (K3.σ ⟨0, by omega⟩) (K3.PiRinv K3.base) =
              K3.PiRinv (K3.act (K3.σ ⟨0, by omega⟩) K3.base) := by
            have h := K3.act_PiR (K3.σ ⟨0, by omega⟩) (K3.PiRinv K3.base)
            rw [K3.PiR_right_inv] at h
            have h' := congrArg K3.PiRinv h
            rw [K3.PiR_left_inv] at h'
            exact h'.symm
          rw [hcomm_inv, hbase, K3.rank3_PiRinv_r2, h2,
              iterZ_add_one K3.PiL K3.PiLinv K3.PiL_right_inv]
      | succ n ih =>
          have h1 : Int.negSucc (n + 1) = Int.negSucc n - 1 := by omega
          have h2 : (1 : Int) - (Int.negSucc n - 1) = (1 - Int.negSucc n) + 1 := by omega
          rw [h1, iterZ_sub_one K3.PiR K3.PiRinv K3.PiR_left_inv K3.PiR_right_inv]
          have hcomm_inv : ∀ y, K3.act (K3.σ ⟨0, by omega⟩) (K3.PiRinv y) =
              K3.PiRinv (K3.act (K3.σ ⟨0, by omega⟩) y) := by
            intro y
            have h := K3.act_PiR (K3.σ ⟨0, by omega⟩) (K3.PiRinv y)
            rw [K3.PiR_right_inv] at h
            have h' := congrArg K3.PiRinv h
            rw [K3.PiR_left_inv] at h'
            exact h'.symm
          rw [hcomm_inv, ih, K3.rank3_PiRinv_r2, h2,
              iterZ_add_one K3.PiL K3.PiLinv K3.PiL_right_inv]

/-- **Theorem 3A (Rank 3 Left-Right Acopticity Equivalence)**:
    For every chiral 3-polytope (chiral polyhedron), the left Petrie scheme is acoptic
    if and only if the right Petrie scheme is acoptic. -/
theorem rank3_acoptic_left_iff_right :
    K3.IsAcoptic K3.PiL K3.PiLinv ↔ K3.IsAcoptic K3.PiR K3.PiRinv := by
  have face_map : ∀ (j : Fin 3) (k : Int),
      K3.face j (K3.act (K3.σ ⟨0, by omega⟩) (iterZ K3.PiR K3.PiRinv k K3.base)) =
        if j.val = 2 then K3.face j (iterZ K3.PiL K3.PiLinv (-k) K3.base)
        else K3.face j (iterZ K3.PiL K3.PiLinv (1 - k) K3.base) := by
    intro j k
    rw [K3.rank3_left_right_identity k]
    split
    · next hj2 =>
        have h1k : (1 : Int) - k = (-k) + 1 := by omega
        rw [h1k, iterZ_add_one K3.PiL K3.PiLinv K3.PiL_right_inv, K3.rank3_PiL_eq, K3.r_invol]
        have hne1 : (⟨1, by omega⟩ : Fin 3) ≠ j := by intro h; have := congrArg Fin.val h; simp at this; omega
        have hne0 : (⟨0, by omega⟩ : Fin 3) ≠ j := by intro h; have := congrArg Fin.val h; simp at this; omega
        rw [K3.face_r_ne _ _ _ hne1, K3.face_r_ne _ _ _ hne0]
    · next hj2 =>
        have hne2 : (⟨2, by omega⟩ : Fin 3) ≠ j := by intro h; have := congrArg Fin.val h; simp at this; omega
        rw [K3.face_r_ne _ _ _ hne2]
  have flag_eq_iff : ∀ a b : Int,
      iterZ K3.PiR K3.PiRinv a K3.base = iterZ K3.PiR K3.PiRinv b K3.base ↔
      iterZ K3.PiL K3.PiLinv (1 - a) K3.base = iterZ K3.PiL K3.PiLinv (1 - b) K3.base := by
    intro a b
    constructor
    · intro h
      have h1 := congrArg (K3.act (K3.σ ⟨0, by omega⟩)) h
      rw [K3.rank3_left_right_identity a, K3.rank3_left_right_identity b] at h1
      have h2 := congrArg (K3.r ⟨2, by omega⟩) h1
      rw [K3.r_invol, K3.r_invol] at h2
      exact h2
    · intro h
      have h1 := congrArg (K3.r ⟨2, by omega⟩) h
      rw [← K3.rank3_left_right_identity a, ← K3.rank3_left_right_identity b] at h1
      have h2 := congrArg (K3.act (K3.grp.inv (K3.σ ⟨0, by omega⟩))) h1
      rw [K3.act_inv_act, K3.act_inv_act] at h2
      exact h2
  have shift_eq_iff : ∀ a b : Int,
      iterZ K3.PiL K3.PiLinv (1 - a) K3.base = iterZ K3.PiL K3.PiLinv (1 - b) K3.base ↔
      iterZ K3.PiL K3.PiLinv (-a) K3.base = iterZ K3.PiL K3.PiLinv (-b) K3.base := by
    intro a b
    have ha : (1 : Int) - a = (-a) + 1 := by omega
    have hb : (1 : Int) - b = (-b) + 1 := by omega
    rw [ha, hb, iterZ_add_one K3.PiL K3.PiLinv K3.PiL_right_inv,
        iterZ_add_one K3.PiL K3.PiLinv K3.PiL_right_inv]
    constructor
    · intro h; have h1 := congrArg K3.PiLinv h; rw [K3.PiL_left_inv, K3.PiL_left_inv] at h1; exact h1
    · intro h; rw [h]
  constructor
  · intro hL j a b hface
    rw [← K3.act_face_iff (K3.σ ⟨0, by omega⟩) j] at hface
    rw [face_map j a, face_map j b] at hface
    split at hface
    · exact (flag_eq_iff a b).mpr ((shift_eq_iff a b).mpr (hL j (-a) (-b) hface))
    · exact (flag_eq_iff a b).mpr (hL j (1 - a) (1 - b) hface)
  · intro hR j a b hface
    by_cases hj2 : j.val = 2
    · have hface' : K3.face j (K3.act (K3.σ ⟨0, by omega⟩) (iterZ K3.PiR K3.PiRinv (-a) K3.base)) =
          K3.face j (K3.act (K3.σ ⟨0, by omega⟩) (iterZ K3.PiR K3.PiRinv (-b) K3.base)) := by
        rw [face_map j (-a), face_map j (-b)]
        simp [hj2, hface]
      rw [K3.act_face_iff] at hface'
      have heqR := hR j (-a) (-b) hface'
      have heqL := (shift_eq_iff (-a) (-b)).mp ((flag_eq_iff (-a) (-b)).mp heqR)
      simp at heqL
      exact heqL
    · have hface' : K3.face j (K3.act (K3.σ ⟨0, by omega⟩) (iterZ K3.PiR K3.PiRinv (1 - a) K3.base)) =
          K3.face j (K3.act (K3.σ ⟨0, by omega⟩) (iterZ K3.PiR K3.PiRinv (1 - b) K3.base)) := by
        rw [face_map j (1 - a), face_map j (1 - b)]
        have ha : (1 : Int) - (1 - a) = a := by omega
        have hb : (1 : Int) - (1 - b) = b := by omega
        simp [hj2, ha, hb, hface]
      rw [K3.act_face_iff] at hface'
      have heqR := hR j (1 - a) (1 - b) hface'
      have heqL := (flag_eq_iff (1 - a) (1 - b)).mp heqR
      have ha : (1 : Int) - (1 - a) = a := by omega
      have hb : (1 : Int) - (1 - b) = b := by omega
      rw [ha, hb] at heqL
      exact heqL

/-- **Theorem 3B (Rank 3 Left-Right Polygonality Equivalence)**:
    For every chiral 3-polytope (chiral polyhedron), the left Petrie path is a polygon
    if and only if the right Petrie path is a polygon. -/
theorem rank3_polygon_left_iff_right :
    K3.IsPetriePolygon K3.PiL K3.PiLinv ↔ K3.IsPetriePolygon K3.PiR K3.PiRinv := by
  have rank_equiv : ∀ j : Fin 3, j.val ≠ 2 →
      (K3.IsAcopticAt K3.PiL K3.PiLinv j ↔ K3.IsAcopticAt K3.PiR K3.PiRinv j) := by
    intro j hj2
    have hne2 : (⟨2, by omega⟩ : Fin 3) ≠ j := by intro h; have := congrArg Fin.val h; simp at this; omega
    have flag_eq_iff : ∀ a b : Int,
        iterZ K3.PiR K3.PiRinv a K3.base = iterZ K3.PiR K3.PiRinv b K3.base ↔
        iterZ K3.PiL K3.PiLinv (1 - a) K3.base = iterZ K3.PiL K3.PiLinv (1 - b) K3.base := by
      intro a b
      constructor
      · intro h
        have h1 := congrArg (K3.act (K3.σ ⟨0, by omega⟩)) h
        rw [K3.rank3_left_right_identity a, K3.rank3_left_right_identity b] at h1
        have h2 := congrArg (K3.r ⟨2, by omega⟩) h1
        rw [K3.r_invol, K3.r_invol] at h2
        exact h2
      · intro h
        have h1 := congrArg (K3.r ⟨2, by omega⟩) h
        rw [← K3.rank3_left_right_identity a, ← K3.rank3_left_right_identity b] at h1
        have h2 := congrArg (K3.act (K3.grp.inv (K3.σ ⟨0, by omega⟩))) h1
        rw [K3.act_inv_act, K3.act_inv_act] at h2
        exact h2
    constructor
    · intro hL a b hface
      rw [← K3.act_face_iff (K3.σ ⟨0, by omega⟩) j,
          K3.rank3_left_right_identity a, K3.rank3_left_right_identity b,
          K3.face_r_ne _ _ _ hne2, K3.face_r_ne _ _ _ hne2] at hface
      exact (flag_eq_iff a b).mpr (hL (1 - a) (1 - b) hface)
    · intro hR a b hface
      have hface' : K3.face j (iterZ K3.PiR K3.PiRinv (1 - a) K3.base) =
          K3.face j (iterZ K3.PiR K3.PiRinv (1 - b) K3.base) := by
        rw [← K3.act_face_iff (K3.σ ⟨0, by omega⟩) j,
            K3.rank3_left_right_identity (1 - a), K3.rank3_left_right_identity (1 - b),
            K3.face_r_ne _ _ _ hne2, K3.face_r_ne _ _ _ hne2]
        have ha : (1 : Int) - (1 - a) = a := by omega
        have hb : (1 : Int) - (1 - b) = b := by omega
        rw [ha, hb]
        exact hface
      have heq := (flag_eq_iff (1 - a) (1 - b)).mp (hR (1 - a) (1 - b) hface')
      have ha : (1 : Int) - (1 - a) = a := by omega
      have hb : (1 : Int) - (1 - b) = b := by omega
      rw [ha, hb] at heq
      exact heq
  unfold IsPetriePolygon
  rw [rank_equiv ⟨0, by omega⟩ (by decide), rank_equiv ⟨1, by omega⟩ (by decide)]

end Rank3

end ChiralPolytope

/-! ## Section 7: Concrete Chiral Toroidal Polyhedra {4, 4}_{b, c} (b > c > 0) -/

namespace Torus44

/-- Lattice L(b, c) = Z(b, c) + Z(-c, b) in Z^2. -/
def inLat (b c : Nat) (x y : Int) : Prop :=
  ∃ u v : Int, x = u * (b : Int) - v * (c : Int) ∧ y = u * (c : Int) + v * (b : Int)

theorem inLat_zero (b c : Nat) : inLat b c 0 0 :=
  ⟨0, 0, by omega, by omega⟩

theorem inLat_neg {b c : Nat} {x y : Int} (h : inLat b c x y) : inLat b c (-x) (-y) := by
  rcases h with ⟨u, v, hx, hy⟩
  refine ⟨-u, -v, ?_, ?_⟩
  · have : (-u) * (b : Int) - (-v) * (c : Int) = -(u * (b : Int) - v * (c : Int)) := by
      simp [Int.neg_mul]; omega
    rw [this, ← hx]
  · have : (-u) * (c : Int) + (-v) * (b : Int) = -(u * (c : Int) + v * (b : Int)) := by
      simp [Int.neg_mul]; omega
    rw [this, ← hy]

theorem inLat_add {b c : Nat} {x1 y1 x2 y2 : Int}
    (h1 : inLat b c x1 y1) (h2 : inLat b c x2 y2) : inLat b c (x1 + x2) (y1 + y2) := by
  rcases h1 with ⟨u1, v1, hx1, hy1⟩
  rcases h2 with ⟨u2, v2, hx2, hy2⟩
  refine ⟨u1 + u2, v1 + v2, ?_, ?_⟩
  · rw [hx1, hx2, Int.add_mul, Int.add_mul]; omega
  · rw [hy1, hy2, Int.add_mul, Int.add_mul]; omega

theorem inLat_rot90 {b c : Nat} {x y : Int} (h : inLat b c x y) : inLat b c (-y) x := by
  rcases h with ⟨u, v, hx, hy⟩
  refine ⟨-v, u, ?_, ?_⟩
  · rw [hy]; simp [Int.neg_mul]; omega
  · rw [hx]; simp [Int.neg_mul]; omega

/-- Rotation by k * 90 degrees on Z^2 (k : Fin 4). -/
def rot (k : Fin 4) (p : Int × Int) : Int × Int :=
  match k.val with
  | 0 => (p.1, p.2)
  | 1 => (-p.2, p.1)
  | 2 => (-p.1, -p.2)
  | _ => (p.2, -p.1)

def dirVec (d : Fin 4) : Int × Int :=
  match d.val with
  | 0 => (1, 0)
  | 1 => (0, 1)
  | 2 => (-1, 0)
  | _ => (0, -1)

theorem inLat_rot (b c : Nat) (k : Fin 4) {x y : Int} (h : inLat b c x y) :
    inLat b c (rot k (x, y)).1 (rot k (x, y)).2 := by
  match k with
  | ⟨0, _⟩ => exact h
  | ⟨1, _⟩ => exact inLat_rot90 h
  | ⟨2, _⟩ => exact inLat_neg h
  | ⟨3, _⟩ =>
      have h1 := inLat_rot90 (inLat_rot90 (inLat_rot90 h))
      simpa [rot] using h1

theorem rot_add (k : Fin 4) (p q : Int × Int) :
    rot k (p.1 + q.1, p.2 + q.2) = ((rot k p).1 + (rot k q).1, (rot k p).2 + (rot k q).2) := by
  match k with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => simp [rot]; omega
  | ⟨2, _⟩ => simp [rot]; omega
  | ⟨3, _⟩ => simp [rot]; omega

theorem rot_comp (k1 k2 : Fin 4) (p : Int × Int) :
    rot k1 (rot k2 p) = rot ⟨(k1.val + k2.val) % 4, Nat.mod_lt _ (by omega)⟩ p := by
  rcases p with ⟨x, y⟩
  match k1, k2 with
  | ⟨0, _⟩, ⟨0, _⟩ => simp [rot]
  | ⟨0, _⟩, ⟨1, _⟩ => simp [rot]
  | ⟨0, _⟩, ⟨2, _⟩ => simp [rot]
  | ⟨0, _⟩, ⟨3, _⟩ => simp [rot]
  | ⟨1, _⟩, ⟨0, _⟩ => simp [rot]
  | ⟨1, _⟩, ⟨1, _⟩ => simp [rot]
  | ⟨1, _⟩, ⟨2, _⟩ => simp [rot]
  | ⟨1, _⟩, ⟨3, _⟩ => simp [rot]
  | ⟨2, _⟩, ⟨0, _⟩ => simp [rot]
  | ⟨2, _⟩, ⟨1, _⟩ => simp [rot]
  | ⟨2, _⟩, ⟨2, _⟩ => simp [rot]
  | ⟨2, _⟩, ⟨3, _⟩ => simp [rot]
  | ⟨3, _⟩, ⟨0, _⟩ => simp [rot]
  | ⟨3, _⟩, ⟨1, _⟩ => simp [rot]
  | ⟨3, _⟩, ⟨2, _⟩ => simp [rot]
  | ⟨3, _⟩, ⟨3, _⟩ => simp [rot]

theorem rot_dirVec (k d : Fin 4) :
    rot k (dirVec d) = dirVec ⟨(k.val + d.val) % 4, Nat.mod_lt _ (by omega)⟩ := by
  match k, d with
  | ⟨0, _⟩, ⟨0, _⟩ => simp [rot, dirVec]
  | ⟨0, _⟩, ⟨1, _⟩ => simp [rot, dirVec]
  | ⟨0, _⟩, ⟨2, _⟩ => simp [rot, dirVec]
  | ⟨0, _⟩, ⟨3, _⟩ => simp [rot, dirVec]
  | ⟨1, _⟩, ⟨0, _⟩ => simp [rot, dirVec]
  | ⟨1, _⟩, ⟨1, _⟩ => simp [rot, dirVec]
  | ⟨1, _⟩, ⟨2, _⟩ => simp [rot, dirVec]
  | ⟨1, _⟩, ⟨3, _⟩ => simp [rot, dirVec]
  | ⟨2, _⟩, ⟨0, _⟩ => simp [rot, dirVec]
  | ⟨2, _⟩, ⟨1, _⟩ => simp [rot, dirVec]
  | ⟨2, _⟩, ⟨2, _⟩ => simp [rot, dirVec]
  | ⟨2, _⟩, ⟨3, _⟩ => simp [rot, dirVec]
  | ⟨3, _⟩, ⟨0, _⟩ => simp [rot, dirVec]
  | ⟨3, _⟩, ⟨1, _⟩ => simp [rot, dirVec]
  | ⟨3, _⟩, ⟨2, _⟩ => simp [rot, dirVec]
  | ⟨3, _⟩, ⟨3, _⟩ => simp [rot, dirVec]

/-- Lattice equivalence relation on Z^2. -/
def latSetoid (b c : Nat) : Setoid (Int × Int) where
  r p q := inLat b c (p.1 - q.1) (p.2 - q.2)
  iseqv := {
    refl := fun p => by
      have : p.1 - p.1 = 0 := by omega
      have : p.2 - p.2 = 0 := by omega
      simpa [this] using inLat_zero b c
    symm := fun {p q} h => by
      have h1 := inLat_neg h
      have hx : -(p.1 - q.1) = q.1 - p.1 := by omega
      have hy : -(p.2 - q.2) = q.2 - p.2 := by omega
      rwa [hx, hy] at h1
    trans := fun {p q r} h1 h2 => by
      have h := inLat_add h1 h2
      have hx : (p.1 - q.1) + (q.1 - r.1) = p.1 - r.1 := by omega
      have hy : (p.2 - q.2) + (q.2 - r.2) = p.2 - r.2 := by omega
      rwa [hx, hy] at h
  }

/-- Vertex group V_{b,c} = Z^2 / L(b, c). -/
abbrev Vert (b c : Nat) := Quotient (latSetoid b c)

def mkV (b c : Nat) (p : Int × Int) : Vert b c := Quotient.mk (latSetoid b c) p

theorem mkV_eq_iff (b c : Nat) (p q : Int × Int) :
    mkV b c p = mkV b c q ↔ inLat b c (p.1 - q.1) (p.2 - q.2) :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound (s := latSetoid b c) h⟩

def addV (b c : Nat) : Vert b c → Vert b c → Vert b c :=
  Quotient.lift₂ (fun p q => mkV b c (p.1 + q.1, p.2 + q.2)) (by
    intro p1 q1 p2 q2 hp hq
    apply Quotient.sound
    change inLat b c ((p1.1 + q1.1) - (p2.1 + q2.1)) ((p1.2 + q1.2) - (p2.2 + q2.2))
    have h := inLat_add hp hq
    have hx : (p1.1 - p2.1) + (q1.1 - q2.1) = (p1.1 + q1.1) - (p2.1 + q2.1) := by omega
    have hy : (p1.2 - p2.2) + (q1.2 - q2.2) = (p1.2 + q1.2) - (p2.2 + q2.2) := by omega
    rwa [hx, hy] at h)

def negV (b c : Nat) : Vert b c → Vert b c :=
  Quotient.lift (fun p => mkV b c (-p.1, -p.2)) (by
    intro p1 p2 hp
    apply Quotient.sound
    change inLat b c (-p1.1 - -p2.1) (-p1.2 - -p2.2)
    have h := inLat_neg hp
    have hx : -(p1.1 - p2.1) = -p1.1 - -p2.1 := by omega
    have hy : -(p1.2 - p2.2) = -p1.2 - -p2.2 := by omega
    rwa [hx, hy] at h)

def rotV (b c : Nat) (k : Fin 4) : Vert b c → Vert b c :=
  Quotient.lift (fun p => mkV b c (rot k p)) (by
    intro p1 p2 hp
    apply Quotient.sound
    change inLat b c ((rot k p1).1 - (rot k p2).1) ((rot k p1).2 - (rot k p2).2)
    have h := inLat_rot b c k hp
    match k with
    | ⟨0, _⟩ => exact h
    | ⟨1, _⟩ =>
        have hx : -(p1.2 - p2.2) = -p1.2 - -p2.2 := by omega
        simpa [rot, hx] using h
    | ⟨2, _⟩ =>
        have hx : -(p1.1 - p2.1) = -p1.1 - -p2.1 := by omega
        have hy : -(p1.2 - p2.2) = -p1.2 - -p2.2 := by omega
        simpa [rot, hx, hy] using h
    | ⟨3, _⟩ =>
        have hy : -(p1.1 - p2.1) = -p1.1 - -p2.1 := by omega
        simpa [rot, hy] using h)

theorem addV_mk (b c : Nat) (p q : Int × Int) :
    addV b c (mkV b c p) (mkV b c q) = mkV b c (p.1 + q.1, p.2 + q.2) := rfl

theorem rotV_mk (b c : Nat) (k : Fin 4) (p : Int × Int) :
    rotV b c k (mkV b c p) = mkV b c (rot k p) := rfl

theorem addV_assoc (b c : Nat) (u v w : Vert b c) :
    addV b c (addV b c u v) w = addV b c u (addV b c v w) := by
  refine Quotient.inductionOn₃ u v w ?_
  intro p q r
  change mkV b c ((p.1 + q.1) + r.1, (p.2 + q.2) + r.2) =
    mkV b c (p.1 + (q.1 + r.1), p.2 + (q.2 + r.2))
  congr 1; apply Prod.ext <;> omega

theorem addV_zero_left (b c : Nat) (u : Vert b c) :
    addV b c (mkV b c (0, 0)) u = u := by
  refine Quotient.inductionOn u ?_
  intro p
  change mkV b c (0 + p.1, 0 + p.2) = mkV b c p
  congr 1; apply Prod.ext <;> omega

theorem addV_zero_right (b c : Nat) (u : Vert b c) :
    addV b c u (mkV b c (0, 0)) = u := by
  refine Quotient.inductionOn u ?_
  intro p
  change mkV b c (p.1 + 0, p.2 + 0) = mkV b c p
  congr 1; apply Prod.ext <;> omega

theorem addV_neg_left (b c : Nat) (u : Vert b c) :
    addV b c (negV b c u) u = mkV b c (0, 0) := by
  refine Quotient.inductionOn u ?_
  intro p
  change mkV b c (-p.1 + p.1, -p.2 + p.2) = mkV b c (0, 0)
  have h1 : -p.1 + p.1 = 0 := by omega
  have h2 : -p.2 + p.2 = 0 := by omega
  rw [h1, h2]

theorem addV_neg_right (b c : Nat) (u : Vert b c) :
    addV b c u (negV b c u) = mkV b c (0, 0) := by
  refine Quotient.inductionOn u ?_
  intro p
  change mkV b c (p.1 + -p.1, p.2 + -p.2) = mkV b c (0, 0)
  have h1 : p.1 + -p.1 = 0 := by omega
  have h2 : p.2 + -p.2 = 0 := by omega
  rw [h1, h2]

theorem rotV_zero (b c : Nat) (u : Vert b c) : rotV b c ⟨0, by omega⟩ u = u := by
  refine Quotient.inductionOn u ?_
  intro p; rfl

theorem rotV_add (b c : Nat) (k : Fin 4) (u v : Vert b c) :
    rotV b c k (addV b c u v) = addV b c (rotV b c k u) (rotV b c k v) := by
  refine Quotient.inductionOn₂ u v ?_
  intro p q
  change mkV b c (rot k (p.1 + q.1, p.2 + q.2)) =
    mkV b c ((rot k p).1 + (rot k q).1, (rot k p).2 + (rot k q).2)
  rw [rot_add]

theorem rotV_comp (b c : Nat) (k1 k2 : Fin 4) (u : Vert b c) :
    rotV b c k1 (rotV b c k2 u) =
      rotV b c ⟨(k1.val + k2.val) % 4, Nat.mod_lt _ (by omega)⟩ u := by
  refine Quotient.inductionOn u ?_
  intro p
  change mkV b c (rot k1 (rot k2 p)) =
    mkV b c (rot ⟨(k1.val + k2.val) % 4, Nat.mod_lt _ (by omega)⟩ p)
  rw [rot_comp]

theorem rotV_zero_v (b c : Nat) (k : Fin 4) : rotV b c k (mkV b c (0, 0)) = mkV b c (0, 0) := by
  rw [rotV_mk]
  match k with
  | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl

/-- Rotation group Γ^+({4,4}_{b,c}) = V_{b,c} ⋊ C_4. -/
abbrev TGrp (b c : Nat) := Vert b c × Fin 4

def tgrp (b c : Nat) : Grp (TGrp b c) where
  one := (mkV b c (0, 0), ⟨0, by omega⟩)
  mul g h := (addV b c g.1 (rotV b c g.2 h.1),
              ⟨(g.2.val + h.2.val) % 4, Nat.mod_lt _ (by omega)⟩)
  inv g := (rotV b c ⟨(4 - g.2.val) % 4, Nat.mod_lt _ (by omega)⟩ (negV b c g.1),
            ⟨(4 - g.2.val) % 4, Nat.mod_lt _ (by omega)⟩)
  mul_assoc g h k := by
    apply Prod.ext
    · simp only [rotV_add, rotV_comp, addV_assoc]
    · apply Fin.ext; change ((g.2.val + h.2.val) % 4 + k.2.val) % 4 = (g.2.val + (h.2.val + k.2.val) % 4) % 4; omega
  one_mul g := by
    apply Prod.ext
    · change addV b c (mkV b c (0, 0)) (rotV b c ⟨0, by omega⟩ g.1) = g.1
      rw [rotV_zero, addV_zero_left]
    · apply Fin.ext; change (0 + g.2.val) % 4 = g.2.val; omega
  mul_one g := by
    apply Prod.ext
    · simp [rotV_zero_v, addV_zero_right]
    · apply Fin.ext; change (g.2.val + 0) % 4 = g.2.val; omega
  mul_left_inv g := by
    apply Prod.ext
    · simp only [← rotV_add, addV_neg_left, rotV_zero_v]
    · apply Fin.ext; change ((4 - g.2.val) % 4 + g.2.val) % 4 = 0; omega
  mul_right_inv g := by
    apply Prod.ext
    · simp only [rotV_comp]
      have h0 : (⟨(g.2.val + (4 - g.2.val) % 4) % 4, Nat.mod_lt _ (by omega)⟩ : Fin 4) =
          ⟨0, by omega⟩ := by apply Fin.ext; change (g.2.val + (4 - g.2.val) % 4) % 4 = 0; omega
      rw [h0, rotV_zero, addV_neg_right]
    · apply Fin.ext; change (g.2.val + (4 - g.2.val) % 4) % 4 = 0; omega

/-- Flags of {4,4}_{b,c}: (vertex, edge direction, face side). -/
abbrev TFlag (b c : Nat) := Vert b c × Fin 4 × Bool

def tStep (b c : Nat) (d : Fin 4) (v : Vert b c) : Vert b c :=
  addV b c v (mkV b c (dirVec d))

def tr0 (b c : Nat) (f : TFlag b c) : TFlag b c :=
  (tStep b c f.2.1 f.1, ⟨(f.2.1.val + 2) % 4, Nat.mod_lt _ (by omega)⟩, !f.2.2)

def tr1 (b c : Nat) (f : TFlag b c) : TFlag b c :=
  (f.1, ⟨(f.2.1.val + if f.2.2 then 1 else 3) % 4, Nat.mod_lt _ (by omega)⟩, !f.2.2)

def tr2 (b c : Nat) (f : TFlag b c) : TFlag b c :=
  (f.1, f.2.1, !f.2.2)

def tr (b c : Nat) (i : Fin 3) : TFlag b c → TFlag b c :=
  match i.val with
  | 0 => tr0 b c
  | 1 => tr1 b c
  | _ => tr2 b c

/-- 0-face = vertex, 1-face = unordered pair of endpoints (represented by midpoint in Z^2/2L or
    canonicalized via 2*v + dirVec d in V_{2b,2c}), 2-face = center 2*v + dirVec d + dirVec (d±1).
    Even simpler: represent 1-face as `v + v'` in `Vert (2*b) (2*c)`?
    Actually, 1-face of (v, d, s) is the unordered pair `{v, tStep d v}`, and
    2-face of (v, d, s) is the bottom-left corner of the square:
      let d1 = dirVec d, d2 = dirVec (d + (if s then 1 else 3));
      bottom-left corner = v + (if d1.1 < 0 ∨ d2.1 < 0 then (-1,0) else (0,0))
                             + (if d1.2 < 0 ∨ d2.2 < 0 then (0,-1) else (0,0))!
    Wait: for 1-face, canonicalize the horizontal/vertical edge by its left/bottom endpoint:
      if d = 0: (v, true)   [horizontal edge from v to v+(1,0)]
      if d = 2: (v + (-1,0), true)
      if d = 1: (v, false)  [vertical edge from v to v+(0,1)]
      if d = 3: (v + (0,-1), false)
    CHECK THAT! That's 100% EXACT (bijective with geometric edges of the square grid mod L)! -/
def edgeFace (b c : Nat) (f : TFlag b c) : Vert b c × Bool :=
  match f.2.1.val with
  | 0 => (f.1, true)
  | 1 => (f.1, false)
  | 2 => (addV b c f.1 (mkV b c (-1, 0)), true)
  | _ => (addV b c f.1 (mkV b c (0, -1)), false)

/-- Canonical bottom-left corner of the square face of flag (v, d, s). -/
def sqShift (d : Fin 4) (s : Bool) : Int × Int :=
  match d.val, s with
  | 0, true  => (0, 0)   -- edge (1,0), face above: [0,1]x[0,1]
  | 0, false => (0, -1)  -- edge (1,0), face below: [0,1]x[-1,0]
  | 1, true  => (-1, 0)  -- edge (0,1), face left:  [-1,0]x[0,1]
  | 1, false => (0, 0)   -- edge (0,1), face right: [0,1]x[0,1]
  | 2, true  => (-1, -1) -- edge (-1,0), face below: [-1,0]x[-1,0]
  | 2, false => (-1, 0)  -- edge (-1,0), face above: [-1,0]x[0,1]
  | _, true  => (0, -1)  -- edge (0,-1), face right: [0,1]x[-1,0]
  | _, false => (-1, -1) -- edge (0,-1), face left:  [-1,0]x[-1,0]

def squareFace (b c : Nat) (f : TFlag b c) : Vert b c :=
  addV b c f.1 (mkV b c (sqShift f.2.1 f.2.2))

def TFace (b c : Nat) (j : Fin 3) : Type :=
  match j.val with
  | 0 => Vert b c
  | 1 => Vert b c × Bool
  | _ => Vert b c

def tface (b c : Nat) (j : Fin 3) (f : TFlag b c) : TFace b c j :=
  match j with
  | ⟨0, _⟩ => f.1
  | ⟨1, _⟩ => edgeFace b c f
  | ⟨2, _⟩ => squareFace b c f

def tact (b c : Nat) (g : TGrp b c) (f : TFlag b c) : TFlag b c :=
  (addV b c g.1 (rotV b c g.2 f.1),
   ⟨(g.2.val + f.2.1.val) % 4, Nat.mod_lt _ (by omega)⟩,
   f.2.2)

/-- Generators of Γ^+({4,4}_{b,c}):
    σ_1 = σ 0: (v, d, s) -> (r1 (r0 base)) = ((1,0), 3, true), so g = ((1,0), 3)!
    Wait: check r1 (r0 ((0,0), 0, true)):
      r0 ((0,0), 0, true) = ((1,0), 2, false)
      r1 ((1,0), 2, false) = ((1,0), (2+3)%4=1, true)!!
    So σ_1 = ((1,0), 1) (90 deg CCW rotation around center (1/2, 1/2): (0,0) -> (1,0), dir 0 -> dir 1)!
    Check r2 (r1 ((0,0), 0, true)):
      r1 ((0,0), 0, true) = ((0,0), 1, false)
      r2 ((0,0), 1, false) = ((0,0), 1, true)!!
    So σ_2 = ((0,0), 1) (90 deg CCW rotation around vertex (0,0))! -/
def tσ (b c : Nat) (i : Fin 2) : TGrp b c :=
  match i.val with
  | 0 => (mkV b c (1, 0), ⟨1, by omega⟩)
  | _ => (mkV b c (0, 0), ⟨1, by omega⟩)

theorem tr_invol (b c : Nat) (i : Fin 3) (f : TFlag b c) : tr b c i (tr b c i f) = f := by
  rcases f with ⟨v, d, s⟩
  match i with
  | ⟨0, _⟩ =>
      simp only [tr, tr0, tStep, Bool.not_not]
      apply Prod.ext
      · rw [addV_assoc, addV_mk]
        have h : (dirVec d).1 + (dirVec ⟨(d.val + 2) % 4, Nat.mod_lt _ (by omega)⟩).1 = 0 ∧
                 (dirVec d).2 + (dirVec ⟨(d.val + 2) % 4, Nat.mod_lt _ (by omega)⟩).2 = 0 := by
          match d with
          | ⟨0, _⟩ => simp [dirVec]
          | ⟨1, _⟩ => simp [dirVec]
          | ⟨2, _⟩ => simp [dirVec]
          | ⟨3, _⟩ => simp [dirVec]
        rw [h.1, h.2, addV_zero_right]
      · apply Prod.ext
        · apply Fin.ext; simp; omega
        · rfl
  | ⟨1, _⟩ =>
      simp only [tr, tr1, Bool.not_not]
      apply Prod.ext; rfl
      apply Prod.ext
      · apply Fin.ext; cases s <;> simp <;> omega
      · rfl
  | ⟨2, _⟩ =>
      simp only [tr, tr2, Bool.not_not]

theorem tr_comm (b c : Nat) (i j : Fin 3) (f : TFlag b c) (h : i.val + 2 ≤ j.val) :
    tr b c i (tr b c j f) = tr b c j (tr b c i f) := by
  match i, j with
  | ⟨0, _⟩, ⟨2, _⟩ =>
      rcases f with ⟨v, d, s⟩
      simp [tr, tr0, tr2]
  | ⟨0, _⟩, ⟨0, _⟩ => simp at h
  | ⟨0, _⟩, ⟨1, _⟩ => simp at h
  | ⟨1, _⟩, ⟨0, _⟩ => simp at h
  | ⟨1, _⟩, ⟨1, _⟩ => simp at h
  | ⟨1, _⟩, ⟨2, _⟩ => simp at h
  | ⟨2, _⟩, ⟨0, _⟩ => simp at h
  | ⟨2, _⟩, ⟨1, _⟩ => simp at h
  | ⟨2, _⟩, ⟨2, _⟩ => simp at h

theorem tface_r_ne (b c : Nat) (i j : Fin 3) (f : TFlag b c) (hne : i ≠ j) :
    tface b c j (tr b c i f) = tface b c j f := by
  rcases f with ⟨v, d, s⟩
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ => exact False.elim (hne rfl)
  | ⟨1, _⟩, ⟨1, _⟩ => exact False.elim (hne rfl)
  | ⟨2, _⟩, ⟨2, _⟩ => exact False.elim (hne rfl)
  | ⟨1, _⟩, ⟨0, _⟩ => rfl
  | ⟨2, _⟩, ⟨0, _⟩ => rfl
  | ⟨0, _⟩, ⟨1, _⟩ =>
      simp only [tface, tr, tr0, edgeFace, tStep]
      match d with
      | ⟨0, _⟩ => simp [dirVec, addV_assoc, addV_mk, addV_zero_right]; rfl
      | ⟨1, _⟩ => simp [dirVec, addV_assoc, addV_mk, addV_zero_right]; rfl
      | ⟨2, _⟩ => simp [dirVec]; rfl
      | ⟨3, _⟩ => simp [dirVec]; rfl
  | ⟨2, _⟩, ⟨1, _⟩ => rfl
  | ⟨0, _⟩, ⟨2, _⟩ =>
      simp only [tface, tr, tr0, squareFace, tStep]
      rw [addV_assoc, addV_mk]
      match d, s with
      | ⟨0, _⟩, true  => simp [dirVec, sqShift]; rfl | ⟨0, _⟩, false => simp [dirVec, sqShift]; rfl
      | ⟨1, _⟩, true  => simp [dirVec, sqShift]; rfl | ⟨1, _⟩, false => simp [dirVec, sqShift]; rfl
      | ⟨2, _⟩, true  => simp [dirVec, sqShift]; rfl | ⟨2, _⟩, false => simp [dirVec, sqShift]; rfl
      | ⟨3, _⟩, true  => simp [dirVec, sqShift]; rfl | ⟨3, _⟩, false => simp [dirVec, sqShift]; rfl
  | ⟨1, _⟩, ⟨2, _⟩ =>
      simp only [tface, tr, tr1, squareFace]
      match d, s with
      | ⟨0, _⟩, true  => simp [sqShift]; rfl | ⟨0, _⟩, false => simp [sqShift]; rfl
      | ⟨1, _⟩, true  => simp [sqShift]; rfl | ⟨1, _⟩, false => simp [sqShift]; rfl
      | ⟨2, _⟩, true  => simp [sqShift]; rfl | ⟨2, _⟩, false => simp [sqShift]; rfl
      | ⟨3, _⟩, true  => simp [sqShift]; rfl | ⟨3, _⟩, false => simp [sqShift]; rfl

theorem tact_face_eq (b c : Nat) (g : TGrp b c) (j : Fin 3) (x y : TFlag b c)
    (h : tface b c j x = tface b c j y) :
    tface b c j (tact b c g x) = tface b c j (tact b c g y) := by
  rcases g with ⟨gv, gk⟩
  rcases x with ⟨vx, dx, sx⟩
  rcases y with ⟨vy, dy, sy⟩
  match j with
  | ⟨0, _⟩ =>
      simp only [tface, tact] at h ⊢
      rw [h]
  | ⟨1, _⟩ =>
      simp only [tface, tact, edgeFace] at h ⊢
      -- Express edgeFace (tact g f) purely in terms of edgeFace f and g!
      have hedge : ∀ (v : Vert b c) (d : Fin 4),
          edgeFace b c (addV b c gv (rotV b c gk v), ⟨(gk.val + d.val) % 4, Nat.mod_lt _ (by omega)⟩, true) =
          let ef := edgeFace b c (v, d, true)
          let baseE := addV b c gv (rotV b c gk ef.1)
          match gk.val, ef.2 with
          | 0, b0 => (baseE, b0)
          | 1, true  => (baseE, false)
          | 1, false => (addV b c baseE (mkV b c (-1, 0)), true)
          | 2, true  => (addV b c baseE (mkV b c (-1, 0)), true)
          | 2, false => (addV b c baseE (mkV b c (0, -1)), false)
          | _, true  => (addV b c baseE (mkV b c (0, -1)), false)
          | _, false => (baseE, true) := by
        intro v d
        match gk, d with
        | ⟨0, _⟩, ⟨0, _⟩ => simp [edgeFace]
        | ⟨0, _⟩, ⟨1, _⟩ => simp [edgeFace]
        | ⟨0, _⟩, ⟨2, _⟩ => simp [edgeFace, rotV_add, rotV_mk, rot, addV_assoc]
        | ⟨0, _⟩, ⟨3, _⟩ => simp [edgeFace, rotV_add, rotV_mk, rot, addV_assoc]
        | ⟨1, _⟩, ⟨0, _⟩ => simp [edgeFace]
        | ⟨1, _⟩, ⟨1, _⟩ => simp [edgeFace]
        | ⟨1, _⟩, ⟨2, _⟩ => simp [edgeFace, rotV_add, rotV_mk, rot, addV_assoc]
        | ⟨1, _⟩, ⟨3, _⟩ => simp [edgeFace, rotV_add, rotV_mk, rot, addV_assoc, addV_mk, addV_zero_right]
        | ⟨2, _⟩, ⟨0, _⟩ => simp [edgeFace]
        | ⟨2, _⟩, ⟨1, _⟩ => simp [edgeFace]
        | ⟨2, _⟩, ⟨2, _⟩ => simp [edgeFace, rotV_add, rotV_mk, rot, addV_assoc, addV_mk, addV_zero_right]
        | ⟨2, _⟩, ⟨3, _⟩ => simp [edgeFace, rotV_add, rotV_mk, rot, addV_assoc, addV_mk, addV_zero_right]
        | ⟨3, _⟩, ⟨0, _⟩ => simp [edgeFace]
        | ⟨3, _⟩, ⟨1, _⟩ => simp [edgeFace]
        | ⟨3, _⟩, ⟨2, _⟩ => simp [edgeFace, rotV_add, rotV_mk, rot, addV_assoc, addV_mk, addV_zero_right]
        | ⟨3, _⟩, ⟨3, _⟩ => simp [edgeFace, rotV_add, rotV_mk, rot, addV_assoc]
      have hx := hedge vx dx
      have hy := hedge vy dy
      change edgeFace b c (addV b c gv (rotV b c gk vx), ⟨(gk.val + dx.val) % 4, Nat.mod_lt _ (by omega)⟩, true) =
        edgeFace b c (addV b c gv (rotV b c gk vy), ⟨(gk.val + dy.val) % 4, Nat.mod_lt _ (by omega)⟩, true)
      rw [hx, hy]
      have h' : edgeFace b c (vx, dx, true) = edgeFace b c (vy, dy, true) := h
      rw [h']
  | ⟨2, _⟩ =>
      simp only [tface, tact, squareFace] at h ⊢
      have hsq : ∀ (v : Vert b c) (d : Fin 4) (s : Bool),
          squareFace b c (addV b c gv (rotV b c gk v), ⟨(gk.val + d.val) % 4, Nat.mod_lt _ (by omega)⟩, s) =
          addV b c (addV b c gv (rotV b c gk (squareFace b c (v, d, s))))
            (mkV b c (match gk.val with | 0 => (0, 0) | 1 => (-1, 0) | 2 => (-1, -1) | _ => (0, -1))) := by
        intro v d s
        simp only [squareFace, rotV_add, rotV_mk, addV_assoc, addV_mk]
        congr 1; congr 1
        match gk, d, s with
        | ⟨0, _⟩, ⟨0, _⟩, true  => simp [sqShift, rot] | ⟨0, _⟩, ⟨0, _⟩, false => simp [sqShift, rot]
        | ⟨0, _⟩, ⟨1, _⟩, true  => simp [sqShift, rot] | ⟨0, _⟩, ⟨1, _⟩, false => simp [sqShift, rot]
        | ⟨0, _⟩, ⟨2, _⟩, true  => simp [sqShift, rot] | ⟨0, _⟩, ⟨2, _⟩, false => simp [sqShift, rot]
        | ⟨0, _⟩, ⟨3, _⟩, true  => simp [sqShift, rot] | ⟨0, _⟩, ⟨3, _⟩, false => simp [sqShift, rot]
        | ⟨1, _⟩, ⟨0, _⟩, true  => simp [sqShift, rot] | ⟨1, _⟩, ⟨0, _⟩, false => simp [sqShift, rot]
        | ⟨1, _⟩, ⟨1, _⟩, true  => simp [sqShift, rot] | ⟨1, _⟩, ⟨1, _⟩, false => simp [sqShift, rot]
        | ⟨1, _⟩, ⟨2, _⟩, true  => simp [sqShift, rot] | ⟨1, _⟩, ⟨2, _⟩, false => simp [sqShift, rot]
        | ⟨1, _⟩, ⟨3, _⟩, true  => simp [sqShift, rot] | ⟨1, _⟩, ⟨3, _⟩, false => simp [sqShift, rot]
        | ⟨2, _⟩, ⟨0, _⟩, true  => simp [sqShift, rot] | ⟨2, _⟩, ⟨0, _⟩, false => simp [sqShift, rot]
        | ⟨2, _⟩, ⟨1, _⟩, true  => simp [sqShift, rot] | ⟨2, _⟩, ⟨1, _⟩, false => simp [sqShift, rot]
        | ⟨2, _⟩, ⟨2, _⟩, true  => simp [sqShift, rot] | ⟨2, _⟩, ⟨2, _⟩, false => simp [sqShift, rot]
        | ⟨2, _⟩, ⟨3, _⟩, true  => simp [sqShift, rot] | ⟨2, _⟩, ⟨3, _⟩, false => simp [sqShift, rot]
        | ⟨3, _⟩, ⟨0, _⟩, true  => simp [sqShift, rot] | ⟨3, _⟩, ⟨0, _⟩, false => simp [sqShift, rot]
        | ⟨3, _⟩, ⟨1, _⟩, true  => simp [sqShift, rot] | ⟨3, _⟩, ⟨1, _⟩, false => simp [sqShift, rot]
        | ⟨3, _⟩, ⟨2, _⟩, true  => simp [sqShift, rot] | ⟨3, _⟩, ⟨2, _⟩, false => simp [sqShift, rot]
        | ⟨3, _⟩, ⟨3, _⟩, true  => simp [sqShift, rot] | ⟨3, _⟩, ⟨3, _⟩, false => simp [sqShift, rot]
      change squareFace b c (addV b c gv (rotV b c gk vx), ⟨(gk.val + dx.val) % 4, _⟩, sx) =
        squareFace b c (addV b c gv (rotV b c gk vy), ⟨(gk.val + dy.val) % 4, _⟩, sy)
      rw [hsq vx dx sx, hsq vy dy sy]
      have h' : squareFace b c (vx, dx, sx) = squareFace b c (vy, dy, sy) := h
      rw [h']

/-- The concrete chiral toroidal polyhedron {4, 4}_{b, c} as a `ChiralPolytope 3`. -/
def torus44 (b c : Nat) : ChiralPolytope 3 where
  hd := Nat.le_refl 3
  Flag := TFlag b c
  base := (mkV b c (0, 0), ⟨0, by omega⟩, true)
  Face := TFace b c
  face := tface b c
  r := tr b c
  r_invol := tr_invol b c
  r_comm := tr_comm b c
  face_r_ne := tface_r_ne b c
  G := TGrp b c
  grp := tgrp b c
  act := tact b c
  act_one f := by
    rcases f with ⟨v, d, s⟩
    simp only [tact, tgrp, rotV_zero, addV_zero_left]
    apply Prod.ext; rfl
    apply Prod.ext
    · apply Fin.ext; change (0 + d.val) % 4 = d.val; omega
    · rfl
  act_mul g h f := by
    rcases g with ⟨gv, gk⟩; rcases h with ⟨hv, hk⟩; rcases f with ⟨v, d, s⟩
    simp only [tact, tgrp, rotV_add, rotV_comp, addV_assoc]
    apply Prod.ext; rfl
    apply Prod.ext
    · apply Fin.ext; change ((gk.val + hk.val) % 4 + d.val) % 4 = (gk.val + (hk.val + d.val) % 4) % 4; omega
    · rfl
  act_r g i f := by
    rcases g with ⟨gv, gk⟩; rcases f with ⟨v, d, s⟩
    match i with
    | ⟨0, _⟩ =>
        simp only [tact, tr, tr0, tStep, rotV_add, rotV_mk, rot_dirVec, addV_assoc]
        apply Prod.ext; rfl
        apply Prod.ext
        · apply Fin.ext; change (gk.val + (d.val + 2) % 4) % 4 = ((gk.val + d.val) % 4 + 2) % 4; omega
        · rfl
    | ⟨1, _⟩ =>
        simp only [tact, tr, tr1]
        apply Prod.ext; rfl
        apply Prod.ext
        · apply Fin.ext
          cases s
          · change (gk.val + (d.val + 3) % 4) % 4 = ((gk.val + d.val) % 4 + 3) % 4; omega
          · change (gk.val + (d.val + 1) % 4) % 4 = ((gk.val + d.val) % 4 + 1) % 4; omega
        · rfl
    | ⟨2, _⟩ =>
        simp [tact, tr, tr2]
  act_face_eq := tact_face_eq b c
  act_free_base g h := by
    rcases g with ⟨gv, gk⟩
    simp only [tact] at h
    have hv := congrArg Prod.fst h
    have hd := congrArg (fun x => x.2.1) h
    rw [rotV_zero_v, addV_zero_right] at hv
    apply Prod.ext
    · exact hv
    · apply Fin.ext
      have hdv := congrArg Fin.val hd
      change (gk.val + 0) % 4 = 0 at hdv
      change gk.val = 0; omega
  parity f := f.2.2
  parity_r i f := by
    match i with
    | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
  parity_act g f := rfl
  σ := tσ b c
  act_σ i := by
    match i with
    | ⟨0, _⟩ =>
        simp [tact, tσ, tr, tr0, tr1, tStep, dirVec, rotV_mk, rot, addV_zero_left, addV_zero_right]
    | ⟨1, _⟩ =>
        simp [tact, tσ, tr, tr1, tr2, rotV_mk, rot, addV_zero_left]

/-! ### Proof of Strict Chirality (Irreflexibility) of {4, 4}_{b, c} for b > c > 0 -/

/-- No reflection automorphism exists on Γ^+({4,4}_{b,c}) when 0 < c < b:
    any homomorphism τ : G → G inverting σ_1 and σ_2 would force (c, b) ∈ L(b, c),
    hence (b^2 + c^2) ∣ 2bc, contradicting 0 < 2bc < b^2 + c^2. -/
theorem torus44_strictly_chiral (b c : Nat) (hc : 0 < c) (hcb : c < b) :
    ¬ ∃ τ : TGrp b c → TGrp b c,
        (∀ x y, τ ((tgrp b c).mul x y) = (tgrp b c).mul (τ x) (τ y)) ∧
        τ (tσ b c ⟨0, by omega⟩) = (tgrp b c).inv (tσ b c ⟨0, by omega⟩) ∧
        τ (tσ b c ⟨1, by omega⟩) = (tgrp b c).inv (tσ b c ⟨1, by omega⟩) := by
  rintro ⟨τ, hhom, hτ0, hτ1⟩
  let g := tgrp b c
  have hτ_one : τ g.one = g.one := by
    apply g.mul_left_cancel (a := τ g.one)
    rw [← hhom, g.one_mul, g.mul_one]
  have hτ_inv : ∀ x, τ (g.inv x) = g.inv (τ x) := by
    intro x
    apply g.mul_left_cancel (a := τ x)
    rw [← hhom, g.mul_right_inv, hτ_one, g.mul_right_inv]
  -- Translations T10 = σ0 * σ1⁻¹ = ((1,0), 0) and T01 = σ1 * T10 * σ1⁻¹ = ((0,1), 0)
  let T10 : TGrp b c := (mkV b c (1, 0), ⟨0, by omega⟩)
  let T01 : TGrp b c := (mkV b c (0, 1), ⟨0, by omega⟩)
  have hT10_def : T10 = g.mul (tσ b c ⟨0, by omega⟩) (g.inv (tσ b c ⟨1, by omega⟩)) := by
    apply Prod.ext
    · change mkV b c (1, 0) = mkV b c (1 + 0, 0 + 0); simp
    · apply Fin.ext; simp [g, tgrp, tσ, T10]; decide
  have hτ_T10 : τ T10 = T01 := by
    rw [hT10_def, hhom, hτ0, hτ_inv, hτ1, g.inv_inv]
    apply Prod.ext
    · change mkV b c (0 + 0, - -1 + 0) = mkV b c (0, 1); simp
    · apply Fin.ext; simp [tgrp, tσ, T01]; decide
  have hT01_def : T01 = g.mul (g.mul (tσ b c ⟨1, by omega⟩) T10) (g.inv (tσ b c ⟨1, by omega⟩)) := by
    apply Prod.ext
    · change mkV b c (0, 1) = mkV b c ((0 + 0) + 0, (0 + 1) + 0); simp
    · apply Fin.ext; simp [g, tgrp, tσ, T10, T01]; decide
  have hτ_T01 : τ T01 = T10 := by
    rw [hT01_def, hhom, hhom, hτ1, hτ_T10, hτ_inv, hτ1, g.inv_inv]
    apply Prod.ext
    · change mkV b c ((0 + 1) + 0, (0 + 0) + 0) = mkV b c (1, 0); simp
    · apply Fin.ext; simp [tgrp, tσ, T10, T01]; decide
  -- For any n : Nat, powNat T10 n = ((n, 0), 0) and powNat T01 n = ((0, n), 0)
  have hpowT10 : ∀ n : Nat, g.powNat T10 n = (mkV b c (n, 0), ⟨0, by omega⟩) := by
    intro n; induction n with
    | zero => rfl
    | succ n ih =>
        rw [g.powNat_succ, ih]
        apply Prod.ext
        · change mkV b c ((n : Int) + 1, 0 + 0) = mkV b c ((n + 1 : Nat), 0)
          simp
        · apply Fin.ext; rfl
  have hpowT01 : ∀ n : Nat, g.powNat T01 n = (mkV b c (0, n), ⟨0, by omega⟩) := by
    intro n; induction n with
    | zero => rfl
    | succ n ih =>
        rw [g.powNat_succ, ih]
        apply Prod.ext
        · change mkV b c (0 + 0, (n : Int) + 1) = mkV b c (0, (n + 1 : Nat))
          simp
        · apply Fin.ext; rfl
  have hτ_pow : ∀ (x : TGrp b c) (n : Nat), τ (g.powNat x n) = g.powNat (τ x) n := by
    intro x n; induction n with
    | zero => exact hτ_one
    | succ n ih => rw [g.powNat_succ, hhom, ih, g.powNat_succ]
  -- (b, c) ∈ L(b, c) implies T10^b * T01^c = 1
  have hbc_one : g.mul (g.powNat T10 b) (g.powNat T01 c) = g.one := by
    rw [hpowT10 b, hpowT01 c]
    apply Prod.ext
    · change mkV b c ((b : Int) + 0, 0 + (c : Int)) = mkV b c (0, 0)
      rw [mkV_eq_iff]
      exact ⟨1, 0, by omega, by omega⟩
    · apply Fin.ext; rfl
  -- Apply τ: T01^b * T10^c = 1, so (c, b) ∈ L(b, c)
  have hcb_one := congrArg τ hbc_one
  rw [hhom, hτ_pow, hτ_pow, hτ_T10, hτ_T01, hτ_one, hpowT01 b, hpowT10 c] at hcb_one
  have hcb_v := congrArg Prod.fst hcb_one
  change mkV b c (0 + (c : Int), (b : Int) + 0) = mkV b c (0, 0) at hcb_v
  rw [mkV_eq_iff] at hcb_v
  rcases hcb_v with ⟨u, v, hx, hy⟩
  -- Compute b * hx + c * hy: 2*(b*c) = u * (b^2 + c^2)
  have h2bc : 2 * ((b : Int) * (c : Int)) = u * ((b : Int) * (b : Int) + (c : Int) * (c : Int)) := by
    have h1 : (b : Int) * (0 + (c : Int) - 0) + (c : Int) * ((b : Int) + 0 - 0) =
        (b : Int) * (u * (b : Int) - v * (c : Int)) + (c : Int) * (u * (c : Int) + v * (b : Int)) := by
      rw [← hx, ← hy]
    have hL : (b : Int) * (0 + (c : Int) - 0) + (c : Int) * ((b : Int) + 0 - 0) = 2 * ((b : Int) * (c : Int)) := by
      have hc1 : (0 : Int) + (c : Int) - 0 = (c : Int) := by omega
      have hb1 : (b : Int) + 0 - 0 = (b : Int) := by omega
      rw [hc1, hb1, Int.mul_comm (c : Int) (b : Int)]
      omega
    have hR : (b : Int) * (u * (b : Int) - v * (c : Int)) + (c : Int) * (u * (c : Int) + v * (b : Int)) =
        u * ((b : Int) * (b : Int) + (c : Int) * (c : Int)) := by
      rw [Int.mul_sub, Int.mul_add, Int.mul_add]
      have e1 : (b : Int) * (u * (b : Int)) = u * ((b : Int) * (b : Int)) := by
        rw [← Int.mul_assoc, Int.mul_comm (b : Int) u, Int.mul_assoc]
      have e2 : (c : Int) * (u * (c : Int)) = u * ((c : Int) * (c : Int)) := by
        rw [← Int.mul_assoc, Int.mul_comm (c : Int) u, Int.mul_assoc]
      have e3 : (b : Int) * (v * (c : Int)) = (c : Int) * (v * (b : Int)) := by
        rw [← Int.mul_assoc, Int.mul_comm (b : Int) v, Int.mul_assoc, Int.mul_comm (b : Int) (c : Int),
            ← Int.mul_assoc, Int.mul_comm v (c : Int), Int.mul_assoc]
      omega
    omega
  -- But 0 < 2*(b*c) < b^2 + c^2, so u ∈ (0, 1), impossible!
  have hbc_pos : 0 < (b : Int) * (c : Int) := Int.mul_pos (by omega) (by omega)
  have hpos : 0 < 2 * ((b : Int) * (c : Int)) := by omega
  have hlt : 2 * ((b : Int) * (c : Int)) < (b : Int) * (b : Int) + (c : Int) * (c : Int) := by
    have hsq : 0 < ((b : Int) - (c : Int)) * ((b : Int) - (c : Int)) :=
      Int.mul_pos (by omega) (by omega)
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub] at hsq
    have hcomm : (c : Int) * (b : Int) = (b : Int) * (c : Int) := Int.mul_comm _ _
    omega
  by_cases hu0 : u ≤ 0
  · have : u * ((b : Int) * (b : Int) + (c : Int) * (c : Int)) ≤ 0 :=
      Int.mul_nonpos_of_nonpos_of_nonneg hu0 (by omega)
    omega
  · have hu1 : 1 ≤ u := by omega
    have : (b : Int) * (b : Int) + (c : Int) * (c : Int) ≤
        u * ((b : Int) * (b : Int) + (c : Int) * (c : Int)) := by
      have h1 := Int.mul_le_mul_of_nonneg_right hu1 (by omega : 0 ≤ (b : Int) * (b : Int) + (c : Int) * (c : Int))
      simpa using h1
    omega

/-! ### Exact Classification of Acopticity & Polygonality for {4, 4}_{b, c} -/

/-- Two-step left Petrie automorphism α_L of {4, 4}_{b, c} is translation by (1, 1)! -/
theorem torus44_αL (b c : Nat) :
    (torus44 b c).αL (by decide) = (mkV b c (1, 1), ⟨0, by omega⟩) := by
  have h1 : (torus44 b c).oddProd 1 (by omega) = tσ b c ⟨0, by omega⟩ := by
    simp [ChiralPolytope.oddProd, torus44, (tgrp b c).one_mul]
  have h2 : (torus44 b c).seqProd 2 (by omega) = (tgrp b c).mul (tσ b c ⟨0, by omega⟩) (tσ b c ⟨1, by omega⟩) := rfl
  have h3 : (torus44 b c).evenProd 1 (by omega) = tσ b c ⟨1, by omega⟩ := by
    simp [ChiralPolytope.evenProd, torus44, (tgrp b c).one_mul]
  unfold ChiralPolytope.αL
  change (tgrp b c).mul ((tgrp b c).mul ((torus44 b c).oddProd 1 (by omega))
      ((torus44 b c).seqProd 2 (by omega))) ((torus44 b c).evenProd 1 (by omega)) = _
  rw [h1, h2, h3]
  apply Prod.ext
  · change mkV b c ((1 + (0 + 0)) + 0, (0 + (1 + 0)) + 0) = mkV b c (1, 1); simp
  · apply Fin.ext; simp [tgrp, tσ]; decide

theorem torus44_zpow_αL (b c : Nat) (k : Int) :
    (torus44 b c).grp.zpow ((torus44 b c).αL (by decide)) k = (mkV b c (k, k), ⟨0, by omega⟩) := by
  rw [torus44_αL]
  change (tgrp b c).zpow (mkV b c (1, 1), ⟨0, by omega⟩) k = (mkV b c (k, k), ⟨0, by omega⟩)
  have hpos : ∀ m : Nat, (tgrp b c).powNat (mkV b c (1, 1), ⟨0, by omega⟩) m =
      (mkV b c (m, m), ⟨0, by omega⟩) := by
    intro m; induction m with
    | zero => rfl
    | succ m ih =>
        rw [(tgrp b c).powNat_succ, ih]
        apply Prod.ext
        · change mkV b c ((m : Int) + 1, (m : Int) + 1) = mkV b c ((m + 1 : Nat), (m + 1 : Nat))
          simp
        · apply Fin.ext; rfl
  match k with
  | Int.ofNat n => exact hpos n
  | Int.negSucc n =>
      change (tgrp b c).inv ((tgrp b c).powNat (mkV b c (1, 1), ⟨0, by omega⟩) (n + 1)) =
          (mkV b c (Int.negSucc n, Int.negSucc n), ⟨0, by omega⟩)
      rw [hpos (n + 1)]
      apply Prod.ext
      · dsimp only [tgrp]
        rw [rotV_zero]
        change mkV b c (-((n + 1 : Nat) : Int), -((n + 1 : Nat) : Int)) =
            mkV b c (Int.negSucc n, Int.negSucc n)
        rfl
      · apply Fin.ext; simp [tgrp]

theorem lattice_collision_iff_bezout (b c : Nat) (hcb : c < b) :
    (∃ k : Int, inLat b c (k - 1) k) ↔
      ∃ u v : Int, u * ((b - c : Nat) : Int) - v * ((b + c : Nat) : Int) = 1 := by
  constructor
  · rintro ⟨k, u, v, hx, hy⟩
    refine ⟨-u, -v, ?_⟩
    have h1 : ((b - c : Nat) : Int) = (b : Int) - (c : Int) := by omega
    have h2 : ((b + c : Nat) : Int) = (b : Int) + (c : Int) := by omega
    rw [h1, h2, Int.mul_sub, Int.mul_add, Int.neg_mul, Int.neg_mul, Int.neg_mul, Int.neg_mul]
    omega
  · rintro ⟨u, v, heq⟩
    refine ⟨-u * (c : Int) - v * (b : Int), -u, -v, ?_, ?_⟩
    · have h1 : ((b - c : Nat) : Int) = (b : Int) - (c : Int) := by omega
      have h2 : ((b + c : Nat) : Int) = (b : Int) + (c : Int) := by omega
      rw [h1, h2, Int.mul_sub, Int.mul_add] at heq
      rw [Int.neg_mul, Int.neg_mul, Int.neg_mul]
      omega
    · rw [Int.neg_mul, Int.neg_mul]; omega

/-- Bézout equivalence: Nat.gcd x y = 1 ↔ ∃ u v : Int, u*x - v*y = 1. -/
theorem bezout_iff_gcd_one (x y : Nat) :
    (∃ u v : Int, u * (x : Int) - v * (y : Int) = 1) ↔ Nat.gcd x y = 1 := by
  constructor
  · rintro ⟨u, v, h⟩
    have hd1 : (Nat.gcd x y : Int) ∣ (x : Int) := Int.ofNat_dvd.mpr (Nat.gcd_dvd_left x y)
    have hd2 : (Nat.gcd x y : Int) ∣ (y : Int) := Int.ofNat_dvd.mpr (Nat.gcd_dvd_right x y)
    have hd : (Nat.gcd x y : Int) ∣ 1 := by
      rw [← h]
      rcases hd1 with ⟨k1, hk1⟩
      rcases hd2 with ⟨k2, hk2⟩
      refine ⟨u * k1 - v * k2, ?_⟩
      rw [hk1, hk2, Int.mul_sub]
      have e1 : u * ((Nat.gcd x y : Int) * k1) = (Nat.gcd x y : Int) * (u * k1) := by
        rw [← Int.mul_assoc, Int.mul_comm u, Int.mul_assoc]
      have e2 : v * ((Nat.gcd x y : Int) * k2) = (Nat.gcd x y : Int) * (v * k2) := by
        rw [← Int.mul_assoc, Int.mul_comm v, Int.mul_assoc]
      omega
    have hnat : Nat.gcd x y ∣ 1 := Int.ofNat_dvd.mp hd
    exact Nat.dvd_one.mp hnat
  · intro hgcd
    -- Strong induction via Euclidean algorithm on a
    have hbez : ∀ (n a b : Nat), a ≤ n →
        ∃ u v : Int, u * (a : Int) + v * (b : Int) = (Nat.gcd a b : Int) := by
      intro n
      induction n with
      | zero =>
          intro a b hle
          have ha : a = 0 := by omega
          subst ha
          exact ⟨0, 1, by simp⟩
      | succ n ih =>
          intro a b hle
          by_cases ha0 : a = 0
          · subst ha0
            exact ⟨0, 1, by simp⟩
          · have hlt : b % a < a := Nat.mod_lt b (Nat.pos_of_ne_zero ha0)
            have hle' : b % a ≤ n := by omega
            rcases ih (b % a) a hle' with ⟨u, v, huv⟩
            rw [Nat.gcd_rec a b]
            refine ⟨v - u * ((b / a : Nat) : Int), u, ?_⟩
            have hdiv : ((b % a : Nat) : Int) = (b : Int) - ((b / a : Nat) : Int) * (a : Int) := by
              have hmod : a * (b / a) + b % a = b := Nat.div_add_mod b a
              have hcast : ((a * (b / a) : Nat) : Int) + ((b % a : Nat) : Int) = (b : Int) := by
                rw [← Int.natCast_add, hmod]
              have hmul : ((a * (b / a) : Nat) : Int) = ((b / a : Nat) : Int) * (a : Int) := by
                rw [Nat.mul_comm]; simp
              omega
            rw [hdiv, Int.mul_sub] at huv
            rw [Int.sub_mul, Int.mul_assoc]
            omega
    rcases hbez x x y (Nat.le_refl _) with ⟨u, v, huv⟩
    rw [hgcd] at huv
    exact ⟨u, -v, by rw [Int.neg_mul]; omega⟩

theorem tgrp_inv_γ0 (b c : Nat) :
    (torus44 b c).grp.inv (mkV b c (1, 0), ⟨1, by omega⟩) = (mkV b c (0, 1), ⟨3, by omega⟩) := by
  apply Prod.ext
  · change mkV b c (0, - -1) = mkV b c (0, 1); simp
  · apply Fin.ext; simp [torus44, tgrp]; decide

theorem tgrp_inv_γ2 (b c : Nat) :
    (torus44 b c).grp.inv (mkV b c (1, 0), ⟨0, by omega⟩) = (mkV b c (-1, 0), ⟨0, by omega⟩) := by
  apply Prod.ext
  · dsimp only [torus44, tgrp]
    rw [rotV_zero]
    change mkV b c (-1, -0) = mkV b c (-1, 0); simp
  · apply Fin.ext; simp [torus44, tgrp]

/-- **Theorem 4 (Complete Classification for Chiral Toroidal Polyhedra {4, 4}_{b, c})**:
    For every b > c > 0, the chiral toroidal polyhedron {4, 4}_{b, c} satisfies:
    1. Its left (and right) Petrie schemes are acoptic iff gcd(b - c, b + c) > 1.
    2. Its left (and right) Petrie paths are polygons iff gcd(b - c, b + c) > 1. -/
theorem torus44_acoptic_iff (b c : Nat) (_hc : 0 < c) (hcb : c < b) :
    (torus44 b c).IsAcoptic (torus44 b c).PiL (torus44 b c).PiLinv ↔
      1 < Nat.gcd (b - c) (b + c) := by
  have hodd : (3 : Nat) % 2 = 1 := by decide
  rw [(torus44 b c).problem7_odd_left hodd]
  have hgcd_pos : 0 < Nat.gcd (b - c) (b + c) :=
    Nat.gcd_pos_of_pos_left (b + c) (by omega)
  have hno_coll : (¬ ∃ k : Int, inLat b c (k - 1) k) ↔ 1 < Nat.gcd (b - c) (b + c) := by
    rw [lattice_collision_iff_bezout b c hcb, bezout_iff_gcd_one]
    omega
  rw [← hno_coll]
  -- Helper: compute γ_j^L for j = 0, 1, 2
  have hγ0 : (torus44 b c).γL hodd ⟨0, by omega⟩ = (mkV b c (1, 0), ⟨1, by omega⟩) :=
    (torus44 b c).γL_zero hodd
  have hγ1 : (torus44 b c).γL hodd ⟨1, by omega⟩ = (mkV b c (1, 0), ⟨1, by omega⟩) :=
    (torus44 b c).γL_one hodd
  have hγ2 : (torus44 b c).γL hodd ⟨2, by omega⟩ = (mkV b c (1, 0), ⟨0, by omega⟩) := by
    unfold ChiralPolytope.γL ChiralPolytope.oddProd
    change (tgrp b c).mul ((tgrp b c).mul (tgrp b c).one (tσ b c ⟨0, by omega⟩))
      ((tgrp b c).inv (tσ b c ⟨1, by omega⟩)) = (mkV b c (1, 0), ⟨0, by omega⟩)
    apply Prod.ext
    · change mkV b c ((0 + 1) + 0, (0 + 0) + 0) = mkV b c (1, 0); simp
    · apply Fin.ext; simp [tgrp, tσ]; decide
  -- Helper: check zpow αL k = 1 iff inLat b c k k
  have hzpow_one : ∀ k : Int,
      (torus44 b c).grp.zpow ((torus44 b c).αL hodd) k = (torus44 b c).grp.one ↔ inLat b c k k := by
    intro k
    rw [torus44_zpow_αL]
    constructor
    · intro h
      have hv := congrArg Prod.fst h
      change mkV b c (k, k) = mkV b c (0, 0) at hv
      rw [mkV_eq_iff] at hv
      simpa using hv
    · intro h
      apply Prod.ext
      · change mkV b c (k, k) = mkV b c (0, 0)
        rw [mkV_eq_iff]; simpa using h
      · rfl
  constructor
  · intro hall ⟨k, hk⟩
    have heo := (hall ⟨0, by omega⟩).2.2 k
    apply heo
    rw [hγ0, torus44_zpow_αL, tgrp_inv_γ0]
    unfold ChiralPolytope.Stab
    change mkV b c (((0 + k) + 0), ((1 + -k) + 0)) = mkV b c (0, 0)
    rw [mkV_eq_iff]
    have hrot := inLat_rot90 (inLat_rot90 (inLat_rot90 hk))
    have hx : (0 + k) + 0 - 0 = k := by omega
    have hy : (1 + -k) + 0 - 0 = -(k - 1) := by omega
    rw [hx, hy]
    simpa [rot] using hrot
  · intro hnc j
    match j with
    | ⟨0, _⟩ =>
        refine ⟨?_, ?_, ?_⟩
        · -- j = 0, even-even: α_L^k ∈ G_0 => k, k ∈ L => α_L^k = 1
          intro k hstab
          rw [torus44_zpow_αL] at hstab
          rw [hzpow_one]
          change mkV b c (k + 0, k + 0) = mkV b c (0, 0) at hstab
          rw [mkV_eq_iff] at hstab
          simpa using hstab
        · -- j = 0, odd-odd
          intro k hstab
          rw [hγ0, torus44_zpow_αL, tgrp_inv_γ0] at hstab
          rw [hzpow_one]
          simp only [ChiralPolytope.Stab, torus44, TFace, tface, tact, tgrp, addV_mk, rotV_mk, rot] at hstab
          rw [mkV_eq_iff] at hstab
          have h1 : inLat b c k (-k) := by
            have hx : ((0 + k) + 0) + 0 - 0 = k := by omega
            have hy : ((1 + -k) + -1) + 0 - 0 = -k := by omega
            rwa [hx, hy] at hstab
          have h2 := inLat_rot90 h1
          simpa using h2
        · -- j = 0, even-odd
          intro k hstab
          rw [hγ0, torus44_zpow_αL, tgrp_inv_γ0] at hstab
          change mkV b c ((0 + k) + 0, (1 + -k) + 0) = mkV b c (0, 0) at hstab
          rw [mkV_eq_iff] at hstab
          have h1 : inLat b c k (1 - k) := by
            have hx : (0 + k) + 0 - 0 = k := by omega
            have hy : (1 + -k) + 0 - 0 = 1 - k := by omega
            rwa [hx, hy] at hstab
          have h2 := inLat_rot90 h1
          have hx : -(1 - k) = k - 1 := by omega
          rw [hx] at h2
          exact hnc ⟨k, h2⟩
    | ⟨1, _⟩ =>
        refine ⟨?_, ?_, ?_⟩
        · -- j = 1, even-even
          intro k hstab
          rw [torus44_zpow_αL] at hstab
          rw [hzpow_one]
          have hv := congrArg Prod.fst hstab
          change mkV b c (k + 0, k + 0) = mkV b c (0, 0) at hv
          rw [mkV_eq_iff] at hv
          simpa using hv
        · -- j = 1, odd-odd
          intro k hstab
          rw [hγ1, torus44_zpow_αL, tgrp_inv_γ0] at hstab
          rw [hzpow_one]
          have hv := congrArg Prod.fst hstab
          simp only [torus44, tface, tact, tgrp, edgeFace, addV_mk, rotV_mk, rot] at hv
          rw [mkV_eq_iff] at hv
          have h1 : inLat b c k (-k) := by
            have hx : ((0 + k) + 0) + 0 - 0 = k := by omega
            have hy : ((1 + -k) + -1) + 0 - 0 = -k := by omega
            rwa [hx, hy] at hv
          have h2 := inLat_rot90 h1
          simpa using h2
        · -- j = 1, even-odd: direction changes from horizontal (true) to vertical (false)!
          intro k hstab
          rw [hγ1, torus44_zpow_αL, tgrp_inv_γ0] at hstab
          have hb := congrArg Prod.snd hstab
          change false = true at hb
          exact Bool.noConfusion hb
    | ⟨2, _⟩ =>
        refine ⟨?_, ?_, ?_⟩
        · -- j = 2, even-even
          intro k hstab
          rw [torus44_zpow_αL] at hstab
          rw [hzpow_one]
          change mkV b c ((k + 0) + 0, (k + 0) + 0) = mkV b c (0, 0) at hstab
          rw [mkV_eq_iff] at hstab
          simpa using hstab
        · -- j = 2, odd-odd
          intro k hstab
          rw [hγ2, torus44_zpow_αL, tgrp_inv_γ2] at hstab
          rw [hzpow_one]
          simp only [ChiralPolytope.Stab, torus44, TFace, tface, tact, tgrp, squareFace, sqShift, addV_mk, rotV_mk, rot] at hstab
          rw [mkV_eq_iff] at hstab
          have hx : (((-1 + k) + 1) + 0) + 0 - (0 + 0) = k := by omega
          have hy : (((0 + k) + 0) + 0) + 0 - (0 + 0) = k := by omega
          rwa [hx, hy] at hstab
        · -- j = 2, even-odd
          intro k hstab
          rw [hγ2, torus44_zpow_αL, tgrp_inv_γ2] at hstab
          simp only [ChiralPolytope.Stab, torus44, TFace, tface, tact, tgrp, squareFace, sqShift, addV_mk, rotV_mk, rot] at hstab
          rw [mkV_eq_iff] at hstab
          have hx : ((-1 + k) + 0) + 0 - (0 + 0) = k - 1 := by omega
          have hy : ((0 + k) + 0) + 0 - (0 + 0) = k := by omega
          rw [hx, hy] at hstab
          exact hnc ⟨k, hstab⟩

theorem torus44_polygon_iff (b c : Nat) (hc : 0 < c) (hcb : c < b) :
    (torus44 b c).IsPetriePolygon (torus44 b c).PiL (torus44 b c).PiLinv ↔
      1 < Nat.gcd (b - c) (b + c) := by
  constructor
  · intro hpoly
    have hodd : (3 : Nat) % 2 = 1 := by decide
    have h0 := ((torus44 b c).acopticAt_odd_left_iff hodd ⟨0, by omega⟩).mp hpoly.1
    have hγ0 : (torus44 b c).γL hodd ⟨0, by omega⟩ = (mkV b c (1, 0), ⟨1, by omega⟩) :=
      (torus44 b c).γL_zero hodd
    have hgcd_pos : 0 < Nat.gcd (b - c) (b + c) :=
      Nat.gcd_pos_of_pos_left (b + c) (by omega)
    have hno_coll : (¬ ∃ k : Int, inLat b c (k - 1) k) ↔ 1 < Nat.gcd (b - c) (b + c) := by
      rw [lattice_collision_iff_bezout b c hcb, bezout_iff_gcd_one]; omega
    rw [← hno_coll]
    rintro ⟨k, hk⟩
    apply h0.2.2 k
    rw [hγ0, torus44_zpow_αL, tgrp_inv_γ0]
    unfold ChiralPolytope.Stab
    change mkV b c (((0 + k) + 0), ((1 + -k) + 0)) = mkV b c (0, 0)
    rw [mkV_eq_iff]
    have hrot := inLat_rot90 (inLat_rot90 (inLat_rot90 hk))
    have hx : (0 + k) + 0 - 0 = k := by omega
    have hy : (1 + -k) + 0 - 0 = -(k - 1) := by omega
    rw [hx, hy]
    simpa [rot] using hrot
  · intro h
    exact (torus44 b c).isAcoptic_imp_isPetriePolygon _ _
      ((torus44_acoptic_iff b c hc hcb).mpr h)

/-! ### Concrete Non-Vacuity Witnesses and Independence of Condition (3) -/

/-- Witness 1: {4, 4}_{3, 1} (40 flags) is strictly chiral with acoptic Petrie schemes
    and polygonal Petrie paths (both left and right). -/
theorem witness_torus44_3_1_acoptic :
    (torus44 3 1).IsAcoptic (torus44 3 1).PiL (torus44 3 1).PiLinv ∧
    (torus44 3 1).IsAcoptic (torus44 3 1).PiR (torus44 3 1).PiRinv ∧
    (torus44 3 1).IsPetriePolygon (torus44 3 1).PiL (torus44 3 1).PiLinv := by
  have hL : (torus44 3 1).IsAcoptic (torus44 3 1).PiL (torus44 3 1).PiLinv :=
    (torus44_acoptic_iff 3 1 (by omega) (by omega)).mpr (by decide)
  exact ⟨hL, ((torus44 3 1).rank3_acoptic_left_iff_right).mp hL,
         (torus44 3 1).isAcoptic_imp_isPetriePolygon _ _ hL⟩

/-- Witness 2: {4, 4}_{2, 1} (20 flags) is strictly chiral with NON-acoptic Petrie schemes
    and NON-polygonal Petrie paths (both left and right). -/
theorem witness_torus44_2_1_not_acoptic :
    ¬ (torus44 2 1).IsAcoptic (torus44 2 1).PiL (torus44 2 1).PiLinv ∧
    ¬ (torus44 2 1).IsAcoptic (torus44 2 1).PiR (torus44 2 1).PiRinv ∧
    ¬ (torus44 2 1).IsPetriePolygon (torus44 2 1).PiL (torus44 2 1).PiLinv := by
  have hL : ¬ (torus44 2 1).IsAcoptic (torus44 2 1).PiL (torus44 2 1).PiLinv := by
    rw [torus44_acoptic_iff 2 1 (by omega) (by omega)]
    decide
  have hR : ¬ (torus44 2 1).IsAcoptic (torus44 2 1).PiR (torus44 2 1).PiRinv := by
    intro h
    exact hL (((torus44 2 1).rank3_acoptic_left_iff_right).mpr h)
  have hP : ¬ (torus44 2 1).IsPetriePolygon (torus44 2 1).PiL (torus44 2 1).PiLinv := by
    rw [torus44_polygon_iff 2 1 (by omega) (by omega)]
    decide
  exact ⟨hL, hR, hP⟩

/-- Independence of Condition (3) in Theorem 2:
    In {4, 4}_{2, 1}, BOTH subgroup triviality conditions (1) ⟨α_L⟩ ∩ G_0 = {1} and
    (2) ⟨α_L⟩ ∩ γ_0 G_0 γ_0^{-1} = {1} HOLD, yet Condition (3) ⟨α_L⟩ ∩ γ_0 G_0 = ∅ FAILS
    (witnessed by k = -1, i.e., α_L^{-1} ∈ γ_0 G_0). -/
theorem witness_torus44_2_1_condition3_independent :
    let K := torus44 2 1
    let hodd : (3 : Nat) % 2 = 1 := by decide
    let j0 : Fin 3 := ⟨0, by omega⟩
    (∀ k : Int, K.Stab j0 (K.grp.zpow (K.αL hodd) k) → K.grp.zpow (K.αL hodd) k = K.grp.one) ∧
    (∀ k : Int, K.Stab j0 (K.grp.mul (K.grp.mul (K.grp.inv (K.γL hodd j0)) (K.grp.zpow (K.αL hodd) k)) (K.γL hodd j0)) →
        K.grp.zpow (K.αL hodd) k = K.grp.one) ∧
    K.Stab j0 (K.grp.mul (K.grp.inv (K.γL hodd j0)) (K.grp.zpow (K.αL hodd) (-1))) := by
  have hodd : (3 : Nat) % 2 = 1 := by decide
  have hγ0 : (torus44 2 1).γL hodd ⟨0, by omega⟩ = (mkV 2 1 (1, 0), ⟨1, by omega⟩) :=
    (torus44 2 1).γL_zero hodd
  refine ⟨?_, ?_, ?_⟩
  · intro k hstab
    rw [torus44_zpow_αL] at hstab ⊢
    change mkV 2 1 (k + 0, k + 0) = mkV 2 1 (0, 0) at hstab
    apply Prod.ext
    · change mkV 2 1 (k, k) = mkV 2 1 (0, 0)
      rw [mkV_eq_iff] at hstab ⊢; simpa using hstab
    · rfl
  · intro k hstab
    rw [hγ0, torus44_zpow_αL, tgrp_inv_γ0] at hstab
    rw [torus44_zpow_αL]
    simp only [ChiralPolytope.Stab, torus44, TFace, tface, tact, tgrp, addV_mk, rotV_mk, rot] at hstab
    rw [mkV_eq_iff] at hstab
    have h1 : inLat 2 1 k (-k) := by
      have hx : ((0 + k) + 0) + 0 - 0 = k := by omega
      have hy : ((1 + -k) + -1) + 0 - 0 = -k := by omega
      rwa [hx, hy] at hstab
    have h2 := inLat_rot90 h1
    apply Prod.ext
    · change mkV 2 1 (k, k) = mkV 2 1 (0, 0)
      rw [mkV_eq_iff]; simpa using h2
    · rfl
  · rw [hγ0, torus44_zpow_αL, tgrp_inv_γ0]
    unfold ChiralPolytope.Stab
    change mkV 2 1 ((0 + -1) + 0, (1 + - -1) + 0) = mkV 2 1 (0, 0)
    rw [mkV_eq_iff]
    exact ⟨0, 1, by omega, by omega⟩

end Torus44

end PellicerPetrie

#print axioms PellicerPetrie.ChiralPolytope.problem7_even_left
#print axioms PellicerPetrie.ChiralPolytope.problem7_even_right
#print axioms PellicerPetrie.ChiralPolytope.problem8_even_left
#print axioms PellicerPetrie.ChiralPolytope.problem8_even_right
#print axioms PellicerPetrie.ChiralPolytope.problem7_odd_left
#print axioms PellicerPetrie.ChiralPolytope.problem8_odd_left
#print axioms PellicerPetrie.ChiralPolytope.rank3_acoptic_left_iff_right
#print axioms PellicerPetrie.ChiralPolytope.rank3_polygon_left_iff_right
#print axioms PellicerPetrie.Torus44.torus44_strictly_chiral
#print axioms PellicerPetrie.Torus44.torus44_acoptic_iff
#print axioms PellicerPetrie.Torus44.torus44_polygon_iff
#print axioms PellicerPetrie.Torus44.witness_torus44_3_1_acoptic
#print axioms PellicerPetrie.Torus44.witness_torus44_2_1_not_acoptic
#print axioms PellicerPetrie.Torus44.witness_torus44_2_1_condition3_independent
