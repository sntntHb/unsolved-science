/-
  Resolution of Open Question 13 from Arno Pauly,
  "An update on Weihrauch complexity, and some open questions" (arXiv:2008.11168),
  originally posed by Kihara, Marcone, and Pauly (arXiv:1812.01549; JSL 2020):

    Does  wList_{2^N, <= omega} * wList_{2^N, <= omega}  ==_W  UC_{N^N}  hold?

  We resolve this open question in the NEGATIVE, even for continuous (topological)
  Weihrauch reducibility (and hence a fortiori for computable Weihrauch reducibility):

  1. For every single-valued problem f on Baire space:
       f <=_W^{top} wList_{2^N, <= omega} * wList_{2^N, <= omega}
         <->  f <=_W^{top} lim * lim.
     In particular, det(wList_{2^N, <= omega} * wList_{2^N, <= omega}) ==_W^{top} lim * lim.
  2. UC_{N^N} is NOT continuously Weihrauch reducible to lim * lim.
  3. Consequently, UC_{N^N} is NOT continuously Weihrauch reducible to
     wList_{2^N, <= omega} * wList_{2^N, <= omega}, so
       wList_{2^N, <= omega} * wList_{2^N, <= omega}  <_W  UC_{N^N}.
-/

namespace WeihrauchQ13

/-! ## Section 1: Pairing, Encodings, Baire & Cantor Spaces -/

def tri (s : Nat) : Nat := s * (s + 1) / 2

theorem tri_succ (s : Nat) : tri (s + 1) = tri s + (s + 1) := by
  unfold tri
  have h : (s + 1) * (s + 2) = s * (s + 1) + 2 * (s + 1) := by
    have h1 : (s + 1) * (s + 2) = (s + 1) * s + (s + 1) * 2 := Nat.mul_add (s + 1) s 2
    rw [h1, Nat.mul_comm (s + 1) s, Nat.mul_comm (s + 1) 2]
  rw [h, Nat.add_mul_div_left _ _ (by omega : 0 < 2)]

theorem tri_ge (s : Nat) : s ≤ tri s := by
  induction s with
  | zero => simp [tri]
  | succ k ih => rw [tri_succ]; omega

theorem tri_mono {s1 s2 : Nat} (h : s1 ≤ s2) : tri s1 ≤ tri s2 := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [tri_succ]; omega

def pair (a b : Nat) : Nat := tri (a + b) + b

def unpair : Nat → Nat × Nat
  | 0 => (0, 0)
  | k + 1 =>
    let p := unpair k
    match p.1 with
    | 0 => (p.2 + 1, 0)
    | a' + 1 => (a', p.2 + 1)

theorem pair_unpair (n : Nat) : pair (unpair n).1 (unpair n).2 = n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [unpair]
    cases h : (unpair k).1 with
    | zero =>
      simp only [pair, Nat.add_zero]
      have h1 : pair 0 (unpair k).2 = k := by rw [← h]; exact ih
      simp only [pair, Nat.zero_add] at h1
      rw [tri_succ]
      omega
    | succ a' =>
      simp only [pair]
      have h1 : pair (a' + 1) (unpair k).2 = k := by rw [← h]; exact ih
      simp only [pair] at h1
      have hsum : a' + ((unpair k).2 + 1) = a' + 1 + (unpair k).2 := by omega
      rw [hsum]
      omega

theorem pair_lt_tri_succ (a b : Nat) : pair a b < tri (a + b + 1) := by
  unfold pair
  rw [tri_succ]
  omega

theorem pair_inj {a1 b1 a2 b2 : Nat} (h : pair a1 b1 = pair a2 b2) : a1 = a2 ∧ b1 = b2 := by
  have hsum : a1 + b1 = a2 + b2 := by
    by_cases hlt : a1 + b1 < a2 + b2
    · have h1 := pair_lt_tri_succ a1 b1
      have h2 : tri (a1 + b1 + 1) ≤ tri (a2 + b2) := tri_mono (by omega)
      have h3 : tri (a2 + b2) ≤ pair a2 b2 := Nat.le_add_right _ _
      omega
    · by_cases hgt : a2 + b2 < a1 + b1
      · have h1 := pair_lt_tri_succ a2 b2
        have h2 : tri (a2 + b2 + 1) ≤ tri (a1 + b1) := tri_mono (by omega)
        have h3 : tri (a1 + b1) ≤ pair a1 b1 := Nat.le_add_right _ _
        omega
      · omega
  unfold pair at h
  rw [hsum] at h
  omega

theorem unpair_pair (a b : Nat) : unpair (pair a b) = (a, b) := by
  have h := pair_unpair (pair a b)
  have ⟨h1, h2⟩ := pair_inj h
  cases hu : unpair (pair a b) with
  | mk x y =>
    rw [hu] at h1 h2
    simp only at h1 h2
    rw [h1, h2]

theorem le_pair_left (a b : Nat) : a ≤ pair a b := by
  unfold pair
  have h := tri_ge (a + b)
  omega

theorem le_pair_right (a b : Nat) : b ≤ pair a b := by
  unfold pair
  omega

theorem unpair_fst_le (n : Nat) : (unpair n).1 ≤ n := by
  have h := le_pair_left (unpair n).1 (unpair n).2
  rw [pair_unpair] at h
  exact h

theorem unpair_snd_le (n : Nat) : (unpair n).2 ≤ n := by
  have h := le_pair_right (unpair n).1 (unpair n).2
  rw [pair_unpair] at h
  exact h

/-! ### Bijective encodings of `List Bool` and `List Nat` into `Nat` -/

def encodeBinStr : List Bool → Nat
  | [] => 0
  | b :: bs => 2 * encodeBinStr bs + (if b then 2 else 1)

def decodeBinStr : Nat → List Bool
  | 0 => []
  | n + 1 => (n % 2 == 1) :: decodeBinStr (n / 2)

theorem decode_encodeBinStr (w : List Bool) : decodeBinStr (encodeBinStr w) = w := by
  induction w with
  | nil => simp [encodeBinStr, decodeBinStr]
  | cons b bs ih =>
    cases b
    · simp only [encodeBinStr, Bool.false_eq_true, ↓reduceIte, decodeBinStr]
      have h1 : (2 * encodeBinStr bs) % 2 = 0 := by omega
      have h2 : (2 * encodeBinStr bs) / 2 = encodeBinStr bs := by omega
      simp [h1, h2, ih]
    · simp only [encodeBinStr, ↓reduceIte]
      change decodeBinStr ((2 * encodeBinStr bs + 1) + 1) = true :: bs
      simp only [decodeBinStr]
      have h1 : (2 * encodeBinStr bs + 1) % 2 = 1 := by omega
      have h2 : (2 * encodeBinStr bs + 1) / 2 = encodeBinStr bs := by omega
      simp [h1, h2, ih]

def encodeNatStr : List Nat → Nat
  | [] => 0
  | x :: xs => pair x (encodeNatStr xs) + 1

def decodeNatStr (n : Nat) : List Nat :=
  match n with
  | 0 => []
  | k + 1 =>
    let p := unpair k
    p.1 :: decodeNatStr p.2
termination_by n
decreasing_by
  have h := unpair_snd_le k
  omega

theorem decode_encodeNatStr (w : List Nat) : decodeNatStr (encodeNatStr w) = w := by
  induction w with
  | nil => simp [encodeNatStr, decodeNatStr]
  | cons x xs ih =>
    simp only [encodeNatStr]
    rw [decodeNatStr]
    simp [unpair_pair, ih]

/-! ### Baire space and Cantor space -/

abbrev Baire := Nat → Nat
abbrev Cantor := Nat → Bool

def takeBaire (x : Baire) : Nat → List Nat
  | 0 => []
  | n + 1 => takeBaire x n ++ [x n]

def takeCantor (x : Cantor) : Nat → List Bool
  | 0 => []
  | n + 1 => takeCantor x n ++ [x n]

theorem takeBaire_length (x : Baire) (n : Nat) : (takeBaire x n).length = n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [takeBaire, ih]

theorem takeCantor_length (x : Cantor) (n : Nat) : (takeCantor x n).length = n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [takeCantor, ih]

theorem takeBaire_get (x : Baire) (n i : Nat) (h : i < (takeBaire x n).length) :
    (takeBaire x n)[i] = x i := by
  induction n with
  | zero => simp [takeBaire] at h
  | succ k ih =>
    simp only [takeBaire] at h ⊢
    rw [List.getElem_append]
    by_cases hik : i < (takeBaire x k).length
    · simp only [hik, ↓reduceDIte]
      exact ih hik
    · simp only [hik, ↓reduceDIte]
      have hlen := takeBaire_length x k
      have heq : i = k := by simp [hlen] at h; omega
      subst heq
      simp [hlen]

theorem takeCantor_get (x : Cantor) (n i : Nat) (h : i < (takeCantor x n).length) :
    (takeCantor x n)[i] = x i := by
  induction n with
  | zero => simp [takeCantor] at h
  | succ k ih =>
    simp only [takeCantor] at h ⊢
    rw [List.getElem_append]
    by_cases hik : i < (takeCantor x k).length
    · simp only [hik, ↓reduceDIte]
      exact ih hik
    · simp only [hik, ↓reduceDIte]
      have hlen := takeCantor_length x k
      have heq : i = k := by simp [hlen] at h; omega
      subst heq
      simp [hlen]

def ListPrefix {α : Type} (u v : List α) : Prop :=
  ∃ w, u ++ w = v

theorem listPrefix_refl {α : Type} (u : List α) : ListPrefix u u :=
  ⟨[], List.append_nil u⟩

theorem listPrefix_trans {α : Type} {u v w : List α}
    (h1 : ListPrefix u v) (h2 : ListPrefix v w) : ListPrefix u w := by
  rcases h1 with ⟨a, rfl⟩
  rcases h2 with ⟨b, rfl⟩
  exact ⟨a ++ b, (List.append_assoc u a b).symm⟩

theorem takeBaire_prefix {x : Baire} {m n : Nat} (h : m ≤ n) :
    ListPrefix (takeBaire x m) (takeBaire x n) := by
  induction h with
  | refl => exact listPrefix_refl _
  | step _ ih =>
    exact listPrefix_trans ih ⟨[x _], rfl⟩

theorem takeBaire_eq_of_agree {x y : Baire} {n : Nat} (h : ∀ i < n, x i = y i) :
    takeBaire x n = takeBaire y n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [takeBaire]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

def isPrefixBool (w : List Bool) (x : Cantor) : Prop :=
  ∀ i (h : i < w.length), w[i] = x i

def isPrefixNat (w : List Nat) (x : Baire) : Prop :=
  ∀ i (h : i < w.length), w[i] = x i

def isPrefixBoolDec (w : List Bool) (u : List Bool) : Bool :=
  match w, u with
  | [], _ => true
  | _ :: _, [] => false
  | a :: ws, b :: us => (a == b) && isPrefixBoolDec ws us

theorem isPrefixBoolDec_iff (w u : List Bool) :
    isPrefixBoolDec w u = true ↔ ListPrefix w u := by
  induction w generalizing u with
  | nil =>
    simp only [isPrefixBoolDec, true_iff]
    exact ⟨u, rfl⟩
  | cons a ws ih =>
    cases u with
    | nil =>
      simp [isPrefixBoolDec, ListPrefix]
    | cons b us =>
      simp only [isPrefixBoolDec, Bool.and_eq_true, beq_iff_eq, ih]
      constructor
      · rintro ⟨rfl, ⟨r, rfl⟩⟩
        exact ⟨r, rfl⟩
      · rintro ⟨r, hr⟩
        injection hr with h1 h2
        exact ⟨h1, ⟨r, h2⟩⟩

theorem listPrefix_takeCantor_iff (w : List Bool) (x : Cantor) (L : Nat) (hL : w.length ≤ L) :
    ListPrefix w (takeCantor x L) ↔ isPrefixBool w x := by
  constructor
  · rintro ⟨r, hr⟩ i hi
    have hlt : i < (takeCantor x L).length := by
      rw [← hr, List.length_append]; omega
    have h1 := takeCantor_get x L i hlt
    rw [← h1]
    have h2 : (w ++ r)[i]'(by rw [hr]; exact hlt) = w[i]'hi := List.getElem_append_left hi
    rw [← h2]
    congr 1
  · intro hpref
    have heq : takeCantor x w.length = w := by
      apply List.ext_getElem
      · rw [takeCantor_length]
      · intro i h1 h2
        rw [takeCantor_get x w.length i h1, hpref i h2]
    rw [← heq]
    induction hL with
    | refl => exact listPrefix_refl _
    | step _ ih => exact listPrefix_trans ih ⟨[x _], rfl⟩

/-! ### Pairing and Sequence Encodings on Baire and Cantor Spaces -/

def pairBaire (x y : Baire) : Baire :=
  fun n => if n % 2 == 0 then x (n / 2) else y (n / 2)

def fstBaire (z : Baire) : Baire := fun n => z (2 * n)
def sndBaire (z : Baire) : Baire := fun n => z (2 * n + 1)

theorem fst_pairBaire (x y : Baire) : fstBaire (pairBaire x y) = x := by
  funext n; simp [fstBaire, pairBaire]

theorem snd_pairBaire (x y : Baire) : sndBaire (pairBaire x y) = y := by
  funext n
  simp only [sndBaire, pairBaire]
  have h1 : (2 * n + 1) % 2 = 1 := by omega
  have h2 : (2 * n + 1) / 2 = n := by omega
  simp [h1, h2]

def decodeSeqBaire (u : Baire) (s m : Nat) : Nat := u (pair s m)
def encodeSeqBaire (f : Nat → Baire) : Baire := fun k => let p := unpair k; f p.1 p.2

theorem decode_encodeSeqBaire (f : Nat → Baire) (s m : Nat) :
    decodeSeqBaire (encodeSeqBaire f) s m = f s m := by
  simp [decodeSeqBaire, encodeSeqBaire, unpair_pair]

def decodeCantorSeq (q : Baire) (i n : Nat) : Bool := (q (pair i n) != 0)
def encodeCantorSeq (f : Nat → Cantor) : Baire :=
  fun k => let p := unpair k; if f p.1 p.2 then 1 else 0

theorem decode_encodeCantorSeq (f : Nat → Cantor) (i n : Nat) :
    decodeCantorSeq (encodeCantorSeq f) i n = f i n := by
  simp only [decodeCantorSeq, encodeCantorSeq, unpair_pair]
  cases f i n <;> rfl

/-! ## Section 2: Continuous Functionals, Weihrauch Reducibility & Canonical Problems -/

/-- A continuous partial functional on Baire space, represented by a monotone
    finite-prefix oracle `step : Nat → List Nat → Option Nat`. -/
structure ContFun where
  step : Nat → List Nat → Option Nat
  mono : ∀ m u v y, ListPrefix u v → step m u = some y → step m v = some y

/-- `evalFun F x y` means `F(x) = y` (every output coordinate `m` is determined by
    some finite prefix of `x`). -/
def evalFun (F : ContFun) (x y : Baire) : Prop :=
  ∀ m, ∃ L, F.step m (takeBaire x L) = some (y m)

theorem evalFun_unique {F : ContFun} {x y1 y2 : Baire}
    (h1 : evalFun F x y1) (h2 : evalFun F x y2) : y1 = y2 := by
  funext m
  rcases h1 m with ⟨L1, hL1⟩
  rcases h2 m with ⟨L2, hL2⟩
  have hM1 := F.mono m _ _ _ (takeBaire_prefix (Nat.le_max_left L1 L2)) hL1
  have hM2 := F.mono m _ _ _ (takeBaire_prefix (Nat.le_max_right L1 L2)) hL2
  rw [hM1] at hM2
  injection hM2

/-- A Weihrauch problem (multi-valued function on Baire space). -/
abbrev Problem := Baire → Baire → Prop

def dom (P : Problem) (x : Baire) : Prop := ∃ y, P x y

def SingleValued (P : Problem) : Prop :=
  ∀ x y1 y2, P x y1 → P x y2 → y1 = y2

/-- Continuous (topological) Weihrauch reducibility `f <=_W^{top} P`. -/
def WeihrauchRed (f P : Problem) : Prop :=
  ∃ H K : ContFun,
    ∀ x, dom f x →
      ∃ u, evalFun H x u ∧ dom P u ∧
        ∀ v, P u v → ∃ y, evalFun K (pairBaire x v) y ∧ f x y

/-- Continuous Weihrauch reducibility to a compositional product `f <=_W^{top} P * Q`.
    This is the standard 3-stage characterization of `f <=_W P * Q` (Brattka–Pauly 2018):
    1. `H1(x)` produces an instance of `Q`,
    2. for any solution `v1` of `Q(H1(x))`, `H2(x, v1)` produces an instance of `P`,
    3. for any solution `v2` of `P(H2(x, v1))`, `K(x, (v1, v2))` produces a solution of `f(x)`. -/
def RedToCompProd (f P Q : Problem) : Prop :=
  ∃ H1 H2 K : ContFun,
    ∀ x, dom f x →
      ∃ u1, evalFun H1 x u1 ∧ dom Q u1 ∧
        ∀ v1, Q u1 v1 →
          ∃ u2, evalFun H2 (pairBaire x v1) u2 ∧ dom P u2 ∧
            ∀ v2, P u2 v2 →
              ∃ y, evalFun K (pairBaire x (pairBaire v1 v2)) y ∧ f x y

/-! ### The Three Canonical Problems: `Lim`, `wListCantor`, `UCBaire` -/

/-- The limit operator `lim : (N^N)^N -> N^N` on Baire space. -/
def Lim : Problem :=
  fun u y => ∀ m, ∃ s0, ∀ s, s0 ≤ s → decodeSeqBaire u s m = y m

/-- Negative representation of a closed subset of Cantor space `2^N`:
    `t : N -> N` enumerates excluded binary strings via `decodeBinStr (t n)`. -/
def inClosedCantor (t : Baire) (x : Cantor) : Prop :=
  ∀ n, ¬ isPrefixBool (decodeBinStr (t n)) x

/-- `wList_{2^N, <= omega}`: given a non-empty countable closed subset of Cantor space,
    output a sequence `(q_i)_{i in N}` whose range equals the closed set. -/
def wListCantor : Problem :=
  fun t q =>
    (∃ x, inClosedCantor t x) ∧
    (∃ e : Nat → Cantor, ∀ x, inClosedCantor t x ↔ ∃ i, e i = x) ∧
    (∀ x, inClosedCantor t x ↔ ∃ i, decodeCantorSeq q i = x)

/-- Negative representation of a closed subset of Baire space `N^N`:
    `t : N -> N` enumerates excluded finite sequences via `decodeNatStr (t n)`. -/
def inClosedBaire (t : Baire) (x : Baire) : Prop :=
  ∀ n, ¬ isPrefixNat (decodeNatStr (t n)) x

/-- `UC_{N^N}`: unique closed choice on Baire space. -/
def UCBaire : Problem :=
  fun t x => inClosedBaire t x ∧ ∀ x', inClosedBaire t x' → x' = x

theorem UCBaire_singleValued : SingleValued UCBaire := by
  intro t x1 x2 h1 h2
  exact (h1.2 x2 h2.1).symm

/-! ## Section 3: König's Lemma and Binary Tree Pruning via `Lim` -/

def takeSeq {α : Type} (x : Nat → α) : Nat → List α
  | 0 => []
  | n + 1 => takeSeq x n ++ [x n]

theorem takeSeq_length {α : Type} (x : Nat → α) (n : Nat) : (takeSeq x n).length = n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [takeSeq, ih]

theorem takeSeq_get {α : Type} (x : Nat → α) (n i : Nat) (h : i < (takeSeq x n).length) :
    (takeSeq x n)[i] = x i := by
  induction n with
  | zero => simp [takeSeq] at h
  | succ k ih =>
    simp only [takeSeq] at h ⊢
    rw [List.getElem_append]
    by_cases hik : i < (takeSeq x k).length
    · simp only [hik, ↓reduceDIte]; exact ih hik
    · simp only [hik, ↓reduceDIte]
      have hlen := takeSeq_length x k
      have heq : i = k := by simp [hlen] at h; omega
      subst heq
      simp [hlen]

theorem list_prefix_take {α : Type} (w : List α) (k : Nat) : ListPrefix (w.take k) w :=
  ⟨w.drop k, List.take_append_drop k w⟩

theorem listPrefix_length {α : Type} {u v : List α} (h : ListPrefix u v) :
    u.length ≤ v.length := by
  rcases h with ⟨r, rfl⟩
  simp

theorem listPrefix_extend_one {α : Type} {u w : List α}
    (hpref : ListPrefix u w) (hlt : u.length < w.length) :
    ListPrefix (u ++ [w[u.length]]) w := by
  rcases hpref with ⟨r, rfl⟩
  cases r with
  | nil => simp at hlt
  | cons a rs =>
    refine ⟨rs, ?_⟩
    have ha : (u ++ a :: rs)[u.length] = a := by
      rw [List.getElem_append_right (Nat.le_refl _)]
      simp
    rw [ha]
    simp [List.append_assoc]

/-- Generic König's Lemma for trees over any finite alphabet `α`. -/
theorem konig_lemma {α : Type} (elems : List α) (hfull : ∀ a : α, a ∈ elems)
    (T : List α → Prop)
    (hdown : ∀ u v, ListPrefix u v → T v → T u)
    (hinf : ∀ L, ∃ w, w.length = L ∧ T w) :
    ∃ x : Nat → α, ∀ L, T (takeSeq x L) := by
  let hasInf (u : List α) : Prop :=
    ∀ L, u.length ≤ L → ∃ w, w.length = L ∧ ListPrefix u w ∧ T w
  have hInf_nil : hasInf [] := by
    intro L _
    rcases hinf L with ⟨w, hwl, hwt⟩
    exact ⟨w, hwl, ⟨w, rfl⟩, hwt⟩
  have hstep : ∀ u, hasInf u → ∃ a, hasInf (u ++ [a]) := by
    intro u hu
    apply Classical.byContradiction
    intro hno
    have hall : ∀ a : α, ∃ L, (u ++ [a]).length ≤ L ∧
        ∀ w, L ≤ w.length → ListPrefix (u ++ [a]) w → ¬ T w := by
      intro a
      have hna : ¬ hasInf (u ++ [a]) := fun h => hno ⟨a, h⟩
      rcases Classical.not_forall.mp hna with ⟨L, hL⟩
      rcases Classical.not_imp.mp hL with ⟨hLge, hnoW⟩
      refine ⟨L, hLge, fun w hLw hpref hTw => ?_⟩
      have htake_len : (w.take L).length = L := by simp [List.length_take, hLw]
      have htake_T : T (w.take L) := hdown _ _ (list_prefix_take w L) hTw
      have htake_pref : ListPrefix (u ++ [a]) (w.take L) := by
        rcases hpref with ⟨r, rfl⟩
        refine ⟨r.take (L - (u ++ [a]).length), ?_⟩
        rw [List.take_append, List.take_of_length_le hLge]
      exact hnoW ⟨w.take L, htake_len, htake_pref, htake_T⟩
    have hbound : ∀ (l : List α), ∃ M, ∀ a ∈ l, ∀ w, M ≤ w.length →
        ListPrefix (u ++ [a]) w → ¬ T w := by
      intro l
      induction l with
      | nil => exact ⟨0, fun _ h => nomatch h⟩
      | cons b bs ih =>
        rcases hall b with ⟨Lb, _, hLb⟩
        rcases ih with ⟨Mbs, hMbs⟩
        refine ⟨max Lb Mbs, fun a ha w hMw hpref hTw => ?_⟩
        cases ha with
        | head => exact hLb w (Nat.le_trans (Nat.le_max_left _ _) hMw) hpref hTw
        | tail _ hmem => exact hMbs a hmem w (Nat.le_trans (Nat.le_max_right _ _) hMw) hpref hTw
    rcases hbound elems with ⟨M, hM⟩
    let M' := max M (u.length + 1)
    rcases hu M' (by omega) with ⟨w, hwl, hpref, hTw⟩
    have hlt : u.length < w.length := by omega
    have hpref1 := listPrefix_extend_one hpref hlt
    exact hM (w[u.length]) (hfull _) w (by omega) hpref1 hTw
  let build : (n : Nat) → { u : List α // u.length = n ∧ hasInf u } :=
    Nat.rec ⟨[], rfl, hInf_nil⟩ fun _ prev =>
      let a := Classical.choose (hstep prev.1 prev.2.2)
      let ha := Classical.choose_spec (hstep prev.1 prev.2.2)
      ⟨prev.1 ++ [a], by simp [prev.2.1], ha⟩
  let x : Nat → α := fun n =>
    Classical.choose (hstep (build n).1 (build n).2.2)
  have htake : ∀ n, takeSeq x n = (build n).1 := by
    intro n
    induction n with
    | zero => rfl
    | succ k ih =>
      simp only [takeSeq, ih]
      rfl
  refine ⟨x, fun L => ?_⟩
  rw [htake L]
  have hinfL := (build L).2.2 L (Nat.le_of_eq (build L).2.1)
  rcases hinfL with ⟨w, _, hpref, hTw⟩
  exact hdown _ _ hpref hTw

/-! ### Binary string enumeration and tree pruning -/

def allBinStrs : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 =>
    let prev := allBinStrs n
    prev.map (fun w => false :: w) ++ prev.map (fun w => true :: w)

theorem allBinStrs_length (L : Nat) (w : List Bool) (hw : w ∈ allBinStrs L) :
    w.length = L := by
  induction L generalizing w with
  | zero =>
    simp [allBinStrs] at hw
    rw [hw]; rfl
  | succ k ih =>
    simp only [allBinStrs, List.mem_append, List.mem_map] at hw
    rcases hw with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
    · simp [ih u hu]
    · simp [ih u hu]

theorem mem_allBinStrs (L : Nat) (w : List Bool) (hw : w.length = L) :
    w ∈ allBinStrs L := by
  induction L generalizing w with
  | zero =>
    cases w with
    | nil => simp [allBinStrs]
    | cons _ _ => simp at hw
  | succ k ih =>
    cases w with
    | nil => simp at hw
    | cons b bs =>
      simp only [List.length_cons, Nat.succ.injEq] at hw
      simp only [allBinStrs, List.mem_append, List.mem_map]
      cases b
      · left; exact ⟨bs, ih bs hw, rfl⟩
      · right; exact ⟨bs, ih bs hw, rfl⟩

/-- Check whether `v` avoids all excluded binary strings `decodeBinStr (t n)` for `n < L`. -/
def avoidsUpTo (t : Baire) (L : Nat) (v : List Bool) : Bool :=
  match L with
  | 0 => true
  | k + 1 => !(isPrefixBoolDec (decodeBinStr (t k)) v) && avoidsUpTo t k v

theorem avoidsUpTo_iff (t : Baire) (L : Nat) (v : List Bool) :
    avoidsUpTo t L v = true ↔ ∀ n < L, ¬ ListPrefix (decodeBinStr (t n)) v := by
  induction L with
  | zero =>
    simp [avoidsUpTo]
  | succ k ih =>
    simp only [avoidsUpTo, Bool.and_eq_true, Bool.not_eq_true', ih]
    constructor
    · rintro ⟨hk, hlt⟩ n hn
      by_cases hnk : n = k
      · subst hnk
        intro hp
        have htrue := (isPrefixBoolDec_iff _ _).mpr hp
        rw [hk] at htrue; cases htrue
      · exact hlt n (by omega)
    · intro hall
      refine ⟨?_, fun n hn => hall n (Nat.lt_succ_of_lt hn)⟩
      cases h : isPrefixBoolDec (decodeBinStr (t k)) v
      · rfl
      · exfalso
        exact hall k (Nat.lt_succ_self k) ((isPrefixBoolDec_iff _ _).mp h)

/-- `survivesAt t u L` checks whether `u` has an extension `u ++ r` (`|r| = L`)
    avoiding all excluded strings `t 0, ..., t (L - 1)`. -/
def survivesAt (t : Baire) (u : List Bool) (L : Nat) : Bool :=
  (allBinStrs L).any (fun r => avoidsUpTo t L (u ++ r))

theorem survivesAt_iff (t : Baire) (u : List Bool) (L : Nat) :
    survivesAt t u L = true ↔
      ∃ r : List Bool, r.length = L ∧ ∀ n < L, ¬ ListPrefix (decodeBinStr (t n)) (u ++ r) := by
  simp only [survivesAt, List.any_eq_true, avoidsUpTo_iff]
  constructor
  · rintro ⟨r, hr, hav⟩
    exact ⟨r, allBinStrs_length L r hr, hav⟩
  · rintro ⟨r, hlen, hav⟩
    exact ⟨r, mem_allBinStrs L r hlen, hav⟩

theorem survivesAt_mono {t : Baire} {u : List Bool} {L1 L2 : Nat}
    (h12 : L1 ≤ L2) (h2 : survivesAt t u L2 = true) : survivesAt t u L1 = true := by
  rw [survivesAt_iff] at h2 ⊢
  rcases h2 with ⟨r, hlen, hav⟩
  refine ⟨r.take L1, by simp [List.length_take, hlen, h12], fun n hn hp => ?_⟩
  apply hav n (Nat.lt_of_lt_of_le hn h12)
  have hpref : ListPrefix (u ++ r.take L1) (u ++ r) := by
    refine ⟨r.drop L1, ?_⟩
    rw [List.append_assoc, List.take_append_drop]
  exact listPrefix_trans hp hpref

/-- `inPruned t u` means `u` extends to an infinite path in `inClosedCantor t`. -/
def inPruned (t : Baire) (u : List Bool) : Prop :=
  ∃ x : Cantor, isPrefixBool u x ∧ inClosedCantor t x

theorem inPruned_iff_forall_survivesAt (t : Baire) (u : List Bool) :
    inPruned t u ↔ ∀ L, survivesAt t u L = true := by
  constructor
  · rintro ⟨x, hpref, hcl⟩ L
    rw [survivesAt_iff]
    let r : List Bool := (takeCantor x (u.length + L)).drop u.length
    have hur : u ++ r = takeCantor x (u.length + L) := by
      have hu_eq : takeCantor x u.length = u := by
        apply List.ext_getElem
        · rw [takeCantor_length]
        · intro i h1 h2
          rw [takeCantor_get x u.length i h1, hpref i h2]
      have htake_u : (takeCantor x (u.length + L)).take u.length = u := by
        rw [← hu_eq]
        apply List.ext_getElem
        · simp [List.length_take, takeCantor_length]
        · intro i h1 h2
          simp only [List.getElem_take]
          rw [takeCantor_get, takeCantor_get]
      calc u ++ r = (takeCantor x (u.length + L)).take u.length ++
                    (takeCantor x (u.length + L)).drop u.length := by rw [htake_u]
        _ = takeCantor x (u.length + L) := List.take_append_drop _ _
    refine ⟨r, by simp [r, List.length_drop, takeCantor_length], fun n _ hp => ?_⟩
    rw [hur] at hp
    have hlen : (decodeBinStr (t n)).length ≤ u.length + L := by
      have h1 := listPrefix_length hp
      rw [takeCantor_length] at h1
      exact h1
    exact hcl n ((listPrefix_takeCantor_iff _ x (u.length + L) hlen).mp hp)
  · intro hall
    let T : List Bool → Prop :=
      fun r => ∀ n < r.length, ¬ ListPrefix (decodeBinStr (t n)) (u ++ r)
    have hdown : ∀ r1 r2, ListPrefix r1 r2 → T r2 → T r1 := by
      intro r1 r2 h12 h2 n hn hp
      have hlen12 := listPrefix_length h12
      apply h2 n (Nat.lt_of_lt_of_le hn hlen12)
      rcases h12 with ⟨s, rfl⟩
      exact listPrefix_trans hp ⟨s, List.append_assoc u r1 s⟩
    have hinf : ∀ L, ∃ r, r.length = L ∧ T r := by
      intro L
      rcases (survivesAt_iff t u L).mp (hall L) with ⟨r, hlen, hav⟩
      exact ⟨r, hlen, fun n hn => hav n (by rw [← hlen]; exact hn)⟩
    rcases konig_lemma [false, true] (fun b => by cases b <;> simp) T hdown hinf with ⟨y, hy⟩
    let x : Cantor := fun i => if h : i < u.length then u[i] else y (i - u.length)
    refine ⟨x, ?_, ?_⟩
    · intro i hi
      simp [x, hi]
    · intro n hpref
      let L := max (n + 1) (decodeBinStr (t n)).length
      have hTL := hy L
      have htake_eq : u ++ takeSeq y L = takeCantor x (u.length + L) := by
        apply List.ext_getElem
        · simp [takeSeq_length, takeCantor_length]
        · intro i h1 h2
          rw [takeCantor_get x (u.length + L) i h2]
          by_cases hiu : i < u.length
          · rw [List.getElem_append_left hiu]
            simp [x, hiu]
          · rw [List.getElem_append_right (Nat.le_of_not_lt hiu)]
            rw [takeSeq_get]
            simp [x, hiu]
      have hlen : (decodeBinStr (t n)).length ≤ u.length + L := by omega
      have hlp := (listPrefix_takeCantor_iff (decodeBinStr (t n)) x (u.length + L) hlen).mpr hpref
      rw [← htake_eq] at hlp
      exact hTL n (by rw [takeSeq_length]; omega) hlp

/-- `pruneLimit t` is the characteristic function of `inPruned t` (encoded via `encodeBinStr`). -/
noncomputable def pruneChar (t : Baire) : Baire :=
  fun m => if Classical.propDecidable (inPruned t (decodeBinStr m)) |>.decide then 1 else 0

/-- `survivesAt` depends only on `t ↾ L`, so the pruning sequence is continuous in `t`. -/
def avoidsUpToPrefix (p : List Nat) (v : List Bool) : Bool :=
  match p with
  | [] => true
  | c :: cs => !(isPrefixBoolDec (decodeBinStr c) v) && avoidsUpToPrefix cs v

theorem avoidsUpToPrefix_takeBaire (t : Baire) (L : Nat) (v : List Bool) :
    avoidsUpToPrefix (takeBaire t L) v = avoidsUpTo t L v := by
  induction L with
  | zero => rfl
  | succ k ih =>
    simp only [takeBaire, avoidsUpTo]
    have happ : ∀ (p q : List Nat),
        avoidsUpToPrefix (p ++ q) v = (avoidsUpToPrefix p v && avoidsUpToPrefix q v) := by
      intro p q
      induction p with
      | nil => simp [avoidsUpToPrefix]
      | cons a as iha => simp [avoidsUpToPrefix, iha, Bool.and_assoc]
    rw [happ, ih]
    simp [avoidsUpToPrefix, Bool.and_comm]

def pruneStep (k : Nat) (p : List Nat) : Option Nat :=
  let (s, m) := unpair k
  if s ≤ p.length then
    let u := decodeBinStr m
    let ok := (allBinStrs s).any (fun r => avoidsUpToPrefix (p.take s) (u ++ r))
    some (if ok then 1 else 0)
  else
    none

def pruneContFun : ContFun where
  step := pruneStep
  mono := by
    intro k p1 p2 y hpref h1
    simp only [pruneStep] at h1 ⊢
    split at h1
    · rename_i hle
      have hle2 : (unpair k).1 ≤ p2.length := Nat.le_trans hle (listPrefix_length hpref)
      simp only [hle2, ↓reduceIte]
      rcases hpref with ⟨r, rfl⟩
      have htake : (p1 ++ r).take (unpair k).1 = p1.take (unpair k).1 := by
        rw [List.take_append]
        have hsub : (unpair k).1 - p1.length = 0 := by omega
        simp [hsub]
      rw [htake]
      exact h1
    · cases h1

theorem pruneContFun_eval (t : Baire) :
    evalFun pruneContFun t (encodeSeqBaire fun s m => if survivesAt t (decodeBinStr m) s then 1 else 0) := by
  intro k
  refine ⟨(unpair k).1, ?_⟩
  simp only [pruneContFun, pruneStep, takeBaire_length, Nat.le_refl, ↓reduceIte,
    encodeSeqBaire, survivesAt]
  have htake : (takeBaire t (unpair k).1).take (unpair k).1 = takeBaire t (unpair k).1 := by
    rw [List.take_of_length_le]; rw [takeBaire_length]; exact Nat.le_refl _
  rw [htake]
  have hfn : (fun r => avoidsUpToPrefix (takeBaire t (unpair k).1) (decodeBinStr (unpair k).2 ++ r)) =
      (fun r => avoidsUpTo t (unpair k).1 (decodeBinStr (unpair k).2 ++ r)) := by
    funext r
    exact avoidsUpToPrefix_takeBaire t (unpair k).1 (decodeBinStr (unpair k).2 ++ r)
  rw [hfn]
  rfl

theorem prune_lim (t : Baire) :
    Lim (encodeSeqBaire fun s m => if survivesAt t (decodeBinStr m) s then 1 else 0) (pruneChar t) := by
  intro m
  by_cases h : inPruned t (decodeBinStr m)
  · refine ⟨0, fun s _ => ?_⟩
    rw [decode_encodeSeqBaire]
    have hs := (inPruned_iff_forall_survivesAt t (decodeBinStr m)).mp h s
    simp [hs, pruneChar, h]
  · have hnot : ∃ s0, survivesAt t (decodeBinStr m) s0 = false := by
      have h1 : ¬ ∀ L, survivesAt t (decodeBinStr m) L = true :=
        fun hall => h ((inPruned_iff_forall_survivesAt t (decodeBinStr m)).mpr hall)
      rcases Classical.not_forall.mp h1 with ⟨s0, hs0⟩
      cases hb : survivesAt t (decodeBinStr m) s0
      · exact ⟨s0, hb⟩
      · exact absurd hb hs0
    rcases hnot with ⟨s0, hs0⟩
    refine ⟨s0, fun s hs => ?_⟩
    rw [decode_encodeSeqBaire]
    have hfalse : survivesAt t (decodeBinStr m) s = false := by
      cases hb : survivesAt t (decodeBinStr m) s
      · rfl
      · have htrue := survivesAt_mono hs hb
        rw [hs0] at htrue; cases htrue
    simp [hfalse, pruneChar, h]

theorem pruneChar_eq_one_iff (t : Baire) (u : List Bool) :
    pruneChar t (encodeBinStr u) = 1 ↔ inPruned t u := by
  unfold pruneChar
  rw [decode_encodeBinStr]
  by_cases h : inPruned t u <;> simp [h]

/-! ## Section 4: `ContFun` Combinators and Lemma 1 (`wList * wList` -> `lim * wList`) -/

def firstHitAux (f : Nat → Option Nat) : Nat → Option Nat
  | 0 => none
  | n + 1 =>
    match firstHitAux f n with
    | some y => some y
    | none => f n

theorem firstHitAux_mono (f : Nat → Option Nat) {n1 n2 y : Nat}
    (h12 : n1 ≤ n2) (h1 : firstHitAux f n1 = some y) : firstHitAux f n2 = some y := by
  induction h12 with
  | refl => exact h1
  | step _ ih =>
    simp only [firstHitAux, ih]

theorem firstHitAux_eq_some_of_exists (f : Nat → Option Nat) {k y : Nat}
    (hk : f k = some y) : ∃ y', firstHitAux f (k + 1) = some y' := by
  simp only [firstHitAux]
  cases h : firstHitAux f k with
  | some y' => exact ⟨y', rfl⟩
  | none => exact ⟨y, hk⟩

theorem firstHitAux_sound (f : Nat → Option Nat) {n y : Nat}
    (h : firstHitAux f n = some y) : ∃ k < n, f k = some y := by
  induction n with
  | zero => cases h
  | succ m ih =>
    simp only [firstHitAux] at h
    cases hm : firstHitAux f m with
    | some y' =>
      rw [hm] at h
      injection h with heq
      subst heq
      rcases ih hm with ⟨k, hk, hfk⟩
      exact ⟨k, Nat.lt_succ_of_lt hk, hfk⟩
    | none =>
      rw [hm] at h
      exact ⟨m, Nat.lt_succ_self m, h⟩

theorem firstHitAux_congr {f g : Nat → Option Nat} {n : Nat}
    (h : ∀ k < n, f k = g k) : firstHitAux f n = firstHitAux g n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [firstHitAux, ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), h m (Nat.lt_succ_self m)]

/-- General monotone `ContFun` constructor from any prefix-based `trial : Nat → List Nat → Option Nat`. -/
def mkContFun (trial : Nat → List Nat → Option Nat) : ContFun where
  step := fun m u => firstHitAux (fun k => trial m (u.take k)) (u.length + 1)
  mono := by
    intro m u1 u2 y hpref h1
    have hlen : u1.length ≤ u2.length := listPrefix_length hpref
    have hcongr : firstHitAux (fun k => trial m (u1.take k)) (u1.length + 1) =
        firstHitAux (fun k => trial m (u2.take k)) (u1.length + 1) := by
      apply firstHitAux_congr
      intro k hk
      rcases hpref with ⟨r, rfl⟩
      have htake : (u1 ++ r).take k = u1.take k := by
        rw [List.take_append]
        have hsub : k - u1.length = 0 := by omega
        simp [hsub]
      rw [htake]
    rw [hcongr] at h1
    exact firstHitAux_mono _ (Nat.succ_le_succ hlen) h1

theorem mkContFun_eval {trial : Nat → List Nat → Option Nat} {x y : Baire}
    (hsound : ∀ m k v, trial m (takeBaire x k) = some v → v = y m)
    (hcomp : ∀ m, ∃ k, trial m (takeBaire x k) = some (y m)) :
    evalFun (mkContFun trial) x y := by
  intro m
  rcases hcomp m with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  simp only [mkContFun, takeBaire_length]
  have htake_eq : ∀ j < k + 1, (takeBaire x k).take j = takeBaire x j := by
    intro j hj
    apply List.ext_getElem
    · simp [List.length_take, takeBaire_length]; omega
    · intro i h1 h2
      simp only [List.getElem_take]
      rw [takeBaire_get, takeBaire_get]
  have hcongr : firstHitAux (fun j => trial m ((takeBaire x k).take j)) (k + 1) =
      firstHitAux (fun j => trial m (takeBaire x j)) (k + 1) := by
    apply firstHitAux_congr
    intro j hj
    rw [htake_eq j hj]
  rw [hcongr]
  rcases firstHitAux_eq_some_of_exists (fun j => trial m (takeBaire x j)) hk with ⟨v, hv⟩
  rcases firstHitAux_sound (fun j => trial m (takeBaire x j)) hv with ⟨j, _, hj⟩
  have hvy := hsound m j v hj
  rw [hv, hvy]

/-- Composition of two `ContFun`s. -/
def evalPrefixLoop (F : ContFun) (u : List Nat) : Nat → Option (List Nat)
  | 0 => some []
  | k + 1 =>
    match evalPrefixLoop F u k, F.step k u with
    | some acc, some y => some (acc ++ [y])
    | _, _ => none

theorem evalPrefixLoop_takeBaire {F : ContFun} {x y : Baire} (hF : evalFun F x y) (k : Nat) :
    ∃ L, evalPrefixLoop F (takeBaire x L) k = some (takeBaire y k) := by
  induction k with
  | zero => exact ⟨0, rfl⟩
  | succ m ih =>
    rcases ih with ⟨L1, hL1⟩
    rcases hF m with ⟨L2, hL2⟩
    let L := max L1 L2
    have hL1_mono : ∀ (j : Nat) {u1 u2 : List Nat} {res : List Nat},
        ListPrefix u1 u2 → evalPrefixLoop F u1 j = some res → evalPrefixLoop F u2 j = some res := by
      intro j
      induction j with
      | zero => intro _ _ _ _ h; exact h
      | succ r ihr =>
        intro u1 u2 res hp hr
        simp only [evalPrefixLoop] at hr ⊢
        cases h1 : evalPrefixLoop F u1 r with
        | none => rw [h1] at hr; cases hr
        | some acc =>
          rw [h1] at hr
          cases h2 : F.step r u1 with
          | none => rw [h2] at hr; cases hr
          | some v =>
            rw [h2] at hr
            rw [ihr hp h1, F.mono r u1 u2 v hp h2]
            exact hr
    refine ⟨L, ?_⟩
    simp only [evalPrefixLoop, takeBaire]
    rw [hL1_mono m (takeBaire_prefix (Nat.le_max_left L1 L2)) hL1]
    rw [F.mono m _ _ _ (takeBaire_prefix (Nat.le_max_right L1 L2)) hL2]

theorem evalPrefixLoop_sound {F : ContFun} {x y : Baire} (hF : evalFun F x y)
    {L k : Nat} {res : List Nat} (h : evalPrefixLoop F (takeBaire x L) k = some res) :
    res = takeBaire y k := by
  induction k generalizing res with
  | zero =>
    simp only [evalPrefixLoop] at h
    injection h with heq; exact heq.symm
  | succ m ih =>
    simp only [evalPrefixLoop] at h
    cases h1 : evalPrefixLoop F (takeBaire x L) m with
    | none => rw [h1] at h; cases h
    | some acc =>
      rw [h1] at h
      cases h2 : F.step m (takeBaire x L) with
      | none => rw [h2] at h; cases h
      | some v =>
        rw [h2] at h
        injection h with heq
        subst heq
        have hacc := ih h1
        rcases hF m with ⟨L2, hL2⟩
        have hm1 := F.mono m _ _ _ (takeBaire_prefix (Nat.le_max_left L L2)) h2
        have hm2 := F.mono m _ _ _ (takeBaire_prefix (Nat.le_max_right L L2)) hL2
        rw [hm1] at hm2
        injection hm2 with hv
        rw [hacc, hv]; rfl

def compContFun (G F : ContFun) : ContFun :=
  mkContFun fun m u =>
    firstHitAux (fun k =>
      match evalPrefixLoop F u k with
      | some pref => G.step m pref
      | none => none) (u.length + 1)

theorem compContFun_eval {G F : ContFun} {x y z : Baire}
    (hF : evalFun F x y) (hG : evalFun G y z) :
    evalFun (compContFun G F) x z := by
  apply mkContFun_eval
  · intro m L v hv
    rcases firstHitAux_sound _ hv with ⟨k, _, hk⟩
    cases he : evalPrefixLoop F (takeBaire x L) k with
    | none => rw [he] at hk; cases hk
    | some pref =>
      rw [he] at hk
      have hpref := evalPrefixLoop_sound hF he
      rw [hpref] at hk
      rcases hG m with ⟨K2, hK2⟩
      have hm1 := G.mono m _ _ _ (takeBaire_prefix (Nat.le_max_left k K2)) hk
      have hm2 := G.mono m _ _ _ (takeBaire_prefix (Nat.le_max_right k K2)) hK2
      rw [hm1] at hm2
      injection hm2
  · intro m
    rcases hG m with ⟨K, hK⟩
    rcases evalPrefixLoop_takeBaire hF K with ⟨L, hL⟩
    let M := max K L
    refine ⟨M, ?_⟩
    have hprefM : evalPrefixLoop F (takeBaire x M) K = some (takeBaire y K) := by
      have hmono : ∀ (j : Nat) {u1 u2 : List Nat} {res : List Nat},
          ListPrefix u1 u2 → evalPrefixLoop F u1 j = some res → evalPrefixLoop F u2 j = some res := by
        intro j
        induction j with
        | zero => intro _ _ _ _ h; exact h
        | succ r ihr =>
          intro u1 u2 res hp hr
          simp only [evalPrefixLoop] at hr ⊢
          cases h1 : evalPrefixLoop F u1 r with
          | none => rw [h1] at hr; cases hr
          | some acc =>
            rw [h1] at hr
            cases h2 : F.step r u1 with
            | none => rw [h2] at hr; cases hr
            | some v =>
              rw [h2] at hr
              rw [ihr hp h1, F.mono r u1 u2 v hp h2]
              exact hr
      exact hmono K (takeBaire_prefix (Nat.le_max_right K L)) hL
    let fn : Nat → Option Nat := fun k =>
      match evalPrefixLoop F (takeBaire x M) k with
      | some pref => G.step m pref
      | none => none
    have hK_hit : fn K = some (z m) := by
      simp only [fn, hprefM]; exact hK
    rcases firstHitAux_eq_some_of_exists fn hK_hit with ⟨v, hv⟩
    have hvM := firstHitAux_mono fn (by rw [takeBaire_length]; omega : K + 1 ≤ (takeBaire x M).length + 1) hv
    rcases firstHitAux_sound fn hvM with ⟨k', _, hk'⟩
    simp only [fn] at hk'
    cases he : evalPrefixLoop F (takeBaire x M) k' with
    | none => rw [he] at hk'; cases hk'
    | some pref =>
      rw [he] at hk'
      have hpref := evalPrefixLoop_sound hF he
      rw [hpref] at hk'
      have hm1 := G.mono m _ _ _ (takeBaire_prefix (Nat.le_max_left k' K)) hk'
      have hm2 := G.mono m _ _ _ (takeBaire_prefix (Nat.le_max_right k' K)) hK
      rw [hm1] at hm2
      injection hm2 with heqv
      rw [hvM, heqv]

/-! ### Helper: finite tuples of binary strings and encoding a finite listing prefix -/

def allTuples (k L : Nat) : List (List (List Bool)) :=
  match k with
  | 0 => [[]]
  | k' + 1 =>
    (allBinStrs L).flatMap fun w => (allTuples k' L).map fun ws => w :: ws

theorem allTuples_spec (k L : Nat) (ws : List (List Bool)) :
    ws ∈ allTuples k L ↔ ws.length = k ∧ ∀ w ∈ ws, w.length = L := by
  induction k generalizing ws with
  | zero =>
    simp only [allTuples, List.mem_singleton]
    constructor
    · rintro rfl; exact ⟨rfl, fun _ h => nomatch h⟩
    · rintro ⟨hlen, _⟩
      cases ws with
      | nil => rfl
      | cons _ _ => simp at hlen
  | succ k' ih =>
    simp only [allTuples, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨w, hw, ws', hws', rfl⟩
      have ⟨hlen, hall⟩ := (ih ws').mp hws'
      refine ⟨by simp [hlen], fun u hu => ?_⟩
      cases hu with
      | head => exact allBinStrs_length L w hw
      | tail _ hm => exact hall u hm
    · rintro ⟨hlen, hall⟩
      cases ws with
      | nil => simp at hlen
      | cons w ws' =>
        simp only [List.length_cons, Nat.succ.injEq] at hlen
        refine ⟨w, mem_allBinStrs L w (hall w (List.mem_cons_self ..)), ws', ?_, rfl⟩
        exact (ih ws').mpr ⟨hlen, fun u hu => hall u (List.mem_cons_of_mem _ hu)⟩

/-- Build a `List Nat` of length `L` from a tuple `ws` of binary strings (for `k < L`,
    entry `k` is `1` if `ws[i][n] = true` else `0`, where `(i, n) = unpair k`). -/
def buildCantorSeqPrefix (ws : List (List Bool)) (L : Nat) : List Nat :=
  (List.range L).map fun k =>
    let (i, n) := unpair k
    match ws[i]? with
    | some w => match w[n]? with | some true => 1 | _ => 0
    | none => 0

theorem buildCantorSeqPrefix_eq_takeBaire {ws : List (List Bool)} {L : Nat}
    {q : Nat → Cantor}
    (hws_len : L ≤ ws.length)
    (hws_pref : ∀ i (_hi : i < L), (hi' : i < ws.length) →
      (ws[i]'hi').length = L ∧ isPrefixBool (ws[i]'hi') (q i)) :
    buildCantorSeqPrefix ws L = takeBaire (encodeCantorSeq q) L := by
  apply List.ext_getElem
  · simp [buildCantorSeqPrefix, takeBaire_length]
  · intro k h1 h2
    simp only [buildCantorSeqPrefix, List.getElem_map, List.getElem_range]
    rw [takeBaire_get]
    simp only [encodeCantorSeq]
    have hkL : k < L := by rw [takeBaire_length] at h2; exact h2
    have hiL : (unpair k).1 < L := Nat.lt_of_le_of_lt (unpair_fst_le k) hkL
    have hnL : (unpair k).2 < L := Nat.lt_of_le_of_lt (unpair_snd_le k) hkL
    have hi_ws : (unpair k).1 < ws.length := Nat.lt_of_lt_of_le hiL hws_len
    have ⟨hwlen, hwpref⟩ := hws_pref (unpair k).1 hiL hi_ws
    have hn_w : (unpair k).2 < (ws[(unpair k).1]'hi_ws).length := by rw [hwlen]; exact hnL
    rw [List.getElem?_eq_getElem hi_ws]
    simp only
    rw [List.getElem?_eq_getElem hn_w]
    have hbit := hwpref (unpair k).2 hn_w
    rw [hbit]
    cases q (unpair k).1 (unpair k).2 <;> rfl

/-- Extract the prefix of `x`, `v1`, `v2` from a prefix `u` of `pairBaire x (pairBaire v1 v2)`. -/
def buildTriplePrefix (u : List Nat) (qPref : List Nat) (M : Nat) : List Nat :=
  (List.range M).map fun n =>
    if n % 2 == 0 then
      (u[n]?).getD 0
    else
      let k := n / 2
      if k % 2 == 0 then
        (u[n]?).getD 0
      else
        (qPref[k / 2]?).getD 0

theorem buildTriplePrefix_eq_takeBaire (x v1 v2 : Baire) {L M : Nat} (hML : M ≤ L) :
    buildTriplePrefix (takeBaire (pairBaire x (pairBaire v1 v2)) L) (takeBaire v2 M) M =
      takeBaire (pairBaire x (pairBaire v1 v2)) M := by
  apply List.ext_getElem
  · simp [buildTriplePrefix, takeBaire_length]
  · intro n h1 h2
    simp only [buildTriplePrefix, List.getElem_map, List.getElem_range]
    rw [takeBaire_get]
    have hnM : n < M := by rw [takeBaire_length] at h2; exact h2
    have hnL : n < L := Nat.lt_of_lt_of_le hnM hML
    have hnL' : n < (takeBaire (pairBaire x (pairBaire v1 v2)) L).length := by
      rw [takeBaire_length]; exact hnL
    by_cases hpar : n % 2 == 0
    · simp only [hpar, ↓reduceIte]
      rw [List.getElem?_eq_getElem hnL']
      simp only [Option.getD_some]
      rw [takeBaire_get]
    · simp only [hpar, Bool.false_eq_true, ↓reduceIte]
      by_cases hpar2 : (n / 2) % 2 == 0
      · simp only [hpar2, ↓reduceIte]
        rw [List.getElem?_eq_getElem hnL']
        simp only [Option.getD_some]
        rw [takeBaire_get]
      · simp only [hpar2, Bool.false_eq_true, ↓reduceIte]
        have hidx : (n / 2) / 2 < (takeBaire v2 M).length := by
          rw [takeBaire_length]; omega
        rw [List.getElem?_eq_getElem hidx]
        simp only [Option.getD_some]
        rw [takeBaire_get]
        simp only [pairBaire, hpar, hpar2, Bool.false_eq_true, ↓reduceIte]

theorem buildTriplePrefix_swap_v2 (x v1 v2 v2' : Baire) {L M : Nat} (hML : M ≤ L) :
    buildTriplePrefix (takeBaire (pairBaire x (pairBaire v1 v2)) L) (takeBaire v2' M) M =
      takeBaire (pairBaire x (pairBaire v1 v2')) M := by
  apply List.ext_getElem
  · simp [buildTriplePrefix, takeBaire_length]
  · intro n h1 h2
    simp only [buildTriplePrefix, List.getElem_map, List.getElem_range]
    rw [takeBaire_get]
    have hnM : n < M := by rw [takeBaire_length] at h2; exact h2
    have hnL : n < L := Nat.lt_of_lt_of_le hnM hML
    have hnL' : n < (takeBaire (pairBaire x (pairBaire v1 v2)) L).length := by
      rw [takeBaire_length]; exact hnL
    by_cases hpar : n % 2 == 0
    · simp only [hpar, ↓reduceIte]
      rw [List.getElem?_eq_getElem hnL']
      simp only [Option.getD_some]
      rw [takeBaire_get]
      simp [pairBaire, hpar]
    · simp only [hpar, Bool.false_eq_true, ↓reduceIte]
      by_cases hpar2 : (n / 2) % 2 == 0
      · simp only [hpar2, ↓reduceIte]
        rw [List.getElem?_eq_getElem hnL']
        simp only [Option.getD_some]
        rw [takeBaire_get]
        simp [pairBaire, hpar, hpar2]
      · simp only [hpar2, Bool.false_eq_true, ↓reduceIte]
        have hidx : (n / 2) / 2 < (takeBaire v2' M).length := by
          rw [takeBaire_length]; omega
        rw [List.getElem?_eq_getElem hidx]
        simp only [Option.getD_some]
        rw [takeBaire_get]
        simp [pairBaire, hpar, hpar2]

/-- Extend a finite tuple of elements of `inClosedCantor t` to a full listing in `wListCantor t`. -/
theorem extend_tuple_to_wList {t : Baire} (hdom : dom wListCantor t)
    (ws : List (List Bool)) (hws : ∀ w ∈ ws, inPruned t w) :
    ∃ r : Nat → Cantor,
      wListCantor t (encodeCantorSeq r) ∧
      ∀ i (hi : i < ws.length), isPrefixBool (ws[i]'hi) (r i) := by
  rcases hdom with ⟨q0, hne, ⟨e, he⟩, _⟩
  let pick : (i : Nat) → Cantor := fun i =>
    if hi : i < ws.length then
      Classical.choose (hws (ws[i]'hi) (List.getElem_mem hi))
    else
      e (i - ws.length)
  refine ⟨pick, ⟨hne, ⟨e, he⟩, ?_⟩, ?_⟩
  · intro x
    constructor
    · intro hx
      rcases (he x).mp hx with ⟨j, rfl⟩
      refine ⟨ws.length + j, ?_⟩
      funext n
      rw [decode_encodeCantorSeq]
      have hnot : ¬ (ws.length + j < ws.length) := by omega
      simp [pick, hnot]
    · rintro ⟨i, rfl⟩
      have hdec : decodeCantorSeq (encodeCantorSeq pick) i = pick i := by
        funext n; exact decode_encodeCantorSeq pick i n
      rw [hdec]
      by_cases hi : i < ws.length
      · simp only [pick, hi, ↓reduceDIte]
        exact (Classical.choose_spec (hws (ws[i]'hi) (List.getElem_mem hi))).2
      · simp only [pick, hi, ↓reduceDIte]
        exact (he (e (i - ws.length))).mpr ⟨i - ws.length, rfl⟩
  · intro i hi
    simp only [pick, hi, ↓reduceDIte]
    exact (Classical.choose_spec (hws (ws[i]'hi) (List.getElem_mem hi))).1

/-- Check whether `u` (a prefix of `pairBaire x (pairBaire v1 (pruneChar u2))`)
    confirms `w` is in `inPruned u2`: index `4 * encodeBinStr w + 3 < u.length` and equals `1`. -/
def checkPrunedInTriple (u : List Nat) (w : List Bool) : Bool :=
  let idx := 4 * encodeBinStr w + 3
  match u[idx]? with
  | some 1 => true
  | _ => false

theorem findSome_sound {α β : Type} {f : α → Option β} {l : List α} {b : β}
    (h : l.findSome? f = some b) : ∃ a ∈ l, f a = some b := by
  induction l with
  | nil => simp [List.findSome?] at h
  | cons x xs ih =>
    simp only [List.findSome?] at h
    cases hx : f x with
    | some y =>
      rw [hx] at h
      injection h with heq
      subst heq
      exact ⟨x, List.mem_cons_self .., hx⟩
    | none =>
      rw [hx] at h
      rcases ih h with ⟨a, ha, hfa⟩
      exact ⟨a, List.mem_cons_of_mem _ ha, hfa⟩

theorem findSome_exists_of_mem {α β : Type} {f : α → Option β} {l : List α} {a : α} {b : β}
    (ha : a ∈ l) (hfa : f a = some b) : ∃ b', l.findSome? f = some b' := by
  induction l with
  | nil => nomatch ha
  | cons x xs ih =>
    simp only [List.findSome?]
    cases hx : f x with
    | some y => exact ⟨y, rfl⟩
    | none =>
      cases ha with
      | head => rw [hfa] at hx; cases hx
      | tail _ hm => exact ih hm

theorem checkPrunedInTriple_sound {x v1 u2 : Baire} {L : Nat} {w : List Bool}
    (h : checkPrunedInTriple (takeBaire (pairBaire x (pairBaire v1 (pruneChar u2))) L) w = true) :
    inPruned u2 w := by
  simp only [checkPrunedInTriple] at h
  cases hget : (takeBaire (pairBaire x (pairBaire v1 (pruneChar u2))) L)[4 * encodeBinStr w + 3]? with
  | none => rw [hget] at h; cases h
  | some val =>
    rw [hget] at h
    cases val with
    | zero => cases h
    | succ val' =>
      cases val' with
      | zero =>
        have hlt : 4 * encodeBinStr w + 3 < (takeBaire (pairBaire x (pairBaire v1 (pruneChar u2))) L).length := by
          apply Classical.byContradiction
          intro hge
          rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hget
          cases hget
        rw [List.getElem?_eq_getElem hlt] at hget
        injection hget with heq
        rw [takeBaire_get] at heq
        have hval : pairBaire x (pairBaire v1 (pruneChar u2)) (4 * encodeBinStr w + 3) =
            pruneChar u2 (encodeBinStr w) := by
          simp only [pairBaire]
          have h1 : (4 * encodeBinStr w + 3) % 2 = 1 := by omega
          have h2 : (4 * encodeBinStr w + 3) / 2 = 2 * encodeBinStr w + 1 := by omega
          have h3 : (2 * encodeBinStr w + 1) % 2 = 1 := by omega
          have h4 : (2 * encodeBinStr w + 1) / 2 = encodeBinStr w := by omega
          simp [h1, h2, h3, h4]
        rw [hval] at heq
        exact (pruneChar_eq_one_iff u2 w).mp heq
      | succ _ => cases h

theorem checkPrunedInTriple_complete {x v1 u2 : Baire} {L : Nat} {w : List Bool}
    (hw : inPruned u2 w) (hL : 4 * encodeBinStr w + 3 < L) :
    checkPrunedInTriple (takeBaire (pairBaire x (pairBaire v1 (pruneChar u2))) L) w = true := by
  simp only [checkPrunedInTriple]
  have hlt : 4 * encodeBinStr w + 3 < (takeBaire (pairBaire x (pairBaire v1 (pruneChar u2))) L).length := by
    rw [takeBaire_length]; exact hL
  rw [List.getElem?_eq_getElem hlt, takeBaire_get]
  have hval : pairBaire x (pairBaire v1 (pruneChar u2)) (4 * encodeBinStr w + 3) =
      pruneChar u2 (encodeBinStr w) := by
    simp only [pairBaire]
    have h1 : (4 * encodeBinStr w + 3) % 2 = 1 := by omega
    have h2 : (4 * encodeBinStr w + 3) / 2 = 2 * encodeBinStr w + 1 := by omega
    have h3 : (2 * encodeBinStr w + 1) % 2 = 1 := by omega
    have h4 : (2 * encodeBinStr w + 1) / 2 = encodeBinStr w := by omega
    simp [h1, h2, h3, h4]
  rw [hval, (pruneChar_eq_one_iff u2 w).mpr hw]
  rfl

/-- **Lemma 1:** Every single-valued problem continuously Weihrauch reducible to
    `wList_{2^N, <= omega} * wList_{2^N, <= omega}` is continuously Weihrauch reducible to
    `lim * wList_{2^N, <= omega}`. -/
theorem single_valued_wList_star_wList_to_lim_star_wList {f : Problem}
    (hsv : SingleValued f)
    (hred : RedToCompProd f wListCantor wListCantor) :
    RedToCompProd f Lim wListCantor := by
  rcases hred with ⟨H1, H2, K, hspec⟩
  let H2' : ContFun := compContFun pruneContFun H2
  let K' : ContFun := mkContFun fun m u =>
    let L := u.length
    (List.range (L + 1)).findSome? fun M =>
      (allTuples M M).findSome? fun ws =>
        if ws.all (checkPrunedInTriple u) then
          let qPref := buildCantorSeqPrefix ws M
          K.step m (buildTriplePrefix u qPref M)
        else
          none
  refine ⟨H1, H2', K', fun x hdom => ?_⟩
  rcases hspec x hdom with ⟨u1, hH1, hdom1, hstep1⟩
  refine ⟨u1, hH1, hdom1, fun v1 hv1 => ?_⟩
  rcases hstep1 v1 hv1 with ⟨u2, hH2, hdom2, hstep2⟩
  let seq2 := encodeSeqBaire fun s m => if survivesAt u2 (decodeBinStr m) s then 1 else 0
  refine ⟨seq2, compContFun_eval hH2 (pruneContFun_eval u2), ⟨pruneChar u2, prune_lim u2⟩, ?_⟩
  intro v2 hv2
  have hv2_eq : v2 = pruneChar u2 := by
    funext m
    rcases hv2 m with ⟨s1, hs1⟩
    rcases prune_lim u2 m with ⟨s2, hs2⟩
    have h1 := hs1 (max s1 s2) (Nat.le_max_left _ _)
    have h2 := hs2 (max s1 s2) (Nat.le_max_right _ _)
    rw [← h1, h2]
  subst hv2_eq
  rcases hdom2 with ⟨r0, hr0⟩
  let r_seq : Nat → Cantor := fun i => decodeCantorSeq r0 i
  let r_canon : Baire := encodeCantorSeq r_seq
  have hr_canon : wListCantor u2 r_canon := by
    refine ⟨hr0.1, hr0.2.1, fun z => ?_⟩
    rw [hr0.2.2 z]
    constructor
    · rintro ⟨i, hi⟩
      refine ⟨i, ?_⟩
      funext n
      rw [decode_encodeCantorSeq]
      exact congrFun hi n
    · rintro ⟨i, hi⟩
      refine ⟨i, ?_⟩
      funext n
      have h1 := congrFun hi n
      rw [decode_encodeCantorSeq] at h1
      exact h1
  rcases hstep2 r_canon hr_canon with ⟨y, hKy, hfy⟩
  refine ⟨y, ?_, hfy⟩
  apply mkContFun_eval
  · intro m L v htrial
    simp only [takeBaire_length] at htrial
    rcases findSome_sound htrial with ⟨M, hM_mem, hM_hit⟩
    have hML : M ≤ L := by
      have hlt := List.mem_range.mp hM_mem
      omega
    rcases findSome_sound hM_hit with ⟨ws, hws_mem, hws_hit⟩
    split at hws_hit
    · rename_i hall
      have ⟨hws_len, hws_lens⟩ := (allTuples_spec M M ws).mp hws_mem
      have hws_pruned : ∀ w ∈ ws, inPruned u2 w := by
        intro w hw
        have hchk := List.all_eq_true.mp hall w hw
        exact checkPrunedInTriple_sound hchk
      rcases extend_tuple_to_wList ⟨r0, hr0⟩ ws hws_pruned with ⟨r, hr_wlist, hr_pref⟩
      have hqPref : buildCantorSeqPrefix ws M = takeBaire (encodeCantorSeq r) M := by
        apply buildCantorSeqPrefix_eq_takeBaire (by omega)
        intro i hi hi'
        exact ⟨hws_lens (ws[i]'hi') (List.getElem_mem hi'), hr_pref i hi'⟩
      rw [hqPref] at hws_hit
      rw [buildTriplePrefix_swap_v2 x v1 (pruneChar u2) (encodeCantorSeq r) hML] at hws_hit
      rcases hstep2 (encodeCantorSeq r) hr_wlist with ⟨y', hKy', hfy'⟩
      have hy_eq : y' = y := hsv x y' y hfy' hfy
      subst hy_eq
      rcases hKy' m with ⟨L2, hL2⟩
      have hm1 := K.mono m _ _ _ (takeBaire_prefix (Nat.le_max_left M L2)) hws_hit
      have hm2 := K.mono m _ _ _ (takeBaire_prefix (Nat.le_max_right M L2)) hL2
      rw [hm1] at hm2
      injection hm2
    · cases hws_hit
  · intro m
    rcases hKy m with ⟨M0, hM0⟩
    let ws0 : List (List Bool) := (List.range M0).map fun i => takeCantor (r_seq i) M0
    have hws0_mem : ws0 ∈ allTuples M0 M0 := by
      rw [allTuples_spec]
      refine ⟨by simp [ws0], fun w hw => ?_⟩
      rcases List.mem_map.mp hw with ⟨i, _, rfl⟩
      exact takeCantor_length _ _
    have hbound : ∃ L, M0 ≤ L ∧ ∀ w ∈ ws0, 4 * encodeBinStr w + 3 < L := by
      have haux : ∀ (l : List (List Bool)), ∃ B, ∀ w ∈ l, 4 * encodeBinStr w + 3 < B := by
        intro l
        induction l with
        | nil => exact ⟨0, fun _ h => nomatch h⟩
        | cons w ws ih =>
          rcases ih with ⟨B, hB⟩
          refine ⟨max (4 * encodeBinStr w + 4) B, fun u hu => ?_⟩
          cases hu with
          | head => omega
          | tail _ hm => have := hB u hm; omega
      rcases haux ws0 with ⟨B, hB⟩
      exact ⟨max M0 B, Nat.le_max_left _ _, fun w hw => Nat.lt_of_lt_of_le (hB w hw) (Nat.le_max_right _ _)⟩
    rcases hbound with ⟨L, hM0L, hLgt⟩
    refine ⟨L, ?_⟩
    have hws0_pruned : ∀ w ∈ ws0, inPruned u2 w := by
      intro w hw
      rcases List.mem_map.mp hw with ⟨i, _, rfl⟩
      refine ⟨r_seq i, ?_, (hr0.2.2 (r_seq i)).mpr ⟨i, rfl⟩⟩
      intro j hj
      exact takeCantor_get (r_seq i) M0 j hj
    have hws0_chk : ws0.all (checkPrunedInTriple (takeBaire (pairBaire x (pairBaire v1 (pruneChar u2))) L)) = true := by
      rw [List.all_eq_true]
      intro w hw
      exact checkPrunedInTriple_complete (hws0_pruned w hw) (hLgt w hw)
    have hqPref0 : buildCantorSeqPrefix ws0 M0 = takeBaire r_canon M0 := by
      apply buildCantorSeqPrefix_eq_takeBaire (by simp [ws0])
      intro i hi hi'
      simp only [ws0, List.getElem_map, List.getElem_range]
      refine ⟨takeCantor_length _ _, fun j hj => takeCantor_get (r_seq i) M0 j hj⟩
    have hK0 : K.step m (buildTriplePrefix (takeBaire (pairBaire x (pairBaire v1 (pruneChar u2))) L)
        (buildCantorSeqPrefix ws0 M0) M0) = some (y m) := by
      rw [hqPref0, buildTriplePrefix_swap_v2 x v1 (pruneChar u2) r_canon hM0L]
      exact hM0
    have hinner_some : ∃ v, ((allTuples M0 M0).findSome? fun ws =>
        if ws.all (checkPrunedInTriple (takeBaire (pairBaire x (pairBaire v1 (pruneChar u2))) L)) then
          K.step m (buildTriplePrefix (takeBaire (pairBaire x (pairBaire v1 (pruneChar u2))) L)
            (buildCantorSeqPrefix ws M0) M0)
        else none) = some v :=
      findSome_exists_of_mem (b := y m) hws0_mem (by simp [hws0_chk, hK0])
    rcases hinner_some with ⟨v_in, hv_in⟩
    have houter_some : ∃ v, ((List.range (L + 1)).findSome? fun M =>
        (allTuples M M).findSome? fun ws =>
          if ws.all (checkPrunedInTriple (takeBaire (pairBaire x (pairBaire v1 (pruneChar u2))) L)) then
            K.step m (buildTriplePrefix (takeBaire (pairBaire x (pairBaire v1 (pruneChar u2))) L)
              (buildCantorSeqPrefix ws M) M)
          else none) = some v :=
      findSome_exists_of_mem (List.mem_range.mpr (by omega)) hv_in
    rcases houter_some with ⟨v_out, hv_out⟩
    simp only [takeBaire_length]
    -- By soundness, v_out = y m!
    have hv_eq : v_out = y m := by
      rcases findSome_sound hv_out with ⟨M, hM_mem, hM_hit⟩
      have hML : M ≤ L := by have := List.mem_range.mp hM_mem; omega
      rcases findSome_sound hM_hit with ⟨ws, hws_mem, hws_hit⟩
      split at hws_hit
      · rename_i hall
        have ⟨hws_len, hws_lens⟩ := (allTuples_spec M M ws).mp hws_mem
        have hws_pruned : ∀ w ∈ ws, inPruned u2 w := fun w hw =>
          checkPrunedInTriple_sound (List.all_eq_true.mp hall w hw)
        rcases extend_tuple_to_wList ⟨r0, hr0⟩ ws hws_pruned with ⟨r, hr_wlist, hr_pref⟩
        have hqPref : buildCantorSeqPrefix ws M = takeBaire (encodeCantorSeq r) M := by
          apply buildCantorSeqPrefix_eq_takeBaire (by omega)
          intro i hi hi'
          exact ⟨hws_lens (ws[i]'hi') (List.getElem_mem hi'), hr_pref i hi'⟩
        rw [hqPref, buildTriplePrefix_swap_v2 x v1 (pruneChar u2) (encodeCantorSeq r) hML] at hws_hit
        rcases hstep2 (encodeCantorSeq r) hr_wlist with ⟨y', hKy', hfy'⟩
        have hy_eq : y' = y := hsv x y' y hfy' hfy
        subst hy_eq
        rcases hKy' m with ⟨L2, hL2⟩
        have hm1 := K.mono m _ _ _ (takeBaire_prefix (Nat.le_max_left M L2)) hws_hit
        have hm2 := K.mono m _ _ _ (takeBaire_prefix (Nat.le_max_right M L2)) hL2
        rw [hm1] at hm2
        injection hm2
      · cases hws_hit
    rw [hv_out, hv_eq]

/-! ## Section 5: Lemma 2 (`lim * wList` -> `lim * lim`) -/

/-- Build `takeBaire (pairBaire x y) L` from `takeBaire x L` and `takeBaire y L`. -/
def pairListPrefix (ux uy : List Nat) (L : Nat) : List Nat :=
  (List.range L).map fun n =>
    if n % 2 == 0 then (ux[n / 2]?).getD 0 else (uy[n / 2]?).getD 0

theorem pairListPrefix_eq_takeBaire (x y : Baire) {Lx Ly L : Nat}
    (hx : L ≤ Lx) (hy : L ≤ Ly) :
    pairListPrefix (takeBaire x Lx) (takeBaire y Ly) L = takeBaire (pairBaire x y) L := by
  apply List.ext_getElem
  · simp [pairListPrefix, takeBaire_length]
  · intro n h1 h2
    simp only [pairListPrefix, List.getElem_map, List.getElem_range]
    rw [takeBaire_get]
    have hnL : n < L := by rw [takeBaire_length] at h2; exact h2
    simp only [pairBaire]
    by_cases hpar : n % 2 == 0
    · simp only [hpar, ↓reduceIte]
      have hidx : n / 2 < (takeBaire x Lx).length := by rw [takeBaire_length]; omega
      rw [List.getElem?_eq_getElem hidx, Option.getD_some, takeBaire_get]
    · simp only [hpar, Bool.false_eq_true, ↓reduceIte]
      have hidx : n / 2 < (takeBaire y Ly).length := by rw [takeBaire_length]; omega
      rw [List.getElem?_eq_getElem hidx, Option.getD_some, takeBaire_get]

/-- Build `takeBaire (pairBaire x (pairBaire v1 v2)) s` from a prefix `u` of `pairBaire x v1`
    and a prefix `v2Pref` of `v2`. -/
def buildTripleFromPair (u v2Pref : List Nat) (s : Nat) : List Nat :=
  (List.range s).map fun n =>
    if n % 2 == 0 then
      (u[n]?).getD 0
    else
      let k := n / 2
      if k % 2 == 0 then
        (u[2 * (k / 2) + 1]?).getD 0
      else
        (v2Pref[k / 2]?).getD 0

theorem buildTripleFromPair_eq_takeBaire (x v1 v2 : Baire) {L s : Nat}
    (hsL : s ≤ L) (v2Pref : List Nat) (hv2len : s ≤ v2Pref.length)
    (hv2eq : ∀ j (_hj : j < s), (hj' : j < v2Pref.length) → v2Pref[j]'hj' = v2 j) :
    buildTripleFromPair (takeBaire (pairBaire x v1) L) v2Pref s =
      takeBaire (pairBaire x (pairBaire v1 v2)) s := by
  apply List.ext_getElem
  · simp [buildTripleFromPair, takeBaire_length]
  · intro n h1 h2
    simp only [buildTripleFromPair, List.getElem_map, List.getElem_range]
    rw [takeBaire_get]
    have hn : n < s := by rw [takeBaire_length] at h2; exact h2
    by_cases hpar : n % 2 == 0
    · simp only [hpar, ↓reduceIte]
      have hidx : n < (takeBaire (pairBaire x v1) L).length := by rw [takeBaire_length]; omega
      rw [List.getElem?_eq_getElem hidx, Option.getD_some, takeBaire_get]
      simp [pairBaire, hpar]
    · simp only [hpar, Bool.false_eq_true, ↓reduceIte]
      by_cases hpar2 : (n / 2) % 2 == 0
      · simp only [hpar2, ↓reduceIte]
        have hn1 : n % 2 = 1 := by
          cases hmod : n % 2 with
          | zero => simp [hmod] at hpar
          | succ r => omega
        have hidx : 2 * ((n / 2) / 2) + 1 < (takeBaire (pairBaire x v1) L).length := by
          rw [takeBaire_length]; omega
        rw [List.getElem?_eq_getElem hidx, Option.getD_some, takeBaire_get]
        simp only [pairBaire, hpar, hpar2, Bool.false_eq_true, ↓reduceIte]
        have hodd : (2 * (n / 2 / 2) + 1) % 2 = 1 := by omega
        have hdiv : (2 * (n / 2 / 2) + 1) / 2 = n / 2 / 2 := by omega
        simp [hodd, hdiv]
      · simp only [hpar2, Bool.false_eq_true, ↓reduceIte]
        have hidx1 : (n / 2) / 2 < s := by omega
        have hidx2 : (n / 2) / 2 < v2Pref.length := Nat.lt_of_lt_of_le hidx1 hv2len
        rw [List.getElem?_eq_getElem hidx2, Option.getD_some]
        rw [hv2eq ((n / 2) / 2) hidx1 hidx2]
        simp [pairBaire, hpar, hpar2]

/-- Collect `[H2.step (pair s 0) u, ..., H2.step (pair s (j-1)) u]` if all are `some`. -/
def collectRow (H2 : ContFun) (u : List Nat) (s : Nat) : Nat → Option (List Nat)
  | 0 => some []
  | j + 1 =>
    match collectRow H2 u s j, H2.step (pair s j) u with
    | some acc, some val => some (acc ++ [val])
    | _, _ => none

theorem collectRow_sound {H2 : ContFun} {z u2 : Baire} (hH2 : evalFun H2 z u2)
    {L s j : Nat} {res : List Nat} (h : collectRow H2 (takeBaire z L) s j = some res) :
    res.length = j ∧ ∀ i (_hi : i < j), (hi' : i < res.length) → res[i]'hi' = decodeSeqBaire u2 s i := by
  induction j generalizing res with
  | zero =>
    simp only [collectRow] at h
    injection h with heq; subst heq
    exact ⟨rfl, fun _ hi => nomatch hi⟩
  | succ k ih =>
    simp only [collectRow] at h
    cases h1 : collectRow H2 (takeBaire z L) s k with
    | none => rw [h1] at h; cases h
    | some acc =>
      rw [h1] at h
      cases h2 : H2.step (pair s k) (takeBaire z L) with
      | none => rw [h2] at h; cases h
      | some val =>
        rw [h2] at h
        injection h with heq; subst heq
        have ⟨hlen, hacc⟩ := ih h1
        have hval : val = decodeSeqBaire u2 s k := by
          rcases hH2 (pair s k) with ⟨L2, hL2⟩
          have hm1 := H2.mono (pair s k) _ _ _ (takeBaire_prefix (Nat.le_max_left L L2)) h2
          have hm2 := H2.mono (pair s k) _ _ _ (takeBaire_prefix (Nat.le_max_right L L2)) hL2
          rw [hm1] at hm2
          injection hm2
        refine ⟨by simp [hlen], fun i hi hi' => ?_⟩
        by_cases hik : i < k
        · have hik' : i < acc.length := by omega
          rw [List.getElem_append_left hik']
          exact hacc i hik hik'
        · have heqi : i = k := by omega
          subst heqi
          rw [List.getElem_append_right (by omega)]
          simp [hlen, hval]

theorem collectRow_complete {H2 : ContFun} {z u2 : Baire} (hH2 : evalFun H2 z u2) (s j : Nat) :
    ∃ L, ∃ res, collectRow H2 (takeBaire z L) s j = some res := by
  induction j with
  | zero => exact ⟨0, [], rfl⟩
  | succ k ih =>
    rcases ih with ⟨L1, acc, hL1⟩
    rcases hH2 (pair s k) with ⟨L2, hL2⟩
    have hmono : ∀ (r : Nat) {p1 p2 : List Nat} {res : List Nat},
        ListPrefix p1 p2 → collectRow H2 p1 s r = some res → collectRow H2 p2 s r = some res := by
      intro r
      induction r with
      | zero => intro _ _ _ _ h; exact h
      | succ r' ihr =>
        intro p1 p2 res hp hr
        simp only [collectRow] at hr ⊢
        cases ha : collectRow H2 p1 s r' with
        | none => rw [ha] at hr; cases hr
        | some a =>
          rw [ha] at hr
          cases hb : H2.step (pair s r') p1 with
          | none => rw [hb] at hr; cases hr
          | some b =>
            rw [hb] at hr
            rw [ihr hp ha, H2.mono (pair s r') p1 p2 b hp hb]
            exact hr
    refine ⟨max L1 L2, acc ++ [u2 (pair s k)], ?_⟩
    simp only [collectRow]
    rw [hmono k (takeBaire_prefix (Nat.le_max_left L1 L2)) hL1]
    rw [H2.mono (pair s k) _ _ _ (takeBaire_prefix (Nat.le_max_right L1 L2)) hL2]

/-- Fold the outer post-processing `K` into `H2` when the outer oracle is `Lim`. -/
def foldLimPost (H2 K : ContFun) : ContFun :=
  mkContFun fun idx u =>
    let (s, m) := unpair idx
    if s ≤ u.length then
      match collectRow H2 u s s with
      | some v2Pref => some ((K.step m (buildTripleFromPair u v2Pref s)).getD 0)
      | none => none
    else
      none

theorem foldLimPost_spec {H2 K : ContFun} {x v1 u2 v2 y : Baire}
    (hH2 : evalFun H2 (pairBaire x v1) u2)
    (hLim : Lim u2 v2)
    (hK : evalFun K (pairBaire x (pairBaire v1 v2)) y) :
    ∃ g : Baire, evalFun (foldLimPost H2 K) (pairBaire x v1) g ∧ Lim g y := by
  let g : Baire := fun idx =>
    let (s, m) := unpair idx
    let v2s : Baire := fun j => decodeSeqBaire u2 s j
    (K.step m (takeBaire (pairBaire x (pairBaire v1 v2s)) s)).getD 0
  refine ⟨g, ?_, ?_⟩
  · apply mkContFun_eval
    · intro idx L val htrial
      simp only [takeBaire_length] at htrial
      split at htrial
      · rename_i hsL
        cases hc : collectRow H2 (takeBaire (pairBaire x v1) L) (unpair idx).1 (unpair idx).1 with
        | none => rw [hc] at htrial; cases htrial
        | some v2Pref =>
          rw [hc] at htrial
          injection htrial with hval
          have ⟨hlen, heq⟩ := collectRow_sound hH2 hc
          have hbuild := buildTripleFromPair_eq_takeBaire x v1 (fun j => decodeSeqBaire u2 (unpair idx).1 j)
            hsL v2Pref (by omega) heq
          rw [hbuild] at hval
          exact hval.symm
      · cases htrial
    · intro idx
      rcases collectRow_complete hH2 (unpair idx).1 (unpair idx).1 with ⟨L0, v2Pref, hc0⟩
      let L := max L0 (unpair idx).1
      have hmono : ∀ (r : Nat) {p1 p2 : List Nat} {res : List Nat},
          ListPrefix p1 p2 → collectRow H2 p1 (unpair idx).1 r = some res →
          collectRow H2 p2 (unpair idx).1 r = some res := by
        intro r
        induction r with
        | zero => intro _ _ _ _ h; exact h
        | succ r' ihr =>
          intro p1 p2 res hp hr
          simp only [collectRow] at hr ⊢
          cases ha : collectRow H2 p1 (unpair idx).1 r' with
          | none => rw [ha] at hr; cases hr
          | some a =>
            rw [ha] at hr
            cases hb : H2.step (pair (unpair idx).1 r') p1 with
            | none => rw [hb] at hr; cases hr
            | some b =>
              rw [hb] at hr
              rw [ihr hp ha, H2.mono _ p1 p2 b hp hb]
              exact hr
      have hcL := hmono (unpair idx).1 (takeBaire_prefix (Nat.le_max_left L0 (unpair idx).1)) hc0
      have ⟨hlen, heq⟩ := collectRow_sound hH2 hcL
      refine ⟨L, ?_⟩
      simp only [takeBaire_length]
      have hsL : (unpair idx).1 ≤ L := Nat.le_max_right _ _
      simp only [hsL, ↓reduceIte]
      have hcL' : collectRow H2 (takeBaire (pairBaire x v1) L) (unpair idx).1 (unpair idx).1 = some v2Pref := hcL
      rw [hcL']
      dsimp only
      have hbuild := buildTripleFromPair_eq_takeBaire x v1 (fun j => decodeSeqBaire u2 (unpair idx).1 j)
        hsL v2Pref (by omega) heq
      rw [hbuild]
  · intro m
    rcases hK m with ⟨M0, hM0⟩
    have hstab : ∀ (r : Nat), ∃ s0, ∀ j < r, ∀ s, s0 ≤ s → decodeSeqBaire u2 s j = v2 j := by
      intro r
      induction r with
      | zero => exact ⟨0, fun _ h => nomatch h⟩
      | succ k ih =>
        rcases ih with ⟨s1, hs1⟩
        rcases hLim k with ⟨s2, hs2⟩
        refine ⟨max s1 s2, fun j hj s hs => ?_⟩
        by_cases hjk : j < k
        · exact hs1 j hjk s (Nat.le_trans (Nat.le_max_left _ _) hs)
        · have heq : j = k := by omega
          subst heq
          exact hs2 s (Nat.le_trans (Nat.le_max_right _ _) hs)
    rcases hstab M0 with ⟨s1, hs1⟩
    refine ⟨max M0 s1, fun s hs => ?_⟩
    simp only [decodeSeqBaire, g, unpair_pair]
    have hM0s : M0 ≤ s := Nat.le_trans (Nat.le_max_left _ _) hs
    have hs1s : s1 ≤ s := Nat.le_trans (Nat.le_max_right _ _) hs
    have hagree : takeBaire (pairBaire x (pairBaire v1 (fun j => decodeSeqBaire u2 s j))) M0 =
        takeBaire (pairBaire x (pairBaire v1 v2)) M0 := by
      apply takeBaire_eq_of_agree
      intro n hn
      simp only [pairBaire]
      by_cases hpar : n % 2 == 0
      · simp [hpar]
      · simp only [hpar, Bool.false_eq_true, ↓reduceIte]
        by_cases hpar2 : (n / 2) % 2 == 0
        · simp [hpar2]
        · simp only [hpar2, Bool.false_eq_true, ↓reduceIte]
          exact hs1 ((n / 2) / 2) (by omega) s hs1s
    have hstep := K.mono m _ _ _ (takeBaire_prefix hM0s) (by rw [hagree]; exact hM0)
    unfold decodeSeqBaire at hstep
    rw [hstep]; rfl

/-! ### Step 5.2: The finitely branching witness tree `isGoodNode` -/

/-- Transpose `L` columns of length `k` into `k` binary strings of length `L`. -/
def colsToStrings (k : Nat) (cols : List (List Bool)) : List (List Bool) :=
  (List.range k).map fun i => cols.map fun col => (col[i]?).getD false

theorem colsToStrings_length (k : Nat) (cols : List (List Bool)) :
    (colsToStrings k cols).length = k := by
  simp [colsToStrings]

theorem colsToStrings_mem_length (k : Nat) (cols : List (List Bool)) (w : List Bool)
    (hw : w ∈ colsToStrings k cols) : w.length = cols.length := by
  simp only [colsToStrings, List.mem_map] at hw
  rcases hw with ⟨i, _, rfl⟩
  simp

theorem colsToStrings_take (k : Nat) (cols : List (List Bool)) (L' : Nat) :
    (colsToStrings k cols).map (fun u => u.take L') = colsToStrings k (cols.map id |>.take L') := by
  simp only [colsToStrings, List.map_map, List.map_id]
  congr 1
  funext i
  exact (List.map_take ..).symm

/-- Check whether a single stage `L'` has no bad extension for `us` (length `k`, strings of length `≥ L'`). -/
def goodAtSublevel (G : ContFun) (xPref : List Nat) (T : Baire)
    (m v k s0 L' : Nat) (us : List (List Bool)) : Bool :=
  let us' := us.map (fun u => u.take L')
  (List.range (L' + 1)).all fun ds =>
    let s := s0 + ds
    (allTuples (L' - k) L').all fun ws =>
      if ws.all (fun w => T (encodeBinStr w) == 1) then
        let qPref := buildCantorSeqPrefix (us' ++ ws) L'
        let inPref := pairListPrefix xPref qPref L'
        match G.step (pair s m) inPref with
        | some v' => v' == v
        | none => true
      else
        true

/-- `isGoodNode G xPref T m v k s0 L us` holds iff all `k` strings in `us` lie in `T`
    and no sublevel `L' ≤ L` witnesses a bad output `≠ v` at stage `s ∈ [s0, s0 + L']`. -/
def isGoodNode (G : ContFun) (xPref : List Nat) (T : Baire)
    (m v k s0 L : Nat) (us : List (List Bool)) : Bool :=
  us.all (fun w => T (encodeBinStr w) == 1) &&
  (List.range (L + 1)).all fun L' => goodAtSublevel G xPref T m v k s0 L' us

/-- `hasGoodNode G xPref T m v k s0 L` checks whether there exists a good `k`-tuple at level `L`. -/
def hasGoodNode (G : ContFun) (xPref : List Nat) (T : Baire)
    (m v k s0 L : Nat) : Bool :=
  (allTuples k L).any fun us => isGoodNode G xPref T m v k s0 L us

theorem inPruned_prefix {t : Baire} {u w : List Bool}
    (hp : ListPrefix u w) (hw : inPruned t w) : inPruned t u := by
  rcases hw with ⟨x, hwx, hcl⟩
  refine ⟨x, ?_, hcl⟩
  rcases hp with ⟨r, rfl⟩
  intro i hi
  have h1 := hwx i (by rw [List.length_append]; omega)
  rw [List.getElem_append_left hi] at h1
  exact h1

/-- Soundness of `hasGoodNode`: if `hasGoodNode` holds for all `L`, then `v = y m`. -/
theorem hasGoodNode_sound {G : ContFun} {x u1 y : Baire}
    (hdom1 : dom wListCantor u1)
    (hG : ∀ v1, wListCantor u1 v1 → ∃ g, evalFun G (pairBaire x v1) g ∧ Lim g y)
    {m v k s0 : Nat}
    (hall : ∀ L, hasGoodNode G (takeBaire x L) (pruneChar u1) m v k s0 L = true) :
    v = y m := by
  let Col := { col : List Bool // col.length = k }
  let elems : List Col := (allBinStrs k).pmap (fun w hw => ⟨w, hw⟩) (fun w hw => allBinStrs_length k w hw)
  have hfull : ∀ c : Col, c ∈ elems := by
    intro ⟨w, hw⟩
    simp only [elems, List.mem_pmap]
    exact ⟨w, mem_allBinStrs k w hw, rfl⟩
  let S : List Col → Prop := fun cols =>
    isGoodNode G (takeBaire x cols.length) (pruneChar u1) m v k s0 cols.length
      (colsToStrings k (cols.map Subtype.val)) = true
  have hdown : ∀ c1 c2 : List Col, ListPrefix c1 c2 → S c2 → S c1 := by
    intro c1 c2 hpref h2
    simp only [S, isGoodNode, Bool.and_eq_true, List.all_eq_true] at h2 ⊢
    rcases h2 with ⟨hT2, hsub2⟩
    have hlen12 : c1.length ≤ c2.length := listPrefix_length hpref
    constructor
    · intro w hw
      simp only [colsToStrings, List.mem_map] at hw
      rcases hw with ⟨i, hi, rfl⟩
      have hw2_mem : (c2.map Subtype.val).map (fun col => (col[i]?).getD false) ∈
          colsToStrings k (c2.map Subtype.val) := by
        simp only [colsToStrings, List.mem_map]
        exact ⟨i, hi, rfl⟩
      have hT2i := hT2 _ hw2_mem
      simp only [beq_iff_eq] at hT2i ⊢
      rw [pruneChar_eq_one_iff] at hT2i ⊢
      apply inPruned_prefix _ hT2i
      rcases hpref with ⟨r, rfl⟩
      refine ⟨(r.map Subtype.val).map (fun col => (col[i]?).getD false), ?_⟩
      simp [List.map_append]
    · intro L' hL'
      have hL'1 : L' < c1.length + 1 := List.mem_range.mp hL'
      have hL'2 : L' ∈ List.range (c2.length + 1) := List.mem_range.mpr (by omega)
      have hg2 := hsub2 L' hL'2
      -- Compare goodAtSublevel at L' for c1 vs c2:
      have hus_eq : (colsToStrings k (c1.map Subtype.val)).map (fun u => u.take L') =
          (colsToStrings k (c2.map Subtype.val)).map (fun u => u.take L') := by
        simp only [colsToStrings, List.map_map]
        apply List.ext_getElem
        · simp
        · intro i h1 h2
          simp only [List.getElem_map, List.getElem_range, Function.comp_apply]
          rcases hpref with ⟨r, rfl⟩
          simp only [List.map_append, List.take_append]
          simp
          left; omega
      have hx_eq : ∀ qPref,
          pairListPrefix (takeBaire x c1.length) qPref L' =
          pairListPrefix (takeBaire x c2.length) qPref L' := by
        intro qPref
        apply List.ext_getElem
        · simp [pairListPrefix]
        · intro n h1 h2
          simp only [pairListPrefix, List.getElem_map, List.getElem_range]
          have hnL' : n < L' := by simp [pairListPrefix] at h1; exact h1
          by_cases hpar : n % 2 == 0
          · simp only [hpar, ↓reduceIte]
            have hidx1 : n / 2 < (takeBaire x c1.length).length := by rw [takeBaire_length]; omega
            have hidx2 : n / 2 < (takeBaire x c2.length).length := by rw [takeBaire_length]; omega
            rw [List.getElem?_eq_getElem hidx1, List.getElem?_eq_getElem hidx2]
            simp only [Option.getD_some, takeBaire_get]
          · simp [hpar]
      simp only [goodAtSublevel, List.all_eq_true] at hg2 ⊢
      intro ds hds ws hws
      have hres := hg2 ds hds ws hws
      rw [← hus_eq] at hres
      rw [← hx_eq] at hres
      exact hres
  have hinf : ∀ L, ∃ cols : List Col, cols.length = L ∧ S cols := by
    intro L
    have hL := hall L
    simp only [hasGoodNode, List.any_eq_true] at hL
    rcases hL with ⟨us, hus_mem, hus_good⟩
    have ⟨hus_len, hus_lens⟩ := (allTuples_spec k L us).mp hus_mem
    let cols : List Col := (List.range L).map fun j =>
      ⟨(List.range k).map fun i =>
        match us[i]? with
        | some w => (w[j]?).getD false
        | none => false,
       by simp⟩
    have hcols_len : cols.length = L := by simp [cols]
    have htrans : colsToStrings k (cols.map Subtype.val) = us := by
      apply List.ext_getElem
      · rw [colsToStrings_length, hus_len]
      · intro i h1 h2
        simp only [colsToStrings, cols, List.getElem_map, List.getElem_range]
        apply List.ext_getElem
        · simp [hus_lens (us[i]'h2) (List.getElem_mem h2)]
        · intro j hj1 hj2
          simp only [List.map_map, List.getElem_map, List.getElem_range]
          have hi : i < k := by rw [← hus_len]; exact h2
          simp only [Function.comp_apply]
          have hi_len : i < ((List.range k).map fun i => match us[i]? with
              | some w => (w[j]?).getD false | none => false).length := by simp [hi]
          rw [List.getElem?_eq_getElem hi_len, Option.getD_some]
          simp only [List.getElem_map, List.getElem_range]
          rw [List.getElem?_eq_getElem h2]
          simp only
          rw [List.getElem?_eq_getElem hj2, Option.getD_some]
    refine ⟨cols, hcols_len, ?_⟩
    simp only [S, hcols_len, htrans]
    exact hus_good
  rcases konig_lemma elems hfull S hdown hinf with ⟨c, hc⟩
  -- Extract the k Cantor sequences a_0, ..., a_{k-1} in inClosedCantor u1:
  let a : Nat → Cantor := fun i n =>
    if hi : i < k then (c n).val[i]'(by rw [(c n).property]; exact hi) else false
  have ha_take : ∀ L, colsToStrings k ((takeSeq c L).map Subtype.val) =
      (List.range k).map fun i => takeCantor (a i) L := by
    intro L
    simp only [colsToStrings]
    congr 1
    funext i
    apply List.ext_getElem
    · simp [takeSeq_length, takeCantor_length]
    · intro j hj1 hj2
      simp only [List.map_map, List.getElem_map]
      rw [takeSeq_get, takeCantor_get]
      simp only [Function.comp_apply, a]
      by_cases hi : i < k
      · simp only [hi, ↓reduceDIte]
        have hi' : i < (c j).val.length := by rw [(c j).property]; exact hi
        rw [List.getElem?_eq_getElem hi', Option.getD_some]
      · simp only [hi, ↓reduceDIte]
        have hge : (c j).val.length ≤ i := by rw [(c j).property]; omega
        rw [List.getElem?_eq_none hge]; rfl
  have ha_inClosed : ∀ i < k, inClosedCantor u1 (a i) := by
    intro i hi n hpref
    let L := (decodeBinStr (u1 n)).length
    have hSL := hc L
    simp only [S, takeSeq_length, ha_take L, isGoodNode, Bool.and_eq_true, List.all_eq_true] at hSL
    have hTi := hSL.1 (takeCantor (a i) L) (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
    simp only [beq_iff_eq] at hTi
    rw [pruneChar_eq_one_iff] at hTi
    rcases hTi with ⟨z, hzpref, hzcl⟩
    apply hzcl n
    intro j hj
    have hjL : j < (takeCantor (a i) L).length := by rw [takeCantor_length]; exact hj
    rw [hpref j hj, ← takeCantor_get (a i) L j hjL, ← hzpref j hjL]
  -- Extend (a_0, ..., a_{k-1}) to a full listing q of inClosedCantor u1:
  rcases hdom1 with ⟨q0, hne1, ⟨e, he⟩, _⟩
  let q : Nat → Cantor := fun i => if i < k then a i else e (i - k)
  have hq_wlist : wListCantor u1 (encodeCantorSeq q) := by
    refine ⟨hne1, ⟨e, he⟩, fun z => ?_⟩
    constructor
    · intro hz
      rcases (he z).mp hz with ⟨j, rfl⟩
      refine ⟨k + j, ?_⟩
      funext n
      rw [decode_encodeCantorSeq]
      have hnot : ¬ (k + j < k) := by omega
      simp [q, hnot]
    · rintro ⟨i, rfl⟩
      have hdec : decodeCantorSeq (encodeCantorSeq q) i = q i := by
        funext n; exact decode_encodeCantorSeq q i n
      rw [hdec]
      by_cases hi : i < k
      · simp only [q, hi, ↓reduceIte]
        exact ha_inClosed i hi
      · simp only [q, hi, ↓reduceIte]
        exact (he (e (i - k))).mpr ⟨i - k, rfl⟩
  rcases hG (encodeCantorSeq q) hq_wlist with ⟨g, hGeval, hGLim⟩
  rcases hGLim m with ⟨s1, hs1⟩
  let s := max s0 s1
  have hgs : decodeSeqBaire g s m = y m := hs1 s (Nat.le_max_right _ _)
  rcases hGeval (pair s m) with ⟨M, hM⟩
  let L' := max M (max k (s - s0))
  have hSL' := hc L'
  simp only [S, takeSeq_length, ha_take L', isGoodNode, Bool.and_eq_true, List.all_eq_true] at hSL'
  have hgoodL' := hSL'.2 L' (List.mem_range.mpr (Nat.lt_succ_self L'))
  simp only [goodAtSublevel, List.all_eq_true] at hgoodL'
  let ds := s - s0
  have hds : ds ∈ List.range (L' + 1) := List.mem_range.mpr (by omega)
  let ws : List (List Bool) := (List.range (L' - k)).map fun j => takeCantor (q (k + j)) L'
  have hws_mem : ws ∈ allTuples (L' - k) L' := by
    rw [allTuples_spec]
    refine ⟨by simp [ws], fun w hw => ?_⟩
    rcases List.mem_map.mp hw with ⟨j, _, rfl⟩
    exact takeCantor_length _ _
  have hchk := hgoodL' ds hds ws hws_mem
  have hws_T : ∀ w ∈ ws, (pruneChar u1 (encodeBinStr w) == 1) = true := by
    intro w hw
    rcases List.mem_map.mp hw with ⟨j, _, rfl⟩
    simp only [beq_iff_eq, pruneChar_eq_one_iff]
    refine ⟨q (k + j), fun t ht => takeCantor_get _ _ t ht, ?_⟩
    have hnot : ¬ (k + j < k) := by omega
    simp only [q, hnot, ↓reduceIte]
    exact (he (e (k + j - k))).mpr ⟨k + j - k, rfl⟩
  have hchk2 : (match G.step (pair (s0 + ds) m)
      (pairListPrefix (takeBaire x L')
        (buildCantorSeqPrefix
          (List.map (fun u => List.take L' u) (List.map (fun i => takeCantor (a i) L') (List.range k)) ++ ws) L')
        L') with
    | some v' => v' == v
    | none => true) = true := by
    split at hchk
    · exact hchk
    · exact absurd hws_T (by assumption)
  have hs_eq : s0 + ds = s := by omega
  rw [hs_eq] at hchk2
  -- Show the constructed prefix equals takeBaire (pairBaire x (encodeCantorSeq q)) L':
  have hfull_eq : buildCantorSeqPrefix
      (((List.range k).map fun i => takeCantor (a i) L').map (fun u => u.take L') ++ ws) L' =
      takeBaire (encodeCantorSeq q) L' := by
    apply buildCantorSeqPrefix_eq_takeBaire
    · simp [ws]; omega
    · intro i hi hi'
      by_cases hik : i < k
      · have hlen_left : i < (((List.range k).map fun i => takeCantor (a i) L').map (fun u => u.take L')).length := by
          simp [hik]
        rw [List.getElem_append_left hlen_left]
        simp only [List.map_map, List.getElem_map, List.getElem_range, Function.comp_apply]
        have htake_id : (takeCantor (a i) L').take L' = takeCantor (a i) L' := by
          rw [List.take_of_length_le]; rw [takeCantor_length]; exact Nat.le_refl _
        rw [htake_id]
        refine ⟨takeCantor_length _ _, fun t ht => ?_⟩
        rw [takeCantor_get]
        simp [q, hik]
      · have hlen_left : (((List.range k).map fun i => takeCantor (a i) L').map (fun u => u.take L')).length = k := by
          simp
        rw [List.getElem_append_right (by omega)]
        simp only [hlen_left, ws, List.getElem_map, List.getElem_range]
        have hksub : k + (i - k) = i := by omega
        rw [hksub]
        exact ⟨takeCantor_length _ _, fun t ht => takeCantor_get _ _ t ht⟩
  rw [hfull_eq] at hchk2
  rw [pairListPrefix_eq_takeBaire x (encodeCantorSeq q) (Nat.le_refl L') (Nat.le_refl L')] at hchk2
  have hG_L' := G.mono (pair s m) _ _ _ (takeBaire_prefix (Nat.le_max_left M (max k (s - s0)))) hM
  rw [hG_L'] at hchk2
  simp only [beq_iff_eq] at hchk2
  have hgs' : g (pair s m) = y m := hgs
  rw [hgs'] at hchk2
  exact hchk2.symm

/-- Completeness of `hasGoodNode` via direct diagonalization on listings of `inClosedCantor u1`. -/
theorem hasGoodNode_complete {G : ContFun} {x u1 y : Baire}
    (hdom1 : dom wListCantor u1)
    (hG : ∀ v1, wListCantor u1 v1 → ∃ g, evalFun G (pairBaire x v1) g ∧ Lim g y)
    (m : Nat) :
    ∃ k s0, ∀ L, hasGoodNode G (takeBaire x L) (pruneChar u1) m (y m) k s0 L = true := by
  apply Classical.byContradiction
  intro hno
  -- For every k, s0, and every k-tuple of points in inClosedCantor u1, some sublevel L' witnesses a bad output:
  have hbad : ∀ (k s0 : Nat) (as : List Cantor),
      as.length = k → (∀ a ∈ as, inClosedCantor u1 a) →
      ∃ (L' s : Nat) (ws : List (List Bool)),
        k ≤ L' ∧ s0 ≤ s ∧
        ws.length = L' - k ∧
        (∀ w ∈ ws, w.length = L' ∧ inPruned u1 w) ∧
        ∃ v', v' ≠ y m ∧
          G.step (pair s m) (pairListPrefix (takeBaire x L')
            (buildCantorSeqPrefix (as.map (fun a => takeCantor a L') ++ ws) L') L') = some v' := by
    intro k s0 as has_len has_cl
    have hnotAll : ¬ ∀ L, hasGoodNode G (takeBaire x L) (pruneChar u1) m (y m) k s0 L = true :=
      fun hall => hno ⟨k, s0, hall⟩
    rcases Classical.not_forall.mp hnotAll with ⟨L, hL⟩
    have hnotGood : isGoodNode G (takeBaire x L) (pruneChar u1) m (y m) k s0 L
        (as.map (fun a => takeCantor a L)) = false := by
      cases hb : isGoodNode G (takeBaire x L) (pruneChar u1) m (y m) k s0 L
          (as.map (fun a => takeCantor a L))
      · rfl
      · exfalso; apply hL
        simp only [hasGoodNode, List.any_eq_true]
        refine ⟨as.map (fun a => takeCantor a L), ?_, hb⟩
        rw [allTuples_spec]
        refine ⟨by simp [has_len], fun w hw => ?_⟩
        rcases List.mem_map.mp hw with ⟨a, _, rfl⟩
        exact takeCantor_length a L
    have has_T : (as.map (fun a => takeCantor a L)).all (fun w => pruneChar u1 (encodeBinStr w) == 1) = true := by
      rw [List.all_eq_true]
      intro w hw
      rcases List.mem_map.mp hw with ⟨a, ha, rfl⟩
      simp only [beq_iff_eq, pruneChar_eq_one_iff]
      exact ⟨a, fun t ht => takeCantor_get a L t ht, has_cl a ha⟩
    simp only [isGoodNode, has_T, Bool.true_and] at hnotGood
    have hnotSub : ¬ ((List.range (L + 1)).all fun L' =>
        goodAtSublevel G (takeBaire x L) (pruneChar u1) m (y m) k s0 L'
          (as.map (fun a => takeCantor a L))) = true := by
      rw [hnotGood]; decide
    rw [List.all_eq_true] at hnotSub
    rcases Classical.not_forall.mp hnotSub with ⟨L', hL'⟩
    rcases Classical.not_imp.mp hL' with ⟨hL'mem, hL'bad⟩
    have hL'leL : L' ≤ L := by have := List.mem_range.mp hL'mem; omega
    simp only [goodAtSublevel, List.all_eq_true] at hL'bad
    rcases Classical.not_forall.mp hL'bad with ⟨ds, hds⟩
    rcases Classical.not_imp.mp hds with ⟨hdsmem, hdsbad⟩
    rcases Classical.not_forall.mp hdsbad with ⟨ws, hws⟩
    rcases Classical.not_imp.mp hws with ⟨hwsmem, hwsbad⟩
    have ⟨hws_len, hws_lens⟩ := (allTuples_spec (L' - k) L' ws).mp hwsmem
    have hws_T : ∀ w ∈ ws, (pruneChar u1 (encodeBinStr w) == 1) = true := by
      by_cases hT : ∀ w ∈ ws, (pruneChar u1 (encodeBinStr w) == 1) = true
      · exact hT
      · exfalso; apply hwsbad; rw [ite_eq_right (fun h => absurd h hT)]
    have hwsbad2 : ¬ (match G.step (pair (s0 + ds) m)
        (pairListPrefix (takeBaire x L)
          (buildCantorSeqPrefix
            (List.map (fun u => List.take L' u) (List.map (fun a => takeCantor a L) as) ++ ws) L')
          L') with
      | some v' => v' == y m
      | none => true) = true := by
      have hite : (if ∀ x_1 ∈ ws, (pruneChar u1 (encodeBinStr x_1) == 1) = true then
          match G.step (pair (s0 + ds) m)
            (pairListPrefix (takeBaire x L)
              (buildCantorSeqPrefix
                (List.map (fun u => List.take L' u) (List.map (fun a => takeCantor a L) as) ++ ws) L')
              L') with
          | some v' => v' == y m
          | none => true
        else true) =
        (match G.step (pair (s0 + ds) m)
          (pairListPrefix (takeBaire x L)
            (buildCantorSeqPrefix
              (List.map (fun u => List.take L' u) (List.map (fun a => takeCantor a L) as) ++ ws) L')
            L') with
        | some v' => v' == y m
        | none => true) := by
        split
        · rfl
        · exact absurd hws_T (by assumption)
      rw [hite] at hwsbad
      exact hwsbad
    have hus_take : (as.map (fun a => takeCantor a L)).map (fun u => u.take L') =
        as.map (fun a => takeCantor a L') := by
      simp only [List.map_map]
      congr 1
      funext a
      apply List.ext_getElem
      · simp [List.length_take, takeCantor_length, hL'leL]
      · intro i h1 h2
        simp only [Function.comp_apply, List.getElem_take]
        rw [takeCantor_get, takeCantor_get]
    rw [hus_take] at hwsbad2
    have hx_sub : ∀ qPref, pairListPrefix (takeBaire x L) qPref L' =
        pairListPrefix (takeBaire x L') qPref L' := by
      intro qPref
      apply List.ext_getElem
      · simp [pairListPrefix]
      · intro n h1 h2
        simp only [pairListPrefix, List.getElem_map, List.getElem_range]
        have hn : n < L' := by simp [pairListPrefix] at h1; exact h1
        by_cases hpar : n % 2 == 0
        · simp only [hpar, ↓reduceIte]
          have h1' : n / 2 < (takeBaire x L).length := by rw [takeBaire_length]; omega
          have h2' : n / 2 < (takeBaire x L').length := by rw [takeBaire_length]; omega
          rw [List.getElem?_eq_getElem h1', List.getElem?_eq_getElem h2']
          simp only [Option.getD_some, takeBaire_get]
        · simp [hpar]
    rw [hx_sub] at hwsbad2
    cases hg : G.step (pair (s0 + ds) m)
        (pairListPrefix (takeBaire x L')
          (buildCantorSeqPrefix (as.map (fun a => takeCantor a L') ++ ws) L') L') with
    | none => rw [hg] at hwsbad2; exact absurd rfl hwsbad2
    | some v' =>
      rw [hg] at hwsbad2
      have hvne : v' ≠ y m := fun heq => hwsbad2 (by simp [heq])
      -- Pad to L'' = max L' k so k ≤ L'':
      let L'' := max L' k
      by_cases hkL' : k ≤ L'
      · refine ⟨L', s0 + ds, ws, hkL', by omega, hws_len, ?_, v', hvne, hg⟩
        intro w hw
        refine ⟨hws_lens w hw, ?_⟩
        have ht := hws_T w hw
        simp only [beq_iff_eq, pruneChar_eq_one_iff] at ht
        exact ht
      · -- If L' < k, then L' - k = 0, so ws = [], and buildCantorSeqPrefix only uses first L' elements of as!
        have hsub0 : L' - k = 0 := by omega
        have hws_nil : ws = [] := by
          cases ws with
          | nil => rfl
          | cons _ _ => simp [hsub0] at hws_len
        subst hws_nil
        refine ⟨k, s0 + ds, [], Nat.le_refl k, by omega, (by simp), (fun _ h => nomatch h), v', hvne, ?_⟩
        have hpref_in : ListPrefix
            (pairListPrefix (takeBaire x L')
              (buildCantorSeqPrefix (as.map (fun a => takeCantor a L') ++ []) L') L')
            (pairListPrefix (takeBaire x k)
              (buildCantorSeqPrefix (as.map (fun a => takeCantor a k) ++ []) k) k) := by
          -- Both are prefixes of pairBaire x (encodeCantorSeq q_tmp) of lengths L' ≤ k!
          let q_tmp : Nat → Cantor := fun i => (as[i]?).getD (fun _ => false)
          have h1 : buildCantorSeqPrefix (as.map (fun a => takeCantor a L') ++ []) L' =
              takeBaire (encodeCantorSeq q_tmp) L' := by
            apply buildCantorSeqPrefix_eq_takeBaire (by simp [has_len]; omega)
            intro i hi hi'
            simp only [List.append_nil, List.getElem_map]
            have hi_as : i < as.length := by omega
            refine ⟨takeCantor_length _ _, fun t ht => ?_⟩
            rw [takeCantor_get]
            simp only [q_tmp, List.getElem?_eq_getElem hi_as, Option.getD_some]
          have h2 : buildCantorSeqPrefix (as.map (fun a => takeCantor a k) ++ []) k =
              takeBaire (encodeCantorSeq q_tmp) k := by
            apply buildCantorSeqPrefix_eq_takeBaire (by simp [has_len])
            intro i hi hi'
            simp only [List.append_nil, List.getElem_map]
            have hi_as : i < as.length := by omega
            refine ⟨takeCantor_length _ _, fun t ht => ?_⟩
            rw [takeCantor_get]
            simp only [q_tmp, List.getElem?_eq_getElem hi_as, Option.getD_some]
          rw [h1, h2,
              pairListPrefix_eq_takeBaire x (encodeCantorSeq q_tmp) (Nat.le_refl L') (Nat.le_refl L'),
              pairListPrefix_eq_takeBaire x (encodeCantorSeq q_tmp) (Nat.le_refl k) (Nat.le_refl k)]
          exact takeBaire_prefix (by omega)
        exact G.mono _ _ _ _ hpref_in hg
  -- Package hbad into a single existential step (avoids nested Classical.choose unfolding):
  have hbad_ext : ∀ (s0 : Nat) (as : List Cantor),
      (∀ a ∈ as, inClosedCantor u1 a) →
      ∃ (as' : List Cantor), ∃ (s : Nat),
        ListPrefix as as' ∧ s0 ≤ s ∧
        (∀ a ∈ as', inClosedCantor u1 a) ∧
        ∃ L' v', L' ≤ as'.length ∧ v' ≠ y m ∧
          G.step (pair s m) (pairListPrefix (takeBaire x L')
            (buildCantorSeqPrefix (as'.map (fun a => takeCantor a L')) L') L') = some v' := by
    intro s0 as has_cl
    rcases hbad as.length s0 as rfl has_cl with
      ⟨L', s, ws, hkL', hs0s, hws_len, hws_spec, v', hvne, hGstep⟩
    let extra : List Cantor := ws.pmap (fun w hw => Classical.choose hw.2) hws_spec
    have hextra_len : extra.length = ws.length := List.length_pmap
    have hextra_cl : ∀ a ∈ extra, inClosedCantor u1 a := by
      intro a ha
      simp only [extra, List.mem_pmap] at ha
      rcases ha with ⟨w, hw, rfl⟩
      exact (Classical.choose_spec (hws_spec w hw).2).2
    refine ⟨as ++ extra, s, ⟨extra, rfl⟩, hs0s, ?_, L', v', by simp [hextra_len, hws_len]; omega, hvne, ?_⟩
    · intro a ha
      simp only [List.mem_append] at ha
      rcases ha with h1 | h2
      · exact has_cl a h1
      · exact hextra_cl a h2
    · -- Show buildCantorSeqPrefix ((as ++ extra).map ...) L' = buildCantorSeqPrefix (as.map ... ++ ws) L':
      have hlist_eq : (as ++ extra).map (fun a => takeCantor a L') =
          as.map (fun a => takeCantor a L') ++ ws := by
        rw [List.map_append]
        congr 1
        apply List.ext_getElem
        · simp [extra]
        · intro j hj1 hj2
          simp only [List.getElem_map, extra, List.getElem_pmap]
          apply List.ext_getElem
          · rw [takeCantor_length, (hws_spec (ws[j]'hj2) (List.getElem_mem hj2)).1]
          · intro t ht1 ht2
            rw [takeCantor_get]
            exact ((Classical.choose_spec (hws_spec (ws[j]'hj2) (List.getElem_mem hj2)).2).1 t ht2).symm
      rw [hlist_eq]
      exact hGstep
  -- Now run the stage-by-stage diagonalization using an enumeration e of inClosedCantor u1:
  rcases hdom1 with ⟨q0, hne1, ⟨e, he⟩, _⟩
  let State := { st : List Cantor × Nat // ∀ a ∈ st.1, inClosedCantor u1 a }
  let nextExists : (n : Nat) → (st : State) →
      ∃ st' : State,
        ListPrefix (st.1.1 ++ [e n]) st'.1.1 ∧
        st.1.2 + 1 ≤ st'.1.2 ∧
        ∃ L' v', L' ≤ st'.1.1.length ∧ v' ≠ y m ∧
          G.step (pair st'.1.2 m) (pairListPrefix (takeBaire x L')
            (buildCantorSeqPrefix (st'.1.1.map (fun a => takeCantor a L')) L') L') = some v' := by
    intro n st
    have has1_cl : ∀ a ∈ st.1.1 ++ [e n], inClosedCantor u1 a := by
      intro a ha
      simp only [List.mem_append, List.mem_singleton] at ha
      rcases ha with h1 | rfl
      · exact st.2 a h1
      · exact (he (e n)).mpr ⟨n, rfl⟩
    rcases hbad_ext (st.1.2 + 1) (st.1.1 ++ [e n]) has1_cl with
      ⟨as', s, hpref, hs, hcl', hwit⟩
    exact ⟨⟨(as', s), hcl'⟩, hpref, hs, hwit⟩
  let seq : Nat → State :=
    Nat.rec ⟨([], 0), fun _ h => nomatch h⟩ (fun n st => Classical.choose (nextExists n st))
  have hseq_spec : ∀ n,
      ListPrefix ((seq n).1.1 ++ [e n]) (seq (n + 1)).1.1 ∧
      (seq n).1.2 + 1 ≤ (seq (n + 1)).1.2 ∧
      ∃ L' v', L' ≤ (seq (n + 1)).1.1.length ∧ v' ≠ y m ∧
        G.step (pair (seq (n + 1)).1.2 m) (pairListPrefix (takeBaire x L')
          (buildCantorSeqPrefix ((seq (n + 1)).1.1.map (fun a => takeCantor a L')) L') L') = some v' :=
    fun n => Classical.choose_spec (nextExists n (seq n))
  have hlen_grow : ∀ n, (seq n).1.1.length < (seq (n + 1)).1.1.length := by
    intro n
    have h1 := listPrefix_length (hseq_spec n).1
    simp only [List.length_append, List.length_singleton] at h1
    omega
  have hlen_ge : ∀ n, n ≤ (seq n).1.1.length := by
    intro n
    induction n with
    | zero => exact Nat.zero_le _
    | succ k ih => have := hlen_grow k; omega
  have hpref_step : ∀ n, ListPrefix (seq n).1.1 (seq (n + 1)).1.1 := by
    intro n
    exact listPrefix_trans ⟨[e n], rfl⟩ (hseq_spec n).1
  have hpref_le : ∀ {n1 n2}, n1 ≤ n2 → ListPrefix (seq n1).1.1 (seq n2).1.1 := by
    intro n1 n2 h12
    induction h12 with
    | refl => exact listPrefix_refl _
    | step _ ih => exact listPrefix_trans ih (hpref_step _)
  have hs_grow : ∀ n, (seq n).1.2 < (seq (n + 1)).1.2 := by
    intro n
    have h1 := (hseq_spec n).2.1
    omega
  have hs_ge : ∀ n, n ≤ (seq n).1.2 := by
    intro n
    induction n with
    | zero => exact Nat.zero_le _
    | succ k ih => have := hs_grow k; omega
  -- Define the limit listing q : Nat → Cantor:
  let q : Nat → Cantor := fun i =>
    (seq (i + 1)).1.1[i]'(by have := hlen_ge (i + 1); omega)
  have hq_agree : ∀ n i (hi : i < (seq n).1.1.length), q i = (seq n).1.1[i]'hi := by
    intro n i hi
    by_cases hle : i + 1 ≤ n
    · rcases hpref_le hle with ⟨r, hr⟩
      simp only [q]
      have h1 : ((seq (i + 1)).1.1 ++ r)[i]'(by rw [hr]; exact hi) =
          (seq (i + 1)).1.1[i]'(by have := hlen_ge (i + 1); omega) :=
        List.getElem_append_left (by have := hlen_ge (i + 1); omega)
      rw [← h1]
      congr 1
    · rcases hpref_le (by omega : n ≤ i + 1) with ⟨r, hr⟩
      simp only [q]
      have h1 : ((seq n).1.1 ++ r)[i]'(by rw [hr]; have := hlen_ge (i + 1); omega) =
          (seq n).1.1[i]'hi := List.getElem_append_left hi
      rw [← h1]
      congr 1
      exact hr.symm
  have hq_wlist : wListCantor u1 (encodeCantorSeq q) := by
    refine ⟨hne1, ⟨e, he⟩, fun z => ?_⟩
    constructor
    · intro hz
      rcases (he z).mp hz with ⟨n, rfl⟩
      let idx := (seq n).1.1.length
      refine ⟨idx, ?_⟩
      funext t
      rw [decode_encodeCantorSeq]
      have hidx_lt : idx < (seq (n + 1)).1.1.length := hlen_grow n
      rw [hq_agree (n + 1) idx hidx_lt]
      rcases (hseq_spec n).1 with ⟨r, hr⟩
      have hlt_as1 : idx < ((seq n).1.1 ++ [e n]).length := by simp [idx]
      have h1 : (((seq n).1.1 ++ [e n]) ++ r)[idx]'(by rw [hr]; exact hidx_lt) =
          ((seq n).1.1 ++ [e n])[idx]'hlt_as1 := List.getElem_append_left hlt_as1
      have h2 : (seq (n + 1)).1.1[idx]'hidx_lt = ((seq n).1.1 ++ [e n])[idx]'hlt_as1 := by
        rw [← h1]; congr 1; exact hr.symm
      rw [h2, List.getElem_append_right (Nat.le_refl idx)]
      simp [idx]
    · rintro ⟨i, rfl⟩
      have hdec : decodeCantorSeq (encodeCantorSeq q) i = q i := by
        funext t; exact decode_encodeCantorSeq q i t
      rw [hdec]
      exact (seq (i + 1)).2 (q i) (List.getElem_mem _)
  -- Now G(x, encodeCantorSeq q) must converge to y, contradicting bad outputs at s_{n+1} >= n + 1!
  rcases hG (encodeCantorSeq q) hq_wlist with ⟨g, hGeval, hGLim⟩
  rcases hGLim m with ⟨s_lim, hs_lim⟩
  let n := s_lim
  have hs_n1 : s_lim ≤ (seq (n + 1)).1.2 := by have := hs_ge (n + 1); omega
  have hgn : g (pair (seq (n + 1)).1.2 m) = y m := hs_lim (seq (n + 1)).1.2 hs_n1
  rcases (hseq_spec n).2.2 with ⟨L', v', hL'len, hvne, hGstep⟩
  have hqPref : buildCantorSeqPrefix ((seq (n + 1)).1.1.map (fun a => takeCantor a L')) L' =
      takeBaire (encodeCantorSeq q) L' := by
    apply buildCantorSeqPrefix_eq_takeBaire (by simp [hL'len])
    intro i hi hi'
    simp only [List.getElem_map]
    have hi_seq : i < (seq (n + 1)).1.1.length := Nat.lt_of_lt_of_le hi hL'len
    rw [hq_agree (n + 1) i hi_seq]
    exact ⟨takeCantor_length _ _, fun t ht => takeCantor_get _ _ t ht⟩
  rw [hqPref, pairListPrefix_eq_takeBaire x (encodeCantorSeq q) (Nat.le_refl L') (Nat.le_refl L')] at hGstep
  rcases hGeval (pair (seq (n + 1)).1.2 m) with ⟨L2, hL2⟩
  have hm1 := G.mono (pair (seq (n + 1)).1.2 m) _ _ _ (takeBaire_prefix (Nat.le_max_left L' L2)) hGstep
  have hm2 := G.mono (pair (seq (n + 1)).1.2 m) _ _ _ (takeBaire_prefix (Nat.le_max_right L' L2)) hL2
  rw [hm1] at hm2
  injection hm2 with heqv
  rw [hgn] at heqv
  exact hvne heqv

/-! ### Step 5.3: Computing `y` via the second `Lim` -/

/-- Check `hasGoodNode` using finite prefixes `xPref` of `x` and `TPref` of `T`. -/
def isGoodNodePref (G : ContFun) (xPref TPref : List Nat)
    (m v k s0 L : Nat) (us : List (List Bool)) : Bool :=
  us.all (fun w => (TPref[encodeBinStr w]?).getD 0 == 1) &&
  (List.range (L + 1)).all fun L' =>
    let us' := us.map (fun u => u.take L')
    (List.range (L' + 1)).all fun ds =>
      let s := s0 + ds
      (allTuples (L' - k) L').all fun ws =>
        if ws.all (fun w => (TPref[encodeBinStr w]?).getD 0 == 1) then
          let qPref := buildCantorSeqPrefix (us' ++ ws) L'
          let inPref := pairListPrefix xPref qPref L'
          match G.step (pair s m) inPref with
          | some v' => v' == v
          | none => true
        else
          true

def hasGoodNodePref (G : ContFun) (xPref TPref : List Nat) (m v k s0 L : Nat) : Bool :=
  (allTuples k L).any fun us => isGoodNodePref G xPref TPref m v k s0 L us

theorem encodeBinStr_lt_pow (w : List Bool) : encodeBinStr w + 1 < 2 ^ (w.length + 1) := by
  induction w with
  | nil => simp [encodeBinStr]
  | cons b bs ih =>
    simp only [encodeBinStr, List.length_cons]
    have hpow : 2 ^ (bs.length + 1 + 1) = 2 * 2 ^ (bs.length + 1) := by
      rw [Nat.pow_succ, Nat.mul_comm]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · simp only [↓reduceIte]; omega

theorem hasGoodNodePref_eq {G : ContFun} {x T : Baire} {m v k s0 L Lx LT : Nat}
    (hLx : L ≤ Lx) (hLT : 2 ^ (L + 1) ≤ LT) :
    hasGoodNodePref G (takeBaire x Lx) (takeBaire T LT) m v k s0 L =
      hasGoodNode G (takeBaire x L) T m v k s0 L := by
  have hT_eq : ∀ w : List Bool, w.length ≤ L →
      ((takeBaire T LT)[encodeBinStr w]?).getD 0 = T (encodeBinStr w) := by
    intro w hw
    have hlt1 : encodeBinStr w + 1 < 2 ^ (w.length + 1) := encodeBinStr_lt_pow w
    have hpow : 2 ^ (w.length + 1) ≤ 2 ^ (L + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hidx : encodeBinStr w < (takeBaire T LT).length := by rw [takeBaire_length]; omega
    rw [List.getElem?_eq_getElem hidx, Option.getD_some, takeBaire_get]
  have hx_eq : ∀ L' ≤ L, ∀ qPref,
      pairListPrefix (takeBaire x Lx) qPref L' = pairListPrefix (takeBaire x L) qPref L' := by
    intro L' hL' qPref
    apply List.ext_getElem
    · simp [pairListPrefix]
    · intro n h1 h2
      simp only [pairListPrefix, List.getElem_map, List.getElem_range]
      have hn : n < L' := by simp [pairListPrefix] at h1; exact h1
      by_cases hpar : n % 2 == 0
      · simp only [hpar, ↓reduceIte]
        have h1' : n / 2 < (takeBaire x Lx).length := by rw [takeBaire_length]; omega
        have h2' : n / 2 < (takeBaire x L).length := by rw [takeBaire_length]; omega
        rw [List.getElem?_eq_getElem h1', List.getElem?_eq_getElem h2']
        simp only [Option.getD_some, takeBaire_get]
      · simp [hpar]
  simp only [hasGoodNodePref, hasGoodNode]
  -- Prove elementwise equality for us ∈ allTuples k L:
  have hany : ∀ (l : List (List (List Bool))) (f1 f2 : List (List Bool) → Bool),
      (∀ us ∈ l, f1 us = f2 us) → l.any f1 = l.any f2 := by
    intro l f1 f2 h
    induction l with
    | nil => rfl
    | cons a as ih =>
      simp only [List.any_cons, h a (List.mem_cons_self ..),
        ih (fun u hu => h u (List.mem_cons_of_mem _ hu))]
  apply hany
  intro us hus
  have ⟨_, hus_lens⟩ := (allTuples_spec k L us).mp hus
  simp only [isGoodNodePref, isGoodNode, goodAtSublevel]
  have hall_congr : ∀ {α : Type} (l : List α) (f1 f2 : α → Bool),
      (∀ a ∈ l, f1 a = f2 a) → l.all f1 = l.all f2 := by
    intro _ l f1 f2 h
    induction l with
    | nil => rfl
    | cons a as ih =>
      simp only [List.all_cons, h a (List.mem_cons_self ..),
        ih (fun u hu => h u (List.mem_cons_of_mem _ hu))]
  congr 1
  · apply hall_congr
    intro w hw
    rw [hT_eq w (by rw [hus_lens w hw]; exact Nat.le_refl L)]
  · apply hall_congr
    intro L' hL'
    have hL'le : L' ≤ L := by have := List.mem_range.mp hL'; omega
    apply hall_congr
    intro ds _
    apply hall_congr
    intro ws hws
    have ⟨_, hws_lens⟩ := (allTuples_spec (L' - k) L' ws).mp hws
    have hws_congr : ws.all (fun w => ((takeBaire T LT)[encodeBinStr w]?).getD 0 == 1) =
        ws.all (fun w => T (encodeBinStr w) == 1) := by
      apply hall_congr
      intro w hw
      rw [hT_eq w (by rw [hws_lens w hw]; exact hL'le)]
    rw [hws_congr, hx_eq L' hL'le]

/-- At stage `t`, pick the least `code ≤ t` (encoding `(v, (k, s0))`) surviving all `L ≤ t`. -/
def searchBestCode (G : ContFun) (xPref TPref : List Nat) (m t : Nat) : Nat :=
  let found := (List.range (t + 1)).findSome? fun code =>
    let v := (unpair code).1
    let ks := unpair (unpair code).2
    let k := ks.1
    let s0 := ks.2
    if (List.range (t + 1)).all (fun L => hasGoodNodePref G xPref TPref m v k s0 L) then
      some v
    else
      none
  found.getD 0

/-- Extract `x ↾ n` and `T ↾ n` from a prefix `u` of `pairBaire x T`. -/
def extractLeft (u : List Nat) (n : Nat) : List Nat :=
  (List.range n).map fun i => (u[2 * i]?).getD 0

def extractRight (u : List Nat) (n : Nat) : List Nat :=
  (List.range n).map fun i => (u[2 * i + 1]?).getD 0

theorem extractLeft_takeBaire (x T : Baire) {L n : Nat} (hn : 2 * n ≤ L) :
    extractLeft (takeBaire (pairBaire x T) L) n = takeBaire x n := by
  apply List.ext_getElem
  · simp [extractLeft, takeBaire_length]
  · intro i h1 h2
    simp only [extractLeft, List.getElem_map, List.getElem_range]
    rw [takeBaire_get]
    have hi : i < n := by rw [takeBaire_length] at h2; exact h2
    have hidx : 2 * i < (takeBaire (pairBaire x T) L).length := by rw [takeBaire_length]; omega
    rw [List.getElem?_eq_getElem hidx, Option.getD_some, takeBaire_get]
    simp [pairBaire]

theorem extractRight_takeBaire (x T : Baire) {L n : Nat} (hn : 2 * n ≤ L) :
    extractRight (takeBaire (pairBaire x T) L) n = takeBaire T n := by
  apply List.ext_getElem
  · simp [extractRight, takeBaire_length]
  · intro i h1 h2
    simp only [extractRight, List.getElem_map, List.getElem_range]
    rw [takeBaire_get]
    have hi : i < n := by rw [takeBaire_length] at h2; exact h2
    have hidx : 2 * i + 1 < (takeBaire (pairBaire x T) L).length := by rw [takeBaire_length]; omega
    rw [List.getElem?_eq_getElem hidx, Option.getD_some, takeBaire_get]
    simp only [pairBaire]
    have h1' : (2 * i + 1) % 2 = 1 := by omega
    have h2' : (2 * i + 1) / 2 = i := by omega
    simp [h1', h2']

/-- Projection `K''(x, (v1, v2)) = v2` as a `ContFun`. -/
def projThirdContFun : ContFun :=
  mkContFun fun m u => u[4 * m + 3]?

theorem projThirdContFun_eval (x v1 v2 : Baire) :
    evalFun projThirdContFun (pairBaire x (pairBaire v1 v2)) v2 := by
  apply mkContFun_eval
  · intro m L v hv
    have hlt : 4 * m + 3 < (takeBaire (pairBaire x (pairBaire v1 v2)) L).length := by
      apply Classical.byContradiction
      intro hge
      rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hv
      cases hv
    rw [List.getElem?_eq_getElem hlt] at hv
    injection hv with heq
    rw [takeBaire_get] at heq
    simp only [pairBaire] at heq
    have h1 : (4 * m + 3) % 2 = 1 := by omega
    have h2 : (4 * m + 3) / 2 = 2 * m + 1 := by omega
    have h3 : (2 * m + 1) % 2 = 1 := by omega
    have h4 : (2 * m + 1) / 2 = m := by omega
    simp [h1, h2, h3, h4] at heq
    exact heq.symm
  · intro m
    refine ⟨4 * m + 4, ?_⟩
    have hlt : 4 * m + 3 < (takeBaire (pairBaire x (pairBaire v1 v2)) (4 * m + 4)).length := by
      rw [takeBaire_length]; omega
    rw [List.getElem?_eq_getElem hlt, takeBaire_get]
    simp only [pairBaire]
    have h1 : (4 * m + 3) % 2 = 1 := by omega
    have h2 : (4 * m + 3) / 2 = 2 * m + 1 := by omega
    have h3 : (2 * m + 1) % 2 = 1 := by omega
    have h4 : (2 * m + 1) / 2 = m := by omega
    simp [h1, h2, h3, h4]

/-- **Lemma 2:** Every single-valued problem continuously Weihrauch reducible to
    `lim * wList_{2^N, <= omega}` is continuously Weihrauch reducible to `lim * lim`. -/
theorem single_valued_lim_star_wList_to_lim_star_lim {f : Problem}
    (hsv : SingleValued f)
    (hred : RedToCompProd f Lim wListCantor) :
    RedToCompProd f Lim Lim := by
  rcases hred with ⟨H1, H2, K, hspec⟩
  let G : ContFun := foldLimPost H2 K
  let H1' : ContFun := compContFun pruneContFun H1
  let H2' : ContFun := mkContFun fun idx u =>
    let (t, m) := unpair idx
    let need := 2 ^ (t + 1)
    if 2 * need ≤ u.length then
      some (searchBestCode G (extractLeft u t) (extractRight u need) m t)
    else
      none
  refine ⟨H1', H2', projThirdContFun, fun x hdom => ?_⟩
  rcases hspec x hdom with ⟨u1, hH1, hdom1, hstep1⟩
  rcases hdom1 with ⟨q0, hq0⟩
  rcases hstep1 q0 hq0 with ⟨u2_0, _, ⟨v2_0, hv2_0⟩, hstep2_0⟩
  rcases hstep2_0 v2_0 hv2_0 with ⟨y, _, hfy⟩
  have hG_all : ∀ v1, wListCantor u1 v1 → ∃ g, evalFun G (pairBaire x v1) g ∧ Lim g y := by
    intro v1 hv1
    rcases hstep1 v1 hv1 with ⟨u2, hH2, ⟨v2, hv2⟩, hstep2⟩
    rcases hstep2 v2 hv2 with ⟨y', hKy', hfy'⟩
    have hy_eq : y' = y := hsv x y' y hfy' hfy
    subst hy_eq
    exact foldLimPost_spec hH2 hv2 hKy'
  let seq1 := encodeSeqBaire fun s m => if survivesAt u1 (decodeBinStr m) s then 1 else 0
  refine ⟨seq1, compContFun_eval hH1 (pruneContFun_eval u1), ⟨pruneChar u1, prune_lim u1⟩, ?_⟩
  intro v1 hv1
  have hv1_eq : v1 = pruneChar u1 := by
    funext m
    rcases hv1 m with ⟨s1, hs1⟩
    rcases prune_lim u1 m with ⟨s2, hs2⟩
    have h1 := hs1 (max s1 s2) (Nat.le_max_left _ _)
    have h2 := hs2 (max s1 s2) (Nat.le_max_right _ _)
    rw [← h1, h2]
  subst hv1_eq
  let seq2 : Baire := fun idx =>
    let (t, m) := unpair idx
    let need := 2 ^ (t + 1)
    searchBestCode G (takeBaire x t) (takeBaire (pruneChar u1) need) m t
  have hH2'_eval : evalFun H2' (pairBaire x (pruneChar u1)) seq2 := by
    apply mkContFun_eval
    · intro idx L val htrial
      simp only [takeBaire_length] at htrial
      split at htrial
      · rename_i hle
        injection htrial with heq
        have ht_le : (unpair idx).1 ≤ 2 ^ ((unpair idx).1 + 1) := by
          have : ∀ n, n ≤ 2 ^ (n + 1) := by
            intro n; induction n with
            | zero => simp
            | succ k ih =>
              have hpos : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
              rw [Nat.pow_succ]; omega
          exact this _
        rw [extractLeft_takeBaire x (pruneChar u1) (by omega),
            extractRight_takeBaire x (pruneChar u1) hle] at heq
        exact heq.symm
      · cases htrial
    · intro idx
      let t := (unpair idx).1
      let need := 2 ^ (t + 1)
      refine ⟨2 * need, ?_⟩
      simp only [takeBaire_length]
      have hcond : 2 * 2 ^ ((unpair idx).1 + 1) ≤ 2 * need := Nat.le_refl _
      simp only [hcond, ↓reduceIte]
      have ht_le : t ≤ need := by
        have : ∀ n, n ≤ 2 ^ (n + 1) := by
          intro n; induction n with
          | zero => simp
          | succ k ih =>
            have hpos : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
            rw [Nat.pow_succ]; omega
        exact this t
      rw [extractLeft_takeBaire x (pruneChar u1) (by omega),
          extractRight_takeBaire x (pruneChar u1) (Nat.le_refl _)]
  have hLim2 : Lim seq2 y := by
    intro m
    have hex : ∃ code, ∀ L,
        hasGoodNode G (takeBaire x L) (pruneChar u1) m
          (unpair code).1 (unpair (unpair code).2).1 (unpair (unpair code).2).2 L = true := by
      rcases hasGoodNode_complete ⟨q0, hq0⟩ hG_all m with ⟨k, s0, hks⟩
      refine ⟨pair (y m) (pair k s0), fun L => ?_⟩
      simp only [unpair_pair]
      exact hks L
    -- Pick the least surviving code via well-foundedness of Nat:
    let Pcode (code : Nat) : Prop := ∀ L,
      hasGoodNode G (takeBaire x L) (pruneChar u1) m
        (unpair code).1 (unpair (unpair code).2).1 (unpair (unpair code).2).2 L = true
    have hmin : ∃ code, Pcode code ∧ ∀ c < code, ¬ Pcode c := by
      have haux : ∀ n, Pcode n → ∃ code, Pcode code ∧ ∀ c < code, ¬ Pcode c := by
        intro n
        induction n using Nat.strongRecOn with
        | ind n ih =>
          intro hn
          by_cases hlt : ∃ c < n, Pcode c
          · rcases hlt with ⟨c, hcn, hc⟩
            exact ih c hcn hc
          · exact ⟨n, hn, fun c hcn hc => hlt ⟨c, hcn, hc⟩⟩
      rcases hex with ⟨n, hn⟩
      exact haux n hn
    rcases hmin with ⟨codeStar, hStar, hLeast⟩
    have hvStar : (unpair codeStar).1 = y m :=
      hasGoodNode_sound ⟨q0, hq0⟩ hG_all hStar
    -- For every c < codeStar, pick L_c where hasGoodNode fails:
    have hfail : ∀ r ≤ codeStar, ∃ T0, ∀ c < r, ∃ L ≤ T0,
        hasGoodNode G (takeBaire x L) (pruneChar u1) m
          (unpair c).1 (unpair (unpair c).2).1 (unpair (unpair c).2).2 L = false := by
      intro r
      induction r with
      | zero => intro _; exact ⟨0, fun _ h => nomatch h⟩
      | succ r' ih =>
        intro hr
        rcases ih (by omega) with ⟨T1, hT1⟩
        have hnot : ¬ Pcode r' := hLeast r' (by omega)
        rcases Classical.not_forall.mp hnot with ⟨Lr, hLr⟩
        have hLr_false : hasGoodNode G (takeBaire x Lr) (pruneChar u1) m
            (unpair r').1 (unpair (unpair r').2).1 (unpair (unpair r').2).2 Lr = false := by
          cases hb : hasGoodNode G (takeBaire x Lr) (pruneChar u1) m
              (unpair r').1 (unpair (unpair r').2).1 (unpair (unpair r').2).2 Lr
          · rfl
          · exact absurd hb hLr
        refine ⟨max T1 Lr, fun c hc => ?_⟩
        by_cases hcr : c < r'
        · rcases hT1 c hcr with ⟨L, hLT1, hLf⟩
          exact ⟨L, Nat.le_trans hLT1 (Nat.le_max_left _ _), hLf⟩
        · have heq : c = r' := by omega
          subst heq
          exact ⟨Lr, Nat.le_max_right _ _, hLr_false⟩
    rcases hfail codeStar (Nat.le_refl _) with ⟨T0, hT0⟩
    refine ⟨max codeStar T0, fun t ht => ?_⟩
    simp only [decodeSeqBaire, seq2, unpair_pair, searchBestCode]
    -- Show findSome? over range (t + 1) hits codeStar!
    have hfind : ∀ (n : Nat), codeStar < n → n ≤ t + 1 →
        ((List.range n).findSome? fun code =>
          if (List.range (t + 1)).all (fun L =>
              hasGoodNodePref G (takeBaire x t) (takeBaire (pruneChar u1) (2 ^ (t + 1))) m
                (unpair code).1 (unpair (unpair code).2).1 (unpair (unpair code).2).2 L) then
            some (unpair code).1
          else none) = some (unpair codeStar).1 := by
      -- Prove by splitting range (t+1) at codeStar: every c < codeStar returns none, codeStar returns some!
      let F : Nat → Option Nat := fun code =>
        if (List.range (t + 1)).all (fun L =>
            hasGoodNodePref G (takeBaire x t) (takeBaire (pruneChar u1) (2 ^ (t + 1))) m
              (unpair code).1 (unpair (unpair code).2).1 (unpair (unpair code).2).2 L) then
          some (unpair code).1
        else none
      have hnone : ∀ c < codeStar, F c = none := by
        intro c hc
        simp only [F]
        rcases hT0 c hc with ⟨L, hLT0, hLf⟩
        have hLt : L ≤ t := Nat.le_trans hLT0 (Nat.le_trans (Nat.le_max_right _ _) ht)
        have hpow : 2 ^ (L + 1) ≤ 2 ^ (t + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        have heq := hasGoodNodePref_eq (G := G) (x := x) (T := pruneChar u1)
          (m := m) (v := (unpair c).1) (k := (unpair (unpair c).2).1)
          (s0 := (unpair (unpair c).2).2) hLt hpow
        have hall_false : ((List.range (t + 1)).all (fun L =>
            hasGoodNodePref G (takeBaire x t) (takeBaire (pruneChar u1) (2 ^ (t + 1))) m
              (unpair c).1 (unpair (unpair c).2).1 (unpair (unpair c).2).2 L)) = false := by
          cases hb : (List.range (t + 1)).all _
          · rfl
          · exfalso
            have h1 := List.all_eq_true.mp hb L (List.mem_range.mpr (by omega))
            rw [heq, hLf] at h1; cases h1
        simp [hall_false]
      have hsome : F codeStar = some (unpair codeStar).1 := by
        simp only [F]
        have hall_true : ((List.range (t + 1)).all (fun L =>
            hasGoodNodePref G (takeBaire x t) (takeBaire (pruneChar u1) (2 ^ (t + 1))) m
              (unpair codeStar).1 (unpair (unpair codeStar).2).1 (unpair (unpair codeStar).2).2 L)) = true := by
          rw [List.all_eq_true]
          intro L hL
          have hLt : L ≤ t := by have := List.mem_range.mp hL; omega
          have hpow : 2 ^ (L + 1) ≤ 2 ^ (t + 1) := Nat.pow_le_pow_right (by omega) (by omega)
          rw [hasGoodNodePref_eq hLt hpow]
          exact hStar L
        simp [hall_true]
      intro n hcn _
      -- Induct on n:
      have hrange_none : ∀ k ≤ codeStar, (List.range k).findSome? F = none := by
        intro k
        induction k with
        | zero => intro _; rfl
        | succ k' ihk =>
          intro hk'
          rw [List.range_succ, List.findSome?_append, ihk (by omega)]
          simp [List.findSome?, hnone k' (by omega)]
      have hsplit : ∀ d, (List.range (codeStar + 1 + d)).findSome? F = some (unpair codeStar).1 := by
        intro d
        induction d with
        | zero =>
          simp only [Nat.add_zero]
          rw [List.range_succ, List.findSome?_append, hrange_none codeStar (Nat.le_refl _)]
          simp [List.findSome?, hsome]
        | succ d' ihd =>
          have h1 : codeStar + 1 + (d' + 1) = (codeStar + 1 + d') + 1 := by omega
          rw [h1, List.range_succ, List.findSome?_append, ihd]
          rfl
      have heqn : n = codeStar + 1 + (n - (codeStar + 1)) := by omega
      rw [heqn]
      exact hsplit (n - (codeStar + 1))
    have hhit := hfind (t + 1) (by omega) (Nat.le_refl _)
    rw [hhit]
    simp [hvStar]
  refine ⟨seq2, hH2'_eval, ⟨y, hLim2⟩, fun v2 hv2 => ?_⟩
  have hv2_eq : v2 = y := by
    funext m
    rcases hv2 m with ⟨s1, hs1⟩
    rcases hLim2 m with ⟨s2, hs2⟩
    have h1 := hs1 (max s1 s2) (Nat.le_max_left _ _)
    have h2 := hs2 (max s1 s2) (Nat.le_max_right _ _)
    rw [← h1, h2]
  subst v2
  exact ⟨y, projThirdContFun_eval x (pruneChar u1) y, hfy⟩

/-- **Combined Collapse Theorem:** Every single-valued problem continuously Weihrauch reducible to
    `wList_{2^N, <= omega} * wList_{2^N, <= omega}` is continuously Weihrauch reducible to `lim * lim`. -/
theorem single_valued_wList_star_wList_to_lim_star_lim {f : Problem}
    (hsv : SingleValued f)
    (hred : RedToCompProd f wListCantor wListCantor) :
    RedToCompProd f Lim Lim :=
  single_valued_lim_star_wList_to_lim_star_lim hsv
    (single_valued_wList_star_wList_to_lim_star_wList hsv hred)

/-! ## Section 6: Separation `UC_{N^N} </=_W^{top} lim * lim` and Resolution of Open Question 13 -/

/-- The canonical Pi^0_3-complete set on Baire space:
    `inQ γ` holds iff every row `j` of `γ` is eventually `0`. -/
def inQ (γ : Baire) : Prop :=
  ∀ j, ∃ t0, ∀ t, t0 ≤ t → γ (pair j t) = 0

/-- 3-fold monotone approximation `alphaOf γ k t s ∈ {0, 1}`. -/
def alphaOf (γ : Baire) (k t s : Nat) : Nat :=
  if (List.range (k + 1)).any (fun j =>
      (List.range (s + 1)).any (fun t' => (decide (t ≤ t')) && (γ (pair j t') != 0))) then
    1
  else
    0

def alphaOfPref (gPref : List Nat) (k t s : Nat) : Nat :=
  if (List.range (k + 1)).any (fun j =>
      (List.range (s + 1)).any (fun t' =>
        (decide (t ≤ t')) && ((gPref[pair j t']?).getD 0 != 0))) then
    1
  else
    0

theorem alphaOfPref_eq (γ : Baire) (k t s L : Nat) (hL : pair k s < L) :
    alphaOfPref (takeBaire γ L) k t s = alphaOf γ k t s := by
  have hle : ∀ j ≤ k, ∀ t' ≤ s, pair j t' < L := by
    intro j hj t' ht'
    have h1 : pair j t' ≤ pair k s := by
      unfold pair
      have htri : tri (j + t') ≤ tri (k + s) := tri_mono (by omega)
      omega
    omega
  simp only [alphaOfPref, alphaOf]
  have hany_congr : ∀ (l : List Nat) (f1 f2 : Nat → Bool),
      (∀ a ∈ l, f1 a = f2 a) → l.any f1 = l.any f2 := by
    intro l f1 f2 h
    induction l with
    | nil => rfl
    | cons a as ih =>
      simp only [List.any_cons, h a (List.mem_cons_self ..),
        ih (fun u hu => h u (List.mem_cons_of_mem _ hu))]
  have hinner : ((List.range (k + 1)).any fun j =>
      (List.range (s + 1)).any fun t' => decide (t ≤ t') && (((takeBaire γ L)[pair j t']?).getD 0 != 0)) =
      ((List.range (k + 1)).any fun j =>
      (List.range (s + 1)).any fun t' => decide (t ≤ t') && (γ (pair j t') != 0)) := by
    apply hany_congr
    intro j hj
    have hjk : j ≤ k := by have := List.mem_range.mp hj; omega
    apply hany_congr
    intro t' ht'
    have ht's : t' ≤ s := by have := List.mem_range.mp ht'; omega
    have hidx : pair j t' < (takeBaire γ L).length := by rw [takeBaire_length]; exact hle j hjk t' ht's
    rw [List.getElem?_eq_getElem hidx, Option.getD_some, takeBaire_get]
  rw [hinner]

theorem alphaOf_eq_one_iff (γ : Baire) (k t s : Nat) :
    alphaOf γ k t s = 1 ↔ ∃ j ≤ k, ∃ t' ≤ s, t ≤ t' ∧ γ (pair j t') ≠ 0 := by
  simp only [alphaOf]
  split
  · rename_i h
    simp only [true_iff]
    simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at h
    rcases h with ⟨j, hj, t', ht', hle, hne⟩
    exact ⟨j, by omega, t', by omega, hle, hne⟩
  · rename_i h
    simp only [Nat.zero_ne_one, false_iff]
    rintro ⟨j, hj, t', ht', hle, hne⟩
    apply h
    simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne]
    exact ⟨j, by omega, t', by omega, hle, hne⟩

theorem alphaOf_zero_or_one (γ : Baire) (k t s : Nat) :
    alphaOf γ k t s = 0 ∨ alphaOf γ k t s = 1 := by
  unfold alphaOf; split <;> simp

/-- Well-founded least stabilization point of a sequence `f : Nat → Nat` converging to `limVal`. -/
theorem exists_least_stab {f : Nat → Nat} {limVal : Nat}
    (hconv : ∃ s0, ∀ s, s0 ≤ s → f s = limVal) :
    ∃ s0, (∀ s, s0 ≤ s → f s = limVal) ∧ (s0 = 0 ∨ f (s0 - 1) ≠ limVal) := by
  have haux : ∀ n, (∀ s, n ≤ s → f s = limVal) →
      ∃ s0, (∀ s, s0 ≤ s → f s = limVal) ∧ (s0 = 0 ∨ f (s0 - 1) ≠ limVal) := by
    intro n
    induction n with
    | zero => intro h; exact ⟨0, h, Or.inl rfl⟩
    | succ k ih =>
      intro h
      by_cases hk : f k = limVal
      · apply ih
        intro s hs
        by_cases hsk : s = k
        · subst hsk; exact hk
        · exact h s (by omega)
      · exact ⟨k + 1, h, Or.inr (by simp [hk])⟩
  rcases hconv with ⟨n, hn⟩
  exact haux n hn

theorem least_stab_unique {f : Nat → Nat} {v1 v2 s1 s2 : Nat}
    (h1 : ∀ s, s1 ≤ s → f s = v1) (hm1 : s1 = 0 ∨ f (s1 - 1) ≠ v1)
    (h2 : ∀ s, s2 ≤ s → f s = v2) (hm2 : s2 = 0 ∨ f (s2 - 1) ≠ v2) :
    v1 = v2 ∧ s1 = s2 := by
  have hv : v1 = v2 := by
    have a := h1 (max s1 s2) (Nat.le_max_left _ _)
    have b := h2 (max s1 s2) (Nat.le_max_right _ _)
    rw [← a, b]
  subst hv
  refine ⟨rfl, ?_⟩
  by_cases hlt : s1 < s2
  · rcases hm2 with rfl | hne
    · omega
    · exact absurd (h1 (s2 - 1) (by omega)) hne
  · by_cases hgt : s2 < s1
    · rcases hm1 with rfl | hne
      · omega
      · exact absurd (h2 (s1 - 1) (by omega)) hne
    · omega

/-- Check whether a finite prefix `w : List Nat` violates any local constraint of the unique-path
    tree encoding the 3-fold limit of `alphaOf γ`. -/
def badPrefixOf (gPref : List Nat) (w : List Nat) : Bool :=
  let L := w.length
  let bad0 : Bool := match w[0]? with | some a => decide (1 < a) | none => false
  let badB : Bool := (List.range L).any fun k =>
    match w[4 * k + 2]? with | some b => decide (1 < b) | none => false
  let badC : Bool := (List.range L).any fun p =>
    match w[4 * p + 4]? with | some c => decide (1 < c) | none => false
  let badAStab : Bool :=
    match w[0]?, w[1]? with
    | some a, some k0 =>
      (List.range L).any fun k =>
        match w[4 * k + 2]? with
        | some bk => (decide (k0 ≤ k) && (bk != a)) || (decide (k0 == k + 1) && (bk == a))
        | none => false
    | _, _ => false
  let badBStab : Bool :=
    (List.range L).any fun k =>
      match w[4 * k + 2]?, w[4 * k + 3]? with
      | some bk, some tk =>
        (List.range L).any fun t =>
          match w[4 * pair k t + 4]? with
          | some ckt => (decide (tk ≤ t) && (ckt != bk)) || (decide (tk == t + 1) && (ckt == bk))
          | none => false
      | _, _ => false
  let badCStab : Bool :=
    (List.range L).any fun k =>
      (List.range L).any fun t =>
        match w[4 * pair k t + 4]?, w[4 * pair k t + 5]? with
        | some ckt, some skt =>
          (List.range L).any fun s =>
            let val := alphaOfPref gPref k t s
            (decide (skt ≤ s) && (val != ckt)) || (decide (skt == s + 1) && (val == ckt))
        | _, _ => false
  bad0 || badB || badC || badAStab || badBStab || badCStab

def badPrefixOfFull (γ : Baire) (w : List Nat) : Bool :=
  badPrefixOf (takeBaire γ (pair w.length w.length + 1)) w

/-- Continuous reduction from `γ : Baire` to a closed set `treeOf γ ∈ dom UCBaire`. -/
def treeOfContFun : ContFun :=
  mkContFun fun n u =>
    let w := decodeNatStr n
    let need := pair w.length w.length + 1
    if need ≤ u.length then
      if badPrefixOf (u.take need) w then some n else some (encodeNatStr [2])
    else
      none

def treeOf (γ : Baire) : Baire :=
  fun n =>
    let w := decodeNatStr n
    if badPrefixOfFull γ w then n else encodeNatStr [2]

theorem treeOfContFun_eval (γ : Baire) : evalFun treeOfContFun γ (treeOf γ) := by
  apply mkContFun_eval
  · intro n L val htrial
    simp only [takeBaire_length] at htrial
    split at htrial
    · rename_i hle
      have htake : (takeBaire γ L).take (pair (decodeNatStr n).length (decodeNatStr n).length + 1) =
          takeBaire γ (pair (decodeNatStr n).length (decodeNatStr n).length + 1) := by
        apply List.ext_getElem
        · simp [List.length_take, takeBaire_length, hle]
        · intro i h1 h2
          simp only [List.getElem_take]
          rw [takeBaire_get, takeBaire_get]
      rw [htake] at htrial
      simp only [treeOf, badPrefixOfFull]
      by_cases hb : badPrefixOf (takeBaire γ (pair (decodeNatStr n).length (decodeNatStr n).length + 1))
          (decodeNatStr n) = true
      · simp [hb] at htrial ⊢; exact htrial.symm
      · simp [hb] at htrial ⊢; exact htrial.symm
    · cases htrial
  · intro n
    let need := pair (decodeNatStr n).length (decodeNatStr n).length + 1
    refine ⟨need, ?_⟩
    simp only [takeBaire_length]
    have hcond : pair (decodeNatStr n).length (decodeNatStr n).length + 1 ≤ need := Nat.le_refl _
    simp only [hcond, ↓reduceIte]
    have htake : (takeBaire γ need).take need = takeBaire γ need := by
      rw [List.take_of_length_le]; rw [takeBaire_length]; exact Nat.le_refl _
    rw [htake]
    simp only [treeOf, badPrefixOfFull]
    by_cases hb : badPrefixOf (takeBaire γ (pair (decodeNatStr n).length (decodeNatStr n).length + 1)) (decodeNatStr n) = true <;>
      simp [need, hb]

theorem inClosedBaire_treeOf_iff (γ x : Baire) :
    inClosedBaire (treeOf γ) x ↔ ∀ L, badPrefixOfFull γ (takeBaire x L) = false := by
  constructor
  · intro hcl L
    cases hb : badPrefixOfFull γ (takeBaire x L)
    · rfl
    · exfalso
      let n := encodeNatStr (takeBaire x L)
      have htn : treeOf γ n = n := by
        simp only [treeOf, n, decode_encodeNatStr, hb, ↓reduceIte]
      apply hcl n
      rw [htn]
      simp only [n, decode_encodeNatStr]
      intro i hi
      exact takeBaire_get x L i hi
  · intro hall n hpref
    simp only [treeOf] at hpref
    split at hpref
    · rename_i hbad
      let w := decodeNatStr n
      have htake : takeBaire x w.length = w := by
        apply List.ext_getElem
        · rw [takeBaire_length]
        · intro i h1 h2
          rw [takeBaire_get, hpref i h2]
      have hf := hall w.length
      rw [htake, hbad] at hf
      cases hf
    · rw [decode_encodeNatStr] at hpref
      have hx0 : x 0 = 2 := (hpref 0 (by simp)).symm
      have hf := hall 1
      simp only [badPrefixOfFull, badPrefixOf, takeBaire, List.nil_append, List.length_singleton] at hf
      rw [hx0] at hf
      simp at hf

/-- Every `treeOf γ` has a unique infinite path `x`, and `x 0 = 0 ↔ inQ γ`. -/
theorem treeOf_unique_path (γ : Baire) :
    ∃ x : Baire, UCBaire (treeOf γ) x ∧ (x 0 = 0 ↔ inQ γ) := by
  -- 1. Define c(k, t) = lim_s alphaOf γ k t s and its least stabilization s_{k, t}:
  have hc_exists : ∀ k t, ∃ ckt skt,
      (ckt = 0 ∨ ckt = 1) ∧
      (∀ s, skt ≤ s → alphaOf γ k t s = ckt) ∧
      (skt = 0 ∨ alphaOf γ k t (skt - 1) ≠ ckt) := by
    intro k t
    by_cases h1 : ∃ s, alphaOf γ k t s = 1
    · rcases h1 with ⟨s1, hs1⟩
      have hconv : ∃ s0, ∀ s, s0 ≤ s → alphaOf γ k t s = 1 := by
        refine ⟨s1, fun s hs => ?_⟩
        rw [alphaOf_eq_one_iff] at hs1 ⊢
        rcases hs1 with ⟨j, hj, t', ht', hle, hne⟩
        exact ⟨j, hj, t', Nat.le_trans ht' hs, hle, hne⟩
      rcases exists_least_stab hconv with ⟨skt, hstab, hmin⟩
      exact ⟨1, skt, Or.inr rfl, hstab, hmin⟩
    · refine ⟨0, 0, Or.inl rfl, fun s _ => ?_, Or.inl rfl⟩
      rcases alphaOf_zero_or_one γ k t s with h0 | h1'
      · exact h0
      · exact absurd ⟨s, h1'⟩ h1
  let cFn : Nat → Nat → Nat := fun k t => Classical.choose (hc_exists k t)
  let sFn : Nat → Nat → Nat := fun k t => Classical.choose (Classical.choose_spec (hc_exists k t))
  have hc_spec : ∀ k t, (cFn k t = 0 ∨ cFn k t = 1) ∧
      (∀ s, sFn k t ≤ s → alphaOf γ k t s = cFn k t) ∧
      (sFn k t = 0 ∨ alphaOf γ k t (sFn k t - 1) ≠ cFn k t) :=
    fun k t => Classical.choose_spec (Classical.choose_spec (hc_exists k t))
  have hc_one_iff : ∀ k t, cFn k t = 1 ↔ ∃ j ≤ k, ∃ t', t ≤ t' ∧ γ (pair j t') ≠ 0 := by
    intro k t
    constructor
    · intro h1
      have h := (hc_spec k t).2.1 (sFn k t) (Nat.le_refl _)
      rw [h1, alphaOf_eq_one_iff] at h
      rcases h with ⟨j, hj, t', _, hle, hne⟩
      exact ⟨j, hj, t', hle, hne⟩
    · rintro ⟨j, hj, t', hle, hne⟩
      have h := (hc_spec k t).2.1 (max (sFn k t) t') (Nat.le_max_left _ _)
      have ha1 : alphaOf γ k t (max (sFn k t) t') = 1 :=
        (alphaOf_eq_one_iff ..).mpr ⟨j, hj, t', Nat.le_max_right _ _, hle, hne⟩
      rw [ha1] at h; exact h.symm
  -- 2. Define b(k) = lim_t cFn k t and its least stabilization t_k:
  have hb_exists : ∀ k, ∃ bk tk,
      (bk = 0 ∨ bk = 1) ∧
      (∀ t, tk ≤ t → cFn k t = bk) ∧
      (tk = 0 ∨ cFn k (tk - 1) ≠ bk) := by
    intro k
    by_cases h0 : ∃ t0, cFn k t0 = 0
    · rcases h0 with ⟨t0, ht0⟩
      have hconv : ∃ t1, ∀ t, t1 ≤ t → cFn k t = 0 := by
        refine ⟨t0, fun t ht => ?_⟩
        rcases (hc_spec k t).1 with hcz | hc1
        · exact hcz
        · exfalso
          rcases (hc_one_iff k t).mp hc1 with ⟨j, hj, t', hle, hne⟩
          have ht01 : cFn k t0 = 1 := (hc_one_iff k t0).mpr ⟨j, hj, t', Nat.le_trans ht hle, hne⟩
          rw [ht0] at ht01; cases ht01
      rcases exists_least_stab hconv with ⟨tk, hstab, hmin⟩
      exact ⟨0, tk, Or.inl rfl, hstab, hmin⟩
    · refine ⟨1, 0, Or.inr rfl, fun t _ => ?_, Or.inl rfl⟩
      rcases (hc_spec k t).1 with hcz | hc1
      · exact absurd ⟨t, hcz⟩ h0
      · exact hc1
  let bFn : Nat → Nat := fun k => Classical.choose (hb_exists k)
  let tFn : Nat → Nat := fun k => Classical.choose (Classical.choose_spec (hb_exists k))
  have hb_spec : ∀ k, (bFn k = 0 ∨ bFn k = 1) ∧
      (∀ t, tFn k ≤ t → cFn k t = bFn k) ∧
      (tFn k = 0 ∨ cFn k (tFn k - 1) ≠ bFn k) :=
    fun k => Classical.choose_spec (Classical.choose_spec (hb_exists k))
  have hb_zero_iff : ∀ k, bFn k = 0 ↔ ∀ j ≤ k, ∃ t0, ∀ t, t0 ≤ t → γ (pair j t) = 0 := by
    intro k
    constructor
    · intro h0 j hj
      refine ⟨tFn k, fun t ht => ?_⟩
      apply Classical.byContradiction
      intro hne
      have hc1 : cFn k t = 1 := (hc_one_iff k t).mpr ⟨j, hj, t, Nat.le_refl t, hne⟩
      have hc0 : cFn k t = 0 := by rw [(hb_spec k).2.1 t ht, h0]
      rw [hc0] at hc1; cases hc1
    · intro hall
      have hmax : ∀ r ≤ k + 1, ∃ T0, ∀ j < r, ∀ t, T0 ≤ t → γ (pair j t) = 0 := by
        intro r
        induction r with
        | zero => intro _; exact ⟨0, fun _ h => nomatch h⟩
        | succ r' ih =>
          intro hr
          rcases ih (by omega) with ⟨T1, hT1⟩
          rcases hall r' (by omega) with ⟨T2, hT2⟩
          refine ⟨max T1 T2, fun j hj t ht => ?_⟩
          by_cases hjr : j < r'
          · exact hT1 j hjr t (Nat.le_trans (Nat.le_max_left _ _) ht)
          · have heq : j = r' := by omega
            subst heq
            exact hT2 t (Nat.le_trans (Nat.le_max_right _ _) ht)
      rcases hmax (k + 1) (Nat.le_refl _) with ⟨T0, hT0⟩
      have hc0 : cFn k (max (tFn k) T0) = 0 := by
        rcases (hc_spec k (max (tFn k) T0)).1 with hcz | hc1
        · exact hcz
        · exfalso
          rcases (hc_one_iff k _).mp hc1 with ⟨j, hj, t', hle, hne⟩
          exact hne (hT0 j (by omega) t' (Nat.le_trans (Nat.le_max_right _ _) hle))
      have heq := (hb_spec k).2.1 (max (tFn k) T0) (Nat.le_max_left _ _)
      rw [hc0] at heq; exact heq.symm
  -- 3. Define a = lim_k bFn k and its least stabilization k0:
  have ha_exists : ∃ a k0,
      (a = 0 ∨ a = 1) ∧
      (∀ k, k0 ≤ k → bFn k = a) ∧
      (k0 = 0 ∨ bFn (k0 - 1) ≠ a) := by
    by_cases h1 : ∃ k1, bFn k1 = 1
    · rcases h1 with ⟨k1, hk1⟩
      have hconv : ∃ k0, ∀ k, k0 ≤ k → bFn k = 1 := by
        refine ⟨k1, fun k hk => ?_⟩
        rcases (hb_spec k).1 with hbz | hb1
        · exfalso
          have h0 := (hb_zero_iff k).mp hbz
          have hk10 : bFn k1 = 0 := (hb_zero_iff k1).mpr (fun j hj => h0 j (Nat.le_trans hj hk))
          rw [hk1] at hk10; cases hk10
        · exact hb1
      rcases exists_least_stab hconv with ⟨k0, hstab, hmin⟩
      exact ⟨1, k0, Or.inr rfl, hstab, hmin⟩
    · refine ⟨0, 0, Or.inl rfl, fun k _ => ?_, Or.inl rfl⟩
      rcases (hb_spec k).1 with hbz | hb1
      · exact hbz
      · exact absurd ⟨k, hb1⟩ h1
  rcases ha_exists with ⟨aVal, k0Val, ha01, haStab, haMin⟩
  have ha_zero_iff : aVal = 0 ↔ inQ γ := by
    constructor
    · intro h0 j
      have hbj : bFn (max k0Val j) = 0 := by rw [haStab _ (Nat.le_max_left _ _), h0]
      exact (hb_zero_iff _).mp hbj j (Nat.le_max_right _ _)
    · intro hQ
      have hbk0 : bFn k0Val = 0 := (hb_zero_iff k0Val).mpr (fun j _ => hQ j)
      have heq := haStab k0Val (Nat.le_refl _)
      rw [hbk0] at heq; exact heq.symm
  -- 4. Assemble the path xStar:
  let xStar : Baire := fun idx =>
    if idx = 0 then aVal
    else if idx = 1 then k0Val
    else if idx % 4 = 2 then bFn (idx / 4)
    else if idx % 4 = 3 then tFn (idx / 4)
    else if idx % 4 = 0 then cFn (unpair (idx / 4 - 1)).1 (unpair (idx / 4 - 1)).2
    else sFn (unpair (idx / 4 - 1)).1 (unpair (idx / 4 - 1)).2
  have hx0 : xStar 0 = aVal := rfl
  have hx1 : xStar 1 = k0Val := rfl
  have hxB : ∀ k, xStar (4 * k + 2) = bFn k := by
    intro k; simp only [xStar]
    have h2 : 4 * k + 2 ≠ 1 := by omega
    have h3 : (4 * k + 2) % 4 = 2 := by omega
    have h4 : (4 * k + 2) / 4 = k := by omega
    simp [h2, h3, h4]
  have hxT : ∀ k, xStar (4 * k + 3) = tFn k := by
    intro k; simp only [xStar]
    have h2 : 4 * k + 3 ≠ 1 := by omega
    have h3 : (4 * k + 3) % 4 = 3 := by omega
    have h4 : (4 * k + 3) / 4 = k := by omega
    simp [h2, h3, h4]
  have hxC : ∀ k t, xStar (4 * pair k t + 4) = cFn k t := by
    intro k t; simp only [xStar]
    have h2 : 4 * pair k t + 4 ≠ 1 := by omega
    have h3 : (4 * pair k t + 4) % 4 = 0 := by omega
    simp [h2, h3, unpair_pair]
  have hxS : ∀ k t, xStar (4 * pair k t + 5) = sFn k t := by
    intro k t; simp only [xStar]
    have h2 : 4 * pair k t + 5 ≠ 1 := by omega
    have h3 : (4 * pair k t + 5) % 4 = 1 := by omega
    have h4 : (4 * pair k t + 5) / 4 - 1 = pair k t := by omega
    simp [h2, h3, h4, unpair_pair]
  -- 5. Verify xStar ∈ inClosedBaire (treeOf γ):
  have hxStar_in : inClosedBaire (treeOf γ) xStar := by
    rw [inClosedBaire_treeOf_iff]
    intro L
    simp only [badPrefixOfFull, badPrefixOf, takeBaire_length]
    -- Show each of the 6 boolean flags is false:
    have hnot_or : ∀ a b : Bool, a = false → b = false → (a || b) = false := by
      intro a b ha hb; rw [ha, hb]; rfl
    have hget : ∀ i, ((takeBaire xStar L)[i]? = some (xStar i) ∧ i < L) ∨ ((takeBaire xStar L)[i]? = none ∧ L ≤ i) := by
      intro i
      by_cases hi : i < L
      · left; refine ⟨?_, hi⟩
        have hlt : i < (takeBaire xStar L).length := by rw [takeBaire_length]; exact hi
        rw [List.getElem?_eq_getElem hlt, takeBaire_get]
      · right; refine ⟨?_, by omega⟩
        rw [List.getElem?_eq_none (by rw [takeBaire_length]; omega)]
    have hf1 : (match (takeBaire xStar L)[0]? with | some a => decide (1 < a) | none => false) = false := by
      rcases hget 0 with ⟨hg, _⟩ | ⟨hg, _⟩
      · rw [hg, hx0]; rcases ha01 with h | h <;> simp [h]
      · rw [hg]
    have hf2 : ((List.range L).any fun k =>
        match (takeBaire xStar L)[4 * k + 2]? with | some b => decide (1 < b) | none => false) = false := by
      cases hb : (List.range L).any _
      · rfl
      · exfalso
        rcases List.any_eq_true.mp hb with ⟨k, _, hk⟩
        rcases hget (4 * k + 2) with ⟨hg, _⟩ | ⟨hg, _⟩
        · rw [hg, hxB k] at hk; rcases (hb_spec k).1 with h | h <;> simp [h] at hk
        · rw [hg] at hk; cases hk
    have hf3 : ((List.range L).any fun p =>
        match (takeBaire xStar L)[4 * p + 4]? with | some c => decide (1 < c) | none => false) = false := by
      cases hb : (List.range L).any _
      · rfl
      · exfalso
        rcases List.any_eq_true.mp hb with ⟨p, _, hp⟩
        rcases hget (4 * p + 4) with ⟨hg, _⟩ | ⟨hg, _⟩
        · have heqp : pair (unpair p).1 (unpair p).2 = p := pair_unpair p
          rw [← heqp] at hg hp
          rw [hg, hxC] at hp
          rcases (hc_spec (unpair p).1 (unpair p).2).1 with h | h <;> simp [h] at hp
        · rw [hg] at hp; cases hp
    have hf4 : (match (takeBaire xStar L)[0]?, (takeBaire xStar L)[1]? with
        | some a, some k0 =>
          (List.range L).any fun k =>
            match (takeBaire xStar L)[4 * k + 2]? with
            | some bk => (decide (k0 ≤ k) && (bk != a)) || (decide (k0 == k + 1) && (bk == a))
            | none => false
        | _, _ => false) = false := by
      rcases hget 0 with ⟨hg0, _⟩ | ⟨hg0, _⟩
      · rcases hget 1 with ⟨hg1, _⟩ | ⟨hg1, _⟩
        · rw [hg0, hg1, hx0, hx1]
          dsimp only
          cases hb : (List.range L).any _
          · rfl
          · exfalso
            rcases List.any_eq_true.mp hb with ⟨k, _, hk⟩
            rcases hget (4 * k + 2) with ⟨hgk, _⟩ | ⟨hgk, _⟩
            · rw [hgk, hxB k] at hk
              simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq] at hk
              rcases hk with ⟨hle, hne⟩ | ⟨heq, hbk⟩
              · exact hne (haStab k hle)
              · rcases haMin with hz | hne
                · omega
                · have hsub : k0Val - 1 = k := by omega
                  rw [hsub] at hne; exact hne hbk
            · rw [hgk] at hk; cases hk
        · rw [hg0, hg1]
      · rw [hg0]
    have hf5 : ((List.range L).any fun k =>
        match (takeBaire xStar L)[4 * k + 2]?, (takeBaire xStar L)[4 * k + 3]? with
        | some bk, some tk =>
          (List.range L).any fun t =>
            match (takeBaire xStar L)[4 * pair k t + 4]? with
            | some ckt => (decide (tk ≤ t) && (ckt != bk)) || (decide (tk == t + 1) && (ckt == bk))
            | none => false
        | _, _ => false) = false := by
      cases hb : (List.range L).any _
      · rfl
      · exfalso
        rcases List.any_eq_true.mp hb with ⟨k, _, hk⟩
        rcases hget (4 * k + 2) with ⟨hg2, _⟩ | ⟨hg2, _⟩
        · rcases hget (4 * k + 3) with ⟨hg3, _⟩ | ⟨hg3, _⟩
          · rw [hg2, hg3, hxB k, hxT k] at hk
            rcases List.any_eq_true.mp hk with ⟨t, _, ht⟩
            rcases hget (4 * pair k t + 4) with ⟨hgc, _⟩ | ⟨hgc, _⟩
            · rw [hgc, hxC k t] at ht
              simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq] at ht
              rcases ht with ⟨hle, hne⟩ | ⟨heq, hck⟩
              · exact hne ((hb_spec k).2.1 t hle)
              · rcases (hb_spec k).2.2 with hz | hne
                · omega
                · have hsub : tFn k - 1 = t := by omega
                  rw [hsub] at hne; exact hne hck
            · rw [hgc] at ht; cases ht
          · rw [hg2, hg3] at hk; cases hk
        · rw [hg2] at hk; cases hk
    have hf6 : ((List.range L).any fun k =>
        (List.range L).any fun t =>
          match (takeBaire xStar L)[4 * pair k t + 4]?, (takeBaire xStar L)[4 * pair k t + 5]? with
          | some ckt, some skt =>
            (List.range L).any fun s =>
              let val := alphaOfPref (takeBaire γ (pair L L + 1)) k t s
              (decide (skt ≤ s) && (val != ckt)) || (decide (skt == s + 1) && (val == ckt))
          | _, _ => false) = false := by
      cases hb : (List.range L).any _
      · rfl
      · exfalso
        rcases List.any_eq_true.mp hb with ⟨k, hkL, hk⟩
        rcases List.any_eq_true.mp hk with ⟨t, _, ht⟩
        rcases hget (4 * pair k t + 4) with ⟨hgc, _⟩ | ⟨hgc, _⟩
        · rcases hget (4 * pair k t + 5) with ⟨hgs, _⟩ | ⟨hgs, _⟩
          · rw [hgc, hgs, hxC k t, hxS k t] at ht
            rcases List.any_eq_true.mp ht with ⟨s, hsL, hs⟩
            have hks_lt : pair k s < pair L L + 1 := by
              have hk' : k < L := List.mem_range.mp hkL
              have hs' : s < L := List.mem_range.mp hsL
              have hle : pair k s ≤ pair L L := by
                unfold pair; have := tri_mono (by omega : k + s ≤ L + L); omega
              omega
            rw [alphaOfPref_eq γ k t s _ hks_lt] at hs
            simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq] at hs
            rcases hs with ⟨hle, hne⟩ | ⟨heq, hval⟩
            · exact hne ((hc_spec k t).2.1 s hle)
            · rcases (hc_spec k t).2.2 with hz | hne
              · omega
              · have hsub : sFn k t - 1 = s := by omega
                rw [hsub] at hne; exact hne hval
          · rw [hgc, hgs] at ht; cases ht
        · rw [hgc] at ht; cases ht
    exact hnot_or _ _ (hnot_or _ _ (hnot_or _ _ (hnot_or _ _ (hnot_or _ _ hf1 hf2) hf3) hf4) hf5) hf6
  -- 6. Verify uniqueness: any x' ∈ inClosedBaire (treeOf γ) equals xStar!
  refine ⟨xStar, ⟨hxStar_in, ?_⟩, ha_zero_iff⟩
  intro x' hx'
  have hall' := (inClosedBaire_treeOf_iff γ x').mp hx'
  -- Helper: extract that none of the 6 flags in badPrefixOfFull γ (takeBaire x' L) is true:
  have hget' : ∀ L i (hi : i < L), (takeBaire x' L)[i]? = some (x' i) := by
    intro L i hi
    have hlt : i < (takeBaire x' L).length := by rw [takeBaire_length]; exact hi
    rw [List.getElem?_eq_getElem hlt, takeBaire_get]
  -- First, c and s agree for all k, t:
  have hcs_eq : ∀ k t, x' (4 * pair k t + 4) = cFn k t ∧ x' (4 * pair k t + 5) = sFn k t := by
    intro k t
    apply least_stab_unique (f := alphaOf γ k t)
    · intro s hs
      let L := max (4 * pair k t + 6) (max (k + 1) (max (t + 1) (s + 1)))
      have hf := hall' L
      simp only [badPrefixOfFull, badPrefixOf, takeBaire_length, Bool.or_eq_false_iff] at hf
      have hf6 := hf.2
      apply Classical.byContradiction
      intro hne
      have htrue : ((List.range L).any fun k' => (List.range L).any fun t' =>
          match (takeBaire x' L)[4 * pair k' t' + 4]?, (takeBaire x' L)[4 * pair k' t' + 5]? with
          | some ckt, some skt =>
            (List.range L).any fun s' =>
              let val := alphaOfPref (takeBaire γ (pair L L + 1)) k' t' s'
              (decide (skt ≤ s') && (val != ckt)) || (decide (skt == s' + 1) && (val == ckt))
          | _, _ => false) = true := by
        rw [List.any_eq_true]
        refine ⟨k, List.mem_range.mpr (by omega), ?_⟩
        rw [List.any_eq_true]
        refine ⟨t, List.mem_range.mpr (by omega), ?_⟩
        rw [hget' L (4 * pair k t + 4) (by omega), hget' L (4 * pair k t + 5) (by omega)]
        rw [List.any_eq_true]
        refine ⟨s, List.mem_range.mpr (by omega), ?_⟩
        have hks_lt : pair k s < pair L L + 1 := by
          have : pair k s ≤ pair L L := by unfold pair; have := tri_mono (by omega : k + s ≤ L + L); omega
          omega
        rw [alphaOfPref_eq γ k t s _ hks_lt]
        simp [hs, hne]
      rw [hf6] at htrue; cases htrue
    · by_cases hz : x' (4 * pair k t + 5) = 0
      · exact Or.inl hz
      · right
        let s := x' (4 * pair k t + 5) - 1
        let L := max (4 * pair k t + 6) (max (k + 1) (max (t + 1) (s + 1)))
        have hf := hall' L
        simp only [badPrefixOfFull, badPrefixOf, takeBaire_length, Bool.or_eq_false_iff] at hf
        have hf6 := hf.2
        intro heq
        have htrue : ((List.range L).any fun k' => (List.range L).any fun t' =>
            match (takeBaire x' L)[4 * pair k' t' + 4]?, (takeBaire x' L)[4 * pair k' t' + 5]? with
            | some ckt, some skt =>
              (List.range L).any fun s' =>
                let val := alphaOfPref (takeBaire γ (pair L L + 1)) k' t' s'
                (decide (skt ≤ s') && (val != ckt)) || (decide (skt == s' + 1) && (val == ckt))
            | _, _ => false) = true := by
          rw [List.any_eq_true]
          refine ⟨k, List.mem_range.mpr (by omega), ?_⟩
          rw [List.any_eq_true]
          refine ⟨t, List.mem_range.mpr (by omega), ?_⟩
          rw [hget' L (4 * pair k t + 4) (by omega), hget' L (4 * pair k t + 5) (by omega)]
          rw [List.any_eq_true]
          refine ⟨s, List.mem_range.mpr (by omega), ?_⟩
          have hks_lt : pair k s < pair L L + 1 := by
            have : pair k s ≤ pair L L := by unfold pair; have := tri_mono (by omega : k + s ≤ L + L); omega
            omega
          rw [alphaOfPref_eq γ k t s _ hks_lt]
          have hs1 : x' (4 * pair k t + 5) = s + 1 := by omega
          simp [hs1]
          exact Or.inr heq
        rw [hf6] at htrue; cases htrue
    · exact (hc_spec k t).2.1
    · exact (hc_spec k t).2.2
  -- Next, b and t agree for all k:
  have hbt_eq : ∀ k, x' (4 * k + 2) = bFn k ∧ x' (4 * k + 3) = tFn k := by
    intro k
    apply least_stab_unique (f := cFn k)
    · intro t ht
      rw [← (hcs_eq k t).1]
      let L := max (4 * pair k t + 5) (max (4 * k + 4) (max (k + 1) (t + 1)))
      have hf := hall' L
      simp only [badPrefixOfFull, badPrefixOf, takeBaire_length, Bool.or_eq_false_iff] at hf
      have hf5 := hf.1.2
      apply Classical.byContradiction
      intro hne
      have htrue : ((List.range L).any fun k' =>
          match (takeBaire x' L)[4 * k' + 2]?, (takeBaire x' L)[4 * k' + 3]? with
          | some bk, some tk =>
            (List.range L).any fun t' =>
              match (takeBaire x' L)[4 * pair k' t' + 4]? with
              | some ckt => (decide (tk ≤ t') && (ckt != bk)) || (decide (tk == t' + 1) && (ckt == bk))
              | none => false
          | _, _ => false) = true := by
        rw [List.any_eq_true]
        refine ⟨k, List.mem_range.mpr (by omega), ?_⟩
        rw [hget' L (4 * k + 2) (by omega), hget' L (4 * k + 3) (by omega)]
        rw [List.any_eq_true]
        refine ⟨t, List.mem_range.mpr (by omega), ?_⟩
        rw [hget' L (4 * pair k t + 4) (by omega)]
        simp [ht, hne]
      rw [hf5] at htrue; cases htrue
    · by_cases hz : x' (4 * k + 3) = 0
      · exact Or.inl hz
      · right
        let t := x' (4 * k + 3) - 1
        rw [← (hcs_eq k t).1]
        let L := max (4 * pair k t + 5) (max (4 * k + 4) (max (k + 1) (t + 1)))
        have hf := hall' L
        simp only [badPrefixOfFull, badPrefixOf, takeBaire_length, Bool.or_eq_false_iff] at hf
        have hf5 := hf.1.2
        intro heq
        have htrue : ((List.range L).any fun k' =>
            match (takeBaire x' L)[4 * k' + 2]?, (takeBaire x' L)[4 * k' + 3]? with
            | some bk, some tk =>
              (List.range L).any fun t' =>
                match (takeBaire x' L)[4 * pair k' t' + 4]? with
                | some ckt => (decide (tk ≤ t') && (ckt != bk)) || (decide (tk == t' + 1) && (ckt == bk))
                | none => false
            | _, _ => false) = true := by
          rw [List.any_eq_true]
          refine ⟨k, List.mem_range.mpr (by omega), ?_⟩
          rw [hget' L (4 * k + 2) (by omega), hget' L (4 * k + 3) (by omega)]
          rw [List.any_eq_true]
          refine ⟨t, List.mem_range.mpr (by omega), ?_⟩
          rw [hget' L (4 * pair k t + 4) (by omega)]
          have ht1 : x' (4 * k + 3) = t + 1 := by omega
          simp [ht1, heq]
        rw [hf5] at htrue; cases htrue
    · exact (hb_spec k).2.1
    · exact (hb_spec k).2.2
  -- Finally, a and k0 agree:
  have hak_eq : x' 0 = aVal ∧ x' 1 = k0Val := by
    apply least_stab_unique (f := bFn)
    · intro k hk
      rw [← (hbt_eq k).1]
      let L := max (4 * k + 3) (max 2 (k + 1))
      have hf := hall' L
      simp only [badPrefixOfFull, badPrefixOf, takeBaire_length, Bool.or_eq_false_iff] at hf
      have hf4 := hf.1.1.2
      apply Classical.byContradiction
      intro hne
      have htrue : (match (takeBaire x' L)[0]?, (takeBaire x' L)[1]? with
          | some a, some k0 =>
            (List.range L).any fun k' =>
              match (takeBaire x' L)[4 * k' + 2]? with
              | some bk => (decide (k0 ≤ k') && (bk != a)) || (decide (k0 == k' + 1) && (bk == a))
              | none => false
          | _, _ => false) = true := by
        rw [hget' L 0 (by omega), hget' L 1 (by omega)]
        rw [List.any_eq_true]
        refine ⟨k, List.mem_range.mpr (by omega), ?_⟩
        rw [hget' L (4 * k + 2) (by omega)]
        simp [hk, hne]
      rw [hf4] at htrue; cases htrue
    · by_cases hz : x' 1 = 0
      · exact Or.inl hz
      · right
        let k := x' 1 - 1
        rw [← (hbt_eq k).1]
        let L := max (4 * k + 3) (max 2 (k + 1))
        have hf := hall' L
        simp only [badPrefixOfFull, badPrefixOf, takeBaire_length, Bool.or_eq_false_iff] at hf
        have hf4 := hf.1.1.2
        intro heq
        have htrue : (match (takeBaire x' L)[0]?, (takeBaire x' L)[1]? with
            | some a, some k0 =>
              (List.range L).any fun k' =>
                match (takeBaire x' L)[4 * k' + 2]? with
                | some bk => (decide (k0 ≤ k') && (bk != a)) || (decide (k0 == k' + 1) && (bk == a))
                | none => false
            | _, _ => false) = true := by
          rw [hget' L 0 (by omega), hget' L 1 (by omega)]
          rw [List.any_eq_true]
          refine ⟨k, List.mem_range.mpr (by omega), ?_⟩
          rw [hget' L (4 * k + 2) (by omega)]
          have hk1 : x' 1 = k + 1 := by omega
          simp [hk1, heq]
        rw [hf4] at htrue; cases htrue
    · exact haStab
    · exact haMin
  -- Conclude x' = xStar pointwise on all idx : Nat!
  funext idx
  by_cases h0 : idx = 0
  · subst h0; exact hak_eq.1
  · by_cases h1 : idx = 1
    · subst h1; exact hak_eq.2
    · by_cases hm2 : idx % 4 = 2
      · have heq : idx = 4 * (idx / 4) + 2 := by omega
        rw [heq, hxB, (hbt_eq (idx / 4)).1]
      · by_cases hm3 : idx % 4 = 3
        · have heq : idx = 4 * (idx / 4) + 3 := by omega
          rw [heq, hxT, (hbt_eq (idx / 4)).2]
        · by_cases hm0 : idx % 4 = 0
          · have hge4 : 4 ≤ idx := by omega
            let p := idx / 4 - 1
            have heq : idx = 4 * pair (unpair p).1 (unpair p).2 + 4 := by
              rw [pair_unpair]; omega
            rw [heq, hxC, (hcs_eq (unpair p).1 (unpair p).2).1]
          · have hge5 : 5 ≤ idx := by omega
            let p := idx / 4 - 1
            have heq : idx = 4 * pair (unpair p).1 (unpair p).2 + 5 := by
              rw [pair_unpair]; omega
            rw [heq, hxS, (hcs_eq (unpair p).1 (unpair p).2).2]

/-! ### Step 6.3 & 6.4: `inQ` is not `Sigma^0_3`, hence `UC_{N^N} </=_W^{top} lim * lim` -/

def IsOpenSet (U : Baire → Prop) : Prop :=
  ∀ γ, U γ → ∃ N, ∀ γ', takeBaire γ' N = takeBaire γ N → U γ'

/-- `inQ` is NOT a countable union of countable intersections of open sets (`Sigma^0_3`). -/
theorem not_inQ_sigma03 :
    ¬ ∃ U : Nat → Nat → Baire → Prop,
        (∀ n m, IsOpenSet (U n m)) ∧
        (∀ γ, inQ γ ↔ ∃ n, ∀ m, U n m γ) := by
  rintro ⟨U, hOpen, hEq⟩
  let extendsFrozen (n : Nat) (p : List Nat) (γ : Baire) : Prop :=
    takeBaire γ p.length = p ∧ ∀ j < n, ∀ t, p.length ≤ pair j t → γ (pair j t) = 0
  let validExt (n : Nat) (p p' : List Nat) : Prop :=
    ListPrefix p p' ∧ ∀ j < n, ∀ t (h1 : p.length ≤ pair j t) (h2 : pair j t < p'.length),
      p'[pair j t]'h2 = 0
  have hvalid_refl : ∀ n p, validExt n p p := fun _ p =>
    ⟨listPrefix_refl p, fun _ _ _ h1 h2 => by omega⟩
  have hvalid_trans : ∀ {n p1 p2 p3}, validExt n p1 p2 → validExt n p2 p3 → validExt n p1 p3 := by
    intro n p1 p2 p3 ⟨hp12, hz12⟩ ⟨hp23, hz23⟩
    refine ⟨listPrefix_trans hp12 hp23, fun j hj t h1 h3 => ?_⟩
    by_cases h2 : pair j t < p2.length
    · rcases hp23 with ⟨r, hr⟩
      have heq : (p2 ++ r)[pair j t]'(by rw [hr]; exact h3) = p2[pair j t]'h2 :=
        List.getElem_append_left h2
      have h3' : p3[pair j t]'h3 = p2[pair j t]'h2 := by rw [← heq]; congr 1; exact hr.symm
      rw [h3']
      exact hz12 j hj t h1 h2
    · exact hz23 j hj t (by omega) h3
  -- Suppose at some n and p, we CANNOT block U n m for any m; then we build β ∉ inQ with β ∈ ⋂_m U n m!
  have hmust_block : ∀ n (p : List Nat),
      ∃ m p', validExt n p p' ∧ ∀ γ, extendsFrozen n p' γ → ¬ U n m γ := by
    intro n p
    apply Classical.byContradiction
    intro hno
    have hdense : ∀ (m : Nat) (q : List Nat), validExt n p q →
        ∃ q', validExt n q q' ∧
          (∀ γ, takeBaire γ q'.length = q' → U n m γ) := by
      intro m q hqp
      have hnot : ¬ ∀ γ, extendsFrozen n q γ → ¬ U n m γ := fun hblock => hno ⟨m, q, hqp, hblock⟩
      rcases Classical.not_forall.mp hnot with ⟨γ, hγ⟩
      rcases Classical.not_imp.mp hγ with ⟨hext, hnotnotU⟩
      have hU : U n m γ := Classical.byContradiction hnotnotU
      rcases hOpen n m γ hU with ⟨N, hN⟩
      let M := max q.length N
      refine ⟨takeBaire γ M, ⟨?_, ?_⟩, ?_⟩
      · rw [← hext.1]
        exact takeBaire_prefix (Nat.le_max_left q.length N)
      · intro j hj t h1 h2
        rw [takeBaire_get]
        exact hext.2 j hj t h1
      · intro γ' hγ'
        apply hN γ'
        have hlen : takeBaire γ' M = takeBaire γ M := by
          rw [takeBaire_length] at hγ'; exact hγ'
        apply List.ext_getElem
        · simp [takeBaire_length]
        · intro i h1 h2
          rw [takeBaire_get, takeBaire_get]
          have hiM : i < M := by rw [takeBaire_length] at h1; omega
          have hi1 : i < (takeBaire γ' M).length := by rw [takeBaire_length]; exact hiM
          have hi2 : i < (takeBaire γ M).length := by rw [takeBaire_length]; exact hiM
          have hgetM : (takeBaire γ' M)[i]'hi1 = (takeBaire γ M)[i]'hi2 := by
            congr 1
          rw [takeBaire_get, takeBaire_get] at hgetM
          exact hgetM
    -- Build sequence q_0 = p, q_{m+1} enters U n m AND sets γ(pair n t_m) = 1 for some t_m ≥ m!
    let stepB : (m : Nat) → (cur : { q : List Nat // validExt n p q }) →
        ∃ q' : { q : List Nat // validExt n p q },
          validExt n cur.1 q'.1 ∧
          (∀ γ, takeBaire γ q'.1.length = q'.1 → U n m γ) ∧
          ∃ t ≥ m, ∃ (hidx : pair n t < q'.1.length), q'.1[pair n t]'hidx = 1 := by
      intro m ⟨q, hq⟩
      rcases hdense m q hq with ⟨q1, hq1_ext, hq1_U⟩
      let t := max m q1.length
      have hpt_ge : q1.length ≤ pair n t := Nat.le_trans (Nat.le_max_right m q1.length) (le_pair_right n t)
      let padLen := pair n t - q1.length
      let q2 := q1 ++ List.replicate padLen 0 ++ [1]
      have hq12 : validExt n q1 q2 := by
        refine ⟨⟨List.replicate padLen 0 ++ [1], by simp [q2, List.append_assoc]⟩, ?_⟩
        intro j hj t' h1 h2
        have hne : pair j t' ≠ pair n t := fun heq => by
          have ⟨hjn, _⟩ := pair_inj heq; omega
        have hlen2 : q2.length = pair n t + 1 := by simp [q2, padLen]; omega
        have hlt_pt : pair j t' < pair n t := by omega
        have hlt_app : pair j t' < (q1 ++ List.replicate padLen 0).length := by
          simp [padLen]; omega
        simp only [q2]
        rw [List.getElem_append_left hlt_app, List.getElem_append_right h1]
        simp [List.getElem_replicate]
      refine ⟨⟨q2, hvalid_trans hq (hvalid_trans hq1_ext hq12)⟩, hvalid_trans hq1_ext hq12, ?_, t, Nat.le_max_left _ _, ?_, ?_⟩
      · intro γ hγ
        apply hq1_U γ
        apply List.ext_getElem
        · rw [takeBaire_length]
        · intro i h1 h2
          rw [takeBaire_get]
          have hi2 : i < q2.length := by simp [q2]; omega
          have hiγ : i < (takeBaire γ q2.length).length := by rw [takeBaire_length]; exact hi2
          have hget : (takeBaire γ q2.length)[i]'hiγ = q2[i]'hi2 := by congr 1
          rw [takeBaire_get] at hget
          rw [hget]
          simp only [q2]
          have hi_app : i < (q1 ++ List.replicate padLen 0).length := by simp; omega
          rw [List.getElem_append_left hi_app, List.getElem_append_left h2]
      · simp [q2, padLen]; omega
      · simp only [q2]
        have hlen_app : (q1 ++ List.replicate padLen 0).length = pair n t := by simp [padLen]; omega
        rw [List.getElem_append_right (by omega)]
        simp [hlen_app]
    let qSeq : Nat → { q : List Nat // validExt n p q } :=
      Nat.rec ⟨p, hvalid_refl n p⟩ (fun m cur => Classical.choose (stepB m cur))
    have hqSeq_spec : ∀ m,
        validExt n (qSeq m).1 (qSeq (m + 1)).1 ∧
        (∀ γ, takeBaire γ (qSeq (m + 1)).1.length = (qSeq (m + 1)).1 → U n m γ) ∧
        ∃ t ≥ m, ∃ (hidx : pair n t < (qSeq (m + 1)).1.length), (qSeq (m + 1)).1[pair n t]'hidx = 1 :=
      fun m => Classical.choose_spec (stepB m (qSeq m))
    have hq_len_gt : ∀ m, m < (qSeq (m + 1)).1.length := by
      intro m
      rcases (hqSeq_spec m).2.2 with ⟨t, htm, hidx, _⟩
      have hge := le_pair_right n t
      omega
    have hq_pref : ∀ {m1 m2}, m1 ≤ m2 → ListPrefix (qSeq m1).1 (qSeq m2).1 := by
      intro m1 m2 h12
      induction h12 with
      | refl => exact listPrefix_refl _
      | step _ ih => exact listPrefix_trans ih (hqSeq_spec _).1.1
    let β : Baire := fun i => (qSeq (i + 1)).1[i]'(hq_len_gt i)
    have hβ_take : ∀ m, takeBaire β (qSeq m).1.length = (qSeq m).1 := by
      intro m
      apply List.ext_getElem
      · rw [takeBaire_length]
      · intro i h1 h2
        rw [takeBaire_get]
        simp only [β]
        by_cases hle : i + 1 ≤ m
        · rcases hq_pref hle with ⟨r, hr⟩
          have hget : ((qSeq (i + 1)).1 ++ r)[i]'(by rw [hr]; exact h2) =
              (qSeq (i + 1)).1[i]'(hq_len_gt i) := List.getElem_append_left (hq_len_gt i)
          rw [← hget]; congr 1
        · rcases hq_pref (by omega : m ≤ i + 1) with ⟨r, hr⟩
          have hget : ((qSeq m).1 ++ r)[i]'(by rw [hr]; exact hq_len_gt i) =
              (qSeq m).1[i]'h2 := List.getElem_append_left h2
          rw [← hget]; congr 1; exact hr.symm
    have hβ_inQ : inQ β := (hEq β).mpr ⟨n, fun m => (hqSeq_spec m).2.1 β (hβ_take (m + 1))⟩
    rcases hβ_inQ n with ⟨t0, ht0⟩
    rcases (hqSeq_spec t0).2.2 with ⟨t, htt0, hidx, hone⟩
    have hβt : β (pair n t) = 1 := by
      have hget : (takeBaire β (qSeq (t0 + 1)).1.length)[pair n t]'(by rw [takeBaire_length]; exact hidx) =
          (qSeq (t0 + 1)).1[pair n t]'hidx := by congr 1; exact hβ_take (t0 + 1)
      rw [takeBaire_get] at hget
      rw [hget, hone]
    have hzero := ht0 t htt0
    rw [hzero] at hβt; cases hβt
  -- Now Case YES holds for EVERY n and p! Build γ ∈ inQ avoiding every P_n = ⋂_m U n m!
  let nextBlock : (n : Nat) → (p : List Nat) →
      ∃ p', validExt n p p' ∧ p.length < p'.length ∧
        ∃ m, ∀ γ, extendsFrozen n p' γ → ¬ U n m γ := by
    intro n p
    rcases hmust_block n p with ⟨m, p1, hv1, hblock⟩
    -- Pad p1 by one `0` so length strictly increases:
    let p2 := p1 ++ [0]
    have hv12 : validExt n p1 p2 := by
      refine ⟨⟨[0], rfl⟩, fun j hj t h1 h2 => ?_⟩
      simp only [p2, List.length_append, List.length_singleton] at h2 ⊢
      have heq : pair j t = p1.length := by omega
      rw [List.getElem_append_right (by omega)]
      simp [heq]
    refine ⟨p2, hvalid_trans hv1 hv12, ?_, m, fun γ hext => ?_⟩
    · have h1 := listPrefix_length hv1.1
      simp [p2]; omega
    · apply hblock γ
      refine ⟨?_, ?_⟩
      · apply List.ext_getElem
        · rw [takeBaire_length]
        · intro i h1 h2
          rw [takeBaire_get]
          have hi2 : i < p2.length := by simp [p2]; omega
          have hiγ : i < (takeBaire γ p2.length).length := by rw [takeBaire_length]; exact hi2
          have hget : (takeBaire γ p2.length)[i]'hiγ = p2[i]'hi2 := by congr 1; exact hext.1
          rw [takeBaire_get] at hget
          rw [hget]
          simp only [p2]
          exact List.getElem_append_left h2
      · intro j hj t h1
        by_cases h2 : pair j t < p2.length
        · have hiγ : pair j t < (takeBaire γ p2.length).length := by rw [takeBaire_length]; exact h2
          have hget : (takeBaire γ p2.length)[pair j t]'hiγ = p2[pair j t]'h2 := by congr 1; exact hext.1
          rw [takeBaire_get] at hget
          rw [hget]
          exact hv12.2 j hj t h1 h2
        · exact hext.2 j hj t (by omega)
  let pSeq : Nat → List Nat := Nat.rec [] (fun n cur => Classical.choose (nextBlock n cur))
  have hp_spec : ∀ n, validExt n (pSeq n) (pSeq (n + 1)) ∧ (pSeq n).length < (pSeq (n + 1)).length ∧
      ∃ m, ∀ γ, extendsFrozen n (pSeq (n + 1)) γ → ¬ U n m γ :=
    fun n => Classical.choose_spec (nextBlock n (pSeq n))
  have hp_len : ∀ n, n ≤ (pSeq n).length := by
    intro n; induction n with
    | zero => exact Nat.zero_le _
    | succ k ih => have := (hp_spec k).2.1; omega
  have hp_pref : ∀ {n1 n2}, n1 ≤ n2 → ListPrefix (pSeq n1) (pSeq n2) := by
    intro n1 n2 h12; induction h12 with
    | refl => exact listPrefix_refl _
    | step _ ih => exact listPrefix_trans ih (hp_spec _).1.1
  have hp_zero : ∀ {n1 n2}, n1 ≤ n2 → ∀ j < n1, ∀ t,
      (pSeq n1).length ≤ pair j t → (h2 : pair j t < (pSeq n2).length) → (pSeq n2)[pair j t]'h2 = 0 := by
    intro n1 n2 h12
    induction h12 with
    | refl => intro _ _ _ h1 h2; omega
    | @step k hle ih =>
      intro j hj t h1 h2
      by_cases hk : pair j t < (pSeq k).length
      · rcases (hp_spec k).1.1 with ⟨r, hr⟩
        have hget : ((pSeq k) ++ r)[pair j t]'(by rw [hr]; exact h2) = (pSeq k)[pair j t]'hk :=
          List.getElem_append_left hk
        have heq : (pSeq (k + 1))[pair j t]'h2 = (pSeq k)[pair j t]'hk := by rw [← hget]; congr 1; exact hr.symm
        rw [heq]
        exact ih j hj t h1 hk
      · exact (hp_spec k).1.2 j (Nat.lt_of_lt_of_le hj hle) t (by omega) h2
  let γ : Baire := fun i => (pSeq (i + 1))[i]'(by have := hp_len (i + 1); omega)
  have hγ_take : ∀ n, takeBaire γ (pSeq n).length = pSeq n := by
    intro n
    apply List.ext_getElem
    · rw [takeBaire_length]
    · intro i h1 h2
      rw [takeBaire_get]
      simp only [γ]
      by_cases hle : i + 1 ≤ n
      · rcases hp_pref hle with ⟨r, hr⟩
        have hget : ((pSeq (i + 1)) ++ r)[i]'(by rw [hr]; exact h2) =
            (pSeq (i + 1))[i]'(by have := hp_len (i + 1); omega) := List.getElem_append_left _
        rw [← hget]; congr 1
      · rcases hp_pref (by omega : n ≤ i + 1) with ⟨r, hr⟩
        have hget : ((pSeq n) ++ r)[i]'(by rw [hr]; have := hp_len (i + 1); omega) =
            (pSeq n)[i]'h2 := List.getElem_append_left h2
        rw [← hget]; congr 1; exact hr.symm
  have hγ_ext : ∀ n, extendsFrozen n (pSeq (n + 1)) γ := by
    intro n
    refine ⟨hγ_take (n + 1), fun j hj t hge => ?_⟩
    let M := max (n + 1) (pair j t + 1)
    have hidx : pair j t < (pSeq M).length := by have := hp_len M; omega
    have hget : (takeBaire γ (pSeq M).length)[pair j t]'(by rw [takeBaire_length]; exact hidx) =
        (pSeq M)[pair j t]'hidx := by congr 1; exact hγ_take M
    rw [takeBaire_get] at hget
    rw [hget]
    exact hp_zero (Nat.le_max_left (n + 1) (pair j t + 1)) j (by omega) t hge hidx
  have hγ_inQ : inQ γ := by
    intro j
    refine ⟨(pSeq (j + 2)).length, fun t ht => ?_⟩
    have hge : (pSeq (j + 2)).length ≤ pair j t := Nat.le_trans ht (le_pair_right j t)
    exact (hγ_ext (j + 1)).2 j (Nat.lt_succ_self j) t hge
  rcases (hEq γ).mp hγ_inQ with ⟨n, hn⟩
  rcases (hp_spec n).2.2 with ⟨m, hm⟩
  exact hm γ (hγ_ext n) (hn m)

/-- **Theorem 2:** `UC_{N^N}` is NOT continuously Weihrauch reducible to `lim * lim`. -/
theorem not_UCBaire_red_lim_star_lim : ¬ RedToCompProd UCBaire Lim Lim := by
  intro hred
  rcases hred with ⟨H1, H2, K, hspec⟩
  let G : ContFun := foldLimPost H2 K
  -- Define the Sigma^0_3 predicate U s0 m γ for inQ γ:
  -- m encodes (s, (L, (σ_code, (v', t0))))
  let U : Nat → Nat → Baire → Prop := fun s0 m γ =>
    let p1 := unpair m
    let ds := p1.1
    let p2 := unpair p1.2
    let L := p2.1
    let p3 := unpair p2.2
    let σ := decodeNatStr p3.1
    let p4 := unpair p3.2
    let v' := p4.1
    let t0 := p4.2
    let s := s0 + ds
    (σ.length = L ∧ v' ≠ 0 ∧
      G.step (pair s 0) (pairListPrefix (takeBaire (treeOf γ) L) σ L) = some v') →
    ∃ t ≥ t0, ∃ j < L, ∃ val M,
      (compContFun H1 treeOfContFun).step (pair t j) (takeBaire γ M) = some val ∧
      ∃ (h : j < σ.length), val ≠ σ[j]'h
  apply not_inQ_sigma03
  refine ⟨U, ?_, ?_⟩
  · -- Prove every U s0 m is open in γ:
    intro s0 m γ hU
    let p1 := unpair m
    let ds := p1.1
    let p2 := unpair p1.2
    let L := p2.1
    let p3 := unpair p2.2
    let σ := decodeNatStr p3.1
    let p4 := unpair p3.2
    let v' := p4.1
    let t0 := p4.2
    let s := s0 + ds
    -- How much of γ determines takeBaire (treeOf γ) L?
    have htree_det : ∃ N0, ∀ γ', takeBaire γ' N0 = takeBaire γ N0 →
        takeBaire (treeOf γ') L = takeBaire (treeOf γ) L := by
      have haux : ∀ k, ∃ N0, ∀ γ', takeBaire γ' N0 = takeBaire γ N0 →
          takeBaire (treeOf γ') k = takeBaire (treeOf γ) k := by
        intro k
        induction k with
        | zero => exact ⟨0, fun _ _ => rfl⟩
        | succ r ih =>
          rcases ih with ⟨N1, hN1⟩
          let need := pair (decodeNatStr r).length (decodeNatStr r).length + 1
          refine ⟨max N1 need, fun γ' hγ' => ?_⟩
          have hagree : ∀ i < max N1 need, γ' i = γ i := by
            intro i hi
            have h1 : (takeBaire γ' (max N1 need))[i]'(by rw [takeBaire_length]; exact hi) =
                (takeBaire γ (max N1 need))[i]'(by rw [takeBaire_length]; exact hi) := by congr 1
            rw [takeBaire_get, takeBaire_get] at h1; exact h1
          simp only [takeBaire]
          rw [hN1 γ' (takeBaire_eq_of_agree (fun i hi => hagree i (Nat.lt_of_lt_of_le hi (Nat.le_max_left _ _))))]
          congr 1
          simp only [treeOf, badPrefixOfFull]
          have hbad_eq : badPrefixOf (takeBaire γ' (pair (decodeNatStr r).length (decodeNatStr r).length + 1)) (decodeNatStr r) =
              badPrefixOf (takeBaire γ (pair (decodeNatStr r).length (decodeNatStr r).length + 1)) (decodeNatStr r) := by
            congr 1
            exact takeBaire_eq_of_agree (fun i hi => hagree i (Nat.lt_of_lt_of_le hi (Nat.le_max_right _ _)))
          by_cases hb : badPrefixOf (takeBaire γ (pair (decodeNatStr r).length (decodeNatStr r).length + 1)) (decodeNatStr r) = true
          · simp [hbad_eq, hb]
          · simp [hbad_eq, hb]
      exact haux L
    rcases htree_det with ⟨N0, hN0⟩
    by_cases hprem : σ.length = L ∧ v' ≠ 0 ∧
        G.step (pair s 0) (pairListPrefix (takeBaire (treeOf γ) L) σ L) = some v'
    · rcases hU hprem with ⟨t, ht, j, hj, val, M, hstep, hjσ, hne⟩
      refine ⟨max N0 M, fun γ' hγ' _ => ?_⟩
      have hM : takeBaire γ' M = takeBaire γ M := by
        apply takeBaire_eq_of_agree
        intro i hi
        have hi' : i < max N0 M := Nat.lt_of_lt_of_le hi (Nat.le_max_right _ _)
        have h1 : (takeBaire γ' (max N0 M))[i]'(by rw [takeBaire_length]; exact hi') =
            (takeBaire γ (max N0 M))[i]'(by rw [takeBaire_length]; exact hi') := by congr 1
        rw [takeBaire_get, takeBaire_get] at h1; exact h1
      exact ⟨t, ht, j, hj, val, M, by rw [hM]; exact hstep, hjσ, hne⟩
    · refine ⟨N0, fun γ' hγ' hprem' => ?_⟩
      rw [hN0 γ' hγ'] at hprem'
      exact absurd hprem' hprem
  · -- Prove inQ γ ↔ ∃ s0, ∀ m, U s0 m γ:
    intro γ
    rcases treeOf_unique_path γ with ⟨xStar, hxStar, hx0_iff⟩
    rcases hspec (treeOf γ) ⟨xStar, hxStar⟩ with ⟨u1, hH1, ⟨v1, hv1⟩, hstep1⟩
    rcases hstep1 v1 hv1 with ⟨u2, hH2, ⟨v2, hv2⟩, hstep2⟩
    rcases hstep2 v2 hv2 with ⟨y, hKy, hyUC⟩
    have hy_eq : y = xStar := UCBaire_singleValued (treeOf γ) y xStar hyUC hxStar
    subst y
    rcases foldLimPost_spec hH2 hv2 hKy with ⟨g, hGeval, hGLim⟩
    have hcomp_eval : evalFun (compContFun H1 treeOfContFun) γ u1 :=
      compContFun_eval (treeOfContFun_eval γ) hH1
    constructor
    · intro hQ
      have hx0 : xStar 0 = 0 := hx0_iff.mpr hQ
      rcases hGLim 0 with ⟨s0, hs0⟩
      refine ⟨s0, fun m hprem => ?_⟩
      rcases hprem with ⟨hσlen, hvne, hGstep⟩
      let ds := (unpair m).1
      let L := (unpair (unpair m).2).1
      let σ := decodeNatStr (unpair (unpair (unpair m).2).2).1
      let v' := (unpair (unpair (unpair (unpair m).2).2).2).1
      let t0 := (unpair (unpair (unpair (unpair m).2).2).2).2
      let s := s0 + ds
      have hσlen' : σ.length = L := hσlen
      have hvne' : v' ≠ 0 := hvne
      have hgs : g (pair s 0) = 0 := by
        have h1 : g (pair s 0) = xStar 0 := hs0 s (by omega)
        rw [h1, hx0]
      -- σ cannot equal takeBaire v1 L, otherwise G.step would output g (pair s 0) = 0 ≠ v'!
      have hσ_ne : σ ≠ takeBaire v1 L := by
        intro heq
        have hGstep' : G.step (pair s 0) (pairListPrefix (takeBaire (treeOf γ) L) σ L) = some v' := hGstep
        rw [heq, pairListPrefix_eq_takeBaire (treeOf γ) v1 (Nat.le_refl L) (Nat.le_refl L)] at hGstep'
        rcases hGeval (pair s 0) with ⟨L2, hL2⟩
        have hm1 := G.mono (pair s 0) _ _ _ (takeBaire_prefix (Nat.le_max_left L L2)) hGstep'
        have hm2 := G.mono (pair s 0) _ _ _ (takeBaire_prefix (Nat.le_max_right L L2)) hL2
        rw [hm1] at hm2
        injection hm2 with heqv
        rw [hgs] at heqv
        exact hvne' heqv
      -- Hence there is j < L with v1 j ≠ σ[j]:
      have hex_j : ∃ j, ∃ (hj : j < L), v1 j ≠ σ[j]'(by omega) := by
        apply Classical.byContradiction
        intro hno
        apply hσ_ne
        apply List.ext_getElem
        · rw [hσlen', takeBaire_length]
        · intro j hj1 hj2
          rw [takeBaire_get]
          have hjL : j < L := by omega
          have hnot : ¬ (v1 j ≠ σ[j]'hj1) := fun hne => hno ⟨j, hjL, hne⟩
          exact (Classical.byContradiction hnot).symm
      rcases hex_j with ⟨j, hj, hnej⟩
      rcases hv1 j with ⟨t1, ht1⟩
      let t := max t0 t1
      have hut : u1 (pair t j) = v1 j := ht1 t (Nat.le_max_right _ _)
      rcases hcomp_eval (pair t j) with ⟨M, hM⟩
      exact ⟨t, Nat.le_max_left _ _, j, hj, u1 (pair t j), M, hM, by omega, by rw [hut]; exact hnej⟩
    · rintro ⟨s0, hs0⟩
      rw [← hx0_iff]
      rcases hGLim 0 with ⟨s1, hs1⟩
      let s := max s0 s1
      have hgs : g (pair s 0) = xStar 0 := hs1 s (Nat.le_max_right _ _)
      apply Classical.byContradiction
      intro hne0
      rcases hGeval (pair s 0) with ⟨L, hL⟩
      -- Stabilization of u1 on coordinates j < L:
      have hstab : ∀ r, ∃ t0, ∀ j < r, ∀ t, t0 ≤ t → decodeSeqBaire u1 t j = v1 j := by
        intro r
        induction r with
        | zero => exact ⟨0, fun _ h => nomatch h⟩
        | succ k ih =>
          rcases ih with ⟨t1, ht1⟩
          rcases hv1 k with ⟨t2, ht2⟩
          refine ⟨max t1 t2, fun j hj t ht => ?_⟩
          by_cases hjk : j < k
          · exact ht1 j hjk t (Nat.le_trans (Nat.le_max_left _ _) ht)
          · have heq : j = k := by omega
            subst heq
            exact ht2 t (Nat.le_trans (Nat.le_max_right _ _) ht)
      rcases hstab L with ⟨t0, ht0⟩
      let ds := s - s0
      let σ := takeBaire v1 L
      let m := pair ds (pair L (pair (encodeNatStr σ) (pair (xStar 0) t0)))
      have hprem : (decodeNatStr (encodeNatStr σ)).length = L ∧ xStar 0 ≠ 0 ∧
          G.step (pair (s0 + ds) 0)
            (pairListPrefix (takeBaire (treeOf γ) L) (decodeNatStr (encodeNatStr σ)) L) =
            some (xStar 0) := by
        rw [decode_encodeNatStr]
        refine ⟨takeBaire_length v1 L, hne0, ?_⟩
        have hs_eq : s0 + ds = s := by omega
        rw [hs_eq, pairListPrefix_eq_takeBaire (treeOf γ) v1 (Nat.le_refl L) (Nat.le_refl L), ← hgs]
        exact hL
      have hUm := hs0 m
      simp only [U, m, unpair_pair] at hUm
      rcases hUm hprem with ⟨t, ht, j, hj, val, M, hM, hjσ, hne⟩
      rcases hcomp_eval (pair t j) with ⟨M2, hM2⟩
      have hm1 := (compContFun H1 treeOfContFun).mono (pair t j) _ _ _ (takeBaire_prefix (Nat.le_max_left M M2)) hM
      have hm2 := (compContFun H1 treeOfContFun).mono (pair t j) _ _ _ (takeBaire_prefix (Nat.le_max_right M M2)) hM2
      rw [hm1] at hm2
      injection hm2 with hval
      have heq_vj : u1 (pair t j) = v1 j := ht0 j hj t ht
      have hσj : (decodeNatStr (encodeNatStr σ))[j]'hjσ = v1 j := by
        simp only [decode_encodeNatStr, σ, takeBaire_get]
      rw [hval, heq_vj, hσj] at hne
      exact hne rfl

/-- **Main Theorem (Negative Resolution of Open Question 13, Pauly 2020 / Kihara–Marcone–Pauly 2020):**
    `UC_{N^N}` is NOT continuously Weihrauch reducible to `wList_{2^N, <= omega} * wList_{2^N, <= omega}`.
    A fortiori, `wList_{2^N, <= omega} * wList_{2^N, <= omega} <_W UC_{N^N}` in both the
    topological and computable Weihrauch lattices. -/
theorem main_open_question_13_negative :
    ¬ RedToCompProd UCBaire wListCantor wListCantor := by
  intro hred
  exact not_UCBaire_red_lim_star_lim
    (single_valued_wList_star_wList_to_lim_star_lim UCBaire_singleValued hred)

end WeihrauchQ13

#print axioms WeihrauchQ13.single_valued_wList_star_wList_to_lim_star_wList
#print axioms WeihrauchQ13.single_valued_lim_star_wList_to_lim_star_lim
#print axioms WeihrauchQ13.single_valued_wList_star_wList_to_lim_star_lim
#print axioms WeihrauchQ13.not_UCBaire_red_lim_star_lim
#print axioms WeihrauchQ13.main_open_question_13_negative
