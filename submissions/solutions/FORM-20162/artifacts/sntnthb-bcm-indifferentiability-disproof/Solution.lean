/-
  Indifferentiability Analysis of Backward Chaining Mode (BCM)

  Resolves the open problem posed in:
    Elena Andreeva, Bart Mennink, and Bart Preneel,
    "Open Problems in Hash Function Security",
    Designs, Codes and Cryptography (2015), Section 3 (p. 7),
    and Table 1 / Section 5 of Andreeva, Mennink, Preneel (JIPS 2010):
    determining the indifferentiability (PRO) security of the
    Backward Chaining Mode (BCM) domain extender of Andreeva and Preneel (SAC 2008).

  Main result:
    BCM is NOT indifferentiable from a random oracle for any fixed or public
    key (K1, K2, K3) and any parameters n >= 1, b >= n, t + 1 <= b.
    We exhibit an explicit 4-query distinguisher (2 hash queries, 2 compression
    function queries) that:
      - accepts with probability 1 in the real world (BCM_F, F) for every
        compression function F and every message m in {0,1}^b;
      - accepts with probability at most q_S / 2^b + 1 / 2^n in the ideal world
        (R, S^R) against every (possibly unbounded, adaptive, stateful,
        randomized) simulator S making at most q_S queries to the random oracle R.
    Hence the indifferentiability advantage is at least 1 - q_S / 2^b - 1 / 2^n.
-/

namespace BCMIndifferentiability

/-! ## Part 1: Bit-Vector Operations, Length-Strengthening Padding, and BCM -/

/-- Most significant `n` bits of a `b`-bit vector (with `n <= b`). -/
def msbN (n b : Nat) (_ : n ≤ b) (x : BitVec b) : BitVec n :=
  BitVec.extractLsb' (b - n) n x

/-- Left-pad an `n`-bit vector with `b - n` zero bits: `0^{b-n} || k`. -/
def padL (n b : Nat) (k : BitVec n) : BitVec b :=
  k.setWidth b

/-- Right-pad an `n`-bit vector with `b - n` zero bits: `k || 0^{b-n}`. -/
def padR (n b : Nat) (k : BitVec n) : BitVec b :=
  (k.setWidth b) <<< (b - n)

/-- The most significant `n` bits of `k || 0^{b-n}` equal `k`. -/
theorem msbN_padR {n b : Nat} (hnb : n ≤ b) (k : BitVec n) :
    msbN n b hnb (padR n b k) = k := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [msbN, padR, BitVec.getLsbD_extractLsb', BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth]
  have h1 : ¬ (b - n + i < b - n) := by omega
  have h2 : b - n + i < b := by omega
  have h3 : b - n + i - (b - n) = i := by omega
  have h4 : i < b := by omega
  simp [hi, h1, h2, h3, h4]

/-- When `2 * n <= b`, XORing with `0^{b-n} || k` preserves the most significant `n` bits. -/
theorem msbN_xor_padL {n b : Nat} (h2nb : 2 * n ≤ b) (x : BitVec b) (k : BitVec n) :
    msbN n b (by omega) (x ^^^ padL n b k) = msbN n b (by omega) x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [msbN, padL, BitVec.getLsbD_extractLsb', BitVec.getLsbD_xor,
    BitVec.getLsbD_setWidth]
  have hge : n ≤ b - n + i := by omega
  have hlt : k.toNat < 2 ^ (b - n + i) :=
    Nat.lt_of_lt_of_le k.isLt (Nat.pow_le_pow_right (by omega) hge)
  have hfalse : k.getLsbD (b - n + i) = false := by
    rw [BitVec.getLsbD]
    exact Nat.testBit_lt_two_pow hlt
  simp [hi, hfalse]

/-- Big-endian `b`-bit encoding of a natural number `v`. -/
def natToBits : Nat → Nat → List Bool
  | 0, _ => []
  | b + 1, v => ((v / 2 ^ b) % 2 == 1) :: natToBits b (v % 2 ^ b)

/-- Big-endian decoding of a bit list to a natural number. -/
def bitsToNat : List Bool → Nat
  | [] => 0
  | bit :: rest => (if bit then 2 ^ rest.length else 0) + bitsToNat rest

theorem natToBits_length (b v : Nat) : (natToBits b v).length = b := by
  induction b generalizing v with
  | zero => rfl
  | succ b ih => simp [natToBits, ih]

theorem bitsToNat_natToBits (b v : Nat) (hv : v < 2 ^ b) :
    bitsToNat (natToBits b v) = v := by
  induction b generalizing v with
  | zero =>
    simp only [Nat.pow_zero] at hv
    have : v = 0 := by omega
    subst this; rfl
  | succ b ih =>
    simp only [natToBits, bitsToNat, natToBits_length]
    have hpow : 0 < 2 ^ b := Nat.pow_pos (by omega)
    have hmod_lt : v % 2 ^ b < 2 ^ b := Nat.mod_lt v hpow
    rw [ih (v % 2 ^ b) hmod_lt]
    have hdiv_lt : v / 2 ^ b < 2 := by
      have h2 : 2 ^ (b + 1) = 2 ^ b * 2 := Nat.pow_succ 2 b
      rw [h2] at hv
      exact Nat.div_lt_of_lt_mul hv
    have hdm : v = 2 ^ b * (v / 2 ^ b) + v % 2 ^ b := (Nat.div_add_mod v (2 ^ b)).symm
    have hcases : v / 2 ^ b = 0 ∨ v / 2 ^ b = 1 := by
      match hq : v / 2 ^ b with
      | 0 => exact Or.inl rfl
      | 1 => exact Or.inr rfl
      | n + 2 => rw [hq] at hdiv_lt; omega
    rcases hcases with h0 | h1
    · simp only [h0, Nat.zero_mod, beq_iff_eq, Nat.zero_ne_one, ↓reduceIte, Nat.zero_add]
      rw [h0, Nat.mul_zero, Nat.zero_add] at hdm
      exact hdm.symm
    · simp only [h1]
      have h1mod : (1 % 2 == 1) = true := by decide
      rw [h1mod]
      simp only [↓reduceIte]
      rw [h1, Nat.mul_one] at hdm
      exact hdm.symm

/-- Convert a `b`-bit vector to a big-endian list of `b` bits (MSB first). -/
def bvToBits {b : Nat} (x : BitVec b) : List Bool :=
  natToBits b x.toNat

/-- Convert a big-endian list of bits to a `BitVec b`. -/
def bitsToBv (b : Nat) (bs : List Bool) : BitVec b :=
  BitVec.ofNat b (bitsToNat bs)

theorem bvToBits_length {b : Nat} (x : BitVec b) : (bvToBits x).length = b :=
  natToBits_length b x.toNat

theorem bitsToBv_bvToBits {b : Nat} (x : BitVec b) :
    bitsToBv b (bvToBits x) = x := by
  apply BitVec.eq_of_toNat_eq
  simp only [bitsToBv, bvToBits, BitVec.toNat_ofNat]
  rw [bitsToNat_natToBits b x.toNat x.isLt]
  exact Nat.mod_eq_of_lt x.isLt

/-- Split a bit list into consecutive `b`-bit blocks. -/
def splitBlocks (b : Nat) : List Bool → List (BitVec b)
  | [] => []
  | a :: as =>
    if _hb0 : b = 0 then []
    else bitsToBv b ((a :: as).take b) :: splitBlocks b ((a :: as).drop b)
termination_by bs => bs.length
decreasing_by
  have hbpos : 0 < b := Nat.pos_of_ne_zero ‹b ≠ 0›
  rw [List.length_drop]
  simp only [List.length_cons]
  omega

theorem splitBlocks_append_block {b : Nat} (hb : 0 < b) (x : BitVec b) (rest : List Bool) :
    splitBlocks b (bvToBits x ++ rest) = x :: splitBlocks b rest := by
  have hlen : (bvToBits x).length = b := bvToBits_length x
  have hne : bvToBits x ++ rest ≠ [] := by
    intro h
    have := congrArg List.length h
    simp only [List.length_append, hlen, List.length_nil] at this
    omega
  cases hxs : bvToBits x ++ rest with
  | nil => exact absurd hxs hne
  | cons a as =>
    rw [splitBlocks]
    have hbn : b ≠ 0 := Nat.ne_of_gt hb
    simp only [hbn, ↓reduceDIte]
    rw [← hxs]
    have htake : (bvToBits x ++ rest).take b = bvToBits x := by
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    have hdrop : (bvToBits x ++ rest).drop b = rest := by
      rw [List.drop_append_of_le_length (by omega), List.drop_eq_nil_of_le (by omega), List.nil_append]
    rw [htake, hdrop, bitsToBv_bvToBits]

/-- `t`-bit big-endian encoding of a natural number `L`. -/
def encodeLen (t L : Nat) : List Bool :=
  bvToBits (BitVec.ofNat t L)

/-- Length-strengthening padding `ls-pad(M) = M || 1 || 0^{(-|M|-1-t) mod b} || <|M|>_t`. -/
def lsPad (b t : Nat) (M : List Bool) : List Bool :=
  let z := (b - (M.length + 1 + t) % b) % b
  M ++ [true] ++ List.replicate z false ++ encodeLen t M.length

/-- The single padding block produced when `|M|` is a multiple of `b` and `t + 1 <= b`. -/
def padBlockBits (b t L : Nat) : List Bool :=
  [true] ++ List.replicate (b - 1 - t) false ++ encodeLen t L

def padBlock (b t L : Nat) : BitVec b :=
  bitsToBv b (padBlockBits b t L)

theorem padBlockBits_length {b t L : Nat} (htb : t + 1 ≤ b) :
    (padBlockBits b t L).length = b := by
  simp only [padBlockBits, encodeLen, List.length_append, List.length_cons,
    List.length_nil, List.length_replicate, bvToBits_length]
  omega

theorem splitBlocks_single_block {b : Nat} (hb : 0 < b) (bs : List Bool) (hlen : bs.length = b) :
    splitBlocks b bs = [bitsToBv b bs] := by
  cases hxs : bs with
  | nil =>
    rw [hxs] at hlen
    simp only [List.length_nil] at hlen
    omega
  | cons a as =>
    rw [splitBlocks]
    have hbn : b ≠ 0 := Nat.ne_of_gt hb
    simp only [hbn, ↓reduceDIte]
    rw [← hxs]
    have htake : bs.take b = bs := List.take_of_length_le (by omega)
    have hdrop : bs.drop b = [] := List.drop_eq_nil_of_le (by omega)
    rw [htake, hdrop]
    rw [splitBlocks]

theorem zero_pad_count_mul {b t k : Nat} (htb : t + 1 ≤ b) :
    (b - (k * b + 1 + t) % b) % b = b - 1 - t := by
  have h1 : (k * b + 1 + t) % b = (1 + t) % b := by
    have : k * b + 1 + t = (1 + t) + b * k := by
      rw [Nat.mul_comm b k]; omega
    rw [this, Nat.add_mul_mod_self_left]
  rw [h1]
  by_cases hlt : 1 + t < b
  · rw [Nat.mod_eq_of_lt hlt]
    have hlt2 : b - (1 + t) < b := by omega
    rw [Nat.mod_eq_of_lt hlt2]
    omega
  · have heq : 1 + t = b := by omega
    rw [heq, Nat.mod_self, Nat.sub_zero, Nat.mod_self]
    omega

/-- Padding a 1-block message `m1` yields the 2-block list `[m1, padBlock b t b]`. -/
theorem lsPad_blocks_1 {b t : Nat} (htb : t + 1 ≤ b) (m1 : BitVec b) :
    splitBlocks b (lsPad b t (bvToBits m1)) = [m1, padBlock b t b] := by
  have hb : 0 < b := by omega
  unfold lsPad
  rw [bvToBits_length]
  have hz : (b - (b + 1 + t) % b) % b = b - 1 - t := by
    have h := zero_pad_count_mul (b := b) (t := t) (k := 1) htb
    simpa [Nat.one_mul] using h
  rw [hz]
  have hassoc : bvToBits m1 ++ [true] ++ List.replicate (b - 1 - t) false ++ encodeLen t b
      = bvToBits m1 ++ padBlockBits b t b := by
    simp [padBlockBits, List.append_assoc]
  rw [hassoc, splitBlocks_append_block hb m1,
    splitBlocks_single_block hb _ (padBlockBits_length htb)]
  rfl

/-- Padding a 3-block message `m1 || m2 || m3` yields the 4-block list
    `[m1, m2, m3, padBlock b t (3 * b)]`. -/
theorem lsPad_blocks_3 {b t : Nat} (htb : t + 1 ≤ b) (m1 m2 m3 : BitVec b) :
    splitBlocks b (lsPad b t (bvToBits m1 ++ bvToBits m2 ++ bvToBits m3))
      = [m1, m2, m3, padBlock b t (3 * b)] := by
  have hb : 0 < b := by omega
  unfold lsPad
  have hlen : (bvToBits m1 ++ bvToBits m2 ++ bvToBits m3).length = 3 * b := by
    simp only [List.length_append, bvToBits_length]; omega
  rw [hlen]
  rw [zero_pad_count_mul (b := b) (t := t) (k := 3) htb]
  have hassoc :
      bvToBits m1 ++ bvToBits m2 ++ bvToBits m3 ++ [true] ++
        List.replicate (b - 1 - t) false ++ encodeLen t (3 * b)
      = bvToBits m1 ++ (bvToBits m2 ++ (bvToBits m3 ++ padBlockBits b t (3 * b))) := by
    simp [padBlockBits, List.append_assoc]
  rw [hassoc, splitBlocks_append_block hb m1, splitBlocks_append_block hb m2,
    splitBlocks_append_block hb m3,
    splitBlocks_single_block hb _ (padBlockBits_length htb)]
  rfl

/--
  Backward Chaining Mode (BCM) iteration over a padded block list `m_1, ..., m_l` (`l >= 2`),
  verbatim from Andreeva and Preneel (SAC 2008) and Andreeva, Mennink, Preneel (JIPS 2010, Fig. 1):
    h_0 = IV XOR K1
    For i = 1 .. l - 2:
      h_i = F((msb_n(m_{i+1}) XOR h_{i-1}), m_i)
    h_{l-1} = F((msb_n(m_l XOR K2) XOR h_{l-2}), m_{l-1} XOR (0^{b-n} || K1))
    h_l     = F(h_{l-1} XOR K3, m_l XOR K2).
-/
def bcmLoop {n b : Nat} (hnb : n ≤ b) (F : BitVec n → BitVec b → BitVec n)
    (K1 K3 : BitVec n) (K2 : BitVec b) : BitVec n → List (BitVec b) → BitVec n
  | h, [m_prev, m_last] =>
      let h_prev := F (msbN n b hnb (m_last ^^^ K2) ^^^ h) (m_prev ^^^ padL n b K1)
      F (h_prev ^^^ K3) (m_last ^^^ K2)
  | h, m_i :: m_next :: rest =>
      let h_i := F (msbN n b hnb m_next ^^^ h) m_i
      bcmLoop hnb F K1 K3 K2 h_i (m_next :: rest)
  | h, _ => h

/-- BCM evaluated on an arbitrary list of padded blocks. -/
def bcmBlocks {n b : Nat} (hnb : n ≤ b) (F : BitVec n → BitVec b → BitVec n)
    (IV K1 K3 : BitVec n) (K2 : BitVec b) (blocks : List (BitVec b)) : BitVec n :=
  bcmLoop hnb F K1 K3 K2 (IV ^^^ K1) blocks

/-- Full BCM hash function `BCM_F(K1 || K2 || K3, M)` with length-strengthening padding `ls-pad`. -/
def bcmHash {n b t : Nat} (hnb : n ≤ b) (F : BitVec n → BitVec b → BitVec n)
    (IV K1 K3 : BitVec n) (K2 : BitVec b) (M : List Bool) : BitVec n :=
  bcmBlocks hnb F IV K1 K3 K2 (splitBlocks b (lsPad b t M))


/-! ## Part 2: Exact Algebraic Length-Extension Theorems for BCM -/

/-- The 1-block message corresponding to `m1 : BitVec b`. -/
def msg1 {b : Nat} (m1 : BitVec b) : List Bool :=
  bvToBits m1

/-- The 3-block extended message corresponding to `m1 : BitVec b` and key `(K1, K2, K3)`. -/
def extMsg {n b t : Nat} (K1 K3 : BitVec n) (K2 : BitVec b) (m1 : BitVec b) : List Bool :=
  bvToBits (m1 ^^^ padL n b K1) ++ bvToBits (padBlock b t b ^^^ K2) ++ bvToBits (padR n b K3)

/-- The three key-dependent constants (independent of `m1`) used in the 2-call extension. -/
def extConstC1 {n b t : Nat} (hnb : n ≤ b) (K2 : BitVec b) : BitVec n :=
  msbN n b hnb (padBlock b t (3 * b) ^^^ K2)

def extConstD1 {n b : Nat} (K1 K3 : BitVec n) : BitVec b :=
  padR n b K3 ^^^ padL n b K1

def extConstD2 {b t : Nat} (K2 : BitVec b) : BitVec b :=
  padBlock b t (3 * b) ^^^ K2

/--
  Theorem 1 (Unconditional Exact Length-Extension Identity for BCM):
  For ALL `n <= b`, `t + 1 <= b`, ALL compression functions `F`, ALL IV and keys `(K1, K2, K3)`,
  and ALL 1-block messages `m1 : BitVec b`, `BCM_F(K, extMsg K m1)` is computed from
  `BCM_F(K, msg1 m1)` using ONLY two calls to `F` with message-independent constants.
-/
theorem bcm_length_extension {n b t : Nat} (hnb : n ≤ b) (htb : t + 1 ≤ b)
    (F : BitVec n → BitVec b → BitVec n)
    (IV K1 K3 : BitVec n) (K2 : BitVec b) (m1 : BitVec b) :
    bcmHash (t := t) hnb F IV K1 K3 K2 (extMsg (t := t) K1 K3 K2 m1) =
      let y := bcmHash (t := t) hnb F IV K1 K3 K2 (msg1 m1)
      let u := F (extConstC1 (t := t) hnb K2 ^^^ y) (extConstD1 K1 K3)
      F (u ^^^ K3) (extConstD2 (t := t) K2) := by
  unfold bcmHash bcmBlocks msg1 extMsg extConstC1 extConstD1 extConstD2
  rw [lsPad_blocks_1 htb, lsPad_blocks_3 htb]
  simp only [bcmLoop, msbN_padR hnb K3]
  rw [BitVec.xor_comm K3]

/--
  Theorem 2 (General Arbitrary-Length Extension Identity for BCM when `2 * n <= b`):
  For ANY prefix `pref` of arbitrary length and ANY last two blocks `(m_prev, m_last)`,
  appending `[padR K3, p_new]` after XORing `m_prev` with `padL K1` and `m_last` with `K2`
  computes the extended BCM digest from the shorter BCM digest in 2 calls to `F`.
-/
theorem bcmLoop_prefix_invariance {n b : Nat} (h2nb : 2 * n ≤ b)
    (F : BitVec n → BitVec b → BitVec n)
    (K1 K3 : BitVec n) (K2 : BitVec b)
    (pref : List (BitVec b)) (m_prev m_last p_new : BitVec b) :
    ∀ h : BitVec n,
      bcmLoop (by omega) F K1 K3 K2 h
        (pref ++ [m_prev ^^^ padL n b K1, m_last ^^^ K2, padR n b K3, p_new]) =
      let y := bcmLoop (by omega) F K1 K3 K2 h (pref ++ [m_prev, m_last])
      let u := F (msbN n b (by omega) (p_new ^^^ K2) ^^^ y) (padR n b K3 ^^^ padL n b K1)
      F (u ^^^ K3) (p_new ^^^ K2) := by
  induction pref with
  | nil =>
    intro h
    simp only [List.nil_append, bcmLoop, msbN_padR (by omega : n ≤ b) K3]
    rw [BitVec.xor_comm K3]
  | cons a rest ih =>
    intro h
    cases rest with
    | nil =>
      simp only [List.cons_append, List.nil_append, bcmLoop, msbN_padR (by omega : n ≤ b) K3]
      rw [msbN_xor_padL h2nb m_prev K1, BitVec.xor_comm K3]
    | cons a2 rest2 =>
      simp only [List.cons_append]
      have h1 : rest2 ++ [m_prev ^^^ padL n b K1, m_last ^^^ K2, padR n b K3, p_new] ≠ [] := by simp
      have h2 : rest2 ++ [m_prev, m_last] ≠ [] := by simp
      cases hr1 : rest2 ++ [m_prev ^^^ padL n b K1, m_last ^^^ K2, padR n b K3, p_new] with
      | nil => exact absurd hr1 h1
      | cons r1 rs1 =>
        cases hr2 : rest2 ++ [m_prev, m_last] with
        | nil => exact absurd hr2 h2
        | cons r2 rs2 =>
          simp only [bcmLoop]
          rw [← hr1, ← hr2]
          simpa [List.cons_append] using ih (F (msbN n b (by omega) a2 ^^^ h) a)

theorem bcm_length_extension_general {n b : Nat} (h2nb : 2 * n ≤ b)
    (F : BitVec n → BitVec b → BitVec n)
    (IV K1 K3 : BitVec n) (K2 : BitVec b)
    (pref : List (BitVec b)) (m_prev m_last p_new : BitVec b) :
    bcmBlocks (by omega) F IV K1 K3 K2
      (pref ++ [m_prev ^^^ padL n b K1, m_last ^^^ K2, padR n b K3, p_new]) =
    let y := bcmBlocks (by omega) F IV K1 K3 K2 (pref ++ [m_prev, m_last])
    let u := F (msbN n b (by omega) (p_new ^^^ K2) ^^^ y) (padR n b K3 ^^^ padL n b K1)
    F (u ^^^ K3) (p_new ^^^ K2) :=
  bcmLoop_prefix_invariance h2nb F K1 K3 K2 pref m_prev m_last p_new (IV ^^^ K1)

/-- Injectivity of `msg1` and `extMsg`, and disjointness of their images. -/
theorem msg1_injective {b : Nat} {m1 m2 : BitVec b} (h : msg1 m1 = msg1 m2) : m1 = m2 := by
  have h1 := congrArg (bitsToBv b) h
  simpa [msg1, bitsToBv_bvToBits] using h1

theorem extMsg_injective {n b t : Nat} {K1 K3 : BitVec n} {K2 : BitVec b}
    {m1 m2 : BitVec b}
    (h : extMsg (t := t) K1 K3 K2 m1 = extMsg (t := t) K1 K3 K2 m2) : m1 = m2 := by
  unfold extMsg at h
  have htake := congrArg (List.take b) h
  have h1 : (bvToBits (m1 ^^^ padL n b K1) ++ bvToBits (padBlock b t b ^^^ K2) ++
      bvToBits (padR n b K3)).take b = bvToBits (m1 ^^^ padL n b K1) := by
    have hle : b ≤ (bvToBits (m1 ^^^ padL n b K1)).length := by rw [bvToBits_length]; exact Nat.le_refl _
    have hge : (bvToBits (m1 ^^^ padL n b K1)).length ≤ b := by rw [bvToBits_length]; exact Nat.le_refl _
    rw [List.append_assoc, List.take_append_of_le_length hle, List.take_of_length_le hge]
  have h2 : (bvToBits (m2 ^^^ padL n b K1) ++ bvToBits (padBlock b t b ^^^ K2) ++
      bvToBits (padR n b K3)).take b = bvToBits (m2 ^^^ padL n b K1) := by
    have hle : b ≤ (bvToBits (m2 ^^^ padL n b K1)).length := by rw [bvToBits_length]; exact Nat.le_refl _
    have hge : (bvToBits (m2 ^^^ padL n b K1)).length ≤ b := by rw [bvToBits_length]; exact Nat.le_refl _
    rw [List.append_assoc, List.take_append_of_le_length hle, List.take_of_length_le hge]
  rw [h1, h2] at htake
  have hbv := congrArg (bitsToBv b) htake
  simp only [bitsToBv_bvToBits] at hbv
  have hxor := congrArg (· ^^^ padL n b K1) hbv
  simpa [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero] using hxor

theorem msg1_ne_extMsg {n b t : Nat} (hb : 0 < b) (K1 K3 : BitVec n) (K2 : BitVec b)
    (m1 m2 : BitVec b) : msg1 m1 ≠ extMsg (t := t) K1 K3 K2 m2 := by
  intro h
  have hlen := congrArg List.length h
  simp only [msg1, extMsg, List.length_append, bvToBits_length] at hlen
  omega


/-! ## Part 3: Finite Exact Counting over Oracle Spaces -/

/-- Exact sum of `g : Fin k -> Nat` over `0 .. k-1`. -/
def sumFin : (k : Nat) → (Fin k → Nat) → Nat
  | 0, _ => 0
  | k + 1, g => sumFin k (fun i => g i.castSucc) + g ⟨k, Nat.lt_succ_self k⟩

theorem sumFin_const (k c : Nat) : sumFin k (fun _ => c) = k * c := by
  induction k with
  | zero => simp [sumFin]
  | succ k ih =>
    simp only [sumFin, ih, Nat.succ_mul]

theorem sumFin_add {k : Nat} (g1 g2 : Fin k → Nat) :
    sumFin k (fun i => g1 i + g2 i) = sumFin k g1 + sumFin k g2 := by
  induction k with
  | zero => simp [sumFin]
  | succ k ih =>
    simp only [sumFin, ih]
    omega

theorem sumFin_le {k : Nat} {g1 g2 : Fin k → Nat} (h : ∀ i, g1 i ≤ g2 i) :
    sumFin k g1 ≤ sumFin k g2 := by
  induction k with
  | zero => simp [sumFin]
  | succ k ih =>
    simp only [sumFin]
    exact Nat.add_le_add (ih (fun i => h i.castSucc)) (h ⟨k, Nat.lt_succ_self k⟩)

theorem sumFin_mul_left {k : Nat} (c : Nat) (g : Fin k → Nat) :
    sumFin k (fun i => c * g i) = c * sumFin k g := by
  induction k with
  | zero => simp [sumFin]
  | succ k ih =>
    simp only [sumFin, ih, Nat.mul_add]

theorem sumFin_swap {k1 k2 : Nat} (g : Fin k1 → Fin k2 → Nat) :
    sumFin k1 (fun i => sumFin k2 (fun j => g i j)) =
      sumFin k2 (fun j => sumFin k1 (fun i => g i j)) := by
  induction k1 with
  | zero =>
    simp only [sumFin]
    rw [sumFin_const, Nat.mul_zero]
  | succ k1 ih =>
    simp only [sumFin, ih]
    rw [← sumFin_add]

/-- Indicator `1` if `p` is true, `0` otherwise. -/
def ind (b : Bool) : Nat := if b then 1 else 0

theorem sumFin_ind_eq_one {k : Nat} (a : Fin k) :
    sumFin k (fun i => ind (i == a)) = 1 := by
  induction k with
  | zero => exact Fin.elim0 a
  | succ k ih =>
    simp only [sumFin]
    by_cases ha : a.val < k
    · have hne : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) ≠ a := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      have hlast : ind ((⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) == a) = 0 := by
        simp [ind, beq_iff_eq, hne]
      rw [hlast, Nat.add_zero]
      have hcast : ∀ i : Fin k, (i.castSucc == a) = (i == ⟨a.val, ha⟩) := by
        intro i
        apply Bool.eq_iff_iff.2
        simp only [beq_iff_eq, Fin.ext_iff, Fin.val_castSucc]
      have hsum : sumFin k (fun i => ind (i.castSucc == a))
          = sumFin k (fun i => ind (i == ⟨a.val, ha⟩)) := by
        simp only [hcast]
      rw [hsum, ih ⟨a.val, ha⟩]
    · have ha_lt : a.val < k + 1 := a.isLt
      have heq : a = ⟨k, Nat.lt_succ_self k⟩ := by
        apply Fin.ext; change a.val = k; omega
      subst heq
      have hlast : ind ((⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) == ⟨k, Nat.lt_succ_self k⟩) = 1 := by
        simp [ind]
      have hzero : ∀ i : Fin k, ind (i.castSucc == (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1))) = 0 := by
        intro i
        have hi_lt : i.val < k := i.isLt
        have hne : i.castSucc ≠ (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) := by
          intro h; have := congrArg Fin.val h; simp only [Fin.val_castSucc] at this; change i.val = k at this; omega
        simp [ind, beq_iff_eq, hne]
      have hsum : sumFin k (fun i => ind (i.castSucc == (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)))) = 0 := by
        have : (fun i : Fin k => ind (i.castSucc == (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)))) = (fun _ => 0) := by
          funext i; exact hzero i
        rw [this, sumFin_const, Nat.mul_zero]
      rw [hsum, hlast, Nat.zero_add]

/-- Extend `f : Fin D -> Fin M` by a new coordinate value `v` at index `D`. -/
def extendFun {D M : Nat} (f : Fin D → Fin M) (v : Fin M) : Fin (D + 1) → Fin M :=
  fun i => if h : i.val < D then f ⟨i.val, h⟩ else v

/-- Pointwise update of `f : Fin D -> Fin M` at coordinate `j`. -/
def updateFun {D M : Nat} (f : Fin D → Fin M) (j : Fin D) (v : Fin M) : Fin D → Fin M :=
  fun i => if i = j then v else f i

theorem updateFun_self {D M : Nat} (f : Fin D → Fin M) (j : Fin D) (v : Fin M) :
    updateFun f j v j = v := by
  simp [updateFun]

theorem updateFun_ne {D M : Nat} (f : Fin D → Fin M) {i j : Fin D} (h : i ≠ j) (v : Fin M) :
    updateFun f j v i = f i := by
  simp [updateFun, h]

/-- Exact sum over all `M^D` functions `Fin D -> Fin M`. -/
def sumFinFun : (D M : Nat) → ((Fin D → Fin M) → Nat) → Nat
  | 0, _, g => g (fun i => Fin.elim0 i)
  | D + 1, M, g => sumFin M (fun v => sumFinFun D M (fun f => g (extendFun f v)))

theorem sumFinFun_const (D M c : Nat) :
    sumFinFun D M (fun _ => c) = c * M ^ D := by
  induction D with
  | zero => simp [sumFinFun]
  | succ D ih =>
    simp only [sumFinFun, ih, sumFin_const, Nat.pow_succ]
    rw [Nat.mul_comm M (c * M ^ D), Nat.mul_assoc]

theorem sumFinFun_add {D M : Nat} (g1 g2 : (Fin D → Fin M) → Nat) :
    sumFinFun D M (fun f => g1 f + g2 f) = sumFinFun D M g1 + sumFinFun D M g2 := by
  induction D with
  | zero => simp [sumFinFun]
  | succ D ih =>
    simp only [sumFinFun]
    have hstep : ∀ v, sumFinFun D M (fun f => g1 (extendFun f v) + g2 (extendFun f v))
        = sumFinFun D M (fun f => g1 (extendFun f v)) + sumFinFun D M (fun f => g2 (extendFun f v)) :=
      fun v => ih _ _
    simp only [hstep, sumFin_add]

theorem sumFinFun_le {D M : Nat} {g1 g2 : (Fin D → Fin M) → Nat}
    (h : ∀ f, g1 f ≤ g2 f) : sumFinFun D M g1 ≤ sumFinFun D M g2 := by
  induction D with
  | zero => exact h _
  | succ D ih =>
    simp only [sumFinFun]
    exact sumFin_le (fun v => ih (fun f => h (extendFun f v)))

theorem sumFinFun_mul_left {D M : Nat} (c : Nat) (g : (Fin D → Fin M) → Nat) :
    sumFinFun D M (fun f => c * g f) = c * sumFinFun D M g := by
  induction D with
  | zero => simp [sumFinFun]
  | succ D ih =>
    simp only [sumFinFun]
    have hstep : ∀ v, sumFinFun D M (fun f => c * g (extendFun f v))
        = c * sumFinFun D M (fun f => g (extendFun f v)) :=
      fun v => ih _
    simp only [hstep, sumFin_mul_left]

theorem sumFinFun_swap_fin {D M k : Nat} (g : Fin k → (Fin D → Fin M) → Nat) :
    sumFin k (fun i => sumFinFun D M (fun f => g i f)) =
      sumFinFun D M (fun f => sumFin k (fun i => g i f)) := by
  induction D with
  | zero => simp [sumFinFun]
  | succ D ih =>
    simp only [sumFinFun]
    rw [sumFin_swap]
    congr 1; funext v
    exact ih (fun i f => g i (extendFun f v))

theorem updateFun_extendFun_last {D M : Nat} (f : Fin D → Fin M) (w v : Fin M) :
    updateFun (extendFun f w) ⟨D, Nat.lt_succ_self D⟩ v = extendFun f v := by
  funext i
  unfold updateFun extendFun
  by_cases hi : i.val < D
  · have hne : i ≠ ⟨D, Nat.lt_succ_self D⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    simp [hi, hne]
  · have hi_lt : i.val < D + 1 := i.isLt
    have heq : i = ⟨D, Nat.lt_succ_self D⟩ := by
      apply Fin.ext; change i.val = D; omega
    simp [heq]

theorem updateFun_extendFun_castSucc {D M : Nat} (f : Fin D → Fin M) (w v : Fin M) (j : Fin D) :
    updateFun (extendFun f w) j.castSucc v = extendFun (updateFun f j v) w := by
  funext i
  unfold updateFun extendFun
  by_cases hi : i.val < D
  · simp only [hi, ↓reduceDIte]
    by_cases hij : (⟨i.val, hi⟩ : Fin D) = j
    · have h1 : i = j.castSucc := by
        apply Fin.ext
        have hval : i.val = j.val := congrArg Fin.val hij
        simpa [Fin.val_castSucc] using hval
      simp [h1]
    · have h1 : i ≠ j.castSucc := by
        intro h
        apply hij
        apply Fin.ext
        have hval : i.val = j.val := by simpa [Fin.val_castSucc] using congrArg Fin.val h
        exact hval
      simp [h1, hij]
  · have hj_lt : j.val < D := j.isLt
    have hne : i ≠ j.castSucc := by
      intro h; have := congrArg Fin.val h; simp only [Fin.val_castSucc] at this; omega
    simp [hi, hne]

/--
  Coupling / resampling identity: summing `g (updateFun f j v)` over all `(v, f)`
  equals `M` times the sum of `g f` over all `f`.
-/
theorem sumFinFun_update {D M : Nat} (j : Fin D) (g : (Fin D → Fin M) → Nat) :
    sumFin M (fun v => sumFinFun D M (fun f => g (updateFun f j v))) =
      M * sumFinFun D M g := by
  induction D with
  | zero => exact Fin.elim0 j
  | succ D ih =>
    simp only [sumFinFun]
    by_cases hj : j.val < D
    · let j' : Fin D := ⟨j.val, hj⟩
      have hjeq : j = j'.castSucc := by apply Fin.ext; rfl
      rw [hjeq]
      have hrew : ∀ v w,
          sumFinFun D M (fun f => g (updateFun (extendFun f w) j'.castSucc v)) =
          sumFinFun D M (fun f => g (extendFun (updateFun f j' v) w)) := by
        intro v w; congr 1; funext f; rw [updateFun_extendFun_castSucc]
      simp only [hrew]
      rw [sumFin_swap]
      have hih : ∀ w,
          sumFin M (fun v => sumFinFun D M (fun f => g (extendFun (updateFun f j' v) w))) =
          M * sumFinFun D M (fun f => g (extendFun f w)) :=
        fun w => ih j' (fun f => g (extendFun f w))
      simp only [hih, sumFin_mul_left]
    · have hj_lt : j.val < D + 1 := j.isLt
      have hjeq : j = ⟨D, Nat.lt_succ_self D⟩ := by apply Fin.ext; dsimp; omega
      rw [hjeq]
      have hrew : ∀ v w,
          sumFinFun D M (fun f => g (updateFun (extendFun f w) ⟨D, Nat.lt_succ_self D⟩ v)) =
          sumFinFun D M (fun f => g (extendFun f v)) := by
        intro v w; congr 1; funext f; rw [updateFun_extendFun_last]
      simp only [hrew, sumFin_const, sumFin_mul_left]


/-! ## Part 4: Adaptive Oracle Algorithms and Information-Theoretic Indifferentiability Bound -/

/--
  An adaptive oracle algorithm making at most `q` queries to an oracle `R : Fin D -> Fin M`
  and returning a value of type `α`.
-/
inductive OracleAlg (D M : Nat) (α : Type) : Nat → Type
  | done {q : Nat} (a : α) : OracleAlg D M α q
  | query {q : Nat} (x : Fin D) (k : Fin M → OracleAlg D M α q) : OracleAlg D M α (q + 1)

def OracleAlg.eval {D M : Nat} {α : Type} : {q : Nat} → OracleAlg D M α q → (Fin D → Fin M) → α
  | _, .done a, _ => a
  | _, .query x k, R => (k (R x)).eval R

def OracleAlg.queries {D M : Nat} {α : Type} :
    {q : Nat} → OracleAlg D M α q → (Fin D → Fin M) → List (Fin D)
  | _, .done _, _ => []
  | _, .query x k, R => x :: (k (R x)).queries R

/-- Budget weakening for `OracleAlg`. -/
def OracleAlg.weaken {D M : Nat} {α : Type} :
    {q1 q2 : Nat} → q1 ≤ q2 → OracleAlg D M α q1 → OracleAlg D M α q2
  | _, _, _, .done a => .done a
  | _ + 1, _ + 1, h, .query x k =>
      .query x (fun v => (k v).weaken (Nat.le_of_succ_le_succ h))
  | _ + 1, 0, h, .query _ _ => absurd h (Nat.not_succ_le_zero _)

theorem OracleAlg.eval_weaken {D M : Nat} {α : Type} {q1 q2 : Nat} (h : q1 ≤ q2)
    (A : OracleAlg D M α q1) (R : Fin D → Fin M) :
    (A.weaken h).eval R = A.eval R := by
  induction A generalizing q2 with
  | done a =>
    cases q2 <;> rfl
  | query x k ih =>
    cases q2 with
    | zero => exact absurd h (Nat.not_succ_le_zero _)
    | succ q2 => exact ih (R x) (Nat.le_of_succ_le_succ h)

/-- Sequential composition of two oracle algorithms with budgets `q1` and `q2`. -/
def OracleAlg.seq {D M : Nat} {α β : Type} :
    {q1 q2 : Nat} → OracleAlg D M α q1 → (α → OracleAlg D M β q2) → OracleAlg D M β (q1 + q2)
  | q1, q2, .done a, f => (f a).weaken (Nat.le_add_left q2 q1)
  | q1 + 1, q2, .query x k, f =>
      have h : (q1 + q2) + 1 = (q1 + 1) + q2 := by omega
      h ▸ OracleAlg.query x (fun v => (k v).seq f)

theorem OracleAlg.eval_cast {D M : Nat} {α : Type} {q1 q2 : Nat} (heq : q1 = q2)
    (B : OracleAlg D M α q1) (R : Fin D → Fin M) :
    (heq ▸ B).eval R = B.eval R := by
  subst heq; rfl

theorem OracleAlg.eval_seq {D M : Nat} {α β : Type} {q1 q2 : Nat}
    (A : OracleAlg D M α q1) (f : α → OracleAlg D M β q2) (R : Fin D → Fin M) :
    (A.seq f).eval R = (f (A.eval R)).eval R := by
  induction A with
  | done a =>
    unfold OracleAlg.seq
    exact OracleAlg.eval_weaken (Nat.le_add_left q2 _) (f a) R
  | query x k ih =>
    unfold OracleAlg.seq
    rw [OracleAlg.eval_cast]
    exact ih (R x)

theorem OracleAlg.queries_length_le {D M : Nat} {α : Type} {q : Nat}
    (A : OracleAlg D M α q) (R : Fin D → Fin M) :
    (A.queries R).length ≤ q := by
  induction A with
  | done _ => simp [OracleAlg.queries]
  | query x k ih =>
    simp only [OracleAlg.queries, List.length_cons]
    exact Nat.succ_le_succ (ih (R x))

/-- If `R1` and `R2` agree outside `x0` and `x0` is not queried under `R1`,
    then `A` behaves identically on `R1` and `R2`. -/
theorem OracleAlg.eval_and_queries_eq_of_not_mem {D M : Nat} {α : Type} {q : Nat}
    (A : OracleAlg D M α q) (R1 R2 : Fin D → Fin M) (x0 : Fin D)
    (hagree : ∀ x, x ≠ x0 → R1 x = R2 x)
    (hnot : x0 ∉ A.queries R1) :
    A.eval R1 = A.eval R2 ∧ A.queries R1 = A.queries R2 := by
  induction A with
  | done a => exact ⟨rfl, rfl⟩
  | query x k ih =>
    simp only [OracleAlg.queries, List.mem_cons, not_or] at hnot
    have hne : x ≠ x0 := fun h => hnot.1 h.symm
    have hrx : R1 x = R2 x := hagree x hne
    have hrec := ih (R1 x) hnot.2
    constructor
    · simp only [OracleAlg.eval, ← hrx, hrec.1]
    · simp only [OracleAlg.queries, ← hrx, hrec.2]

/-- Updating `R` at `x0` does not change whether `x0` is queried by `A`. -/
theorem OracleAlg.mem_queries_update_iff {D M : Nat} {α : Type} {q : Nat}
    (A : OracleAlg D M α q) (R : Fin D → Fin M) (x0 : Fin D) (v : Fin M) :
    x0 ∈ A.queries (updateFun R x0 v) ↔ x0 ∈ A.queries R := by
  constructor
  · intro hmem
    exact Decidable.byContradiction fun hnot => by
      have heq := (A.eval_and_queries_eq_of_not_mem R (updateFun R x0 v) x0
        (fun x hne => (updateFun_ne R hne v).symm) hnot).2
      rw [← heq] at hmem
      exact hnot hmem
  · intro hmem
    exact Decidable.byContradiction fun hnot => by
      have hagree : ∀ x, x ≠ x0 → updateFun R x0 v x = R x :=
        fun x hne => updateFun_ne R hne v
      have heq := (A.eval_and_queries_eq_of_not_mem (updateFun R x0 v) R x0 hagree hnot).2
      rw [← heq] at hmem
      exact hnot hmem

/-- Updating `R` at `x1` does not change whether `{x1, x2}` is hit by `A`. -/
theorem OracleAlg.hit_pair_update_iff {D M : Nat} {α : Type} {q : Nat}
    (A : OracleAlg D M α q) (R : Fin D → Fin M) (x1 x2 : Fin D) (v : Fin M) :
    (x1 ∈ A.queries (updateFun R x1 v) ∨ x2 ∈ A.queries (updateFun R x1 v)) ↔
      (x1 ∈ A.queries R ∨ x2 ∈ A.queries R) := by
  by_cases h1 : x1 ∈ A.queries R
  · have h1' : x1 ∈ A.queries (updateFun R x1 v) := (A.mem_queries_update_iff R x1 v).2 h1
    exact ⟨fun _ => Or.inl h1, fun _ => Or.inl h1'⟩
  · have heq := (A.eval_and_queries_eq_of_not_mem R (updateFun R x1 v) x1
      (fun x hne => (updateFun_ne R hne v).symm) h1).2
    rw [heq]

/--
  Bound on the number of `m : Fin N` such that `iota1 m` or `iota3 m` appears in a fixed
  query list `qs : List (Fin D)` when `iota1, iota3 : Fin N -> Fin D` are injective with
  disjoint images.
-/
theorem sumFin_hit_list_le {D N : Nat} (iota1 iota3 : Fin N → Fin D)
    (hinj1 : ∀ m1 m2, iota1 m1 = iota1 m2 → m1 = m2)
    (hinj3 : ∀ m1 m2, iota3 m1 = iota3 m2 → m1 = m2)
    (hdisj : ∀ m1 m2, iota1 m1 ≠ iota3 m2)
    (qs : List (Fin D)) :
    sumFin N (fun m => ind (qs.elem (iota1 m) || qs.elem (iota3 m))) ≤ qs.length := by
  induction qs with
  | nil =>
    simp only [List.elem_nil, Bool.or_self, ind, Bool.false_eq_true, ↓reduceIte,
      sumFin_const, Nat.mul_zero, List.length_nil, Nat.le_refl]
  | cons d ds ih =>
    have hsplit : ∀ m : Fin N,
        ind ((d :: ds).elem (iota1 m) || (d :: ds).elem (iota3 m)) ≤
          ind ((iota1 m == d) || (iota3 m == d)) + ind (ds.elem (iota1 m) || ds.elem (iota3 m)) := by
      intro m
      simp only [List.elem_cons]
      cases (iota1 m == d) <;> cases (iota3 m == d) <;>
        cases (ds.elem (iota1 m)) <;> cases (ds.elem (iota3 m)) <;> decide
    have hle1 := sumFin_le hsplit
    rw [sumFin_add] at hle1
    have hhead : sumFin N (fun m => ind ((iota1 m == d) || (iota3 m == d))) ≤ 1 := by
      by_cases h1 : ∃ m0 : Fin N, iota1 m0 = d
      · rcases h1 with ⟨m0, hm0⟩
        have hpt : ∀ m : Fin N, ind ((iota1 m == d) || (iota3 m == d)) ≤ ind (m == m0) := by
          intro m
          have hne3 : iota3 m ≠ d := by rw [← hm0]; exact fun h => hdisj m0 m h.symm
          by_cases hm : m = m0
          · subst hm; simp [ind, hm0]
          · have hne1 : iota1 m ≠ d := by rw [← hm0]; exact fun h => hm (hinj1 m m0 h)
            simp [ind, beq_iff_eq, hne1, hne3]
        exact Nat.le_trans (sumFin_le hpt) (by rw [sumFin_ind_eq_one m0]; exact Nat.le_refl 1)
      · by_cases h3 : ∃ m0 : Fin N, iota3 m0 = d
        · rcases h3 with ⟨m0, hm0⟩
          have hpt : ∀ m : Fin N, ind ((iota1 m == d) || (iota3 m == d)) ≤ ind (m == m0) := by
            intro m
            have hne1 : iota1 m ≠ d := fun h => h1 ⟨m, h⟩
            by_cases hm : m = m0
            · subst hm; simp [ind, hm0]
            · have hne3 : iota3 m ≠ d := by rw [← hm0]; exact fun h => hm (hinj3 m m0 h)
              simp [ind, beq_iff_eq, hne1, hne3]
          exact Nat.le_trans (sumFin_le hpt) (by rw [sumFin_ind_eq_one m0]; exact Nat.le_refl 1)
        · have hzero : ∀ m : Fin N, ind ((iota1 m == d) || (iota3 m == d)) = 0 := by
            intro m
            have hne1 : iota1 m ≠ d := fun h => h1 ⟨m, h⟩
            have hne3 : iota3 m ≠ d := fun h => h3 ⟨m, h⟩
            simp [ind, beq_iff_eq, hne1, hne3]
          have hsum : sumFin N (fun m => ind ((iota1 m == d) || (iota3 m == d))) = 0 := by
            have : (fun m : Fin N => ind ((iota1 m == d) || (iota3 m == d))) = (fun _ => 0) := by
              funext m; exact hzero m
            rw [this, sumFin_const, Nat.mul_zero]
          omega
    simp only [List.length_cons]
    omega

/--
  Core Information-Theoretic Coupling Lemma:
  For any family of `q`-query oracle algorithms `A : Fin M -> OracleAlg D M (Fin M) q`,
  and any two disjoint injections `iota1, iota3 : Fin N -> Fin D`,
  the number of pairs `(R, m)` with `A (R (iota1 m)) .eval R = R (iota3 m)` satisfies:
    M * count <= (q * M + N) * M^D.
  Dividing by `M * N * M^D`, the success probability is at most `q / N + 1 / M`.
-/
theorem ideal_prediction_bound {D M N q : Nat}
    (iota1 iota3 : Fin N → Fin D)
    (hinj1 : ∀ m1 m2, iota1 m1 = iota1 m2 → m1 = m2)
    (hinj3 : ∀ m1 m2, iota3 m1 = iota3 m2 → m1 = m2)
    (hdisj : ∀ m1 m2, iota1 m1 ≠ iota3 m2)
    (A : Fin M → OracleAlg D M (Fin M) q) :
    M * sumFinFun D M (fun R =>
          sumFin N (fun m => ind ((A (R (iota1 m))).eval R == R (iota3 m))))
      ≤ (q * M + N) * M ^ D := by
  let hitB (R : Fin D → Fin M) (m : Fin N) : Bool :=
    ((A (R (iota1 m))).queries R).elem (iota1 m) ||
    ((A (R (iota1 m))).queries R).elem (iota3 m)
  let winB (R : Fin D → Fin M) (m : Fin N) : Bool :=
    (A (R (iota1 m))).eval R == R (iota3 m)
  -- Split win into (hit) + (not hit && win)
  have hsplit : ∀ R m, ind (winB R m) ≤ ind (hitB R m) + ind (!hitB R m && winB R m) := by
    intro R m
    cases hitB R m <;> cases winB R m <;> decide
  have hsum_split :
      sumFinFun D M (fun R => sumFin N (fun m => ind (winB R m))) ≤
      sumFinFun D M (fun R => sumFin N (fun m => ind (hitB R m))) +
      sumFinFun D M (fun R => sumFin N (fun m => ind (!hitB R m && winB R m))) := by
    rw [← sumFinFun_add]
    exact sumFinFun_le (fun R => by rw [← sumFin_add]; exact sumFin_le (hsplit R))
  -- Part A: Bound on Hit count via Coupling 1 (resampling R(iota1 m) with y)
  have hhit_bound :
      M * sumFinFun D M (fun R => sumFin N (fun m => ind (hitB R m))) ≤ q * M * M ^ D := by
    rw [← sumFinFun_swap_fin, ← sumFin_mul_left]
    have hstep : ∀ m : Fin N,
        M * sumFinFun D M (fun R => ind (hitB R m)) =
        sumFin M (fun y => sumFinFun D M (fun R =>
          ind (((A y).queries R).elem (iota1 m) || ((A y).queries R).elem (iota3 m)))) := by
      intro m
      rw [← sumFinFun_update (iota1 m) (fun R => ind (hitB R m))]
      congr 1; funext y; congr 1; funext R
      simp only [hitB, updateFun_self]
      have hiff :
          (((A y).queries (updateFun R (iota1 m) y)).elem (iota1 m) ||
            ((A y).queries (updateFun R (iota1 m) y)).elem (iota3 m)) =
          (((A y).queries R).elem (iota1 m) || ((A y).queries R).elem (iota3 m)) := by
        apply Bool.eq_iff_iff.2
        simp only [Bool.or_eq_true, List.elem_eq_mem, decide_eq_true_eq]
        exact (A y).hit_pair_update_iff R (iota1 m) (iota3 m) y
      rw [hiff]
    have hrew : sumFin N (fun m => M * sumFinFun D M (fun R => ind (hitB R m))) =
        sumFin M (fun y => sumFinFun D M (fun R =>
          sumFin N (fun m => ind (((A y).queries R).elem (iota1 m) || ((A y).queries R).elem (iota3 m))))) := by
      have h1 : sumFin N (fun m => M * sumFinFun D M (fun R => ind (hitB R m))) =
          sumFin N (fun m => sumFin M (fun y => sumFinFun D M (fun R =>
            ind (((A y).queries R).elem (iota1 m) || ((A y).queries R).elem (iota3 m))))) := by
        congr 1; funext m; exact hstep m
      rw [h1, sumFin_swap]
      congr 1; funext y
      exact sumFinFun_swap_fin _
    rw [hrew]
    have hinner : ∀ y R,
        sumFin N (fun m => ind (((A y).queries R).elem (iota1 m) || ((A y).queries R).elem (iota3 m))) ≤ q := by
      intro y R
      exact Nat.le_trans
        (sumFin_hit_list_le iota1 iota3 hinj1 hinj3 hdisj ((A y).queries R))
        ((A y).queries_length_le R)
    have hle := sumFin_le (fun y => sumFinFun_le (fun R => hinner y R))
    simp only [sumFinFun_const, sumFin_const] at hle
    have hcomm : M * (q * M ^ D) = q * M * M ^ D := by
      rw [← Nat.mul_assoc, Nat.mul_comm M q]
    exact hcomm ▸ hle
  -- Part B: Bound on (not hit && win) count via Coupling 2 (resampling R(iota3 m) with w)
  have hmiss_bound :
      M * sumFinFun D M (fun R => sumFin N (fun m => ind (!hitB R m && winB R m))) ≤ N * M ^ D := by
    rw [← sumFinFun_swap_fin, ← sumFin_mul_left]
    have hstep : ∀ m : Fin N,
        M * sumFinFun D M (fun R => ind (!hitB R m && winB R m)) ≤ M ^ D := by
      intro m
      rw [← sumFinFun_update (iota3 m) (fun R => ind (!hitB R m && winB R m))]
      rw [sumFinFun_swap_fin]
      have hpt : ∀ R : Fin D → Fin M,
          sumFin M (fun w => ind (!hitB (updateFun R (iota3 m) w) m && winB (updateFun R (iota3 m) w) m)) ≤ 1 := by
        intro R
        let y := R (iota1 m)
        let z := (A y).eval R
        have hne13 : iota1 m ≠ iota3 m := hdisj m m
        have hle_w : ∀ w : Fin M,
            ind (!hitB (updateFun R (iota3 m) w) m && winB (updateFun R (iota3 m) w) m) ≤
              ind (w == z) := by
          intro w
          let R' := updateFun R (iota3 m) w
          have hR1 : R' (iota1 m) = y := updateFun_ne R hne13 w
          have hR3 : R' (iota3 m) = w := updateFun_self R (iota3 m) w
          by_cases hhit : hitB R' m = true
          · show ind (!hitB R' m && winB R' m) ≤ ind (w == z)
            rw [hhit]; simp [ind]
          · have hhitF : hitB R' m = false := Bool.eq_false_iff.2 hhit
            have hnot3 : iota3 m ∉ (A y).queries R' := by
              intro hmem
              have : hitB R' m = true := by
                simp only [hitB, hR1, Bool.or_eq_true, List.elem_eq_mem, decide_eq_true_eq]
                exact Or.inr hmem
              rw [this] at hhitF; contradiction
            have heval : (A y).eval R' = z := by
              have hagree : ∀ x, x ≠ iota3 m → R' x = R x :=
                fun x hne => updateFun_ne R hne w
              exact ((A y).eval_and_queries_eq_of_not_mem R' R (iota3 m) hagree hnot3).1
            show ind (!hitB R' m && winB R' m) ≤ ind (w == z)
            rw [hhitF]
            simp only [winB, hR1, hR3, heval, Bool.not_false, Bool.true_and]
            have hsymm : (z == w) = (w == z) := by
              apply Bool.eq_iff_iff.2
              simp only [beq_iff_eq]
              exact eq_comm
            rw [hsymm]
            exact Nat.le_refl _
        exact Nat.le_trans (sumFin_le hle_w) (by rw [sumFin_ind_eq_one z]; exact Nat.le_refl 1)
      have hle := sumFinFun_le hpt
      rw [sumFinFun_const, Nat.one_mul] at hle
      exact hle
    have hle := sumFin_le hstep
    rw [sumFin_const] at hle
    exact hle
  -- Combine Part A and Part B
  have hmul := Nat.mul_le_mul_left M hsum_split
  rw [Nat.mul_add] at hmul
  have hadd := Nat.add_le_add hhit_bound hmiss_bound
  have hdist : q * M * M ^ D + N * M ^ D = (q * M + N) * M ^ D := by
    rw [Nat.add_mul]
  exact Nat.le_trans hmul (hdist ▸ hadd)


/-! ## Part 5: Indifferentiability Impossibility for BCM -/

/--
  A stateful two-call simulator `S^R` interacting with our 4-query distinguisher:
  call 1 receives `(h, m)` and makes at most `q1` queries to `R`, returning `(u, st)`;
  call 2 receives `(st, h', m')` and makes at most `q2` queries to `R`, returning `z`.
  Total oracle queries to `R` are at most `q1 + q2`.
-/
structure TwoCallSimulator (D n b q1 q2 : Nat) where
  St : Type
  call1 : BitVec n → BitVec b → OracleAlg D (2 ^ n) (BitVec n × St) q1
  call2 : St → BitVec n → BitVec b → OracleAlg D (2 ^ n) (BitVec n) q2

/--
  The 4-query distinguisher `D^{O1, O2}` in the real world `(BCM_F, F)`:
    1. Query `y = O1(msg1 m1)`
    2. Query `u = O2(extConstC1 ^^^ y, extConstD1)`
    3. Query `z = O2(u ^^^ K3, extConstD2)`
    4. Query `y' = O1(extMsg K1 K3 K2 m1)`
    5. Return `z == y'`.
-/
def realDistinguisher {n b t : Nat} (hnb : n ≤ b)
    (F : BitVec n → BitVec b → BitVec n)
    (IV K1 K3 : BitVec n) (K2 : BitVec b) (m1 : BitVec b) : Bool :=
  let y  := bcmHash (t := t) hnb F IV K1 K3 K2 (msg1 m1)
  let u  := F (extConstC1 (t := t) hnb K2 ^^^ y) (extConstD1 K1 K3)
  let z  := F (u ^^^ K3) (extConstD2 (t := t) K2)
  let y' := bcmHash (t := t) hnb F IV K1 K3 K2 (extMsg (t := t) K1 K3 K2 m1)
  z == y'

/-- In the real world `(BCM_F, F)`, our 4-query distinguisher accepts with probability 1
    (on EVERY compression function `F`, EVERY key `(K1, K2, K3)`, and EVERY `m1 : BitVec b`). -/
theorem bcm_real_distinguisher_always_accepts {n b t : Nat} (hnb : n ≤ b) (htb : t + 1 ≤ b)
    (F : BitVec n → BitVec b → BitVec n)
    (IV K1 K3 : BitVec n) (K2 : BitVec b) (m1 : BitVec b) :
    realDistinguisher (t := t) hnb F IV K1 K3 K2 m1 = true := by
  unfold realDistinguisher
  rw [bcm_length_extension hnb htb F IV K1 K3 K2 m1]
  simp

/--
  Embedding of a finite message domain `Fin D` supporting the 1-block and 3-block
  BCM messages via disjoint injections `iota1, iota3 : Fin (2^b) -> Fin D`.
-/
structure MessageDomain (b D : Nat) where
  iota1 : Fin (2 ^ b) → Fin D
  iota3 : Fin (2 ^ b) → Fin D
  inj1 : ∀ m1 m2, iota1 m1 = iota1 m2 → m1 = m2
  inj3 : ∀ m1 m2, iota3 m1 = iota3 m2 → m1 = m2
  disj : ∀ m1 m2, iota1 m1 ≠ iota3 m2

/--
  Run the same 4-query distinguisher in the ideal world `(R, S^R)` on message index `m : Fin (2^b)`
  and random oracle `R : Fin D -> Fin (2^n)`.
-/
def idealDistinguisher {D n b t q1 q2 : Nat} (hnb : n ≤ b)
    (dom : MessageDomain b D)
    (K1 K3 : BitVec n) (K2 : BitVec b)
    (S : TwoCallSimulator D n b q1 q2)
    (R : Fin D → Fin (2 ^ n)) (m : Fin (2 ^ b)) : Bool :=
  let y := BitVec.ofNat n (R (dom.iota1 m)).val
  let alg := (S.call1 (extConstC1 (t := t) hnb K2 ^^^ y) (extConstD1 K1 K3)).seq
    (fun (u, st) => S.call2 st (u ^^^ K3) (extConstD2 (t := t) K2))
  let z := alg.eval R
  let y' := BitVec.ofNat n (R (dom.iota3 m)).val
  z == y'

/-- Exact count of `(R, m)` pairs on which `idealDistinguisher` outputs `true`. -/
def idealWinCount {D n b t q1 q2 : Nat} (hnb : n ≤ b)
    (dom : MessageDomain b D)
    (K1 K3 : BitVec n) (K2 : BitVec b)
    (S : TwoCallSimulator D n b q1 q2) : Nat :=
  sumFinFun D (2 ^ n) (fun R =>
    sumFin (2 ^ b) (fun m => ind (idealDistinguisher (t := t) hnb dom K1 K3 K2 S R m)))

theorem bitVec_ofNat_eq_iff_fin {n : Nat} (a : BitVec n) (c : Fin (2 ^ n)) :
    (a == BitVec.ofNat n c.val) = (a.toFin == c) := by
  apply Bool.eq_iff_iff.2
  simp only [beq_iff_eq]
  constructor
  · intro h
    apply Fin.ext
    have hv := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt c.isLt] at hv
    exact hv
  · intro h
    apply BitVec.eq_of_toNat_eq
    have hv := congrArg Fin.val h
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt c.isLt]
    exact hv

/--
  Theorem 3 (Ideal-World Upper Bound for BCM):
  Against EVERY adaptive, stateful `(q1 + q2)`-query simulator `S`,
    2^n * idealWinCount(S) <= ((q1 + q2) * 2^n + 2^b) * (2^n)^D.
  Equivalently, `Pr[D^{R, S^R} = 1] <= (q1 + q2) / 2^b + 1 / 2^n`.
-/
theorem bcm_ideal_win_count_le {D n b t q1 q2 : Nat} (hnb : n ≤ b)
    (dom : MessageDomain b D)
    (K1 K3 : BitVec n) (K2 : BitVec b)
    (S : TwoCallSimulator D n b q1 q2) :
    2 ^ n * idealWinCount (t := t) hnb dom K1 K3 K2 S ≤
      ((q1 + q2) * 2 ^ n + 2 ^ b) * (2 ^ n) ^ D := by
  let A : Fin (2 ^ n) → OracleAlg D (2 ^ n) (Fin (2 ^ n)) (q1 + q2) := fun yFin =>
    let y := BitVec.ofNat n yFin.val
    let alg := (S.call1 (extConstC1 (t := t) hnb K2 ^^^ y) (extConstD1 K1 K3)).seq
      (fun (u, st) => S.call2 st (u ^^^ K3) (extConstD2 (t := t) K2))
    (alg.seq (fun z => OracleAlg.done (q := 0) z.toFin)).weaken (Nat.le_refl _)
  have hmain := ideal_prediction_bound dom.iota1 dom.iota3 dom.inj1 dom.inj3 dom.disj A
  have heq :
      idealWinCount (t := t) hnb dom K1 K3 K2 S =
      sumFinFun D (2 ^ n) (fun R =>
        sumFin (2 ^ b) (fun m => ind ((A (R (dom.iota1 m))).eval R == R (dom.iota3 m)))) := by
    unfold idealWinCount
    congr 1; funext R; congr 1; funext m
    unfold idealDistinguisher
    dsimp only [A]
    simp only [OracleAlg.eval_weaken, OracleAlg.eval_seq, OracleAlg.eval, bitVec_ofNat_eq_iff_fin]
  rw [heq]
  exact hmain

/--
  Theorem 4 (Main Indifferentiability Impossibility Theorem for BCM):
  For every `n, b, t` with `n <= b` and `t + 1 <= b`, every key `(K1, K2, K3)`,
  every finite message domain `dom` containing `{0,1}^b` and `{0,1}^{3b}` disjointly,
  and every stateful `(q1 + q2)`-query simulator `S`:
    1. In the real world `(BCM_F, F)`, our 4-query distinguisher accepts on ALL `F` and ALL `m`.
    2. In the ideal world `(R, S^R)`, the distinguishing gap satisfies
       `2^n * (2^b * (2^n)^D - idealWinCount S) >= (2^b * 2^n - (q1 + q2) * 2^n - 2^b) * (2^n)^D`,
       i.e., `Adv^PRO_{BCM, S}(D) >= 1 - (q1 + q2) / 2^b - 1 / 2^n`.
-/
theorem bcm_not_indifferentiable {D n b t q1 q2 : Nat} (hnb : n ≤ b) (htb : t + 1 ≤ b)
    (dom : MessageDomain b D)
    (IV K1 K3 : BitVec n) (K2 : BitVec b)
    (S : TwoCallSimulator D n b q1 q2) :
    (∀ (F : BitVec n → BitVec b → BitVec n) (m1 : BitVec b),
        realDistinguisher (t := t) hnb F IV K1 K3 K2 m1 = true) ∧
    2 ^ n * (2 ^ b * (2 ^ n) ^ D - idealWinCount (t := t) hnb dom K1 K3 K2 S) ≥
      (2 ^ b * 2 ^ n - (q1 + q2) * 2 ^ n - 2 ^ b) * (2 ^ n) ^ D := by
  constructor
  · intro F m1
    exact bcm_real_distinguisher_always_accepts hnb htb F IV K1 K3 K2 m1
  · have hbound := bcm_ideal_win_count_le (t := t) hnb dom K1 K3 K2 S
    rw [Nat.mul_sub_left_distrib]
    have h1 : 2 ^ n * (2 ^ b * (2 ^ n) ^ D) = 2 ^ b * 2 ^ n * (2 ^ n) ^ D := by
      rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ n) (2 ^ b)]
    have h2 : (2 ^ b * 2 ^ n - (q1 + q2) * 2 ^ n - 2 ^ b) * (2 ^ n) ^ D =
        2 ^ b * 2 ^ n * (2 ^ n) ^ D - ((q1 + q2) * 2 ^ n + 2 ^ b) * (2 ^ n) ^ D := by
      rw [Nat.sub_sub, Nat.mul_sub_right_distrib]
    rw [h1, h2]
    exact Nat.sub_le_sub_left hbound (2 ^ b * 2 ^ n * (2 ^ n) ^ D)

/--
  Theorem 5 (Extension to Randomized Simulators):
  Averaging over any finite randomness space `Fin W`, every randomized `(q1 + q2)`-query
  simulator `S : Fin W -> TwoCallSimulator D n b q1 q2` satisfies the exact same bound:
    2^n * sum_{w in Fin W} idealWinCount(S w) <= W * ((q1 + q2) * 2^n + 2^b) * (2^n)^D.
-/
theorem bcm_not_indifferentiable_randomized {D n b t q1 q2 W : Nat} (hnb : n ≤ b)
    (dom : MessageDomain b D)
    (K1 K3 : BitVec n) (K2 : BitVec b)
    (S : Fin W → TwoCallSimulator D n b q1 q2) :
    2 ^ n * sumFin W (fun w => idealWinCount (t := t) hnb dom K1 K3 K2 (S w)) ≤
      W * (((q1 + q2) * 2 ^ n + 2 ^ b) * (2 ^ n) ^ D) := by
  rw [← sumFin_mul_left]
  have hle := sumFin_le (fun w => bcm_ideal_win_count_le (t := t) hnb dom K1 K3 K2 (S w))
  simpa [sumFin_const] using hle

/--
  Explicit construction of a concrete `MessageDomain b (2^b + 2^b)` witnessing that
  the domain of 1-block and 3-block messages always embeds disjointly into a finite
  message space of size `2^(b+1)`.
-/
def canonicalDomain (b : Nat) : MessageDomain b (2 ^ b + 2 ^ b) where
  iota1 m := ⟨m.val, Nat.lt_of_lt_of_le m.isLt (Nat.le_add_right _ _)⟩
  iota3 m := ⟨2 ^ b + m.val, Nat.add_lt_add_left m.isLt _⟩
  inj1 _ _ h := Fin.ext (by have := congrArg Fin.val h; exact this)
  inj3 _ _ h := Fin.ext (Nat.add_left_cancel (by have := congrArg Fin.val h; exact this))
  disj m1 m2 h := by
    have hv := congrArg Fin.val h
    dsimp at hv
    have hm1 := m1.isLt
    omega

end BCMIndifferentiability

#print axioms BCMIndifferentiability.bcm_length_extension
#print axioms BCMIndifferentiability.bcm_length_extension_general
#print axioms BCMIndifferentiability.bcm_not_indifferentiable
#print axioms BCMIndifferentiability.bcm_not_indifferentiable_randomized
