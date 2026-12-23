/-
  Disproof of Part 1 of RTA Open Problem #9 (Middeldorp, April 1991):
  Left-Sequentiality Does Not Coincide with Strong Sequentiality
  for General Orthogonal Term Rewriting Systems.

  Counterexample 5-rule orthogonal left-hand side family L over any signature
  extending {F/2, G/2, A/0, B/0, C/0, D/0}:
    (1) G(A, A)         -> rG
    (2) F(G(x, B), A)   -> r2
    (3) F(G(B, x), C)   -> r3
    (4) F(B, G(x, B))   -> r4
    (5) F(D, G(B, x))   -> r5

  We prove in pure Lean 4 (Init-only, zero imports, standard axioms only):
  1. L is orthogonal (left-linear and non-overlapping).
  2. Every orthogonal TRS R left-equivalent to L (with arbitrary valid right-hand
     sides over any extended signature α) is confluent and sequential (hence L is
     left-sequential).
  3. L is NOT strongly sequential, witnessed by the redex-free Omega-term
     t0 = F(G(Omega, Omega), G(Omega, Omega)), which has no strong index under
     arbitrary rewriting.
-/

namespace RTAP9

/-- Terms over the signature {F/2, G/2, A/0, B/0, C/0, D/0} extended with
    arbitrary additional constructor symbols `other : α → List (Term α) → Term α`,
    countably many variables `var : Nat → Term α`, and the special constants
    `omega` (Ω) and `bullet` (•) used in sequentiality analysis. -/
inductive Term (α : Type) where
  | omega  : Term α
  | bullet : Term α
  | var    : Nat → Term α
  | A      : Term α
  | B      : Term α
  | C      : Term α
  | D      : Term α
  | F      : Term α → Term α → Term α
  | G      : Term α → Term α → Term α
  | other  : α → List (Term α) → Term α

/-- Reflexive-transitive closure of a binary relation. -/
inductive Star {β : Type} (rel : β → β → Prop) : β → β → Prop where
  | refl (x : β) : Star rel x x
  | step {x y z : β} : rel x y → Star rel y z → Star rel x z

theorem Star.single {β : Type} {rel : β → β → Prop} {x y : β} (h : rel x y) :
    Star rel x y :=
  Star.step h (Star.refl y)

theorem Star.trans {β : Type} {rel : β → β → Prop} {x y z : β}
    (h1 : Star rel x y) (h2 : Star rel y z) : Star rel x z := by
  induction h1 with
  | refl _ => exact h2
  | step hxy _ ih => exact Star.step hxy (ih h2)

/-- List-level one-element relation: relates two lists differing at exactly one index. -/
inductive ListOne {β : Type} (rel : β → β → Prop) : List β → List β → Prop where
  | head {x y : β} {xs : List β} : rel x y → ListOne rel (x :: xs) (y :: xs)
  | tail {x : β} {xs ys : List β} : ListOne rel xs ys → ListOne rel (x :: xs) (x :: ys)

/-- List-level pointwise relation. -/
inductive ListAll2 {β : Type} (rel : β → β → Prop) : List β → List β → Prop where
  | nil : ListAll2 rel [] []
  | cons {x y : β} {xs ys : List β} :
      rel x y → ListAll2 rel xs ys → ListAll2 rel (x :: xs) (y :: ys)

/-- List-level universal predicate. -/
inductive ListAll {β : Type} (P : β → Prop) : List β → Prop where
  | nil : ListAll P []
  | cons {x : β} {xs : List β} : P x → ListAll P xs → ListAll P (x :: xs)

/-- List-level existential predicate. -/
inductive ListAny {β : Type} (P : β → Prop) : List β → Prop where
  | head {x : β} {xs : List β} : P x → ListAny P (x :: xs)
  | tail {x : β} {xs : List β} : ListAny P xs → ListAny P (x :: xs)

/-- A term contains no `omega`. -/
inductive NoOmega {α : Type} : Term α → Prop where
  | bullet : NoOmega .bullet
  | var (n : Nat) : NoOmega (.var n)
  | A : NoOmega .A
  | B : NoOmega .B
  | C : NoOmega .C
  | D : NoOmega .D
  | F {t1 t2 : Term α} : NoOmega t1 → NoOmega t2 → NoOmega (.F t1 t2)
  | G {t1 t2 : Term α} : NoOmega t1 → NoOmega t2 → NoOmega (.G t1 t2)
  | other {c : α} {ts : List (Term α)} : ListAll NoOmega ts → NoOmega (.other c ts)

/-- A term contains no `bullet`. -/
inductive NoBullet {α : Type} : Term α → Prop where
  | omega : NoBullet .omega
  | var (n : Nat) : NoBullet (.var n)
  | A : NoBullet .A
  | B : NoBullet .B
  | C : NoBullet .C
  | D : NoBullet .D
  | F {t1 t2 : Term α} : NoBullet t1 → NoBullet t2 → NoBullet (.F t1 t2)
  | G {t1 t2 : Term α} : NoBullet t1 → NoBullet t2 → NoBullet (.G t1 t2)
  | other {c : α} {ts : List (Term α)} : ListAll NoBullet ts → NoBullet (.other c ts)

/-- A term contains at least one `omega`. -/
inductive HasOmega {α : Type} : Term α → Prop where
  | omega : HasOmega .omega
  | F_left {t1 t2 : Term α} : HasOmega t1 → HasOmega (.F t1 t2)
  | F_right {t1 t2 : Term α} : HasOmega t2 → HasOmega (.F t1 t2)
  | G_left {t1 t2 : Term α} : HasOmega t1 → HasOmega (.G t1 t2)
  | G_right {t1 t2 : Term α} : HasOmega t2 → HasOmega (.G t1 t2)
  | other {c : α} {ts : List (Term α)} : ListAny HasOmega ts → HasOmega (.other c ts)

/-- A term contains at least one `bullet`. -/
inductive HasBullet {α : Type} : Term α → Prop where
  | bullet : HasBullet .bullet
  | F_left {t1 t2 : Term α} : HasBullet t1 → HasBullet (.F t1 t2)
  | F_right {t1 t2 : Term α} : HasBullet t2 → HasBullet (.F t1 t2)
  | G_left {t1 t2 : Term α} : HasBullet t1 → HasBullet (.G t1 t2)
  | G_right {t1 t2 : Term α} : HasBullet t2 → HasBullet (.G t1 t2)
  | other {c : α} {ts : List (Term α)} : ListAny HasBullet ts → HasBullet (.other c ts)

/-- A term contains no variables (closed / ground). -/
inductive Closed {α : Type} : Term α → Prop where
  | omega : Closed .omega
  | bullet : Closed .bullet
  | A : Closed .A
  | B : Closed .B
  | C : Closed .C
  | D : Closed .D
  | F {t1 t2 : Term α} : Closed t1 → Closed t2 → Closed (.F t1 t2)
  | G {t1 t2 : Term α} : Closed t1 → Closed t2 → Closed (.G t1 t2)
  | other {c : α} {ts : List (Term α)} : ListAll Closed ts → Closed (.other c ts)

/-- Every variable occurring in the term is `var 0`. -/
inductive VarsSubZero {α : Type} : Term α → Prop where
  | omega : VarsSubZero .omega
  | bullet : VarsSubZero .bullet
  | var0 : VarsSubZero (.var 0)
  | A : VarsSubZero .A
  | B : VarsSubZero .B
  | C : VarsSubZero .C
  | D : VarsSubZero .D
  | F {t1 t2 : Term α} : VarsSubZero t1 → VarsSubZero t2 → VarsSubZero (.F t1 t2)
  | G {t1 t2 : Term α} : VarsSubZero t1 → VarsSubZero t2 → VarsSubZero (.G t1 t2)
  | other {c : α} {ts : List (Term α)} : ListAll VarsSubZero ts → VarsSubZero (.other c ts)

mutual
/-- Substitute `s` for `var 0` throughout `t`. -/
def subst0 {α : Type} (s : Term α) : Term α → Term α
  | .omega => .omega
  | .bullet => .bullet
  | .var 0 => s
  | .var (n + 1) => .var (n + 1)
  | .A => .A
  | .B => .B
  | .C => .C
  | .D => .D
  | .F t1 t2 => .F (subst0 s t1) (subst0 s t2)
  | .G t1 t2 => .G (subst0 s t1) (subst0 s t2)
  | .other c ts => .other c (subst0List s ts)

def subst0List {α : Type} (s : Term α) : List (Term α) → List (Term α)
  | [] => []
  | t :: ts => subst0 s t :: subst0List s ts
end

/-- Any orthogonal TRS left-equivalent to the 5-rule family L.
    Each right-hand side is an Ω-free, •-free term whose variables are contained
    in the variables of the corresponding left-hand side. -/
structure Rules (α : Type) where
  rG : Term α
  r2 : Term α
  r3 : Term α
  r4 : Term α
  r5 : Term α
  rG_valid : NoOmega rG ∧ NoBullet rG ∧ Closed rG
  r2_valid : NoOmega r2 ∧ NoBullet r2 ∧ VarsSubZero r2
  r3_valid : NoOmega r3 ∧ NoBullet r3 ∧ VarsSubZero r3
  r4_valid : NoOmega r4 ∧ NoBullet r4 ∧ VarsSubZero r4
  r5_valid : NoOmega r5 ∧ NoBullet r5 ∧ VarsSubZero r5

/-- Root redex predicate for the 5-rule left-hand side family L. -/
inductive IsRootRedex {α : Type} : Term α → Prop where
  | rG : IsRootRedex (.G .A .A)
  | r2 (x : Term α) : IsRootRedex (.F (.G x .B) .A)
  | r3 (x : Term α) : IsRootRedex (.F (.G .B x) .C)
  | r4 (x : Term α) : IsRootRedex (.F .B (.G x .B))
  | r5 (x : Term α) : IsRootRedex (.F .D (.G .B x))

/-- A term contains no L-redex anywhere (an Ω-normal form when it contains Ω). -/
inductive RedexFree {α : Type} : Term α → Prop where
  | omega : RedexFree .omega
  | bullet : RedexFree .bullet
  | var (n : Nat) : RedexFree (.var n)
  | A : RedexFree .A
  | B : RedexFree .B
  | C : RedexFree .C
  | D : RedexFree .D
  | F {t1 t2 : Term α} :
      ¬ IsRootRedex (.F t1 t2) → RedexFree t1 → RedexFree t2 → RedexFree (.F t1 t2)
  | G {t1 t2 : Term α} :
      ¬ IsRootRedex (.G t1 t2) → RedexFree t1 → RedexFree t2 → RedexFree (.G t1 t2)
  | other {c : α} {ts : List (Term α)} : ListAll RedexFree ts → RedexFree (.other c ts)

/-- One-step rewriting under a left-equivalent TRS `R : Rules α`. -/
inductive Step {α : Type} (R : Rules α) : Term α → Term α → Prop where
  | rG : Step R (.G .A .A) R.rG
  | r2 (x : Term α) : Step R (.F (.G x .B) .A) (subst0 x R.r2)
  | r3 (x : Term α) : Step R (.F (.G .B x) .C) (subst0 x R.r3)
  | r4 (x : Term α) : Step R (.F .B (.G x .B)) (subst0 x R.r4)
  | r5 (x : Term α) : Step R (.F .D (.G .B x)) (subst0 x R.r5)
  | F_left {t1 t1' t2 : Term α} : Step R t1 t1' → Step R (.F t1 t2) (.F t1' t2)
  | F_right {t1 t2 t2' : Term α} : Step R t2 t2' → Step R (.F t1 t2) (.F t1 t2')
  | G_left {t1 t1' t2 : Term α} : Step R t1 t1' → Step R (.G t1 t2) (.G t1' t2)
  | G_right {t1 t2 t2' : Term α} : Step R t2 t2' → Step R (.G t1 t2) (.G t1 t2')
  | other {c : α} {ts ts' : List (Term α)} :
      ListOne (Step R) ts ts' → Step R (.other c ts) (.other c ts')

/-- Parallel reduction under `R : Rules α` (for Tait-Martin-Löf / Rosen confluence). -/
inductive ParStep {α : Type} (R : Rules α) : Term α → Term α → Prop where
  | omega : ParStep R .omega .omega
  | bullet : ParStep R .bullet .bullet
  | var (n : Nat) : ParStep R (.var n) (.var n)
  | A : ParStep R .A .A
  | B : ParStep R .B .B
  | C : ParStep R .C .C
  | D : ParStep R .D .D
  | F {t1 t1' t2 t2' : Term α} :
      ParStep R t1 t1' → ParStep R t2 t2' → ParStep R (.F t1 t2) (.F t1' t2')
  | G {t1 t1' t2 t2' : Term α} :
      ParStep R t1 t1' → ParStep R t2 t2' → ParStep R (.G t1 t2) (.G t1' t2')
  | other {c : α} {ts ts' : List (Term α)} :
      ListAll2 (ParStep R) ts ts' → ParStep R (.other c ts) (.other c ts')
  | rG : ParStep R (.G .A .A) R.rG
  | r2 {x x' : Term α} : ParStep R x x' → ParStep R (.F (.G x .B) .A) (subst0 x' R.r2)
  | r3 {x x' : Term α} : ParStep R x x' → ParStep R (.F (.G .B x) .C) (subst0 x' R.r3)
  | r4 {x x' : Term α} : ParStep R x x' → ParStep R (.F .B (.G x .B)) (subst0 x' R.r4)
  | r5 {x x' : Term α} : ParStep R x x' → ParStep R (.F .D (.G .B x)) (subst0 x' R.r5)

-- Helper lemmas for ListAll2 and ParStep reflexivity
theorem listAll2_refl {β : Type} {rel : β → β → Prop}
    (hrefl : ∀ x, rel x x) : ∀ xs : List β, ListAll2 rel xs xs
  | [] => .nil
  | x :: xs => .cons (hrefl x) (listAll2_refl hrefl xs)

theorem parStep_refl {α : Type} (R : Rules α) : ∀ t : Term α, ParStep R t t
  | .omega => .omega
  | .bullet => .bullet
  | .var n => .var n
  | .A => .A
  | .B => .B
  | .C => .C
  | .D => .D
  | .F t1 t2 => .F (parStep_refl R t1) (parStep_refl R t2)
  | .G t1 t2 => .G (parStep_refl R t1) (parStep_refl R t2)
  | .other _ ts => .other (parStep_refl_list R ts)
where
  parStep_refl_list {α : Type} (R : Rules α) : ∀ ts : List (Term α), ListAll2 (ParStep R) ts ts
  | [] => .nil
  | t :: ts => .cons (parStep_refl R t) (parStep_refl_list R ts)

theorem listOne_to_listAll2 {β : Type} {rel1 rel2 : β → β → Prop}
    (hsub : ∀ a b, rel1 a b → rel2 a b) (hrefl : ∀ a, rel2 a a) :
    ∀ {xs ys : List β}, ListOne rel1 xs ys → ListAll2 rel2 xs ys
  | _, _, .head h => .cons (hsub _ _ h) (listAll2_refl hrefl _)
  | _, _, .tail h => .cons (hrefl _) (listOne_to_listAll2 hsub hrefl h)

theorem step_to_parStep {α : Type} {R : Rules α} {s t : Term α} (h : Step R s t) :
    ParStep R s t :=
  match h with
  | .rG => .rG
  | .r2 x => .r2 (parStep_refl R x)
  | .r3 x => .r3 (parStep_refl R x)
  | .r4 x => .r4 (parStep_refl R x)
  | .r5 x => .r5 (parStep_refl R x)
  | .F_left h1 => .F (step_to_parStep h1) (parStep_refl R _)
  | .F_right h2 => .F (parStep_refl R _) (step_to_parStep h2)
  | .G_left h1 => .G (step_to_parStep h1) (parStep_refl R _)
  | .G_right h2 => .G (parStep_refl R _) (step_to_parStep h2)
  | .other h => .other (step_to_parStep_list h)
where
  step_to_parStep_list {α : Type} {R : Rules α} :
      ∀ {xs ys : List (Term α)}, ListOne (Step R) xs ys → ListAll2 (ParStep R) xs ys
  | _, _, .head h => .cons (step_to_parStep h) (listAll2_refl (parStep_refl R) _)
  | _, _, .tail h => .cons (parStep_refl R _) (step_to_parStep_list h)

theorem star_F_left {α : Type} {R : Rules α} {t1 t1' t2 : Term α}
    (h : Star (Step R) t1 t1') : Star (Step R) (.F t1 t2) (.F t1' t2) := by
  induction h with
  | refl _ => exact .refl _
  | step hs _ ih => exact .step (.F_left hs) ih

theorem star_F_right {α : Type} {R : Rules α} {t1 t2 t2' : Term α}
    (h : Star (Step R) t2 t2') : Star (Step R) (.F t1 t2) (.F t1 t2') := by
  induction h with
  | refl _ => exact .refl _
  | step hs _ ih => exact .step (.F_right hs) ih

theorem star_G_left {α : Type} {R : Rules α} {t1 t1' t2 : Term α}
    (h : Star (Step R) t1 t1') : Star (Step R) (.G t1 t2) (.G t1' t2) := by
  induction h with
  | refl _ => exact .refl _
  | step hs _ ih => exact .step (.G_left hs) ih

theorem star_G_right {α : Type} {R : Rules α} {t1 t2 t2' : Term α}
    (h : Star (Step R) t2 t2') : Star (Step R) (.G t1 t2) (.G t1 t2') := by
  induction h with
  | refl _ => exact .refl _
  | step hs _ ih => exact .step (.G_right hs) ih

theorem star_other_list {α : Type} {R : Rules α} {c : α} {ts ts' : List (Term α)}
    (h : ListAll2 (Star (Step R)) ts ts') : Star (Step R) (.other c ts) (.other c ts') := by
  induction h with
  | nil => exact .refl _
  | cons hx hxs ih =>
    have h1 : ∀ {a b : Term α} {rest : List (Term α)},
        Star (Step R) a b → Star (Step R) (.other c (a :: rest)) (.other c (b :: rest)) := by
      intro a b rest hab
      induction hab with
      | refl _ => exact .refl _
      | step hs _ ih1 => exact .step (.other (.head hs)) ih1
    have h2 : ∀ {a : Term α} {xs ys : List (Term α)},
        Star (Step R) (.other c xs) (.other c ys) →
        Star (Step R) (.other c (a :: xs)) (.other c (a :: ys)) := by
      intro a xs ys hxy
      generalize heq1 : Term.other c xs = u at hxy
      generalize heq2 : Term.other c ys = v at hxy
      induction hxy generalizing xs ys with
      | refl _ =>
        subst heq1
        cases heq2
        exact .refl _
      | step hs _ ih2 =>
        subst heq1
        cases hs with
        | other hlo =>
          exact .step (.other (.tail hlo)) (ih2 rfl heq2)
    exact Star.trans (h1 hx) (h2 ih)

theorem star_subst0 {α : Type} {R : Rules α} {s1 s2 : Term α}
    (hs : Star (Step R) s1 s2) : ∀ t : Term α, Star (Step R) (subst0 s1 t) (subst0 s2 t)
  | .omega => .refl _
  | .bullet => .refl _
  | .var 0 => hs
  | .var (_ + 1) => .refl _
  | .A => .refl _
  | .B => .refl _
  | .C => .refl _
  | .D => .refl _
  | .F t1 t2 => Star.trans (star_F_left (star_subst0 hs t1)) (star_F_right (star_subst0 hs t2))
  | .G t1 t2 => Star.trans (star_G_left (star_subst0 hs t1)) (star_G_right (star_subst0 hs t2))
  | .other _ ts => star_other_list (star_subst0_list hs ts)
where
  star_subst0_list {α : Type} {R : Rules α} {s1 s2 : Term α} (hs : Star (Step R) s1 s2) :
      ∀ ts : List (Term α), ListAll2 (Star (Step R)) (subst0List s1 ts) (subst0List s2 ts)
  | [] => .nil
  | t :: ts => .cons (star_subst0 hs t) (star_subst0_list hs ts)

theorem parStep_to_star {α : Type} {R : Rules α} {s t : Term α} (h : ParStep R s t) :
    Star (Step R) s t := by
  match h with
  | .omega => exact .refl _
  | .bullet => exact .refl _
  | .var _ => exact .refl _
  | .A => exact .refl _
  | .B => exact .refl _
  | .C => exact .refl _
  | .D => exact .refl _
  | .F h1 h2 => exact Star.trans (star_F_left (parStep_to_star h1)) (star_F_right (parStep_to_star h2))
  | .G h1 h2 => exact Star.trans (star_G_left (parStep_to_star h1)) (star_G_right (parStep_to_star h2))
  | .other h => exact star_other_list (parStep_to_star_list h)
  | .rG => exact Star.single .rG
  | .r2 hx => exact Star.trans (Star.single (.r2 _)) (star_subst0 (parStep_to_star hx) R.r2)
  | .r3 hx => exact Star.trans (Star.single (.r3 _)) (star_subst0 (parStep_to_star hx) R.r3)
  | .r4 hx => exact Star.trans (Star.single (.r4 _)) (star_subst0 (parStep_to_star hx) R.r4)
  | .r5 hx => exact Star.trans (Star.single (.r5 _)) (star_subst0 (parStep_to_star hx) R.r5)
where
  parStep_to_star_list {α : Type} {R : Rules α} :
      ∀ {ts ts' : List (Term α)}, ListAll2 (ParStep R) ts ts' → ListAll2 (Star (Step R)) ts ts'
  | _, _, .nil => .nil
  | _, _, .cons hx hxs => .cons (parStep_to_star hx) (parStep_to_star_list hxs)

theorem parStep_subst0 {α : Type} {R : Rules α} {s1 s2 : Term α}
    (hs : ParStep R s1 s2) : ∀ t : Term α, ParStep R (subst0 s1 t) (subst0 s2 t)
  | .omega => .omega
  | .bullet => .bullet
  | .var 0 => hs
  | .var (n + 1) => .var (n + 1)
  | .A => .A
  | .B => .B
  | .C => .C
  | .D => .D
  | .F t1 t2 => .F (parStep_subst0 hs t1) (parStep_subst0 hs t2)
  | .G t1 t2 => .G (parStep_subst0 hs t1) (parStep_subst0 hs t2)
  | .other _ ts => .other (parStep_subst0_list hs ts)
where
  parStep_subst0_list {α : Type} {R : Rules α} {s1 s2 : Term α} (hs : ParStep R s1 s2) :
      ∀ ts : List (Term α), ListAll2 (ParStep R) (subst0List s1 ts) (subst0List s2 ts)
  | [] => .nil
  | t :: ts => .cons (parStep_subst0 hs t) (parStep_subst0_list hs ts)

/-- Diamond property of parallel reduction `ParStep R`. -/
theorem parStep_diamond {α : Type} {R : Rules α} :
    ∀ {s t1 t2 : Term α}, ParStep R s t1 → ParStep R s t2 →
      ∃ u, ParStep R t1 u ∧ ParStep R t2 u := by
  intro h1 h2
  match h1, h2 with
  | .omega, .omega => exact ⟨.omega, .omega, .omega⟩
  | .bullet, .bullet => exact ⟨.bullet, .bullet, .bullet⟩
  | .var n, .var _ => exact ⟨.var n, .var n, .var n⟩
  | .A, .A => exact ⟨.A, .A, .A⟩
  | .B, .B => exact ⟨.B, .B, .B⟩
  | .C, .C => exact ⟨.C, .C, .C⟩
  | .D, .D => exact ⟨.D, .D, .D⟩
  | .other hl1, .other hl2 =>
    obtain ⟨us, hu1, hu2⟩ := parStep_diamond_list hl1 hl2
    exact ⟨.other _ us, .other hu1, .other hu2⟩
  | .G ha1 hb1, .G ha2 hb2 =>
    obtain ⟨u1, hu1a, hu1b⟩ := parStep_diamond ha1 ha2
    obtain ⟨u2, hu2a, hu2b⟩ := parStep_diamond hb1 hb2
    exact ⟨.G u1 u2, .G hu1a hu2a, .G hu1b hu2b⟩
  | .G ha1 hb1, .rG =>
    cases ha1; cases hb1
    exact ⟨R.rG, .rG, parStep_refl R R.rG⟩
  | .rG, .G ha2 hb2 =>
    cases ha2; cases hb2
    exact ⟨R.rG, parStep_refl R R.rG, .rG⟩
  | .rG, .rG =>
    exact ⟨R.rG, parStep_refl R R.rG, parStep_refl R R.rG⟩
  | .F ha1 hb1, .F ha2 hb2 =>
    obtain ⟨u1, hu1a, hu1b⟩ := parStep_diamond ha1 ha2
    obtain ⟨u2, hu2a, hu2b⟩ := parStep_diamond hb1 hb2
    exact ⟨.F u1 u2, .F hu1a hu2a, .F hu1b hu2b⟩
  | .F ha1 hb1, .r2 hx2 =>
    cases hb1
    cases ha1 with
    | G hx1 hB =>
      cases hB
      obtain ⟨u, hu1, hu2⟩ := parStep_diamond hx1 hx2
      exact ⟨subst0 u R.r2, .r2 hu1, parStep_subst0 hu2 R.r2⟩
  | .r2 hx1, .F ha2 hb2 =>
    cases hb2
    cases ha2 with
    | G hx2 hB =>
      cases hB
      obtain ⟨u, hu1, hu2⟩ := parStep_diamond hx1 hx2
      exact ⟨subst0 u R.r2, parStep_subst0 hu1 R.r2, .r2 hu2⟩
  | .r2 hx1, .r2 hx2 =>
    obtain ⟨u, hu1, hu2⟩ := parStep_diamond hx1 hx2
    exact ⟨subst0 u R.r2, parStep_subst0 hu1 R.r2, parStep_subst0 hu2 R.r2⟩
  | .F ha1 hb1, .r3 hx2 =>
    cases hb1
    cases ha1 with
    | G hB hx1 =>
      cases hB
      obtain ⟨u, hu1, hu2⟩ := parStep_diamond hx1 hx2
      exact ⟨subst0 u R.r3, .r3 hu1, parStep_subst0 hu2 R.r3⟩
  | .r3 hx1, .F ha2 hb2 =>
    cases hb2
    cases ha2 with
    | G hB hx2 =>
      cases hB
      obtain ⟨u, hu1, hu2⟩ := parStep_diamond hx1 hx2
      exact ⟨subst0 u R.r3, parStep_subst0 hu1 R.r3, .r3 hu2⟩
  | .r3 hx1, .r3 hx2 =>
    obtain ⟨u, hu1, hu2⟩ := parStep_diamond hx1 hx2
    exact ⟨subst0 u R.r3, parStep_subst0 hu1 R.r3, parStep_subst0 hu2 R.r3⟩
  | .F ha1 hb1, .r4 hx2 =>
    cases ha1
    cases hb1 with
    | G hx1 hB =>
      cases hB
      obtain ⟨u, hu1, hu2⟩ := parStep_diamond hx1 hx2
      exact ⟨subst0 u R.r4, .r4 hu1, parStep_subst0 hu2 R.r4⟩
  | .r4 hx1, .F ha2 hb2 =>
    cases ha2
    cases hb2 with
    | G hx2 hB =>
      cases hB
      obtain ⟨u, hu1, hu2⟩ := parStep_diamond hx1 hx2
      exact ⟨subst0 u R.r4, parStep_subst0 hu1 R.r4, .r4 hu2⟩
  | .r4 hx1, .r4 hx2 =>
    obtain ⟨u, hu1, hu2⟩ := parStep_diamond hx1 hx2
    exact ⟨subst0 u R.r4, parStep_subst0 hu1 R.r4, parStep_subst0 hu2 R.r4⟩
  | .F ha1 hb1, .r5 hx2 =>
    cases ha1
    cases hb1 with
    | G hB hx1 =>
      cases hB
      obtain ⟨u, hu1, hu2⟩ := parStep_diamond hx1 hx2
      exact ⟨subst0 u R.r5, .r5 hu1, parStep_subst0 hu2 R.r5⟩
  | .r5 hx1, .F ha2 hb2 =>
    cases ha2
    cases hb2 with
    | G hB hx2 =>
      cases hB
      obtain ⟨u, hu1, hu2⟩ := parStep_diamond hx1 hx2
      exact ⟨subst0 u R.r5, parStep_subst0 hu1 R.r5, .r5 hu2⟩
  | .r5 hx1, .r5 hx2 =>
    obtain ⟨u, hu1, hu2⟩ := parStep_diamond hx1 hx2
    exact ⟨subst0 u R.r5, parStep_subst0 hu1 R.r5, parStep_subst0 hu2 R.r5⟩
where
  parStep_diamond_list {α : Type} {R : Rules α} :
      ∀ {xs ys1 ys2 : List (Term α)},
        ListAll2 (ParStep R) xs ys1 → ListAll2 (ParStep R) xs ys2 →
        ∃ us, ListAll2 (ParStep R) ys1 us ∧ ListAll2 (ParStep R) ys2 us
  | _, _, _, .nil, .nil => ⟨[], .nil, .nil⟩
  | _, _, _, .cons h1 hl1, .cons h2 hl2 =>
    let ⟨u, hu1, hu2⟩ := parStep_diamond h1 h2
    let ⟨us, hus1, hus2⟩ := parStep_diamond_list hl1 hl2
    ⟨u :: us, .cons hu1 hus1, .cons hu2 hus2⟩

theorem parStep_strip {α : Type} {R : Rules α} {s t1 t2 : Term α}
    (h1 : ParStep R s t1) (h2 : Star (ParStep R) s t2) :
    ∃ u, Star (ParStep R) t1 u ∧ ParStep R t2 u := by
  induction h2 generalizing t1 with
  | refl _ => exact ⟨t1, .refl t1, h1⟩
  | step hxy _ ih =>
    obtain ⟨w, hw1, hw2⟩ := parStep_diamond h1 hxy
    obtain ⟨u, hu1, hu2⟩ := ih hw2
    exact ⟨u, .step hw1 hu1, hu2⟩

theorem star_parStep_confluent {α : Type} {R : Rules α} {s t1 t2 : Term α}
    (h1 : Star (ParStep R) s t1) (h2 : Star (ParStep R) s t2) :
    ∃ u, Star (ParStep R) t1 u ∧ Star (ParStep R) t2 u := by
  induction h1 generalizing t2 with
  | refl _ => exact ⟨t2, h2, .refl t2⟩
  | step hxy _ ih =>
    obtain ⟨w, hw1, hw2⟩ := parStep_strip hxy h2
    obtain ⟨u, hu1, hu2⟩ := ih hw1
    exact ⟨u, hu1, .step hw2 hu2⟩

theorem star_step_to_star_parStep {α : Type} {R : Rules α} {s t : Term α}
    (h : Star (Step R) s t) : Star (ParStep R) s t := by
  induction h with
  | refl _ => exact .refl _
  | step hs _ ih => exact .step (step_to_parStep hs) ih

theorem star_parStep_to_star_step {α : Type} {R : Rules α} {s t : Term α}
    (h : Star (ParStep R) s t) : Star (Step R) s t := by
  induction h with
  | refl _ => exact .refl _
  | step hp _ ih => exact Star.trans (parStep_to_star hp) ih

/-- Confluence of every orthogonal TRS `R : Rules α`. -/
theorem confluent_R {α : Type} (R : Rules α) {s t1 t2 : Term α}
    (h1 : Star (Step R) s t1) (h2 : Star (Step R) s t2) :
    ∃ u, Star (Step R) t1 u ∧ Star (Step R) t2 u := by
  obtain ⟨u, hu1, hu2⟩ := star_parStep_confluent
    (star_step_to_star_parStep h1) (star_step_to_star_parStep h2)
  exact ⟨u, star_parStep_to_star_step hu1, star_parStep_to_star_step hu2⟩

-- Normal form stability for constants A, B, C, D
theorem star_A_eq {α : Type} {R : Rules α} {t : Term α} (h : Star (Step R) .A t) : t = .A := by
  cases h with
  | refl => rfl
  | step hs _ => cases hs

theorem star_B_eq {α : Type} {R : Rules α} {t : Term α} (h : Star (Step R) .B t) : t = .B := by
  cases h with
  | refl => rfl
  | step hs _ => cases hs

theorem star_C_eq {α : Type} {R : Rules α} {t : Term α} (h : Star (Step R) .C t) : t = .C := by
  cases h with
  | refl => rfl
  | step hs _ => cases hs

theorem star_D_eq {α : Type} {R : Rules α} {t : Term α} (h : Star (Step R) .D t) : t = .D := by
  cases h with
  | refl => rfl
  | step hs _ => cases hs

/-- Corollary of confluence: G(A, A) cannot reduce to two distinct constants among {A, B, C, D}. -/
theorem G_AA_not_both_A_B {α : Type} (R : Rules α)
    (hA : Star (Step R) (.G .A .A) .A) (hB : Star (Step R) (.G .A .A) .B) : False := by
  obtain ⟨u, hu1, hu2⟩ := confluent_R R hA hB
  rw [star_A_eq hu1] at hu2
  cases star_B_eq hu2

theorem G_AA_not_both_A_C {α : Type} (R : Rules α)
    (hA : Star (Step R) (.G .A .A) .A) (hC : Star (Step R) (.G .A .A) .C) : False := by
  obtain ⟨u, hu1, hu2⟩ := confluent_R R hA hC
  rw [star_A_eq hu1] at hu2
  cases star_C_eq hu2

theorem G_AA_not_both_A_D {α : Type} (R : Rules α)
    (hA : Star (Step R) (.G .A .A) .A) (hD : Star (Step R) (.G .A .A) .D) : False := by
  obtain ⟨u, hu1, hu2⟩ := confluent_R R hA hD
  rw [star_A_eq hu1] at hu2
  cases star_D_eq hu2

theorem G_AA_not_both_B_C {α : Type} (R : Rules α)
    (hB : Star (Step R) (.G .A .A) .B) (hC : Star (Step R) (.G .A .A) .C) : False := by
  obtain ⟨u, hu1, hu2⟩ := confluent_R R hB hC
  rw [star_B_eq hu1] at hu2
  cases star_C_eq hu2

theorem G_AA_not_both_B_D {α : Type} (R : Rules α)
    (hB : Star (Step R) (.G .A .A) .B) (hD : Star (Step R) (.G .A .A) .D) : False := by
  obtain ⟨u, hu1, hu2⟩ := confluent_R R hB hD
  rw [star_B_eq hu1] at hu2
  cases star_D_eq hu2

theorem G_AA_not_both_C_D {α : Type} (R : Rules α)
    (hC : Star (Step R) (.G .A .A) .C) (hD : Star (Step R) (.G .A .A) .D) : False := by
  obtain ⟨u, hu1, hu2⟩ := confluent_R R hC hD
  rw [star_C_eq hu1] at hu2
  cases star_D_eq hu2

/-! ## Part 5: Positions, Prefix Order, `RelOB`, and the `Guard` Invariant -/

/-- A position in a term is a list of child indices. -/
abbrev Pos := List Nat

/-- `IsOmegaAt t p` holds when position `p` exists in `t` and the subterm at `p` is `omega`. -/
inductive IsOmegaAt {α : Type} : Term α → Pos → Prop where
  | here : IsOmegaAt .omega []
  | F_left {t1 t2 : Term α} {p : Pos} : IsOmegaAt t1 p → IsOmegaAt (.F t1 t2) (0 :: p)
  | F_right {t1 t2 : Term α} {p : Pos} : IsOmegaAt t2 p → IsOmegaAt (.F t1 t2) (1 :: p)
  | G_left {t1 t2 : Term α} {p : Pos} : IsOmegaAt t1 p → IsOmegaAt (.G t1 t2) (0 :: p)
  | G_right {t1 t2 : Term α} {p : Pos} : IsOmegaAt t2 p → IsOmegaAt (.G t1 t2) (1 :: p)
  | other {c : α} {ts : List (Term α)} {i : Nat} {t : Term α} {p : Pos} :
      ts[i]? = some t → IsOmegaAt t p → IsOmegaAt (.other c ts) (i :: p)

mutual
/-- Replace the subterm at position `p` by `u` (if `p` is valid). -/
def replaceAt {α : Type} (u : Term α) : Term α → Pos → Term α
  | _, [] => u
  | .F t1 t2, 0 :: p => .F (replaceAt u t1 p) t2
  | .F t1 t2, 1 :: p => .F t1 (replaceAt u t2 p)
  | .G t1 t2, 0 :: p => .G (replaceAt u t1 p) t2
  | .G t1 t2, 1 :: p => .G t1 (replaceAt u t2 p)
  | .other c ts, i :: p => .other c (replaceAtList u ts i p)
  | t, _ => t

def replaceAtList {α : Type} (u : Term α) : List (Term α) → Nat → Pos → List (Term α)
  | [], _, _ => []
  | t :: ts, 0, p => replaceAt u t p :: ts
  | t :: ts, i + 1, p => t :: replaceAtList u ts i p
end

/-- Prefix ordering on Ω-terms (Huet-Lévy / Klop-Middeldorp): `omega ≤ t` for all `t`. -/
inductive PrefixLe {α : Type} : Term α → Term α → Prop where
  | omega (t : Term α) : PrefixLe .omega t
  | bullet : PrefixLe .bullet .bullet
  | var (n : Nat) : PrefixLe (.var n) (.var n)
  | A : PrefixLe .A .A
  | B : PrefixLe .B .B
  | C : PrefixLe .C .C
  | D : PrefixLe .D .D
  | F {t1 s1 t2 s2 : Term α} :
      PrefixLe t1 s1 → PrefixLe t2 s2 → PrefixLe (.F t1 t2) (.F s1 s2)
  | G {t1 s1 t2 s2 : Term α} :
      PrefixLe t1 s1 → PrefixLe t2 s2 → PrefixLe (.G t1 t2) (.G s1 s2)
  | other {c : α} {ts ss : List (Term α)} :
      ListAll2 PrefixLe ts ss → PrefixLe (.other c ts) (.other c ss)

theorem prefixLe_refl {α : Type} : ∀ t : Term α, PrefixLe t t
  | .omega => .omega _
  | .bullet => .bullet
  | .var n => .var n
  | .A => .A
  | .B => .B
  | .C => .C
  | .D => .D
  | .F t1 t2 => .F (prefixLe_refl t1) (prefixLe_refl t2)
  | .G t1 t2 => .G (prefixLe_refl t1) (prefixLe_refl t2)
  | .other _ ts => .other (prefixLe_refl_list ts)
where
  prefixLe_refl_list {α : Type} : ∀ ts : List (Term α), ListAll2 PrefixLe ts ts
  | [] => .nil
  | t :: ts => .cons (prefixLe_refl t) (prefixLe_refl_list ts)

theorem prefixLe_noOmega_eq {α : Type} {t s : Term α}
    (hno : NoOmega t) (hle : PrefixLe t s) : s = t := by
  match hno, hle with
  | .bullet, .bullet => rfl
  | .var _, .var _ => rfl
  | .A, .A => rfl
  | .B, .B => rfl
  | .C, .C => rfl
  | .D, .D => rfl
  | .F h1 h2, .F hl1 hl2 =>
    rw [prefixLe_noOmega_eq h1 hl1, prefixLe_noOmega_eq h2 hl2]
  | .G h1 h2, .G hl1 hl2 =>
    rw [prefixLe_noOmega_eq h1 hl1, prefixLe_noOmega_eq h2 hl2]
  | .other hl, .other hle_l =>
    rw [prefixLe_noOmega_eq_list hl hle_l]
where
  prefixLe_noOmega_eq_list {α : Type} :
      ∀ {ts ss : List (Term α)}, ListAll NoOmega ts → ListAll2 PrefixLe ts ss → ss = ts
  | _, _, .nil, .nil => rfl
  | _, _, .cons hx hxs, .cons hl hls => by
    rw [prefixLe_noOmega_eq hx hl, prefixLe_noOmega_eq_list hxs hls]

/-- `RelOB t s` holds when `s` is obtained from `t` by replacing zero or more
    occurrences of `omega` with `bullet`. -/
inductive RelOB {α : Type} : Term α → Term α → Prop where
  | omega_keep : RelOB .omega .omega
  | omega_bullet : RelOB .omega .bullet
  | bullet : RelOB .bullet .bullet
  | var (n : Nat) : RelOB (.var n) (.var n)
  | A : RelOB .A .A
  | B : RelOB .B .B
  | C : RelOB .C .C
  | D : RelOB .D .D
  | F {t1 s1 t2 s2 : Term α} :
      RelOB t1 s1 → RelOB t2 s2 → RelOB (.F t1 t2) (.F s1 s2)
  | G {t1 s1 t2 s2 : Term α} :
      RelOB t1 s1 → RelOB t2 s2 → RelOB (.G t1 t2) (.G s1 s2)
  | other {c : α} {ts ss : List (Term α)} :
      ListAll2 RelOB ts ss → RelOB (.other c ts) (.other c ss)

theorem relOB_refl {α : Type} : ∀ t : Term α, RelOB t t
  | .omega => .omega_keep
  | .bullet => .bullet
  | .var n => .var n
  | .A => .A
  | .B => .B
  | .C => .C
  | .D => .D
  | .F t1 t2 => .F (relOB_refl t1) (relOB_refl t2)
  | .G t1 t2 => .G (relOB_refl t1) (relOB_refl t2)
  | .other _ ts => .other (relOB_refl_list ts)
where
  relOB_refl_list {α : Type} : ∀ ts : List (Term α), ListAll2 RelOB ts ts
  | [] => .nil
  | t :: ts => .cons (relOB_refl t) (relOB_refl_list ts)

theorem relOB_noOmega_eq {α : Type} {t s : Term α}
    (hno : NoOmega t) (hrel : RelOB t s) : s = t := by
  match hno, hrel with
  | .bullet, .bullet => rfl
  | .var _, .var _ => rfl
  | .A, .A => rfl
  | .B, .B => rfl
  | .C, .C => rfl
  | .D, .D => rfl
  | .F h1 h2, .F hr1 hr2 =>
    rw [relOB_noOmega_eq h1 hr1, relOB_noOmega_eq h2 hr2]
  | .G h1 h2, .G hr1 hr2 =>
    rw [relOB_noOmega_eq h1 hr1, relOB_noOmega_eq h2 hr2]
  | .other hl, .other hrl =>
    rw [relOB_noOmega_eq_list hl hrl]
where
  relOB_noOmega_eq_list {α : Type} :
      ∀ {ts ss : List (Term α)}, ListAll NoOmega ts → ListAll2 RelOB ts ss → ss = ts
  | _, _, .nil, .nil => rfl
  | _, _, .cons hx hxs, .cons hr hrs => by
    rw [relOB_noOmega_eq hx hr, relOB_noOmega_eq_list hxs hrs]

theorem relOB_subst0 {α : Type} {x y : Term α} (hxy : RelOB x y) :
    ∀ t : Term α, RelOB (subst0 x t) (subst0 y t)
  | .omega => .omega_keep
  | .bullet => .bullet
  | .var 0 => hxy
  | .var (n + 1) => .var (n + 1)
  | .A => .A
  | .B => .B
  | .C => .C
  | .D => .D
  | .F t1 t2 => .F (relOB_subst0 hxy t1) (relOB_subst0 hxy t2)
  | .G t1 t2 => .G (relOB_subst0 hxy t1) (relOB_subst0 hxy t2)
  | .other _ ts => .other (relOB_subst0_list hxy ts)
where
  relOB_subst0_list {α : Type} {x y : Term α} (hxy : RelOB x y) :
      ∀ ts : List (Term α), ListAll2 RelOB (subst0List x ts) (subst0List y ts)
  | [] => .nil
  | t :: ts => .cons (relOB_subst0 hxy t) (relOB_subst0_list hxy ts)

theorem relOB_step {α : Type} {R : Rules α} :
    ∀ {t t' s : Term α}, Step R t t' → RelOB t s → ∃ s', Step R s s' ∧ RelOB t' s' := by
  intro hstep hrel
  match hstep, hrel with
  | .rG, .G hA1 hA2 =>
    cases hA1; cases hA2
    exact ⟨R.rG, .rG, relOB_refl R.rG⟩
  | .r2 x, .F (.G hxy hB) hA =>
    cases hB; cases hA
    exact ⟨subst0 _ R.r2, .r2 _, relOB_subst0 hxy R.r2⟩
  | .r3 x, .F (.G hB hxy) hC =>
    cases hB; cases hC
    exact ⟨subst0 _ R.r3, .r3 _, relOB_subst0 hxy R.r3⟩
  | .r4 x, .F hB (.G hxy hB2) =>
    cases hB; cases hB2
    exact ⟨subst0 _ R.r4, .r4 _, relOB_subst0 hxy R.r4⟩
  | .r5 x, .F hD (.G hB hxy) =>
    cases hD; cases hB
    exact ⟨subst0 _ R.r5, .r5 _, relOB_subst0 hxy R.r5⟩
  | .F_left h1, .F hr1 hr2 =>
    obtain ⟨s1', hs1', hr1'⟩ := relOB_step h1 hr1
    exact ⟨.F s1' _, .F_left hs1', .F hr1' hr2⟩
  | .F_right h2, .F hr1 hr2 =>
    obtain ⟨s2', hs2', hr2'⟩ := relOB_step h2 hr2
    exact ⟨.F _ s2', .F_right hs2', .F hr1 hr2'⟩
  | .G_left h1, .G hr1 hr2 =>
    obtain ⟨s1', hs1', hr1'⟩ := relOB_step h1 hr1
    exact ⟨.G s1' _, .G_left hs1', .G hr1' hr2⟩
  | .G_right h2, .G hr1 hr2 =>
    obtain ⟨s2', hs2', hr2'⟩ := relOB_step h2 hr2
    exact ⟨.G _ s2', .G_right hs2', .G hr1 hr2'⟩
  | .other hlo, .other hrl =>
    obtain ⟨ss', hss', hrl'⟩ := relOB_step_list hlo hrl
    exact ⟨.other _ ss', .other hss', .other hrl'⟩
where
  relOB_step_list {α : Type} {R : Rules α} :
      ∀ {ts ts' ss : List (Term α)},
        ListOne (Step R) ts ts' → ListAll2 RelOB ts ss →
        ∃ ss', ListOne (Step R) ss ss' ∧ ListAll2 RelOB ts' ss'
  | _, _, _, .head h, .cons hr hrl =>
    let ⟨s', hs', hr'⟩ := relOB_step h hr
    ⟨s' :: _, .head hs', .cons hr' hrl⟩
  | _, _, _, .tail hlo, .cons hr hrl =>
    let ⟨ss', hss', hrl'⟩ := relOB_step_list hlo hrl
    ⟨_ :: ss', .tail hss', .cons hr hrl'⟩

theorem relOB_star {α : Type} {R : Rules α} {t n s : Term α}
    (hstar : Star (Step R) t n) (hrel : RelOB t s) :
    ∃ n', Star (Step R) s n' ∧ RelOB n n' := by
  induction hstar generalizing s with
  | refl _ => exact ⟨s, .refl s, hrel⟩
  | step hst _ ih =>
    obtain ⟨s1, hs1, hr1⟩ := relOB_step hst hrel
    obtain ⟨n', hn', hrn⟩ := ih hr1
    exact ⟨n', .step hs1 hn', hrn⟩

theorem relOB_replaceAt_bullet {α : Type} :
    ∀ {t : Term α} {p : Pos}, IsOmegaAt t p → RelOB t (replaceAt .bullet t p)
  | _, _, .here => .omega_bullet
  | _, _, .F_left h => .F (relOB_replaceAt_bullet h) (relOB_refl _)
  | _, _, .F_right h => .F (relOB_refl _) (relOB_replaceAt_bullet h)
  | _, _, .G_left h => .G (relOB_replaceAt_bullet h) (relOB_refl _)
  | _, _, .G_right h => .G (relOB_refl _) (relOB_replaceAt_bullet h)
  | _, _, .other hget h => by
    simp only [replaceAt]
    exact .other (relOB_replaceAt_bullet_list hget h)
where
  relOB_replaceAt_bullet_list {α : Type} :
      ∀ {ts : List (Term α)} {i : Nat} {t : Term α} {p : Pos},
        ts[i]? = some t → IsOmegaAt t p → ListAll2 RelOB ts (replaceAtList .bullet ts i p)
  | [], _, _, _, hget, _ => by cases hget
  | x :: xs, 0, t, p, hget, h => by
    simp at hget
    subst hget
    exact .cons (relOB_replaceAt_bullet h) (listAll2_refl relOB_refl xs)
  | x :: xs, i + 1, t, p, hget, h => by
    simp at hget
    exact .cons (relOB_refl x) (relOB_replaceAt_bullet_list hget h)

theorem prefixLe_replaceAt_bullet {α : Type} :
    ∀ {t t' : Term α} {p : Pos},
      PrefixLe t t' → IsOmegaAt t p → IsOmegaAt t' p →
      PrefixLe (replaceAt .bullet t p) (replaceAt .bullet t' p)
  | _, _, _, _, .here, .here => .bullet
  | _, _, _, .F hl1 hl2, .F_left h1, .F_left h2 =>
    .F (prefixLe_replaceAt_bullet hl1 h1 h2) hl2
  | _, _, _, .F hl1 hl2, .F_right h1, .F_right h2 =>
    .F hl1 (prefixLe_replaceAt_bullet hl2 h1 h2)
  | _, _, _, .G hl1 hl2, .G_left h1, .G_left h2 =>
    .G (prefixLe_replaceAt_bullet hl1 h1 h2) hl2
  | _, _, _, .G hl1 hl2, .G_right h1, .G_right h2 =>
    .G hl1 (prefixLe_replaceAt_bullet hl2 h1 h2)
  | _, _, _, .other hll, .other hg1 h1, .other hg2 h2 => by
    simp only [replaceAt]
    exact .other (prefixLe_replaceAt_bullet_list hll hg1 hg2 h1 h2)
where
  prefixLe_replaceAt_bullet_list {α : Type} :
      ∀ {ts ss : List (Term α)} {i : Nat} {t s : Term α} {p : Pos},
        ListAll2 PrefixLe ts ss → ts[i]? = some t → ss[i]? = some s →
        IsOmegaAt t p → IsOmegaAt s p →
        ListAll2 PrefixLe (replaceAtList .bullet ts i p) (replaceAtList .bullet ss i p)
  | _, _, _, _, _, _, .nil, hg1, _, _, _ => by cases hg1
  | _, _, 0, _, _, _, .cons hl hll, hg1, hg2, h1, h2 => by
    simp at hg1 hg2
    subst hg1; subst hg2
    exact .cons (prefixLe_replaceAt_bullet hl h1 h2) hll
  | _, _, i + 1, _, _, _, .cons hl hll, hg1, hg2, h1, h2 => by
    simp at hg1 hg2
    exact .cons hl (prefixLe_replaceAt_bullet_list hll hg1 hg2 h1 h2)

theorem noBullet_not_hasBullet {α : Type} :
    ∀ {t : Term α}, NoBullet t → HasBullet t → False
  | _, .F h1 _, .F_left hb => noBullet_not_hasBullet h1 hb
  | _, .F _ h2, .F_right hb => noBullet_not_hasBullet h2 hb
  | _, .G h1 _, .G_left hb => noBullet_not_hasBullet h1 hb
  | _, .G _ h2, .G_right hb => noBullet_not_hasBullet h2 hb
  | _, .other hl, .other hbl => noBullet_not_hasBullet_list hl hbl
where
  noBullet_not_hasBullet_list {α : Type} :
      ∀ {ts : List (Term α)}, ListAll NoBullet ts → ListAny HasBullet ts → False
  | _, .cons h _, .head hb => noBullet_not_hasBullet h hb
  | _, .cons _ hl, .tail hbl => noBullet_not_hasBullet_list hl hbl

/-- Semantic guard invariant `Guard R u`: ensures `bullet` is present in `u` and
    is preserved under all `Step R` reductions, and that `u` never reduces at its root. -/
inductive Guard {α : Type} (R : Rules α) : Term α → Prop where
  | bullet : Guard R .bullet
  | other {c : α} {ts : List (Term α)} :
      ListAny (Guard R) ts → Guard R (.other c ts)
  | G_left {u1 u2 : Term α} : Guard R u1 → Guard R (.G u1 u2)
  | G_right {u1 u2 : Term α} : Guard R u2 → Guard R (.G u1 u2)
  | F_left {u1 u2 : Term α} :
      Guard R u1 →
      ((∀ w, ¬ Star (Step R) u1 (.G w .B)) ∨ ¬ Star (Step R) u2 .A) →
      ((∀ w, ¬ Star (Step R) u1 (.G .B w)) ∨ ¬ Star (Step R) u2 .C) →
      Guard R (.F u1 u2)
  | F_right {u1 u2 : Term α} :
      Guard R u2 →
      (¬ Star (Step R) u1 .B ∨ (∀ w, ¬ Star (Step R) u2 (.G w .B))) →
      (¬ Star (Step R) u1 .D ∨ (∀ w, ¬ Star (Step R) u2 (.G .B w))) →
      Guard R (.F u1 u2)

theorem guard_hasBullet {α : Type} {R : Rules α} :
    ∀ {u : Term α}, Guard R u → HasBullet u
  | _, .bullet => .bullet
  | _, .other h => .other (guard_hasBullet_list h)
  | _, .G_left h => .G_left (guard_hasBullet h)
  | _, .G_right h => .G_right (guard_hasBullet h)
  | _, .F_left h _ _ => .F_left (guard_hasBullet h)
  | _, .F_right h _ _ => .F_right (guard_hasBullet h)
where
  guard_hasBullet_list {α : Type} {R : Rules α} :
      ∀ {ts : List (Term α)}, ListAny (Guard R) ts → ListAny HasBullet ts
  | _, .head h => .head (guard_hasBullet h)
  | _, .tail h => .tail (guard_hasBullet_list h)

theorem guard_not_A {α : Type} {R : Rules α} {u : Term α} (h : Guard R u) : u ≠ .A := by
  intro heq; subst heq; exact noBullet_not_hasBullet .A (guard_hasBullet h)

theorem guard_not_B {α : Type} {R : Rules α} {u : Term α} (h : Guard R u) : u ≠ .B := by
  intro heq; subst heq; exact noBullet_not_hasBullet .B (guard_hasBullet h)

theorem guard_not_D {α : Type} {R : Rules α} {u : Term α} (h : Guard R u) : u ≠ .D := by
  intro heq; subst heq; exact noBullet_not_hasBullet .D (guard_hasBullet h)

/-- `Guard R` is preserved under one-step reduction `Step R`. -/
theorem guard_step {α : Type} {R : Rules α} :
    ∀ {u v : Term α}, Guard R u → Step R u v → Guard R v := by
  intro hg hst
  cases hg with
  | bullet => cases hst
  | other h =>
    cases hst with
    | other hlo => exact .other (guard_step_list h hlo)
  | G_left h1 =>
    cases hst with
    | rG => exact False.elim (guard_not_A h1 rfl)
    | G_left hs => exact .G_left (guard_step h1 hs)
    | G_right _ => exact .G_left h1
  | G_right h2 =>
    cases hst with
    | rG => exact False.elim (guard_not_A h2 rfl)
    | G_left _ => exact .G_right h2
    | G_right hs => exact .G_right (guard_step h2 hs)
  | F_left h1 h2 h3 =>
    cases hst with
    | r2 x =>
      cases h2 with
      | inl h => exact False.elim (h x (.refl _))
      | inr h => exact False.elim (h (.refl _))
    | r3 x =>
      cases h3 with
      | inl h => exact False.elim (h x (.refl _))
      | inr h => exact False.elim (h (.refl _))
    | r4 _ => exact False.elim (guard_not_B h1 rfl)
    | r5 _ => exact False.elim (guard_not_D h1 rfl)
    | F_left hs =>
      refine .F_left (guard_step h1 hs) ?_ ?_
      · cases h2 with
        | inl h => exact Or.inl (fun w hst' => h w (.step hs hst'))
        | inr h => exact Or.inr h
      · cases h3 with
        | inl h => exact Or.inl (fun w hst' => h w (.step hs hst'))
        | inr h => exact Or.inr h
    | F_right hs =>
      refine .F_left h1 ?_ ?_
      · cases h2 with
        | inl h => exact Or.inl h
        | inr h => exact Or.inr (fun hst' => h (.step hs hst'))
      · cases h3 with
        | inl h => exact Or.inl h
        | inr h => exact Or.inr (fun hst' => h (.step hs hst'))
  | F_right h2 h4 h5 =>
    cases hst with
    | r2 _ => exact False.elim (guard_not_A h2 rfl)
    | r3 _ => exact False.elim (noBullet_not_hasBullet .C (guard_hasBullet h2))
    | r4 x =>
      cases h4 with
      | inl h => exact False.elim (h (.refl _))
      | inr h => exact False.elim (h x (.refl _))
    | r5 x =>
      cases h5 with
      | inl h => exact False.elim (h (.refl _))
      | inr h => exact False.elim (h x (.refl _))
    | F_left hs =>
      refine .F_right h2 ?_ ?_
      · cases h4 with
        | inl h => exact Or.inl (fun hst' => h (.step hs hst'))
        | inr h => exact Or.inr h
      · cases h5 with
        | inl h => exact Or.inl (fun hst' => h (.step hs hst'))
        | inr h => exact Or.inr h
    | F_right hs =>
      refine .F_right (guard_step h2 hs) ?_ ?_
      · cases h4 with
        | inl h => exact Or.inl h
        | inr h => exact Or.inr (fun w hst' => h w (.step hs hst'))
      · cases h5 with
        | inl h => exact Or.inl h
        | inr h => exact Or.inr (fun w hst' => h w (.step hs hst'))
where
  guard_step_list {α : Type} {R : Rules α} :
      ∀ {ts ts' : List (Term α)},
        ListAny (Guard R) ts → ListOne (Step R) ts ts' → ListAny (Guard R) ts'
  | _, _, .head h, .head hs => .head (guard_step h hs)
  | _, _, .head h, .tail _ => .head h
  | _, _, .tail h, .head _ => .tail h
  | _, _, .tail h, .tail hlo => .tail (guard_step_list h hlo)

theorem guard_star {α : Type} {R : Rules α} {u v : Term α}
    (hg : Guard R u) (hst : Star (Step R) u v) : Guard R v := by
  induction hst with
  | refl _ => exact hg
  | step hs _ ih => exact ih (guard_step hg hs)

/-- A guarded term never changes its top-level constructor under `Step R`. -/
theorem guard_step_not_G {α : Type} {R : Rules α} {u v : Term α}
    (hg : Guard R u) (hnoG : ∀ a b, u ≠ .G a b) (hs : Step R u v) :
    ∀ a b, v ≠ .G a b := by
  cases hg with
  | bullet => cases hs
  | other _ => cases hs; intro a b h; cases h
  | G_left _ => exact False.elim (hnoG _ _ rfl)
  | G_right _ => exact False.elim (hnoG _ _ rfl)
  | F_left h1 h2 h3 =>
    cases hs with
    | r2 x =>
      cases h2 with
      | inl h => exact False.elim (h x (.refl _))
      | inr h => exact False.elim (h (.refl _))
    | r3 x =>
      cases h3 with
      | inl h => exact False.elim (h x (.refl _))
      | inr h => exact False.elim (h (.refl _))
    | r4 _ => exact False.elim (guard_not_B h1 rfl)
    | r5 _ => exact False.elim (guard_not_D h1 rfl)
    | F_left _ => intro a b h; cases h
    | F_right _ => intro a b h; cases h
  | F_right h2 h4 h5 =>
    cases hs with
    | r2 _ => exact False.elim (guard_not_A h2 rfl)
    | r3 _ => exact False.elim (noBullet_not_hasBullet .C (guard_hasBullet h2))
    | r4 x =>
      cases h4 with
      | inl h => exact False.elim (h (.refl _))
      | inr h => exact False.elim (h x (.refl _))
    | r5 x =>
      cases h5 with
      | inl h => exact False.elim (h (.refl _))
      | inr h => exact False.elim (h x (.refl _))
    | F_left _ => intro a b h; cases h
    | F_right _ => intro a b h; cases h

theorem guard_star_not_G {α : Type} {R : Rules α} {u v : Term α}
    (hg : Guard R u) (hnoG : ∀ a b, u ≠ .G a b) (hst : Star (Step R) u v) :
    ∀ a b, v ≠ .G a b := by
  induction hst with
  | refl _ => exact hnoG
  | step hs _ ih =>
    exact ih (guard_step hg hs) (guard_step_not_G hg hnoG hs)

theorem guard_G_star_preserve {α : Type} {R : Rules α} {u1 u2 v : Term α}
    (hg : Guard R (.G u1 u2)) (hst : Star (Step R) (.G u1 u2) v) :
    ∃ v1 v2, v = .G v1 v2 ∧ Star (Step R) u1 v1 ∧ Star (Step R) u2 v2 := by
  generalize heq : Term.G u1 u2 = s at hst hg
  induction hst generalizing u1 u2 with
  | refl _ =>
    subst heq
    exact ⟨u1, u2, rfl, .refl _, .refl _⟩
  | step hs _ ih =>
    subst heq
    cases hs with
    | rG =>
      cases hg with
      | G_left h1 => exact False.elim (guard_not_A h1 rfl)
      | G_right h2 => exact False.elim (guard_not_A h2 rfl)
    | G_left hs1 =>
      have hg' : Guard R (.G _ u2) := guard_step hg (.G_left hs1)
      obtain ⟨v1, v2, hv, hv1, hv2⟩ := ih rfl hg'
      exact ⟨v1, v2, hv, .step hs1 hv1, hv2⟩
    | G_right hs2 =>
      have hg' : Guard R (.G u1 _) := guard_step hg (.G_right hs2)
      obtain ⟨v1, v2, hv, hv1, hv2⟩ := ih rfl hg'
      exact ⟨v1, v2, hv, hv1, .step hs2 hv2⟩

/-- If `G(u1, u2)` reduces to a non-`G` term `c`, then `G(A, A)` reduces to `c`. -/
theorem G_star_non_G_implies_G_AA {α : Type} {R : Rules α} {u1 u2 c : Term α}
    (hnoG : ∀ a b, c ≠ .G a b) (hst : Star (Step R) (.G u1 u2) c) :
    Star (Step R) (.G .A .A) c := by
  generalize heq : Term.G u1 u2 = s at hst
  induction hst generalizing u1 u2 with
  | refl _ =>
    subst heq
    exact False.elim (hnoG u1 u2 rfl)
  | step hs hrest ih =>
    subst heq
    cases hs with
    | rG => exact .step .rG hrest
    | G_left _ => exact ih hnoG rfl
    | G_right _ => exact ih hnoG rfl

/-- A redex-free term cannot make any `Step R` reduction. -/
theorem redexFree_no_step {α : Type} {R : Rules α} :
    ∀ {t t' : Term α}, RedexFree t → Step R t t' → False := by
  intro hrf hst
  cases hrf with
  | omega => cases hst
  | bullet => cases hst
  | var _ => cases hst
  | A => cases hst
  | B => cases hst
  | C => cases hst
  | D => cases hst
  | G hnr h1 h2 =>
    cases hst with
    | rG => exact hnr .rG
    | G_left hs => exact redexFree_no_step h1 hs
    | G_right hs => exact redexFree_no_step h2 hs
  | F hnr h1 h2 =>
    cases hst with
    | r2 x => exact hnr (.r2 x)
    | r3 x => exact hnr (.r3 x)
    | r4 x => exact hnr (.r4 x)
    | r5 x => exact hnr (.r5 x)
    | F_left hs => exact redexFree_no_step h1 hs
    | F_right hs => exact redexFree_no_step h2 hs
  | other hl =>
    cases hst with
    | other hlo => exact redexFree_no_step_list hl hlo
where
  redexFree_no_step_list {α : Type} {R : Rules α} :
      ∀ {ts ts' : List (Term α)}, ListAll RedexFree ts → ListOne (Step R) ts ts' → False
  | _, _, .cons h _, .head hs => redexFree_no_step h hs
  | _, _, .cons _ hl, .tail hlo => redexFree_no_step_list hl hlo

theorem redexFree_star_eq {α : Type} {R : Rules α} {t u : Term α}
    (hrf : RedexFree t) (hst : Star (Step R) t u) : u = t := by
  cases hst with
  | refl => rfl
  | step hs _ => exact False.elim (redexFree_no_step hrf hs)

/-- Uniform guard: `Guard R` holds for every prefix extension `v ≥ u`. -/
def UGuard {α : Type} (R : Rules α) (u : Term α) : Prop :=
  ∀ v, PrefixLe u v → Guard R v

/-- Normalizability predicate `HasNF R t`: `t` reduces in `R` to an Ω-free, •-free normal form. -/
def HasNF {α : Type} (R : Rules α) (t : Term α) : Prop :=
  ∃ n, Star (Step R) t n ∧ NoOmega n ∧ NoBullet n ∧ RedexFree n

/-- Soundness of `UGuard`: if `UGuard R (replaceAt .bullet t p)`, then `p` is an index of `t`. -/
theorem uguard_implies_index {α : Type} {R : Rules α} {t : Term α} {p : Pos}
    (hp : IsOmegaAt t p) (hug : UGuard R (replaceAt .bullet t p)) :
    ∀ t', PrefixLe t t' → HasNF R t' → ¬ IsOmegaAt t' p := by
  intro t' hle ⟨n, hstar, hnoO, hnoB, _⟩ hp'
  have hle_b : PrefixLe (replaceAt .bullet t p) (replaceAt .bullet t' p) :=
    prefixLe_replaceAt_bullet hle hp hp'
  have hg : Guard R (replaceAt .bullet t' p) := hug _ hle_b
  have hrel : RelOB t' (replaceAt .bullet t' p) := relOB_replaceAt_bullet hp'
  obtain ⟨n', hstar', hrel'⟩ := relOB_star hstar hrel
  have hn_eq : n' = n := relOB_noOmega_eq hnoO hrel'
  rw [hn_eq] at hstar'
  have hgn : Guard R n := guard_star hg hstar'
  exact noBullet_not_hasBullet hnoB (guard_hasBullet hgn)

/-! ## Part 6: Left-Sequentiality of the 5-Rule Family L -/

theorem hasOmega_or_noOmega {α : Type} : ∀ t : Term α, HasOmega t ∨ NoOmega t
  | .omega => Or.inl .omega
  | .bullet => Or.inr .bullet
  | .var n => Or.inr (.var n)
  | .A => Or.inr .A
  | .B => Or.inr .B
  | .C => Or.inr .C
  | .D => Or.inr .D
  | .F t1 t2 =>
    match hasOmega_or_noOmega t1, hasOmega_or_noOmega t2 with
    | Or.inl h1, _ => Or.inl (.F_left h1)
    | _, Or.inl h2 => Or.inl (.F_right h2)
    | Or.inr h1, Or.inr h2 => Or.inr (.F h1 h2)
  | .G t1 t2 =>
    match hasOmega_or_noOmega t1, hasOmega_or_noOmega t2 with
    | Or.inl h1, _ => Or.inl (.G_left h1)
    | _, Or.inl h2 => Or.inl (.G_right h2)
    | Or.inr h1, Or.inr h2 => Or.inr (.G h1 h2)
  | .other _ ts =>
    match hasOmega_or_noOmega_list ts with
    | Or.inl h => Or.inl (.other h)
    | Or.inr h => Or.inr (.other h)
where
  hasOmega_or_noOmega_list {α : Type} :
      ∀ ts : List (Term α), ListAny HasOmega ts ∨ ListAll NoOmega ts
  | [] => Or.inr .nil
  | t :: ts =>
    match hasOmega_or_noOmega t, hasOmega_or_noOmega_list ts with
    | Or.inl h, _ => Or.inl (.head h)
    | _, Or.inl h => Or.inl (.tail h)
    | Or.inr h1, Or.inr h2 => Or.inr (.cons h1 h2)

theorem replaceAt_bullet_not_G {α : Type} {t : Term α} {p : Pos}
    (hp : IsOmegaAt t p) (hnoG : ∀ a b, t ≠ .G a b) :
    ∀ a b, replaceAt .bullet t p ≠ .G a b := by
  cases hp with
  | here => intro a b h; cases h
  | F_left _ => intro a b h; cases h
  | F_right _ => intro a b h; cases h
  | G_left _ => exact False.elim (hnoG _ _ rfl)
  | G_right _ => exact False.elim (hnoG _ _ rfl)
  | other _ _ =>
    simp only [replaceAt]
    intro a b h; cases h

theorem prefixLe_not_G_non_omega {α : Type} {u v : Term α}
    (hneO : u ≠ .omega) (hnoG : ∀ a b, u ≠ .G a b) (hle : PrefixLe u v) :
    ∀ a b, v ≠ .G a b := by
  cases hle with
  | omega _ => exact False.elim (hneO rfl)
  | bullet => intro a b h; cases h
  | var _ => intro a b h; cases h
  | A => intro a b h; cases h
  | B => intro a b h; cases h
  | C => intro a b h; cases h
  | D => intro a b h; cases h
  | F _ _ => intro a b h; cases h
  | G _ _ => exact False.elim (hnoG _ _ rfl)
  | other _ => intro a b h; cases h

theorem uguard_not_omega {α : Type} {R : Rules α} {u : Term α} (hug : UGuard R u) :
    u ≠ .omega := by
  intro heq; subst heq
  have hg : Guard R .A := hug .A (.omega .A)
  exact guard_not_A hg rfl

theorem uguard_not_G_star_G {α : Type} {R : Rules α} {u v : Term α}
    (hug : UGuard R u) (hnoG : ∀ a b, u ≠ .G a b) (hle : PrefixLe u v) :
    ∀ w1 w2, ¬ Star (Step R) v (.G w1 w2) := by
  intro w1 w2 hst
  have hg : Guard R v := hug v hle
  have hvnoG : ∀ a b, v ≠ .G a b := prefixLe_not_G_non_omega (uguard_not_omega hug) hnoG hle
  exact guard_star_not_G hg hvnoG hst w1 w2 rfl

theorem uguard_G_left {α : Type} {R : Rules α} {u1 a2 : Term α}
    (hug1 : UGuard R u1) : UGuard R (.G u1 a2) := by
  intro v hle; cases hle with | G h1 _ => exact .G_left (hug1 _ h1)

theorem uguard_G_right {α : Type} {R : Rules α} {a1 u2 : Term α}
    (hug2 : UGuard R u2) : UGuard R (.G a1 u2) := by
  intro v hle; cases hle with | G _ h2 => exact .G_right (hug2 _ h2)

theorem uguard_G_right_not_GB {α : Type} {R : Rules α} {a1 u2 v : Term α}
    (hug2 : UGuard R u2) (hle : PrefixLe (.G a1 u2) v) :
    ∀ w, ¬ Star (Step R) v (.G w .B) := by
  intro w hst
  cases hle with
  | @G _ s1 _ s2 hle1 hle2 =>
    have hg2 : Guard R s2 := hug2 s2 hle2
    have hg : Guard R (.G s1 s2) := .G_right hg2
    obtain ⟨v1, v2, heq, _, hv2⟩ := guard_G_star_preserve hg hst
    cases heq
    exact guard_not_B (guard_star hg2 hv2) rfl

theorem uguard_G_left_not_BG {α : Type} {R : Rules α} {u1 a2 v : Term α}
    (hug1 : UGuard R u1) (hle : PrefixLe (.G u1 a2) v) :
    ∀ w, ¬ Star (Step R) v (.G .B w) := by
  intro w hst
  cases hle with
  | @G _ s1 _ s2 hle1 hle2 =>
    have hg1 : Guard R s1 := hug1 s1 hle1
    have hg : Guard R (.G s1 s2) := .G_left hg1
    obtain ⟨v1, v2, heq, hv1, _⟩ := guard_G_star_preserve hg hst
    cases heq
    exact guard_not_B (guard_star hg1 hv1) rfl

theorem uguard_G_noOmega_right_not_GB {α : Type} {R : Rules α} {u1 a2 v : Term α}
    (hug1 : UGuard R u1) (hnoO2 : NoOmega a2) (hrf2 : RedexFree a2) (hneB : a2 ≠ .B)
    (hle : PrefixLe (.G u1 a2) v) :
    ∀ w, ¬ Star (Step R) v (.G w .B) := by
  intro w hst
  cases hle with
  | G hle1 hle2 =>
    have heq2 : _ = a2 := prefixLe_noOmega_eq hnoO2 hle2
    rw [heq2] at hst
    have hg1 : Guard R _ := hug1 _ hle1
    have hg : Guard R (.G _ a2) := .G_left hg1
    obtain ⟨v1, v2, heq, _, hv2⟩ := guard_G_star_preserve hg hst
    cases heq
    have hB : Term.B = a2 := redexFree_star_eq hrf2 hv2
    exact hneB hB.symm

theorem uguard_G_noOmega_left_not_BG {α : Type} {R : Rules α} {a1 u2 v : Term α}
    (hug2 : UGuard R u2) (hnoO1 : NoOmega a1) (hrf1 : RedexFree a1) (hneB : a1 ≠ .B)
    (hle : PrefixLe (.G a1 u2) v) :
    ∀ w, ¬ Star (Step R) v (.G .B w) := by
  intro w hst
  cases hle with
  | G hle1 hle2 =>
    have heq1 : _ = a1 := prefixLe_noOmega_eq hnoO1 hle1
    rw [heq1] at hst
    have hg2 : Guard R _ := hug2 _ hle2
    have hg : Guard R (.G a1 _) := .G_right hg2
    obtain ⟨v1, v2, heq, hv1, _⟩ := guard_G_star_preserve hg hst
    cases heq
    have hB : Term.B = a1 := redexFree_star_eq hrf1 hv1
    exact hneB hB.symm

theorem noOmega_redexFree_not_star_neq {α : Type} {R : Rules α} {s c v : Term α}
    (hnoO : NoOmega s) (hrf : RedexFree s) (hne : s ≠ c) (hle : PrefixLe s v) :
    ¬ Star (Step R) v c := by
  intro hst
  have heq : v = s := prefixLe_noOmega_eq hnoO hle
  rw [heq] at hst
  exact hne (redexFree_star_eq hrf hst).symm

theorem G_prefixLe_not_star_const {α : Type} {R : Rules α} {s1 s2 c v : Term α}
    (hnoG : ∀ a b, c ≠ .G a b)
    (hnot : ¬ Star (Step R) (.G .A .A) c)
    (hle : PrefixLe (.G s1 s2) v) :
    ¬ Star (Step R) v c := by
  intro hst
  cases hle with
  | G _ _ => exact hnot (G_star_non_G_implies_G_AA hnoG hst)

theorem listAny_guard_from_index {α : Type} {R : Rules α} :
    ∀ {ts ss : List (Term α)} {i : Nat} {t : Term α} {p : Pos},
      ts[i]? = some t → UGuard R (replaceAt .bullet t p) →
      ListAll2 PrefixLe (replaceAtList .bullet ts i p) ss →
      ListAny (Guard R) ss
  | [], _, _, _, _, hget, _, _ => by cases hget
  | x :: xs, [], 0, _, _, _, _, hll => by cases hll
  | x :: xs, [], _ + 1, _, _, _, _, hll => by cases hll
  | x :: xs, y :: ys, 0, t, p, hget, hug, hll => by
    simp at hget
    subst hget
    cases hll with
    | cons hl _ => exact .head (hug y hl)
  | x :: xs, y :: ys, i + 1, t, p, hget, hug, hll => by
    simp at hget
    cases hll with
    | cons _ hll' => exact .tail (listAny_guard_from_index hget hug hll')

theorem term_eq_dec_A {α : Type} (t : Term α) : t = .A ∨ t ≠ .A := by
  cases t <;> first | exact Or.inl rfl | exact Or.inr (fun h => by cases h)

theorem term_eq_dec_B {α : Type} (t : Term α) : t = .B ∨ t ≠ .B := by
  cases t <;> first | exact Or.inl rfl | exact Or.inr (fun h => by cases h)

theorem term_eq_dec_C {α : Type} (t : Term α) : t = .C ∨ t ≠ .C := by
  cases t <;> first | exact Or.inl rfl | exact Or.inr (fun h => by cases h)

theorem term_eq_dec_D {α : Type} (t : Term α) : t = .D ∨ t ≠ .D := by
  cases t <;> first | exact Or.inl rfl | exact Or.inr (fun h => by cases h)

/-- Helper: Case when `t1` does not have root `G` and has an Ω-position with `UGuard`. -/
theorem uguard_F_left_nonG {α : Type} {R : Rules α} {t1 t2 : Term α} {p1 : Pos}
    (hp1 : IsOmegaAt t1 p1) (hnoG1 : ∀ a b, t1 ≠ .G a b)
    (hug1 : UGuard R (replaceAt .bullet t1 p1)) :
    UGuard R (replaceAt .bullet (.F t1 t2) (0 :: p1)) := by
  intro v hle
  cases hle with
  | F hle1 _ =>
    have hnoG1' := replaceAt_bullet_not_G hp1 hnoG1
    exact .F_left (hug1 _ hle1)
      (Or.inl (fun w => uguard_not_G_star_G hug1 hnoG1' hle1 w .B))
      (Or.inl (fun w => uguard_not_G_star_G hug1 hnoG1' hle1 .B w))

/-- Helper: Case when `t2` does not have root `G` and has an Ω-position with `UGuard`. -/
theorem uguard_F_right_nonG {α : Type} {R : Rules α} {t1 t2 : Term α} {p2 : Pos}
    (hp2 : IsOmegaAt t2 p2) (hnoG2 : ∀ a b, t2 ≠ .G a b)
    (hug2 : UGuard R (replaceAt .bullet t2 p2)) :
    UGuard R (replaceAt .bullet (.F t1 t2) (1 :: p2)) := by
  intro v hle
  cases hle with
  | F _ hle2 =>
    have hnoG2' := replaceAt_bullet_not_G hp2 hnoG2
    exact .F_right (hug2 _ hle2)
      (Or.inr (fun w => uguard_not_G_star_G hug2 hnoG2' hle2 w .B))
      (Or.inr (fun w => uguard_not_G_star_G hug2 hnoG2' hle2 .B w))

theorem isG_dec {α : Type} (t : Term α) :
    (∃ a1 a2, t = .G a1 a2) ∨ (∀ a1 a2, t ≠ .G a1 a2) := by
  cases t with
  | G a1 a2 => exact Or.inl ⟨a1, a2, rfl⟩
  | _ => exact Or.inr (fun _ _ h => by cases h)

theorem G_AA_four_cases {α : Type} (R : Rules α) :
    (¬ Star (Step R) (.G .A .A) .B ∧ ¬ Star (Step R) (.G .A .A) .C ∧ ¬ Star (Step R) (.G .A .A) .D) ∨
    (¬ Star (Step R) (.G .A .A) .A ∧ ¬ Star (Step R) (.G .A .A) .C ∧ ¬ Star (Step R) (.G .A .A) .D) ∨
    (¬ Star (Step R) (.G .A .A) .A ∧ ¬ Star (Step R) (.G .A .A) .B ∧ ¬ Star (Step R) (.G .A .A) .D) ∨
    (¬ Star (Step R) (.G .A .A) .A ∧ ¬ Star (Step R) (.G .A .A) .B ∧ ¬ Star (Step R) (.G .A .A) .C) := by
  cases Classical.em (Star (Step R) (.G .A .A) .A) with
  | inl hA =>
    exact Or.inl ⟨fun hB => G_AA_not_both_A_B R hA hB,
                  fun hC => G_AA_not_both_A_C R hA hC,
                  fun hD => G_AA_not_both_A_D R hA hD⟩
  | inr hnotA =>
    cases Classical.em (Star (Step R) (.G .A .A) .B) with
    | inl hB =>
      exact Or.inr (Or.inl ⟨hnotA,
                            fun hC => G_AA_not_both_B_C R hB hC,
                            fun hD => G_AA_not_both_B_D R hB hD⟩)
    | inr hnotB =>
      cases Classical.em (Star (Step R) (.G .A .A) .C) with
      | inl hC =>
        exact Or.inr (Or.inr (Or.inl ⟨hnotA, hnotB, fun hD => G_AA_not_both_C_D R hC hD⟩))
      | inr hnotC =>
        exact Or.inr (Or.inr (Or.inr ⟨hnotA, hnotB, hnotC⟩))

/-- Main existence theorem for `UGuard` indices:
    For EVERY left-equivalent orthogonal TRS `R : Rules α` and EVERY redex-free
    Ω-term `t` containing at least one Ω, there exists an Ω-position `p` of `t`
    satisfying `UGuard R (replaceAt .bullet t p)`. -/
theorem exists_uguard_index {α : Type} (R : Rules α) :
    ∀ t : Term α, RedexFree t → HasOmega t →
      ∃ p : Pos, IsOmegaAt t p ∧ UGuard R (replaceAt .bullet t p) := by
  intro t hrf hO
  match t with
  | .omega =>
    refine ⟨[], .here, ?_⟩
    intro v hle; cases hle; exact .bullet
  | .bullet => cases hO
  | .var _ => cases hO
  | .A => cases hO
  | .B => cases hO
  | .C => cases hO
  | .D => cases hO
  | .other c ts =>
    cases hrf with
    | other hrf_l =>
      cases hO with
      | other hO_l =>
        obtain ⟨i, ti, p, hget, hp, hug⟩ := exists_uguard_index_list R ts hrf_l hO_l
        refine ⟨i :: p, .other hget hp, ?_⟩
        intro v hle
        simp only [replaceAt] at hle
        cases hle with
        | other hll =>
          exact .other (listAny_guard_from_index hget hug hll)
  | .G t1 t2 =>
    cases hrf with
    | G _ hrf1 hrf2 =>
      cases hO with
      | G_left hO1 =>
        obtain ⟨p1, hp1, hug1⟩ := exists_uguard_index R t1 hrf1 hO1
        refine ⟨0 :: p1, .G_left hp1, ?_⟩
        intro v hle; cases hle with
        | G hle1 _ => exact .G_left (hug1 _ hle1)
      | G_right hO2 =>
        obtain ⟨p2, hp2, hug2⟩ := exists_uguard_index R t2 hrf2 hO2
        refine ⟨1 :: p2, .G_right hp2, ?_⟩
        intro v hle; cases hle with
        | G _ hle2 => exact .G_right (hug2 _ hle2)
  | .F t1 t2 =>
    cases hrf with
    | F hnr hrf1 hrf2 =>
      match isG_dec t1 with
      | Or.inr hnoG1 =>
        -- t1 is NOT G
        match hasOmega_or_noOmega t1 with
        | Or.inl hO1 =>
          obtain ⟨p1, hp1, hug1⟩ := exists_uguard_index R t1 hrf1 hO1
          exact ⟨0 :: p1, .F_left hp1, uguard_F_left_nonG hp1 hnoG1 hug1⟩
        | Or.inr hnoO1 =>
          have hO2 : HasOmega t2 := by
            cases hO with
            | F_left h => exact False.elim (noOmega_not_hasOmega hnoO1 h)
            | F_right h => exact h
          match isG_dec t2 with
          | Or.inr hnoG2 =>
            obtain ⟨p2, hp2, hug2⟩ := exists_uguard_index R t2 hrf2 hO2
            exact ⟨1 :: p2, .F_right hp2, uguard_F_right_nonG hp2 hnoG2 hug2⟩
          | Or.inl ⟨b1, b2, ht2G⟩ =>
            subst ht2G
            cases hrf2 with
            | G hnr2 hrfb1 hrfb2 =>
              match term_eq_dec_B t1, term_eq_dec_D t1 with
              | Or.inl ht1B, _ =>
                subst ht1B
                match hasOmega_or_noOmega b2 with
                | Or.inl hOb2 =>
                  obtain ⟨p, hp, hug⟩ := exists_uguard_index R b2 hrfb2 hOb2
                  refine ⟨1 :: 1 :: p, .F_right (.G_right hp), ?_⟩
                  intro v hle; cases hle with
                  | F hle1 hle2 =>
                    exact .F_right (uguard_G_right hug _ hle2)
                      (Or.inr (uguard_G_right_not_GB hug hle2))
                      (Or.inl (noOmega_redexFree_not_star_neq .B .B (fun h => by cases h) hle1))
                | Or.inr hnoOb2 =>
                  have hOb1 : HasOmega b1 := by
                    cases hO2 with
                    | G_left h => exact h
                    | G_right h => exact False.elim (noOmega_not_hasOmega hnoOb2 h)
                  have hb2_neB : b2 ≠ .B := by
                    intro hB; subst hB; exact hnr (.r4 b1)
                  obtain ⟨p, hp, hug⟩ := exists_uguard_index R b1 hrfb1 hOb1
                  refine ⟨1 :: 0 :: p, .F_right (.G_left hp), ?_⟩
                  intro v hle; cases hle with
                  | F hle1 hle2 =>
                    exact .F_right (uguard_G_left hug _ hle2)
                      (Or.inr (uguard_G_noOmega_right_not_GB hug hnoOb2 hrfb2 hb2_neB hle2))
                      (Or.inl (noOmega_redexFree_not_star_neq .B .B (fun h => by cases h) hle1))
              | _, Or.inl ht1D =>
                subst ht1D
                match hasOmega_or_noOmega b1 with
                | Or.inl hOb1 =>
                  obtain ⟨p, hp, hug⟩ := exists_uguard_index R b1 hrfb1 hOb1
                  refine ⟨1 :: 0 :: p, .F_right (.G_left hp), ?_⟩
                  intro v hle; cases hle with
                  | F hle1 hle2 =>
                    exact .F_right (uguard_G_left hug _ hle2)
                      (Or.inl (noOmega_redexFree_not_star_neq .D .D (fun h => by cases h) hle1))
                      (Or.inr (uguard_G_left_not_BG hug hle2))
                | Or.inr hnoOb1 =>
                  have hOb2 : HasOmega b2 := by
                    cases hO2 with
                    | G_left h => exact False.elim (noOmega_not_hasOmega hnoOb1 h)
                    | G_right h => exact h
                  have hb1_neB : b1 ≠ .B := by
                    intro hB; subst hB; exact hnr (.r5 b2)
                  obtain ⟨p, hp, hug⟩ := exists_uguard_index R b2 hrfb2 hOb2
                  refine ⟨1 :: 1 :: p, .F_right (.G_right hp), ?_⟩
                  intro v hle; cases hle with
                  | F hle1 hle2 =>
                    exact .F_right (uguard_G_right hug _ hle2)
                      (Or.inl (noOmega_redexFree_not_star_neq .D .D (fun h => by cases h) hle1))
                      (Or.inr (uguard_G_noOmega_left_not_BG hug hnoOb1 hrfb1 hb1_neB hle2))
              | Or.inr ht1_neB, Or.inr ht1_neD =>
                obtain ⟨p2, hp2, hug2⟩ := exists_uguard_index R (.G b1 b2) (.G hnr2 hrfb1 hrfb2) hO2
                refine ⟨1 :: p2, .F_right hp2, ?_⟩
                intro v hle; cases hle with
                | F hle1 hle2 =>
                  exact .F_right (hug2 _ hle2)
                    (Or.inl (noOmega_redexFree_not_star_neq hnoO1 hrf1 ht1_neB hle1))
                    (Or.inl (noOmega_redexFree_not_star_neq hnoO1 hrf1 ht1_neD hle1))
      | Or.inl ⟨a1, a2, ht1G⟩ =>
        subst ht1G
        match isG_dec t2 with
        | Or.inr hnoG2 =>
          match hasOmega_or_noOmega t2 with
          | Or.inl hO2 =>
            obtain ⟨p2, hp2, hug2⟩ := exists_uguard_index R t2 hrf2 hO2
            exact ⟨1 :: p2, .F_right hp2, uguard_F_right_nonG hp2 hnoG2 hug2⟩
          | Or.inr hnoO2 =>
            have hO1 : HasOmega (.G a1 a2) := by
              cases hO with
              | F_left h => exact h
              | F_right h => exact False.elim (noOmega_not_hasOmega hnoO2 h)
            cases hrf1 with
            | G hnr1 hrfa1 hrfa2 =>
              match term_eq_dec_A t2, term_eq_dec_C t2 with
              | Or.inl ht2A, _ =>
                subst ht2A
                match hasOmega_or_noOmega a2 with
                | Or.inl hOa2 =>
                  obtain ⟨p, hp, hug⟩ := exists_uguard_index R a2 hrfa2 hOa2
                  refine ⟨0 :: 1 :: p, .F_left (.G_right hp), ?_⟩
                  intro v hle; cases hle with
                  | F hle1 hle2 =>
                    exact .F_left (uguard_G_right hug _ hle1)
                      (Or.inl (uguard_G_right_not_GB hug hle1))
                      (Or.inr (noOmega_redexFree_not_star_neq .A .A (fun h => by cases h) hle2))
                | Or.inr hnoOa2 =>
                  have hOa1 : HasOmega a1 := by
                    cases hO1 with
                    | G_left h => exact h
                    | G_right h => exact False.elim (noOmega_not_hasOmega hnoOa2 h)
                  have ha2_neB : a2 ≠ .B := by
                    intro hB; subst hB; exact hnr (.r2 a1)
                  obtain ⟨p, hp, hug⟩ := exists_uguard_index R a1 hrfa1 hOa1
                  refine ⟨0 :: 0 :: p, .F_left (.G_left hp), ?_⟩
                  intro v hle; cases hle with
                  | F hle1 hle2 =>
                    exact .F_left (uguard_G_left hug _ hle1)
                      (Or.inl (uguard_G_noOmega_right_not_GB hug hnoOa2 hrfa2 ha2_neB hle1))
                      (Or.inr (noOmega_redexFree_not_star_neq .A .A (fun h => by cases h) hle2))
              | _, Or.inl ht2C =>
                subst ht2C
                match hasOmega_or_noOmega a1 with
                | Or.inl hOa1 =>
                  obtain ⟨p, hp, hug⟩ := exists_uguard_index R a1 hrfa1 hOa1
                  refine ⟨0 :: 0 :: p, .F_left (.G_left hp), ?_⟩
                  intro v hle; cases hle with
                  | F hle1 hle2 =>
                    exact .F_left (uguard_G_left hug _ hle1)
                      (Or.inr (noOmega_redexFree_not_star_neq .C .C (fun h => by cases h) hle2))
                      (Or.inl (uguard_G_left_not_BG hug hle1))
                | Or.inr hnoOa1 =>
                  have hOa2 : HasOmega a2 := by
                    cases hO1 with
                    | G_left h => exact False.elim (noOmega_not_hasOmega hnoOa1 h)
                    | G_right h => exact h
                  have ha1_neB : a1 ≠ .B := by
                    intro hB; subst hB; exact hnr (.r3 a2)
                  obtain ⟨p, hp, hug⟩ := exists_uguard_index R a2 hrfa2 hOa2
                  refine ⟨0 :: 1 :: p, .F_left (.G_right hp), ?_⟩
                  intro v hle; cases hle with
                  | F hle1 hle2 =>
                    exact .F_left (uguard_G_right hug _ hle1)
                      (Or.inr (noOmega_redexFree_not_star_neq .C .C (fun h => by cases h) hle2))
                      (Or.inl (uguard_G_noOmega_left_not_BG hug hnoOa1 hrfa1 ha1_neB hle1))
              | Or.inr ht2_neA, Or.inr ht2_neC =>
                obtain ⟨p1, hp1, hug1⟩ := exists_uguard_index R (.G a1 a2) (.G hnr1 hrfa1 hrfa2) hO1
                refine ⟨0 :: p1, .F_left hp1, ?_⟩
                intro v hle; cases hle with
                | F hle1 hle2 =>
                  exact .F_left (hug1 _ hle1)
                    (Or.inr (noOmega_redexFree_not_star_neq hnoO2 hrf2 ht2_neA hle2))
                    (Or.inr (noOmega_redexFree_not_star_neq hnoO2 hrf2 ht2_neC hle2))
        | Or.inl ⟨b1, b2, ht2G⟩ =>
          subst ht2G
          -- Case III: t = F (G a1 a2) (G b1 b2)
          cases hrf1 with
          | G hnr1 hrfa1 hrfa2 =>
            cases hrf2 with
            | G hnr2 hrfb1 hrfb2 =>
              -- Local helpers for the 4 guard constructions
              have mk_a2 : HasOmega a2 → ¬ Star (Step R) (.G .A .A) .C →
                  ∃ p, IsOmegaAt (.F (.G a1 a2) (.G b1 b2)) p ∧
                       UGuard R (replaceAt .bullet (.F (.G a1 a2) (.G b1 b2)) p) := by
                intro hOa2 hnotC
                obtain ⟨p, hp, hug⟩ := exists_uguard_index R a2 hrfa2 hOa2
                refine ⟨0 :: 1 :: p, .F_left (.G_right hp), ?_⟩
                intro v hle; cases hle with
                | F hle1 hle2 =>
                  exact .F_left (uguard_G_right hug _ hle1)
                    (Or.inl (uguard_G_right_not_GB hug hle1))
                    (Or.inr (G_prefixLe_not_star_const (fun _ _ h => by cases h) hnotC hle2))
              have mk_a1 : HasOmega a1 → ¬ Star (Step R) (.G .A .A) .A →
                  ∃ p, IsOmegaAt (.F (.G a1 a2) (.G b1 b2)) p ∧
                       UGuard R (replaceAt .bullet (.F (.G a1 a2) (.G b1 b2)) p) := by
                intro hOa1 hnotA
                obtain ⟨p, hp, hug⟩ := exists_uguard_index R a1 hrfa1 hOa1
                refine ⟨0 :: 0 :: p, .F_left (.G_left hp), ?_⟩
                intro v hle; cases hle with
                | F hle1 hle2 =>
                  exact .F_left (uguard_G_left hug _ hle1)
                    (Or.inr (G_prefixLe_not_star_const (fun _ _ h => by cases h) hnotA hle2))
                    (Or.inl (uguard_G_left_not_BG hug hle1))
              have mk_b2 : HasOmega b2 → ¬ Star (Step R) (.G .A .A) .D →
                  ∃ p, IsOmegaAt (.F (.G a1 a2) (.G b1 b2)) p ∧
                       UGuard R (replaceAt .bullet (.F (.G a1 a2) (.G b1 b2)) p) := by
                intro hOb2 hnotD
                obtain ⟨p, hp, hug⟩ := exists_uguard_index R b2 hrfb2 hOb2
                refine ⟨1 :: 1 :: p, .F_right (.G_right hp), ?_⟩
                intro v hle; cases hle with
                | F hle1 hle2 =>
                  exact .F_right (uguard_G_right hug _ hle2)
                    (Or.inr (uguard_G_right_not_GB hug hle2))
                    (Or.inl (G_prefixLe_not_star_const (fun _ _ h => by cases h) hnotD hle1))
              have mk_b1 : HasOmega b1 → ¬ Star (Step R) (.G .A .A) .B →
                  ∃ p, IsOmegaAt (.F (.G a1 a2) (.G b1 b2)) p ∧
                       UGuard R (replaceAt .bullet (.F (.G a1 a2) (.G b1 b2)) p) := by
                intro hOb1 hnotB
                obtain ⟨p, hp, hug⟩ := exists_uguard_index R b1 hrfb1 hOb1
                refine ⟨1 :: 0 :: p, .F_right (.G_left hp), ?_⟩
                intro v hle; cases hle with
                | F hle1 hle2 =>
                  exact .F_right (uguard_G_left hug _ hle2)
                    (Or.inl (G_prefixLe_not_star_const (fun _ _ h => by cases h) hnotB hle1))
                    (Or.inr (uguard_G_left_not_BG hug hle2))
              -- Split on the 4 cases of G_AA_four_cases R
              rcases G_AA_four_cases R with ⟨hnotB, hnotC, hnotD⟩ | ⟨hnotA, hnotC, hnotD⟩ | ⟨hnotA, hnotB, hnotD⟩ | ⟨hnotA, hnotB, hnotC⟩
              · -- Case 1: not B, C, D
                match hasOmega_or_noOmega a2, hasOmega_or_noOmega b1, hasOmega_or_noOmega b2 with
                | Or.inl hOa2, _, _ => exact mk_a2 hOa2 hnotC
                | _, Or.inl hOb1, _ => exact mk_b1 hOb1 hnotB
                | _, _, Or.inl hOb2 => exact mk_b2 hOb2 hnotD
                | Or.inr hnoOa2, Or.inr hnoOb1, Or.inr hnoOb2 =>
                  have hOa1 : HasOmega a1 := by
                    cases hO with
                    | F_left h => cases h with
                      | G_left h1 => exact h1
                      | G_right h2 => exact False.elim (noOmega_not_hasOmega hnoOa2 h2)
                    | F_right h => cases h with
                      | G_left h1 => exact False.elim (noOmega_not_hasOmega hnoOb1 h1)
                      | G_right h2 => exact False.elim (noOmega_not_hasOmega hnoOb2 h2)
                  obtain ⟨p, hp, hug⟩ := exists_uguard_index R a1 hrfa1 hOa1
                  refine ⟨0 :: 0 :: p, .F_left (.G_left hp), ?_⟩
                  intro v hle; cases hle with
                  | F hle1 hle2 =>
                    have hrf_t2 : RedexFree (.G b1 b2) := .G hnr2 hrfb1 hrfb2
                    have hnoO_t2 : NoOmega (.G b1 b2) := .G hnoOb1 hnoOb2
                    exact .F_left (uguard_G_left hug _ hle1)
                      (Or.inr (noOmega_redexFree_not_star_neq hnoO_t2 hrf_t2 (fun h => by cases h) hle2))
                      (Or.inr (noOmega_redexFree_not_star_neq hnoO_t2 hrf_t2 (fun h => by cases h) hle2))
              · -- Case 2: not A, C, D
                match hasOmega_or_noOmega a1, hasOmega_or_noOmega a2, hasOmega_or_noOmega b2 with
                | Or.inl hOa1, _, _ => exact mk_a1 hOa1 hnotA
                | _, Or.inl hOa2, _ => exact mk_a2 hOa2 hnotC
                | _, _, Or.inl hOb2 => exact mk_b2 hOb2 hnotD
                | Or.inr hnoOa1, Or.inr hnoOa2, Or.inr hnoOb2 =>
                  have hOb1 : HasOmega b1 := by
                    cases hO with
                    | F_left h => cases h with
                      | G_left h1 => exact False.elim (noOmega_not_hasOmega hnoOa1 h1)
                      | G_right h2 => exact False.elim (noOmega_not_hasOmega hnoOa2 h2)
                    | F_right h => cases h with
                      | G_left h1 => exact h1
                      | G_right h2 => exact False.elim (noOmega_not_hasOmega hnoOb2 h2)
                  obtain ⟨p, hp, hug⟩ := exists_uguard_index R b1 hrfb1 hOb1
                  refine ⟨1 :: 0 :: p, .F_right (.G_left hp), ?_⟩
                  intro v hle; cases hle with
                  | F hle1 hle2 =>
                    have hrf_t1 : RedexFree (.G a1 a2) := .G hnr1 hrfa1 hrfa2
                    have hnoO_t1 : NoOmega (.G a1 a2) := .G hnoOa1 hnoOa2
                    exact .F_right (uguard_G_left hug _ hle2)
                      (Or.inl (noOmega_redexFree_not_star_neq hnoO_t1 hrf_t1 (fun h => by cases h) hle1))
                      (Or.inl (noOmega_redexFree_not_star_neq hnoO_t1 hrf_t1 (fun h => by cases h) hle1))
              · -- Case 3: not A, B, D
                match hasOmega_or_noOmega a1, hasOmega_or_noOmega b1, hasOmega_or_noOmega b2 with
                | Or.inl hOa1, _, _ => exact mk_a1 hOa1 hnotA
                | _, Or.inl hOb1, _ => exact mk_b1 hOb1 hnotB
                | _, _, Or.inl hOb2 => exact mk_b2 hOb2 hnotD
                | Or.inr hnoOa1, Or.inr hnoOb1, Or.inr hnoOb2 =>
                  have hOa2 : HasOmega a2 := by
                    cases hO with
                    | F_left h => cases h with
                      | G_left h1 => exact False.elim (noOmega_not_hasOmega hnoOa1 h1)
                      | G_right h2 => exact h2
                    | F_right h => cases h with
                      | G_left h1 => exact False.elim (noOmega_not_hasOmega hnoOb1 h1)
                      | G_right h2 => exact False.elim (noOmega_not_hasOmega hnoOb2 h2)
                  obtain ⟨p, hp, hug⟩ := exists_uguard_index R a2 hrfa2 hOa2
                  refine ⟨0 :: 1 :: p, .F_left (.G_right hp), ?_⟩
                  intro v hle; cases hle with
                  | F hle1 hle2 =>
                    have hrf_t2 : RedexFree (.G b1 b2) := .G hnr2 hrfb1 hrfb2
                    have hnoO_t2 : NoOmega (.G b1 b2) := .G hnoOb1 hnoOb2
                    exact .F_left (uguard_G_right hug _ hle1)
                      (Or.inr (noOmega_redexFree_not_star_neq hnoO_t2 hrf_t2 (fun h => by cases h) hle2))
                      (Or.inr (noOmega_redexFree_not_star_neq hnoO_t2 hrf_t2 (fun h => by cases h) hle2))
              · -- Case 4: not A, B, C
                match hasOmega_or_noOmega a1, hasOmega_or_noOmega a2, hasOmega_or_noOmega b1 with
                | Or.inl hOa1, _, _ => exact mk_a1 hOa1 hnotA
                | _, Or.inl hOa2, _ => exact mk_a2 hOa2 hnotC
                | _, _, Or.inl hOb1 => exact mk_b1 hOb1 hnotB
                | Or.inr hnoOa1, Or.inr hnoOa2, Or.inr hnoOb1 =>
                  have hOb2 : HasOmega b2 := by
                    cases hO with
                    | F_left h => cases h with
                      | G_left h1 => exact False.elim (noOmega_not_hasOmega hnoOa1 h1)
                      | G_right h2 => exact False.elim (noOmega_not_hasOmega hnoOa2 h2)
                    | F_right h => cases h with
                      | G_left h1 => exact False.elim (noOmega_not_hasOmega hnoOb1 h1)
                      | G_right h2 => exact h2
                  obtain ⟨p, hp, hug⟩ := exists_uguard_index R b2 hrfb2 hOb2
                  refine ⟨1 :: 1 :: p, .F_right (.G_right hp), ?_⟩
                  intro v hle; cases hle with
                  | F hle1 hle2 =>
                    have hrf_t1 : RedexFree (.G a1 a2) := .G hnr1 hrfa1 hrfa2
                    have hnoO_t1 : NoOmega (.G a1 a2) := .G hnoOa1 hnoOa2
                    exact .F_right (uguard_G_right hug _ hle2)
                      (Or.inl (noOmega_redexFree_not_star_neq hnoO_t1 hrf_t1 (fun h => by cases h) hle1))
                      (Or.inl (noOmega_redexFree_not_star_neq hnoO_t1 hrf_t1 (fun h => by cases h) hle1))
where
  exists_uguard_index_list {α : Type} (R : Rules α) :
      ∀ ts : List (Term α), ListAll RedexFree ts → ListAny HasOmega ts →
        ∃ i ti p, ts[i]? = some ti ∧ IsOmegaAt ti p ∧ UGuard R (replaceAt .bullet ti p)
  | [], _, hO => by cases hO
  | t :: ts, .cons hrf hrf_l, .head hO =>
    let ⟨p, hp, hug⟩ := exists_uguard_index R t hrf hO
    ⟨0, t, p, rfl, hp, hug⟩
  | t :: ts, .cons _ hrf_l, .tail hO_l =>
    let ⟨i, ti, p, hget, hp, hug⟩ := exists_uguard_index_list R ts hrf_l hO_l
    ⟨i + 1, ti, p, hget, hp, hug⟩
  noOmega_not_hasOmega {α : Type} :
      ∀ {t : Term α}, NoOmega t → HasOmega t → False
  | _, .F h1 _, .F_left h => noOmega_not_hasOmega h1 h
  | _, .F _ h2, .F_right h => noOmega_not_hasOmega h2 h
  | _, .G h1 _, .G_left h => noOmega_not_hasOmega h1 h
  | _, .G _ h2, .G_right h => noOmega_not_hasOmega h2 h
  | _, .other hl, .other hO => noOmega_not_hasOmega_list hl hO
  noOmega_not_hasOmega_list {α : Type} :
      ∀ {ts : List (Term α)}, ListAll NoOmega ts → ListAny HasOmega ts → False
  | _, .cons h _, .head hO => noOmega_not_hasOmega h hO
  | _, .cons _ hl, .tail hO => noOmega_not_hasOmega_list hl hO

/-- Huet-Lévy / Klop-Middeldorp sequentiality of an orthogonal TRS `R`:
    every Ω-normal form (redex-free, •-free Ω-term) containing Ω has an index
    with respect to the normal-form predicate `HasNF R`. -/
def IsSequential {α : Type} (R : Rules α) : Prop :=
  ∀ t : Term α, RedexFree t → NoBullet t → HasOmega t →
    ∃ p : Pos, IsOmegaAt t p ∧ ∀ t', PrefixLe t t' → HasNF R t' → ¬ IsOmegaAt t' p

/-- Every orthogonal TRS left-equivalent to the 5-rule family L is sequential
    (i.e., L is left-sequential). -/
theorem left_sequential_L {α : Type} (R : Rules α) : IsSequential R := by
  intro t hrf _ hO
  obtain ⟨p, hp, hug⟩ := exists_uguard_index R t hrf hO
  exact ⟨p, hp, uguard_implies_index hp hug⟩

/-! ## Part 7: Non-Strong-Sequentiality, Orthogonality, and Main Theorem -/

/-- Arbitrary rewriting relation `→_?` for strong sequentiality (Huet-Lévy 1979):
    any L-redex may rewrite to an arbitrary term `u`. -/
inductive ArbStep {α : Type} : Term α → Term α → Prop where
  | root {s u : Term α} : IsRootRedex s → ArbStep s u
  | F_left {t1 t1' t2 : Term α} : ArbStep t1 t1' → ArbStep (.F t1 t2) (.F t1' t2)
  | F_right {t1 t2 t2' : Term α} : ArbStep t2 t2' → ArbStep (.F t1 t2) (.F t1 t2')
  | G_left {t1 t1' t2 : Term α} : ArbStep t1 t1' → ArbStep (.G t1 t2) (.G t1' t2)
  | G_right {t1 t2 t2' : Term α} : ArbStep t2 t2' → ArbStep (.G t1 t2) (.G t1 t2')
  | other {c : α} {ts ts' : List (Term α)} :
      ListOne ArbStep ts ts' → ArbStep (.other c ts) (.other c ts')

/-- Normalizability predicate under arbitrary rewriting `→_?`. -/
def HasArbNF {α : Type} (t : Term α) : Prop :=
  ∃ n, Star ArbStep t n ∧ NoOmega n ∧ NoBullet n ∧ RedexFree n

/-- Strong sequentiality of the left-hand side family L (Huet-Lévy / Klop-Middeldorp):
    every Ω-normal form `t` with `¬ HasArbNF t` and `∃ t' ≥ t, HasArbNF t'`
    has a strong index `p` with respect to `HasArbNF`. -/
def IsStronglySequential (α : Type) : Prop :=
  ∀ t : Term α, RedexFree t → NoBullet t → ¬ HasArbNF t →
    (∃ t', PrefixLe t t' ∧ HasArbNF t') →
    ∃ p : Pos, IsOmegaAt t p ∧ ∀ t', PrefixLe t t' → HasArbNF t' → ¬ IsOmegaAt t' p

theorem redexFree_no_arbStep {α : Type} :
    ∀ {t t' : Term α}, RedexFree t → ArbStep t t' → False := by
  intro hrf hst
  cases hrf with
  | omega => cases hst with | root hr => cases hr
  | bullet => cases hst with | root hr => cases hr
  | var _ => cases hst with | root hr => cases hr
  | A => cases hst with | root hr => cases hr
  | B => cases hst with | root hr => cases hr
  | C => cases hst with | root hr => cases hr
  | D => cases hst with | root hr => cases hr
  | F hnr h1 h2 =>
    cases hst with
    | root hr => exact hnr hr
    | F_left hs => exact redexFree_no_arbStep h1 hs
    | F_right hs => exact redexFree_no_arbStep h2 hs
  | G hnr h1 h2 =>
    cases hst with
    | root hr => exact hnr hr
    | G_left hs => exact redexFree_no_arbStep h1 hs
    | G_right hs => exact redexFree_no_arbStep h2 hs
  | other hl =>
    cases hst with
    | root hr => cases hr
    | other hlo => exact redexFree_no_arbStep_list hl hlo
where
  redexFree_no_arbStep_list {α : Type} :
      ∀ {ts ts' : List (Term α)}, ListAll RedexFree ts → ListOne ArbStep ts ts' → False
  | _, _, .cons h _, .head hs => redexFree_no_arbStep h hs
  | _, _, .cons _ hl, .tail hlo => redexFree_no_arbStep_list hl hlo

/-- The witness Ω-term `t0 = F(G(Ω, Ω), G(Ω, Ω))` has no strong index. -/
def t0 (α : Type) : Term α := .F (.G .omega .omega) (.G .omega .omega)

theorem t0_redexFree (α : Type) : RedexFree (t0 α) := by
  refine .F ?_ (.G ?_ .omega .omega) (.G ?_ .omega .omega)
  · intro hr; cases hr
  · intro hr; cases hr
  · intro hr; cases hr

theorem t0_noBullet (α : Type) : NoBullet (t0 α) :=
  .F (.G .omega .omega) (.G .omega .omega)

theorem t0_not_hasArbNF (α : Type) : ¬ HasArbNF (t0 α) := by
  intro ⟨n, hstar, hnoO, _, _⟩
  cases hstar with
  | refl =>
    cases hnoO with
    | F h1 _ => cases h1 with | G h11 _ => cases h11
  | step hs _ => exact redexFree_no_arbStep (t0_redexFree α) hs

/-- The four explicit `→_?`-derivations showing none of the 4 Ω-positions of `t0` is a strong index. -/
theorem t0_not_index_00 (α : Type) :
    ∃ t' : Term α, PrefixLe (t0 α) t' ∧ HasArbNF t' ∧ IsOmegaAt t' [0, 0] := by
  refine ⟨.F (.G .omega .B) (.G .A .A), .F (.G (.omega _) (.omega _)) (.G (.omega _) (.omega _)), ?_, .F_left (.G_left .here)⟩
  refine ⟨.A, ?_, .A, .A, .A⟩
  exact .step (.F_right (.root .rG)) (.step (.root (.r2 .omega)) (.refl Term.A))

theorem t0_not_index_01 (α : Type) :
    ∃ t' : Term α, PrefixLe (t0 α) t' ∧ HasArbNF t' ∧ IsOmegaAt t' [0, 1] := by
  refine ⟨.F (.G .B .omega) (.G .A .A), .F (.G (.omega _) (.omega _)) (.G (.omega _) (.omega _)), ?_, .F_left (.G_right .here)⟩
  refine ⟨.A, ?_, .A, .A, .A⟩
  exact .step (.F_right (.root .rG)) (.step (.root (.r3 .omega)) (.refl Term.A))

theorem t0_not_index_10 (α : Type) :
    ∃ t' : Term α, PrefixLe (t0 α) t' ∧ HasArbNF t' ∧ IsOmegaAt t' [1, 0] := by
  refine ⟨.F (.G .A .A) (.G .omega .B), .F (.G (.omega _) (.omega _)) (.G (.omega _) (.omega _)), ?_, .F_right (.G_left .here)⟩
  refine ⟨.A, ?_, .A, .A, .A⟩
  exact .step (.F_left (.root .rG)) (.step (.root (.r4 .omega)) (.refl Term.A))

theorem t0_not_index_11 (α : Type) :
    ∃ t' : Term α, PrefixLe (t0 α) t' ∧ HasArbNF t' ∧ IsOmegaAt t' [1, 1] := by
  refine ⟨.F (.G .A .A) (.G .B .omega), .F (.G (.omega _) (.omega _)) (.G (.omega _) (.omega _)), ?_, .F_right (.G_right .here)⟩
  refine ⟨.A, ?_, .A, .A, .A⟩
  exact .step (.F_left (.root .rG)) (.step (.root (.r5 .omega)) (.refl Term.A))

/-- The 5-rule left-hand side family L is NOT strongly sequential. -/
theorem not_strongly_sequential_L (α : Type) : ¬ IsStronglySequential α := by
  intro hss
  have hex : ∃ t' : Term α, PrefixLe (t0 α) t' ∧ HasArbNF t' := by
    obtain ⟨t', hle, hnf, _⟩ := t0_not_index_00 α
    exact ⟨t', hle, hnf⟩
  obtain ⟨p, hp, hidx⟩ := hss (t0 α) (t0_redexFree α) (t0_noBullet α) (t0_not_hasArbNF α) hex
  cases hp with
  | F_left h1 =>
    cases h1 with
    | G_left h11 =>
      cases h11
      obtain ⟨t', hle, hnf, hAt⟩ := t0_not_index_00 α
      exact hidx t' hle hnf hAt
    | G_right h12 =>
      cases h12
      obtain ⟨t', hle, hnf, hAt⟩ := t0_not_index_01 α
      exact hidx t' hle hnf hAt
  | F_right h2 =>
    cases h2 with
    | G_left h21 =>
      cases h21
      obtain ⟨t', hle, hnf, hAt⟩ := t0_not_index_10 α
      exact hidx t' hle hnf hAt
    | G_right h22 =>
      cases h22
      obtain ⟨t', hle, hnf, hAt⟩ := t0_not_index_11 α
      exact hidx t' hle hnf hAt

/-- Concrete representative orthogonal TRS `R0` in the family L (all right-hand sides `A`). -/
def R0 (α : Type) : Rules α where
  rG := .A
  r2 := .A
  r3 := .A
  r4 := .A
  r5 := .A
  rG_valid := ⟨.A, .A, .A⟩
  r2_valid := ⟨.A, .A, .A⟩
  r3_valid := ⟨.A, .A, .A⟩
  r4_valid := ⟨.A, .A, .A⟩
  r5_valid := ⟨.A, .A, .A⟩

/-- Explicit non-overlapping verification for the 5 left-hand sides:
    no two distinct rules can unify at the root, and no proper non-variable
    subterm of any LHS can unify with any LHS. -/
theorem lhs_non_overlapping {α : Type} :
    (∀ x y : Term α, Term.G .A .A ≠ .G x .B ∧ Term.G .A .A ≠ .G .B y) ∧
    (∀ x y : Term α, Term.F (.G x .B) .A ≠ .F (.G .B y) .C) ∧
    (∀ x y : Term α, Term.F (.G x .B) .A ≠ .F .B (.G y .B)) ∧
    (∀ x y : Term α, Term.F (.G x .B) .A ≠ .F .D (.G .B y)) ∧
    (∀ x y : Term α, Term.F (.G .B x) .C ≠ .F .B (.G y .B)) ∧
    (∀ x y : Term α, Term.F (.G .B x) .C ≠ .F .D (.G .B y)) ∧
    (∀ x y : Term α, Term.F .B (.G x .B) ≠ .F .D (.G .B y)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y; exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
  · intro x y h; cases h
  · intro x y h; cases h
  · intro x y h; cases h
  · intro x y h; cases h
  · intro x y h; cases h
  · intro x y h; cases h

/-- MAIN THEOREM (Disproof of Part 1 of RTA Open Problem #9):
    For any signature extension `α : Type`, the 5-rule orthogonal TRS family L
    is left-sequential (every left-equivalent orthogonal TRS `R : Rules α` is
    confluent and sequential), yet L is NOT strongly sequential.
    Hence Thatte's 1987 equivalence between left-sequentiality and strong
    sequentiality for constructor systems does NOT extend to general
    orthogonal term rewriting systems. -/
theorem rta_problem_9_part1_disproved (α : Type) :
    (∀ R : Rules α, IsSequential R) ∧ ¬ IsStronglySequential α :=
  ⟨left_sequential_L, not_strongly_sequential_L α⟩

end RTAP9

#print axioms RTAP9.rta_problem_9_part1_disproved
#print axioms RTAP9.confluent_R
#print axioms RTAP9.lhs_non_overlapping

