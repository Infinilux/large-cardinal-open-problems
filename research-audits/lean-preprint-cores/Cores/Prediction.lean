import Std

/-!
# The extra zeros in the local Laver recursion

Ordinals and sets here range over codes. "Predicts" is evaluation by
some normal fine measure. The bounded computations in the image are
explicit hypotheses. No prediction at a member of S is assumed.
-/

namespace WSC
open Std
universe u
variable {O : Type u} [LE O] [LT O] [IsLinearOrder O] [LawfulOrderLT O]

def Above (S : O → Prop) (d : O) :=
  ∀ b, b < d → ∃ s, b < s ∧ s < d ∧ S s

def Isolated (S : O → Prop) (k : O) := S k ∧ ¬ Above S k

def First (A : O → Prop) (a : O) := A a ∧ ∀ b, A b → a ≤ b

theorem least (wf : WellFounded (α := O) (· < ·)) (A : O → Prop)
    (ex : ∃ a, A a) : ∃ a, First A a := by
  classical
  obtain ⟨a,h⟩ := ex
  induction a using wf.induction with
  | h a ih =>
    by_cases g : ∃ b, b < a ∧ A b
    · obtain ⟨b,hb,hg⟩ := g
      exact ih b hb hg
    exact ⟨a,h,fun b hb => by
      apply Classical.byContradiction
      intro hn
      exact g ⟨b, (lt_iff_le_and_not_ge).mpr ⟨(le_total.resolve_left hn),hn⟩,hb⟩⟩

theorem many_isolated (wf : WellFounded (α := O) (· < ·))
    {S : O → Prop} {d : O} (cof : Above S d) : Above (Isolated S) d := by
  intro b hb
  obtain ⟨s,⟨lt,hi,hs⟩,fst⟩ := least wf (fun s => b < s ∧ s < d ∧ S s) (cof b hb)
  refine ⟨s,lt,hi,hs,?_⟩
  intro h
  obtain ⟨t,hbt,hts,ht⟩ := h b lt
  exact not_lt_of_ge (fst t ⟨hbt,lt_trans hts hi,ht⟩) hts

structure Rule (O : Type u) [LT O] [LE O] (S : O → Prop) (d : O) where
  X : Type u
  zero : X
  rank : X → O
  meas : O → Prop
  reg : O → Prop
  small : O → X → Prop
  sc : O → O → Prop
  predicts : O → (O → X) → O → X → Prop
  pred_sc : ∀ a f l x, predicts a f l x → sc a l
  local_eval : ∀ a (f g : O → X), (∀ b, b < a → f b = g b) →
    ∀ l x, predicts a f l x ↔ predicts a g l x
  well : X → X → Prop
  pick : ∀ P : X → Prop, (∃ x, P x) → ∃ x, P x ∧ ∀ y, P y → well x y
  zero_small : ∀ l, small l zero
  rank_lt : ∀ k l x, S k → l < k → small l x → rank x < k
  /-- Local-to-global supply by a sufficiently closed ultrapower at k. -/
  extendSC : ∀ a k, a < k → S k → (∀ l, a ≤ l → l < k → reg l → sc a l) → S a

variable {S : O → Prop} {d : O} (R : Rule O S d)

def Active (a : O) := R.meas a ∧ ¬ S a ∧ ¬ Above S a

def Miss (a : O) (f : O → R.X) (l : O) (x : R.X) :=
  a ≤ l ∧ l < d ∧ R.reg l ∧ R.small l x ∧ ¬ R.predicts a f l x

def Chosen (a : O) (f : O → R.X) (x : R.X) :=
  (Active R a ∧ ∃ l, First (fun γ => ∃ y, Miss R a f γ y) l ∧
    Miss R a f l x ∧ ∀ y, Miss R a f l y → R.well x y) ∨
  (x = R.zero ∧ (Active R a → ¬∃ l y, Miss R a f l y))

def Rec (f : O → R.X) := ∀ a, a < d → Chosen R a f (f a)

theorem build (wf : WellFounded (α := O) (· < ·)) : ∃ f, Rec R f := by
  have step (a : O) (f : O → R.X) : ∃ x, Chosen R a f x := by
    by_cases h : Active R a ∧ ∃ l y, Miss R a f l y
    · obtain ⟨l,hl⟩ := least wf _ h.2
      obtain ⟨x,hx,hw⟩ := R.pick _ hl.1
      exact ⟨x,Or.inl ⟨h.1,l,hl,hx,hw⟩⟩
    exact ⟨R.zero,Or.inr ⟨rfl,fun ha he => h ⟨ha,he⟩⟩⟩
  classical
  let cut := fun (a : O) (p : ∀ b, b < a → R.X) (b : O) => if h : b < a then p b h else R.zero
  let op := fun a p => (step a (cut a p)).choose
  let f := wf.fix op
  refine ⟨f,?_⟩
  intro a _
  let g := cut a (fun b _ => f b)
  have he : f a = (step a g).choose := WellFounded.fix_eq _ _ _
  have hm : Miss R a f = Miss R a g := by
    funext l x
    unfold Miss
    rw [R.local_eval a f g (fun b hb => by simp [g,cut,hb])]
  rw [he]
  unfold Chosen
  rw [hm]
  exact (step a g).choose_spec

omit [IsLinearOrder O] [LawfulOrderLT O] in
theorem zeros {f} (h : Rec R f) {a} (ha : a < d)
    (ineligible : ¬ Active R a) : f a = R.zero := by
  rcases h a ha with e|e
  · exact False.elim (ineligible e.1)
  · exact e.1

theorem bounded {f} (h : Rec R f) {k} (hk : k < d) (sk : S k) :
    ∀ a, a < k → R.rank (f a) < k := by
  intro a ha
  rcases h a (lt_trans ha hk) with ⟨act,l,first,miss,_⟩|⟨z,_⟩
  · apply R.rank_lt k l _ sk _ miss.2.2.2.1
    apply Classical.byContradiction
    intro hn
    apply act.2.1
    apply R.extendSC a k ha sk
    intro t ht tk reg
    apply Classical.byContradiction
    intro fail
    have at_t : Miss R a f t R.zero :=
      ⟨ht,lt_trans tk hk,reg,R.zero_small _,fun p => fail (R.pred_sc _ _ _ _ p)⟩
    exact hn (lt_of_le_of_lt (first.2 t ⟨_,at_t⟩) tk)
  · rw [z]
    exact R.rank_lt _ _ _ sk ha (R.zero_small _)

end WSC

namespace WSC
open Std
universe u
variable {O : Type u} [LE O] [LT O] [IsLinearOrder O] [LawfulOrderLT O]
variable {S : O → Prop} {d : O} {R : Rule O S d}

/-- Fix a sufficiently large regular θ. The index J runs only over
*actual* normal fine measures on P_k θ. Inside measures are also
members of J by θ-closure and |P_k θ| = θ. The height bound is the
internal cardinal estimate ≤ k^θ below the inaccessible j(k).
The small-degree agreement refers to the bounded quotient for f. -/
structure Projections (R : Rule O S d) (f : O → R.X) (k η : O) where
  J : Type u
  one : J
  height : J → O
  imgS : J → O → Prop
  agree : ∀ i b, b < k → (imgS i b ↔ S b)
  inM : J → J → Prop
  internal : ∀ i, imgS i k → ∃ m, inM i m
  compute : J → J → O
  same : ∀ i m, inM i m → compute i m = height m
  bound : ∀ i m, inM i m → compute i m < height i
  value : J → R.X
  bad : J → O → R.X → Prop
  agree_bad : ∀ i γ x, γ ≤ η → (bad i γ x ↔ Miss R k f γ x)
  /-- Image of the recursive clause. Measurability of k in M comes
  from θ-closure. The extra zeros have to be excluded by the caller. -/
  step : ∀ i, Rec R f → (¬imgS i k) → (¬Above (imgS i) k) →
    (∃ γ y, bad i γ y) → ∃ γ, First (fun l => ∃ y, bad i l y) γ ∧ bad i γ (value i)
  factor : J → O → R.X → R.X
  proj : ∀ i γ, k ≤ γ → γ ≤ η → R.reg γ →
    ∃ x, R.predicts k f γ x ∧ factor i γ x = value i
  pull : ∀ i γ x, k ≤ γ → γ ≤ η → R.reg γ → R.small γ (factor i γ x) → R.small γ x
  fixes : ∀ i γ x, k ≤ γ → γ ≤ η → R.reg γ → R.small γ x → factor i γ x = x

theorem anticipate (wf : WellFounded (α := O) (· < ·)) {f} (recF : Rec R f)
    {k η} (iso : Isolated S k) (P : Projections R f k η)
    (ge : k ≤ η) (lt : η < d) (hr : R.reg η) {x} (hx : R.small η x) :
    R.predicts k f η x := by
  apply Classical.byContradiction
  intro fail
  have miss : Miss R k f η x := ⟨ge,lt,hr,hx,fail⟩
  obtain ⟨_,⟨i,rfl⟩,min⟩ := least wf (fun h => ∃ i, P.height i = h) ⟨_,P.one,rfl⟩
  have out : ¬P.imgS i k := by
    intro inside
    obtain ⟨m,hm⟩ := P.internal _ inside
    have strict := P.bound i m hm
    rw [P.same i m hm] at strict
    exact not_lt_of_ge (min _ ⟨m,rfl⟩) strict
  have isolated : ¬Above (P.imgS i) k := by
    intro h
    apply iso.2
    intro b hb
    obtain ⟨s,gt,lo,hs⟩ := h b hb
    exact ⟨s,gt,lo,(P.agree i s lo).mp hs⟩
  have bad := (P.agree_bad i η x (le_refl _)).mpr miss
  obtain ⟨γ,first,chosen⟩ := P.step i recF out isolated ⟨η,x,bad⟩
  have hγη := first.2 _ ⟨x,bad⟩
  obtain ⟨hk,_,reg,small,nopred⟩ := (P.agree_bad i γ _ hγη).mp chosen
  obtain ⟨y,hy,eq⟩ := P.proj i γ hk hγη reg
  rw [← eq] at small nopred
  have sm := P.pull i γ y hk hγη reg small
  rw [P.fixes i γ y hk hγη reg sm] at nopred
  exact nopred hy

def Local (R : Rule O S d) (f : O → R.X) :=
  Rec R f ∧ (∀ a, a < d → (¬ Active R a) → f a = R.zero) ∧
  (∀ k, k < d → S k → ∀ a, a < k → R.rank (f a) < k) ∧
  ∀ k η x, Isolated S k → k ≤ η → η < d → R.reg η → R.small η x → R.predicts k f η x

theorem local_laver (R : Rule O S d) (wf : WellFounded (α := O) (· < ·))
    (supply : ∀ f, Rec R f → ∀ k η, Isolated S k → k ≤ η → η < d → R.reg η →
      Nonempty (Projections R f k η)) :
    ∃ f, Local R f := by
  obtain ⟨f,h⟩ := build R wf
  refine ⟨f,h,fun _ ha hn => zeros R h ha hn,fun _ hk sk => bounded R h hk sk,?_⟩
  intro k η x iso ge lt hr hx
  obtain ⟨P⟩ := supply f h k η iso ge lt hr
  exact anticipate wf h iso P ge lt hr hx

end WSC
