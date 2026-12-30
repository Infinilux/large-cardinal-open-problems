import Mitchell.AlmostDisjoint

/-! # A copy of the dual quotient P(ω)/Fin among cofinal extender families -/
namespace Mitchell
namespace TailFamilies

def maskSetoid : Setoid Mask where
  r := Equivalent
  iseqv := ⟨Equivalent.refl,Equivalent.symm,Equivalent.trans⟩

abbrev ModFinite := Quotient maskSetoid

def modClass (S : Mask) : ModFinite := Quotient.mk maskSetoid S

def dualAlmost (a b : ModFinite) : Prop :=
  Quotient.liftOn₂ a b (fun S T => AlmostSub T S) (fun _ _ _ _ hS hT =>
    propext ⟨fun h => hT.2.trans (h.trans hS.1),
      fun h => hT.1.trans (h.trans hS.2)⟩)

theorem dualAlmost_mk (S T : Mask) :
    dualAlmost (modClass S) (modClass T) ↔ AlmostSub T S := Iff.rfl

theorem modClass_eq {S T : Mask} : modClass S = modClass T ↔ Equivalent S T :=
  ⟨fun h => Quotient.exact (s := maskSetoid) h,fun h => Quotient.sound (s := maskSetoid) h⟩

/-- Rebase a finite modification to any equivalent original mask. -/
def rebase {S T : Mask} (s : Member S) (h : Equivalent S T) : Member T :=
  ⟨s.mask,s.a,s.equiv.trans ⟨almostSub_even.mpr h.1,almostSub_even.mpr h.2⟩,
    s.absent⟩

theorem Member.cutoff_exists {S : Mask} (s : Member S) :
    ∃ n, ∀ i, n ≤ i → (s.mask i ↔ even S i) := by
  obtain ⟨a,ha⟩ := s.equiv.1
  obtain ⟨b,hb⟩ := s.equiv.2
  exact ⟨max a b,fun i hi => ⟨ha i (Nat.le_trans (Nat.le_max_left ..) hi),
    hb i (Nat.le_trans (Nat.le_max_right ..) hi)⟩⟩

noncomputable def Member.cutoff {S : Mask} (s : Member S) : Nat := s.cutoff_exists.choose

theorem Member.cutoff_spec {S : Mask} (s : Member S) :
    ∀ i, s.cutoff ≤ i → (s.mask i ↔ even S i) := s.cutoff_exists.choose_spec

noncomputable def Member.initialBits {S : Mask} (s : Member S) (n : Nat) : List Bool :=
  open Classical in List.ofFn (fun i : Fin n => decide (s.mask i.val))

noncomputable def Member.code {S : Mask} (s : Member S) : Nat :=
  Slots.cell s.a (Slots.cell s.cutoff (bits (s.initialBits s.cutoff)))

theorem Member.code_injective {S : Mask} : Function.Injective (Member.code (S := S)) := by
  intro s t e
  obtain ⟨ha,hrest⟩ := Slots.cell_inj e
  obtain ⟨hn,hbits⟩ := Slots.cell_inj hrest
  have he := bits_injective hbits
  rw [← hn] at he
  have hm : s.mask = t.mask := by
    funext i
    apply propext
    by_cases h : i < s.cutoff
    · have e' := congrArg (fun l : List Bool => l[i]?) he
      classical
      simp only [Member.initialBits,List.getElem?_ofFn,dite_eq_left h,Option.some.injEq] at e'
      exact ⟨fun hs => of_decide_eq_true (e'.symm.trans (decide_eq_true hs)),
        fun ht => of_decide_eq_true (e'.trans (decide_eq_true ht))⟩
    · exact (s.cutoff_spec _ (by omega)).trans
        ((t.cutoff_spec _ (by omega)).symm)
  cases s
  cases t
  dsimp only at ha hm
  subst_vars
  rfl

theorem member_countable (S : Mask) : AtMostCountable (Member S) :=
  ⟨Member.code,Member.code_injective⟩

end TailFamilies

open V TailFamilies
universe u v

/-- Literal comparison of the grouped finite-support extender codes. -/
def groupedMitchell {lam : V.{u}} (E F : RankExtender lam) : Prop :=
  F.target (E.A.groupedCode E.good)

/-- Domination between *families*: each member of the second family has
at least one Mitchell predecessor in the first. -/
def familyCompare {lam : V.{u}} (A B : RankExtender lam → Prop) : Prop :=
  ∀ t, B t → ∃ s, A s ∧ groupedMitchell s t

namespace I2
variable {j : V.{u} → V.{u}} {M} {κ lam : V.{u}} (H : I2 j M κ lam)

def familyOf (S : Mask) (e : RankExtender lam) : Prop :=
  ∃ s : Member S, H.tailMember s = e

theorem familyOf_nonempty (S : Mask) : ∃ e, H.familyOf S e := by
  obtain ⟨s,_⟩ := member_exists S 0
  exact ⟨H.tailMember s,⟨s,rfl⟩⟩

theorem familyOf_eq {S T : Mask} (h : Equivalent S T) : H.familyOf S = H.familyOf T := by
  funext e
  apply propext
  constructor
  · rintro ⟨s,rfl⟩
    exact ⟨rebase s h,rfl⟩
  · rintro ⟨t,rfl⟩
    exact ⟨rebase t h.symm,rfl⟩

theorem familyOf_shared {S T : Mask} {e f : RankExtender lam}
    (he : H.familyOf S e) (hf : H.familyOf T f)
    (h : e.A.groupedCode e.good = f.A.groupedCode f.good) : Equivalent S T := by
  obtain ⟨s,rfl⟩ := he
  obtain ⟨t,rfl⟩ := hf
  exact H.tail_codes_separate s t h

theorem familyOf_compare (S T : Mask) :
    familyCompare (H.familyOf S) (H.familyOf T) ↔ AlmostSub T S := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hn
    obtain ⟨t,_⟩ := member_exists T 0
    obtain ⟨e,⟨s,rfl⟩,he⟩ := h _ ⟨t,rfl⟩
    exact H.tail_negative hn s t he
  · intro h t ht
    obtain ⟨t',rfl⟩ := ht
    obtain ⟨s,_,hs⟩ := H.tail_positive h t' 0
    exact ⟨_,⟨s,rfl⟩,hs⟩

theorem familyOf_countable (S : Mask) :
    AtMostCountable {e : RankExtender lam // H.familyOf S e} := by
  classical
  obtain ⟨c,hc⟩ := member_countable S
  let pick (e : {e : RankExtender lam // H.familyOf S e}) : Member S :=
    e.property.choose
  have hp (e : {e : RankExtender lam // H.familyOf S e}) :
      H.tailMember (pick e) = e.val := e.property.choose_spec
  exact ⟨fun e => c (pick e),fun x y h =>
    Subtype.ext ((hp x).symm.trans ((congrArg H.tailMember (hc h)).trans (hp y)))⟩

theorem ladder_monotone (a b : Nat) (h : a < b) :
    H.ladder.κ a ∈ᵥ H.ladder.κ b := by
  induction h with
  | refl => exact H.ladder.next a
  | step _ ih => exact (H.ladder.limit _).trans _ (H.ladder.next _) _ ih

/-- A positive comparison holds cofinally high in the source family, in
actual critical ordinals rather than just in the bookkeeping index. -/
theorem familyOf_compare_cofinal (S T : Mask) :
    AlmostSub T S ↔
      ∀ t, H.familyOf T t → ∀ α, α ∈ᵥ lam →
        ∃ s, H.familyOf S s ∧ α ∈ᵥ s.crit ∧ groupedMitchell s t := by
  constructor
  · intro h t ht α hα
    obtain ⟨t',rfl⟩ := ht
    obtain ⟨n,hn⟩ := (H.ladder.union α).mp hα
    obtain ⟨s,hs,hst⟩ := H.tail_positive h t' n
    have hmark := mark_lb s.a
    have hκ := H.ladder_monotone n (mark s.a) (by omega)
    exact ⟨H.tailMember s,⟨s,rfl⟩,
      (H.ladder.limit _).trans _ hκ _ hn,hst⟩
  · intro h
    apply (H.familyOf_compare S T).mp
    intro t ht
    obtain ⟨s,hs,_,hst⟩ := h t ht κ H.below
    exact ⟨s,hs,hst⟩

/-- The family-valued embedding is independent of the choice of mask
representative and distinct quotient classes have disjoint code families. -/
def quotientFamily : ModFinite → (RankExtender lam → Prop) :=
  Quotient.lift H.familyOf (fun _ _ h => H.familyOf_eq h)

theorem quotientFamily_injective : Function.Injective H.quotientFamily := by
  intro a b
  refine Quotient.inductionOn₂ a b (fun S T h => ?_)
  obtain ⟨e,he⟩ := H.familyOf_nonempty S
  have he' : H.familyOf T e := by
    change H.familyOf S = H.familyOf T at h
    rwa [← h]
  exact Quotient.sound (H.familyOf_shared he he' rfl)

theorem quotientFamily_order (a b : ModFinite) :
    familyCompare (H.quotientFamily a) (H.quotientFamily b) ↔ dualAlmost a b :=
  Quotient.inductionOn₂ a b (fun S T => H.familyOf_compare S T)

include H in
/-- Every partial order represented by masks modulo finite is realized
by disjoint cofinal extender families. This is the formal transfer
principle for applying classical universality results such as
Parovičenko's Boolean algebra embedding theorem. -/
theorem family_realize_masks {P : Type v} {r : P → P → Prop}
    (antisymm : ∀ s t, r s t → r t s → s = t)
    (label : P → Mask) (h : ∀ s t, r s t ↔ AlmostSub (label t) (label s)) :
    ∃ F : P → RankExtender lam → Prop, Function.Injective F ∧
      (∀ s, ∃ e, F s e) ∧
      (∀ s t, s ≠ t → ∀ e f, F s e → F t f →
        e.A.groupedCode e.good ≠ f.A.groupedCode f.good) ∧
      ∀ s t, familyCompare (F s) (F t) ↔ r s t := by
  refine ⟨fun s => H.familyOf (label s),?_ ,fun s => H.familyOf_nonempty _,?_ ,?_⟩
  · intro s t he
    change H.familyOf (label s) = H.familyOf (label t) at he
    obtain ⟨e,hes⟩ := H.familyOf_nonempty (label s)
    have het : H.familyOf (label t) e := he ▸ hes
    have eq := H.familyOf_shared hes het rfl
    exact antisymm s t ((h s t).mpr eq.2) ((h t s).mpr eq.1)
  · intro s t hst e f he hf hcode
    have eq := H.familyOf_shared he hf hcode
    exact hst (antisymm s t ((h s t).mpr eq.2) ((h t s).mpr eq.1))
  · exact fun s t => (H.familyOf_compare _ _).trans (h s t).symm

end I2
end Mitchell
