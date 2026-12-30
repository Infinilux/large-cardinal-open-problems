import KYPortableStageClub
import KYSyntacticLiteralEastonStagePacks
import KYPortableCohenFreshPool
import KYSyntacticLeastOwnedOrdinal

/-! The actual cofinal set of non-Mahlo inaccessible stages used by
the paper, from the unboundedness of inaccessible stages. A least
inaccessible above x has an internally owned club disjoint from
the inaccessibles: the final segment strictly above x. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston
open InternalLos InternalZF
open KYGroundModel ZFSyntax GroundDischarge GroundHS
open UltrapowerSentence (boundedAll boundedEx)
open CriticalSentenceParts (emptyAt)
open PriorEastonStages (unboundedInAt limitAt clubAt mahloAt inaccessibleAt activeAt regularAt cardAt)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 230000
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)


def IsInaccessible (ω a : A) : Prop :=
  realize R (inaccessibleAt 0 1) (![ω,a] : Fin 2 → A)

theorem inaccessible_initial {ω a : A} (h : IsInaccessible R ω a) :
    R ω a ∧ CodedInitial R M a ∧ CodedStrongLimit R M a := by
  let ρ : Fin 2 → A := ![ω,a]
  have hI : realize R (cardAt 1) ρ := h.2.1.1
  have hL : realize R (PriorEastonStages.strongLimitAt 1) ρ := h.2.2
  exact ⟨h.1,(realize_cardAt_internal R M 1 ρ).1 hI,strongLimit_of_formula R M 1 ρ hL⟩

theorem tail_is_club {ω a x : A} (hω : ω=InternalOmega.omega R M)
    (ha : IsInaccessible R ω a) (hx : R x a) :
    ∃ S, ClosedUnbounded R S a ∧ ∀ y, R y S ↔ R y a ∧ R x y := by
  simp only [hω] at ha
  obtain ⟨hωa,haC,_⟩ := inaccessible_initial R M ha
  let d : Def R (R x) := ⟨1,.mem 1 0,fun _ => x,fun _ => Iff.rfl⟩
  let S := sep R M a d
  have hS : ∀ y, R y S ↔ R y a ∧ R x y := mem_sep R M a d
  refine ⟨S,⟨fun y hy => ((hS y).1 hy).1,?_,?_⟩,hS⟩
  · intro y hy
    have maxBoth : ∃ t, R t a ∧ (x=t ∨ R x t) ∧ (y=t ∨ R y t) := by
      rcases haC.1.2 x y hx hy with e|h|h
      · exact ⟨y,hy,.inl e,.inl rfl⟩
      · exact ⟨y,hy,.inr h,.inl rfl⟩
      · exact ⟨x,hx,.inl rfl,.inr h⟩
    obtain ⟨t,ht,hxt,hyt⟩ := maxBoth
    let β := InternalOmega.succ R M t
    have hb := PortableCohen.internal_initial_succ_closed R M haC hωa ht
    exact ⟨β,(hS β).2 ⟨hb,(InternalOmega.mem_succ R M _ _).2 hxt⟩,
      (InternalOmega.mem_succ R M _ _).2 hyt,hb⟩
  · rintro γ hγ ⟨⟨⟨z,hz⟩,_⟩,hU⟩
    obtain ⟨y,hyS,_,hyγ⟩ := hU z hz
    exact (hS γ).2 ⟨hγ,(CodedOrdinal.member R M haC.1 hγ).1 x y ((hS y).1 hyS).2 hyγ⟩


end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston
