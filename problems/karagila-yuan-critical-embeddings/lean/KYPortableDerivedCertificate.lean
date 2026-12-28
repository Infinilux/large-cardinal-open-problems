import KYPortableDerivedFactor
import KYPortablePositiveCertificate

/-! Exact positive candidate from the derived measure of the same
amenable lift: every bounded chart is internally well-founded in the
symmetric model. The only choice is the actual pure U-choice clause. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF.PortableGroundUltrapower
open InternalLos InternalSeed KYGroundModel ZFSyntax
open KYGroundModel.PortableMeasure (CompleteMeasure edge)
open KYGroundModel.UltrapowerChoiceSentence (choiceAt)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1000000
universe u v
variable {A : Type u} {B : Type v} (R : A → A → Prop) (M : WModelOfZF R)
variable (S : B → B → Prop) (N : WModelOfZF S) (e : EndExtension S R) (j : A → B)

include N in
theorem candidate_of_amenable_seed_lift {K U : A} (hU : CompleteMeasure R M K U)
    (elem : Elementary R S j) (σ : B) (inside : S σ (j K))
    (seed : ∀ a, R a U ↔ sub R a K ∧ S σ (j a))
    (images : ∀ D : A, ∃ L, ∀ f g, edge R M L f g ↔ R f D ∧ g=e.map (j f))
    (choice : realize R (choiceAt 0 1) (![K,U] : Fin 2 → A)) :
    PortableCandidate.Certificate R M K U := by
  apply candidate_certificate_from_ownedWF_and_UChoice R M hU
  · intro T C
    exact derived_seed_bounded_wf R M S N e j hU C elem σ inside seed (images C.raw)
  · exact (PortableCandidate.realize_choiceFor R M 0 1 ![K,U]).1 choice

#print axioms candidate_of_amenable_seed_lift
end KaragilaYuan.SyntacticForcingModel.InternalZF.PortableGroundUltrapower
