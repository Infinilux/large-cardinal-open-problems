import KYSyntacticHartogs
import KYSyntacticCodedGraphTransport
import KYSyntacticRankedCollection

/-! The old and inner κ⁺ are literally the same once the inner model
contains every old κ-small set of its own points. No assumption
that the inner model contains the old normal measure is used. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF
open InternalLos KYGroundModel GroundDischarge GroundHS ZFSyntax
open KYGroundModel.PortableMeasure (Graph)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 360000

universe u v
variable {A : Type u} {B : Type v} (R : A → A → Prop) (M : WModelOfZF R)
variable (S : B → B → Prop) (e : EndExtension R S) (N : WModelOfZF S)

/-- Literal equality, not merely equal cofinality or an external
cardinal comparison. Both cardinal claims use actual model-owned
ordinals and actual model-owned graphs. -/
theorem EndExtension.codedSuccessorCard_identified
    {k : A} {bound θ : B} (hOld : CodedSuccessorCard S N bound (e.map k) θ)
    (ownsSmall : ∀ X : B, (∀ p, S p X → ∃ z : A, e.map z=p) →
      (∃ F, CodedInjection S N X (e.map k) F) → ∃ z : A, e.map z=X) :
    ∃ bound₀ θ₀ : A, CodedSuccessorCard R M bound₀ k θ₀ ∧ e.map θ₀=θ := by
  have hθ := hOld.2.1.1
  have hk := e.codedOrdinal_reflect R S (CodedOrdinal.member S N hθ hOld.2.2.1)
  obtain ⟨bound₀,θ₀,hInner⟩ := exists_coded_successor_cardinal R M hk
  have hθ₀ := e.codedOrdinal_map R S hInner.2.1.1
  refine ⟨bound₀,θ₀,hInner,?_⟩
  rcases CodedOrdinal.compare S N hθ hθ₀ with he|hLt|hGt
  · exact he.symm
  · obtain ⟨δ,hδ,hEq⟩ := e.lift_member θ₀ θ hLt
    obtain ⟨F,hF⟩ := smallness_below_coded_successor R M hInner hδ
    have hInj := e.codedInjection_map R M S N hF
    exact (CodedInitial.no_injection_to_member S N hOld.2.1 hOld.2.2.1
      ⟨e.map F,hEq ▸ hInj⟩).elim
  · obtain ⟨F,hF⟩ := smallness_below_coded_successor S N hOld hGt
    obtain ⟨G,_,hG⟩ := e.coded_injection_of_small_sets R M S N ownsSmall hF ⟨F,hF⟩
    exact (CodedInitial.no_injection_to_member R M hInner.2.1 hInner.2.2.1 ⟨G,hG⟩).elim

#print axioms EndExtension.codedSuccessorCard_identified
end KaragilaYuan.SyntacticForcingModel.InternalZF
