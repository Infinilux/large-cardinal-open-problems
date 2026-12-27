import KYPriorEastonGroupAction
import KYPriorEastonRowAction

set_option maxHeartbeats 400000
set_option Elab.async false

/-! The exact native action satisfies the literal row-action interface used
by the concrete no-choice argument; this is not an extra premise. -/
namespace KYGroundModel.PriorEastonPresentation
open KYForcingNames GroundDischarge
open KYGroundModel.PriorEastonGroup
open KYGroundModel.PriorEastonGroupAction
open KYGroundModel.PriorEastonRowAction
open KYGroundModel.PriorEastonForcingCodes
universe u
variable {P : Type u} {C : CodedGround P} {M : GroundModelZF C}
variable (S : System C M) (X : PosetPool S)

noncomputable def exactLiteralAction :
    letI := actualMulAction S X
    LiteralAction C M (group S) (Q:=X.Q) S.A S.Ω S.L S.R := by
  letI := actualMulAction S X
  refine ⟨groupCode S,group_condition S,group_rows S,?_,nativeAction_spec S X⟩
  intro g hg hr
  obtain ⟨x,hx⟩ := groupCode_surjective S ((S.pool g).2 ⟨hg,hr⟩)
  exact ⟨x,Subtype.ext hx⟩

#print axioms exactLiteralAction

end KYGroundModel.PriorEastonPresentation
