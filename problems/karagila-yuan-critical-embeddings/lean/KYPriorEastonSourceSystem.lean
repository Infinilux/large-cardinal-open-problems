import KYPriorEastonGroupAction

set_option maxHeartbeats 550000
set_option Elab.async false

/-! Direct construction of the actual source system and exact condition
pool from intrinsic inaccessible stage data. No typed source presentation
or any collection of arbitrary ambient codes is assumed. -/
namespace KYGroundModel.PriorEastonPresentation
open KYForcingNames GroundDischarge
open KYGroundModel.PriorEastonGroup
open KYGroundModel.PriorEastonGroupAction
open KYGroundModel.PriorEastonAssembly (bits zero actual_stage_data stage_bounds empty_condition)
open KYGroundModel.PriorEastonStages
universe u
variable {P : Type u} {C : CodedGround P} (M : GroundModelZF C)
variable (Ω K : GroundType C) (hΩ : Ω.val=KYFinalRank.ωSet)

include hΩ in
theorem exists_native_system_of_inaccessible (hK : Inaccessible C Ω K) :
    ∃ S : System C M, ∃ X : PosetPool S, S.Ω=Ω ∧ S.K=K ∧ (∅ : ZFSet.{u})∈X.Q.val := by
  obtain ⟨A,L,R,hS⟩ := actual_stage_data C (M:=M) Ω K hK
  obtain ⟨Q,hQ⟩ := PriorEastonConditions.exists_pool C (M:=M) A Ω L (bits C M) R K
    (stage_bounds C hK.2.1.1.1 hS)
  obtain ⟨B,hB⟩ := PriorEastonRows.exists_pool C (M:=M) Q A Ω L (zero C M)
  let S : System C M := ⟨Ω,K,A,L,R,B,hΩ,hK.2.1.1.1,hS,
    fun g => (hB g).trans (and_congr (hQ g) Iff.rfl)⟩
  let X : PosetPool S := ⟨Q,hQ⟩
  exact ⟨S,X,rfl,rfl,(hQ (zero C M)).2 (empty_condition C (M:=M) hΩ hS)⟩

#print axioms exists_native_system_of_inaccessible

end KYGroundModel.PriorEastonPresentation
