import KYPriorGCHTailGeneric
import KYPriorNativeSquare

set_option maxHeartbeats 900000
set_option Elab.async false

namespace KYGroundModel.PriorDenseDescent

open GroundDischarge
open PriorGroundUltrapower (GroundWellOrdering)
open PriorEastonTransport
open PriorEastonStages (Regular SuccCard InternalPower Bij)
open PriorEastonAssembly (StageData bits)
open PriorEastonConditions (Condition)
open PriorInternalInjection (Injection)
open PriorEastonForcingCodes (Typed code ExternalF)
open PriorOrdinalSquare (infinite_initial_square)
open ActualPriorGroundCollapse (relativeJ_fixes_below)
open UltrapowerSentence (NormalOn)

universe u
variable {P : Type u} {C : CodedGround P} (M : GroundModelZF C)
variable {K Ω U : GroundType C} (AC : GroundWellOrdering C)
variable (hΩ : Ω.val = KYFinalRank.ωSet) (hΩK : Ω.val ∈ K.val) (hU : NormalOn C K U)
local notation "V₁" => liftedGround M AC hΩ hΩK hU
local notation "Z₁" => liftedZF M AC hΩ hΩK hU
local notation "J" => j M AC hΩ hΩK hU

/-- The literal tail generic lies in the prior ground under its
local native GCH and original condition cardinality bound.
No square premise, external generic for the tail, or external
table ownership is used. -/
theorem actual_prior_owned_high_generic_of_GCH (hK : Regular C K)
    {A L R Q Θ B Pw G : GroundType C} (hStages : StageData C Ω K A L R)
    (hQ : ∀ p : GroundType C, p.val ∈ Q.val ↔ Condition C p A Ω L (bits C M) R)
    (hΘ : SuccCard C B K Θ) (hPw : InternalPower C K Pw) (hG : Bij C G Θ Pw)
    (qcode : GroundType C) (hqc : Injection C qcode Q K) :
    let H := actualHighPool M AC hΩ hΩK hU hK.1.1 Q
    ∃ D : Set (Typed H.val), ∃ S : GroundType C, ExternalF V₁ H D ∧
      ∀ p : Typed H.val, code p ∈ S.val ↔ p ∈ D := by
  obtain ⟨sq,hsq⟩ := infinite_initial_square M Ω hΩ K hK.1 (hK.1.1.subset_of_mem hΩK)
  exact actual_prior_owned_high_generic_of_internal_GCH M AC hΩ hΩK hU hK hStages hQ hΘ hPw hG
    qcode sq hqc hsq (by
      intro a ha _
      have hT := PriorEastonAssembly.stage_data_transfer C M AC hΩ hΩK hU A L R hStages
      have active := ((hT.active a).1 ha).2.1
      have hω : (J Ω).val = KYFinalRank.ωSet :=
        (relativeJ_fixes_below AC hΩ hΩK hU hK.1.1 Ω hΩK).trans hΩ
      exact infinite_initial_square Z₁ (J Ω) hω a active.2.1.1 (active.2.1.1.1.subset_of_mem active.1))

#print axioms actual_prior_owned_high_generic_of_GCH
end KYGroundModel.PriorDenseDescent
