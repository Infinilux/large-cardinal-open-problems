import KYPriorGCHTailNoSquare
import KYPriorEastonConditionSize

set_option maxHeartbeats 900000
set_option Elab.async false

/-! The literal target-tail generic is constructed in the actual prior
ground from only local native GCH and the normal measure setup. -/
namespace KYGroundModel.PriorDenseDescent

open GroundDischarge
open PriorGroundUltrapower (GroundWellOrdering)
open PriorEastonTransport
open PriorEastonStages (Inaccessible SuccCard InternalPower Bij)
open PriorEastonAssembly (StageData bits)
open PriorEastonConditions (Condition)
open PriorEastonForcingCodes (Typed code ExternalF)
open PriorEastonSize (actual_prior_easton_conditions_inject)
open UltrapowerSentence (NormalOn)

universe u
variable {P : Type u} {C : CodedGround P} (M : GroundModelZF C)
variable {K Ω U : GroundType C} (AC : GroundWellOrdering C)
variable (hΩ : Ω.val = KYFinalRank.ωSet) (hΩK : Ω.val ∈ K.val) (hU : NormalOn C K U)
local notation "V₁" => liftedGround M AC hΩ hΩK hU

/-- The original native Easton forcing has the required ground size
bound by inaccessibility. Together with local native GCH at κ, this
builds an actual prior-owned filter meeting every target high dense
trace. No high generic, cardinality estimate, or square is supplied. -/
theorem actual_prior_owned_high_generic_native (hK : Inaccessible C Ω K)
    {A L R Q Θ B Pw G : GroundType C} (hStages : StageData C Ω K A L R)
    (hQ : ∀ p : GroundType C, p.val ∈ Q.val ↔ Condition C p A Ω L (bits C M) R)
    (hΘ : SuccCard C B K Θ) (hPw : InternalPower C K Pw) (hG : Bij C G Θ Pw) :
    let H := actualHighPool M AC hΩ hΩK hU hK.2.1.1.1 Q
    ∃ D : Set (Typed H.val), ∃ S : GroundType C, ExternalF V₁ H D ∧
      ∀ p : Typed H.val, code p ∈ S.val ↔ p ∈ D := by
  obtain ⟨qcode,hqc⟩ := actual_prior_easton_conditions_inject M AC hΩ hK hStages hQ
  exact actual_prior_owned_high_generic_of_GCH M AC hΩ hΩK hU hK.2.1 hStages hQ hΘ hPw hG qcode hqc

#print axioms actual_prior_owned_high_generic_native
end KYGroundModel.PriorDenseDescent
