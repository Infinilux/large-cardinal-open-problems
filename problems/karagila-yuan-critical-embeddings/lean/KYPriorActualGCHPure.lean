import KYPriorActualQ41Pure
import KYPriorGCHTailNoSquare
import KYPriorEastonConditionSize

/-! With internal GCH, the exact pure target is realized by the actual
symmetric extension of an ordinary external head generic. The high
generic is constructed internally and is not a premise. -/
namespace KYGroundModel.PriorEastonPresentation
open Set KYForcingNames GroundDischarge
open KaragilaYuan.InternalLos
open PriorEastonGroup PriorEastonGroupAction PriorEastonForcingCodes PriorEastonStages
open PriorDenseDescent PriorEastonSize
open KYGroundModel.ForcingTransfer (Presentation)
open KYGroundModel.PriorGroundUltrapower (GroundWellOrdering)
open KYGroundModel.UltrapowerSentence (NormalOn)
open KYGroundModel.GlobalUltrapowerSentence
open KaragilaYuan.GroundUltrapower.Actual.PosetPresentation (actualWSet)
open scoped Classical

universe u
variable {P : Type u} {C : CodedGround P} {M : GroundModelZF C}
variable (S : System C M) (X : PosetPool S)

set_option maxHeartbeats 850000 in
theorem prior_actual_realizes_PhiKY_of_internal_GCH
    (AC : GroundWellOrdering C) {U : GroundType C}
    (hU : NormalOn C S.K U) (hK : Inaccessible C S.Ω S.K)
    {Θ B Pw G : GroundType C}
    (hΘ : SuccCard C B S.K Θ) (hPw : InternalPower C S.K Pw) (hG : Bij C G Θ Pw)
    (F : Set (Typed X.Q.val)) (gF : ExternalF C X.Q F) :
    letI := actualMulAction S X
    ∃ A : Presentation (Typed X.Q.val) (group S),
      A.carrier=C.ground ∧ A.enc=code (Q:=X.Q.val) ∧ A.chain=chain S ∧
      ZFSyntax.WModelOfZF (@BoundedUltrapower.Mem (actualWSet A F)) ∧
      realize (GroundMem (C:=GlobalNativeCharts.carrier A.codeGround.arena A.chain F))
        (PhiKY false) Axioms.emptyEnv := by
  let := actualMulAction S X
  obtain ⟨qc,hqc⟩ := actual_prior_easton_conditions_inject M AC S.exactOmega hK S.stages X.exactPool
  obtain ⟨J,trace,gJ,htrace⟩ :=
    actual_prior_owned_high_generic_of_GCH M AC S.exactOmega hK.1 hU hK.2.1
      S.stages X.exactPool hΘ hPw hG qc hqc
  exact prior_actual_Q41_realizes_PhiKY S X AC hU hK F J gF gJ trace htrace

#print axioms prior_actual_realizes_PhiKY_of_internal_GCH
end KYGroundModel.PriorEastonPresentation
