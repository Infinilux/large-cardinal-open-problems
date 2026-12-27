import KYPriorActualQ41Global
import KYPriorGCHTailNative

set_option maxHeartbeats 1000000
set_option Elab.async false

/-! The actual proper-prior Easton Q4.1 construction with no supplied
tail generic: the tail filter is built in the prior ground using its
local native GCH. The ordinary head generic remains external. -/

namespace KYGroundModel.PriorEastonPresentation
open Set KYForcingNames GroundDischarge GroundHS GroundForcing
open KaragilaYuan.InternalLos
open KYGroundModel.PriorEastonGroup KYGroundModel.PriorEastonGroupAction
open KYGroundModel.PriorEastonForcingCodes KYGroundModel.PriorEastonStages
open KYGroundModel.PriorEastonTransport KYGroundModel.PriorGenericTransport
open KYGroundModel.ForcingTransfer (Presentation)
open KYGroundModel.ForcingTransfer.RelativeSeed (literalEnumerate literalEnumerate_exact)
open KYGroundModel.BoundedUltrapower KYGroundModel.Positive KYGroundModel.WBaseClosure
open UniformSupportChoice.ActualNameBridge (WCountablyComplete)
open KYFinalRank
open scoped FirstOrder Classical
open KYGroundModel.PriorGroundUltrapower (GroundWellOrdering)
open KYGroundModel.UltrapowerSentence (NormalOn)
open KaragilaYuan.GroundUltrapower.Actual.PosetPresentation (OrdinaryGeneric actualWSet)

universe u
variable {P : Type u} {C : CodedGround P} {M : GroundModelZF C}

variable (S : System C M) (X : PosetPool S)
variable (AC : GroundWellOrdering C) {U : GroundType C}
variable (hU : NormalOn C S.K U) (hK : Inaccessible C S.Ω S.K)
local notation "HEAD" => Typed X.Q.val

include AC hU hK in
theorem prior_actual_Q41_global_of_native_GCH
    {Θ B Pw G : GroundType C} (hΘ : SuccCard C B S.K Θ)
    (hPw : InternalPower C S.K Pw) (hG : Bij C G Θ Pw)
    (F : Set HEAD) (gF : ExternalF C X.Q F) :
    letI := actualMulAction S X
    ∃ A : Presentation HEAD (group S),
      A.carrier=C.ground ∧ A.enc=code (Q:=X.Q.val) ∧ A.chain=chain S ∧
      ∃ _ordF : OrdinaryGeneric A F,
      let W := actualWSet A F
      ZFSyntax.WModelOfZF (@Mem W) ∧
      (∃ K₀ U₀ : W, K₀.val=S.K.val ∧
        ∃ N : Set ZFSet.{u}, TransitivePart N ∧ N⊆W ∧
          ZFSyntax.WModelOfZF (fun a b : N => a.val∈b.val) ∧
          ∃ e : W ↪ₑ[memLanguage] N,
            PriorGlobalCriticalAt A F S.K.val N e ∧
            ((e K₀).val.IsOrdinal ∧ K₀.val∈(e K₀).val) ∧
            (∀ d : W, ∃ target graph : W, target.val=(e d).val ∧
              ∀ z, z∈graph.val ↔ ∃ a : W, a.val∈d.val ∧ z=ZFSet.pair a.val (e a).val) ∧
            GlobalUltrapowerLineage (literalEnumerate K₀.val) K₀ U₀ N e ∧
            ActualInternalUltrafilter K₀ U₀ ∧
            WCountablyComplete A.codeGround.arena A.chain F natSet U₀ ∧
            ¬ RelativeCountablyClosed W N) ∧
      ∀ (N : Set ZFSet.{u}) (e : W ↪ₑ[memLanguage] N),
        PriorIsActualGlobalUltrapower A F N e → PriorGlobalCriticalAt A F S.K.val N e →
        ¬ RelativeCountablyClosed W N := by
  obtain ⟨J,trace,gJ,htrace⟩ := PriorDenseDescent.actual_prior_owned_high_generic_native
    M AC S.exactOmega hK.1 hU hK S.stages X.exactPool hΘ hPw hG
  exact prior_actual_Q41_global S X AC hU hK F J gF gJ trace htrace

#print axioms prior_actual_Q41_global_of_native_GCH
end KYGroundModel.PriorEastonPresentation
