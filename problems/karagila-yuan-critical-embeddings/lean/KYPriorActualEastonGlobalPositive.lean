import KYPriorEastonFactoredModels
import KYPriorRetypedGlobalPositive
import KYPriorReindexedProjection

set_option maxHeartbeats 850000
set_option Elab.async false
set_option linter.style.haveILetI false
set_option quotPrecheck false

/-! The positive global Q4.1 conclusion for the genuine prior Easton system
with its ordinary head and source-trace-owned high generic filters supplied.
No additional presentation, amenability or choice assumptions occur. -/
namespace KYGroundModel.PriorEastonPresentation
open Set KYForcingNames GroundDischarge GroundForcing GroundHS
open KaragilaYuan.InternalLos
open KYGroundModel.PriorEastonGroup
open KYGroundModel.PriorEastonGroupAction
open KYGroundModel.PriorEastonForcingCodes
open KYGroundModel.PriorEastonStages
open KYGroundModel.PriorEastonTransport
open KYGroundModel.PriorGenericTransport
open KYGroundModel.PriorProductGeneric (actual_prior_product_externalF)
open KYGroundModel.ForcingTransfer (Presentation Transport pullbackAction)
open KYGroundModel.ForcingTransfer.RelativeSeed
open KYGroundModel.BoundedUltrapower KYGroundModel.Positive KYGroundModel.WBaseClosure
open UniformSupportChoice.ActualNameBridge (WCountablyComplete)
open KYFinalRank
open scoped FirstOrder Classical
open KYGroundModel.PriorGroundUltrapower (GroundWellOrdering)
open KYGroundModel.UltrapowerSentence (NormalOn)
open KaragilaYuan.GroundUltrapower.Actual.PosetPresentation (OrdinaryGeneric actualWSet)
universe u v
variable {P : Type u} {C : CodedGround P} {M : GroundModelZF C}

variable (S : System C M) (X : PosetPool S)
variable (AC : GroundWellOrdering C) (hΩK : S.Ω.val∈S.K.val) {U : GroundType C}
variable (hU : NormalOn C S.K U) (hK : Regular C S.K)

local notation "V₁" => liftedGround M AC S.exactOmega hΩK hU
local notation "Z₁" => liftedZF M AC S.exactOmega hΩK hU
local notation "Δ" => j M AC S.exactOmega hΩK hU
local notation "S₁" => liftedSystem S X AC hΩK hU hK
local notation "X₁" => liftedPoset S X AC hΩK hU hK
local notation "HIGH" => actualHighPool M AC S.exactOmega hΩK hU hK.1.1 X.Q
local notation "HEAD" => Typed X.Q.val
local notation "TAIL" => Typed (HIGH).val

set_option maxHeartbeats 1700000 in
theorem prior_actual_easton_global_positive
    (F : Set HEAD) (J : Set TAIL)
    (gF : ExternalF C X.Q F) (gJ : ExternalF (V₁) (HIGH) J)
    (trace : GroundType C) (htrace : ∀ t : TAIL, code t∈trace.val ↔ t∈J) :
    letI := actualMulAction S X
    ∃ A : Presentation HEAD (group S),
      A.carrier=C.ground ∧ A.enc=code (Q:=X.Q.val) ∧ A.chain=chain S ∧
      ∃ _ordF : OrdinaryGeneric A F,
      let W := actualWSet A F
      ZFSyntax.WModelOfZF (@Mem W) ∧
      ∃ K₀ U₀ : W, K₀.val = S.K.val ∧
      ∃ N : Set ZFSet.{u}, TransitivePart N ∧
        ZFSyntax.WModelOfZF (fun a b : N => a.val ∈ b.val) ∧
        ∃ emb : W ↪ₑ[memLanguage] N,
          (∀ x : W, x.val ∈ K₀.val → (emb x).val = x.val) ∧
          ((emb K₀).val.IsOrdinal ∧ K₀.val ∈ (emb K₀).val ∧ (emb K₀).val ≠ K₀.val) ∧
          (∀ d : W, ∃ target graph : W, target.val = (emb d).val ∧
            ∀ z, z ∈ graph.val ↔ ∃ a : W, a.val ∈ d.val ∧ z = ZFSet.pair a.val (emb a).val) ∧
          GlobalUltrapowerLineage (literalEnumerate K₀.val) K₀ U₀ N emb ∧
          ActualInternalUltrafilter K₀ U₀ ∧ WCountablyComplete A.codeGround.arena A.chain F KYFinalRank.natSet U₀ := by
  letI := actualMulAction S X
  letI := actualMulAction S₁ X₁
  obtain ⟨e,A,B,hA,hB,p₀,r₁,T,factor,ordF,ordFJ,hJ,hp,_,_,fixA,fixB,
    chainA,_,encA,encB,hu,tagA,tagB,gcode,hAct,hMap,zfA,_,_⟩ :=
    factored_elementary_models_diagonal S X AC hΩK hU hK F J gF gJ trace htrace
  letI := pullbackAction (K:=group S₁) e
  let ι := nativeGroupHom S X AC hΩK hU hK
  have groupMapped (g : group S) :
      T.map (A.context.supports.groupCode g)=B.context.supports.groupCode (ι g) :=
    Subtype.ext ((hMap _).trans (gcode g))
  have diagonal (g : group S) (q : HEAD × TAIL) : ι g • q = (g • q.1,q.2) :=
    hAct g q.1 q.2
  obtain ⟨L,hL,hExact⟩ := prior_owned_projection_reindexed AC S.exactOmega hΩK hU hK.1.1
    X.Q trace e hu J htrace A B hA encA (congrFun encB)
  have hChain : Antitone A.chain := chainA.symm ▸ chain_antitone S
  have hNorm : ∀ n, (A.chain n).Normal := chainA.symm ▸ chain_normal S
  obtain ⟨U₀,_,N,hN,hZF,emb,fix,move,restricts,lineage,ultra,cc⟩ :=
    prior_global_positive_retyped AC S.exactOmega hΩK hU T hA hB hMap r₁ factor F J hJ ordF ordFJ
      p₀ hp fixA fixB hK.1.1 zfA ι L hL hExact groupMapped diagonal tagB tagA hChain hNorm
  exact ⟨A,hA,encA,chainA,ordF,zfA,checkValue A F p₀ hp fixA (retype hA.symm S.K),U₀,rfl,
    N,hN,hZF,emb,fix,move,restricts,lineage,ultra,cc⟩

#print axioms prior_actual_easton_global_positive
end KYGroundModel.PriorEastonPresentation
