import KYPriorActualEastonGlobalPositive
import KYPriorActualGlobalNegative

set_option maxHeartbeats 1500000
set_option Elab.async false
set_option linter.style.haveILetI false
set_option quotPrecheck false

/-! The same actual proper-prior Easton W satisfies the positive
global ultrapower conclusion and universal negative closure
conclusion. Its actual ordinary generics are explicit inputs. -/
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

theorem prior_isActualGlobalUltrapower_of_lineage
    {Y : Type u} {G : Type*} [Preorder Y] [Group G] [MulAction G Y]
    (A : Presentation Y G) (F : Set Y)
    {I : Type u} (idx : I → ZFSet.{u}) (K μ : actualWSet A F)
    (N : Set ZFSet.{u}) (e : actualWSet A F ↪ₑ[memLanguage] N)
    (exactIdx : ∀ z, z∈K.val ↔ ∃ i, idx i=z)
    (lineage : GlobalUltrapowerLineage idx K μ N e) :
    PriorIsActualGlobalUltrapower A F N e := by
  obtain ⟨O,D,U',_,same,c,hc,cm,ct,hr,diag⟩ := lineage
  exact ⟨I,idx,K,μ,exactIdx,O,D,U',same,c,hc,cm,ct,hr,diag⟩

variable (S : System C M) (X : PosetPool S)
variable (AC : GroundWellOrdering C) {U : GroundType C}
variable (hU : NormalOn C S.K U) (hK : Inaccessible C S.Ω S.K)
local notation "V₁" => liftedGround M AC S.exactOmega hK.1 hU
local notation "HIGH" => actualHighPool M AC S.exactOmega hK.1 hU hK.2.1.1.1 X.Q
local notation "HEAD" => Typed X.Q.val
local notation "TAIL" => Typed (HIGH).val

theorem prior_actual_Q41_global
    (F : Set HEAD) (J : Set TAIL)
    (gF : ExternalF C X.Q F) (gJ : ExternalF (V₁) (HIGH) J)
    (trace : GroundType C) (htrace : ∀ t : TAIL, code t∈trace.val ↔ t∈J) :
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
  letI := actualMulAction S X
  obtain ⟨A,hA,encA,chainA,ordF,hZF,K₀,U₀,hK₀,N,hN,hNZF,e,hFix,hMoves,restrict,lineage,ultra,cc⟩ :=
    prior_actual_easton_global_positive S X AC hK.1 hU hK.2.1 F J gF gJ trace htrace
  have universal := native_no_globalClosed_internalUltrapower S X hK AC hU F gF
    A hA encA chainA hZF K₀ hK₀
  have critical : PriorGlobalCriticalAt A F S.K.val N e := by
    refine ⟨?_,?_⟩
    · intro β hβ x hx
      apply hFix x
      rw [hx,hK₀,← S.ordinal.toZFSet_rank_eq]
      exact Ordinal.toZFSet_mem_toZFSet_iff.2 hβ
    · intro x hx
      have same : x=K₀ := Subtype.ext (hx.trans hK₀.symm)
      exact same.symm ▸ hMoves.2.2
  have genuine := prior_isActualGlobalUltrapower_of_lineage A F (literalEnumerate K₀.val)
    K₀ U₀ N e (literalEnumerate_exact K₀.val) lineage
  have inside : N⊆actualWSet A F := globalUltrapowerLineage_subclass hZF K₀ U₀ N e lineage (by
    intro a
    obtain ⟨b,_,hb,_⟩ := restrict a
    exact hb ▸ b.property)
  exact ⟨A,hA,encA,chainA,ordF,hZF,⟨K₀,U₀,hK₀,N,hN,inside,hNZF,e,critical,
    ⟨hMoves.1,hMoves.2.1⟩,restrict,lineage,ultra,cc,universal N e genuine critical⟩,universal⟩

#print axioms prior_actual_Q41_global
end KYGroundModel.PriorEastonPresentation
