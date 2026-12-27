import KYPriorActualQ41Global
import KYPriorPureGlobalSentence

/-! The actual paired relative construction realizes the very same
closed pure membership-language sentence used for Q4.2. This is a
theorem about the given proper prior ground and ordinary generics,
not an interpretation from bare syntactic consistency. -/
namespace KYGroundModel.PriorEastonPresentation
open Set KYForcingNames GroundDischarge GroundHS
open KaragilaYuan.InternalLos
open PriorEastonGroup PriorEastonGroupAction PriorEastonForcingCodes
open PriorEastonStages PriorEastonTransport
open KYGroundModel.ForcingTransfer (Presentation)
open KYGroundModel.ForcingTransfer.RelativeSeed (literalEnumerate literalEnumerate_exact)
open KYGroundModel.PriorGroundUltrapower (GroundWellOrdering)
open KYGroundModel.UltrapowerSentence (NormalOn)
open KYGroundModel.PriorPureGlobal KYGroundModel.Positive
open KYGroundModel.GlobalUltrapowerSentence
open KYGroundModel.GlobalNativeCharts
open KaragilaYuan.GroundUltrapower.Actual.PosetPresentation (actualWSet)
open scoped FirstOrder Classical

set_option maxHeartbeats 950000
set_option Elab.async false
set_option linter.style.haveILetI false
set_option quotPrecheck false

universe u
variable {P : Type u} {C : CodedGround P} {M : GroundModelZF C}
variable (S : System C M) (X : PosetPool S)
variable (AC : GroundWellOrdering C) {U : GroundType C}
variable (hU : NormalOn C S.K U) (hK : Inaccessible C S.Ω S.K)
local notation "V₁" => liftedGround M AC S.exactOmega hK.1 hU
local notation "HIGH" => actualHighPool M AC S.exactOmega hK.1 hU hK.2.1.1.1 X.Q
local notation "HEAD" => Typed X.Q.val
local notation "TAIL" => Typed (HIGH).val

theorem prior_actual_Q41_realizes_PhiKY
    (F : Set HEAD) (J : Set TAIL)
    (gF : ExternalF C X.Q F) (gJ : ExternalF (V₁) (HIGH) J)
    (trace : GroundType C) (htrace : ∀ t : TAIL, code t∈trace.val ↔ t∈J) :
    letI := actualMulAction S X
    ∃ A : Presentation HEAD (group S),
      A.carrier=C.ground ∧ A.enc=code (Q:=X.Q.val) ∧ A.chain=chain S ∧
      ZFSyntax.WModelOfZF (@BoundedUltrapower.Mem (actualWSet A F)) ∧
      realize (GroundMem (C:=GlobalNativeCharts.carrier A.codeGround.arena A.chain F))
        (PhiKY false) Axioms.emptyEnv := by
  letI := actualMulAction S X
  obtain ⟨A,hA,hEnc,hChain,_,hZF,pos,neg⟩ :=
    prior_actual_Q41_global S X AC hU hK F J gF gJ trace htrace
  obtain ⟨K₀,U₀,hK₀,N,_,_,_,e,crit,_,_,lineage,_,_,_⟩ := pos
  let W := actualWSet A F
  have ordK : K₀.val.IsOrdinal := hK₀.symm ▸ S.ordinal
  have literalCrit : LiteralCritical (C:=GlobalNativeCharts.carrier A.codeGround.arena A.chain F) K₀ e := by
    constructor
    · intro a ha
      obtain ⟨β,hβ,hval⟩ := Ordinal.mem_toZFSet_iff.mp (ordK.toZFSet_rank_eq.symm ▸ ha)
      exact crit.1 β (hK₀ ▸ hβ) a hval.symm
    · exact crit.2 K₀ hK₀
  have universal : NativeNoClosed A.codeGround.arena A.chain F K₀ := by
    intro I idx K' U' T e' hi cd ct
    have candidate : PriorIsActualGlobalUltrapower A F T e' := by
      obtain ⟨O,D,μ,rest⟩ := cd
      exact ⟨I,idx,K',U',hi,O,D,μ,rest⟩
    have hc : PriorGlobalCriticalAt A F S.K.val T e' := by
      constructor
      · intro β hβ a he
        apply ct.1 a
        rw [he,hK₀,← S.ordinal.toZFSet_rank_eq]
        exact Ordinal.toZFSet_mem_toZFSet_iff.2 hβ
      · intro a ha
        have eq : a=K₀ := Subtype.ext (ha.trans hK₀.symm)
        exact eq.symm ▸ ct.2
    exact neg T e' candidate hc
  exact ⟨A,hA,hEnc,hChain,hZF,presented_PhiKY A F hZF K₀ K₀ U₀ ordK
    (literalEnumerate K₀.val) (literalEnumerate_exact K₀.val) N e lineage literalCrit universal⟩

#print axioms prior_actual_Q41_realizes_PhiKY
end KYGroundModel.PriorEastonPresentation
