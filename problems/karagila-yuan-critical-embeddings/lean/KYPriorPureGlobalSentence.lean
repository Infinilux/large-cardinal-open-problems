import KYPriorCriticalCardinal
import KYGlobalCollapseFromPure
import KYGlobalSequenceBridge
import KYGlobalCandidateUltrapower
import KYActualSymmetricModels
import KYWBaseClosure

/-! Exact global pure-membership endpoint over any actual prior-head
symmetric W. Only the actual W-model and actual native positive/negative
results are used; no ambient universe, external head generic, or Con step. -/
namespace KYGroundModel.PriorPureGlobal
open KYForcingNames GroundDischarge GroundHS Positive
open GlobalUltrapowerSentence GlobalNativeCharts GlobalSequenceBridge
open GlobalCollapseFromPure GlobalTypedMeasure
open UniformSupportChoice.ActualNameBridge (acceptable)
open KaragilaYuan.InternalLos KYFinalRank
open scoped FirstOrder Classical

set_option Elab.async false
set_option maxHeartbeats 1200000

noncomputable section
universe u v

variable {P : Type u} {G : Type v} [Group G] [MulAction G P]
variable {V : GroundArena P} {H : ℕ → Subgroup G} {F : Set P}
local notation "B" => GlobalNativeCharts.carrier V H F
local notation "X" => actualW V H F

/-- The negative assumption is precisely quantified over arbitrary
W-owned index sets and proper actual candidate ultrapowers; it does not
reuse the distinguished positive measure. -/
def NativeNoClosed (V : GroundArena P) (H : ℕ → Subgroup G) (F : Set P)
    (κ : actualW V H F) : Prop :=
  ∀ (I : Type u) (idx : I → ZFSet.{u}) (K U : actualW V H F)
    (N : Set ZFSet.{u}) (e : actualW V H F ↪ₑ[memLanguage] N),
      (∀ z, z∈K.val ↔ ∃ i, idx i=z) →
      CandidateGlobalUltrapowerLineage idx K U N e →
      LiteralCritical (C:=GlobalNativeCharts.carrier V H F) κ e →
      ¬ RelativeCountablyClosed (actualW V H F) N

theorem pure_noClosed_of_prior_native (M : GroundModelZF B) (κ ω : X)
    (hω : ω.val=ωSet) (hNo : NativeNoClosed V H F κ) :
    NoClosed B κ ω := by
  rintro ⟨K,U,⟨hCert,hChoice,hCrit⟩,hClosed⟩
  let I := Shrink.{u} ↥K.val
  let equiv := (equivShrink ↥K.val).symm
  let iota (i : I) : ZFSet.{u} := (equiv i).val
  have hi (z : ZFSet.{u}) : z∈K.val ↔ ∃ i, iota i=z := by
    constructor
    · intro hz
      refine ⟨equiv.symm ⟨z,hz⟩,?_⟩
      exact congrArg Subtype.val (equiv.apply_symm_apply _)
    · rintro ⟨i,rfl⟩
      exact (equiv i).property
  have hiK (i : I) : iota i∈K.val := (equiv i).property
  let O := WCodeOperations_of_modelOfZF V H F M iota K hiK
  let D := WBaseClosure.baseClosure_of_modelOfZF V H F M iota K hiK O
  let U' := internalMeasure (O:=O) M K U hi hCert.ultrafilter
  let T := globalCarrier B K U
  let e := nativeEmbedding (O:=O) M K U hi D hCert hChoice
  let c := actualCollapseMap (O:=O) M K U hi D hCert
  have hL : CandidateGlobalUltrapowerLineage iota K U T e := by
    refine ⟨O,D,U',internalMeasure_same (O:=O) M K U hi hCert.ultrafilter,
      c,actualCollapseMap_injective M K U hi D hCert,?_,?_,?_,?_⟩
    · exact collapse_relation M K U hi D hCert
    · exact actualCollapseMap_predecessor M K U hi D hCert
    · exact (actualCollapseMap_range M K U hi D hCert).symm
    · exact nativeEmbedding_constant M K U hi D hCert hChoice
  have hc : LiteralCritical (C:=B) κ e := by
    constructor
    · intro β hβ
      exact (nativeEmbedding_literal M K U hi D hCert hChoice β β).1 (hCrit.1 β hβ)
    · obtain ⟨y,_,hy,hd⟩ := hCrit.2
      have he := (nativeEmbedding_literal M K U hi D hCert hChoice κ y).1 hd
      exact fun h => ZFSet.mem_irrefl _ ((he.symm.trans h) ▸ hy)
  exact hNo I iota K U T e hi hL hc
    (successorClosed_implies_relativeCountablyClosed B M hω hClosed)

theorem pure_positive_of_prior_native {I : Type u} (M : GroundModelZF B)
    (κ K U : X) (idx : I → ZFSet.{u}) (hIndex : ∀ z, z∈K.val ↔ ∃ i, idx i=z)
    (T : Set ZFSet.{u}) (e : X ↪ₑ[memLanguage] T)
    (hLineage : GlobalUltrapowerLineage idx K U T e)
    (hCrit : LiteralCritical (C:=B) κ e)
    (hMove : (e κ).val.IsOrdinal ∧ κ.val ∈ (e κ).val) : PositiveWitness B false κ := by
  obtain ⟨O,D,U',_,same,c,ci,cm,ct,hT,diag⟩ := hLineage
  refine ⟨K,U,certificates_of_native M K U hIndex D U' same c ci cm ct,
    relationalChoice_of_native M K U hIndex D U' same c ci cm ct,?_,?_⟩
  · intro β hβ
    exact (nativeDiagonal_iff M K U hIndex D U' same c ci cm ct β β).2
      ((hCrit.1 β hβ).symm.trans (diag β))
  · have hy : (e κ).val∈globalCarrier B K U := by
      have hr : (e κ).val∈Set.range c := hT ▸ (e κ).property
      exact (globalCarrier_eq_nativeRange M K U hIndex D U' same c ci cm ct).symm ▸ hr
    obtain ⟨y,he,_⟩ := hy
    refine ⟨y,he.symm ▸ hMove.1,he.symm ▸ hMove.2,?_⟩
    exact (nativeDiagonal_iff M K U hIndex D U' same c ci cm ct _ y).2 (he.trans (diag _))

/-- A genuine full W-ultrapower and the native universal no-closed-target
obstruction imply the exact single pure sentence about this same W.
The critical ordinal's internal cardinality and uncountability are
consequences, not further premises. -/
theorem pure_of_prior_native {I : Type u} (M : GroundModelZF B) (κ : X)
    (hκ : κ.val.IsOrdinal) (K U : X) (idx : I → ZFSet.{u})
    (hIndex : ∀ z, z∈K.val ↔ ∃ i, idx i=z)
    (T : Set ZFSet.{u}) (e : X ↪ₑ[memLanguage] T)
    (hLineage : GlobalUltrapowerLineage idx K U T e)
    (hCrit : LiteralCritical (C:=B) κ e)
    (hNo : NativeNoClosed V H F κ) :
    realize (GroundMem (C:=B)) (PhiKY false) Axioms.emptyEnv := by
  have hTrans : TransitivePart T := by
    obtain ⟨_,_,_,_,_,c,_,_,hPred,hRan,_⟩ := hLineage
    rw [hRan]
    rintro a b hab ⟨q,rfl⟩
    exact hPred q a hab
  let ω : X := ⟨ωSet,CriticalSentenceParts.actual_omega_ground B M⟩
  exact (realize_PhiKY B M false).2
    ⟨κ,ω,rfl,uncountableCardinal_of_literalCritical hTrans M κ ω hκ rfl e hCrit,
      pure_positive_of_prior_native M κ K U idx hIndex T e hLineage hCrit
        (literalCritical_moves_up (C:=B) hTrans κ hκ e hCrit),
      pure_noClosed_of_prior_native M κ ω rfl hNo⟩

open KYGroundModel.ForcingTransfer (Presentation)
open KaragilaYuan.GroundUltrapower.Actual.PosetPresentation (actualWSet)

variable [Preorder P]

/-- Proper-head packaging: this is about the actual W of the supplied
Presentation, not the special all-ambient source system. -/
theorem presented_PhiKY {I : Type u} (A : Presentation P G) (F : Set P)
    (model : ZFSyntax.WModelOfZF (@BoundedUltrapower.Mem (actualWSet A F)))
    (κ K U : actualWSet A F) (hκ : κ.val.IsOrdinal)
    (idx : I → ZFSet.{u}) (hIndex : ∀ z, z∈K.val ↔ ∃ i, idx i=z)
    (T : Set ZFSet.{u}) (e : actualWSet A F ↪ₑ[memLanguage] T)
    (hLineage : GlobalUltrapowerLineage idx K U T e)
    (hCrit : LiteralCritical (C:=GlobalNativeCharts.carrier A.codeGround.arena A.chain F) κ e)
    (hNo : NativeNoClosed A.codeGround.arena A.chain F κ) :
    realize (GroundMem (C:=GlobalNativeCharts.carrier A.codeGround.arena A.chain F))
      (PhiKY false) Axioms.emptyEnv :=
  pure_of_prior_native model κ hκ K U idx hIndex T e hLineage hCrit hNo

#print axioms pure_of_prior_native
#print axioms presented_PhiKY
end
end KYGroundModel.PriorPureGlobal

