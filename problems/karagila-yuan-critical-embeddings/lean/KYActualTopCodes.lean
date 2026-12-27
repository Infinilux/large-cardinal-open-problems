import KYActualAtomicParameters
import KYCohenNames

/-! Literal top condition in the source and in the actual j(P) typed
germ presentation is the empty finite assignment. -/
namespace KaragilaYuan.GroundUltrapower.Actual.PosetPresentation

open Cardinal Ordinal Order Filter KYGroundModel KYGroundModel.GroundDischarge
open KaragilaYuan.GroundUltrapower KaragilaYuan.MahloStages
open GroundConditions LiftedFactorization
open scoped Classical

universe u
variable {κ : Cardinal.{u}} (U : Ultrafilter κ.ord.ToType)
  (hκ : ℵ₀ < κ) (hc : CompleteBelow U κ)

theorem sourceWidth (a : Active κ) : ℵ₀ ≤ Order.succ (stageCard a) :=
  (stageCard_mem a).2.1.aleph0_lt.le.trans (le_succ _)

theorem sourceCutoffPositive (δ : Ordinal.{u}) (hδ : δ ∈ KYEastonCohen.regularCutoffsThrough κ) :
    ∃ β, β < δ := by
  obtain ⟨μ,hμ,_,rfl⟩ := hδ
  exact ⟨0,hμ.ord_pos⟩

noncomputable def sourceTop : GroundCondition κ :=
  KYCohenNames.topCondition (@sourceWidth κ) (@sourceCutoffPositive κ)

theorem sourceTop_greatest (p : GroundCondition κ) : p ≤ sourceTop :=
  KYCohenNames.top_greatest (@sourceWidth κ) (@sourceCutoffPositive κ) p

theorem sourceTop_code : conditionCode (sourceTop (κ := κ)) = ∅ := by
  apply ZFSet.ext
  intro a
  constructor
  · intro ha
    obtain ⟨b,n,i,d,bit,he,_⟩ := mem_conditionCode.mp ha
    cases he
  · exact fun h ↦ (ZFSet.notMem_empty _ h).elim

noncomputable def liftedTop : ConditionGerm U := Germ.const sourceTop

theorem liftedTop_greatest (p : ConditionGerm U) : p ≤ liftedTop U := by
  refine Germ.inductionOn p (fun s ↦ ?_)
  exact Germ.coe_le.mpr (Filter.Eventually.of_forall (fun i ↦ sourceTop_greatest (s i)))

theorem liftedTop_code
    (nonnull : ∀ i : κ.ord.ToType, ({i} : Set κ.ord.ToType) ∉ (U : Filter κ.ord.ToType)) :
    liftedConditionCode U hκ hc (liftedTop U) = ∅ :=
  (j_condition_code_literal U hκ hc nonnull sourceTop).trans sourceTop_code

theorem jTop_literally_empty
    (nonnull : ∀ i : κ.ord.ToType, ({i} : Set κ.ord.ToType) ∉ (U : Filter κ.ord.ToType)) :
    (jGround U hκ hc (⟨conditionCode (sourceTop (κ := κ)),Set.mem_univ _⟩ :
      GroundType (SourceGround κ))).1 = ∅ :=
  (j_condition_code U hκ hc sourceTop).trans (liftedTop_code U hκ hc nonnull)

#print axioms sourceTop_code
#print axioms liftedTop_code
#print axioms jTop_literally_empty

end KaragilaYuan.GroundUltrapower.Actual.PosetPresentation
