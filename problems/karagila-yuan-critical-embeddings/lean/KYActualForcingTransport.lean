import KYActualTopCodes
import KYActualActionPresentation
import KYForcingContextTransport

/-! Exact context transport for the actual ground and represented
ultrapower Easton forcing. The two contexts come from independently
constructed coded posets, group/subgroup incidence and condition actions.
All eleven ground compiler parameters transport along the real diagonal. -/
namespace KaragilaYuan.GroundUltrapower.Actual.PosetPresentation

open Cardinal Filter KYGroundModel KYGroundModel.GroundDischarge
open KYGroundModel.GroundForcing KYGroundModel.ForcingTransfer
open KYForcingNames KaragilaYuan.GroundUltrapower
open GroundConditions GroundRows LiftedFactorization RowActionTables ActionPresentation
open scoped Classical

universe u
variable {κ : Cardinal.{u}} (U : Ultrafilter κ.ord.ToType)
  (hκ : ℵ₀ < κ) (hc : CompleteBelow U κ)

/-- The genuine original Easton forcing on the actual source ZFSet
ground, using its real successive block-fixer subgroups. -/
noncomputable def actualSource : Presentation (GroundCondition κ) (Rows κ) where
  enc := conditionCode
  injective := conditionCode_injective
  carrier := sourceCarrier
  transitive := sourceTransitive
  model := sourceGround_modelZF
  chain := Blocks
  context := ⟨sourcePosetCodes,sourceSupport,sourceAction,rfl⟩

/-- The genuine lifted Easton forcing represented by condition germs,
with the actual collapsed ZF ground and actual lifted block stabilizers. -/
noncomputable def actualLifted : Presentation (ConditionGerm U) (GroupGerm U) where
  enc := liftedConditionCode U hκ hc
  injective := liftedConditionCode_injective U hκ hc
  carrier := liftedCarrier U hκ hc
  transitive := liftedTransitive U hκ hc
  model := liftedGround_modelZF U hκ hc
  chain := liftedBlocks U
  context := ⟨liftedPosetCodes U hκ hc,liftedSupport U hκ hc,liftedAction U hκ hc,rfl⟩

/-- Exact alignment for all parameters of the actual pure ground forcing
compiler, rather than input agreement on abstract parameter lists. -/
theorem j_actual_forcing_parameters
    (nonnull : ∀ i : κ.ord.ToType, ({i} : Set κ.ord.ToType) ∉ (U : Filter κ.ord.ToType))
    (i : Fin 11) :
    jGround U hκ hc ((actualSource (κ := κ)).parameters i) =
      (actualLifted U hκ hc).parameters i := by
  have hat := j_actual_atomic_parameters U hκ hc nonnull
  obtain ⟨hg,hi,hs,ha⟩ := j_support_action_parameters U hκ hc
  fin_cases i
  · exact hat 0
  · exact hat 1
  · exact hat 2
  · exact hat 3
  · exact hat 4
  · exact hat 5
  · exact hg
  · exact hi
  · exact hs
  · exact ha
  · exact j_empty_parameter U hκ hc nonnull

/-- Actual collapse transport, including full first-order symmetric
forcing and name-pool semantics via the existing compiler theorem. -/
noncomputable def actualForcingTransport
    (nonnull : ∀ i : κ.ord.ToType, ({i} : Set κ.ord.ToType) ∉ (U : Filter κ.ord.ToType)) :
    Transport (actualSource (κ := κ)) (actualLifted U hκ hc) :=
  Transport.ofGroundCollapse (A := actualSource (κ := κ)) (B := actualLifted U hκ hc) U hκ hc rfl rfl
    (fun i ↦ congrArg Subtype.val (j_actual_forcing_parameters U hκ hc nonnull i))

theorem actual_conditionImage_eq_const
    (nonnull : ∀ i : κ.ord.ToType, ({i} : Set κ.ord.ToType) ∉ (U : Filter κ.ord.ToType))
    (p : GroundCondition κ) :
    (actualForcingTransport U hκ hc nonnull).conditionImage p = Germ.const p := by
  apply liftedConditionCode_injective U hκ hc
  exact ((actualForcingTransport U hκ hc nonnull).conditionImage_code p).symm.trans
    (j_condition_code U hκ hc p)

theorem actual_top_image
    (nonnull : ∀ i : κ.ord.ToType, ({i} : Set κ.ord.ToType) ∉ (U : Filter κ.ord.ToType)) :
    (actualForcingTransport U hκ hc nonnull).conditionImage sourceTop = liftedTop U :=
  actual_conditionImage_eq_const U hκ hc nonnull sourceTop

theorem actual_forcing_transfer
    (nonnull : ∀ i : κ.ord.ToType, ({i} : Set κ.ord.ToType) ∉ (U : Filter κ.ord.ToType))
    {n : ℕ} (φ : FirstOrder.Formula n) (p : GroundCondition κ)
    (ρ : Fin n → Name (GroundCondition κ))
    (hρ : FirstOrder.EnvIn (actualSource (κ := κ)).Pool ρ) :
    FirstOrder.Forces (actualSource (κ := κ)).Pool φ p ρ ↔
      FirstOrder.Forces (actualLifted U hκ hc).Pool φ (Germ.const p)
        ((actualForcingTransport U hκ hc nonnull).nameImage ∘ ρ) := by
  rw [← actual_conditionImage_eq_const U hκ hc nonnull p]
  exact (actualForcingTransport U hκ hc nonnull).forcing_iff φ p ρ hρ

#print axioms j_actual_forcing_parameters
#print axioms actualForcingTransport
#print axioms actual_conditionImage_eq_const
#print axioms actual_top_image
#print axioms actual_forcing_transfer

end KaragilaYuan.GroundUltrapower.Actual.PosetPresentation
