import KYActualRowActionTables
import KYActualPosetCodes
import KYUniformGroundHS

/-! Canonical support/action Context records on the exact same ground and
lifted condition codes as the literal Easton poset presentation. -/
namespace KaragilaYuan.GroundUltrapower.Actual.ActionPresentation
open Filter Cardinal Ordinal Set
open KYGroundModel KYGroundModel.GroundDischarge KYGroundModel.GroundHS KYGroundModel.GroundNameAction
open KaragilaYuan.GroundUltrapower
open GroundConditions GroundRows LiftedFactorization RowActionTables PosetPresentation
open scoped Classical ZFSet

noncomputable section
universe u
variable {κ : Cardinal.{u}} (U : Ultrafilter κ.ord.ToType) (hκ : ℵ₀ < κ) (hc : CompleteBelow U κ)
local notation "c" => groundCollapse U hκ hc

def sourceSupport : SupportCodes (SourceGround κ) (Blocks (κ := κ)) where
  groupCode g := ⟨rowCode g,Set.mem_univ _⟩
  indexCode n := ⟨blockIndex n,Set.mem_univ _⟩
  groups := ⟨groundGroupTable κ,Set.mem_univ _⟩
  indices := ⟨blockIndices,Set.mem_univ _⟩
  incidence := ⟨groundIncidence κ,Set.mem_univ _⟩
  group_mem g := ZFSet.mem_range.mpr ⟨g,rfl⟩
  group_exact x hx := by
    obtain ⟨g,hg⟩ := ZFSet.mem_range.mp hx
    exact ⟨g,Subtype.ext hg⟩
  index_mem n := mem_blockIndices.mpr ⟨n,rfl⟩
  index_exact x hx := by
    obtain ⟨n,hn⟩ := mem_blockIndices.mp hx
    exact ⟨n,Subtype.ext hn⟩
  incidence_correct := groundIncidence_correct

def sourceAction :
    UniformActionCodes (SourceGround κ) (conditionCode (κ := κ)) (Blocks (κ := κ))
      (sourceSupport (κ := κ)) where
  conditions := (sourcePosetCodes (κ := κ)).conditions
  actions := ⟨groundActions κ,Set.mem_univ _⟩
  complete := (sourcePosetCodes (κ := κ)).complete
  exactCode := (sourcePosetCodes (κ := κ)).exactCode
  actionCorrect := groundActions_correct

def liftedSupport : SupportCodes (LiftedGround U hκ hc) (liftedBlocks U) where
  groupCode g := ⟨groupValue U hκ hc g,⟨Germ.map rowCode g,rfl⟩⟩
  indexCode n := ⟨blockIndex n,⟨Germ.const (blockIndex n),blockIndex_fixed U hκ hc n⟩⟩
  groups := ⟨groupTable U hκ hc,⟨Germ.const (groundGroupTable κ),rfl⟩⟩
  indices := ⟨blockIndices,⟨Germ.const blockIndices,blockIndices_fixed U hκ hc⟩⟩
  incidence := ⟨RowActionTables.incidence U hκ hc,⟨Germ.const (groundIncidence κ),rfl⟩⟩
  group_mem g := (groupTable_exact U hκ hc _).mpr ⟨g,rfl⟩
  group_exact x hx := by
    obtain ⟨g,hg⟩ := (groupTable_exact U hκ hc _).mp hx
    exact ⟨g,Subtype.ext hg⟩
  index_mem n := mem_blockIndices.mpr ⟨n,rfl⟩
  index_exact x hx := by
    obtain ⟨n,hn⟩ := mem_blockIndices.mp hx
    exact ⟨n,Subtype.ext hn⟩
  incidence_correct := incidence_correct U hκ hc

theorem typed_actionTable_correct (g : GroupGerm U) (p q : ConditionGerm U) :
    ZFSet.pair (groupValue U hκ hc g) (ZFSet.pair (liftedConditionCode U hκ hc p)
      (liftedConditionCode U hκ hc q)) ∈ actionTable U hκ hc ↔ g • p = q := by
  let e := germOrderIso U hκ hc
  have ht := actionTable_correct U hκ hc g (e p) (e q)
  change _ ↔ g • e p = e q at ht
  rw [← germAction_natural] at ht
  exact ht.trans ⟨fun h => e.injective h,fun h => congrArg e h⟩

def liftedAction :
    UniformActionCodes (LiftedGround U hκ hc) (liftedConditionCode U hκ hc) (liftedBlocks U)
      (liftedSupport U hκ hc) where
  conditions := (liftedPosetCodes U hκ hc).conditions
  actions := ⟨actionTable U hκ hc,⟨Germ.const (groundActions κ),rfl⟩⟩
  complete := (liftedPosetCodes U hκ hc).complete
  exactCode := (liftedPosetCodes U hκ hc).exactCode
  actionCorrect := typed_actionTable_correct U hκ hc

/-- Slots 6–9 of the exact forcing compiler are the literal j-images of
the concrete source parameters, not hypotheses of a Transport instance. -/
theorem j_support_action_parameters :
    jGround U hκ hc (sourceSupport (κ := κ)).groups = (liftedSupport U hκ hc).groups ∧
    jGround U hκ hc (sourceSupport (κ := κ)).indices = (liftedSupport U hκ hc).indices ∧
    jGround U hκ hc (sourceSupport (κ := κ)).incidence = (liftedSupport U hκ hc).incidence ∧
    jGround U hκ hc (sourceAction (κ := κ)).actions = (liftedAction U hκ hc).actions :=
  ⟨rfl,Subtype.ext (blockIndices_fixed U hκ hc),rfl,rfl⟩

/-- The group-code diagonal genuinely commutes with j. -/
theorem j_row_code (g : Rows κ) :
    jGround U hκ hc ((sourceSupport (κ := κ)).groupCode g) =
      (liftedSupport U hκ hc).groupCode (diagonal U g) := rfl

theorem j_block_index (n : ℕ) :
    jGround U hκ hc ((sourceSupport (κ := κ)).indexCode n) =
      (liftedSupport U hκ hc).indexCode n := Subtype.ext (blockIndex_fixed U hκ hc n)

theorem ground_action_is_order (g : Rows κ) (p q : GroundCondition κ) :
    g • p ≤ g • q ↔ p ≤ q :=
  KYCohenNames.smul_extends_iff (g : FullRows κ) p q

theorem lifted_action_is_order (g : GroupGerm U) (p q : ConditionGerm U) :
    g • p ≤ g • q ↔ p ≤ q := by
  refine Germ.inductionOn g (fun f => Germ.inductionOn p (fun a => Germ.inductionOn q (fun b => ?_)))
  rw [← Germ.coe_smul',← Germ.coe_smul',Germ.coe_le,Germ.coe_le]
  exact Filter.eventually_congr (Eventually.of_forall (fun i => ground_action_is_order (f i) (a i) (b i)))

#print axioms typed_actionTable_correct
#print axioms j_support_action_parameters
#print axioms j_row_code

end
end KaragilaYuan.GroundUltrapower.Actual.ActionPresentation
