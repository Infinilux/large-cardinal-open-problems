import KYActualGroundModels
import KYGroundAtomicDefinability
import Mathlib.Tactic.FinCases

/-! All ground parameters for ordinary atomic forcing transport along
the actual measure embedding: the literal typed condition and order
codes, plus the finite tag codes. The final empty marker used by the
name-action predicate is fixed as well. -/

namespace KaragilaYuan.GroundUltrapower.Actual.PosetPresentation

open Cardinal Ordinal Filter KYGroundModel KYGroundModel.GroundAtomic KYGroundModel.GroundDischarge
open KaragilaYuan.GroundUltrapower GroundConditions LiftedFactorization
open KaragilaYuan.NormalMeasureMahlo

universe u
variable {κ : Cardinal.{u}} (U : Ultrafilter κ.ord.ToType)
  (hκ : ℵ₀ < κ) (hc : CompleteBelow U κ)

private theorem rank_empty_lt : (∅ : ZFSet.{u}).rank < Ordinal.omega0 := by
  rw [ZFSet.rank_empty]
  exact Ordinal.omega0_pos

private theorem rank_insert_lt {a b : ZFSet.{u}} (ha : a.rank < Ordinal.omega0)
    (hb : b.rank < Ordinal.omega0) : (insert a b).rank < Ordinal.omega0 := by
  rw [ZFSet.rank_insert]
  exact max_lt (Ordinal.isSuccLimit_omega0.succ_lt ha) hb

private theorem rank_singleton_lt {a : ZFSet.{u}} (ha : a.rank < Ordinal.omega0) :
    ({a} : ZFSet.{u}).rank < Ordinal.omega0 := by
  rw [ZFSet.rank_singleton]
  exact Ordinal.isSuccLimit_omega0.succ_lt ha

private theorem rank_tag_lt (t : Tag) : (t.code : ZFSet.{u}).rank < Ordinal.omega0 := by
  cases t with
  | equal => exact rank_empty_lt
  | member => exact rank_singleton_lt rank_empty_lt
  | reversed => exact rank_insert_lt rank_empty_lt (rank_singleton_lt (rank_singleton_lt rank_empty_lt))

private theorem rank_tagSet_lt : (tagSet : ZFSet.{u}).rank < Ordinal.omega0 :=
  rank_insert_lt (rank_tag_lt .equal) (rank_insert_lt (rank_tag_lt .member)
    (rank_singleton_lt (rank_tag_lt .reversed)))

private theorem omega_lt_crit (hκ : ℵ₀ < κ) : (Ordinal.omega0 : Ordinal.{u}) < κ.ord := by
  rw [← Cardinal.ord_aleph0]
  exact Cardinal.ord_lt_ord.mpr hκ

theorem finite_rank_code_fixed
    (nonnull : ∀ i : κ.ord.ToType, ({i} : Set κ.ord.ToType) ∉ (U : Filter κ.ord.ToType))
    {x : ZFSet.{u}} (hx : x.rank < Ordinal.omega0) :
    groundCollapse U hκ hc (Germ.const x) = x :=
  const_fixed_of_rank_lt U hκ hc (inaccessible_of_complete_nonprincipal U hκ hc nonnull)
    (hx.trans (omega_lt_crit hκ))

/-- All six ordinary atomic parameters agree exactly in the actual
source/target presentations, with no agreement hypotheses. -/
theorem j_actual_atomic_parameters
    (nonnull : ∀ i : κ.ord.ToType, ({i} : Set κ.ord.ToType) ∉ (U : Filter κ.ord.ToType))
    (i : Fin 6) :
    jGround U hκ hc (atomicGroundParams (SourceGround κ) sourceGround_modelZF
      conditionCode sourcePosetCodes i) =
    atomicGroundParams (LiftedGround U hκ hc) (liftedGround_modelZF U hκ hc)
      (liftedConditionCode U hκ hc) (liftedPosetCodes U hκ hc) i := by
  fin_cases i
  · exact (j_actual_poset_parameters U hκ hc).1
  · exact (j_actual_poset_parameters U hκ hc).2
  · exact Subtype.ext (finite_rank_code_fixed U hκ hc nonnull (rank_tag_lt .equal))
  · exact Subtype.ext (finite_rank_code_fixed U hκ hc nonnull (rank_tag_lt .member))
  · exact Subtype.ext (finite_rank_code_fixed U hκ hc nonnull (rank_tag_lt .reversed))
  · exact Subtype.ext (finite_rank_code_fixed U hκ hc nonnull rank_tagSet_lt)

theorem j_empty_parameter
    (nonnull : ∀ i : κ.ord.ToType, ({i} : Set κ.ord.ToType) ∉ (U : Filter κ.ord.ToType)) :
    jGround U hκ hc (⟨∅,Set.mem_univ _⟩ : GroundType (SourceGround κ)) =
    (⟨∅,empty_ground _ (liftedGround_modelZF U hκ hc)⟩ : GroundType (LiftedGround U hκ hc)) :=
  Subtype.ext (finite_rank_code_fixed U hκ hc nonnull rank_empty_lt)

#print axioms j_actual_atomic_parameters
#print axioms j_empty_parameter

end KaragilaYuan.GroundUltrapower.Actual.PosetPresentation
