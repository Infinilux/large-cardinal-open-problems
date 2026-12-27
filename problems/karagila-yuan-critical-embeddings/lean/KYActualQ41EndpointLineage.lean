import KYActualQ41Aux
import KYChosenActualHeadLift
import KYPositiveOrdinalBucketsLineage
import KYActualSeedMeasureLaws

/-! Conditional literal Q4.1 endpoint. The one source head generic remains
explicit; there is no claim of existence in the full ambient ZFSet
universe or of a relative-consistency interpretation. -/
namespace KaragilaYuan.GroundUltrapower.Actual.PosetPresentation

open Cardinal Ordinal Filter Set
open KYGroundModel KYGroundModel.GroundDischarge KYGroundModel.Positive
open KYGroundModel.BoundedUltrapower KYGroundModel.ForcingTransfer
open KaragilaYuan.GroundUltrapower GroundConditions GroundRows
open KaragilaYuan.InternalLos KYFinalRank
open UniformSupportChoice.ActualNameBridge (WCountablyComplete)
open scoped FirstOrder Classical

universe u
variable {κ : Cardinal.{u}} (U : Ultrafilter κ.ord.ToType)
    (hκ : ℵ₀ < κ) (hc : CompleteBelow U κ)
    (tails : ContainsTails U) (normal : PressingDown U)
    (nonnull : ∀ i : κ.ord.ToType, ({i} : Set κ.ord.ToType) ∉ (U : Filter κ.ord.ToType))
    (i₀ : κ.ord.ToType) (hGCH : (2 : Cardinal.{u}) ^ κ = Order.succ κ)
    (F : Set (GroundCondition κ)) (gF : OrdinaryGeneric (actualSource (κ := κ)) F)

local notation "A" => actualSource (κ := κ)
local notation "W" => actualWSet A F

private theorem actualOrdinalIndex_exact {κ : Cardinal.{u}} (x : ZFSet.{u}) :
    x ∈ κ.ord.toZFSet ↔ ∃ i : κ.ord.ToType, i.toOrd.val.toZFSet = x := by
  rw [Ordinal.mem_toZFSet_iff]
  constructor
  · rintro ⟨α,hα,hx⟩
    exact ⟨Ordinal.ToType.mk ⟨α,hα⟩,
      (congrArg (fun z : Set.Iio κ.ord => z.val.toZFSet)
        (Ordinal.ToType.mk.symm_apply_apply ⟨α,hα⟩)).trans hx⟩
  · rintro ⟨i,hi⟩
    exact ⟨i.toOrd.val,i.toOrd.property,hi⟩

/-- Source rank pieces contain the exact check ordinals needed to
state both critical-point requirements without vacuity. -/
private noncomputable def checkedRankOrdinal (β : Ordinal.{u}) (hβ : β ≤ κ.ord) : rankPart W κ.ord :=
  ⟨β.toZFSet,(actualSourceCheckValue F gF β.toZFSet).property,(Ordinal.rank_toZFSet β).symm ▸ hβ⟩

include U hκ hc tails normal nonnull i₀ hGCH gF

/-- Conditional endpoint in the actual source symmetric model. The
graph in the positive result comes from the seed-defined internal
ultrapower formed using the chosen high generic. Every elementary
rank-critical graph with an arbitrary transitive target fails
countable closure, as does the exhibited positive witness itself. -/
theorem actual_Q41_from_single_head :
    ZFSyntax.WModelOfZF (fun a b : W => a.val ∈ b.val) ∧
    (∃ d : W, (d.val : Set ZFSet.{u}) = rankPart W κ.ord) ∧
    (∃ target graph : W, TransitivePart (target.val : Set ZFSet.{u}) ∧
      ∃ e : rankPart W κ.ord ↪ₑ[memLanguage] (target.val : Set ZFSet.{u}),
        (∀ z, z ∈ graph.val ↔ ∃ x : rankPart W κ.ord, z = ZFSet.pair x.val (e x).val) ∧
        RankCriticalGraph W κ.ord (target.val : Set ZFSet.{u}) graph.val ∧
        (∃ η : ZFSet.{u}, η.IsOrdinal ∧ κ.ord.toZFSet ∈ η ∧ ZFSet.pair κ.ord.toZFSet η ∈ graph.val) ∧
        (¬ RelativeCountablyClosed W (target.val : Set ZFSet.{u})) ∧
        (∃ m : W,
          (∀ a : W, a.val ∈ m.val ↔ a.val ⊆ κ.ord.toZFSet ∧ κ.ord.toZFSet ∈
            ((chosenActualW_elementary U hκ hc tails normal nonnull i₀ hGCH F gF) a).val) ∧
          ActualInternalUltrafilter (actualIndex F gF) m ∧
          WCountablyComplete (A).codeGround.arena (Blocks (κ := κ)) F KYFinalRank.natSet m ∧
          UltrapowerLineage (fun i : κ.ord.ToType => i.toOrd.val.toZFSet) (actualIndex F gF) m κ target e)) ∧
    (∀ N : Set ZFSet.{u}, TransitivePart N → ∀ graph : W,
      RankCriticalGraph W κ.ord N graph.val → ¬ RelativeCountablyClosed W N) := by
  let _ := productActualAction U hκ hc tails normal nonnull i₀
  let J := chosenActualHigh U hκ hc tails normal nonnull i₀ hGCH
  let gProd := chosenActualProduct_ordinary U hκ hc tails normal nonnull i₀ hGCH F gF
  let K := actualIndex F gF
  let Core := actualLiftCore U hκ hc tails normal nonnull i₀ F J gF gProd
  have hZF := actualSource_W_modelOfZF F gF
  have hNO := actualSource_no_closed_transitive_target_for_W_graph U hκ hc nonnull normal F gF
  have hNO' (N : Set ZFSet.{u}) (hN : TransitivePart N) (graph : W)
      (hGraph : RankCriticalGraph W κ.ord N graph.val) :
      ¬ RelativeCountablyClosed W N := hNO N hN graph.val graph.property hGraph
  have hK : K.val = κ.ord.toZFSet := rfl
  have hω : Ordinal.omega0 < κ.ord := Cardinal.omega0_lt_ord.mpr hκ
  let idx (i : κ.ord.ToType) := i.toOrd.val.toZFSet
  obtain ⟨m,hmBase,_,_,_,_⟩ := actual_seed_measure_laws U hκ hc tails normal nonnull i₀ F J gF gProd
  have hm (a : W) : a.val ∈ m.val ↔ a.val ⊆ K.val ∧
      (actualSeedAmbient U hκ hc tails normal nonnull i₀ F J).rel Core.seed (Core.j a) :=
    (hmBase a).trans (Iff.rfl.and
      (actualLiftCore_seed_criterion U hκ hc tails normal nonnull i₀ F J gF gProd a).symm)
  have hmChosen (a : W) : a.val ∈ m.val ↔ a.val ⊆ κ.ord.toZFSet ∧ κ.ord.toZFSet ∈
      ((chosenActualW_elementary U hκ hc tails normal nonnull i₀ hGCH F gF) a).val := hmBase a
  have hfix (x : W) (hx : x.val ∈ K.val) : Ambient.toZFSet (Core.j x).val = x.val :=
    actualLiftCore_fixes_below U hκ hc tails normal nonnull i₀ F J gF gProd x hx
  have hSeed : Ambient.toZFSet Core.seed.val = κ.ord.toZFSet :=
    actualLiftCore_seed U hκ hc tails normal nonnull i₀ F J gF gProd
  obtain ⟨dom,_,hDom⟩ := InternalHierarchy.rank_domain_of_modelOfZF (A).codeGround.arena
    (Blocks (κ := κ)) F hZF κ.ord K.property
  have hDom' : (dom.val : Set ZFSet.{u}) = rankPart W κ.ord := by
    ext x
    exact (hDom x).trans (and_congr Iff.rfl Order.lt_succ_iff)
  have hNormal (n : ℕ) : ((A).chain n).Normal :=
    show (Blocks (κ := κ) n).Normal from inferInstance
  obtain ⟨target,graph,hTrans,e,hGraph,fix,moves,lineage,measure,_,hCC⟩ :=
    actual_mathlib_coded_from_liftCore_ordinalBuckets_with_lineage (A).enc (A).injective (A).carrier (A).transitive (A).model (A).context
      actualSource_supportIndex actualSource_ordinalLabels sourceTop (actual_headTop_mem F gF) source_top_fixed
      (UniformSupportChoice.blockFix_antitone _ _) hNormal idx K
      (actualOrdinalIndex_exact (κ := κ)) Core m hm hK hω hfix hSeed hZF
  let a := checkedRankOrdinal F gF κ.ord le_rfl
  have ha : a.val = κ.ord.toZFSet := rfl
  have hMove := moves a ha
  have hMoveGraph : ZFSet.pair κ.ord.toZFSet (e a).val ∈ graph.val :=
    (hGraph _).mpr ⟨a,rfl⟩
  have hCritical : RankCriticalGraph W κ.ord (target.val : Set ZFSet.{u}) graph.val := by
    refine ⟨mathlib_exactGraph_elementary e graph.val hGraph,?_,⟨(e a).val,hMove.2.2,hMoveGraph⟩⟩
    intro β hβ
    let b := checkedRankOrdinal F gF β hβ.le
    have hb : b.val = β.toZFSet := rfl
    have hh := fix b β hβ hb
    exact (hGraph _).mpr ⟨b,congrArg (ZFSet.pair β.toZFSet) (hb.symm.trans hh.symm)⟩
  exact ⟨hZF,⟨dom,hDom'⟩,
    ⟨target,graph,hTrans,e,hGraph,hCritical,⟨(e a).val,hMove.1,hMove.2.1,hMoveGraph⟩,
      hNO' (target.val : Set ZFSet.{u}) hTrans graph hCritical,
      ⟨m,hmChosen,measure,hCC,lineage⟩⟩,hNO'⟩

#print axioms actual_Q41_from_single_head

end KaragilaYuan.GroundUltrapower.Actual.PosetPresentation
