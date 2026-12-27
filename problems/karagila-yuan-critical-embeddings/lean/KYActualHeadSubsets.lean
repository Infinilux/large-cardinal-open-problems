import KYActualGroundSize
import KYGroundMatchedTail
import KYClosedDecision

/-! Every actual ground subset of the κ-sized literal head code is in
the transitive ground ultrapower. This is not an existence theorem for
an ambient generic filter. -/
namespace KaragilaYuan.GroundUltrapower.Actual.HeadSubsets

open Filter Cardinal Ordinal
open Set hiding Elem
open KYGroundModel.BoundedUltrapower
open KaragilaYuan.InternalLos
open GroundConditions
open scoped Classical

universe u
variable {κ : Cardinal.{u}} (V : Ultrafilter κ.ord.ToType)
variable (hκ : ℵ₀ < κ) (hc : CompleteBelow V κ)
local notation "c" => groundCollapse V hκ hc
local notation "M" => Set.range c

/-- Internal Replacement takes the actual range of a graph over an
actual domain; extraction of pointwise values is not an AC axiom. -/
theorem graphRange_in_model {X : Set ZFSet.{u}}
    (hTr : Tr X) (hPair : Pairs X) (hRepl : Repl X) {J : Type u}
    (idx val : J → Elem X) (hinj : Function.Injective idx)
    (dom graph : Elem X)
    (hdom : ∀ x : Elem X, Mem x dom ↔ ∃ j, idx j = x)
    (hgraph : ∀ z : ZFSet.{u}, z ∈ graph.val ↔
      ∃ j, z = ZFSet.pair (idx j).val (val j).val) :
    ∃ R : Elem X, ∀ z : ZFSet.{u}, z ∈ R.val ↔ ∃ j, (val j).val = z := by
  let app : Formula 3 := pairInF 1 0 2
  let params : Fin 1 → Elem X := fun _ => graph
  have appSpec (x y : Elem X) :
      realize Mem app (extend y (extend x params)) ↔
        ∃ j, idx j = x ∧ val j = y := by
    change realize Mem (pairInF 1 0 2) (extend y (extend x params)) ↔ _
    rw [realize_pairInF hTr hPair]
    change ZFSet.pair x.val y.val ∈ graph.val ↔ _
    rw [hgraph]
    constructor
    · rintro ⟨j,hj⟩
      exact ⟨j,Subtype.ext (ZFSet.pair_inj.1 hj).1.symm,Subtype.ext (ZFSet.pair_inj.1 hj).2.symm⟩
    · rintro ⟨j,rfl,rfl⟩
      exact ⟨j,rfl⟩
  obtain ⟨R,hR⟩ := hRepl app params dom (fun x hx => by
    obtain ⟨j,rfl⟩ := (hdom x).1 hx
    refine ⟨val j,(appSpec _ _).2 ⟨j,rfl,rfl⟩,?_⟩
    intro y hy
    obtain ⟨i,hi,hv⟩ := (appSpec _ _).1 hy
    exact hv.symm.trans (congrArg val (hinj hi)))
  refine ⟨R,fun z => ?_⟩
  constructor
  · intro hz
    let y : Elem X := ⟨z,hTr hz R.property⟩
    obtain ⟨x,_,hApp⟩ := (hR y).1 hz
    obtain ⟨j,_,hy⟩ := (appSpec x y).1 hApp
    exact ⟨j,congrArg Subtype.val hy⟩
  · rintro ⟨j,rfl⟩
    exact (hR (val j)).2 ⟨idx j,(hdom _).2 ⟨j,rfl⟩,(appSpec _ _).2 ⟨j,rfl,rfl⟩⟩

theorem head_element_in_model (hi : κ.IsInaccessible) {x : ZFSet.{u}}
    (hx : x ∈ forcingCode κ) : x ∈ M := by
  obtain ⟨p,rfl⟩ := ZFSet.mem_range.1 hx
  exact ⟨Germ.const (conditionCode p),
    const_fixed_of_rank_lt V hκ hc hi (conditionCode_rank_lt hi p)⟩

theorem ground_head_subset_in_model (normal : PressingDown V)
    (hn : ∀ i : κ.ord.ToType, ({i} : Set κ.ord.ToType) ∉ (V : Filter κ.ord.ToType))
    {S : ZFSet.{u}} (hS : S ⊆ forcingCode κ) : S ∈ M := by
  have hi := NormalMeasureMahlo.inaccessible_of_complete_nonprincipal V hκ hc hn
  by_cases hs : S.Nonempty
  · let shr := equivShrink.{u} ↥S
    let _ : Nonempty (Shrink.{u} ↥S) := ⟨shr ⟨hs.choose,hs.choose_spec⟩⟩
    have hsize : Cardinal.mk (Shrink.{u} ↥S) ≤ Cardinal.mk κ.ord.ToType := by
      rw [Cardinal.mk_ord_toType]
      exact (ZFSet.card_mono hS).trans (forcingCode_card_le hi)
    obtain ⟨f,hf⟩ := KYClosedDecision.exists_ground_cover hsize
    let idx (i : κ.ord.ToType) : Elem M :=
      ⟨i.toOrd.val.toZFSet,groundCollapse_lit_ordinal V hκ hc i.toOrd.val⟩
    let s (i : κ.ord.ToType) : Elem M :=
      ⟨(shr.symm (f i)).val,head_element_in_model V hκ hc hi
        (hS (shr.symm (f i)).property)⟩
    let dom : Elem M := ⟨κ.ord.toZFSet,groundCollapse_lit_ordinal V hκ hc κ.ord⟩
    have hDom (x : Elem M) : Mem x dom ↔ ∃ i, idx i = x := by
      change x.val ∈ κ.ord.toZFSet ↔ _
      rw [Ordinal.mem_toZFSet_iff]
      constructor
      · rintro ⟨i,hi,he⟩
        refine ⟨Ordinal.ToType.mk ⟨i,hi⟩,Subtype.ext ?_⟩
        exact (congrArg (fun j : Set.Iio κ.ord => j.val.toZFSet)
          (Ordinal.ToType.mk.symm_apply_apply ⟨i,hi⟩)).trans he
      · rintro ⟨i,rfl⟩
        exact ⟨i.toOrd.val,i.toOrd.property,rfl⟩
    have idxInj : Function.Injective idx := by
      intro i j h
      exact Ordinal.ToType.mk.symm.injective (Subtype.ext
        (Ordinal.toZFSet_injective (congrArg (fun x : Elem M => x.val) h)))
    obtain ⟨graph,hGraph⟩ := ground_short_ordinal_graph V hκ hc hn normal
      (γ := κ.ord) (Cardinal.ord_lt_ord.2 (Order.lt_succ κ)) s
    have hGraphSpec (z : ZFSet.{u}) : z ∈ graph.val ↔
        ∃ j, z = ZFSet.pair (idx j).val (s j).val := hGraph z
    obtain ⟨R,hR⟩ := graphRange_in_model (groundCollapse_transitive V hκ hc)
      (groundCollapse_pairs V hκ hc) (groundCollapse_replacement V hκ hc)
      idx s idxInj dom graph hDom hGraphSpec
    have he : R.val = S := by
      ext z
      rw [hR]
      constructor
      · rintro ⟨i,rfl⟩
        exact (shr.symm (f i)).property
      · intro hz
        obtain ⟨i,hei⟩ := hf (shr ⟨z,hz⟩)
        refine ⟨i,?_⟩
        change (shr.symm (f i)).val = z
        rw [hei,shr.symm_apply_apply]
    exact he ▸ R.property
  · have he : S = ∅ := ZFSet.ext (fun z => iff_of_false (fun hz => hs ⟨z,hz⟩) (ZFSet.notMem_empty _))
    rw [he,← Ordinal.toZFSet_zero]
    exact groundCollapse_lit_ordinal V hκ hc 0

#print axioms ground_head_subset_in_model
end KaragilaYuan.GroundUltrapower.Actual.HeadSubsets
