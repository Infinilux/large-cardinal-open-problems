import KYActualGlobalUltrapowerNegative
import KYChosenActualHeadLift
import KYActualSeedMeasureLaws
import KYPositiveGlobalOrdinalBuckets

/-! The global single-head endpoint uses the same W and ordinal κ on
the positive and negative sides. The global ultrapower is the
actual quotient formed from W-admitted functions and its actual
W-owned measure. The negative is universal over such ultrapowers;
it does not require a separate set-restriction or amenability premise. -/
namespace KaragilaYuan.GroundUltrapower.Actual.PosetPresentation

open Cardinal Ordinal Filter Set
open KYGroundModel KYGroundModel.GroundDischarge KYGroundModel.Positive
open KYGroundModel.BoundedUltrapower KYGroundModel.ForcingTransfer
open KaragilaYuan.GroundUltrapower GroundConditions GroundRows
open KaragilaYuan.InternalLos KYFinalRank
open UniformSupportChoice.ActualNameBridge
open scoped FirstOrder Classical

universe u
variable {κ : Cardinal.{u}} (F : Set (GroundCondition κ))
    (gF : OrdinaryGeneric (actualSource (κ := κ)) F)

local notation "A" => actualSource (κ := κ)
local notation "X" => actualWSet A F

/-- Any global ultrapower of this W with an actual W index and measure.
The quotient and the global embedding's identity as its constant
diagonal are checked using the actual admittance operations. Neither
an already admitted set restriction nor U-choice is required. -/
def IsActualGlobalUltrapower (T : Set ZFSet.{u}) (e : X ↪ₑ[memLanguage] T) : Prop :=
  ∃ (I : Type u) (idx : I → ZFSet.{u}) (K μ : X),
    (∀ z, z ∈ K.val ↔ ∃ i, idx i = z) ∧
    ∃ O : WCodeOperations (A).codeGround.arena (A).chain F idx,
      ∃ C : BaseClosure (groundData O) WMem, ∃ U' : InternalU (groundData O),
        (∀ a : X, a.val ∈ μ.val ↔ U'.Large (fun i => idx i ∈ a.val) ∧ a.val ⊆ K.val) ∧
        ∃ c : InternalUltrapower C U' → ZFSet.{u},
          Function.Injective c ∧
          (∀ x y, c x ∈ c y ↔ ultraMem C U' x y) ∧
          (∀ y z, z ∈ c y → ∃ x, c x = z) ∧ T = Set.range c ∧
          ∀ a : X, (e a).val = c (classOf C U' (IFun.constant (groundData O) a))

theorem isActualGlobalUltrapower_of_lineage {I : Type u}
    (idx : I → ZFSet.{u}) (K μ : X) (T : Set ZFSet.{u}) (e : X ↪ₑ[memLanguage] T)
    (idxExact : ∀ z, z ∈ K.val ↔ ∃ i, idx i = z)
    (lineage : GlobalUltrapowerLineage idx K μ T e) :
    IsActualGlobalUltrapower F T e := by
  obtain ⟨O,C,U',_,same,c,hc,cm,ct,hr,diag⟩ := lineage
  exact ⟨I,idx,K,μ,idxExact,O,C,U',same,c,hc,cm,ct,hr,diag⟩

/-- The literal critical ordinal κ of a global Mathlib membership
embedding. Lower ordinals are fixed, and the actual κ moves. -/
def GlobalCriticalAt (T : Set ZFSet.{u}) (e : X ↪ₑ[memLanguage] T) : Prop :=
  (∀ β < κ.ord, ∀ x : X, x.val = β.toZFSet → (e x).val = x.val) ∧
  (∀ x : X, x.val = κ.ord.toZFSet → (e x).val ≠ x.val)

section Negative
variable (U : Ultrafilter κ.ord.ToType) (hκ : ℵ₀ < κ) (hc : CompleteBelow U κ)
    (nonnull : ∀ i : κ.ord.ToType, ({i} : Set κ.ord.ToType) ∉ (U : Filter κ.ord.ToType))
    (normal : PressingDown U)

include gF hκ hc nonnull normal in
/-- All actual global internal ultrapowers with critical point κ have
non-countably-closed transitive target, regardless of their measure
or their actual admitted index set. -/
theorem actualSource_no_globally_closed_internalUltrapower
    (T : Set ZFSet.{u}) (e : X ↪ₑ[memLanguage] T)
    (lineage : IsActualGlobalUltrapower F T e) (critical : GlobalCriticalAt F T e) :
    ¬ RelativeCountablyClosed X T := by
  obtain ⟨I,idx,K,μ,idxs,O,C,U',same,c,ci,cM,cT,rangeEq,diag⟩ := lineage
  have hT : TransitivePart T := by
    rw [rangeEq]
    rintro a b ha ⟨q,rfl⟩
    exact cT q a ha
  have amen (d : X) : ∃ g : X, ∀ z, z ∈ g.val ↔ ∃ x : X,
      x.val ∈ d.val ∧ z = ZFSet.pair x.val (e x).val := by
    obtain ⟨_,g,_,hg⟩ := actualSource_internalUltrapower_restriction F gF idx K μ idxs O C U' same c ci cM cT d
    refine ⟨g,fun z => (hg z).trans ?_⟩
    exact exists_congr (fun a => Iff.rfl.and
      (Iff.of_eq (congrArg (fun v => z = ZFSet.pair a.val v) (diag a).symm)))
  exact actualSource_no_globally_closed_mathlib_amenable F gF U hκ hc nonnull normal T hT e amen
    critical.1 (critical.2 (actualIndex F gF) rfl)

end Negative

private theorem actualGlobalOrdinalIndex_exact {κ : Cardinal.{u}} (x : ZFSet.{u}) :
    x ∈ κ.ord.toZFSet ↔ ∃ i : κ.ord.ToType, i.toOrd.val.toZFSet = x := by
  rw [Ordinal.mem_toZFSet_iff]
  constructor
  · rintro ⟨α,hα,hx⟩
    exact ⟨Ordinal.ToType.mk ⟨α,hα⟩,
      (congrArg (fun z : Set.Iio κ.ord => z.val.toZFSet)
        (Ordinal.ToType.mk.symm_apply_apply ⟨α,hα⟩)).trans hx⟩
  · rintro ⟨i,hi⟩
    exact ⟨i.toOrd.val,i.toOrd.property,hi⟩

variable (U : Ultrafilter κ.ord.ToType) (hκ : ℵ₀ < κ) (hc : CompleteBelow U κ)
    (tails : ContainsTails U) (normal : PressingDown U)
    (nonnull : ∀ i : κ.ord.ToType, ({i} : Set κ.ord.ToType) ∉ (U : Filter κ.ord.ToType))
    (i₀ : κ.ord.ToType) (hGCH : (2 : Cardinal.{u}) ^ κ = Order.succ κ)

include U hκ hc tails normal nonnull i₀ hGCH gF in
/-- Conditional whole-W endpoint of Q4.1: an elementary ultrapower of
the full source with critical point κ exists, and no genuine internal
ultrapower of this source with critical point κ has a countably closed
transitive target. The present formalization requires a single external
head-generic F and the indicated ground cardinal arithmetic. -/
theorem actual_Q41_global_from_single_head :
    ZFSyntax.WModelOfZF (fun a b : X => a.val ∈ b.val) ∧
    (∃ T : Set ZFSet.{u}, TransitivePart T ∧ T ⊆ X ∧ ZFSyntax.WModelOfZF (fun a b : T => a.val ∈ b.val) ∧
      ∃ e : X ↪ₑ[memLanguage] T,
        GlobalCriticalAt F T e ∧
        ((e (actualIndex F gF)).val.IsOrdinal ∧ κ.ord.toZFSet ∈ (e (actualIndex F gF)).val) ∧
        (∀ d : X, ∃ image graph : X, image.val = (e d).val ∧
          ∀ z, z ∈ graph.val ↔ ∃ a : X, a.val ∈ d.val ∧ z = ZFSet.pair a.val (e a).val) ∧
        (¬ RelativeCountablyClosed X T) ∧
        (∃ μ : X,
          (∀ a : X, a.val ∈ μ.val ↔ a.val ⊆ κ.ord.toZFSet ∧ κ.ord.toZFSet ∈
            ((chosenActualW_elementary U hκ hc tails normal nonnull i₀ hGCH F gF) a).val) ∧
          ActualInternalUltrafilter (actualIndex F gF) μ ∧
          WCountablyComplete (A).codeGround.arena (Blocks (κ := κ)) F KYFinalRank.natSet μ ∧
          GlobalUltrapowerLineage (fun i : κ.ord.ToType => i.toOrd.val.toZFSet) (actualIndex F gF) μ T e)) ∧
    (∀ (T : Set ZFSet.{u}) (e : X ↪ₑ[memLanguage] T),
      IsActualGlobalUltrapower F T e → GlobalCriticalAt F T e → ¬ RelativeCountablyClosed X T) := by
  let _ := productActualAction U hκ hc tails normal nonnull i₀
  let J := chosenActualHigh U hκ hc tails normal nonnull i₀ hGCH
  let gProd := chosenActualProduct_ordinary U hκ hc tails normal nonnull i₀ hGCH F gF
  let K := actualIndex F gF
  let Core := actualLiftCore U hκ hc tails normal nonnull i₀ F J gF gProd
  have hZF := actualSource_W_modelOfZF F gF
  have hNO := actualSource_no_globally_closed_internalUltrapower F gF U hκ hc nonnull normal
  have hK : K.val = κ.ord.toZFSet := rfl
  have hω : Ordinal.omega0 < κ.ord := Cardinal.omega0_lt_ord.mpr hκ
  let idx (i : κ.ord.ToType) := i.toOrd.val.toZFSet
  obtain ⟨μ,hμBase,_,_,_,_⟩ := actual_seed_measure_laws U hκ hc tails normal nonnull i₀ F J gF gProd
  have hμ (a : X) : a.val ∈ μ.val ↔ a.val ⊆ K.val ∧
      (actualSeedAmbient U hκ hc tails normal nonnull i₀ F J).rel Core.seed (Core.j a) :=
    (hμBase a).trans (Iff.rfl.and
      (actualLiftCore_seed_criterion U hκ hc tails normal nonnull i₀ F J gF gProd a).symm)
  have hμChosen (a : X) : a.val ∈ μ.val ↔ a.val ⊆ κ.ord.toZFSet ∧ κ.ord.toZFSet ∈
      ((chosenActualW_elementary U hκ hc tails normal nonnull i₀ hGCH F gF) a).val := hμBase a
  have hfix (x : X) (hx : x.val ∈ K.val) : Ambient.toZFSet (Core.j x).val = x.val :=
    actualLiftCore_fixes_below U hκ hc tails normal nonnull i₀ F J gF gProd x hx
  have hSeed : Ambient.toZFSet Core.seed.val = κ.ord.toZFSet :=
    actualLiftCore_seed U hκ hc tails normal nonnull i₀ F J gF gProd
  have hNormal (n : ℕ) : ((A).chain n).Normal :=
    show (Blocks (κ := κ) n).Normal from inferInstance
  obtain ⟨T,hT,TZF,e,fix,moves,restrict,lineage,measure,hCC⟩ :=
    actual_mathlib_coded_global_from_liftCore_ordinalBuckets (A).enc (A).injective (A).carrier
      (A).transitive (A).model (A).context actualSource_supportIndex actualSource_ordinalLabels
      sourceTop (actual_headTop_mem F gF) source_top_fixed
      (UniformSupportChoice.blockFix_antitone _ _) hNormal idx K
      (actualGlobalOrdinalIndex_exact (κ := κ)) Core μ hμ hK hω hfix hSeed hZF
  have actualLineage : IsActualGlobalUltrapower F T e :=
    isActualGlobalUltrapower_of_lineage F idx K μ T e actualGlobalOrdinalIndex_exact lineage
  have critical : GlobalCriticalAt F T e := by
    refine ⟨?_,?_⟩
    · intro β hβ x hx
      apply fix x
      change x.val ∈ κ.ord.toZFSet
      rw [hx]
      exact Ordinal.toZFSet_mem_toZFSet_iff.mpr hβ
    · intro x hx
      have hx' : x = K := Subtype.ext hx
      exact hx'.symm ▸ moves.2.2
  have sub : T ⊆ X := globalUltrapowerLineage_subclass hZF K μ T e lineage (by
    intro a
    obtain ⟨image,_,himage,_⟩ := restrict a
    exact himage ▸ image.property)
  exact ⟨hZF,⟨T,hT,sub,TZF,e,critical,⟨moves.1,moves.2.1⟩,restrict,
    hNO T e actualLineage critical,⟨μ,hμChosen,measure,hCC,lineage⟩⟩,hNO⟩

#print axioms actualSource_no_globally_closed_internalUltrapower
#print axioms actual_Q41_global_from_single_head
end KaragilaYuan.GroundUltrapower.Actual.PosetPresentation
