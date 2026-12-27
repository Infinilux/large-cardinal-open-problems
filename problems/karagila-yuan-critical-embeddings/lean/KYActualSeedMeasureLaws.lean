import KYActualSeedMeasure
import KYSeedNormality

set_option quotPrecheck false
set_option maxHeartbeats 1300000
set_option Elab.async false

/-! The actual critical ordinal and the actual ultrapower seed in the
factorized symmetric extensions, then the seed measure in the same W. -/
namespace KaragilaYuan.GroundUltrapower.Actual.PosetPresentation

open Cardinal Ordinal Filter Set KYGroundModel KYGroundModel.GroundDischarge
open KYGroundModel.ForcingTransfer KYForcingNames
open KaragilaYuan.GroundUltrapower
open GroundConditions GroundRows LiftedFactorization RowActionTables ActionPresentation
open KYGroundModel.BoundedUltrapower KYGroundModel.WBaseClosure
open UniformSupportChoice.ActualNameBridge (WIndexedUltra WCountablyComplete)
open KaragilaYuan.InternalLos
open scoped Classical

noncomputable section
universe u
variable {κ : Cardinal.{u}} (U : Ultrafilter κ.ord.ToType) (hκ : ℵ₀ < κ)
variable (hc : CompleteBelow U κ)
variable (tails : ContainsTails U) (normal : PressingDown U)
variable (nonnull : ∀ i : κ.ord.ToType, ({i} : Set κ.ord.ToType) ∉ (U : Filter κ.ord.ToType))
variable (i₀ : κ.ord.ToType)

local notation "P" => GroundCondition κ
local notation "R" => TypedHigh U
local notation "A" => actualSource (κ := κ)
local notation "B" => actualProduct U hκ hc tails normal nonnull i₀
local notation "BaseArena" => (A).codeGround.arena
local notation "H" => Blocks (κ := κ)
local notation "Qtop" => (sourceTop (κ := κ),typedHighTop U)

variable (F : Set (GroundCondition κ)) (J : Set (TypedHigh U))
variable (gF : OrdinaryGeneric (actualSource (κ := κ)) F)
variable (gFJ : let _ : MulAction (GroupGerm U) (GroundCondition κ × TypedHigh U) := productActualAction U hκ hc tails normal nonnull i₀
  OrdinaryGeneric (actualProduct U hκ hc tails normal nonnull i₀) (F ×ˢ J))

local notation "X" => actualWSet A F
local notation "Y" => actualWSet B (F ×ˢ J)
local notation "d" => actualLiftData_of_ordinary U hκ hc tails normal nonnull i₀ F J gF gFJ

local notation "LiftMap" => actualSeedLiftMap U hκ hc tails normal nonnull i₀ F J gF gFJ
local notation "SeedVal" => actualSeed U hκ hc tails normal nonnull i₀ F J gF gFJ
local notation "K" => actualIndex F gF

private def indexCode (i : κ.ord.ToType) : ZFSet.{u} := i.toOrd.val.toZFSet

private theorem actualIndex_enum (x : ZFSet.{u}) : x ∈ κ.ord.toZFSet ↔
    ∃ i : κ.ord.ToType, indexCode i = x := by
  rw [Ordinal.mem_toZFSet_iff]
  constructor
  · rintro ⟨α,hα,hx⟩
    exact ⟨Ordinal.ToType.mk ⟨α,hα⟩,
      (congrArg (fun z : Set.Iio κ.ord => z.val.toZFSet)
        (Ordinal.ToType.mk.symm_apply_apply ⟨α,hα⟩)).trans hx⟩
  · rintro ⟨i,hi⟩
    exact ⟨i.toOrd.val,i.toOrd.property,hi⟩

private theorem actual_source_name_action (g : Rows κ) (a : Name P) :
    (BaseArena).admits a → (BaseArena).admits (g • a) :=
  fun _ => CanonicalDecoder.Construction.admitted_in_full_ground conditionCode conditionCode_injective
    sourceTransitive _

private theorem actual_source_groundSep : GroundSeparation BaseArena (Generated H) := by
  intro n φ ρ a hρ ha
  exact CanonicalDecoder.Construction.admitted_in_full_ground conditionCode conditionCode_injective
    sourceTransitive _

/-- The *same* actual seed-defined set decides all internal relative
complements, is countably complete on its internal sequence graphs, and
has the normal positive-fiber property. -/
theorem actual_seed_measure_laws :
    let _ : MulAction (GroupGerm U) (P × R) := productActualAction U hκ hc tails normal nonnull i₀
    ∃ M : X,
      (∀ a : X, a.val ∈ M.val ↔ a.val ⊆ (K).val ∧ (SeedVal).val ∈ ((LiftMap) a).val) ∧
      WIndexedUltra BaseArena H F (indexCode (κ := κ)) M ∧
      WCountablyComplete BaseArena H F KYFinalRank.natSet M ∧
      ((K).val ∈ M.val) ∧
      (∀ a f : X, a.val ∈ M.val →
        (∀ x : X, x.val ∈ a.val → ∃ y : X, y.val ∈ x.val ∧ applicationAt Mem applicationF f x y) →
        ∃ y b : X, y.val ∈ (K).val ∧ b.val ∈ M.val ∧
          ∀ x : X, x.val ∈ b.val ↔ x.val ∈ a.val ∧ applicationAt Mem applicationF f x y) := by
  let _ : MulAction (GroupGerm U) (P × R) := productActualAction U hκ hc tails normal nonnull i₀
  have model : ZFSyntax.WModelOfZF (@Mem X) := actualSource_W_modelOfZF F gF
  obtain ⟨M,hM⟩ := actual_derived_seed_set U hκ hc tails normal nonnull i₀ F J gF gFJ
  have hTrans : Tr X := actualSource_transitive F
  obtain ⟨power,hPower⟩ := powers_of_zf hTrans model (K)
  let zero : X := actualSourceCheckValue F gF ∅
  let omega : X := actualSourceCheckValue F gF KYFinalRank.ωSet
  let nn (n : ℕ) : X := actualSourceCheckValue F gF (KYFinalRank.natSet n)
  have hIndex : ∀ a : X, Mem a (K) ↔ ∃ i : κ.ord.ToType, indexCode i = a.val :=
    fun a => actualIndex_enum a.val
  have hSeed : Mem (SeedVal) ((LiftMap) (K)) :=
    actualSeed_mem_image U hκ hc tails normal nonnull i₀ F J gF gFJ
  have hElem : ∀ {n} (φ : Formula n) (ρ : Fin n → X),
      realize Mem φ (fun i => (LiftMap) (ρ i)) ↔ realize Mem φ ρ :=
    actualSeedLift_elementary U hκ hc tails normal nonnull i₀ F J gF gFJ
  have hDer (a : X) : Mem a M ↔ Mem a power ∧ Mem (SeedVal) ((LiftMap) a) :=
    (hM a).trans ((hPower a).symm.and Iff.rfl)
  have hFix (a : X) (ha : a.val ∈ (K).val) : ((LiftMap) a).val = a.val :=
    actual_lift_fixes_below U hκ hc tails normal nonnull i₀ F J gF gFJ a ha
  have sourceNat (a : X) : Mem a omega ↔ ∃ n, nn n = a := by
    exact (KYFinalRank.mem_ωSet a.val).trans
      ⟨fun ⟨n,hn⟩ => ⟨n,Subtype.ext hn.symm⟩,
        fun ⟨n,hn⟩ => ⟨n,(congrArg Subtype.val hn).symm⟩⟩
  have hω : omega.val ∈ (K).val :=
    Ordinal.toZFSet_mem_toZFSet_iff.mpr (Cardinal.omega0_lt_ord.mpr hκ)
  have hNat (n : ℕ) : (nn n).val ∈ (K).val :=
    (ZFSet.isOrdinal_toZFSet κ.ord).isTransitive.mem_trans
      ((KYFinalRank.mem_ωSet _).mpr ⟨n,rfl⟩) hω
  have targetNat (a : Y) (ha : Mem a ((LiftMap) omega)) :
      ∃ n, (LiftMap) (nn n) = a := by
    have ha' : a.val ∈ omega.val := hFix omega hω ▸ ha
    obtain ⟨n,hn⟩ := (KYFinalRank.mem_ωSet a.val).mp ha'
    exact ⟨n,Subtype.ext ((hFix (nn n) (hNat n)).trans hn.symm)⟩
  have seqApp (seq : X) (a : ℕ → X)
      (rows : ∀ z, z ∈ seq.val ↔ ∃ n, ZFSet.pair (nn n).val (a n).val = z)
      (k : ℕ) (y : X) : applicationAt Mem applicationF seq (nn k) y ↔ y = a k := by
    have eq : applicationAt Mem applicationF seq (nn k) y ↔ 
        ZFSet.pair (nn k).val y.val ∈ seq.val := applicationF_correct model seq (nn k) y
    refine (eq.trans (rows _)).trans ?_
    constructor
    · rintro ⟨n,e⟩
      obtain ⟨hn,hy⟩ := ZFSet.pair_inj.mp e
      have eq : n = k := KYFinalRank.natSet_inj hn
      exact Subtype.ext (eq ▸ hy.symm)
    · rintro rfl
      exact ⟨k,rfl⟩
  have hUltra : WIndexedUltra BaseArena H F (indexCode (κ := κ)) M :=
    derivedSeed_indexedUltra BaseArena H F (indexCode (κ := κ)) M (K) zero rfl hIndex
      Mem (LiftMap) (SeedVal) hSeed hElem power hPower hDer
  have hComplete : WCountablyComplete BaseArena H F KYFinalRank.natSet M :=
    derivedSeed_countablyComplete BaseArena H F (UniformSupportChoice.blockFix_antitone _ _)
      (fun n => inferInstance) actual_source_name_action ground_action_is_order actual_source_groundSep
      gF.truthGeneric M (K) omega power nn sourceNat Mem (LiftMap) (SeedVal)
      hSeed targetNat hElem hPower hDer applicationF seqApp
  exact ⟨M,hM,hUltra,hComplete,(hM (K)).mpr ⟨fun _ hx => hx,hSeed⟩,
    derived_measure_normal_fiber model (LiftMap) (SeedVal) (K) M rfl hFix hElem hTrans hM applicationF⟩

#print axioms actual_seed_measure_laws

end
end KaragilaYuan.GroundUltrapower.Actual.PosetPresentation
