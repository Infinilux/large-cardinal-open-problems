import KYActualCheckImage
import KYActualSameWAmenability
import KYWActualLiftCodes
import KYSeedCountable
import KYCodedPositiveZF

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

include gF in
theorem actual_headTop_mem : sourceTop ∈ F := by
  obtain ⟨p,hp⟩ := gF.nonempty
  exact gF.up hp (sourceTop_greatest p)

include hκ hc tails normal nonnull i₀ F gFJ in
theorem actual_tailTop_mem : typedHighTop U ∈ J := by
  let _ : MulAction (GroupGerm U) (P × R) := productActualAction U hκ hc tails normal nonnull i₀
  have gt : OrdinaryGeneric (B) (F ×ˢ J) := gFJ
  obtain ⟨⟨p,t⟩,hpt⟩ := gt.nonempty
  have h := gt.up hpt (show (p,t) ≤ (p,typedHighTop U) from ⟨le_rfl,typedHighTop_greatest U t⟩)
  exact h.2

def actualSourceCheckValue (x : ZFSet.{u}) : X :=
  ⟨x,(inW_iff_image BaseArena (Generated H) F x).mpr ⟨Name.check sourceTop x,
    source_check_pool x,Name.val_check (actual_headTop_mem F gF) x⟩⟩

def actualProductCheckValue (x : ZFSet.{u}) :
    let _ : MulAction (GroupGerm U) (P × R) := productActualAction U hκ hc tails normal nonnull i₀
    x ∈ (B).carrier → Y := by
  let _ : MulAction (GroupGerm U) (P × R) := productActualAction U hκ hc tails normal nonnull i₀
  change x ∈ (B).carrier → Y
  intro hx
  have ht : Qtop ∈ F ×ˢ J :=
    ⟨actual_headTop_mem F gF,actual_tailTop_mem U hκ hc tails normal nonnull i₀ F J gFJ⟩
  exact ⟨x,(inW_iff_image (B).codeGround.arena (Generated (B).chain) (F ×ˢ J) x).mpr
    ⟨Name.check Qtop x,product_check_pool U hκ hc tails normal nonnull i₀ x hx,
      Name.val_check ht x⟩⟩

private def srcValue (x : X) : FirstOrder.values (A).Pool F :=
  ⟨x.val,(inW_iff_image BaseArena (Generated H) F x.val).mp x.property⟩

private def dstValue :
    let _ : MulAction (GroupGerm U) (P × R) := productActualAction U hκ hc tails normal nonnull i₀
    FirstOrder.values (B).Pool (F ×ˢ J) → Y := by
  let _ : MulAction (GroupGerm U) (P × R) := productActualAction U hκ hc tails normal nonnull i₀
  change FirstOrder.values (B).Pool (F ×ˢ J) → Y
  intro x
  exact ⟨x.val,(inW_iff_image (B).codeGround.arena (Generated (B).chain) (F ×ˢ J) x.val).mpr x.property⟩

/-- Underlying map of the actual elementary lift, with the actual W-type
as source and actual product-extension W-type as target. -/
def actualSeedLiftMap :
    let _ : MulAction (GroupGerm U) (P × R) := productActualAction U hκ hc tails normal nonnull i₀
    X → Y := by
  let _ : MulAction (GroupGerm U) (P × R) := productActualAction U hκ hc tails normal nonnull i₀
  exact fun x => dstValue U hκ hc tails normal nonnull i₀ F J ((d).elementaryLift (srcValue F x))

local notation "j" => actualSeedLiftMap U hκ hc tails normal nonnull i₀ F J gF gFJ

theorem actualSeedLift_elementary {n : ℕ} (φ : Formula n) (ρ : Fin n → X) :
    let _ : MulAction (GroupGerm U) (P × R) := productActualAction U hκ hc tails normal nonnull i₀
    realize (@Mem Y) φ (fun i => (j) (ρ i)) ↔ realize (@Mem X) φ ρ := by
  let _ : MulAction (GroupGerm U) (P × R) := productActualAction U hκ hc tails normal nonnull i₀
  change realize (WMem (V := (B).codeGround.arena) (S := Generated (B).chain) (F := F ×ˢ J))
      φ (fun i => (j) (ρ i)) ↔ realize (WMem (V  := BaseArena) (S := Generated H) (F := F)) φ ρ
  have t := satW_translate (B).codeGround.arena (Generated (B).chain) (F ×ˢ J) φ (fun i => (j) (ρ i))
  have s := satW_translate BaseArena (Generated H) F φ ρ
  have h := ((d).elementaryLift_elementary (translateFormula φ) (fun i => srcValue F (ρ i))).symm
  change FirstOrder.Sat (FirstOrder.values (B).Pool (F ×ˢ J)) (translateFormula φ)
    (fun i => ((j) (ρ i)).val) ↔ FirstOrder.Sat (FirstOrder.values (A).Pool F)
    (translateFormula φ) (fun i => (ρ i).val) at h
  rw [admittedHS_values (B).codeGround.arena (Generated (B).chain) (F ×ˢ J),
    admittedHS_values BaseArena (Generated (A).chain) F] at h
  exact t.symm.trans (h.trans s)

theorem actualSeedLift_check_value (x : ZFSet.{u}) :
    let _ : MulAction (GroupGerm U) (P × R) := productActualAction U hκ hc tails normal nonnull i₀
    ((j) (actualSourceCheckValue F gF x)).val =
      groundCollapse U hκ hc (Germ.const x) := by
  let _ : MulAction (GroupGerm U) (P × R) := productActualAction U hκ hc tails normal nonnull i₀
  let τ : Name P := Name.check sourceTop x
  have eq : srcValue F (actualSourceCheckValue F gF x) =
      (⟨Name.val F τ,⟨τ,source_check_pool x,rfl⟩⟩ : FirstOrder.values (A).Pool F) :=
    Subtype.ext (Name.val_check (actual_headTop_mem F gF) x).symm
  change ((d).elementaryLift (srcValue F (actualSourceCheckValue F gF x))).val = _
  refine (congrArg (fun a => ((d).elementaryLift a).val) eq).trans ?_
  refine ((d).elementaryLift_val τ (source_check_pool x)).trans ?_
  change Name.val (F ×ˢ J)
      ((actualProductTransport U hκ hc tails normal nonnull i₀).nameImage (Name.check sourceTop x)) = _
  have ht : Qtop ∈ F ×ˢ J :=
    ⟨actual_headTop_mem F gF,actual_tailTop_mem U hκ hc tails normal nonnull i₀ F J gFJ⟩
  exact (congrArg (Name.val (F ×ˢ J)) (actual_nameImage_check U hκ hc tails normal nonnull i₀ x)).trans
    (Name.val_check ht _)

theorem actualSeedLift_amenable (a : X) :
    let _ : MulAction (GroupGerm U) (P × R) := productActualAction U hκ hc tails normal nonnull i₀
    ∃ graph : X, ∀ z, z ∈ graph.val ↔ ∃ x : X, x.val ∈ a.val ∧
      z = ZFSet.pair x.val ((j) x).val := by
  let _ : MulAction (GroupGerm U) (P × R) := productActualAction U hκ hc tails normal nonnull i₀
  change ∃ graph : X, ∀ z, z ∈ graph.val ↔ ∃ x : X, x.val ∈ a.val ∧
    z = ZFSet.pair x.val ((j) x).val
  obtain ⟨τ,hτ,he⟩ := (inW_iff_image BaseArena (Generated H) F a.val).mp a.property
  obtain ⟨graph,hGraph,hGraph'⟩ := actual_amenableOnDomain U hκ hc tails normal nonnull i₀ F J
    (actual_tailTop_mem U hκ hc tails normal nonnull i₀ F J gFJ) gF.truthGeneric gFJ.truthGeneric τ hτ
  refine ⟨⟨graph,hGraph⟩,fun z => (hGraph' z).trans ?_⟩
  rw [he]
  constructor
  · rintro ⟨x,hx,hz⟩
    let a' : X := ⟨x.val,(inW_iff_image BaseArena (Generated H) F x.val).mpr x.property⟩
    exact ⟨a',hx,hz⟩
  · rintro ⟨x,hx,hz⟩
    exact ⟨srcValue F x,hx,hz⟩

theorem actual_j_value_in_source (a : X) :
    let _ : MulAction (GroupGerm U) (P × R) := productActualAction U hκ hc tails normal nonnull i₀
    ((j) a).val ∈ X := by
  let _ : MulAction (GroupGerm U) (P × R) := productActualAction U hκ hc tails normal nonnull i₀
  obtain ⟨τ,hτ,hv⟩ := ((d).elementaryLift (srcValue F a)).property
  exact hv ▸ actual_productValue_in_source U hκ hc tails normal nonnull i₀ F J hτ

def actualSeed :
    let _ : MulAction (GroupGerm U) (P × R) := productActualAction U hκ hc tails normal nonnull i₀
    Y := by
  let _ : MulAction (GroupGerm U) (P × R) := productActualAction U hκ hc tails normal nonnull i₀
  apply actualProductCheckValue U hκ hc tails normal nonnull i₀ F J gF gFJ κ.ord.toZFSet
  exact ⟨ordinalSeed U,groundCollapse_seed U hκ hc tails normal i₀⟩

def actualIndex : X :=
  actualSourceCheckValue F gF κ.ord.toZFSet

local notation "index" => actualIndex F gF
local notation "seed" => actualSeed U hκ hc tails normal nonnull i₀ F J gF gFJ

theorem actualSeed_mem_image :
    let _ : MulAction (GroupGerm U) (P × R) := productActualAction U hκ hc tails normal nonnull i₀
    (seed).val ∈ ((j) index).val := by
  let _ : MulAction (GroupGerm U) (P × R) := productActualAction U hκ hc tails normal nonnull i₀
  change κ.ord.toZFSet ∈ ((j) (actualSourceCheckValue F gF κ.ord.toZFSet)).val
  have he : Rel U (ordinalSeed U) (Germ.const κ.ord.toZFSet) :=
    (rel_repr U (fun a => a.toOrd.val.toZFSet) (fun _ => κ.ord.toZFSet)).2
      (Eventually.of_forall (fun a => Ordinal.toZFSet_mem_toZFSet_iff.mpr a.toOrd.property))
  rw [actualSeedLift_check_value]
  have hh := (groundCollapse_mem U hκ hc (ordinalSeed U) (Germ.const κ.ord.toZFSet)).mpr he
  rw [groundCollapse_seed U hκ hc tails normal i₀] at hh
  exact hh

theorem actual_lift_fixes_below (a : X) (ha : a.val ∈ (index).val) :
    let _ : MulAction (GroupGerm U) (P × R) := productActualAction U hκ hc tails normal nonnull i₀
    ((j) a).val = a.val := by
  let _ : MulAction (GroupGerm U) (P × R) := productActualAction U hκ hc tails normal nonnull i₀
  change a.val ∈ κ.ord.toZFSet at ha
  obtain ⟨α,hα,he⟩ := Ordinal.mem_toZFSet_iff.mp ha
  have h : a = actualSourceCheckValue F gF α.toZFSet := Subtype.ext he.symm
  rw [h,actualSeedLift_check_value,groundCollapse_below_ord U hκ hc hα]
  rfl

theorem actualSource_transitive : Tr X := fun _ _ ha hb => transitive hb ha

/-- The derived seed measure is the actual internal set formed by
Separation on the actual internal powerset and the amenable graph of the
very same lift. No seed-defined set is an input. -/
theorem actual_derived_seed_set :
    let _ : MulAction (GroupGerm U) (P × R) := productActualAction U hκ hc tails normal nonnull i₀
    ∃ M : X, ∀ a : X, a.val ∈ M.val ↔ a.val ⊆ (index).val ∧ (seed).val ∈ ((j) a).val := by
  let _ : MulAction (GroupGerm U) (P × R) := productActualAction U hκ hc tails normal nonnull i₀
  change ∃ M : X, ∀ a : X, a.val ∈ M.val ↔ a.val ⊆ (index).val ∧ (seed).val ∈ ((j) a).val
  have model : ZFSyntax.WModelOfZF (@Mem X) := actualSource_W_modelOfZF F gF
  obtain ⟨power,hPower⟩ := powers_of_zf (actualSource_transitive F) model index
  obtain ⟨graph,hGraph⟩ := actualSeedLift_amenable U hκ hc tails normal nonnull i₀ F J gF gFJ power
  let seed' : X := index
  obtain ⟨M,hM⟩ := sep_of_zf model (derivedSeedFormula applicationF) (vec2 seed' graph) power
  refine ⟨M,fun a => ?_⟩
  change Mem a M ↔ a.val ⊆ (index).val ∧ (seed).val ∈ ((j) a).val
  rw [hM a,hPower a]
  change a.val ⊆ (index).val ∧ realize Mem (derivedSeedFormula applicationF) (vec3 a seed' graph) ↔ _
  rw [realize_derivedSeedFormula]
  apply and_congr_right
  intro ha
  constructor
  · rintro ⟨y,hy,hseed⟩
    have hpair := (applicationF_correct model graph a y).mp hy
    obtain ⟨x,_,he⟩ := (hGraph _).mp hpair
    obtain ⟨hx,hy'⟩ := ZFSet.pair_inj.mp he
    have ex : a = x := Subtype.ext hx
    subst x
    change (seed).val ∈ y.val at hseed
    rwa [hy'] at hseed
  · intro hs
    let y : X := ⟨((j) a).val,actual_j_value_in_source U hκ hc tails normal nonnull i₀ F J gF gFJ a⟩
    exact ⟨y,(applicationF_correct model graph a y).mpr ((hGraph _).mpr ⟨a,(hPower a).mpr ha,rfl⟩),hs⟩

#print axioms actualSeedLift_check_value
#print axioms actualSeed_mem_image
#print axioms actual_lift_fixes_below
#print axioms actual_derived_seed_set

end
end KaragilaYuan.GroundUltrapower.Actual.PosetPresentation
