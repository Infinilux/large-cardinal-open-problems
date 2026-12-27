import KYActualSeedMeasure
import KYFactorZFSetBridge

namespace KaragilaYuan.InternalLos.Ambient

open KYGroundModel.BoundedUltrapower

universe u
variable {Y : Set ZFSet.{u}}

def targetOfZFSet (hY : Tr Y) : Target.{u} where
  has x := toZFSet x ∈ Y
  transitive hb ha := hY ((mem_toZFSet_iff _ _).mpr ha) hb

noncomputable def targetOfZFSet_equiv (hY : Tr Y) : Elem Y ≃ (targetOfZFSet hY).Carrier where
  toFun a := ⟨zfSetEquiv.symm a.val,by
    change zfSetEquiv (zfSetEquiv.symm a.val) ∈ Y
    simpa only [Equiv.apply_symm_apply] using a.property⟩
  invFun b := ⟨toZFSet b.val,b.property⟩
  left_inv a := Subtype.ext (zfSetEquiv.apply_symm_apply a.val)
  right_inv b := Subtype.ext (zfSetEquiv.symm_apply_apply b.val)

theorem targetOfZFSet_value (hY : Tr Y) (a : Elem Y) :
    toZFSet ((targetOfZFSet_equiv hY) a).val = a.val :=
  zfSetEquiv.apply_symm_apply a.val

theorem targetOfZFSet_mem (hY : Tr Y) (a b : Elem Y) :
    (targetOfZFSet hY).rel ((targetOfZFSet_equiv hY) a) ((targetOfZFSet_equiv hY) b) ↔ Mem a b := by
  rw [Target.rel,← mem_toZFSet_iff,targetOfZFSet_value,targetOfZFSet_value]
  rfl

end KaragilaYuan.InternalLos.Ambient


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

local notation "LiftMap" => actualSeedLiftMap U hκ hc tails normal nonnull i₀ F J gF gFJ
local notation "SeedVal" => actualSeed U hκ hc tails normal nonnull i₀ F J gF gFJ
local notation "K" => actualIndex F gF

theorem actualProduct_transitive :
    let _ : MulAction (GroupGerm U) (P × R) := productActualAction U hκ hc tails normal nonnull i₀
    Tr Y := by
  let _ : MulAction (GroupGerm U) (P × R) := productActualAction U hκ hc tails normal nonnull i₀
  change Tr Y
  exact fun _ _ ha hb => transitive hb ha

def actualSeedAmbient :
    let _ : MulAction (GroupGerm U) (P × R) := productActualAction U hκ hc tails normal nonnull i₀
    Ambient.Target.{u} := by
  let _ : MulAction (GroupGerm U) (P × R) := productActualAction U hκ hc tails normal nonnull i₀
  exact Ambient.targetOfZFSet (actualProduct_transitive U hκ hc tails normal nonnull i₀ F J)

local notation "N" => actualSeedAmbient U hκ hc tails normal nonnull i₀ F J

/-- The exact actual lift and its literal critical seed in the established
ambient interface for the internal ultrapower. Generic filters are
supplied relative to the chosen ground; no ambient-generic existence is
claimed in the full Mathlib ZF-set universe. -/
def actualLiftCore :
    let _ : MulAction (GroupGerm U) (P × R) := productActualAction U hκ hc tails normal nonnull i₀
    LiftCore (actualIndex F gF) (N) := by
  let _ : MulAction (GroupGerm U) (P × R) := productActualAction U hκ hc tails normal nonnull i₀
  let t := actualProduct_transitive U hκ hc tails normal nonnull i₀ F J
  let f := Ambient.targetOfZFSet_equiv t
  refine ⟨f ∘ (LiftMap), ?_, f (SeedVal), ?_⟩
  · intro n φ ρ
    exact (realize_of_bijective_mem_map f f.bijective (Ambient.targetOfZFSet_mem t) φ
      (fun i => (LiftMap) (ρ i))).trans
        (actualSeedLift_elementary U hκ hc tails normal nonnull i₀ F J gF gFJ φ ρ)
  · exact (Ambient.targetOfZFSet_mem t _ _).mpr
      (actualSeed_mem_image U hκ hc tails normal nonnull i₀ F J gF gFJ)

local notation "Core" => actualLiftCore U hκ hc tails normal nonnull i₀ F J gF gFJ

theorem actualLiftCore_value (x : X) :
    let _ : MulAction (GroupGerm U) (P × R) := productActualAction U hκ hc tails normal nonnull i₀
    Ambient.toZFSet ((Core).j x).val = ((LiftMap) x).val := by
  let _ : MulAction (GroupGerm U) (P × R) := productActualAction U hκ hc tails normal nonnull i₀
  exact Ambient.targetOfZFSet_value _ _

theorem actualLiftCore_seed :
    let _ : MulAction (GroupGerm U) (P × R) := productActualAction U hκ hc tails normal nonnull i₀
    Ambient.toZFSet (Core).seed.val = κ.ord.toZFSet := by
  let _ : MulAction (GroupGerm U) (P × R) := productActualAction U hκ hc tails normal nonnull i₀
  exact Ambient.targetOfZFSet_value _ _

theorem actualLiftCore_fixes_below (x : X)
    (hx : x.val ∈ (actualIndex F gF).val) :
    let _ : MulAction (GroupGerm U) (P × R) := productActualAction U hκ hc tails normal nonnull i₀
    Ambient.toZFSet ((Core).j x).val = x.val := by
  let _ : MulAction (GroupGerm U) (P × R) := productActualAction U hκ hc tails normal nonnull i₀
  exact (actualLiftCore_value U hκ hc tails normal nonnull i₀ F J gF gFJ x).trans
    (actual_lift_fixes_below U hκ hc tails normal nonnull i₀ F J gF gFJ x hx)

theorem actualLiftCore_seed_criterion (m : X) :
    let _ : MulAction (GroupGerm U) (P × R) := productActualAction U hκ hc tails normal nonnull i₀
    (N).rel (Core).seed ((Core).j m) ↔ (SeedVal).val ∈ ((LiftMap) m).val := by
  let _ : MulAction (GroupGerm U) (P × R) := productActualAction U hκ hc tails normal nonnull i₀
  exact Ambient.targetOfZFSet_mem _ _ _

theorem actualLiftCore_derived :
    let _ : MulAction (GroupGerm U) (P × R) := productActualAction U hκ hc tails normal nonnull i₀
    ∃ m : X, ∀ a : X, a.val ∈ m.val ↔ a.val ⊆ (actualIndex F gF).val ∧ (N).rel (Core).seed ((Core).j a) := by
  let _ : MulAction (GroupGerm U) (P × R) := productActualAction U hκ hc tails normal nonnull i₀
  obtain ⟨m,hm⟩ := actual_derived_seed_set U hκ hc tails normal nonnull i₀ F J gF gFJ
  exact ⟨m,fun a => (hm a).trans (Iff.rfl.and
    (actualLiftCore_seed_criterion U hκ hc tails normal nonnull i₀ F J gF gFJ a).symm)⟩

#print axioms actualLiftCore
#print axioms actualLiftCore_derived

end
end KaragilaYuan.GroundUltrapower.Actual.PosetPresentation
