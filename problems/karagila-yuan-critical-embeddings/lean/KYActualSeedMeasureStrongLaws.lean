import KYActualSeedMeasure
import KYSeedIndexedClosure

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

/-- A member q of the critical ordinal has no new members in its image:
every element of j(q) is literally the j-image of a member of q. -/
theorem actual_seed_closed_index (q : X) (hq : q.val ∈ (K).val) :
    let _ : MulAction (GroupGerm U) (P × R) := productActualAction U hκ hc tails normal nonnull i₀
    ∀ n : Y, Mem n ((LiftMap) q) → ∃ m : X, Mem m q ∧ (LiftMap) m = n := by
  let _ : MulAction (GroupGerm U) (P × R) := productActualAction U hκ hc tails normal nonnull i₀
  change ∀ n : Y, Mem n ((LiftMap) q) → ∃ m : X, Mem m q ∧ (LiftMap) m = n
  intro n hn
  have fix (a : X) (ha : a.val ∈ (K).val) : ((LiftMap) a).val = a.val :=
    actual_lift_fixes_below U hκ hc tails normal nonnull i₀ F J gF gFJ a ha
  have hn' : n.val ∈ q.val := fix q hq ▸ hn
  let m : X := ⟨n.val,actualSource_transitive F hn' q.property⟩
  have hk : (K).val.IsTransitive := ZFSet.isOrdinal_toZFSet κ.ord |>.isTransitive
  exact ⟨m,hn',Subtype.ext (fix m (hk.mem_trans hn' hq))⟩

/-- Nonprincipal and κ-complete on internal graphs, without supposing
ambient sequence closure. This gives the stronger laws on any set
satisfying the exact derived criterion, including the one constructed
above by Separation. -/
theorem actual_seed_measure_strong_laws (M : X) :
    let _ : MulAction (GroupGerm U) (P × R) := productActualAction U hκ hc tails normal nonnull i₀
    (∀ a : X, a.val ∈ M.val ↔ a.val ⊆ (K).val ∧ (SeedVal).val ∈ ((LiftMap) a).val) →
    (∀ s i : X, s.val = {i.val} → i.val ∈ (K).val → s.val ∉ M.val) ∧
    (∀ q s : X, q.val ∈ (K).val →
      (∀ n : X, Mem n q → ∃ i : X, ZFSet.pair n.val i.val ∈ s.val ∧ i.val ∈ M.val) →
      ∃ b : X, b.val ∈ M.val ∧
        ∀ z : X, Mem z b ↔ Mem z (K) ∧
          ∀ n : X, Mem n q → ∃ y : X, ZFSet.pair n.val y.val ∈ s.val ∧ Mem z y) := by
  let _ : MulAction (GroupGerm U) (P × R) := productActualAction U hκ hc tails normal nonnull i₀
  change (∀ a : X, a.val ∈ M.val ↔ a.val ⊆ (K).val ∧ (SeedVal).val ∈ ((LiftMap) a).val) →
    (∀ s i : X, s.val = {i.val} → i.val ∈ (K).val → s.val ∉ M.val) ∧ _
  intro derived
  have hElem : ∀ {n} (φ : Formula n) (ρ : Fin n → X),
      realize Mem φ (fun i => (LiftMap) (ρ i)) ↔ realize Mem φ ρ :=
    actualSeedLift_elementary U hκ hc tails normal nonnull i₀ F J gF gFJ
  have hFix (a : X) (ha : a.val ∈ (K).val) : ((LiftMap) a).val = a.val :=
    actual_lift_fixes_below U hκ hc tails normal nonnull i₀ F J gF gFJ a ha
  have hSeed : Mem (SeedVal) ((LiftMap) (K)) :=
    actualSeed_mem_image U hκ hc tails normal nonnull i₀ F J gF gFJ
  have model : ZFSyntax.WModelOfZF (@Mem X) := actualSource_W_modelOfZF F gF
  constructor
  · intro s i hs hi
    exact seed_excludes_singletons (LiftMap) (SeedVal) (K) M s i hs hi rfl hFix hElem derived
  · intro q s hq rows
    exact seed_complete_closed_index model (LiftMap) (SeedVal) (K) M q s hSeed hElem
      derived (actualSource_transitive F) rows
      (actual_seed_closed_index U hκ hc tails normal nonnull i₀ F J gF gFJ q hq)
      applicationF (fun a b => applicationF_correct model s a b)

#print axioms actual_seed_measure_strong_laws
end
end KaragilaYuan.GroundUltrapower.Actual.PosetPresentation
