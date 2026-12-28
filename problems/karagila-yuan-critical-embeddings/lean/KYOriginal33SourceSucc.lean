import KYOriginal33NativeSuccPreserve
import KYOriginalSourceSize
import KYOriginalExactSystem

namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston.Original
open InternalLos InternalZF KYGroundModel ZFSyntax PortableCheck
open KYForcingNames.Atomic (GenericOver)
open InternalZF.PortableGroundUltrapower (original_source_injects_into_measured_cut)
open scoped Classical
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 950000
universe u
noncomputable section
variable {A : Type u} [Countable A] (R : A → A → Prop) (M : WModelOfZF R)
variable {K U D CT Cuts : A} (Y : ExactSystem R M D Cuts)
local notation "z₀" => InternalOmega.zero R M
local notation "d" => nativeValues R M Y.action.Q Y.action.G Y.I Y.Inc Y.action.Act
local notation "P" => Cond R nativeLanguage d
local notation "BP" => codeFrame R nativeLanguage d
  (native_code_laws R M Y.action.Q Y.action.G Y.I Y.Inc Y.action.Act)
local instance : Preorder P := codePreorder R nativeLanguage d
  (native_code_laws R M Y.action.Q Y.action.G Y.I Y.Inc Y.action.Act)
local notation "orb" => Y.orbit R M
local notation "rs" => Y.emptySupport R M
local notation "ck" => literalCheck R M Y.action.Q Y.action.G Y.I Y.Inc Y.action.Act
  z₀ (Y.orbit R M).topCondition z₀ rs (Y.orbit R M).topFixed

/-- No extra cardinal-preservation premise is needed for the literal
original head construction: its actual W keeps the old κ⁺. -/
theorem ExactSystem.actual_successor_cardinal
    (H : KYGroundModel.Q42Composition.ActualPrepared R M K U)
    (stage : ExactStageTables R M (InternalOmega.omega R M) K D CT Cuts)
    (F : Set P) (f : GenericOver (obligations BP) F)
    (meet : GroundDenseMeeting R M Y.action.Q Y.action.G Y.I Y.Inc Y.action.Act F)
    (N : WModelOfZF (genericMem BP F f)) {B bound : A}
    (hB : CodedSuccessorCard R M bound K B) :
    let j := classOf BP F f ∘ ck
    CodedSuccessorCard (genericMem BP F f) N (j bound) (j K) (j B) := by
  obtain ⟨J,hJ⟩ := original_source_injects_into_measured_cut R M H stage Y.action
  obtain ⟨Sq,hSq⟩ := coded_square_of_completeMeasure R M H.complete H.initial.1
  exact native_small_forcing_check_successor R M Y.action.Q Y.action.G Y.I Y.Inc Y.action.Act
    z₀ (Y.orbit R M).topCondition z₀ rs (Y.orbit R M).topFixed
    (Y.action.native_actions R M Y.I Y.Inc (Y.directed R M) Y.laws.conjugates)
    orb (Y.action.identity_action R M Y.cutPos Y.active) F f meet N hB hJ hSq (Y.orbit R M).topLargest

#print axioms ExactSystem.actual_successor_cardinal
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston.Original
