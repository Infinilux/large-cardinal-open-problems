import KYPortableOrdinaryChoice
import KYPortableTrivialCollapseFrame

/-! Specialize Choice to precisely the already constructed literal
one-element action and the same ordinary preparatory quotient. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTrivial

open InternalLos InternalZF InternalFoundation
open KYGroundModel ZFSyntax GroundHS GroundDischarge
open KYGroundModel.PriorGroundWellOrderTransfer (groundWellOrderingSentence)
open KYForcingNames.Atomic (GenericOver)
set_option Elab.async false
set_option maxHeartbeats 900000
open scoped Classical

universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R) (Q : A)
local notation "d" => ordinaryValues R M Q
local notation "P₀" => Cond R nativeLanguage d
local notation "Laws" => ordinaryLaws R M Q
local notation "B₀" => codeFrame R nativeLanguage d Laws
local notation "z₀" => InternalOmega.zero R M
noncomputable local instance : Preorder P₀ := codePreorder R nativeLanguage d Laws

theorem unit_meetSupports : PortableSlice.MeetSupports R M (unitGroup R M)
    (unitIndex R M) (unitIncidence R M) := by
  intro i j hi hj
  exact ⟨z₀,unitIndex_nonempty R M,fun g hg _ =>
    ⟨(unitIncidence_exact R M i g).2 ⟨hi,hg⟩,(unitIncidence_exact R M j g).2 ⟨hj,hg⟩⟩⟩

/-- Ordinary generic Choice is obtained for the actual singleton
action. Keep F and the ZF quotient supplied by the other forcing
clauses unchanged. -/
theorem ordinary_collapse_realizes_choice {K D B : A} (pool : CodedCollapsePool R M K D B Q)
    (F : Set P₀) (hF : GenericOver (obligations B₀) F)
    (meet : ∀ E : A, (∀ p : P₀, ∃ q≤p, R q.val E) → ∃ q∈F, R q.val E)
    (N : WModelOfZF (genericMem B₀ F hF))
    (hAC : realize R groundWellOrderingSentence Axioms.emptyEnv) :
    realize (genericMem B₀ F hF) groundWellOrderingSentence Axioms.emptyEnv := by
  obtain ⟨ht,htop⟩ := empty_condition_top R M pool
  exact PortableCheck.ordinary_quotient_realizes_choice R M Q (unitGroup R M) (unitIndex R M)
    (unitIncidence R M) (identityAction R M Q) z₀ ht htop z₀ (unitIndex_nonempty R M)
    (identityAction_fixed R M Q) (unit_meetSupports R M) F hF meet N hAC

#print axioms ordinary_collapse_realizes_choice
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTrivial

