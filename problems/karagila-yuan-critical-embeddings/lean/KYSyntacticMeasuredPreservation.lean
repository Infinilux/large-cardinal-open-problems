import KYSyntacticMeasuredSquare
import KYSyntacticMeasurePreservation

/-! The preparatory preservation step now needs no separate square
hypothesis: the internally coded injection is derived from the same
ground measure. The actual ordinary forcing still has to prove it is an
end extension and adds no subsets of the measured ordinal. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF
open InternalLos KYGroundModel ZFSyntax
open KYGroundModel.PortableMeasure
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
universe u v
variable {A : Type u} {B : Type v} (R : A → A → Prop) (S : B → B → Prop)
variable (e : EndExtension R S) (M : WModelOfZF R) (N : WModelOfZF S)

theorem EndExtension.normalMeasure_of_noNewSubsets {K U : A}
    (hK : CodedOrdinal R K) (hNew : NoNewSubsetsAt R S e K)
    (hMeasure : CompleteMeasure R M K U) (hNormal : PressesDown R M K U) :
    CompleteMeasure S N (e.map K) (e.map U) ∧ PressesDown S N (e.map K) (e.map U) := by
  obtain ⟨F,hF⟩ := coded_square_of_completeMeasure R M hMeasure hK
  obtain ⟨g,hg,hedge,hinj⟩ := hF.function_data R M
  have hSq := e.noNewSubsetsAt_of_old_injection R S M N hNew g hg
    (fun x y hx _ => hedge x y hx) hinj
  exact e.normalMeasure_of_noNewSquare R S M N hNew hSq hK.1 hMeasure hNormal

#print axioms EndExtension.normalMeasure_of_noNewSubsets
end KaragilaYuan.SyntacticForcingModel.InternalZF
