import KYSyntacticLiteralEastonSystem
import KYSyntacticLiteralEastonNormalSupport

/-! Same-index normality for the exact constructed source system,
used by the §3 uniform-support bucket sequence. -/

namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston

open InternalZF PortableMove
open KYGroundModel ZFSyntax

universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)
variable {D C Cuts κ : A} (S : ActualSource R M D C Cuts κ)

theorem ActualSource.same_index_conjugates {g : A} (hg : R g S.G) :
    ∀ i, R i (InternalOmega.omega R M) → ∀ h, R h S.G → R (pair R M i h) S.Inc →
      ∃ f k, R f S.G ∧ R k S.G ∧ R (pair R M i f) S.Inc ∧
        CondCompose R M S.Q S.Act f g k ∧ CondTriangle R M S.Q S.Act g h k :=
  literal_same_index_conjugates R M S.conditions S.groups S.actions S.supports
    S.geometry.cutoffs (ActualSource.merge R M S) hg

#print axioms ActualSource.same_index_conjugates
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston
