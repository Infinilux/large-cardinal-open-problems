import KYOriginal33MinimumRankBound
import KYOriginal33MinimumSurjection
import KYOriginalSpectorZF
import KYPortableCheckOmega
import KYSyntacticOwnedInjection
import KYPortableMeasureSyntax

/-! From the transferred minimum sentence, extract the actual owned
surjection from the relevant row section onto its index ordinal. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF.PortableGroundUltrapower
open InternalLos KYGroundModel ZFSyntax GroundHS GroundDischarge
open KYGroundModel.PortableMeasure (Graph)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 520000
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

theorem high_row_minimum_surjection {κ D T V C I : A}
    (hκ : CodedOrdinal R κ)
    (next : ∀ a, R a κ → R (InternalOmega.succ R M a) κ)
    (hV : HierarchyStage R M κ V)
    (hD : HierarchyStage R M (InternalOmega.succ R M κ) D)
    (hI : sub R I κ)
    (hRows : ∀ w, R w C → ∃ a x, w=pair R M a x ∧ R a κ ∧ sub R x a)
    (min : FiniteRowTransfer.EveryRowMinimum R C I)
    (tr : InternalTransitive R T)
    (e : {x : A // R x D} → {x : A // R x T})
    (he : InternalSeed.Elementary (FiniteRowTransfer.On R) (FiniteRowTransfer.On R) e) :
    ∃ hC : R C D, ∃ hI : R I D,
      ∀ a, R a (e ⟨I,hI⟩).val → CodedOrdinal R a →
        ∃ X X' F, IsSpectorFiber R M (e ⟨C,hC⟩).val a X ∧ sub R X' X ∧
          Graph R M F X' a ∧ ∀ b, R b a → ∃ x, R x X' ∧ ordEdge R M F x b := by
  obtain ⟨hCD,hID,hmin⟩ := original_rows_rank_transfer R M hκ next hV hD hI hRows min tr e he
  exact ⟨hCD,hID,fun _ ha ord => owned_minimum_surjection R M ha ord hmin⟩

#print axioms high_row_minimum_surjection
end KaragilaYuan.SyntacticForcingModel.InternalZF.PortableGroundUltrapower
