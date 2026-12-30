import KYOriginal33HighStageAtBound
import KYOriginal33MinimumHighSurjection

/-! The original §3.3 high set in an arbitrary rank-critical target.
This isolates the exact remaining forcing inputs (stage cardinality and
the literal row-minimum family), without assuming a global lift of the
candidate or a separate high-stage existence premise. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF.PortableGroundUltrapower

open InternalLos InternalSeed KYGroundModel ZFSyntax
open KYGroundModel.PortableMeasure (Graph)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1300000
noncomputable section
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

theorem original33_candidate_has_high_surjection {κ D T G C I θ : A}
    (hκ : CodedInitial R M κ) (hω : R (InternalOmega.omega R M) κ)
    (hD : HierarchyStage R M (InternalOmega.succ R M κ) D)
    (e : {x : A // R x D} → {x : A // R x T})
    (j : KYGroundModel.Rank33Map R κ D T G e)
    (hI : sub R I κ)
    (hCof : ∀ b, R b κ → ∃ a, R a I ∧ R b a)
    (card : ∀ a, R a I → CodedInitial R M a)
    (hRows : ∀ w, R w C → ∃ a x, w=pair R M a x ∧ R a κ ∧ sub R x a)
    (minimum : FiniteRowTransfer.EveryRowMinimum R C I)
    (oθ : CodedOrdinal R θ) (small : ∀ x, R x θ → ∃ F, CodedInjection R M x κ F) :
    ∃ hC : R C D, ∃ hID : R I D,
      ∃ a X X' F, R a (e ⟨I,hID⟩).val ∧ R θ a ∧ CodedOrdinal R a ∧
        IsSpectorFiber R M (e ⟨C,hC⟩).val a X ∧ sub R X' X ∧
          Graph R M F X' a ∧ ∀ b, R b a → ∃ x, R x X' ∧ ordEdge R M F x b := by
  have next (a : A) (ha : R a κ) : R (InternalOmega.succ R M a) κ :=
    InternalAtomic.PortableCohen.internal_initial_succ_closed R M hκ hω ha
  obtain ⟨V,hV⟩ := hierarchy_stage_exists R M hκ.1
  obtain ⟨hCD,hID,row⟩ := high_row_minimum_surjection R M hκ.1 next hV hD hI hRows
    minimum j.transitive e j.elem
  obtain ⟨hk,hMove,hNative⟩ := j.moves
  have hOrd : CodedOrdinal R (e ⟨κ,hk⟩).val :=
    (realize_ordinalAt_internal R M 0 (fun _ : Fin 1 => (e ⟨κ,hk⟩).val)).1
      ((FiniteRowTransfer.realize_nativeOrdinal R 0 _).2 hNative)
  obtain ⟨a,ha,hθa,oa⟩ := FiniteRowTransfer.rank_critical_has_high_stage_at_bound R M
    hκ hω hD j.transitive e j.elem hMove hOrd j.fixes ⟨I,hID⟩ hI hCof card oθ small
  obtain ⟨X,X',F,hX,hSub,hG,hOnto⟩ := row a ha oa
  exact ⟨hCD,hID,a,X,X',F,ha,hθa,oa,hX,hSub,hG,hOnto⟩

#print axioms original33_candidate_has_high_surjection
end
end KaragilaYuan.SyntacticForcingModel.InternalZF.PortableGroundUltrapower
