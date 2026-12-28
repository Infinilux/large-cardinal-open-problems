import KYOriginal33MinimumTransfer
import KYOriginal33HierarchyBounds

/-! Original row pairs lie below the critical rank. Their global
incidence family, and the stage set, lie in the actual V_(κ+1). -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF
open InternalLos InternalOmega InternalSeed KYGroundModel ZFSyntax
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 520000
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

theorem hierarchy_stage_owns_original_rows {κ V D C I : A}
    (hκ : CodedOrdinal R κ) (next : ∀ a, R a κ → R (succ R M a) κ)
    (hV : HierarchyStage R M κ V) (hD : HierarchyStage R M (succ R M κ) D)
    (hI : sub R I κ)
    (hRows : ∀ w, R w C → ∃ a x, w=pair R M a x ∧ R a κ ∧ sub R x a) :
    R C D ∧ R I D := by
  refine ⟨hierarchy_stage_succ_contains_subset R M hκ hV hD ?_,
    hierarchy_stage_succ_contains_subset R M hκ hV hD
      (fun b hb => ordinal_sub_hierarchy_stage R M hκ hV b (hI b hb))⟩
  intro w hw
  obtain ⟨a,x,rfl,ha,hxa⟩ := hRows w hw
  have ordA := CodedOrdinal.member R M hκ ha
  have ordS := CodedOrdinal.succ R M ordA
  obtain ⟨D₀,hD₀⟩ := hierarchy_stage_exists R M ordA
  obtain ⟨D₁,hD₁⟩ := hierarchy_stage_exists R M ordS
  have ax := ordinal_mem_successor_hierarchy_stage R M ordA hD₁
  have xx := hierarchy_stage_succ_contains_subset R M ordA hD₀ hD₁
    (fun b hb => ordinal_sub_hierarchy_stage R M ordA hD₀ b (hxa b hb))
  exact hierarchy_stage_limit_pair_closed R M hκ next hV
    (hierarchy_stage_monotone R M hκ (next a ha) hD₁ hV a ax)
    (hierarchy_stage_monotone R M hκ (next a ha) hD₁ hV x xx)

theorem original_rows_rank_transfer {κ V D T C I : A}
    (hκ : CodedOrdinal R κ) (next : ∀ a, R a κ → R (succ R M a) κ)
    (hV : HierarchyStage R M κ V) (hD : HierarchyStage R M (succ R M κ) D)
    (hI : sub R I κ)
    (hRows : ∀ w, R w C → ∃ a x, w=pair R M a x ∧ R a κ ∧ sub R x a)
    (min : FiniteRowTransfer.EveryRowMinimum R C I)
    (tr : InternalTransitive R T)
    (e : {x : A // R x D} → {x : A // R x T})
    (he : Elementary (FiniteRowTransfer.On R) (FiniteRowTransfer.On R) e) :
    ∃ hC : R C D, ∃ hI : R I D,
      FiniteRowTransfer.EveryRowMinimum R (e ⟨C,hC⟩).val (e ⟨I,hI⟩).val := by
  obtain ⟨hCD,hID⟩ := hierarchy_stage_owns_original_rows R M hκ next hV hD hI hRows
  have td := hierarchy_stage_transitive R M (CodedOrdinal.succ R M hκ) hD
  exact ⟨hCD,hID,FiniteRowTransfer.everyRowMinimum_rank_transfer td tr e he ⟨C,hCD⟩ ⟨I,hID⟩ min⟩

#print axioms original_rows_rank_transfer
end KaragilaYuan.SyntacticForcingModel.InternalZF
