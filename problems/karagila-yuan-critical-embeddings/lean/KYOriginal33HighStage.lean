import KYOriginal33BoundedCollapse
import KYOriginal33HighGap
import KYOriginal33Paired

/-! For any transitive rank-critical target in the original source,
a cardinal-preserving cofinal stage set has a point above ambient κ⁺.
The conclusion identifies κ⁺ as the model's true Hartogs ordinal of κ. -/
namespace KYGroundModel.FiniteRowTransfer

open KaragilaYuan.InternalLos KaragilaYuan.SyntacticForcingModel
open InternalZF ZFSyntax
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1500000
noncomputable section
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

theorem rank_critical_has_high_image_stage {κ X : A} {N : A → Prop}
    (hk : CodedInitial R M κ) (hω : R (InternalOmega.omega R M) κ)
    (hX : HierarchyStage R M (InternalOmega.succ R M κ) X)
    (trN : Transitive R N) (e : {x : A // R x X} → Subtype N)
    (elm : InternalSeed.Elementary (On R) (On R) e)
    (move : R κ (e ⟨κ,ordinal_mem_successor_hierarchy_stage R M hk.1 hX⟩).val)
    (movOrd : CodedOrdinal R (e ⟨κ,ordinal_mem_successor_hierarchy_stage R M hk.1 hX⟩).val)
    (fix : ∀ a : {x : A // R x X}, R a.val κ → (e a).val=a.val)
    (I : {x : A // R x X}) (hSub : sub R I.val κ)
    (hCof : ∀ b, R b κ → ∃ a, R a I.val ∧ R b a)
    (hCard : ∀ a, R a I.val → CodedInitial R M a) :
    ∃ θ, CodedOrdinal R θ ∧ (¬ ∃ F, CodedInjection R M θ κ F) ∧
      (∀ x, R x θ ↔ CodedOrdinal R x ∧ ∃ F, CodedInjection R M x κ F) ∧
      ∃ a, R a (e I).val ∧ R θ a := by
  obtain ⟨θ,oθ,noθ,firstθ⟩ := exists_coded_hartogs R M κ
  let k : {x : A // R x X} := ⟨κ,ordinal_mem_successor_hierarchy_stage R M hk.1 hX⟩
  have trD : Transitive R (fun x => R x X) :=
    hierarchy_stage_transitive R M (CodedOrdinal.succ R M hk.1) hX
  have gap := rank_target_gap_bijection R M hk hω hX trN e elm move movOrd fix oθ
    (fun x hx => ((firstθ x).1 hx).2)
  have high := high_image_stage_of_rank_gap R M trD trN e elm k I θ oθ movOrd move
    hSub hCof hCard gap
  exact ⟨θ,oθ,noθ,firstθ,high⟩

#print axioms rank_critical_has_high_image_stage
end
end KYGroundModel.FiniteRowTransfer
