import KYOriginal33HighStage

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

theorem rank_critical_has_high_stage_at_bound {κ X θ : A} {N : A → Prop}
    (hk : CodedInitial R M κ) (hω : R (InternalOmega.omega R M) κ)
    (hX : HierarchyStage R M (InternalOmega.succ R M κ) X)
    (trN : Transitive R N) (e : {x : A // R x X} → Subtype N)
    (elm : InternalSeed.Elementary (On R) (On R) e)
    (move : R κ (e ⟨κ,ordinal_mem_successor_hierarchy_stage R M hk.1 hX⟩).val)
    (movOrd : CodedOrdinal R (e ⟨κ,ordinal_mem_successor_hierarchy_stage R M hk.1 hX⟩).val)
    (fix : ∀ a : {x : A // R x X}, R a.val κ → (e a).val=a.val)
    (I : {x : A // R x X}) (hSub : sub R I.val κ)
    (hCof : ∀ b, R b κ → ∃ a, R a I.val ∧ R b a)
    (hCard : ∀ a, R a I.val → CodedInitial R M a)
    (oθ : CodedOrdinal R θ) (small : ∀ x, R x θ → ∃ F, CodedInjection R M x κ F) :
    ∃ a, R a (e I).val ∧ R θ a ∧ CodedOrdinal R a := by
  let k : {x : A // R x X} := ⟨κ,ordinal_mem_successor_hierarchy_stage R M hk.1 hX⟩
  have trD : Transitive R (fun x => R x X) :=
    hierarchy_stage_transitive R M (CodedOrdinal.succ R M hk.1) hX
  have gap := rank_target_gap_bijection R M hk hω hX trN e elm move movOrd fix oθ
    small
  obtain ⟨a,ha,hθa⟩ := high_image_stage_of_rank_gap R M trD trN e elm k I θ oθ movOrd move
    hSub hCof hCard gap
  let ρ : Fin 2 → Subtype (fun x => R x X) := ![I,k]
  have sub' : Subset (On R) (e I) (e k) :=
    (realize_subset (On R) 0 1 (e ∘ ρ)).1
      ((elm (subsetAt (0 : Fin 2) 1) ρ).2 ((realize_subset (On R) 0 1 ρ).2
        (fun y hy => hSub y.val hy)))
  exact ⟨a,ha,hθa,CodedOrdinal.member R M movOrd (sub' ⟨a,trN ha (e I).property⟩ ha)⟩

#print axioms rank_critical_has_high_stage_at_bound
end
end KYGroundModel.FiniteRowTransfer
