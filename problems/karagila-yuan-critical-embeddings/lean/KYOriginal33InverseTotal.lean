import KYSyntacticSeedMeasure
import KYSyntacticOwnedInjection

/-! An injection on model-owned sets yields a total, onto inverse after
filling holes with one owned point. There is no Choice assumption. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF
open InternalLos KYGroundModel GroundDischarge GroundHS ZFSyntax
open scoped Classical
set_option Elab.async false
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

theorem total_onto_inverse {D B J b : A} (hb : R b B)
    (hJ : CodedInjection R M B D J) :
    ∃ F, InternalSeed.FunctionCode R M F D B ∧
      ∀ y, R y B → ∃ x, R x D ∧ InternalSeed.Edge R M F x y := by
  let P x y := ordEdge R M J y x ∨ (y=b ∧ ¬∃ z, ordEdge R M J z x)
  let ψ : Def R (fun p => ∃ x y, p=pair R M x y ∧ P x y) :=
    ⟨2,.ex (.ex ((pairAt 2 1 0).and
      (Axioms.disj (pairMemAt 3 0 1)
        ((Formula.eq 0 4).and (.not (.ex (pairMemAt 4 0 2))))))),
      ![J,b],fun p => by
        simp only [P,realize,realize_pairAt_any R M,realize_pairMemAt_any R M,
          Axioms.realize_disj]
        rfl⟩
  obtain ⟨F,hF,hent⟩ := owned_graph_trace R M D B P ψ
  refine ⟨F,⟨?_,hent,?_⟩,?_⟩
  · intro x hx
    by_cases h : ∃ z, ordEdge R M J z x
    · obtain ⟨z,hz⟩ := h
      have hzB := (hJ.read R M hz).1
      exact ⟨z,hzB,(hF x z).2 ⟨hx,hzB,.inl hz⟩⟩
    · exact ⟨b,hb,(hF x b).2 ⟨hx,hb,.inr ⟨rfl,h⟩⟩⟩
  · intro x y z hy hz
    rcases (hF x y).1 hy |>.2.2 with e | ⟨e,n⟩
    · rcases (hF x z).1 hz |>.2.2 with e' | ⟨_,n⟩
      · exact hJ.one _ _ _ e e'
      · exact (n ⟨y,e⟩).elim
    · rcases (hF x z).1 hz |>.2.2 with e' | ⟨e',_⟩
      · exact (n ⟨z,e'⟩).elim
      · exact e.trans e'.symm
  · intro y hy
    obtain ⟨x,hx,h⟩ := hJ.total y hy
    exact ⟨x,hx,(hF x y).2 ⟨hx,hy,.inl h⟩⟩
#print axioms total_onto_inverse
end KaragilaYuan.SyntacticForcingModel.InternalZF
