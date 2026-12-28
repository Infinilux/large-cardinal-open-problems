import PureGraphObstruction

/-! García, *A short note on the pseudofiniteness of regular graphs*,
arXiv:2612.15720, §3: a negative answer to whether correspondence-
unimodularity of definable sets implies pseudofiniteness for regular
graphs or for graphs of bounded degree.

The actual counterexample here has degree 5, rather than the stronger
degree-3 construction in the accompanying paper proof. -/
namespace GarciaRegular
open GraphFormula

/-- Pseudofiniteness in the language of pure undirected loopless graphs:
every true first-order sentence has a finite graph model. Finite
structures can equivalently be presented on one of the sets Fin n. -/
def GraphPseudofinite {D : Type*} (E : SimpleGraph D) : Prop :=
  ∀ p : GraphFormula (Fin 0) 0, p.eval E Fin.elim0 Fin.elim0 →
    ∃ n : ℕ, ∃ F : SimpleGraph (Fin n), p.eval F Fin.elim0 Fin.elim0

lemma generator_a_ne : a ≠ 1 := by
  intro h
  exact group_noncommute (by rw [h]; simp)
lemma generator_t_ne : t ≠ 1 := by
  intro h
  exact group_noncommute (by rw [h]; simp)

theorem actual_graph_not_pseudofinite : ¬GraphPseudofinite (graph (J:=Unit) a t) := by
  intro h
  have hs : (obstructionSentence (P:=Fin 0)).eval (graph (J:=Unit) a t) Fin.elim0 Fin.elim0 :=
    obstruction_in_graph a t generator_a_ne generator_t_ne Fin.elim0 group_relation group_noncommute
  obtain ⟨n,F,hF⟩ := h obstructionSentence hs
  exact obstruction_no_finite_model F Fin.elim0 hF

theorem regular_graph_counterexample :
    ∃ (D : Type) (E : SimpleGraph D), Infinite D ∧
      (∀ x : D,Nat.card {y : D // E.Adj x y}=5) ∧
      CorrespondenceUnimodular E ∧ ¬GraphPseudofinite E := by
  refine ⟨Vertex G Unit,graph a t,?_,graph_degree a t,graph_correspondence_unimodular a t,
    actual_graph_not_pseudofinite⟩
  exact Infinite.of_injective (fun g : G => ((g,()),mainTag)) (fun _ _ e => congrArg (fun x : Vertex G Unit => x.1.1) e)

/-- Both of the overlapping classes in the source question fail the
sufficiency implication: in particular the same degree-five graph is
bounded-degree. -/
theorem bounded_degree_graph_counterexample :
    ∃ (D : Type) (E : SimpleGraph D), Infinite D ∧
      (∃ d : ℕ,∀ x : D,Finite {y : D // E.Adj x y} ∧ Nat.card {y : D // E.Adj x y}≤d) ∧
      CorrespondenceUnimodular E ∧ ¬GraphPseudofinite E := by
  refine ⟨Vertex G Unit,graph a t,?_,⟨5,?_⟩,graph_correspondence_unimodular a t,actual_graph_not_pseudofinite⟩
  · exact Infinite.of_injective (fun g : G => ((g,()),mainTag)) (fun _ _ e => congrArg (fun x : Vertex G Unit => x.1.1) e)
  · intro x
    exact ⟨Finite.of_equiv _ (neighborTagEquiv a t x).symm,by rw [graph_degree]⟩

#print axioms actual_graph_not_pseudofinite
#print axioms regular_graph_counterexample
#print axioms bounded_degree_graph_counterexample
end GarciaRegular
