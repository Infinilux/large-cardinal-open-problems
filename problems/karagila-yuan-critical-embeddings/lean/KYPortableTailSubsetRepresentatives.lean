import KYPortableGroundUltraActual
import KYSyntacticSeedMeasure
import KYSyntacticOwnedInjection

/-! Every ordinary subset of the literal image of an old set in the
actual reduced target has an actual old representative that takes
only subset values. No external powerset or well-foundedness. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF.PortableGroundUltrapower
open InternalLos KYGroundModel ZFSyntax GroundDischarge GroundHS
open InternalSeed (FunctionCode Edge)
open KYGroundModel.PortableMeasure (CompleteMeasure NamedChoice)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1500000

universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R) (K : A)

noncomputable def repFromLiteralGraph {F B : A} (hF : FunctionCode R M F K B) :
    Representative R M K := by
  let g (i : Index R K) := (hF.total i.val i.property).choose
  have hg (i : Index R K) := (hF.total i.val i.property).choose_spec.2
  refine ⟨g,⟨F,fun z => ?_⟩⟩
  constructor
  · intro hz
    obtain ⟨i,y,hi,_,h⟩ := hF.entries z hz
    let i' : Index R K := ⟨i,hi⟩
    have he : Edge R M F i y := by
      change R (pair R M i y) F
      rw [← h]
      exact hz
    exact ⟨i',y,h,(hF.single _ _ _ he (hg i'))⟩
  · rintro ⟨i,y,hi,rfl⟩
    rw [hi]
    exact hg i

theorem repFromLiteralGraph_edge {F B : A} (hF : FunctionCode R M F K B) (i : Index R K) :
    Edge R M F i.val ((repFromLiteralGraph R M K hF).val i) :=
  (hF.total i.val i.property).choose_spec.2

private def clipFormula : Formula 4 :=
  .ex (.ex ((pairAt 2 1 0).and (.ex ((pairMemAt 4 2 0).and
    (Axioms.disj ((Formula.eq 1 0).and (subAt 0 5))
      ((Formula.eq 1 6).and (.not (subAt 0 5))))))))

theorem clip_to_subset_values (Q : A) (f : Representative R M K) :
    ∃ (F : A) (hF : FunctionCode R M F K (power R M Q)),
      ∀ i : Index R K, sub R (f.val i) Q →
        (repFromLiteralGraph R M K hF).val i = f.val i := by
  obtain ⟨D,hD⟩ := f.property
  let z := InternalOmega.zero R M
  have hz : R z (power R M Q) := (mem_power R M Q z).2
    (fun x hx => (InternalOmega.not_mem_zero R M x hx).elim)
  let P i y := ∃ v, Edge R M D i v ∧ ((y=v ∧ sub R v Q) ∨ (y=z ∧ ¬ sub R v Q))
  have hP : Def R (fun p => ∃ i y, p = pair R M i y ∧ P i y) := by
    refine ⟨3,clipFormula,![D,Q,z],?_⟩
    intro p
    simp only [clipFormula,P,realize,Edge,Axioms.realize_disj,realize_subAt R,
      realize_pairAt_any R M,realize_pairMemAt_any R M]
    rfl
  obtain ⟨F,hF,hEnt⟩ := owned_graph_trace R M K (power R M Q) P hP
  have hGC (i : Index R K) (y : A) := graphCode_edges R M K hD i y
  let hGraph : FunctionCode R M F K (power R M Q) := by
    refine ⟨?_,hEnt,?_⟩
    · intro i hi
      let i' : Index R K := ⟨i,hi⟩
      have ed := (hGC i' (f.val i')).2 rfl
      by_cases h : sub R (f.val i') Q
      · have hm := (mem_power R M Q _).2 h
        exact ⟨_,hm,(hF _ _).2 ⟨hi,hm,_,ed,.inl ⟨rfl,h⟩⟩⟩
      · exact ⟨z,hz,(hF _ _).2 ⟨hi,hz,_,ed,.inr ⟨rfl,h⟩⟩⟩
    · intro i y y' ey ey'
      obtain ⟨hi,_,v,ev,hv⟩ := (hF _ _).1 ey
      obtain ⟨_,_,v',ev',hv'⟩ := (hF _ _).1 ey'
      let i' : Index R K := ⟨i,hi⟩
      have ee := ((hGC i' v).1 ev).trans ((hGC i' v').1 ev').symm
      subst v'
      rcases hv with ⟨h,hQ⟩ | ⟨h,hQ⟩ <;> rcases hv' with ⟨h',hQ'⟩ | ⟨h',hQ'⟩
      · exact h.trans h'.symm
      · exact (hQ' hQ).elim
      · exact (hQ hQ').elim
      · exact h.trans h'.symm
  refine ⟨F,hGraph,fun i hi => ?_⟩
  have hm := (mem_power R M Q _).2 hi
  have ev : Edge R M F i.val (f.val i) := (hF _ _).2
    ⟨i.property,hm,_,(hGC i _).2 rfl,.inl ⟨rfl,hi⟩⟩
  exact hGraph.single _ _ _ (repFromLiteralGraph_edge R M K hGraph i) ev

/-- Exact literal coverage of j(P(Q)). The result is about the actual
reduced quotient, not a supplied abstract "representatives cover" map. -/
theorem actual_subset_target_has_literal_representative {U : A}
    (hU : CompleteMeasure R M K U) (AC : NamedChoice R M) (Q : A)
    (y : ActualReduced R M K hU)
    (hy : actualMem R M K hU y (actualDiagonal R M K hU (power R M Q))) :
    ∃ (F : A) (hF : FunctionCode R M F K (power R M Q)),
      actualClass R M K hU (repFromLiteralGraph R M K hF) = y := by
  obtain ⟨f,rfl⟩ := Quotient.exists_rep y
  let c := IFun.constant (data R M K) (power R M Q)
  let ρ : Fin 2 → Representative R M K := ![f,c]
  have hy' : realize (actualMem R M K hU) (.mem 0 1) (actualClass R M K hU ∘ ρ) := by
    simpa [realize, Function.comp_def,ρ,c,actualClass,actualDiagonal,reducedClass,diagonal,InternalLos.classOf] using hy
  have hL := (actual_los R M K hU AC (.mem 0 1) ρ).1 hy'
  obtain ⟨F,hF,hread⟩ := clip_to_subset_values R M K Q f
  let g := repFromLiteralGraph R M K hF
  let ρ' : Fin 2 → Representative R M K := ![g,f]
  refine ⟨F,hF,?_⟩
  have hEq : LargeTrace R K U (evSet R (.eq 0 1) ρ') := by
    refine (measure R M K hU).upwards (source_separation R M K (.mem 0 1) ρ)
      (source_separation R M K (.eq 0 1) ρ') ?_ hL
    intro i hi
    change R (f.val i) (power R M Q) at hi
    change g.val i = f.val i
    exact hread i ((mem_power R M Q _).1 hi)
  simpa [realize,Function.comp_def,ρ',g,actualClass,reducedClass,InternalLos.classOf] using
    (actual_los R M K hU AC (.eq 0 1) ρ').2 hEq

#print axioms clip_to_subset_values
#print axioms actual_subset_target_has_literal_representative
end KaragilaYuan.SyntacticForcingModel.InternalZF.PortableGroundUltrapower
