import KYPortableTailDenseGCH
import KYPortableTailSubsetRepresentatives
import KYPortableCandidateLos

/-! The candidate's actual chart Value relation decodes the model-owned
old representative enumeration. Coverage concerns actual literal
elements of j(P(Q)) in the transitive-in-the-source candidate range. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF.PortableGroundUltrapower
open InternalLos KYGroundModel ZFSyntax GroundDischarge GroundHS
open InternalSeed (FunctionCode Edge)
open PortableCandidate (Certificate Value repCode repCode_exact repCollapse repCollapse_eq repCollapse_mem
  repCollapse_value value_exists value_unique range_has_rep owned_is_repCode diagonalMap)
open scoped Classical

set_option Elab.async false
set_option maxHeartbeats 1450000
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R) (K : A)

private theorem exactRepCode {F B : A} (hF : FunctionCode R M F K B) :
    repCode R M (repFromLiteralGraph R M K hF) = F := by
  apply ext R M
  intro p
  rw [repCode_exact R M]
  constructor
  · rintro ⟨i,hi⟩
    rw [hi]
    exact repFromLiteralGraph_edge R M K hF i
  · intro hp
    obtain ⟨i,y,hi,_,e⟩ := hF.entries _ hp
    let i' : Index R K := ⟨i,hi⟩
    have hEdge : Edge R M F i y := by
      change R (pair R M i y) F
      rw [← e]
      exact hp
    have ey := hF.single _ _ _ hEdge (repFromLiteralGraph_edge R M K hF i')
    exact ⟨i',e.trans (congrArg (pair R M i) ey)⟩

theorem chart_value_of_target_power_member {U : A} (C : Certificate R M K U)
    (Q y : A) (hy : R y (diagonalMap R M C (power R M Q)).val) :
    ∃ F, FunctionCode R M F K (power R M Q) ∧ Value R M K U F y := by
  have hy' : FiniteRowTransfer.Range R K U y :=
    PortableCandidate.range_transitive R M K U hy
      (diagonalMap R M C (power R M Q)).property
  obtain ⟨F,hF⟩ := range_has_rep R M C.proper.1.1 hy'
  obtain ⟨f,hf⟩ := owned_is_repCode R M (PortableCandidate.value_owned R M hF)
  have ef : (repCollapse R M C f).val = y :=
    value_unique R M C (repCollapse_value R M C f) (hf.symm ▸ hF)
  let c := IFun.constant (data R M K) (power R M Q)
  have ec : repCollapse R M C c = diagonalMap R M C (power R M Q) :=
    PortableCandidate.collapseMap_diagonal R M C (power R M Q)
  have hlu := (repCollapse_mem R M C f c).1 (by rw [ef,ec]; exact hy)
  obtain ⟨g,hg,hRead⟩ := clip_to_subset_values R M K Q f
  let g' := repFromLiteralGraph R M K hg
  have hre : repCollapse R M C g' = repCollapse R M C f := by
    apply (repCollapse_eq R M C g' f).2
    let B := sourceClosure R M K (actual_internal_rank_bounds R M)
    refine (PortableCandidate.measure R M C.proper).upwards
      (B.relatedOK f c) (B.agreeOK g' f) ?_ hlu
    intro i hi
    change R (f.val i) (power R M Q) at hi
    exact hRead i ((mem_power R M Q (f.val i)).1 hi)
  have h := repCollapse_value R M C g'
  change Value R M K U (repCode R M g') (repCollapse R M C g').val at h
  rw [hre,ef] at h
  have gcode : repCode R M g' = g := exactRepCode R M K hg
  rw [gcode] at h
  exact ⟨g,hg,h⟩

private def clipMapF : Formula 6 :=
  .ex (.ex ((pairAt 2 1 0).and (.ex ((pairMemAt 4 2 0).and
    (.ex ((GlobalUltrapowerSentence.valueAt 6 7 1 0).and
      (Axioms.disj ((Formula.eq 2 0).and (.mem 0 8))
        ((Formula.eq 2 9).and (.not (.mem 0 8))))))))))

/-- Given the actual internal dense pool D (or any nonempty old portion
of the candidate's literal j(P(Q))), an old Θ-cover of the representative
pool decodes by old Separation to a genuine old Θ-cover of D. -/
theorem chart_decode_old_enumeration {U Q Θ B E D z : A} (C : Certificate R M K U)
    (hB : SubsetFunctionPool R M K Q B)
    (hE : ModelCodedSurjection R M Θ B E)
    (hD : sub R D (diagonalMap R M C (power R M Q)).val) (hz : R z D) :
    ∃ G, ModelCodedSurjection R M Θ D G := by
  let P i y := ∃ f, Edge R M E i f ∧ ∃ d, Value R M K U f d ∧
    ((y=d ∧ R d D) ∨ (y=z ∧ ¬ R d D))
  have hP : Def R (fun p => ∃ i y, p = pair R M i y ∧ P i y) := by
    refine ⟨5,clipMapF,![E,K,U,D,z],?_⟩
    intro p
    simp only [clipMapF,P,realize,Edge,Axioms.realize_disj,PortableCandidate.realize_value R M,
      realize_pairAt_any R M,realize_pairMemAt_any R M]
    rfl
  obtain ⟨G,hG,hEntries⟩ := owned_graph_trace R M Θ D P hP
  refine ⟨G,⟨⟨?_,hEntries,?_⟩,?_⟩⟩
  · intro i hi
    obtain ⟨f,hFB,hF⟩ := hE.total i hi
    have hOld : PortableCandidate.Owned R M K f := ⟨_,⟨
      ((hB f).1 hFB).total,((hB f).1 hFB).entries,((hB f).1 hFB).single⟩⟩
    obtain ⟨d,hd⟩ := value_exists R M C hOld
    by_cases hin : R d D
    · exact ⟨d,hin,(hG _ _).2 ⟨hi,hin,f,hF,d,hd,.inl ⟨rfl,hin⟩⟩⟩
    · exact ⟨z,hz,(hG _ _).2 ⟨hi,hz,f,hF,d,hd,.inr ⟨rfl,hin⟩⟩⟩
  · intro i y y' ey ey'
    obtain ⟨_,_,f,hf,d,hd,hy⟩ := (hG _ _).1 ey
    obtain ⟨_,_,f',hf',d',hd',hy'⟩ := (hG _ _).1 ey'
    have e := hE.single _ _ _ hf hf'
    subst f'
    have e' := value_unique R M C hd hd'
    subst d'
    rcases hy with ⟨he,hp⟩ | ⟨he,hp⟩ <;> rcases hy' with ⟨he',hp'⟩ | ⟨he',hp'⟩
    · exact he.trans he'.symm
    · exact (hp' hp).elim
    · exact (hp hp').elim
    · exact he.trans he'.symm
  · intro y hy
    obtain ⟨f,hf,he⟩ := chart_value_of_target_power_member R M K C Q y (hD y hy)
    obtain ⟨i,hi,hif⟩ := hE.onto f ((hB f).2 hf)
    exact ⟨i,hi,(hG _ _).2 ⟨hi,hy,f,hif,y,he,.inl ⟨rfl,hy⟩⟩⟩

#print axioms chart_value_of_target_power_member
#print axioms chart_decode_old_enumeration
end KaragilaYuan.SyntacticForcingModel.InternalZF.PortableGroundUltrapower
