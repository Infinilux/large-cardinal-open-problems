import KYPortableBoundedGroundUltraCharts
import KYPortableBoundedGroundUltraInclusion

/-! Coherence for *every* chart recognized by the original Q4.2
formula, rather than just the chart selected by the construction.
Embed each chart into a chart over the union of its bounds and use
owned recursive collapse agreement. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF.PortableGroundUltrapower

open InternalLos KYGroundModel GroundDischarge GroundHS ZFSyntax
open KYGroundModel.PortableMeasure (CompleteMeasure NamedChoice edge_read)
open KYGroundModel.GlobalUltrapowerSentence (compatibleAt)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1900000
noncomputable section
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

def QuotientChart.ofCandidate {K U B P Q S F T : A}
    (h : PortableCandidate.ChartFor R M K U B P Q S F T) : QuotientChart R M K U B := by
  let E := (exists_rawCmpCode R M false K U P).choose
  let L := (exists_rawCmpCode R M true K U P).choose
  have eE : RawCmpCode R M false K U P E := (exists_rawCmpCode R M false K U P).choose_spec
  have eL : RawCmpCode R M true K U P L := (exists_rawCmpCode R M true K U P).choose_spec
  refine ⟨P,E,L,Q,S,h.pool,eE,eL,?_,?_,?_⟩
  · intro c
    refine (h.quotient c).trans (exists_congr (fun f => and_congr_right (fun hf => ?_)))
    refine forall_congr' (fun g => iff_congr Iff.rfl ?_)
    exact ⟨fun t => ⟨t.1,(eE _ _).2 ⟨⟨t.1,hf⟩,t.2⟩⟩,
      fun t => ⟨t.1,((eE _ _).1 t.2).2⟩⟩
  · intro c d
    change R (pair R M c d) S ↔ _
    rw [h.relation]
    constructor
    · rintro ⟨c',d',hc,hd,e,f,g,hf,hg,hcmp⟩
      obtain ⟨rfl,rfl⟩ := pair_inj R M e
      obtain ⟨f',_,hCF⟩ := (h.quotient _).1 hc
      obtain ⟨g',_,hCG⟩ := (h.quotient _).1 hd
      exact ⟨⟨hc,hd⟩,f,g,hf,hg,(eL _ _).2 ⟨⟨((hCF _).1 hf).1,((hCG _).1 hg).1⟩,hcmp⟩⟩
    · rintro ⟨⟨hc,hd⟩,f,g,hf,hg,hcmp⟩
      exact ⟨c,d,hc,hd,rfl,f,g,hf,hg,((eL _ _).1 hcmp).2⟩
  · intro p hp
    obtain ⟨c,d,hc,hd,e,_,_,_,_,_⟩ := (h.relation p).1 hp
    exact ⟨c,d,hc,hd,e⟩

variable {K U : A} (hU : CompleteMeasure R M K U)

include hU in
theorem nested_candidate_collapse_value (AC : NamedChoice R M)
    (hωK : R (InternalOmega.omega R M) K)
    {B P Q S F T D P' Q' S' F' T' f c x : A}
    (h : PortableCandidate.ChartFor R M K U B P Q S F T)
    (h' : PortableCandidate.ChartFor R M K U D P' Q' S' F' T')
    (hBD : sub R B D) (hc : R c Q) (hf : R f c) (e : ordEdge R M F c x) :
    ∃ d, R d Q' ∧ R f d ∧ ordEdge R M F' d x := by
  let C := QuotientChart.ofCandidate R M h
  let C' := QuotientChart.ofCandidate R M h'
  have hf₀ : R f C.raw := C.class_member_raw R M hc hf
  have hf₁ : R f C'.raw := (C'.pool f).2 (graph_codomain_mono R M ((C.pool f).1 hf₀) hBD)
  obtain ⟨d,hd,_,hfd⟩ := C'.classOf_raw R M hU hf₁
  obtain ⟨J,hJ,read⟩ := C.exists_coded_inclusion R M hU C' hBD h.carrier
  have hcd := (read c d).2 ⟨⟨hc,hd⟩,f,hf,hfd⟩
  obtain ⟨x',_,e'⟩ := h'.collapse.graph.total d hd
  have he := coded_mostowski_agree_through R M (C.wellFounded_owned R M hU AC hωK)
    hJ h.collapse h'.collapse c d x x' hcd e e'
  exact ⟨d,hd,hfd,he.symm ▸ e'⟩

include hU in
theorem candidate_values_same_chart
    {B P Q S F T f g c d x y : A}
    (h : PortableCandidate.ChartFor R M K U B P Q S F T)
    (hc : R c Q) (hd : R d Q) (hf : R f c) (hg : R g d)
    (e : ordEdge R M F c x) (e' : ordEdge R M F d y) :
    (PortableCandidate.Compare R M false K U f g ↔ x=y) ∧
      (PortableCandidate.Compare R M true K U f g ↔ R x y) := by
  let C := QuotientChart.ofCandidate R M h
  let c' : {q // R q C.classes} := ⟨c,hc⟩
  let d' : {q // R q C.classes} := ⟨d,hd⟩
  have ef := C.evaluate_of_mem R M hU c' hf
  have eg := C.evaluate_of_mem R M hU d' hg
  have hfP : R f C.raw := C.class_member_raw R M hc hf
  have hgP : R g C.raw := C.class_member_raw R M hd hg
  have hfB := (C.pool f).1 hfP
  have hgB := (C.pool g).1 hgP
  have ey : R y T := (edge_read R M h.collapse.graph e').2
  have ex : R x T := (edge_read R M h.collapse.graph e).2
  constructor
  · refine (bounded_graph_eq R M hU hfB hgB).symm.trans ?_
    change C.rawValue R M hU f hfP=C.rawValue R M hU g hgP ↔ x=y
    rw [← ef,← eg]
    constructor
    · intro hEq
      have ec : c=d := congrArg Subtype.val (C.evaluate_injective R M hU hEq)
      exact h.collapse.graph.single _ _ _ e (ec.symm ▸ e')
    · intro hEq
      have ec := h.collapse.injective c hc d hd y ey ⟨hEq ▸ e,e'⟩
      exact congrArg (C.evaluate R M hU) (Subtype.ext ec)
  · refine (bounded_graph_mem R M hU hfB hgB).symm.trans ?_
    change actualMem R M K hU (C.rawValue R M hU f hfP) (C.rawValue R M hU g hgP) ↔ R x y
    rw [← ef,← eg]
    exact (C.evaluate_mem R M hU c' d').trans (h.collapse.iso c hc d hd x ex y ey ⟨e,e'⟩)

include hU in
theorem actual_portable_compatibility (AC : NamedChoice R M)
    (hωK : R (InternalOmega.omega R M) K) : PortableCandidate.Compatibility R M K U := by
  rintro f g x y ⟨B,P,Q,S,F,T,h,c,hc,hf,e⟩ ⟨D,P',Q',S',F',T',h',d,hd,hg,e'⟩
  let E := union R M B D
  have hBE : sub R B E := fun z hz => (mem_union R M _ _ z).2 (.inl hz)
  have hDE : sub R D E := fun z hz => (mem_union R M _ _ z).2 (.inr hz)
  have hE : InternalTransitive R E := by
    intro z w hzw hw
    exact ((mem_union R M _ _ _).1 hw).elim
      (fun hB => hBE _ (h.carrier z w hzw hB)) (fun hD => hDE _ (h'.carrier z w hzw hD))
  obtain ⟨P₀,Q₀,S₀,F₀,T₀,h₀⟩ := actual_portable_charts R M hU AC hωK E hE
  obtain ⟨c₀,hc₀,hf₀,e₀⟩ := nested_candidate_collapse_value R M hU AC hωK h h₀ hBE hc hf e
  obtain ⟨d₀,hd₀,hg₀,e₀'⟩ := nested_candidate_collapse_value R M hU AC hωK h' h₀ hDE hd hg e'
  exact candidate_values_same_chart R M hU h₀ hc₀ hd₀ hf₀ hg₀ e₀ e₀'

theorem realize_actual_compatibility {n} (k u : Fin n) (ρ : Fin n → A)
    (hU : CompleteMeasure R M (ρ k) (ρ u)) (AC : NamedChoice R M)
    (hωK : R (InternalOmega.omega R M) (ρ k)) : realize R (compatibleAt k u) ρ :=
  (PortableCandidate.realize_compatibility R M k u ρ).2 (actual_portable_compatibility R M hU AC hωK)

#print axioms nested_candidate_collapse_value
#print axioms actual_portable_compatibility
#print axioms realize_actual_compatibility
end
end KaragilaYuan.SyntacticForcingModel.InternalZF.PortableGroundUltrapower

