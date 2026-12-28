import KYPortableFactorWellFounded
import KYPortableBoundedGroundUltraCompatibility
import KYPortableCandidateLos

/-! A true internally owned factor graph on bounded function pools
and the pure partial U-choice sentence suffice for the positive
candidate certificate, without Choice in the symmetric model. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF.PortableGroundUltrapower
open InternalLos KYGroundModel GroundDischarge GroundHS ZFSyntax
open KYGroundModel.PortableMeasure (CompleteMeasure Graph edge edge_read Large)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1650000
noncomputable section
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)
variable {K U : A} (hU : CompleteMeasure R M K U)

theorem uChoice_of_owned_partialChoice (choice : PortableCandidate.ChoiceFor R M K U) :
    UChoice (measure R M K hU) := by
  rintro X ⟨L,hL⟩ hT
  have h (i : A) (hi : R i K) : ∃ x, edge R M L i x := by
    obtain ⟨x,hx⟩ := hT ⟨i,hi⟩
    exact ⟨x,(graphCode_edges R M K hL ⟨i,hi⟩ x).2 hx⟩
  obtain ⟨s,hs,T,g,hg,hgL⟩ := choice L h
  have subS := (hU.proper.2 s hs).1
  let P (i : Index R K) := R i.val s
  let G (i : Index R K) (y : A) := edge R M g i.val y
  have code : SetCode R K P s := ⟨subS,fun _ => Iff.rfl⟩
  refine ⟨P,G,⟨s,code⟩,⟨s,hs,code⟩,⟨g,?_⟩,?_,?_⟩
  · intro p
    constructor
    · intro hp
      obtain ⟨i,y,hi,_,rfl⟩ := hg.entries p hp
      exact ⟨⟨i,subS i hi⟩,y,rfl,hp⟩
    · rintro ⟨i,y,rfl,h⟩
      exact h
  · intro i hi
    obtain ⟨y,_,hy⟩ := hg.total i.val hi
    exact ⟨y,hy,fun y' hy' => hg.single i.val y' y hy' hy⟩
  · intro i y hy
    exact ⟨(edge_read R M hg hy).1,(graphCode_edges R M K hL i y).1 (hgL _ hy)⟩

theorem reduced_ZF_of_UChoice (choice : PortableCandidate.ChoiceFor R M K U) :
    WModelOfZF (actualMem R M K hU) := by
  intro φ hf
  have d := diagonal_elementary (sourceClosure R M K (actual_internal_rank_bounds R M))
    (measure R M K hU) (uChoice_of_owned_partialChoice R M hU choice)
    (InternalOmega.zero R M) φ Axioms.emptyEnv
  have h0 : actualDiagonal R M K hU ∘ Axioms.emptyEnv = Axioms.emptyEnv :=
    Subsingleton.elim _ _
  exact h0 ▸ d.2 (M φ hf)

variable {B : A} (C : QuotientChart R M K U B)
include hU in
theorem QuotientChart.extensional_of_UChoice (choice : PortableCandidate.ChoiceFor R M K U) (hB : InternalTransitive R B) :
    ∀ c d, R c C.classes → R d C.classes →
      (∀ x, R x C.classes →
        (ordEdge R M C.membership x c ↔ ordEdge R M C.membership x d)) → c=d := by
  intro c d hc hd same
  let c' : {c : A // R c C.classes} := ⟨c,hc⟩
  let d' : {c : A // R c C.classes} := ⟨d,hd⟩
  suffices h : c'=d' from congrArg Subtype.val h
  apply C.evaluate_injective R M hU
  apply ext (actualMem R M K hU) (reduced_ZF_of_UChoice R M hU choice)
  intro x
  constructor
  · intro hx
    obtain ⟨a,rfl⟩ := C.evaluate_transitive R M hU hB c' x hx
    exact (C.evaluate_mem R M hU a d').2 ((same a.val a.property).1 ((C.evaluate_mem R M hU a c').1 hx))
  · intro hx
    obtain ⟨a,rfl⟩ := C.evaluate_transitive R M hU hB d' x hx
    exact (C.evaluate_mem R M hU a c').2 ((same a.val a.property).2 ((C.evaluate_mem R M hU a d').1 hx))

def AllBoundedWF (K U : A) : Prop :=
  ∀ B (C : QuotientChart R M K U B), SetWF R C.classes (ordEdge R M C.membership)

include hU in
theorem charts_from_ownedWF_and_UChoice (wf : AllBoundedWF R M K U)
    (choice : PortableCandidate.ChoiceFor R M K U) : PortableCandidate.Charts R M K U := by
  intro B hB
  obtain ⟨C⟩ := exists_quotientChart R M K U B
  obtain ⟨F,T,hC⟩ := exists_coded_mostowskiCollapse R M (wf B C)
    (C.extensional_of_UChoice R M hU choice hB)
  exact ⟨C.raw,C.classes,C.membership,F,T,C.exact_candidate_chart R M hB hC⟩

include hU in
theorem nested_candidate_value_of_ownedWF (wf : AllBoundedWF R M K U)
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
  have he := coded_mostowski_agree_through R M (wf B C)
    hJ h.collapse h'.collapse c d x x' hcd e e'
  exact ⟨d,hd,hfd,he.symm ▸ e'⟩

include hU in
theorem portable_compatibility_of_ownedWF (wf : AllBoundedWF R M K U)
    (charts : PortableCandidate.Charts R M K U) : PortableCandidate.Compatibility R M K U := by
  rintro f g x y ⟨B,P,Q,S,F,T,h,c,hc,hf,e⟩ ⟨D,P',Q',S',F',T',h',d,hd,hg,e'⟩
  let E := union R M B D
  have hBE : sub R B E := fun z hz => (mem_union R M _ _ z).2 (.inl hz)
  have hDE : sub R D E := fun z hz => (mem_union R M _ _ z).2 (.inr hz)
  have hE : InternalTransitive R E := by
    intro z w hzw hw
    exact ((mem_union R M _ _ _).1 hw).elim
      (fun hB => hBE _ (h.carrier z w hzw hB)) (fun hD => hDE _ (h'.carrier z w hzw hD))
  obtain ⟨P₀,Q₀,S₀,F₀,T₀,h₀⟩ := charts E hE
  obtain ⟨c₀,hc₀,hf₀,e₀⟩ := nested_candidate_value_of_ownedWF R M hU wf h h₀ hBE hc hf e
  obtain ⟨d₀,hd₀,hg₀,e₀'⟩ := nested_candidate_value_of_ownedWF R M hU wf h' h₀ hDE hd hg e'
  exact candidate_values_same_chart R M hU h₀ hc₀ hd₀ hf₀ hg₀ e₀ e₀'

include hU in
theorem candidate_certificate_from_ownedWF_and_UChoice (wf : AllBoundedWF R M K U)
    (choice : PortableCandidate.ChoiceFor R M K U) : PortableCandidate.Certificate R M K U := by
  have charts := charts_from_ownedWF_and_UChoice R M hU wf choice
  refine ⟨⟨hU.proper,?_,hU.inter,hU.ultra⟩,choice,charts,
    portable_compatibility_of_ownedWF R M hU wf charts⟩
  intro s hs t h
  exact hU.upward s hs t h

#print axioms candidate_certificate_from_ownedWF_and_UChoice
end
end KaragilaYuan.SyntacticForcingModel.InternalZF.PortableGroundUltrapower
