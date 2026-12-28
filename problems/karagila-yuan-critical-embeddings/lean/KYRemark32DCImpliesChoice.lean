import KYRemark32DC
import KYCor26DedekindCountableChoice

/-! From full-history DC at an ordinal length, choose from any total
relation at exactly that length. The index is recovered from the actual
domain of the history. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF
open InternalLos InternalSeed InternalOmega KYGroundModel GroundDischarge GroundHS ZFSyntax
open KYGroundModel.CriticalSentenceParts (arrowAt)
open KYGroundModel.UltrapowerSentence (boundedEx)
set_option Elab.async false
set_option maxHeartbeats 1500000
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

private def allow (μ X L H x : A) : Prop :=
  ∃ i, R i μ ∧ FunctionCode R M H i X ∧ Edge R M L i x

private def allowAt {n : ℕ} (μ X L H x : Fin n) : Formula n :=
  boundedEx μ ((arrowAt H.succ 0 X.succ).and (pairMemAt L.succ 0 x.succ))

private theorem realize_allowAt {n : ℕ} (μ X L H x : Fin n) (ρ : Fin n → A) :
    realize R (allowAt μ X L H x) ρ ↔ allow R M (ρ μ) (ρ X) (ρ L) (ρ H) (ρ x) := by
  simp only [allowAt,allow,realize_model_boundedEx R,realize,realize_arrowAt_any R M,
    realize_pairMemAt_any R M,Edge]
  rfl

private theorem function_domain_unique {i j X Q H : A}
    (hi : FunctionCode R M H i X) (hj : FunctionCode R M H j Q) : i=j := by
  have subDom {a b U V : A} (ha : FunctionCode R M H a U) (hb : FunctionCode R M H b V) :
      sub R a b := by
    intro k hk
    obtain ⟨x,_,hx⟩ := ha.total k hk
    obtain ⟨k',x',hk',_,eq⟩ := hb.entries _ hx
    exact (pair_inj R M eq).1.symm ▸ hk'
  exact ext R M _ _ (fun k => ⟨subDom hi hj k,subDom hj hi k⟩)

theorem choiceOn_of_dependent_choice {μ : A} (hμ : CodedOrdinal R μ)
    (inhabit : ∃ i, R i μ) (dc : DependentChoice R M μ) : ChoiceOn R M μ := by
  intro L hL
  let X := sUnion R M (sUnion R M L)
  have hitsX (i x : A) (he : Edge R M L i x) : R x X := by
    exact (mem_sUnion R M _ _).2 ⟨upair R M i x,
      (mem_sUnion R M _ _).2 ⟨pair R M i x,he,(mem_upair R M _ _ _).2 (Or.inr rfl)⟩,
      (mem_upair R M _ _ _).2 (Or.inr rfl)⟩
  let P := power R M (product R M μ X)
  let φ : Def R (fun p => ∃ H x, p=pair R M H x ∧ allow R M μ X L H x) :=
    ⟨3,.ex (.ex ((pairAt 2 1 0).and (allowAt 3 4 5 1 0))),![μ,X,L],by
      intro p
      simp only [realize,realize_pairAt_any R M,realize_allowAt R M]
      rfl⟩
  obtain ⟨D,hD,_⟩ := owned_graph_trace R M P X (allow R M μ X L) φ
  have total : DCTotal R M μ X D := by
    intro i hi H hH
    obtain ⟨x,hx⟩ := hL i hi
    have hP : R H P := (mem_power R M _ _).2 (by
      intro p hp
      obtain ⟨j,y,hj,hy,rfl⟩ := hH.entries p hp
      exact (pair_mem_product R M _ _ _ _).2 ⟨hμ.1 j i hj hi,hy⟩)
    exact ⟨x,hitsX i x hx,(hD _ _).2 ⟨hP,hitsX i x hx,i,hi,hH,hx⟩⟩
  have hX : ∃ x, R x X := by
    obtain ⟨i,hi⟩ := inhabit
    obtain ⟨x,hx⟩ := hL i hi
    exact ⟨x,hitsX i x hx⟩
  obtain ⟨F,hF⟩ := dc X D hX total
  refine ⟨X,F,⟨hF.fn.total,hF.fn.entries,hF.fn.single⟩,?_⟩
  intro p hp
  obtain ⟨i,x,hi,hx,rfl⟩ := hF.fn.entries p hp
  obtain ⟨H,hH,hE⟩ := hF.steps i x hi hx hp
  obtain ⟨_,_,j,_,hj,hJ⟩ := (hD _ _).1 hE
  have hI := (historyRun_restrict R M hμ hi hF hH).fn
  have eq := function_domain_unique R M hI hj
  exact eq.symm ▸ hJ

theorem countable_choice_of_dependent_choice_below {limit : A}
    (hω : R (omega R M) limit) (dc : DependentChoiceBelow R M limit) :
    realize R countableChoiceSentence Fin.elim0 := by
  apply (realize_countableChoiceSentence R M).2
  exact choiceOn_of_dependent_choice R M (NativeTarski.coded_omega R M)
    ⟨zero R M,(omega_inductive R M).1⟩ (dc (omega R M) hω)

#print axioms choiceOn_of_dependent_choice
#print axioms countable_choice_of_dependent_choice_below
end KaragilaYuan.SyntacticForcingModel.InternalZF
