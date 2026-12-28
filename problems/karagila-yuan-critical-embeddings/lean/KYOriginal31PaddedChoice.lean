import KYOriginalSpectorZF
import KYPortableMeasuredRegular

/-! The cofinal-family reduction in §3.1 for arbitrary (not necessarily
externally well-founded) models of ZF. The remaining local forcing task
is to exclude a single owned choice graph on an unbounded set of indices. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF.PortableGroundUltrapower

open InternalLos KYGroundModel GroundDischarge GroundHS ZFSyntax
open PortableMeasure
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 700000

noncomputable section
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

def PaddedRow (B i v : A) : Prop :=
  ∃ a, R (pair R M a v) B ∧ R i a

private def paddedEntryF : Formula 2 :=
  .ex (.ex (.ex ((pairAt 3 2 1).and
    ((pairMemAt 4 0 1).and (.mem 2 0)))))

private theorem realize_paddedEntryF (z B : A) :
    realize R paddedEntryF (extend z (fun _ : Fin 1 => B)) ↔
    ∃ i v a, z = pair R M i v ∧ R (pair R M a v) B ∧ R i a := by
  simp only [paddedEntryF, realize, realize_pairAt_any R M, realize_pairMemAt_any R M]
  rfl

theorem exists_padded_graph (K B : A) :
    (data R M K).GraphOK (fun i v => PaddedRow R M B i.val v) := by
  change ∃ L, GraphCode R M K (fun i v => PaddedRow R M B i.val v) L
  let B₀ := sUnion R M (sUnion R M B)
  let θ : Def R (fun z => ∃ i v a,
      z = pair R M i v ∧ R (pair R M a v) B ∧ R i a) :=
    ⟨1,paddedEntryF,fun _ => B,fun z => realize_paddedEntryF R M z B⟩
  let L := sep R M (product R M K B₀) θ
  refine ⟨L,fun z => (mem_sep R M (product R M K B₀) θ z).trans ?_⟩
  constructor
  · rintro ⟨hb,i,v,a,rfl,ha,hLt⟩
    obtain ⟨hi,_⟩ := (pair_mem_product R M K B₀ i v).1 hb
    exact ⟨⟨i,hi⟩,v,rfl,a,ha,hLt⟩
  · rintro ⟨i,v,rfl,a,ha,hLt⟩
    exact ⟨(pair_mem_product R M K B₀ i.val v).2 ⟨i.property,
      second_mem_doubleUnion R M (L:=B) (i:=a) ha⟩,i.val,v,a,rfl,ha,hLt⟩

theorem large_domain_strictly_unbounded {K U d : A}
    (hK : CodedInitial R M K)
    (hω : R (InternalOmega.omega R M) K)
    (hU : CompleteMeasure R M K U) (hd : R d U) :
    ∀ b, R b K → ∃ i, R i d ∧ R b i := by
  intro b hb
  obtain ⟨E,hE,hRead⟩ := InternalAtomic.PortableEaston.measured_large_tail R M hU hK hω hb
  obtain ⟨D,hD,hInter⟩ := hU.inter d hd E hE
  obtain ⟨i,hi⟩ := (hU.proper.2 D hD).2
  obtain ⟨_,hid,hiE⟩ := (hInter i).1 hi
  exact ⟨i,hid,((hRead i).1 hiE).2⟩

theorem no_uChoice_of_no_unbounded_padded_choice {K U B : A}
    (hK : CodedInitial R M K) (hω : R (InternalOmega.omega R M) K)
    (hU : CompleteMeasure R M K U)
    (hco : ∀ i, R i K → ∃ a x, R i a ∧ R (pair R M a x) B)
    (hNo : ∀ d g, sub R d K → (∀ b, R b K → ∃ i, R i d ∧ R b i) →
      (∀ i, R i d → ∃! v, ordEdge R M g i v) →
      (∀ i v, ordEdge R M g i v → R i d) →
      (∀ i v, R i d → ordEdge R M g i v → PaddedRow R M B i v) → False) :
    ¬ UChoice (measure R M K hU) := by
  intro h
  have hTotal (i : Index R K) : ∃ v, PaddedRow R M B i.val v := by
    obtain ⟨a,x,hLt,ha⟩ := hco i.val i.property
    exact ⟨x,a,ha,hLt⟩
  obtain ⟨P,G,_,⟨d,hd,hsub,hread⟩,⟨g,hg⟩,ht,hG⟩ :=
    h (fun i v => PaddedRow R M B i.val v) (exists_padded_graph R M K B) hTotal
  refine hNo d g hsub (large_domain_strictly_unbounded R M hK hω hU hd) ?_ ?_ ?_
  · intro i hi
    let j : Index R K := ⟨i,hsub i hi⟩
    obtain ⟨v,hv,hSingle⟩ := ht j ((hread j).1 hi)
    have edge (w : A) : ordEdge R M g i w ↔ G j w := graphCode_edges R M K hg j w
    exact ⟨v,(edge v).2 hv,fun w hw => hSingle w ((edge w).1 hw)⟩
  · intro i v hv
    obtain ⟨j,w,e,hw⟩ := (hg _).1 hv
    obtain ⟨hi,_⟩ := pair_inj R M e
    exact hi.symm ▸ (hread j).2 ((hG j w hw).1)
  · intro i v hi hv
    let j : Index R K := ⟨i,hsub i hi⟩
    exact (hG j v ((graphCode_edges R M K hg j v).1 hv)).2

theorem no_elementary_diagonal_of_no_unbounded_padded_choice {K U B : A}
    (hK : CodedInitial R M K) (hω : R (InternalOmega.omega R M) K)
    (hU : CompleteMeasure R M K U)
    (hco : ∀ i, R i K → ∃ a x, R i a ∧ R (pair R M a x) B)
    (hNo : ∀ d g, sub R d K → (∀ b, R b K → ∃ i, R i d ∧ R b i) →
      (∀ i, R i d → ∃! v, ordEdge R M g i v) →
      (∀ i v, ordEdge R M g i v → R i d) →
      (∀ i v, R i d → ordEdge R M g i v → PaddedRow R M B i v) → False) :
    ¬ Spector.DiagonalElementary
      (sourceClosure R M K (actual_internal_rank_bounds R M)) (measure R M K hU) :=
  fun he => no_uChoice_of_no_unbounded_padded_choice R M hK hω hU hco hNo
    ((spector_theorem_2_5 R M K (measure R M K hU)).1.1 he)

#print axioms exists_padded_graph
#print axioms no_elementary_diagonal_of_no_unbounded_padded_choice

end
end KaragilaYuan.SyntacticForcingModel.InternalZF.PortableGroundUltrapower

