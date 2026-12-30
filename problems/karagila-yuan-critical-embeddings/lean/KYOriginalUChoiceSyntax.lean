import KYOriginalSpectorOwned

/-! Relate the paper's single internal U-choice formula to the admitted
family/partial-function interface of Spector's theorem. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF.PortableGroundUltrapower
open InternalLos KYGroundModel GroundDischarge GroundHS ZFSyntax
open KYGroundModel.PortableMeasure
open UltrapowerChoiceSentence (relationTotalAt partialChoiceAt choiceAt)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1000000
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

theorem realizes_relationTotal {n} (K L : Fin n) (env : Fin n → A) :
    realize R (relationTotalAt K L) env ↔
      ∀ i, R i (env K) → ∃ x, ordEdge R M (env L) i x := by
  simp only [relationTotalAt,realize_bAll,realize,realize_pairMemAt_any R M,ordEdge]
  rfl

theorem realizes_partialChoice {n} (U L : Fin n) (env : Fin n → A) :
    realize R (partialChoiceAt U L) env ↔
      ∃ s, R s (env U) ∧ ∃ t g, Graph R M g s t ∧ sub R g (env L) := by
  simp only [partialChoiceAt,realize_bEx,realize,realize_arrow R M,
    KYGroundModel.CriticalSentenceParts.subsetAt,Axioms.realize_all,Axioms.realize_imp,sub]
  rfl

theorem realizes_choice {n} (K U : Fin n) (env : Fin n → A) :
    realize R (choiceAt K U) env ↔
      ∀ L, (∀ i, R i (env K) → ∃ x, ordEdge R M L i x) →
        ∃ s, R s (env U) ∧ ∃ t g, Graph R M g s t ∧ sub R g L := by
  simp only [choiceAt,Axioms.realize_all,Axioms.realize_imp,
    realizes_relationTotal R M,realizes_partialChoice R M]
  rfl

theorem owned_relation_on (K L : A) :
    (data R M K).GraphOK (fun i y => ordEdge R M L i.val y) := by
  let φ : Formula 2 := .ex (.ex (.and (.mem 1 3) (pairAt 2 1 0)))
  let ψ : Def R (fun z => realize R φ ![z,K]) :=
    ⟨1,φ,![K],fun _ => Iff.rfl⟩
  let L' := sep R M L ψ
  refine ⟨L',fun z => ?_⟩
  have read : realize R φ ![z,K] ↔ ∃ i y, R i K ∧ z = pair R M i y := by
    simp only [φ,realize,realize_pairAt_any R M]
    rfl
  rw [mem_sep R M]
  rw [read]
  constructor
  · rintro ⟨hz,i,y,hi,e⟩
    subst z
    exact ⟨⟨i,hi⟩,y,rfl,hz⟩
  · rintro ⟨i,y,e,hy⟩
    subst z
    exact ⟨hy,i.val,y,i.property,rfl⟩

theorem realizes_choice_iff_UChoice {n} (k u : Fin n) (ρ : Fin n → A)
    (hU : SpectorUltrafilter R (ρ k) (ρ u)) :
    realize R (choiceAt k u) ρ ↔ UChoice (properOwnedMeasure R M (ρ k) hU) := by
  rw [realizes_choice R M]
  let K := ρ k
  constructor
  · intro h X hX ht
    obtain ⟨L,hL⟩ := hX
    have hLTotal (i : A) (hi : R i K) : ∃ x, ordEdge R M L i x := by
      obtain ⟨x,hx⟩ := ht ⟨i,hi⟩
      exact ⟨x,(graphCode_edges R M K hL ⟨i,hi⟩ x).2 hx⟩
    obtain ⟨s,hs,t,g,hg,hsub⟩ := h L hLTotal
    have sk : sub R s K := (hU.proper.2 s hs).1
    let D : Index R K → Prop := fun i => R i.val s
    let G : Index R K → A → Prop := fun i x => ordEdge R M g i.val x
    have code : SetCode R K D s := ⟨sk,fun _ => Iff.rfl⟩
    refine ⟨D,G,⟨s,code⟩,⟨s,hs,code⟩,owned_relation_on R M K g,?_,?_⟩
    · intro i hi
      obtain ⟨x,_,hx⟩ := hg.total i.val hi
      exact ⟨x,hx,fun y hy => hg.single _ _ _ hy hx⟩
    · intro i x hx
      exact ⟨(edge_read R M hg hx).1,(graphCode_edges R M K hL i x).1 (hsub _ hx)⟩
  · intro h L hL
    obtain ⟨D,G,_,⟨s,hs,hsk,hDs⟩,⟨g,hg⟩,total,legit⟩ :=
      h (fun i y => ordEdge R M L i.val y) (owned_relation_on R M K L)
        (fun i => hL i.val i.property)
    let t := sUnion R M (sUnion R M g)
    refine ⟨s,hs,t,g,⟨?_,?_,?_⟩,?_⟩
    · intro i hi
      let j : Index R K := ⟨i,hsk i hi⟩
      obtain ⟨y,hy,_⟩ := total j ((hDs j).1 hi)
      have hp := (graphCode_edges R M K hg j y).2 hy
      exact ⟨y,second_mem_doubleUnion R M hp,hp⟩
    · intro p hp
      obtain ⟨i,y,rfl,hei⟩ := (hg p).1 hp
      exact ⟨i.val,y,(hDs i).2 (legit i y hei).1,second_mem_doubleUnion R M hp,rfl⟩
    · intro i x y hx hy
      have hi : R i s := by
        obtain ⟨j,w,e,he⟩ := (hg _).1 hx
        obtain ⟨eq,_⟩ := pair_inj R M e
        exact eq.symm ▸ (hDs j).2 (legit j w he).1
      let j : Index R K := ⟨i,hsk i hi⟩
      obtain ⟨w,_,hOne⟩ := total j ((hDs j).1 hi)
      have read (z : A) : ordEdge R M g i z ↔ G j z := graphCode_edges R M K hg j z
      exact (hOne x ((read x).1 hx)).trans (hOne y ((read y).1 hy)).symm
    · intro p hp
      obtain ⟨i,y,rfl,he⟩ := (hg p).1 hp
      exact (legit i y he).2

#print axioms realizes_choice_iff_UChoice
end KaragilaYuan.SyntacticForcingModel.InternalZF.PortableGroundUltrapower
