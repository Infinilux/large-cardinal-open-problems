import KYSyntacticMostowskiUnion

/-! The actual Mostowski recursion inside the model. A partial
solution on a downward-closed subdomain can be extended once all
predecessor values exist. Collection and compatibility then give
the entire graph on the original source domain. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF
open InternalLos KYGroundModel GroundDischarge GroundHS ZFSyntax
open UltrapowerSentence (boundedEx)
open InternalSeed (Edge)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1400000

universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

theorem exists_predecessorValue_set (D rel F x : A) :
    ∃ V, ∀ b, R b V ↔ ∃ y, R y D ∧ ordEdge R M rel y x ∧ ordEdge R M F y b := by
  let φ : Formula 5 := boundedEx 1 ((pairMemAt 3 0 5).and (pairMemAt 4 0 1))
  have hφ : Def R (fun b => ∃ y, R y D ∧ ordEdge R M rel y x ∧ ordEdge R M F y b) :=
    ⟨4,φ,![D,rel,F,x],by
      intro b
      simp only [φ,realize_model_boundedEx R,realize,ordEdge,realize_pairMemAt_any R M]
      rfl⟩
  obtain ⟨V,hV⟩ := sepExists R M (sUnion R M (sUnion R M F)) hφ
  exact ⟨V,fun b => (hV b).trans ⟨And.right,fun h => ⟨by
    obtain ⟨y,_,_,he⟩ := h
    exact coded_graph_value_in_double_union R M (i:=y) he,h⟩⟩⟩

theorem extend_partialMostowski {D rel S F x : A}
    (hF : PartialMostowski R M D rel S F) (hx : R x D) (hxN : ¬ R x S)
    (hPred : ∀ y, R y D → ordEdge R M rel y x → R y S) :
    ∃ F' S', R x S' ∧ PartialMostowski R M D rel S' F' := by
  obtain ⟨V,hV⟩ := exists_predecessorValue_set R M D rel F x
  let S' := union R M S (single R M x)
  let F' := union R M F (single R M (pair R M x V))
  have dom (y : A) : R y S' ↔ R y S ∨ y=x := by
    rw [show S'=union R M S (single R M x) from rfl,mem_union R M,mem_single R M]
  have entries (p : A) : R p F' ↔ R p F ∨ p=pair R M x V := by
    rw [show F'=union R M F (single R M (pair R M x V)) from rfl,mem_union R M,mem_single R M]
  have read (a b : A) : ordEdge R M F' a b ↔ ordEdge R M F a b ∨ a=x ∧ b=V :=
    (entries _).trans (or_congr Iff.rfl ⟨pair_inj R M,fun ⟨rfl,rfl⟩ => rfl⟩)
  have belowOld (a y : A) (ha : R a S') (hy : R y D) (he : ordEdge R M rel y a) :
      R y S := by
    rcases (dom a).1 ha with ha'|rfl
    · exact hF.closed a y ha' hy he
    · exact hPred y hy he
  have unchanged (a b : A) (ha : R a S') :
      (∃ y, R y D ∧ ordEdge R M rel y a ∧ ordEdge R M F' y b) ↔
      (∃ y, R y D ∧ ordEdge R M rel y a ∧ ordEdge R M F y b) := by
    constructor
    · rintro ⟨y,hy,he,hyb⟩
      rcases (read y b).1 hyb with hyb'|⟨e,_⟩
      · exact ⟨y,hy,he,hyb'⟩
      · exact (hxN (e ▸ belowOld a y ha hy he)).elim
    · rintro ⟨y,hy,he,hyb⟩
      exact ⟨y,hy,he,(read y b).2 (Or.inl hyb)⟩
  refine ⟨F',S',(dom x).2 (Or.inr rfl),⟨?_,?_,?_,?_,?_,?_⟩⟩
  · intro a ha
    exact ((dom a).1 ha).elim (hF.subDom a) (fun e => e.symm ▸ hx)
  · intro a y ha hy he
    exact (dom y).2 (Or.inl (belowOld a y ha hy he))
  · intro a ha
    rcases (dom a).1 ha with ha'|e
    · obtain ⟨b,he⟩ := hF.total a ha'
      exact ⟨b,(read a b).2 (Or.inl he)⟩
    · exact ⟨V,(read a V).2 (Or.inr ⟨e,rfl⟩)⟩
  · intro p hp
    rcases (entries p).1 hp with h|eq
    · obtain ⟨a,b,ha,e⟩ := hF.entries p h
      exact ⟨a,b,(dom a).2 (Or.inl ha),e⟩
    · exact ⟨x,V,(dom x).2 (Or.inr rfl),eq⟩
  · intro a u v hu hv
    rcases (read a u).1 hu with hUF|⟨eu,huV⟩ <;> rcases (read a v).1 hv with hVF|⟨ev,hvV⟩
    · exact hF.single a u v hUF hVF
    · exact (hxN (ev ▸ hF.source_mem R M hUF)).elim
    · exact (hxN (eu ▸ hF.source_mem R M hVF)).elim
    · exact huV.trans hvV.symm
  · intro a v h b
    rcases (read a v).1 h with hOld|⟨e,hv⟩
    · exact (hF.recursion a v hOld b).trans
        (unchanged a b ((dom a).2 (Or.inl (hF.source_mem R M hOld)))).symm
    · subst a v
      exact (hV b).trans (unchanged x b ((dom x).2 (Or.inr rfl))).symm

/-- Recursion on an arbitrary owned well-founded relation, with
no assumed linearity, ambient well-foundedness or extensionality. -/
theorem exists_mostowski_recursion {D rel : A}
    (hw : SetWF R D (ordEdge R M rel)) :
    ∃ F, PartialMostowski R M D rel D F := by
  let P x := ∃ F S, R x S ∧ PartialMostowski R M D rel S F
  have bad : Def R (fun x => ¬ P x) :=
    ⟨2,.not (.ex mostowskiWitnessF),![D,rel],by
      intro x
      simp only [realize,P]
      exact not_congr (exists_congr (fun F => realize_mostowskiWitnessF R M D rel x F))⟩
  have localEvery : ∀ x, R x D → P x := by
    apply inductionOn_def R M hw bad
    intro x hx ih
    obtain ⟨a,ha⟩ := exists_predecessorSet R M D rel x
    have hLocal (y : A) (hy : R y a) : P y := ih y ((ha y).1 hy).1 ((ha y).1 hy).2
    obtain ⟨S,F,hF,hS⟩ := collect_partialMostowski_cover R M hw hLocal
    by_cases h : R x S
    · exact ⟨F,S,h,hF⟩
    · exact extend_partialMostowski R M hF hx h (fun y hy he => hS y ((ha y).2 ⟨hy,he⟩))
  obtain ⟨S,F,hF,hSub⟩ := collect_partialMostowski_cover R M hw localEvery
  have e := ext R M S D (fun x => ⟨hF.subDom x,hSub x⟩)
  exact ⟨F,e ▸ hF⟩

#print axioms extend_partialMostowski
#print axioms exists_mostowski_recursion
end KaragilaYuan.SyntacticForcingModel.InternalZF
