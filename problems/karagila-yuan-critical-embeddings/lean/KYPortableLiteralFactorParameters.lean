import KYPortableLiteralStageTables
import KYSyntacticLiteralEastonSystem
import KYSyntacticSeedMeasure
import KYSyntacticEndExtension
import KYFiniteRowPhiBridge

/-! Real ground image of the literal condition pool and recovery of all
original low stages and their cutoff graph. The inner model need not be
externally transitive or well-founded. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston

open InternalLos InternalZF KYGroundModel ZFSyntax GroundDischarge GroundHS FiniteRowTransfer GlobalUltrapowerSentence
open InternalSeed
open scoped Classical

set_option Elab.async false
set_option maxHeartbeats 1100000

universe u v
variable {A : Type u} {B : Type v} (R : A → A → Prop) (M : WModelOfZF R)
variable (S : B → B → Prop) (N : WModelOfZF S)

theorem graphOn_of_graphFor {ι g : A} (h : realize R (graphForAt (n:=2) 0 1) ![ι,g]) :
    GraphOn R ι g := by
  simp only [graphForAt,realize,CriticalSentenceParts.arrowAt,Axioms.realize_all,
    Axioms.realize_imp,realize_edge,realize_pair] at h
  obtain ⟨_,ht,he,hf⟩ := h
  exact ⟨fun p hp => by obtain ⟨x,y,hx,_,e⟩ := he p hp; exact ⟨x,y,hx,e⟩,
    fun x hx => by obtain ⟨y,_,p,hp,e⟩ := ht x hx; exact ⟨y,p,hp,e⟩,
    fun x y z hy hz => hf x y z ⟨hy,hz⟩⟩

variable (J : B → A) (ele : Elementary S R J)

include N ele in
theorem image_literal_graphOn {ι g : B} (h : GraphOn S ι g) :
    GraphOn R (J ι) (J g) := by
  have he : J ∘ (![ι,g] : Fin 2 → B) = (![J ι,J g] : Fin 2 → A) := by
    funext i
    fin_cases i <;> rfl
  apply graphOn_of_graphFor R
  rw [← he]
  exact (ele (graphForAt 0 1) ![ι,g]).2 (graphFor_of_GraphOn S (union_exists_of_zf S N) h)

include ele in
theorem image_literal_condition_pool {Q D Ω C Bit Cuts : B} (h : Pool S N Q D Ω C Bit Cuts) :
    Pool R M (J Q) (J D) (J Ω) (J C) (J Bit) (J Cuts) :=
  (realize_pool R M 0 1 2 3 4 5 (J ∘ (![Q,D,Ω,C,Bit,Cuts] : Fin 6 → B))).1
    ((ele (PriorEastonConditions.poolAt 0 1 2 3 4 5) ![Q,D,Ω,C,Bit,Cuts]).2
      ((realize_pool S N 0 1 2 3 4 5 (![Q,D,Ω,C,Bit,Cuts] : Fin 6 → B)).2 h))

variable (E : EndExtension R S)

include M N in
theorem end_image_edge {g x y : A} :
    Edge S (E.map g) (E.map x) (E.map y) ↔ Edge R g x y :=
  (literal_edge_iff_ordEdge S N _ _ _).trans
    ((E.edge_iff R S M N g x y).trans (literal_edge_iff_ordEdge R M _ _ _).symm)

include M N in
theorem end_graph_image {ι g : A} (h : GraphOn R ι g) : GraphOn S (E.map ι) (E.map g) := by
  have read (p : B) (hp : S p (E.map g)) :
      ∃ x y : A, R x ι ∧ p=pair S N (E.map x) (E.map y) := by
    obtain ⟨p₀,hp₀,rfl⟩ := E.lift_member g p hp
    obtain ⟨x,y,hx,e⟩ := h.entries p₀ hp₀
    rw [(PortableCheck.nativePair_iff_pair R M p₀ x y).1 e,E.pair_map R S M N]
    exact ⟨x,y,hx,rfl⟩
  refine ⟨?_,?_,?_⟩
  · intro p hp
    obtain ⟨x,y,hx,e⟩ := read p hp
    exact ⟨E.map x,E.map y,(E.mem_iff _ _).2 hx,(PortableCheck.nativePair_iff_pair S N _ _ _).2 e⟩
  · intro x hx
    obtain ⟨x₀,hx₀,rfl⟩ := E.lift_member ι x hx
    obtain ⟨y,hy⟩ := h.total x₀ hx₀
    exact ⟨E.map y,(end_image_edge R M S N E).2 hy⟩
  · intro x y z hy hz
    obtain ⟨x₀,y₀,_,ey⟩ := read _ ((literal_edge_iff_ordEdge S N _ _ _).1 hy)
    obtain ⟨x₁,z₀,_,ez⟩ := read _ ((literal_edge_iff_ordEdge S N _ _ _).1 hz)
    obtain ⟨ex,eqy⟩ := pair_inj S N ey
    obtain ⟨ex',eqz⟩ := pair_inj S N ez
    have eq := E.map.injective (ex.symm.trans ex')
    subst x₁
    have hy' : Edge S (E.map g) (E.map x₀) (E.map y₀) := by simpa only [← ex,← eqy] using hy
    have hz' : Edge S (E.map g) (E.map x₀) (E.map z₀) := by simpa only [← ex',← eqz] using hz
    exact eqy.trans ((congrArg E.map (h.functional x₀ y₀ z₀
      ((end_image_edge R M S N E).1 hy')
      ((end_image_edge R M S N E).1 hz'))).trans eqz.symm)

include ele in
theorem composite_literal_mem (x y : B) : S (E.map (J x)) (E.map (J y)) ↔ S x y := by
  refine (E.mem_iff _ _).trans ?_
  have h := ele (.mem 0 1) (![x,y] : Fin 2 → B)
  change R (J x) (J y) ↔ S x y at h
  exact h

include M N ele in
theorem composite_literal_edge (g x y : B) :
    Edge S (E.map (J g)) (E.map (J x)) (E.map (J y)) ↔ Edge S g x y :=
  (end_image_edge R M S N E).trans
    ((realize_edge R 0 1 2 (J ∘ (![g,x,y] : Fin 3 → B))).symm.trans
      ((ele (pairMemAt 0 1 2) (![g,x,y] : Fin 3 → B)).trans
        (realize_edge S 0 1 2 (![g,x,y] : Fin 3 → B))))

theorem ActualSource.cutoff_below_critical {D C Cuts κ a L : B}
    (T : ActualSource S N D C Cuts κ) (hL : Edge S C a L) : S L κ := by
  have ha := T.geometry.below a (T.geometry.cutoffs.edge_index hL)
  let s := InternalOmega.succ S N a
  have hs : S s κ := PortableCohen.internal_initial_succ_closed S N T.geometry.kappaInitial T.geometry.omegaKappa ha
  obtain ⟨b,hb,hsb⟩ := T.geometry.cofinal s hs
  have hbκ := T.geometry.below b hb
  have ab : S a b := hsb.elim (fun h =>
    (CodedOrdinal.member S N T.geometry.kappaInitial.1 hbκ).1 a s
      ((InternalOmega.mem_succ S N a a).2 (.inl rfl)) h)
    (fun e => e ▸ (InternalOmega.mem_succ S N a a).2 (.inl rfl))
  obtain ⟨K,hK⟩ := T.geometry.cutoffs.total b hb
  obtain ⟨_,_,hbC,_,_⟩ := T.geometry.stage b K hK
  obtain ⟨_,_,_,_,hLC⟩ := T.geometry.stage a L hL
  rcases CodedOrdinal.compare S N hLC.2.1.1 hbC.1 with e|e|e
  · exact e.symm ▸ hbκ
  · exact T.geometry.kappaInitial.1.1 L b e hbκ
  · exact (hLC.2.2.2 b e ⟨hbC,ab⟩).elim

include M ele in
theorem ActualSource.low_image_parameters {D C Cuts κ : B} (T : ActualSource S N D C Cuts κ)
    (fix : ∀ x, S x κ → E.map (J x)=x) :
    ∀ a, S a κ → (S a (E.map (J D)) ↔ S a D) ∧
      ∀ L, Edge S (E.map (J C)) a L ↔ Edge S C a L := by
  intro a ha
  have read : S a (E.map (J D)) ↔ S a D := by
    simpa only [fix a ha] using (composite_literal_mem R S J ele E a D)
  have hC := end_graph_image R M S N E (image_literal_graphOn R S N J ele T.geometry.cutoffs)
  have forward {L : B} (hL : Edge S C a L) : Edge S (E.map (J C)) a L := by
    simpa only [fix a ha,fix L (ActualSource.cutoff_below_critical S N T hL)] using
      (composite_literal_edge R M S N J ele E C a L).2 hL
  refine ⟨read,fun L => ⟨fun hL => ?_,forward⟩⟩
  obtain ⟨L₀,hL₀⟩ := T.geometry.cutoffs.total a (read.1 (hC.edge_index hL))
  exact (hC.functional a L₀ L (forward hL₀) hL) ▸ hL₀

#print axioms image_literal_condition_pool
#print axioms ActualSource.low_image_parameters
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston
