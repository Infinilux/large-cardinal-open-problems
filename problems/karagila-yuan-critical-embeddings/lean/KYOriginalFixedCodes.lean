import KYPortableLiteralFactorParameters

/-! Internally owned short codes are fixed as whole objects, not merely
at externally standard index positions. The statement applies to
finite strings, even in an externally nonstandard membership model. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston.Original
open InternalLos InternalZF InternalSeed KYGroundModel ZFSyntax GroundDischarge
open FiniteRowTransfer GroundHS
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 800000
universe u v
variable {A : Type u} {B : Type v}
variable (R : A → A → Prop) (M : WModelOfZF R)
variable (S : B → B → Prop) (N : WModelOfZF S)
variable (J : B → A) (elem : Elementary S R J) (E : EndExtension R S)

include M N elem in
theorem fixed_owned_graph {D F : B} (graph : GraphOn S D F)
    (domain : E.map (J D) = D)
    (fixI : ∀ i, S i D → E.map (J i) = i)
    (fixV : ∀ i y, Edge S F i y → E.map (J y) = y) :
    E.map (J F) = F := by
  have image := end_graph_image R M S N E (image_literal_graphOn R S N J elem graph)
  have transfer (i y : B) (hi : S i D) (h : Edge S F i y) :
      Edge S (E.map (J F)) i y := by
    have hT : Edge R (J F) (J i) (J y) := (realize_edge R 0 1 2 (J ∘ (![F,i,y] : Fin 3 → B))).1
      ((elem (pairMemAt (0 : Fin 3) 1 2) ![F,i,y]).2
        ((realize_edge S 0 1 2 (![F,i,y] : Fin 3 → B)).2 h))
    have hE := (end_image_edge R M S N E).2 hT
    rwa [fixI i hi,fixV i y h] at hE
  apply ext S N
  intro p
  constructor
  · intro hp
    obtain ⟨i,y,hi,hPair⟩ := image.entries p hp
    have hi' : S i D := domain ▸ hi
    obtain ⟨z,hz⟩ := graph.total i hi'
    have hY : Edge S (E.map (J F)) i y := ⟨p,hp,hPair⟩
    have ey : y = z := image.functional i y z hY (transfer i z hi' hz)
    have hPair' : p = pair S N i y := (PortableCheck.nativePair_iff_pair S N p i y).1 hPair
    have hZ := (literal_edge_iff_ordEdge S N F i z).1 hz
    change S (pair S N i z) F at hZ
    rw [hPair',ey]
    exact hZ
  · intro hp
    obtain ⟨i,y,hi,hPair⟩ := graph.entries p hp
    have he := (literal_edge_iff_ordEdge S N (E.map (J F)) i y).1
      (transfer i y hi ⟨p,hp,hPair⟩)
    exact ((PortableCheck.nativePair_iff_pair S N p i y).1 hPair).symm ▸ he

include M N elem in
theorem fixed_short_owned_graph {K D F codomain : B}
    (hK : CodedOrdinal S K) (hD : S D K) (hCod : S codomain K)
    (graph : GraphOn S D F) (bounded : ∀ i y, Edge S F i y → S y codomain)
    (fix : ∀ x, S x K → E.map (J x) = x) :
    E.map (J F) = F :=
  fixed_owned_graph R M S N J elem E graph (fix D hD)
    (fun i hi => fix i (hK.1 i D hi hD))
    (fun i y h => fix y (hK.1 y codomain (bounded i y h) hCod))

#print axioms fixed_owned_graph
#print axioms fixed_short_owned_graph
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston.Original
