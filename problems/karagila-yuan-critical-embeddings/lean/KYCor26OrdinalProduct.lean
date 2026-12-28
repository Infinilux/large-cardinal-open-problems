import KYOriginal33OrdinalBucket

/-! Lexicographic indexing of a product of two owned ordinals.
Well-foundedness is relative to owned subsets, not the external model. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF
open InternalLos KYGroundModel ZFSyntax GroundDischarge GroundHS
open UltrapowerSentence (boundedEx)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1100000
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

def LexPair (x y : A) : Prop :=
  ∃ i j k l, x=pair R M i j ∧ y=pair R M k l ∧
    (R i k ∨ (i=k ∧ R j l))

def lexPairAt {n} (x y : Fin n) : Formula n :=
  .ex (.ex (.ex (.ex ((pairAt x.succ.succ.succ.succ 3 2).and
    ((pairAt y.succ.succ.succ.succ 1 0).and
      (Axioms.disj (.mem 3 1) ((Formula.eq 3 1).and (.mem 2 0))))))))

theorem realize_lexPairAt {n} (x y : Fin n) (ρ : Fin n → A) :
    realize R (lexPairAt x y) ρ ↔ LexPair R M (ρ x) (ρ y) := by
  simp only [lexPairAt,LexPair,realize,realize_pairAt_any R M,Axioms.realize_disj]
  rfl

theorem lexPair_read {i j k l : A} :
    LexPair R M (pair R M i j) (pair R M k l) ↔ R i k ∨ (i=k ∧ R j l) := by
  constructor
  · rintro ⟨i',j',k',l',a,b,h⟩
    obtain ⟨rfl,rfl⟩ := pair_inj R M a
    obtain ⟨rfl,rfl⟩ := pair_inj R M b
    exact h
  · exact fun h => ⟨i,j,k,l,rfl,rfl,h⟩

theorem lexPair_wf {a b : A} (ha : CodedOrdinal R a) (hb : CodedOrdinal R b) :
    SetWF R (product R M a b) (LexPair R M) := by
  intro X hX hne
  let ψ : Def R (fun i => ∃ j, R j b ∧ ordEdge R M X i j) :=
    ⟨2,boundedEx 1 (pairMemAt 3 1 0),![b,X],fun i => by
      simp only [realize_model_boundedEx R,realize_pairMemAt_any R M]; rfl⟩
  let P := sep R M a ψ
  have hP (i : A) : R i P ↔ R i a ∧ ∃ j, R j b ∧ ordEdge R M X i j :=
    mem_sep R M a ψ i
  have np : ∃ i, R i P := by
    obtain ⟨p,hp⟩ := hne
    obtain ⟨i,j,hi,hj,rfl⟩ := (mem_product R M _ _ _).1 (hX p hp)
    exact ⟨i,(hP i).2 ⟨hi,j,hj,hp⟩⟩
  obtain ⟨i,hi,imin⟩ := named_least_of_ordinal R M ha.2 (fun i hi => ((hP i).1 hi).1) np
  let φ : Def R (fun j => ordEdge R M X i j) :=
    ⟨2,pairMemAt 1 2 0,![X,i],fun j => realize_pairMemAt_any R M 1 2 0 (extend j ![X,i])⟩
  let Q := sep R M b φ
  have hQ (j : A) : R j Q ↔ R j b ∧ ordEdge R M X i j := mem_sep R M b φ j
  obtain ⟨j,hj,jmin⟩ := named_least_of_ordinal R M hb.2 (fun j hj => ((hQ j).1 hj).1)
    (((hP i).1 hi).2.imp fun j h => (hQ j).2 h)
  refine ⟨pair R M i j,((hQ j).1 hj).2,?_⟩
  intro p hp lt
  obtain ⟨k,l,hk,hl,rfl⟩ := (mem_product R M _ _ _).1 (hX p hp)
  have hk' := (hP k).2 ⟨hk,l,hl,hp⟩
  rcases (lexPair_read R M).1 lt with ltFirst|⟨rfl,ltSecond⟩
  · rcases imin k hk' with rfl|rev
    · exact InternalOmega.not_self R M _ ltFirst
    · exact setWF_noSwap R M (membership_setWF R M a) ((hP i).1 hi).1 hk rev ltFirst
  · rcases jmin l ((hQ l).2 ⟨hl,hp⟩) with rfl|rev
    · exact InternalOmega.not_self R M _ ltSecond
    · exact setWF_noSwap R M (membership_setWF R M b) ((hQ j).1 hj).1 hl rev ltSecond

/-- The actual owned product of two internal ordinals has an ordinal
indexing. This does not use external metatheoretic well-foundedness. -/
theorem ordinal_index_product {a b : A} (ha : CodedOrdinal R a) (hb : CodedOrdinal R b) :
    ∃ D J, CodedOrdinal R D ∧ CodedBijection R M (product R M a b) D J := by
  let P := product R M a b
  let ψ : Def R (fun p => ∃ x y, p=pair R M x y ∧ LexPair R M x y) :=
    ⟨0,.ex (.ex ((pairAt 2 1 0).and (lexPairAt 1 0))),Fin.elim0,fun p => by
      simp only [realize,realize_pairAt_any R M,realize_lexPairAt R M]; rfl⟩
  obtain ⟨L,hL,_⟩ := owned_graph_trace R M P P (LexPair R M) ψ
  have wf : SetWF R P (ordEdge R M L) := by
    intro X hX hne
    obtain ⟨x,hx,hmin⟩ := lexPair_wf R M ha hb X hX hne
    exact ⟨x,hx,fun y hy e => hmin y hy ((hL y x).1 e).2.2⟩
  have tri : OrderLinear R M P L := by
    intro x y hx hy
    obtain ⟨i,j,hi,hj,rfl⟩ := (mem_product R M _ _ _).1 hx
    obtain ⟨k,l,hk,hl,rfl⟩ := (mem_product R M _ _ _).1 hy
    rcases ha.2 i k hi hk with rfl|lt|gt
    · rcases hb.2 j l hj hl with rfl|lt|gt
      · exact .inl rfl
      · exact .inr (.inl ((hL _ _).2 ⟨hx,hy,(lexPair_read R M).2 (.inr ⟨rfl,lt⟩)⟩))
      · exact .inr (.inr ((hL _ _).2 ⟨hy,hx,(lexPair_read R M).2 (.inr ⟨rfl,gt⟩)⟩))
    · exact .inr (.inl ((hL _ _).2 ⟨hx,hy,(lexPair_read R M).2 (.inl lt)⟩))
    · exact .inr (.inr ((hL _ _).2 ⟨hy,hx,(lexPair_read R M).2 (.inl gt)⟩))
  obtain ⟨D,J,hJ⟩ := internal_orderType_exists R M wf tri
  refine ⟨D,J,⟨hJ.target_transitive,internal_orderType_target_linear R M tri hJ⟩,
    ⟨⟨hJ.total,hJ.entries,hJ.single,?_⟩,hJ.onto⟩⟩
  intro x y d hx hy
  rcases tri x y (InternalOrderIso.edge_read R M hJ hx).1 (InternalOrderIso.edge_read R M hJ hy).1 with e|lt|gt
  · exact e
  · exact (InternalOmega.not_self R M d ((hJ.order x y d d hx hy).2 lt)).elim
  · exact (InternalOmega.not_self R M d ((hJ.order y x d d hy hx).2 gt)).elim

#print axioms ordinal_index_product
end KaragilaYuan.SyntacticForcingModel.InternalZF
