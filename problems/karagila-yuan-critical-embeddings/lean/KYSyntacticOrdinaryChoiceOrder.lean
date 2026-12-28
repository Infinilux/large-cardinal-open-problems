import KYPortableNormalizeMeasure
import KYSyntacticCodedOrdinal
import KYSyntacticOwnedInjection

/-! The internal ZF quotient needs only a coded partial surjection from
each internal ordinal into the corresponding set. Taking least
preimages uses Separation and Foundation of the quotient itself. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF

open InternalLos KYGroundModel GroundDischarge GroundHS ZFSyntax
open KYGroundModel.UltrapowerSentence (boundedAll boundedEx)
open KYGroundModel.PortableMeasure (NamedChoice LeastNamed)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1400000
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

def LeastIndex (D F x i : A) : Prop :=
  R i D ∧ ordEdge R M F i x ∧
    ∀ j, R j D → ordEdge R M F j x → j=i ∨ R i j

def leastIndexAt {n} (D F x i : Fin n) : Formula n :=
  (Formula.mem i D).and ((pairMemAt F i x).and (boundedAll D
    (Axioms.imp (pairMemAt F.succ 0 x.succ)
      (Axioms.disj (.eq 0 i.succ) (.mem i.succ 0)))))

theorem realize_leastIndexAt {n} (D F x i : Fin n) (ρ : Fin n → A) :
    realize R (leastIndexAt D F x i) ρ ↔ LeastIndex R M (ρ D) (ρ F) (ρ x) (ρ i) := by
  simp only [leastIndexAt,LeastIndex,ordEdge,realize_model_boundedAll R,
    realize,Axioms.realize_imp,Axioms.realize_disj,realize_pairMemAt_any R M]
  rfl

def CoveredOrder (D F x y : A) : Prop :=
  ∃ i j, LeastIndex R M D F x i ∧ LeastIndex R M D F y j ∧ R i j

def coveredOrderAt {n} (D F x y : Fin n) : Formula n :=
  .ex (.ex ((leastIndexAt D.succ.succ F.succ.succ x.succ.succ 1).and
    ((leastIndexAt D.succ.succ F.succ.succ y.succ.succ 0).and (.mem 1 0))))

theorem realize_coveredOrderAt {n} (D F x y : Fin n) (ρ : Fin n → A) :
    realize R (coveredOrderAt D F x y) ρ ↔ CoveredOrder R M (ρ D) (ρ F) (ρ x) (ρ y) := by
  simp only [coveredOrderAt,CoveredOrder,realize,realize_leastIndexAt R M]
  rfl

include M in
/-- An internal ordinal need not be an externally well-founded order.
Every nonempty *internal* subset nevertheless has a least point, by
the model's Foundation plus linearity of ordinal membership. -/
theorem named_least_of_ordinal {D a : A} (linear : ∀ x y, R x D → R y D → x=y ∨ R x y ∨ R y x)
    (ha : sub R a D) (hne : ∃ i, R i a) :
    ∃ i, R i a ∧ ∀ j, R j a → j=i ∨ R i j := by
  obtain ⟨i,hi,hMin⟩ := membership_setWF R M D a ha hne
  refine ⟨i,hi,fun j hj => ?_⟩
  rcases linear i j (ha _ hi) (ha _ hj) with e|hij|hji
  · exact .inl e.symm
  · exact .inr hij
  · exact (hMin _ hj hji).elim

theorem leastIndex_unique {D F x i j : A} (hi : LeastIndex R M D F x i)
    (hj : LeastIndex R M D F x j) : i=j := by
  rcases hj.2.2 _ hi.1 hi.2.1 with e|hji
  · exact e
  · rcases hi.2.2 _ hj.1 hj.2.1 with e|hij
    · exact e.symm
    · exact (setWF_noSwap R M (membership_setWF R M D) hi.1 hj.1 hij hji).elim

theorem leastIndex_exists {D F x : A} (linear : ∀ i j, R i D → R j D → i=j ∨ R i j ∨ R j i)
    (he : ∃ i, R i D ∧ ordEdge R M F i x) : ∃ i, LeastIndex R M D F x i := by
  let ψ : Def R (fun i => ordEdge R M F i x) :=
    ⟨2,pairMemAt 1 0 2,![F,x],fun i =>
      realize_pairMemAt_any R M 1 0 2 (extend i ![F,x])⟩
  let C := sep R M D ψ
  have hd (i : A) : R i C ↔ R i D ∧ ordEdge R M F i x := mem_sep R M D ψ i
  obtain ⟨i,hi,hm⟩ := named_least_of_ordinal R M linear
    (fun j hj => ((hd j).1 hj).1) (he.imp fun j hj => (hd j).2 hj)
  obtain ⟨hiD,hiE⟩ := (hd i).1 hi
  exact ⟨i,hiD,hiE,fun j hjD hjE => hm j ((hd j).2 ⟨hjD,hjE⟩)⟩

/-- A partial function with domain inside an internal ordinal and range
covering a set yields that set's model-owned well-order. No selection
function or well-order in the quotient is among the premises. -/
theorem wellOrder_of_partial_ordinal_cover {D F B : A}
    (linear : ∀ i j, R i D → R j D → i=j ∨ R i j ∨ R j i)
    (single : ∀ i x y, ordEdge R M F i x → ordEdge R M F i y → x=y)
    (onto : ∀ x, R x B → ∃ i, R i D ∧ ordEdge R M F i x) :
    ∃ W, ∀ X, sub R X B → (∃ x, R x X) → ∃! x, LeastNamed R M X W x := by
  let ψ : Def R (fun p => ∃ x y, p=pair R M x y ∧ CoveredOrder R M D F x y) :=
    ⟨2,.ex (.ex ((pairAt 2 1 0).and (coveredOrderAt 3 4 1 0))),![D,F],fun p => by
      simp only [realize,realize_pairAt_any R M,realize_coveredOrderAt R M]; rfl⟩
  obtain ⟨W,hW,_⟩ := owned_graph_trace R M B B _ ψ
  refine ⟨W,fun X hX hNE => ?_⟩
  let θ : Def R (fun i => ∃ x, R x X ∧ LeastIndex R M D F x i) :=
    ⟨3,boundedEx 1 (leastIndexAt 3 4 0 1),![X,D,F],fun i => by
      simp only [realize_model_boundedEx R,realize_leastIndexAt R M]; rfl⟩
  let C := sep R M D θ
  have hC (i : A) : R i C ↔ R i D ∧ ∃ x, R x X ∧ LeastIndex R M D F x i := mem_sep R M D θ i
  have hNon : ∃ i, R i C := by
    obtain ⟨x,hx⟩ := hNE
    obtain ⟨i,hi⟩ := leastIndex_exists R M linear (onto x (hX x hx))
    exact ⟨i,(hC i).2 ⟨hi.1,x,hx,hi⟩⟩
  obtain ⟨i,hi,hMin⟩ := named_least_of_ordinal R M linear
    (fun j hj => ((hC j).1 hj).1) hNon
  obtain ⟨_,x,hx,hxi⟩ := (hC i).1 hi
  refine ⟨x,⟨hx,?_⟩,?_⟩
  · intro y hy
    obtain ⟨j,hyj⟩ := leastIndex_exists R M linear (onto y (hX y hy))
    rcases hMin j ((hC j).2 ⟨hyj.1,y,hy,hyj⟩) with e|hij
    · exact .inl (single i y x (e ▸ hyj.2.1) hxi.2.1)
    · exact .inr ((hW x y).2 ⟨hX x hx,hX y hy,i,j,hxi,hyj,hij⟩)
  · intro y hy
    rcases hy.2 x hx with e|hyx
    · exact e.symm
    · obtain ⟨_,_,j,k,hyj,hxk,hjk⟩ := (hW y x).1 hyx
      have ek := leastIndex_unique R M hxk hxi
      have hjC := (hC j).2 ⟨hyj.1,y,hy.1,hyj⟩
      rcases hMin j hjC with ej|hij
      · exact (setWF_noSelf R M (membership_setWF R M D) hxi.1 (by simpa only [ej,ek] using hjk)).elim
      · exact (setWF_noSwap R M (membership_setWF R M D) hxi.1 hyj.1 hij (ek ▸ hjk)).elim

#print axioms wellOrder_of_partial_ordinal_cover
end KaragilaYuan.SyntacticForcingModel.InternalZF

