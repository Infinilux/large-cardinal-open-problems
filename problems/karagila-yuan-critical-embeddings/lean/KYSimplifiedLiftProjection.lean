import KYPortableTailAction
import KYSyntacticSuccessorSmallness

/-! General internal product coordinates for the partial interpretation
in Theorem 2.3.  The factor code is owned by the source model.  No union
representation of conditions, Easton support, or ultrapower is used. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTail
open InternalLos InternalZF KYGroundModel ZFSyntax GroundHS GroundDischarge
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1000000
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)
local notation "E" => ordEdge R M

def SplitProjection (Q P H F L : A) : Prop :=
  ∀ q p, E L q p ↔ R q Q ∧ R p P ∧ ∃ t, R t H ∧ E F (pair R M p t) q

def splitTailAt {n} (H F q p : Fin n) : Formula n :=
  .ex (.ex ((Formula.mem 1 H.succ.succ).and
    ((pairAt 0 p.succ.succ 1).and (pairMemAt F.succ.succ 0 q.succ.succ))))

theorem realize_splitTailAt {n} (H F q p : Fin n) (ρ : Fin n → A) :
    realize R (splitTailAt H F q p) ρ ↔
      ∃ t, R t (ρ H) ∧ E (ρ F) (pair R M (ρ p) t) (ρ q) := by
  simp only [splitTailAt,realize,realize_pairAt_any R M,realize_pairMemAt_any R M,ordEdge]
  exact ⟨fun ⟨t,z,ht,he,h⟩ => ⟨t,ht,he ▸ h⟩,
    fun ⟨t,ht,h⟩ => ⟨t,_,ht,rfl,h⟩⟩

theorem exists_split_projection (Q P H F : A) :
    ∃ L, SplitProjection R M Q P H F L ∧ TypedProjection R M Q P L := by
  let T (q p : A) := ∃ t, R t H ∧ E F (pair R M p t) q
  let φ : Def R (fun w => ∃ q p, w=pair R M q p ∧ T q p) :=
    ⟨2,.ex (.ex ((pairAt 2 1 0).and (splitTailAt 3 4 1 0))),![H,F],fun w => by
      simp only [realize,realize_pairAt_any R M,realize_splitTailAt R M,T]
      rfl⟩
  obtain ⟨L,hL,_⟩ := owned_graph_trace R M Q P T φ
  exact ⟨L,hL,fun q p _ h => ((hL q p).1 h).2.1⟩

/-- This is the condition action read from the product action:
the first coordinate moves as by g, and j(g) fixes the tail coordinate. -/
def SplitDiagonal (Q F targetAct sourceAct h g : A) : Prop :=
  ∀ q q' p t p' t', R q Q → R q' Q →
    E F (pair R M p t) q → E F (pair R M p' t') q' →
    PortableMove.CondMove R M targetAct h q q' →
      PortableMove.CondMove R M sourceAct g p p' ∧ t=t'

theorem split_diagonal_projection {Q P T H F L targetAct sourceAct h g : A}
    (factor : CodedBijection R M (product R M P T) Q F)
    (proj : SplitProjection R M Q P H F L)
    (diag : SplitDiagonal R M Q F targetAct sourceAct h g) :
    DiagonalProjection R M Q P L targetAct sourceAct h g := by
  intro q q' hq hq' hm
  obtain ⟨v,hv,hev⟩ := factor.onto q hq
  obtain ⟨p,t,hp,_,rfl⟩ := (mem_product R M P T v).1 hv
  obtain ⟨v',hv',hev'⟩ := factor.onto q' hq'
  obtain ⟨p',t',hp',_,rfl⟩ := (mem_product R M P T v').1 hv'
  obtain ⟨hMove,eT⟩ := diag q q' p t p' t' hq hq' hev hev' hm
  refine ⟨?_,?_⟩
  · intro x hx
    obtain ⟨_,_,s,hs,he⟩ := (proj q x).1 hx
    obtain ⟨ex,es⟩ := pair_inj R M (factor.one _ _ _ he hev)
    exact ⟨p',(proj q' p').2 ⟨hq',hp',t',eT ▸ (es ▸ hs),hev'⟩,ex.symm ▸ hMove⟩
  · intro x hx
    obtain ⟨_,_,s,hs,he⟩ := (proj q' x).1 hx
    obtain ⟨ex,es⟩ := pair_inj R M (factor.one _ _ _ he hev')
    exact ⟨p,(proj q p).2 ⟨hq,hp,t,eT.symm ▸ (es ▸ hs),hev⟩,ex.symm ▸ hMove⟩

/-- The label of every target subgroup has an actual source label
(Lemma 2.3(3)); only the forward membership implication is needed. -/
def PullbackSupports (GT IT CT GS IS CS : A) (image : A → A) : Prop :=
  ∀ i, R i IT → ∃ k, R k IS ∧ ∀ g, R g GS → R (pair R M k g) CS →
    R (image g) GT ∧ R (pair R M i (image g)) CT

theorem supportProjection_of_pullback {Q P T H F L GT IT CT ActT GS IS CS ActS : A}
    (image : A → A)
    (factor : CodedBijection R M (product R M P T) Q F)
    (proj : SplitProjection R M Q P H F L)
    (diag : ∀ g, R g GS → SplitDiagonal R M Q F ActT ActS (image g) g)
    (pullback : PullbackSupports R M GT IT CT GS IS CS image) :
    SupportProjection R M Q P L GT IT CT ActT GS IS CS ActS := by
  intro i hi
  obtain ⟨k,hk,h⟩ := pullback i hi
  refine ⟨k,hk,fun g hg hkg => ?_⟩
  obtain ⟨hg',hi'⟩ := h g hg hkg
  exact ⟨image g,hg',hi',split_diagonal_projection R M factor proj (diag g hg)⟩

theorem split_slice_hereditary {Q P T H F L GT IT CT ActT GS IS CS ActS z a s : A}
    (image : A → A)
    (factor : CodedBijection R M (product R M P T) Q F)
    (proj : SplitProjection R M Q P H F L)
    (diag : ∀ g, R g GS → SplitDiagonal R M Q F ActT ActS (image g) g)
    (pullback : PullbackSupports R M GT IT CT GS IS CS image)
    (ha : ClosedHS R M a Q GT IT CT ActT z) (hs : Slice R M Q L a s) :
    ClosedHS R M s P GS IS CS ActS z :=
  slice_closedHS R M Q P L GT IT CT ActT GS IS CS ActS z a
    (fun q p _ h => ((proj q p).1 h).2.1)
    (supportProjection_of_pullback R M image factor proj diag pullback) ha s hs

#print axioms exists_split_projection
#print axioms split_diagonal_projection
#print axioms split_slice_hereditary
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTail
