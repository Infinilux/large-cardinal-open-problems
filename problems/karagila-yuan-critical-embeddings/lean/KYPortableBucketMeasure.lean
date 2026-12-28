import KYSyntacticOwnedInjection
import KYPortableMeasureSyntax
import KYSyntacticLeastOwnedOrdinal
import KYUltrapowerChoiceSentence

/-! The semantic uniform-support bucket argument in an arbitrary ZF
model. The sequence of buckets is a real model-owned graph indexed by
its *internal* ω; no assumption about externally standard naturals. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF.PortableBucket
open InternalLos KYGroundModel GroundHS GroundDischarge ZFSyntax
open CriticalSentenceParts (arrowAt subsetAt)
open UltrapowerSentence (traceAt boundedAll boundedEx)
open UltrapowerChoiceSentence (choiceAt relationTotalAt partialChoiceAt)
open KYGroundModel.PortableMeasure
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1100000
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

def hits (L X i : A) : Prop := ∃ y, R y X ∧ edge R M L i y

def hitsAt {n} (L X i : Fin n) : Formula n :=
  .ex ((Formula.mem 0 X.succ).and (pairMemAt L.succ i.succ 0))

theorem realize_hitsAt {n} (L X i : Fin n) (ρ : Fin n → A) :
    realize R (hitsAt L X i) ρ ↔ hits R M (ρ L) (ρ X) (ρ i) := by
  simp only [hitsAt,hits,realize,realize_pairMemAt_any R M,edge]
  rfl

def seqHitsAt {n} (L B j i : Fin n) : Formula n :=
  .ex ((pairMemAt B.succ j.succ 0).and (hitsAt L.succ 0 i.succ))

def seqHits (L B j i : A) : Prop :=
  ∃ X, edge R M B j X ∧ hits R M L X i

theorem realize_seqHitsAt {n} (L B j i : Fin n) (ρ : Fin n → A) :
    realize R (seqHitsAt L B j i) ρ ↔ seqHits R M (ρ L) (ρ B) (ρ j) (ρ i) := by
  simp only [seqHitsAt,seqHits,realize,realize_pairMemAt_any R M,realize_hitsAt R M,edge]
  rfl

def missTraceAt {n} (K L B j s : Fin n) : Formula n :=
  traceAt K s (.not (seqHitsAt L.succ B.succ j.succ 0))

theorem realize_missTraceAt {n} (K L B j s : Fin n) (ρ : Fin n → A) :
    realize R (missTraceAt K L B j s) ρ ↔
    IsTrace R (ρ K) (ρ s) (fun i => ¬ seqHits R M (ρ L) (ρ B) (ρ j) i) := by
  simp only [missTraceAt,realize_trace R,realize,realize_seqHitsAt R M]
  rfl

theorem exists_large_bucket {K U ω L B : A} (measure : CompleteMeasure R M K U)
    (hω : R ω K) (cover : ∀ i, R i K → ∃ j, R j ω ∧ seqHits R M L B j i) :
    ∃ (j s : A), R j ω ∧ R s U ∧ IsTrace R K s (seqHits R M L B j) := by
  by_contra h
  let P := fun j s => IsTrace R K s (fun i => ¬ seqHits R M L B j i)
  have hdef : Def R (fun p => ∃ j s, p = pair R M j s ∧ P j s) := by
    refine ⟨3,.ex (.ex ((pairAt 2 1 0).and (missTraceAt 3 4 5 1 0))),![K,L,B],?_⟩
    intro p
    simp only [P,realize,realize_pairAt_any R M,realize_missTraceAt R M]
    rfl
  obtain ⟨F,hF,hEnt⟩ := owned_graph_trace R M ω U P hdef
  have hGraph : Graph R M F ω U := by
    refine ⟨?_,hEnt,?_⟩
    · intro j hj
      let code : Def R (seqHits R M L B j) :=
        ⟨3,seqHitsAt 1 2 3 0,![L,B,j],fun i => realize_seqHitsAt R M _ _ _ _ _⟩
      let t := sep R M K code
      have ht : IsTrace R K t (seqHits R M L B j) := mem_sep R M K code
      have subT : sub R t K := fun i hi => ((ht i).1 hi).1
      rcases measure.ultra t subT with hT|⟨s,hs,hs'⟩
      · exact (h ⟨j,t,hj,hT,ht⟩).elim
      · exact ⟨s,hs,(hF j s).2 ⟨hj,hs,fun i => (hs' i).trans ⟨fun ⟨hi,hn⟩ => ⟨hi,fun hh => hn ((ht i).2 ⟨hi,hh⟩)⟩, fun ⟨hi,hn⟩ => ⟨hi,fun hh => hn ((ht i).1 hh).2⟩⟩⟩⟩
    · intro j s t hs ht
      have hs' := ((hF j s).1 hs).2.2
      have ht' := ((hF j t).1 ht).2.2
      exact ext R M s t (fun i => (hs' i).trans (ht' i).symm)
  obtain ⟨s,hs,hs'⟩ := measure.complete ω hω F hGraph
  obtain ⟨i,hi⟩ := (measure.proper.2 s hs).2
  obtain ⟨hiK,hiF⟩ := (hs' i).1 hi
  obtain ⟨j,hj,hjHit⟩ := cover i hiK
  obtain ⟨c,_,hc⟩ := hGraph.total j hj
  exact (((hF j c).1 hc).2.2 i).1 (hiF j hj c hc) |>.2 hjHit

#print axioms exists_large_bucket
end KaragilaYuan.SyntacticForcingModel.InternalZF.PortableBucket
