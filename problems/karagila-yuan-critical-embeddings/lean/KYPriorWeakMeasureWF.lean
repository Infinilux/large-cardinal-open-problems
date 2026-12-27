import KYActualBoundedGroundUltrapower
import KYGlobalUltrapowerSentence

set_option Elab.async false
set_option maxHeartbeats 650000

/-! Internal countable completeness, not normality, is sufficient for the
well-founded reduced ordering used to normalize an owned measure. -/
namespace KYGroundModel.PriorWeakMeasureWF
open GroundDischarge GroundHS GroundOrbit
open KaragilaYuan.InternalLos
open UltrapowerSentence GroundRelationRecursion ActualBoundedGroundUltrapower
open PriorGroundUltrapower (GroundWellOrdering)
open GlobalUltrapowerSentence (MeasureOn)
open CriticalSentenceParts (GraphFunction)
open KYFinalRank (ωSet natSet mem_ωSet)
open scoped Classical
universe u
variable {P : Type u} (C : CodedGround P) (M : GroundModelZF C)
local notation "T" => GroundType C


include M in
theorem no_weak_coded_descending_chain (Ω K U D B seq : T)
    (hΩ : Ω.val = ωSet) (hΩK : Ω.val ∈ K.val) (hU : MeasureOn C K U)
    (hseq : GraphFunction seq.val Ω.val D.val) (f : ℕ → T)
    (hf : ∀ n, ZFSet.pair (natSet n) (f n).val ∈ seq.val)
    (hfFun : ∀ n, GraphFunction (f n).val K.val B.val)
    (hlarge : ∀ n, LargeComparison C true K U (f (n+1)) (f n)) : False := by
  obtain ⟨W,hW,hExact⟩ := GroundUltraWF.edgeSequence C (M:=M) Ω K U D seq hΩ hseq f hf hlarge
  obtain ⟨s,hs,hsm⟩ := hU.2.2.2.2.2 Ω hΩK W hW
  have hne := (hU.1.2 s hs).2
  obtain ⟨i,hi⟩ : ∃ i : ZFSet.{u}, i ∈ s.val := by
    by_contra! h
    exact hne ((ZFSet.eq_empty _).2 h)
  let a : T := ⟨i,C.transitive hi s.property⟩
  obtain ⟨hiK,hall⟩ := (hsm a).1 hi
  have point (j : ℕ) : Point C true a (f (j+1)) (f j) := by
    have hj : natSet j ∈ Ω.val := hΩ.symm ▸ (mem_ωSet _).2 ⟨j,rfl⟩
    obtain ⟨v,hv,hpair⟩ := hW.total (natSet j) hj
    let j' : T := ⟨natSet j,C.transitive hj Ω.property⟩
    let v' : T := ⟨v,C.transitive hv U.property⟩
    exact ((hExact j v' hpair a).1 (hall j' hj v' hpair)).2
  have hrows (j : ℕ) : ∃ z : ZFSet.{u}, z ∈ B.val ∧ ZFSet.pair i z ∈ (f j).val :=
    (hfFun j).total i hiK
  choose z hz hzpair using hrows
  have desc (j : ℕ) : z (j+1) ∈ z j := by
    obtain ⟨x,y,hx,hy,hxy⟩ := point j
    have hx' := (hfFun (j+1)).single _ _ _ hx (hzpair (j+1))
    have hy' := (hfFun j).single _ _ _ hy (hzpair j)
    exact hx' ▸ hy' ▸ hxy
  exact (wellFounded_iff_isEmpty_descending_chain.mp ZFSet.mem_wf).false ⟨z,desc⟩


include M in
theorem weak_bounded_internal_wf (AC : GroundWellOrdering C)
    (Ω K U B D R : T) (hΩ : Ω.val = ωSet) (hΩK : Ω.val ∈ K.val) (hU : MeasureOn C K U)
    (hPool : ∀ f : T, f.val ∈ D.val → GraphFunction f.val K.val B.val)
    (hR : ∀ f g : T, Edge C R f g → LargeComparison C true K U f g) :
    InternalWF C D R := by
  rintro A hA ⟨a,ha⟩
  by_contra! hBad
  have hnext (x : T) (hx : x.val ∈ A.val) : ∃ y : T, y.val ∈ A.val ∧ Edge C R y x :=
    hBad x hx
  obtain ⟨S,hS,hSR⟩ := choose_predecessor C M AC A R hnext
  let Q := {x : T // x.val ∈ A.val}
  have nxt (x : Q) : ∃ y : Q, ZFSet.pair x.val.val y.val.val ∈ S.val := by
    obtain ⟨y,hy,hp⟩ := hS.total x.val.val x.property
    exact ⟨⟨⟨y,C.transitive hy A.property⟩,hy⟩,hp⟩
  let f (n : ℕ) : Q := Nat.rec ⟨a,ha⟩ (fun _ x => Classical.choose (nxt x)) n
  have step (n : ℕ) : ZFSet.pair (f n).val.val (f (n+1)).val.val ∈ S.val :=
    Classical.choose_spec (nxt (f n))
  obtain ⟨seq,hseq,hf⟩ := GroundOmegaIteration.omega_iteration_graph (M:=M) Ω hΩ
    (fun n => (f n).val) (fun n => (f n).property) step hS.single
  exact no_weak_coded_descending_chain C (M:=M) Ω K U A B seq hΩ hΩK hU hseq
    (fun n => (f n).val) hf (fun n => hPool _ (hA (f n).property))
    (fun n => hR _ _ (hSR _ _ (step n)))

include M in
theorem weak_function_pool_wellfounded (AC : GroundWellOrdering C)
    (Ω K U : T) (hΩ : Ω.val = ωSet) (hΩK : Ω.val ∈ K.val) (hU : MeasureOn C K U) :
    ∃ D R : T,
      (∀ f : T, f.val∈D.val ↔ GraphFunction f.val K.val K.val) ∧
      (∀ f g : T, Edge C R f g ↔ f.val∈D.val ∧ g.val∈D.val ∧ LargeComparison C true K U f g) ∧
      InternalWF C D R := by
  obtain ⟨D,hD⟩ := pool C M K K
  obtain ⟨R,hR⟩ := relation C M K U D
  exact ⟨D,R,hD,hR,weak_bounded_internal_wf C M AC Ω K U K D R hΩ hΩK hU
    (fun f => (hD f).1) (fun f g h => ((hR f g).1 h).2.2)⟩

#print axioms weak_function_pool_wellfounded
end KYGroundModel.PriorWeakMeasureWF
