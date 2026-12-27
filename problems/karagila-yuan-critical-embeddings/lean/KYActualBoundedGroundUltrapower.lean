import KYPriorGroundUltrapower
import KYGroundRelationRecursion
import KYGroundOmegaIteration
import KYGroundUltraWF

set_option maxHeartbeats 500000
set_option Elab.async false

namespace KYGroundModel.ActualBoundedGroundUltrapower
open KYForcingNames GroundDischarge GroundHS GroundOrbit
open KaragilaYuan.InternalLos
open KYGroundModel.UltrapowerSentence
open KYGroundModel.GroundRelationRecursion
open KYGroundModel.PriorGroundUltrapower (GroundWellOrdering choiceGraph Index)
open KYGroundModel.WBaseClosure (modelSep)
open KYGroundModel.CriticalSentenceParts (GraphFunction arrowAt realize_arrowAt)
open KYFinalRank (ωSet natSet)
open scoped Classical

universe u
variable {P : Type u} (C : CodedGround P) (M : GroundModelZF C)
local notation "T" => GroundType C

include M in
/-- The pool is the actual internal power set cut by the exact graph formula,
not the external set of all functions. -/
theorem pool (K B : T) : ∃ D : T, ∀ f : T,
    f.val ∈ D.val ↔ GraphFunction f.val K.val B.val := by
  have hp := prod_ground C M K.property B.property
  obtain ⟨E,hEg,hE⟩ := internal_power_ground C M hp
  let pow : T := ⟨E,hEg⟩
  obtain ⟨D,hD⟩ := modelSep (n:=2) C M (arrowAt 0 1 2) ![K,B] pow
  refine ⟨D,fun f => ?_⟩
  have exact := (hD f).trans ((hE f.val).and (realize_arrowAt C M 0 1 2 (extend f ![K,B])))
  refine exact.trans ⟨And.right,fun h => ⟨⟨f.property,?_⟩,h⟩⟩
  intro p hp
  obtain ⟨k,hk,b,hb,rfl⟩ := h.entries p hp
  exact ZFSet.pair_mem_prod.2 ⟨hk,hb⟩

def edgeF : Formula 3 :=
  .ex (.ex ((pairAt 2 1 0).and (largeAt true 3 4 1 0)))

include M in
theorem realize_edgeF (p K U f g : T) (hp : p.val = ZFSet.pair f.val g.val) :
    realize GroundMem edgeF (extend p ![K,U]) ↔ LargeComparison C true K U f g := by
  simp only [edgeF,realize,ground_realize_pairAt C M,realize_largeAt C M]
  change (∃ f' g' : T, p.val = ZFSet.pair f'.val g'.val ∧
    LargeComparison C true K U f' g') ↔ _
  constructor
  · rintro ⟨f',g',he,h⟩
    obtain ⟨hf,hg⟩ := ZFSet.pair_inj.1 (he.symm.trans hp)
    rwa [show f'=f from Subtype.ext hf,show g'=g from Subtype.ext hg] at h
  · exact fun h => ⟨f,g,hp,h⟩

include M in
/-- The literal reduced-membership relation on the actual code pool. -/
theorem relation (K U D : T) : ∃ R : T, ∀ f g : T,
    Edge C R f g ↔ f.val ∈ D.val ∧ g.val ∈ D.val ∧ LargeComparison C true K U f g := by
  let bound : T := ⟨ZFSet.prod D.val D.val,prod_ground C M D.property D.property⟩
  obtain ⟨R,hR⟩ := modelSep (n:=2) C M edgeF ![K,U] bound
  refine ⟨R,fun f g => ?_⟩
  constructor
  · intro h
    let p : T := ⟨_,C.transitive h R.property⟩
    obtain ⟨hbound,hφ⟩ := (hR p).1 h
    have hp : ZFSet.pair f.val g.val ∈ ZFSet.prod D.val D.val := hbound
    exact ⟨(ZFSet.pair_mem_prod.1 hp).1,(ZFSet.pair_mem_prod.1 hp).2,
      (realize_edgeF C (M:=M) p K U f g rfl).1 hφ⟩
  · rintro ⟨hf,hg,h⟩
    have hb : ZFSet.pair f.val g.val ∈ bound.val := ZFSet.pair_mem_prod.2 ⟨hf,hg⟩
    let p : T := ⟨_,C.transitive hb bound.property⟩
    exact (hR p).2 ⟨hb,(realize_edgeF C (M:=M) p K U f g rfl).2 h⟩

def transposedEdgeF : Formula 2 :=
  .ex (.ex ((pairAt 2 1 0).and (pairMemAt 3 0 1)))

include M in
theorem realize_transposedEdgeF (p R x y : T) (hp : p.val = ZFSet.pair x.val y.val) :
    realize GroundMem transposedEdgeF (extend p (fun _ => R)) ↔ Edge C R y x := by
  simp only [transposedEdgeF,realize,ground_realize_pairAt C M,realize_pairMemAt C M,Edge]
  change (∃ x' y' : T, p.val = ZFSet.pair x'.val y'.val ∧
    ZFSet.pair y'.val x'.val ∈ R.val) ↔ _
  constructor
  · rintro ⟨x',y',he,h⟩
    obtain ⟨hx,hy⟩ := ZFSet.pair_inj.1 (he.symm.trans hp)
    rwa [show x'=x from Subtype.ext hx,show y'=y from Subtype.ext hy] at h
  · exact fun h => ⟨x,y,hp,h⟩

include M in
theorem choose_predecessor (AC : GroundWellOrdering C) (A R : T)
    (hne : ∀ x : T, x.val ∈ A.val → ∃ y : T, y.val ∈ A.val ∧ Edge C R y x) :
    ∃ S : T, GraphFunction S.val A.val A.val ∧ ∀ x y : T,
      ZFSet.pair x.val y.val ∈ S.val → Edge C R y x := by
  let bound : T := ⟨ZFSet.prod A.val A.val,prod_ground C M A.property A.property⟩
  obtain ⟨L,hL⟩ := modelSep (n:=1) C M transposedEdgeF (fun _ => R) bound
  have hcut (x y : T) :
      ZFSet.pair x.val y.val ∈ L.val ↔
        x.val ∈ A.val ∧ y.val ∈ A.val ∧ Edge C R y x := by
    constructor
    · intro h
      let p : T := ⟨_,C.transitive h L.property⟩
      obtain ⟨hb,hφ⟩ := (hL p).1 h
      have hp : ZFSet.pair x.val y.val ∈ ZFSet.prod A.val A.val := hb
      exact ⟨(ZFSet.pair_mem_prod.1 hp).1,(ZFSet.pair_mem_prod.1 hp).2,
        (realize_transposedEdgeF C (M:=M) p R x y rfl).1 hφ⟩
    · rintro ⟨hx,hy,he⟩
      have hp : ZFSet.pair x.val y.val ∈ bound.val := ZFSet.pair_mem_prod.2 ⟨hx,hy⟩
      let p : T := ⟨_,C.transitive hp bound.property⟩
      exact (hL p).2 ⟨hp,(realize_transposedEdgeF C (M:=M) p R x y rfl).2 he⟩
  let atIndex (i : Index C A) : T := ⟨i.val,C.transitive i.property A.property⟩
  obtain ⟨J,hJ,hJL⟩ := choiceGraph (M:=M) AC L (K:=A) (fun i => by
    obtain ⟨y,hy,he⟩ := hne (atIndex i) i.property
    exact ⟨y,(hcut (atIndex i) y).2 ⟨i.property,hy,he⟩⟩)
  obtain ⟨S,hS⟩ := modelSep (n:=1) C M (.mem 0 1) (fun _ => J) bound
  have hS' (p : T) : p.val ∈ S.val ↔ p.val ∈ bound.val ∧ p.val ∈ J.val := hS p
  refine ⟨S,⟨?_,?_,?_⟩,?_⟩
  · intro x hx
    let i : Index C A := ⟨x,hx⟩
    obtain ⟨y,hy,_⟩ := hJ i
    have hLy := (hcut (atIndex i) y).1 (hJL i y hy)
    have hp : ZFSet.pair x y.val ∈ bound.val := ZFSet.pair_mem_prod.2 ⟨hx,hLy.2.1⟩
    let p : T := ⟨_,C.transitive hp bound.property⟩
    exact ⟨y.val,hLy.2.1,(hS' p).2 ⟨hp,hy⟩⟩
  · intro p hp
    exact ZFSet.mem_prod.1 ((hS' ⟨p,C.transitive hp S.property⟩).1 hp).1
  · intro x y z hy hz
    have hhy := (hS' ⟨_,C.transitive hy S.property⟩).1 hy
    have hhz := (hS' ⟨_,C.transitive hz S.property⟩).1 hz
    obtain ⟨hx,hY⟩ := ZFSet.pair_mem_prod.1 hhy.1
    obtain ⟨_,hZ⟩ := ZFSet.pair_mem_prod.1 hhz.1
    let i : Index C A := ⟨x,hx⟩
    let y' : T := ⟨y,C.transitive hY A.property⟩
    let z' : T := ⟨z,C.transitive hZ A.property⟩
    obtain ⟨_,_,hu⟩ := hJ i
    exact congrArg Subtype.val ((hu y' hhy.2).trans (hu z' hhz.2).symm)
  · intro x y h
    have hh := (hS' ⟨_,C.transitive h S.property⟩).1 h
    let i : Index C A := ⟨x.val,(ZFSet.pair_mem_prod.1 hh.1).1⟩
    exact ((hcut x y).1 (hJL i y hh.2)).2.2

include M in
/-- Internal choice and the actual ground omega recursion turn any allegedly
minimal-element-free ground subset into a coded descending chain. -/
theorem bounded_internal_wf (AC : GroundWellOrdering C)
    (Ω K U B D R : T) (hΩ : Ω.val = ωSet) (hΩK : Ω.val ∈ K.val) (hU : NormalOn C K U)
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
  exact GroundUltraWF.no_coded_descending_chain C (M:=M) Ω K U A B seq hΩ hΩK hU hseq
    (fun n => (f n).val) hf (fun n => hPool _ (hA (f n).property))
    (fun n => hR _ _ (hSR _ _ (step n)))

include M in
/-- Actual bounded ground reduced membership is both internally ranked and
externally well founded. The measure and cutoff are exactly the input
objects, and countable completeness has only its ground-internal meaning. -/
theorem actual_bounded_rank (AC : GroundWellOrdering C) (Ω K U B : T)
    (hΩ : Ω.val = ωSet) (hΩK : Ω.val ∈ K.val) (hU : NormalOn C K U) :
    ∃ D R F : T,
      (∀ f : T, f.val ∈ D.val ↔ GraphFunction f.val K.val B.val) ∧
      (∀ f g : T, Edge C R f g ↔ f.val ∈ D.val ∧ g.val ∈ D.val ∧
        LargeComparison C true K U f g) ∧
      RankTable C R D F ∧
      WellFounded (fun (a b : {d : T // d.val ∈ D.val}) => Edge C R a.val b.val) := by
  obtain ⟨D,hD⟩ := pool C M K B
  obtain ⟨R,hR⟩ := relation C M K U D
  have hWF := bounded_internal_wf C M AC Ω K U B D R hΩ hΩK hU
    (fun f => (hD f).1) (fun f g h => ((hR f g).1 h).2.2)
  obtain ⟨F,hF⟩ := ground_rank_exists C (M:=M) hWF
  exact ⟨D,R,F,hD,hR,hF,external_wf_of_internal C (M:=M) hWF⟩

#print axioms actual_bounded_rank
end KYGroundModel.ActualBoundedGroundUltrapower
