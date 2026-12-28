import YesMetaZFC.SetTheory.Card.FiniteImage
import YesMetaZFC.SetTheory.Card.FiniteFiber
import YesMetaZFC.SetTheory.Card.OrdinalImage
import YesMetaZFC.Model.SetTheory.ProjectCompleteness

namespace CCC3Native
open YesMetaZFC.SetTheory Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
include Z

set_predicate Preorder_d / preord_m (P R) in M using Z,I :=
  ⟪(∀ p∈P, Formula.satisfies_orderedPairMem_iff(p,p,R)) ∧
    (∀ p q, Formula.satisfies_orderedPairMem_iff(p,q,R) → p∈P ∧ q∈P) ∧
    (∀ p q r, Formula.satisfies_orderedPairMem_iff(p,q,R) →
      Formula.satisfies_orderedPairMem_iff(q,r,R) → Formula.satisfies_orderedPairMem_iff(p,r,R))⟫
set_predicate Max_d / max_m (P R t) in M using Z,I :=
  ⟪t∈P ∧ ∀ p∈P, Formula.satisfies_orderedPairMem_iff(p,t,R)⟫
set_predicate Compatible_d / compatible_m (P R p q) in M using Z,I :=
  ⟪∃ r∈P, Formula.satisfies_orderedPairMem_iff(r,p,R) ∧
    Formula.satisfies_orderedPairMem_iff(r,q,R)⟫
set_predicate Predense_d / predense_m (P R D) in M using Z,I :=
  ⟪D⊆P ∧ ∀ p∈P, ∃ q∈D, Compatible_d(P,R,p,q)⟫
set_predicate CCC3_d / ccc3_m (ω P R) in M using Z,I :=
  ⟪∀ D, Predense_d(P,R,D) → ∃ E, E⊆D ∧
    Formula.satisfies_cardinalLessOrEqual_iff(E,ω) ∧ Predense_d(P,R,E)⟫
set_predicate AComega_d / acomega_m (ω) in M using Z,I :=
  ⟪∀ X T, (∀ n∈ω, ∃ a∈X, Formula.satisfies_orderedPairMem_iff(n,a,T)) →
    ∃ f, Formula.satisfies_isFunctionFromTo_iff(f,ω,X) ∧ ∀ n a,
      Formula.satisfies_orderedPairMem_iff(n,a,f) → Formula.satisfies_orderedPairMem_iff(n,a,T)⟫

theorem countable_ccc3 {ω P R : M.Domain} (h : M.CardinalLessOrEqual I P ω) :
    CCC3_d Z ω P R := by
  intro D hd
  obtain ⟨e,he⟩ := ZF.exists_inclusionInjection Z I hd.1
  obtain ⟨f,hf⟩ := h
  exact ⟨D,fun _ h => h,ZF.exists_compositionInjection Z I he hf,hd⟩

theorem directed_ccc3 {ω P R : M.Domain} (hw : M.IsOmega ω)
    (hn : ∃ p,M.mem p P)
    (dir : ∀ p,M.mem p P → ∀ q,M.mem q P → Compatible_d Z P R p q) : CCC3_d Z ω P R := by
  intro D hd
  obtain ⟨p,hp⟩ := hn
  obtain ⟨q,hq,_⟩ := hd.2 p hp
  obtain ⟨E,hE⟩ := KP.exists_singleton K q
  obtain ⟨e,he⟩ := KP.exists_empty K
  have fin : Finite_d I ω E := ZF.finite_insert_l I Z hw (ZF.finite_empty_l I Z hw he)
    (fun x => (hE x).trans ⟨fun h => .inr h,
      fun h => h.elim (fun h => (he x h).elim) id⟩)
  have sub : M.MemberSubset E D := by
    intro x hx
    exact ((hE x).mp hx) ▸ hq
  have qE : M.mem q E := (hE q).mpr rfl
  exact ⟨E,sub,ZF.finite_countable_l I Z hw fin,
    fun x hx => hd.1 x (sub x hx),fun p hp => ⟨q,qE,dir p hp q (hd.1 q hq)⟩⟩

/-- Finite subsets of an arbitrary object-model set, with reverse inclusion. -/
theorem finite_poset {ω X : M.Domain} (hw : M.IsOmega ω) :
    ∃ Q S e, (∀ U,M.mem U Q ↔ M.MemberSubset U X ∧ Finite_d I ω U) ∧
      (∀ U V,M.PairMember I U V S ↔ M.mem U Q ∧ M.mem V Q ∧ M.MemberSubset V U) ∧
      (∀ x, ¬ M.mem x e) ∧ Preorder_d Z Q S ∧ Max_d Z Q S e ∧
      CCC3_d Z ω Q S := by
  obtainₛ Q,hQ := ⟪U∈𝒫(X) | Finite_d(ω,U)⟫ using I
  obtainₛ S,_rel,hS := ⟪U,V∈Q | V⊆U⟫ using I
  obtain ⟨e,he⟩ := KP.exists_empty K
  have eQ := (hQ e).mpr ⟨fun x hx => (he x hx).elim,ZF.finite_empty_l I Z hw he⟩
  refine ⟨Q,S,e,hQ,hS,he,⟨?_,?_,?_⟩,⟨eQ,?_⟩,?_⟩
  · exact fun p hp => (hS p p).mpr ⟨hp,hp,fun _ h => h⟩
  · exact fun p q h => ⟨((hS p q).mp h).1,((hS p q).mp h).2.1⟩
  · intro p q r h h'
    exact (hS p r).mpr ⟨((hS p q).mp h).1,((hS q r).mp h').2.1,
      fun a ha => ((hS p q).mp h).2.2 a (((hS q r).mp h').2.2 a ha)⟩
  · exact fun p hp => (hS p e).mpr ⟨hp,eQ,fun a ha => (he a ha).elim⟩
  · apply directed_ccc3 Z hw ⟨e,eQ⟩
    intro U hU V hV
    obtainₛ W,hW := ⟪U ∪ V⟫
    have WQ := (hQ W).mpr ⟨fun x hx => ((hW x).mp hx).elim (((hQ U).mp hU).1 x) (((hQ V).mp hV).1 x),
      ZF.finite_union_l I Z hw ((hQ U).mp hU).2 ((hQ V).mp hV).2 hW⟩
    exact ⟨W,WQ,(hS W U).mpr ⟨WQ,hU,fun a ha => (hW a).mpr (.inl ha)⟩,
      (hS W V).mpr ⟨WQ,hV,fun a ha => (hW a).mpr (.inr ha)⟩⟩

/-- The countable discrete atomic forcing with one top, denoted by ω itself. -/
theorem atomic_poset {ω : M.Domain} (hw : M.IsOmega ω) :
    ∃ P R, (∀ p,M.mem p P ↔ M.mem p ω ∨ p=ω) ∧
      (∀ p q,M.PairMember I p q R ↔ M.mem p P ∧ M.mem q P ∧ (p=q ∨ q=ω)) ∧
      Preorder_d Z P R ∧ Max_d Z P R ω ∧ CCC3_d Z ω P R := by
  obtainₛ P,hP := ⟪ω ∪ {ω}⟫
  obtainₛ R,_rel,hR := ⟪p,q∈P | p=q ∨ q=ω⟫ using I
  have top := (hP ω).mpr (.inr rfl)
  refine ⟨P,R,hP,hR,⟨?_,?_,?_⟩,⟨top,?_⟩,?_⟩
  · exact fun p hp => (hR p p).mpr ⟨hp,hp,.inl rfl⟩
  · exact fun p q h => ⟨((hR p q).mp h).1,((hR p q).mp h).2.1⟩
  · intro p q r hp hq
    obtain ⟨hpP,hqP,hpq⟩ := (hR p q).mp hp
    obtain ⟨_,hrP,hqr⟩ := (hR q r).mp hq
    exact (hR p r).mpr ⟨hpP,hrP,hqr.elim (fun e => e ▸ hpq) Or.inr⟩
  · exact fun p hp => (hR p ω).mpr ⟨hp,top,.inr rfl⟩
  · apply countable_ccc3 Z
    exact ZF.countable_insert_l I Z hw (ZF.exists_inclusionInjection Z I (fun _ h => h)) hP

/-- An internal uniformly countable family of finite sets can be selected
using the least ordinal codes when available; this is the ordinary relation
form of countable choice, not host-level choice. -/
theorem choice_from_countable_cover {ω X T D F : M.Domain}
    (hw : M.IsOmega ω) (hF : M.CardinalLessOrEqual I D ω)
    (has : ∀ n,M.mem n ω → ∃ d,M.mem d D ∧ ∃ a,M.mem a X ∧
      M.PairMember I n a T ∧ M.PairMember I d a F)
    (funF : ∀ d a b,M.PairMember I d a F → M.PairMember I d b F → a=b)
    (Avail : M.Domain) -- optional relation coding which chosen domains are available for each row
    (hAvail : ∀ n d,M.PairMember I n d Avail ↔ M.mem n ω ∧ M.mem d D ∧
      ∃ a,M.mem a X ∧ M.PairMember I n a T ∧ M.PairMember I d a F) :
    ∃ f,M.IsSetFunctionFromTo I f ω X ∧ ∀ n a,M.PairMember I n a f → M.PairMember I n a T := by
  obtain ⟨g,hg⟩ := hF
  obtainₛ f,hf,read := ⟪n∈ω ↦ a∈X | ∃ d i,
    Formula.satisfies_orderedPairMem_iff(n,d,Avail) ∧
    Formula.satisfies_orderedPairMem_iff(d,i,g) ∧
    (∀ j∈i, ¬ ∃ e,Formula.satisfies_orderedPairMem_iff(n,e,Avail) ∧
      Formula.satisfies_orderedPairMem_iff(e,j,g)) ∧
    Formula.satisfies_orderedPairMem_iff(d,a,F) ∧ Formula.satisfies_orderedPairMem_iff(n,a,T)⟫ using I
  case total =>
    intro n hn
    obtainₛ C,hC := ⟪i∈ω | ∃ d,Formula.satisfies_orderedPairMem_iff(n,d,Avail) ∧
      Formula.satisfies_orderedPairMem_iff(d,i,g)⟫ using I
    obtain ⟨d,hd,a,ha,hta,hda⟩ := has n hn
    obtain ⟨i,hi,hdi⟩ := hg.1.2.2 d hd
    have iC := (hC i).mpr ⟨hi,d,(hAvail n d).mpr ⟨hn,hd,a,ha,hta,hda⟩,hdi⟩
    obtain ⟨j,hj,hmin⟩ := (hw.isOrdinal K).least_eq_l Z.1 (fun k hk => ((hC k).mp hk).1) ⟨i,iC⟩
    obtain ⟨hjw,d,hr,hdj⟩ := (hC j).mp hj
    obtain ⟨_,_,a,_ha,hta,hda⟩ := (hAvail n d).mp hr
    refine ⟨a,d,j,hr,hdj,?_,hda,hta⟩
    intro k hk h
    obtain ⟨d,hr,hd⟩ := h
    have hkw := (hw.isOrdinal K).transitive j hjw k hk
    rcases hmin k ((hC k).mpr ⟨hkw,d,hr,hd⟩) with e|h
    · exact KP.mem_irrefl_d K j (e ▸ hk)
    · exact KP.mem_irrefl_d K k ((hw.members_areOrdinals K k hkw).transitive j h k hk)
  case unique =>
    intro n hn a b ha hb
    obtain ⟨d,i,hnd,hdi,hmin,hda,_⟩ := ha
    obtain ⟨e,j,hne,hej,hmin',heb,_⟩ := hb
    have eq : i=j := by
      rcases (hw.isOrdinal K).compare_eq_l Z.1 (hg.1.output_mem_of_pairMember hdi) (hg.1.output_mem_of_pairMember hej) with e|h|h
      · exact e
      · exact (hmin' i h ⟨d,hnd,hdi⟩).elim
      · exact (hmin j h ⟨e,hne,hej⟩).elim
    subst j
    have de := hg.2 d e i hdi hej
    exact funF d a b hda (de ▸ heb)
  case bound =>
    intro n a _hn h
    obtain ⟨d,_i,hr,_,_,hda,_⟩ := h
    obtain ⟨_,_,b,hb,_,hdb⟩ := (hAvail n d).mp hr
    exact (funF d a b hda hdb) ▸ hb
  exact ⟨f,hf,fun n a h => (show M.PairMember I n a T from by
    obtain ⟨_,_,_,_,_,_,_,ht⟩ := (read n a).mp h; exact ht)⟩

end CCC3Native
