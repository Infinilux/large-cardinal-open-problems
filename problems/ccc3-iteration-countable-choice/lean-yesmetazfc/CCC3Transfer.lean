import CCC3Necessity

namespace CCC3Native
open YesMetaZFC.SetTheory Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
include Z

/-- CCC3 descends along an actual surjective compatibility-exact map.
Unlike arbitrary dense-suborder arguments, no choice of one preimage for
each member of a predense set is made: all preimages are used. -/
theorem ccc3_surjection {ω P R Q S f : M.Domain}
    (hw : M.IsOmega ω) (hf : M.IsSetFunctionFromTo I f P Q)
    (onto : M.IsSetSurjectiveOnto I f P Q)
    (compat : ∀ p p' q q',M.PairMember I p q f → M.PairMember I p' q' f →
      (Compatible_d Z P R p p' ↔ Compatible_d Z Q S q q'))
    (hc : CCC3_d Z ω P R) : CCC3_d Z ω Q S := by
  intro D hd
  obtainₛ B,hB := ⟪p∈P | ∃ q∈D,Formula.satisfies_orderedPairMem_iff(p,q,f)⟫ using I
  have bpred : Predense_d Z P R B := by
    refine ⟨fun p hp => ((hB p).mp hp).1,fun p hp => ?_⟩
    obtain ⟨q,hq,hpq⟩ := hf.2.2 p hp
    obtain ⟨v,hv,hqv⟩ := hd.2 q hq
    obtain ⟨r,hr,hrv⟩ := onto v (hd.1 v hv)
    exact ⟨r,(hB r).mpr ⟨hr,v,hv,hrv⟩,(compat p r q v hpq hrv).mpr hqv⟩
  obtain ⟨E,hEB,ec,he⟩ := hc B bpred
  obtainₛ g,hg := ⟪f ↾ E⟫ using I
  have hgfn := hg.isSetFunctionFromTo hf (fun p hp => ((hB p).mp (hEB p hp)).1)
  obtainₛ F,hF := ⟪q∈Q | ∃ p∈E,Formula.satisfies_orderedPairMem_iff(p,q,g)⟫ using I
  have gf : M.IsSetFunctionFromTo I g E F := by
    refine ⟨hgfn.1,hgfn.2.1,fun p hp => ?_⟩
    obtain ⟨q,hq,hpq⟩ := hgfn.2.2 p hp
    exact ⟨q,(hF q).mpr ⟨hq,p,hp,hpq⟩,hpq⟩
  have on : M.IsSetSurjectiveOnto I g E F := fun q hq => ((hF q).mp hq).2
  have fc := ZF.ordinal_image_bound_l I Z (hw.isOrdinal K) ec gf on
  have fd : M.MemberSubset F D := by
    intro q hq
    obtain ⟨_,p,hp,hpq⟩ := (hF q).mp hq
    obtain ⟨_,v,hv,hpv⟩ := (hB p).mp (hEB p hp)
    exact (hf.1.2 p v q hpv ((hg.2 p q).mp hpq).2) ▸ hv
  refine ⟨F,fd,fc,fun q hq => ((hF q).mp hq).1,fun q hq => ?_⟩
  obtain ⟨p,hp,hpq⟩ := onto q hq
  obtain ⟨r,hr,hpr⟩ := he.2 p hp
  obtain ⟨v,hv,hrv⟩ := gf.2.2 r hr
  have hrv' := ((hg.2 r v).mp hrv).2
  exact ⟨v,hv,(compat p r q v hpq hrv').mp hpr⟩

/-- The actual internal canonical atomic two-step preservation statement.
All component carriers and relations are sets of the ZF model. -/
set_predicate AtomicSectionCounterexample_d / asce_m (ω X P R Q S e C W J L t) in M using Z,I :=
  ⟪(∀ p,p∈P ↔ p∈ω ∨ Formula.satisfies_extensionalEq_iff_eq(p,ω)) ∧
    (∀ p q,Formula.satisfies_orderedPairMem_iff(p,q,R) ↔ p∈P ∧ q∈P ∧
      (Formula.satisfies_extensionalEq_iff_eq(p,q) ∨ Formula.satisfies_extensionalEq_iff_eq(q,ω))) ∧
    Preorder_d(P,R) ∧ Max_d(P,R,ω) ∧ CCC3_d(ω,P,R) ∧
    (∀ V,V∈Q ↔ V⊆X ∧ Finite_d(ω,V)) ∧
    (∀ U V,Formula.satisfies_orderedPairMem_iff(U,V,S) ↔ U∈Q ∧ V∈Q ∧ V⊆U) ∧
    (∀ x,x∉e) ∧ Preorder_d(Q,S) ∧ Max_d(Q,S,e) ∧ CCC3_d(ω,Q,S) ∧
    Formula.satisfies_isCartesianProduct_iff(C,ω,X) ∧
    (∀ s,s∈W ↔ Section_d(ω,C,s)) ∧ Formula.satisfies_isCartesianProduct_iff(J,P,W) ∧
    (∀ x y,Formula.satisfies_orderedPairMem_iff(x,y,L) ↔ x∈J ∧ y∈J ∧ SectionLe_d(ω,x,y)) ∧
    Preorder_d(J,L) ∧ Max_d(J,L,t) ∧ ¬ CCC3_d(ω,J,L)⟫

theorem counterexample_without_choice {ω : M.Domain} (hw : M.IsOmega ω)
    (h : ¬ AComega_d Z ω) :
    ∃ X P R Q S e C W J L t,AtomicSectionCounterexample_d Z ω X P R Q S e C W J L t := by
  classical
  apply Classical.byContradiction; intro hn
  apply h
  intro X T hT
  obtain ⟨P,R,hP,hR,hpre,hmax,hccc⟩ := atomic_poset Z hw
  obtain ⟨Q,S,e,hQ,hS,he,hpre',hmax',hccc'⟩ := finite_poset Z (X:=X) hw
  obtain ⟨C,W,J,L,t,hC,hW,hJ,hL,hpre'',hmax''⟩ := section_iteration Z hw hP
  have hc : CCC3_d Z ω J L := by
    apply Classical.byContradiction; intro bad
    exact hn ⟨X,P,R,Q,S,e,C,W,J,L,t,hP,hR,hpre,hmax,hccc,hQ,hS,he,hpre',hmax',hccc',hC,hW,hJ,hL,hpre'',hmax'',bad⟩
  exact section_ccc3_choice Z hw hP hC hW hJ hL hc hT

set_predicate Necessity_d / necessity_m () bound in M using Z,I :=
  ⟪∀ ω,Formula.satisfies_isOmega_iff(ω) → ¬ AComega_d(ω) →
    ∃ X P R Q S e C W J L t,AtomicSectionCounterexample_d(ω,X,P,R,Q,S,e,C,W,J,L,t)⟫
noncomputable def necessitySentence : Sentence := ⟨necessity_m,necessity_m_freeClosed⟩

omit Z
theorem necessity_models (Z : M.Models ZF) : M.SatisfiesSentence necessitySentence := by
  intro free
  exact (necessity_sat_l Z Z.1 ⟨Fin.elim0,free⟩).mpr (fun ω hw h => counterexample_without_choice Z hw h)
theorem necessity_derives_ZF : Derives ZF necessitySentence := by
  apply FirstOrderSemantics.complete_l
  · apply YesMetaZFC.Logic.FirstOrder.Derives.theory_axiom
    exact ⟨Axioms.extensionality,.extensionality,rfl⟩
  · intro N hN
    exact necessity_models hN

#print axioms ccc3_surjection
#print axioms counterexample_without_choice
#print axioms necessity_derives_ZF

end CCC3Native
