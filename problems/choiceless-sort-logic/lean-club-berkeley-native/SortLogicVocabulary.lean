import SortLogicWorldBisim
import SortLogicRelationType

/-!
Native vocabulary and structure typing for the normalized sort logic.
A vocabulary carries actual sort labels, variable declarations and
ordinary constant/relation/function declarations. Function symbols are
represented by their actual total single-output typed graphs.
-/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
include Z

set_predicate SL_vocabcode_d / sl_vocabcode_m
    (τ L S Vi Vr Conf AllInd AllRel CL CT RL RT RConf FL FA) in M using Z.1 :=
  ⟪∃ a b c d e f g h i j k l,
    kpair0_sat_l(τ,L,a) ∧ kpair0_sat_l(a,S,b) ∧ kpair0_sat_l(b,Vi,c) ∧
    kpair0_sat_l(c,Vr,d) ∧ kpair0_sat_l(d,Conf,e) ∧ kpair0_sat_l(e,AllInd,f) ∧
    kpair0_sat_l(f,AllRel,g) ∧ kpair0_sat_l(g,CL,h) ∧ kpair0_sat_l(h,CT,i) ∧
    kpair0_sat_l(i,RL,j) ∧ kpair0_sat_l(j,RT,k) ∧ kpair0_sat_l(k,RConf,l) ∧ kpair0_sat_l(l,FL,FA)⟫

set_predicate SL_frame_valid_d / sl_frame_valid_m
    (ω L S Vi Vr Conf AllInd AllRel CL CT RL RT RConf FL FA) in M using I, Z.1 :=
  ⟪S⊆ω ∧ Vi⊆L ∧ Vr⊆L ∧ CL⊆L ∧ RL⊆L ∧ FL⊆RL ∧
    Formula.satisfies_isFunctionFromTo_iff(AllInd,Vi,ω) ∧
    Formula.satisfies_isFunctionFromTo_iff(AllRel,Vr,Conf) ∧
    Formula.satisfies_isFunctionFromTo_iff(CT,CL,S) ∧
    Formula.satisfies_isFunctionFromTo_iff(RT,RL,RConf) ∧
    Formula.satisfies_isFunctionFromTo_iff(FA,FL,ω) ∧
    (∀ c∈Conf, ∃ n∈ω, Formula.satisfies_isFunctionFromTo_iff(c,n,ω)) ∧
    (∀ c∈RConf, ∃ n∈ω, Formula.satisfies_isFunctionFromTo_iff(c,n,S)) ∧
    (∀ v∈Vi, ¬ v∈Vr ∧ ¬v∈CL ∧ ¬v∈RL) ∧
    (∀ v∈Vr, ¬v∈CL ∧ ¬v∈RL) ∧ (∀ v∈CL, ¬v∈RL) ∧
    (∀ s n, rd_entry0_sat_l(s,n,FA) → ∃ c m,
      rd_entry0_sat_l(s,c,RT) ∧ Formula.satisfies_isSuccessor_iff(m,n) ∧
      Formula.satisfies_isFunctionFromTo_iff(c,m,S))⟫

set_predicate SL_domain_valid_d / sl_domain_valid_m (D S) in M using I :=
  ⟪Formula.satisfies_isFunction_iff(D) ∧ Formula.satisfies_isDomain_iff(S,D) ∧
    ∀ s B, Formula.satisfies_orderedPairMem_iff(s,B,D) → ∃ x, x∈B⟫

set_predicate SL_const_valid_d / sl_const_valid_m (D J CT CL) in M using I :=
  ⟪Formula.satisfies_isFunction_iff(J) ∧ Formula.satisfies_isDomain_iff(CL,J) ∧
    ∀ s x B z, Formula.satisfies_orderedPairMem_iff(s,x,CT) →
      Formula.satisfies_orderedPairMem_iff(x,B,D) →
      Formula.satisfies_orderedPairMem_iff(s,z,J) → z∈B⟫

set_predicate SL_rel_valid_d / sl_rel_valid_m (D R RT) in M using I :=
  ⟪Formula.satisfies_isRelation_iff(R) ∧
    ∀ s t, Formula.satisfies_orderedPairMem_iff(s,t,R) →
      ∃ c, Formula.satisfies_orderedPairMem_iff(s,c,RT) ∧ SL_tuple_d(D,c,t)⟫

set_predicate SL_restriction_d / sl_restriction_m (u t n) in M using I :=
  ⟪Formula.satisfies_isRelation_iff(u) ∧ ∀ i x,
    Formula.satisfies_orderedPairMem_iff(i,x,u) ↔
      i∈n ∧ Formula.satisfies_orderedPairMem_iff(i,x,t)⟫

/-- An n-input function is exactly a typed relation graph with one
unique full value tuple per given legal n-tuple. Its prefix maps
are native function restrictions, including the empty prefix. -/
set_predicate SL_fun_valid_d / sl_fun_valid_m (D R RT FA) in M using I, Z.1, Z :=
  ⟪∀ s n c, Formula.satisfies_orderedPairMem_iff(s,n,FA) →
    Formula.satisfies_orderedPairMem_iff(s,c,RT) →
    ∃ c0, SL_restriction_d(c0,c,n) ∧
      ∀ u, SL_tuple_d(D,c0,u) → ∃ t,
        Formula.satisfies_orderedPairMem_iff(s,t,R) ∧
        SL_restriction_d(u,t,n) ∧
        ∀ t', Formula.satisfies_orderedPairMem_iff(s,t',R) →
          SL_restriction_d(u,t',n) →
          Formula.satisfies_extensionalEq_iff_eq(t',t)⟫

set_predicate SL_full_modeltype_d / sl_full_modeltype_m (ω zero one sort d Nbase Bbase τ A) in M using I, Z.1, Z :=
  ⟪∃ L S Vi Vr Conf AllInd AllRel CL CT RL RT RConf FL FA m D J R Vind Vrel,
    SL_vocabcode_d(τ,L,S,Vi,Vr,Conf,AllInd,AllRel,CL,CT,RL,RT,RConf,FL,FA) ∧
    SL_frame_valid_d(ω,L,S,Vi,Vr,Conf,AllInd,AllRel,CL,CT,RL,RT,RConf,FL,FA) ∧
    SL_contextmodel_d(A,m,AllInd,AllRel) ∧ SL_modelcode_d(m,D,J,R,Vind,Vrel) ∧
    d∈RL ∧ SL_domain_valid_d(D,S) ∧ Formula.satisfies_isRelation_iff(Vind) ∧ Formula.satisfies_isRelation_iff(Vrel) ∧
    SL_active_registry_d(D,AllInd,AllRel,Vind,Vrel) ∧
    SL_const_valid_d(D,J,CT,CL) ∧ SL_rel_valid_d(D,R,RT) ∧ SL_fun_valid_d(D,R,RT,FA) ∧
    SL_relation_type_d(zero,one,A,sort,d,Nbase,Bbase)⟫

/-- The actual domain data of a typed structure have a native range
set, hence meet the compiler's domain-function requirements. -/
theoremₛ sl_valid_domain_function_l {D S}
    (h : SL_domain_valid_d Z D S) :
    ∃ B, M.IsSetFunctionFromTo I D S B := by
  obtain_dep ⟨B,hB⟩ := ZF.exists_range_of_setFunction Z I h.1 h.2.1
  exact ⟨B,h.1,h.2.1,fun s hs => by
    obtain_dep ⟨z,hz⟩ := (h.2.1 s).mp hs
    exact ⟨z,(hB z).mpr ⟨s,hz⟩,hz⟩⟩

/- Frame coding is unique; all components can be read back exactly
from the actual vocabulary set. -/
omit Z in theoremₛ sl_vocabcode_unique_l
    {τ L S Vi Vr C AI AR CL CT RL RT RC FL FA
      L' S' Vi' Vr' C' AI' AR' CL' CT' RL' RT' RC' FL' FA' : M.Domain}
    (h : SL_vocabcode_d τ L S Vi Vr C AI AR CL CT RL RT RC FL FA)
    (h' : SL_vocabcode_d τ L' S' Vi' Vr' C' AI' AR' CL' CT' RL' RT' RC' FL' FA') :
    L=L' ∧ S=S' ∧ Vi=Vi' ∧ Vr=Vr' ∧ C=C' ∧ AI=AI' ∧ AR=AR' ∧
      CL=CL' ∧ CT=CT' ∧ RL=RL' ∧ RT=RT' ∧ RC=RC' ∧ FL=FL' ∧ FA=FA' := by
  obtain_dep ⟨a,b,c,d,e,f,g,h,i,j,k,l,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩ := h
  obtain_dep ⟨a',b',c',d',e',f',g',h',i',j',k',l',h0',h1',h2',h3',h4',h5',h6',h7',h8',h9',h10',h11',h12'⟩ := h'
  obtain ⟨e0,ea⟩ := kpair_injective_l M h0 h0'; subst a'
  obtain ⟨e1,eb⟩ := kpair_injective_l M h1 h1'; subst b'
  obtain ⟨e2,ec⟩ := kpair_injective_l M h2 h2'; subst c'
  obtain ⟨e3,ed⟩ := kpair_injective_l M h3 h3'; subst d'
  obtain ⟨e4,ee⟩ := kpair_injective_l M h4 h4'; subst e'
  obtain ⟨e5,ef⟩ := kpair_injective_l M h5 h5'; subst f'
  obtain ⟨e6,eg⟩ := kpair_injective_l M h6 h6'; subst g'
  obtain ⟨e7,eh⟩ := kpair_injective_l M h7 h7'; subst h'
  obtain ⟨e8,ei⟩ := kpair_injective_l M h8 h8'; subst i'
  obtain ⟨e9,ej⟩ := kpair_injective_l M h9 h9'; subst j'
  obtain ⟨e10,ek⟩ := kpair_injective_l M h10 h10'; subst k'
  obtain ⟨e11,el⟩ := kpair_injective_l M h11 h11'; subst l'
  obtain ⟨e12,e13⟩ := kpair_injective_l M h12 h12'
  exact ⟨e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13⟩

/-- Canonical active graph construction agrees exactly with any
well-formed model's recorded active registry. -/
theoremₛ sl_active_registry_unique_l {D AI AR Vi Vr Vi' Vr'}
    (h : SL_active_registry_d Z D AI AR Vi Vr)
    (h' : SL_active_registry_d Z D AI AR Vi' Vr')
    (hi : M.IsSetRelation I Vi) (hr : M.IsSetRelation I Vr)
    (hi' : M.IsSetRelation I Vi') (hr' : M.IsSetRelation I Vr') :
    Vi=Vi' ∧ Vr=Vr' :=
  ⟨hi.eq_of_pairMember_iff Z.1 hi' (fun v s => (h.1 v s).trans (h'.1 v s).symm),
   hr.eq_of_pairMember_iff Z.1 hr' (fun v c => (h.2 v c).trans (h'.2 v c).symm)⟩

#print axioms sl_valid_domain_function_l
#print axioms sl_vocabcode_unique_l
end YesMetaZFC.SetTheory.Internal
