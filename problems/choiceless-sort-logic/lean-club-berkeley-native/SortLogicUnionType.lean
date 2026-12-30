import SortLogicVocabulary

/-! Relation type of the whole many-sorted carrier, the union of every
sort domain, as in the paper §4 and the author's thesis Definition
1.1.2. In particular the designated binary relation may use different
sorts, and additional sorts may contribute isolated vertices. -/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
include Z

section Codes
variable {𝒞 : OrderedPairConvention} (J : 𝒞.Interpretation M)
set_predicate SL_union_designated_graph_d / sl_union_designated_graph_m (zero one D R d X E) in M using J :=
  ⟪(∀ x, x∈X ↔ ∃ s Y, Formula.satisfies_orderedPairMem_iff(s,Y,D) ∧ x∈Y) ∧
    Formula.satisfies_isRelation_iff(E) ∧
    ∀ x y, Formula.satisfies_orderedPairMem_iff(x,y,E) ↔ x∈X ∧ y∈X ∧
      ∃ t, SL_two_tuple_d(zero,one,t,x,y) ∧ Formula.satisfies_orderedPairMem_iff(d,t,R)⟫
end Codes

set_predicate SL_union_relation_type_d / sl_union_relation_type_m (zero one A d N B) in M using I, Z.1 :=
  ⟪∃ m AllInd AllRel D C R Vind Vrel X E h,
    SL_contextmodel_d(A,m,AllInd,AllRel) ∧ SL_modelcode_d(m,D,C,R,Vind,Vrel) ∧
    SL_union_designated_graph_d(zero,one,D,R,d,X,E) ∧ SL_graph_iso_d(X,E,N,B,h)⟫

set_predicate SL_full_union_modeltype_d / sl_full_union_modeltype_m (ω zero one d Nbase Bbase τ A) in M using I, Z.1, Z :=
  ⟪∃ L S Vi Vr Conf AllInd AllRel CL CT RL RT RConf FL FA m D J R Vind Vrel,
    SL_vocabcode_d(τ,L,S,Vi,Vr,Conf,AllInd,AllRel,CL,CT,RL,RT,RConf,FL,FA) ∧
    SL_frame_valid_d(ω,L,S,Vi,Vr,Conf,AllInd,AllRel,CL,CT,RL,RT,RConf,FL,FA) ∧
    SL_contextmodel_d(A,m,AllInd,AllRel) ∧ SL_modelcode_d(m,D,J,R,Vind,Vrel) ∧
    d∈RL ∧ SL_domain_valid_d(D,S) ∧ Formula.satisfies_isRelation_iff(Vind) ∧ Formula.satisfies_isRelation_iff(Vrel) ∧
    SL_active_registry_d(D,AllInd,AllRel,Vind,Vrel) ∧
    SL_const_valid_d(D,J,CT,CL) ∧ SL_rel_valid_d(D,R,RT) ∧ SL_fun_valid_d(D,R,RT,FA) ∧
    SL_union_relation_type_d(zero,one,A,d,Nbase,Bbase)⟫

/-- Construct the actual total carrier and the actual designated graph.
No externally selected union/domain is required. -/
theoremₛ sl_union_designated_graph_exists_l {zero one D R d S}
    (hD : SL_domain_valid_d Z D S) :
    ∃ X E, SL_union_designated_graph_d I zero one D R d X E := by
  obtain_dep ⟨DomSets,hDomSets⟩ := ZF.exists_range_of_setFunction Z I hD.1 hD.2.1
  obtainₛ X,hX := ⟪⋃DomSets⟫
  obtainₛ E,hE,read := ⟪x,y∈X | ∃ t, SL_two_tuple_d(zero,one,t,x,y) ∧ rd_entry0_sat_l(d,t,R)⟫ using I
  refine ⟨X,E,?_,hE.1,read⟩
  intro x
  constructor
  · intro hx
    obtain_dep ⟨Y,hY,hy⟩ := (hX x).mp hx
    obtain_dep ⟨s,hs⟩ := (hDomSets Y).mp hY
    exact ⟨s,Y,hs,hy⟩
  · rintro ⟨s,Y,hs,hy⟩
    exact (hX x).mpr ⟨Y,(hDomSets Y).mpr ⟨s,hs⟩,hy⟩

#print axioms sl_union_designated_graph_exists_l
end YesMetaZFC.SetTheory.Internal
