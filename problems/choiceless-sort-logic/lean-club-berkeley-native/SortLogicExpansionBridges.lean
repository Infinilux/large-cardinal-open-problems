import SortLogicActualExpansion
import SortLogicRestrictedAssignments

/-!
Decode actual compiler and query-state witnesses consistently and
recover the precise current model data. Every native domain expansion
has the actual union of old and fresh sort labels as its domain,
with a native range set of domain carriers.
-/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
include Z

omit Z in theoremₛ sl_payload_unique_l
    {payload m root P VMap WMap SV SC m' root' P' VMap' WMap' SV' SC' : M.Domain}
    (h : SL_payload_d payload m root P VMap WMap SV SC)
    (h' : SL_payload_d payload m' root' P' VMap' WMap' SV' SC') :
    m=m' ∧ root=root' ∧ P=P' ∧ VMap=VMap' ∧ WMap=WMap' ∧ SV=SV' ∧ SC=SC' := by
  obtain_dep ⟨a,b,c,d,e,h0,h1,h2,h3,h4,h5⟩ := h
  obtain_dep ⟨a',b',c',d',e',h0',h1',h2',h3',h4',h5'⟩ := h'
  obtain ⟨em,ea⟩ := kpair_injective_l M h0 h0'
  subst a'
  obtain ⟨er,eb⟩ := kpair_injective_l M h1 h1'
  subst b'
  obtain ⟨ep,ec⟩ := kpair_injective_l M h2 h2'
  subst c'
  obtain ⟨ev,ed⟩ := kpair_injective_l M h3 h3'
  subst d'
  obtain ⟨ew,ee⟩ := kpair_injective_l M h4 h4'
  subst e'
  obtain ⟨es,et⟩ := kpair_injective_l M h5 h5'
  exact ⟨em,er,ep,ev,ew,es,et⟩

/-- The explicit query's model, permission graph, and assignment set
cannot differ from those given by the actual source compiler. -/
theoremₛ sl_compiled_view_values_l
    {te tr tv tn tc tx tw ts model root s q p a P As D J R Vind Vrel}
    (hc : SL_compile_d Z te tr tv tn tc tx tw ts model root s)
    (view : SL_stateview_d s q model root p a P As)
    (hm : SL_modelcode_d model D J R Vind Vrel) :
    M.IsSetRelation I P ∧
      (∀ v z, Rd_entry_d v z P ↔ SL_value_d I D Vind Vrel v z) ∧
      (∀ b, M.mem b As ↔ SL_typed_assignment_d I P b) ∧
      SL_typed_assignment_d I P a := by
  obtain_dep ⟨payload,data,D0,J0,R0,Vi0,Vr0,U,N,As0,K,rk,Neg,Con,Ex,WF,Q,Base,SortNodes,
    P0,VMap,WMap,SV,SC,hp,hpayload,hmodel,hstate,_,_,_,_,_,_,tables⟩ := hc
  obtain_dep ⟨payload',data',N',K',rk',Neg',Con',Ex',WF',Q',Base',SortNodes',VMap',WMap',SV',SC',
    hp',hpayload',hstate',_,_,ha⟩ := view
  obtain ⟨ep,_⟩ := kpair_injective_l M hp hp'
  subst payload'
  obtain ⟨_,_,eP,_,_,_,_⟩ := sl_payload_unique_l hpayload hpayload'
  subst P0
  obtain ⟨_,eAs,_,_,_,_,_,_,_,_,_⟩ := sl_state_unique_l hstate hstate'
  subst As0
  obtain ⟨eD,eJ,eR,eVi,eVr⟩ := sl_modelcode_unique_l hmodel hm
  subst D0; subst J0; subst R0; subst Vi0; subst Vr0
  exact ⟨tables.1,tables.2.1,tables.2.2.1,(tables.2.2.1 a).mp ha⟩

/-- The root/query codes, model and state support are read consistently;
the selected query node actually belongs to the source support. -/
theoremₛ sl_compiled_view_node_l
    {te tr tv tn tc tx tw ts model root s q p a P As}
    (hc : SL_compile_d Z te tr tv tn tc tx tw ts model root s)
    (view : SL_stateview_d s q model root p a P As) :
    KPair_d M q p a ∧ ∃ U N, M.TransitiveSet U ∧ M.mem root U ∧
      SL_exact_support_d tn tc tx tw U root N ∧ M.mem p N := by
  obtain_dep ⟨payload,data,D0,J0,R0,Vi0,Vr0,U,N,As0,K,rk,Neg,Con,Ex,WF,Q,Base,SortNodes,
    P0,VMap,WMap,SV,SC,hp,hpayload,hmodel,hstate,hU,hr,support,_,_,_,_⟩ := hc
  obtain_dep ⟨payload',data',N',K',rk',Neg',Con',Ex',WF',Q',Base',SortNodes',VMap',WMap',SV',SC',
    hp',hpayload',hstate',hq,hpn,ha⟩ := view
  obtain ⟨eN,_,_,_,_,_,_,_,_,_,_⟩ := sl_state_unique_l hstate hstate'
  exact ⟨hq,U,N,hU,hr,support,eN.symm ▸ hpn⟩

/-- Actual domain map of an expansion is a native function with
domain S∪New and its actual range as collection of domain carriers. -/
theoremₛ sl_expanded_domain_function_l {D D' S DomSets New}
    (hD : M.IsSetFunctionFromTo I D S DomSets)
    (hex : SL_domain_expand_d I D New D') :
    ∃ S' DomSets', M.IsSetFunctionFromTo I D' S' DomSets' ∧
      (∀ s, M.mem s S' ↔ M.mem s S ∨ M.mem s New) := by
  obtainₛ S',hS' := ⟪S∪New⟫
  have dom : M.IsDomainOf I S' D' := by
    intro s
    rw [hS']
    constructor
    · rintro (hs|hs)
      · obtain_dep ⟨B,_,hsB⟩ := hD.2.2 s hs
        exact ⟨B,(sl_old_domains_exact_l I hex hsB).mpr rfl⟩
      · obtain_dep ⟨_,B,hsB,_⟩ := hex.2.2.2.1 s hs
        exact ⟨B,hsB⟩
    · rintro ⟨B,hsB⟩
      rcases hex.2.2.2.2 s B hsB with h|h
      · exact Or.inl (hD.input_mem_of_pairMember h)
      · exact Or.inr h
  obtain_dep ⟨DomSets',hDom⟩ := ZF.exists_range_of_setFunction Z I hex.2.1 dom
  refine ⟨S',DomSets',⟨hex.2.1,dom,fun s hs => ?_⟩,hS'⟩
  obtain_dep ⟨B,hB⟩ := (dom s).mp hs
  exact ⟨B,(hDom B).mpr ⟨s,hB⟩,hB⟩

#print axioms sl_compiled_view_values_l
#print axioms sl_compiled_view_node_l
#print axioms sl_expanded_domain_function_l
end YesMetaZFC.SetTheory.Internal
