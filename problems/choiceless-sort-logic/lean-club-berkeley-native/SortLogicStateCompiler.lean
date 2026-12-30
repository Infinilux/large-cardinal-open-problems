import SortLogicQueryTables

/-!
The normalized sort-logic state is now built from an actual typed
model, an actual root formula code, and the fixed syntax tags. Support,
native ranks, every syntax map, permitted values, all partial typed
assignments, quantifier access and ordinary atom truth are constructed
by ZF set operations. The payload retains exactly the original model
and root plus the derived variable maps.
-/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
include Z

set_predicate SL_modelcode_d / sl_modelcode_m (m D J R Vind Vrel) in M using Z.1 :=
  ⟪∃ a b c, kpair0_sat_l(m,D,a) ∧ kpair0_sat_l(a,J,b) ∧
    kpair0_sat_l(b,R,c) ∧ kpair0_sat_l(c,Vind,Vrel)⟫

set_predicate SL_payload_d / sl_payload_m (payload model root P VMap WMap SortVar SortChild) in M using Z.1 :=
  ⟪∃ a b c d e, kpair0_sat_l(payload,model,a) ∧ kpair0_sat_l(a,root,b) ∧
    kpair0_sat_l(b,P,c) ∧ kpair0_sat_l(c,VMap,d) ∧
    kpair0_sat_l(d,WMap,e) ∧ kpair0_sat_l(e,SortVar,SortChild)⟫

set_predicate SL_exact_support_d / sl_exact_support_m (tn tc tx tw U root N) in M using Z.1 :=
  ⟪∀ p, p∈N ↔ p∈U ∧ SL_reach_d(tn,tc,tx,tw,U,root,p)⟫

set_predicate SL_parse_tables_d / sl_parse_tables_m
    (tn tc tx tw ts N Neg Con Ex WF VMap WMap SortVar SortChild SortNodes) in M using Z.1 :=
  ⟪(∀ p q, rd_entry0_sat_l(p,q,Neg) ↔ p∈N ∧ SL_u_code_d(tn,p,q)) ∧
    (∀ p A, rd_entry0_sat_l(p,A,Con) ↔ p∈N ∧ SL_u_code_d(tc,p,A)) ∧
    (∀ p q, rd_entry0_sat_l(p,q,Ex) ↔ p∈N ∧ ∃ v, SL_b_code_d(tx,p,v,q)) ∧
    (∀ p q, rd_entry0_sat_l(p,q,WF) ↔ p∈N ∧ ∃ w, SL_b_code_d(tw,p,w,q)) ∧
    (∀ p v, rd_entry0_sat_l(p,v,VMap) ↔ p∈N ∧ ∃ q, SL_b_code_d(tx,p,v,q)) ∧
    (∀ p w, rd_entry0_sat_l(p,w,WMap) ↔ p∈N ∧ ∃ q, SL_b_code_d(tw,p,w,q)) ∧
    (∀ p v, rd_entry0_sat_l(p,v,SortVar) ↔ p∈N ∧ ∃ q, SL_b_code_d(ts,p,v,q)) ∧
    (∀ p q, rd_entry0_sat_l(p,q,SortChild) ↔ p∈N ∧ ∃ v, SL_b_code_d(ts,p,v,q)) ∧
    (∀ p, p∈SortNodes ↔ p∈N ∧ ∃ v q, SL_b_code_d(ts,p,v,q))⟫

set_predicate SL_compiled_tables_d / sl_compiled_tables_m
    (te tr tv D J R Vind Vrel N As P VMap WMap Q Base) in M using I, Z.1, Z :=
  ⟪Formula.satisfies_isRelation_iff(P) ∧
    (∀ v z, rd_entry0_sat_l(v,z,P) ↔ SL_value_d(D,Vind,Vrel,v,z)) ∧
    (∀ a, a∈As ↔ SL_typed_assignment_d(P,a)) ∧
    SL_queries_d(P,As,VMap,WMap,Q) ∧
    Formula.satisfies_isRelation_iff(Base) ∧
    (∀ p a, rd_entry0_sat_l(p,a,Base) ↔ p∈N ∧ a∈As ∧ SL_atom_d(te,tr,tv,J,R,p,a))⟫

set_predicate SL_compile_d / sl_compile_m
    (te tr tv tn tc tx tw ts model root s) in M using I, Z.1, Z :=
  ⟪∃ payload data D J R Vind Vrel U N As K rk Neg Con Ex WF Q Base SortNodes
      P VMap WMap SortVar SortChild,
    kpair0_sat_l(s,payload,data) ∧ SL_payload_d(payload,model,root,P,VMap,WMap,SortVar,SortChild) ∧
    SL_modelcode_d(model,D,J,R,Vind,Vrel) ∧ SL_state_d(s,N,As,K,rk,Neg,Con,Ex,WF,Q,Base,SortNodes) ∧
    (∀ x∈U, ∀ y∈x, y∈U) ∧ root∈U ∧ SL_exact_support_d(tn,tc,tx,tw,U,root,N) ∧
    Formula.satisfies_isOrdinal_iff(K) ∧ RankedWFTruth.Syntax_d(N,K,rk,Neg,Con,Ex,WF) ∧
    SL_parse_tables_d(tn,tc,tx,tw,ts,N,Neg,Con,Ex,WF,VMap,WMap,SortVar,SortChild,SortNodes) ∧
    SL_compiled_tables_d(te,tr,tv,D,J,R,Vind,Vrel,N,As,P,VMap,WMap,Q,Base)⟫

theoremₛ sl_modelcode_exists_l (D J R Vind Vrel : M.Domain) :
    ∃ m, SL_modelcode_d m D J R Vind Vrel := by
  obtain_dep ⟨c,hc⟩ := I.total Vind Vrel
  obtain_dep ⟨b,hb⟩ := I.total R c
  obtain_dep ⟨a,ha⟩ := I.total J b
  obtain_dep ⟨m,hm⟩ := I.total D a
  exact ⟨m,a,b,c,hm,ha,hb,hc⟩

theoremₛ sl_payload_exists_l (model root P VMap WMap SortVar SortChild : M.Domain) :
    ∃ payload, SL_payload_d payload model root P VMap WMap SortVar SortChild := by
  obtain_dep ⟨e,he⟩ := I.total SortVar SortChild
  obtain_dep ⟨d,hd⟩ := I.total WMap e
  obtain_dep ⟨c,hc⟩ := I.total VMap d
  obtain_dep ⟨b,hb⟩ := I.total P c
  obtain_dep ⟨a,ha⟩ := I.total root b
  obtain_dep ⟨payload,hp⟩ := I.total model a
  exact ⟨payload,a,b,c,d,e,hp,ha,hb,hc,hd,he⟩

/-- Actual compile theorem, independently of the complexity of the
root syntax or the cardinalities of model domains. -/
theoremₛ sl_compile_exists_l
    {ω te tr tv tn tc tx tw ts model root S D DomSets J R Vi Vr Vind Vrel Conf}
    (hω : M.IsOmega ω) (hmodel : SL_modelcode_d model D J R Vind Vrel)
    (hD : M.IsSetFunctionFromTo I D S DomSets)
    (hi : M.IsSetFunctionFromTo I Vind Vi S)
    (hr : M.IsSetFunctionFromTo I Vrel Vr Conf)
    (hConf : ∀ c, M.mem c Conf → ∃ n, M.mem n ω ∧ M.IsSetFunctionFromTo I c n S) :
    ∃ s, SL_compile_d Z te tr tv tn tc tx tw ts model root s := by
  obtainₛ D0,hD0 := ⟪{root,root}⟫
  obtain_dep ⟨U,hU⟩ := ZF.tc_exists_l I Z D0
  have hroot : M.mem root U := hU.1 D0 hU.2.1 root ((hD0 root).mpr (Or.inl rfl))
  obtain_dep ⟨N,hN,hrN,closed,minimal⟩ := sl_support_exists_l Z (tn:=tn) (tc:=tc) (tx:=tx) (tw:=tw) hU.1 hroot
  have support : SL_exact_support_d tn tc tx tw U root N := by
    intro p
    constructor
    · intro hp
      exact ⟨hN p hp,fun B sub hr hc => minimal B sub hr hc p hp⟩
    · rintro ⟨_,h⟩
      exact h N hN hrN closed
  obtain_dep ⟨K,rk,hK,hrk,less⟩ := sl_support_rank_exists_l Z hN closed
  obtain_dep ⟨Neg,Con,Ex,WF,VMap,WMap,SortVar,SortChild,SortNodes,syn,rNeg,rCon,rEx,rWF,rV,rW,rSV,rSC,rSort⟩ :=
    sl_syntax_graphs_exists_l Z (ts:=ts) hU.1 hN hrk
      (fun p q i hp hpi hc => less p q i hp hpi (Or.inl hc))
      (fun p A i hp hpi hc q hq => less p q i hp hpi (Or.inr (Or.inl ⟨A,hc,hq⟩)))
      (fun p v q i hp hpi hc => less p q i hp hpi (Or.inr (Or.inr (Or.inl ⟨v,hc⟩))))
      (fun p w q i hp hpi hc => less p q i hp hpi (Or.inr (Or.inr (Or.inr ⟨w,hc⟩))))
  obtain_dep ⟨P,hP,readP⟩ := sl_permitted_values_exists_l I Z hω hD hi hr hConf
  obtain_dep ⟨As,readAs⟩ := sl_assignments_exists I Z P
  obtain_dep ⟨Q,hQ⟩ := sl_queries_exists_l Z (P:=P) (As:=As)
    (fun p v h => ((rV p v).mp h).1) (fun p w h => ((rW p w).mp h).1)
  obtain_dep ⟨Base,hBase,readBase⟩ := sl_atom_table_exists_l I Z
    (te:=te) (tr:=tr) (tv:=tv) (J:=J) (R:=R) (N:=N) (As:=As)
  obtain_dep ⟨payload,hpayload⟩ := sl_payload_exists_l Z model root P VMap WMap SortVar SortChild
  obtain_dep ⟨s,data,hs,hstate⟩ := sl_state_payload_exists_l Z payload N As K rk Neg Con Ex WF Q Base SortNodes
  exact ⟨s,payload,data,D,J,R,Vind,Vrel,U,N,As,K,rk,Neg,Con,Ex,WF,Q,Base,SortNodes,
    P,VMap,WMap,SortVar,SortChild,hs,hpayload,hmodel,hstate,hU.1,hroot,support,hK,syn,
    ⟨rNeg,rCon,rEx,rWF,rV,rW,rSV,rSC,rSort⟩,⟨hP,readP,readAs,hQ,hBase,readBase⟩⟩

#print axioms sl_compile_exists_l
end YesMetaZFC.SetTheory.Internal
