import SortLogicWorldLift

/-!
Complete actual fixed-level sort-logic renaming for related compiled
worlds. Local atomic and ranked data are derived from the concrete
compiler and elementary name image; every new-sort transition is
matched by the genuine expansion theorem, including extra image
variables. The final theorem quantifies over every external finite
level and arbitrary internal sentence ranks.
-/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
include Z

theoremₛ sl_world_bisim_match_l (C : SLImageContext Z)
    (s q s' q' : M.Domain) (related : SLWorldRelated Z C s q s' q') :
    Nonempty (SLStateBisim Z slActualExpandSchema (C.env Z) (C.env' Z)
      (SLWorldRelated Z C) s q s' q') := by
  obtain ⟨w⟩ := related
  obtain_dep ⟨payload,data,D0,J0,R0,Vi0,Vr0,U,Nodes,As,K,rk,Neg,Con,Ex,WF,Q,Base,SortNodes,
    P,VMap,WMap,SV,SC,hp,hpayload,hmodel,hstate,hU,hr,support,hK,syn,parse,table⟩ := w.comp
  obtain_dep ⟨payload',data',D0',J0',R0',Vi0',Vr0',U',Nodes',As',K',rk',Neg',Con',Ex',WF',Q',Base',SortNodes',
    P',VMap',WMap',SV',SC',hp',hpayload',hmodel',hstate',hU',hr',support',hK',syn',parse',table'⟩ := w.comp'
  obtain ⟨eD,eJ,eR,eVi,eVr⟩ := sl_modelcode_unique_l hmodel w.hm
  obtain ⟨eD',eJ',eR',eVi',eVr'⟩ := sl_modelcode_unique_l hmodel' w.hm'
  subst D0; subst J0; subst R0; subst Vi0; subst Vr0
  subst D0'; subst J0'; subst R0'; subst Vi0'; subst Vr0'
  obtain_dep ⟨pload,dta,N0,K0,rk0,N0g,C0g,E0g,W0g,Q0,B0,S0,V0,Wm0,Sp0,Sc0,
    hpl,hpay,hst,hquery,hpN,haAs⟩ := w.view
  obtain_dep ⟨pload',dta',N0',K0',rk0',N0g',C0g',E0g',W0g',Q0',B0',S0',V0',Wm0',Sp0',Sc0',
    hpl',hpay',hst',hquery',hpN',haAs'⟩ := w.view'
  obtain ⟨epl,_⟩ := kpair_injective_l M hp hpl
  obtain ⟨epl',_⟩ := kpair_injective_l M hp' hpl'
  subst pload; subst pload'
  obtain ⟨_,_,eP,_,_,_,_⟩ := sl_payload_unique_l hpayload hpay
  obtain ⟨_,_,eP',_,_,_,_⟩ := sl_payload_unique_l hpayload' hpay'
  subst P; subst P'
  obtain ⟨eNodes,eAs,_,_,_,_,_,_,_,_,_⟩ := sl_state_unique_l hstate hst
  obtain ⟨eNodes',eAs',_,_,_,_,_,_,_,_,_⟩ := sl_state_unique_l hstate' hst'
  subst Nodes; subst Nodes'; subst As; subst As'
  have ind v v' s (h : Rd_entry_d v v' C.H) :
      Rd_entry_d v s w.Vind ↔ Rd_entry_d v' s w.Vind' := by
    exact (w.active.1 v s).trans ((and_congr (C.ind v v' s h) Iff.rfl).trans (w.active'.1 v' s).symm)
  have rel v v' c (h : Rd_entry_d v v' C.H) :
      Rd_entry_d v c w.Vrel ↔ Rd_entry_d v' c w.Vrel' := by
    exact (w.active.2 v c).trans ((and_congr (C.rel v v' c h) Iff.rfl).trans (w.active'.2 v' c).symm)
  obtain_dep ⟨F,G,bis,rF,rG,sort⟩ := sl_compiled_local_bisim_l Z C.hω C.hωN C.hN C.hm C.map
    C.oLam C.hμLam C.fix C.indexBound C.hU C.hUN C.tags C.diff C.hL C.hH C.fnH C.readH
    hU hU' hr hr' w.rootU w.rootImage support support' w.legal syn'
    parse parse' table table' ind rel C.const C.ordinary
  have fp : Rd_entry_d w.p w.p' F := (rF w.p w.p').mpr ⟨hpN,w.node⟩
  have ga : Rd_entry_d w.a w.a' G := (rG w.a w.a').mpr ⟨haAs,haAs',w.assign⟩
  -- Requery at any matched subformula and assignments in the same
  -- compiled structures. This preserves all model and root data.
  -- The concrete construction also keeps the query components
  -- explicit. Reconstruct a record directly whenever a transition
  -- is requested, so its p/a projections are definitionally the
  -- matched node and assignment.
  refine ⟨⟨N0,N0',w.As,w.As',K,K',rk,rk',Neg,Neg',Con,Con',Ex,Ex',WF,WF',Q,Q',
    Base,Base',SortNodes,SortNodes',F,G,w.p,w.p',w.a,w.a',hstate,hstate',hK,hK',syn,syn',
    hquery,hquery',bis,fp,ga,sort,?_,?_⟩⟩
  · intro x x' b b' t r hx hb _ htr
    obtain_dep ⟨q0,hq0⟩ := I.total x b
    obtain_dep ⟨q0',hq0'⟩ := I.total x' b'
    have hbData := (rG b b').mp hb
    have view0 : SL_stateview_d s q0 w.m w.root x b w.P w.As :=
      ⟨payload,data,N0,K,rk,Neg,Con,Ex,WF,Q,Base,SortNodes,VMap,WMap,SV,SC,
        hp,hpayload,hstate,hq0,bis.nodes.1.1.input_mem_of_pairMember hx,hbData.1⟩
    have view0' : SL_stateview_d s' q0' w.m' w.root' x' b' w.P' w.As' :=
      ⟨payload',data',N0',K',rk',Neg',Con',Ex',WF',Q',Base',SortNodes',VMap',WMap',SV',SC',
        hp',hpayload',hstate',hq0',bis.nodes.1.1.output_mem_of_pairMember hx,hbData.2.1⟩
    let w0 : SLWorldPair Z C s q0 s' q0' :=
      ⟨w.D,w.S,w.Domains,w.hD,w.m,w.m',w.Vind,w.Vrel,w.Vind',w.Vrel',
        w.hm,w.hm',w.active,w.active',w.root,w.root',w.rootU,w.rootImage,w.legal,w.comp,w.comp',
        x,x',b,b',w.P,w.P',w.As,w.As',view0,view0',((rF x x').mp hx).2,hbData.2.2⟩
    exact sl_world_lift_forward_l Z C w0 htr
  · intro x x' b b' t' r' hx hb _ htr
    obtain_dep ⟨q0,hq0⟩ := I.total x b
    obtain_dep ⟨q0',hq0'⟩ := I.total x' b'
    have hbData := (rG b b').mp hb
    have view0 : SL_stateview_d s q0 w.m w.root x b w.P w.As :=
      ⟨payload,data,N0,K,rk,Neg,Con,Ex,WF,Q,Base,SortNodes,VMap,WMap,SV,SC,
        hp,hpayload,hstate,hq0,bis.nodes.1.1.input_mem_of_pairMember hx,hbData.1⟩
    have view0' : SL_stateview_d s' q0' w.m' w.root' x' b' w.P' w.As' :=
      ⟨payload',data',N0',K',rk',Neg',Con',Ex',WF',Q',Base',SortNodes',VMap',WMap',SV',SC',
        hp',hpayload',hstate',hq0',bis.nodes.1.1.output_mem_of_pairMember hx,hbData.2.1⟩
    let w0 : SLWorldPair Z C s q0 s' q0' :=
      ⟨w.D,w.S,w.Domains,w.hD,w.m,w.m',w.Vind,w.Vrel,w.Vind',w.Vrel',
        w.hm,w.hm',w.active,w.active',w.root,w.root',w.rootU,w.rootImage,w.legal,w.comp,w.comp',
        x,x',b,b',w.P,w.P',w.As,w.As',view0,view0',((rF x x').mp hx).2,hbData.2.2⟩
    exact sl_world_lift_backward_l Z C w0 htr

/-- Actual fixed-level native sort satisfaction is invariant under the
genuine source-to-image model pullback. This theorem uses the
concrete transition schema, the concrete compiler, and the concrete
back-and-forth, not a user-supplied satisfaction invariance axiom. -/
theoremₛ sl_actual_world_renaming_l (C : SLImageContext Z)
    (k : Nat) {s q s' q'} (w : SLWorldRelated Z C s q s' q') :
    ((slSortSatSchema slActualExpandSchema k).denote (C.env Z) s q ↔
      (slSortSatSchema slActualExpandSchema k).denote (C.env' Z) s' q') :=
  sl_fixed_level_bisim_l Z slActualExpandSchema (C.env Z) (C.env' Z)
    (SLWorldRelated Z C) (sl_world_bisim_match_l Z C) k s q s' q' w

#print axioms sl_world_bisim_match_l
#print axioms sl_actual_world_renaming_l
end YesMetaZFC.SetTheory.Internal
