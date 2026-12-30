import SortLogicWorldTransition

/-!
Full genuine back-and-forth for new-sort expansion of a related world.
For any expansion on either side, use exactly the same newly added
domain sets on the other side, recompute the actual active registry,
and lift/restrict the assignment using native Separation. This creates
a related compiled child world, not an abstract existence premise.
-/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
include Z

theoremₛ sl_world_lift_forward_l (C : SLImageContext Z)
    {s q s' q'} (w : SLWorldPair Z C s q s' q') {t r}
    (transition : SLBisimTransition slActualExpandSchema (C.env Z) s w.p w.a t r) :
    ∃ t' r', SLBisimTransition slActualExpandSchema (C.env' Z) s' w.p' w.a' t' r' ∧
      SLWorldRelated Z C t r t' r' := by
  obtain_dep ⟨child,X,c,New,D1,m1,Vi1,Vr1,b,P1,As1,code,hX,hNew,hex,hm1,act1,hc1,view1,sub,chosen⟩ :=
    sl_actual_transition_decode_l Z w.view w.hm transition
  obtain_dep ⟨X',child',code',hHX,hcc',hX',hchildU,hlegal⟩ := sl_sort_child_image_l Z C w code hX
  obtain_dep ⟨S1,Dom1,hD1,_⟩ := sl_expanded_domain_function_l Z w.hD hex
  obtain_dep ⟨Vi1',Vr1',vi1',vr1',Conf1',act1',hi1',hr1',hConf1'⟩ :=
    sl_active_registry_exists_l Z C.hω hD1 C.globalI' C.globalR' C.conf'
  obtain_dep ⟨Pnew',hPnew',readNew'⟩ := sl_permitted_values_exists_l I Z C.hω hD1 hi1' hr1' hConf1'
  obtain_dep ⟨hPold',readOld',_,ha'⟩ := sl_compiled_view_values_l Z w.comp' w.view' w.hm'
  obtain_dep ⟨_,readNew,_,hb⟩ := sl_compiled_view_values_l Z hc1 view1 hm1
  have subPerm : M.MemberSubset w.P' Pnew' := by
    intro q hq
    obtain_dep ⟨v,z,hcode⟩ := hPold' q hq
    have hvz := (readOld' v z).mp ⟨q,hcode,hq⟩
    have hvz' := sl_active_values_preserve_l Z hex w.active' act1' hvz
    obtain_dep ⟨q',hcode',hq'⟩ := (readNew' v z).mpr hvz'
    exact (I.unique hcode' hcode) ▸ hq'
  have perm := sl_active_perm_image_l Z act1 act1' C.ind C.rel readNew readNew'
  obtain_dep ⟨b',hb',sub',matchB⟩ := sl_match_extension_forward_l I Z C.hH hPnew' ha' hb w.assign subPerm sub perm
  have chosen' : ∃ z, Rd_entry_d X' z b' := by
    obtain_dep ⟨z,hz⟩ := chosen
    exact ⟨z,(matchB X X' z hHX).mp hz⟩
  have legalB' v z (h : Rd_entry_d v z b') : SL_value_d I D1 Vi1' Vr1' v z := by
    obtain_dep ⟨q,hq,hqb⟩ := h
    exact (readNew' v z).mp ⟨q,hq,hb'.2 q hqb⟩
  obtain_dep ⟨m1',hm1'⟩ := sl_modelcode_exists_l Z D1 C.J' C.Rav' Vi1' Vr1'
  obtain_dep ⟨t',hc1'⟩ := sl_compile_exists_l Z C.hω (root:=child')
    (te:=C.te) (tr:=C.tr) (tv:=C.tv) (tn:=C.tn) (tc:=C.tc) (tx:=C.tx) (tw:=C.tw) (ts:=C.ts)
    hm1' hD1 hi1' hr1' hConf1'
  obtain_dep ⟨r',P1',As1',hr',view1'⟩ := sl_compiled_root_query_l Z hc1' hm1' hb'.1 legalB'
  obtain_dep ⟨e,he⟩ := I.total s' q'
  obtain_dep ⟨e',he'⟩ := I.total t' r'
  have hActual : SL_actual_expand_d Z C.te C.tr C.tv C.tn C.tc C.tx C.tw C.ts C.AllInd' C.AllRel' e e' :=
    ⟨s',q',t',r',w.m',w.root',w.p',w.a',w.P',w.As',m1',child',b',P1',As1',
      w.D,C.J',C.Rav',w.Vind',w.Vrel',D1,Vi1',Vr1',X',c,New,he,he',w.comp',hc1',
      w.view',view1',code',w.hm',hm1',w.active',act1',hX',hNew,hex,sub',chosen'⟩
  refine ⟨t',r',⟨q',e,e',sl_view_query_pair_l w.view',he,he',
      (slActualExpand_read_l Z ..).mpr hActual⟩,?_⟩
  exact ⟨⟨D1,S1,Dom1,hD1,m1,m1',Vi1,Vr1,Vi1',Vr1',hm1,hm1',act1,act1',
    child,child',hchildU,hcc',hlegal,hc1,hc1',child,child',b,b',P1,P1',As1,As1',
    view1,view1',hcc',matchB⟩⟩

theoremₛ sl_world_lift_backward_l (C : SLImageContext Z)
    {s q s' q'} (w : SLWorldPair Z C s q s' q') {t' r'}
    (transition : SLBisimTransition slActualExpandSchema (C.env' Z) s' w.p' w.a' t' r') :
    ∃ t r, SLBisimTransition slActualExpandSchema (C.env Z) s w.p w.a t r ∧
      SLWorldRelated Z C t r t' r' := by
  obtain_dep ⟨child',X',c,New,D1,m1',Vi1',Vr1',b',P1',As1',code',hX',hNew,hex,hm1',act1',hc1',view1',sub',chosen'⟩ :=
    sl_actual_transition_decode_l Z w.view' w.hm' transition
  obtain_dep ⟨X,child,code,hHX,hcc',hX,hchildU,hlegal⟩ := sl_sort_child_preimage_l Z C w code' hX'
  obtain_dep ⟨S1,Dom1,hD1,_⟩ := sl_expanded_domain_function_l Z w.hD hex
  obtain_dep ⟨Vi1,Vr1,vi1,vr1,Conf1,act1,hi1,hr1,hConf1⟩ :=
    sl_active_registry_exists_l Z C.hω hD1 C.globalI C.globalR C.conf
  obtain_dep ⟨Pnew,hPnew,readNew⟩ := sl_permitted_values_exists_l I Z C.hω hD1 hi1 hr1 hConf1
  obtain_dep ⟨_,readOld,_,ha⟩ := sl_compiled_view_values_l Z w.comp w.view w.hm
  obtain_dep ⟨_,readNew',_,hb'⟩ := sl_compiled_view_values_l Z hc1' view1' hm1'
  have cover v z (h : Rd_entry_d v z w.P) : ∃ v', Rd_entry_d v v' C.H :=
    sl_world_value_cover_l Z C w.active ((readOld v z).mp h)
  have perm := sl_active_perm_image_l Z act1 act1' C.ind C.rel readNew readNew'
  obtain_dep ⟨b,hb,sub,matchB⟩ := sl_match_extension_backward_l I Z C.fnH hPnew ha hb' w.assign sub' cover perm
  have chosen : ∃ z, Rd_entry_d X z b := by
    obtain_dep ⟨z,hz'⟩ := chosen'
    exact ⟨z,(matchB X X' z hHX).mpr hz'⟩
  have legalB v z (h : Rd_entry_d v z b) : SL_value_d I D1 Vi1 Vr1 v z := by
    obtain_dep ⟨q,hq,hqb⟩ := h
    exact (readNew v z).mp ⟨q,hq,hb.2 q hqb⟩
  obtain_dep ⟨m1,hm1⟩ := sl_modelcode_exists_l Z D1 C.J C.Rav Vi1 Vr1
  obtain_dep ⟨t,hc1⟩ := sl_compile_exists_l Z C.hω (root:=child)
    (te:=C.te) (tr:=C.tr) (tv:=C.tv) (tn:=C.tn) (tc:=C.tc) (tx:=C.tx) (tw:=C.tw) (ts:=C.ts)
    hm1 hD1 hi1 hr1 hConf1
  obtain_dep ⟨r,P1,As1,hr,view1⟩ := sl_compiled_root_query_l Z hc1 hm1 hb.1 legalB
  obtain_dep ⟨e,he⟩ := I.total s q
  obtain_dep ⟨e',he'⟩ := I.total t r
  have hActual : SL_actual_expand_d Z C.te C.tr C.tv C.tn C.tc C.tx C.tw C.ts C.AllInd C.AllRel e e' :=
    ⟨s,q,t,r,w.m,w.root,w.p,w.a,w.P,w.As,m1,child,b,P1,As1,
      w.D,C.J,C.Rav,w.Vind,w.Vrel,D1,Vi1,Vr1,X,c,New,he,he',w.comp,hc1,
      w.view,view1,code,w.hm,hm1,w.active,act1,hX,hNew,hex,sub,chosen⟩
  refine ⟨t,r,⟨q,e,e',sl_view_query_pair_l w.view,he,he',
      (slActualExpand_read_l Z ..).mpr hActual⟩,?_⟩
  exact ⟨⟨D1,S1,Dom1,hD1,m1,m1',Vi1,Vr1,Vi1',Vr1',hm1,hm1',act1,act1',
    child,child',hchildU,hcc',hlegal,hc1,hc1',child,child',b,b',P1,P1',As1,As1',
    view1,view1',hcc',matchB⟩⟩

#print axioms sl_world_lift_forward_l
#print axioms sl_world_lift_backward_l
end YesMetaZFC.SetTheory.Internal
