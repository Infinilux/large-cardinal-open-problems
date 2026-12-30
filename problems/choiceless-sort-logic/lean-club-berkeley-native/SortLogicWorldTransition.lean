import SortLogicWorlds

/-!
Normalize the witnesses of the actual sort-transition predicate with
respect to an existing compiled query. In particular the interpreted
source model and its old domain map cannot secretly be changed.
Legal source subformula queries retain their full width/name
certificates, including when entering a lower sort prefix.
-/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
include Z

omit Z in theoremₛ sl_view_query_pair_l {s q model root p a P As : M.Domain}
    (v : SL_stateview_d s q model root p a P As) : KPair_d M q p a :=
  v.elim fun _ h => h.elim fun _ h => h.elim fun _ h => h.elim fun _ h =>
    h.elim fun _ h => h.elim fun _ h => h.elim fun _ h => h.elim fun _ h =>
    h.elim fun _ h => h.elim fun _ h => h.elim fun _ h => h.elim fun _ h =>
    h.elim fun _ h => h.elim fun _ h => h.elim fun _ h => h.elim fun _ h => h.2.2.2.1

/-- A sort transition has the exact old queried model and assignment,
and yields a genuine compiled child state on an actual domain expansion. -/
theoremₛ sl_actual_transition_decode_l
    {te tr tv tn tc tx tw ts AllInd AllRel s q m root p a P As D J R Vind Vrel t r}
    (view : SL_stateview_d s q m root p a P As)
    (hm : SL_modelcode_d m D J R Vind Vrel)
    (transition : SLBisimTransition slActualExpandSchema
      (slExpandEnv te tr tv tn tc tx tw ts AllInd AllRel) s p a t r) :
    ∃ child X c New D1 m1 Vind1 Vrel1 b P1 As1,
      SL_b_code_d ts p X child ∧ Rd_entry_d X c AllRel ∧ SL_config_range_d Z c New ∧
      SL_domain_expand_d I D New D1 ∧ SL_modelcode_d m1 D1 J R Vind1 Vrel1 ∧
      SL_active_registry_d Z D1 AllInd AllRel Vind1 Vrel1 ∧
      SL_compile_d Z te tr tv tn tc tx tw ts m1 child t ∧
      SL_stateview_d t r m1 child child b P1 As1 ∧ M.MemberSubset a b ∧
      ∃ z, Rd_entry_d X z b := by
  obtain_dep ⟨q0,e,e',hq0,he,he',htrans⟩ := transition
  obtain_dep ⟨s0,q1,t0,r0,m0,root0,p0,a0,P0,As0,m1,child,b,P1,As1,
    D0,J0,R0,Vi0,Vr0,D1,Vi1,Vr1,X,c,New,he0,he0',hc0,hc1,view0,view1,
    code,hm0,hm1,act0,act1,hX,hNew,hex,sub,chosen⟩ :=
    (slActualExpand_read_l Z te tr tv tn tc tx tw ts AllInd AllRel e e').mp htrans
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M he he0
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M he' he0'
  have eqQ := I.unique (sl_view_query_pair_l view) hq0
  subst q0
  obtain ⟨em,er,ep,ea,eP,eAs⟩ := sl_stateview_unique_l view view0
  subst m0; subst root0; subst p0; subst a0; subst P0; subst As0
  obtain ⟨eD,eJ,eR,eVi,eVr⟩ := sl_modelcode_unique_l hm hm0
  subst D0; subst J0; subst R0; subst Vi0; subst Vr0
  exact ⟨child,X,c,New,D1,m1,Vi1,Vr1,b,P1,As1,code,hX,hNew,hex,hm1,act1,hc1,view1,sub,chosen⟩

/-- A selected query node of a compiled old state's ordinary support
is itself a fully legal source root (with all sort descendants). -/
theoremₛ sl_world_query_legal_l (C : SLImageContext Z)
    {s q s' q'} (w : SLWorldPair Z C s q s' q') :
    M.mem w.p C.U ∧ SL_legal_raw_d Z C.ω C.μ C.te C.tr C.tv C.tn C.tc C.tx C.tw C.ts C.L w.p := by
  obtain_dep ⟨_,Hull,N,hHull,hroot,support,hp⟩ := sl_compiled_view_node_l Z w.comp w.view
  obtain_dep ⟨N0,hN0,hr0,hclosed0,hlegal⟩ := sl_legal_full_support_l Z C.hU w.rootU w.legal
  obtain_dep ⟨_,_,_,min⟩ := sl_ordinary_support_global_l Z hHull hroot support
  have sub := min N0 hr0 (fun p hp q hq => hclosed0 p hp q (Or.inl hq))
  exact ⟨hN0 w.p (sub w.p hp),N0,sub w.p hp,hclosed0,hlegal⟩

theoremₛ sl_sort_child_image_l (C : SLImageContext Z)
    {s q s' q'} (w : SLWorldPair Z C s q s' q')
    {X child c} (code : SL_b_code_d C.ts w.p X child) (hX : Rd_entry_d X c C.AllRel) :
    ∃ X' child', SL_b_code_d C.ts w.p' X' child' ∧ Rd_entry_d X X' C.H ∧
      Rd_entry_d child child' C.j ∧ Rd_entry_d X' c C.AllRel' ∧
      M.mem child C.U ∧ SL_legal_raw_d Z C.ω C.μ C.te C.tr C.tv C.tn C.tc C.tx C.tw C.ts C.L child := by
  obtain_dep ⟨hpU,hlegal⟩ := sl_world_query_legal_l Z C w
  obtain_dep ⟨B,hpB,closed,ln⟩ := hlegal
  have hXL := (ln w.p hpB).1.2.2.2.2.2 X child code
  have hcB := closed w.p hpB child (Or.inr ⟨X,code⟩)
  obtain_dep ⟨v,hv,hvx⟩ := code
  have both := hvx.mem_l M C.hU (hv.mem_l M C.hU hpU).2
  obtain_dep ⟨X',_,hXX'⟩ := C.map.1.1.2.2 X (C.hUN X both.1)
  obtain_dep ⟨child',_,hcc'⟩ := C.map.1.1.2.2 child (C.hUN child both.2)
  have hH := (C.readH X X').mpr ⟨hXL,hXX'⟩
  exact ⟨X',child',sl_b_code_image_l Z C.hω C.hωN C.hN C.hm C.map C.tags.2.2.2.2.2.2.2
    w.node hXX' hcc' ⟨v,hv,hvx⟩,hH,hcc',(C.rel X X' c hH).mp hX,both.2,
    B,hcB,closed,ln⟩

theoremₛ sl_sort_child_preimage_l (C : SLImageContext Z)
    {s q s' q'} (w : SLWorldPair Z C s q s' q')
    {X' child' c} (code : SL_b_code_d C.ts w.p' X' child') (hX' : Rd_entry_d X' c C.AllRel') :
    ∃ X child, SL_b_code_d C.ts w.p X child ∧ Rd_entry_d X X' C.H ∧
      Rd_entry_d child child' C.j ∧ Rd_entry_d X c C.AllRel ∧
      M.mem child C.U ∧ SL_legal_raw_d Z C.ω C.μ C.te C.tr C.tv C.tn C.tc C.tx C.tw C.ts C.L child := by
  obtain_dep ⟨hpU,hlegal⟩ := sl_world_query_legal_l Z C w
  obtain_dep ⟨X,child,_,_,hc,hXX',hcc'⟩ :=
    sl_b_code_preimage_l Z C.hω C.hωN C.hN C.hm C.map C.tags.2.2.2.2.2.2.2 w.node code
  obtain_dep ⟨B,hpB,closed,ln⟩ := hlegal
  have hXL := (ln w.p hpB).1.2.2.2.2.2 X child hc
  have hcB := closed w.p hpB child (Or.inr ⟨X,hc⟩)
  have hH := (C.readH X X').mpr ⟨hXL,hXX'⟩
  have hcU := sl_full_child_transitive_l (tn:=C.tn) (tc:=C.tc) (tx:=C.tx) (tw:=C.tw) C.hU hpU (Or.inr ⟨X,hc⟩)
  exact ⟨X,child,hc,hH,hcc',(C.rel X X' c hH).mpr hX',hcU,B,hcB,closed,ln⟩

#print axioms sl_actual_transition_decode_l
#print axioms sl_world_query_legal_l
#print axioms sl_sort_child_image_l
#print axioms sl_sort_child_preimage_l
end YesMetaZFC.SetTheory.Internal
