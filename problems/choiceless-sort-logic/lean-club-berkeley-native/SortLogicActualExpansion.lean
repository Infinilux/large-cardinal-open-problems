import SortLogicActiveRegistry
import ClubBerkeleyBadFamilies

/-!
Actual unbounded new-sort transition, not a free predicate parameter.
The newly introduced labels are exactly the range of the bound
relation variable's finite configuration. Its domain sets are
arbitrary nonempty sets, the previous domain map and vocabulary
interpretation are preserved, and the old assignment is extended to
a typed assignment giving the bound relation variable an actual value.
Both endpoint states are produced by the concrete state compiler.
-/
namespace YesMetaZFC.SetTheory.Internal
open Definitional Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
include Z

set_predicate SL_stateview_d / sl_stateview_m (s q model root p a P As) in M using Z.1 :=
  ⟪∃ payload data N K rk Neg Con Ex WF Q Base SortNodes VMap WMap SortVar SortChild,
    kpair0_sat_l(s,payload,data) ∧ SL_payload_d(payload,model,root,P,VMap,WMap,SortVar,SortChild) ∧
    SL_state_d(s,N,As,K,rk,Neg,Con,Ex,WF,Q,Base,SortNodes) ∧
    kpair0_sat_l(q,p,a) ∧ p∈N ∧ a∈As⟫

set_predicate SL_config_range_d / sl_config_range_m (c New) in M using I :=
  ⟪∀ s, s∈New ↔ ∃ i, Formula.satisfies_orderedPairMem_iff(i,s,c)⟫

set_predicate SL_actual_expand_d / sl_actual_expand_m
    (te tr tv tn tc tx tw ts AllInd AllRel e e') in M using I, Z.1, Z :=
  ⟪∃ s q s' q' model root p a P As model' child b P' As'
      D J R Vind Vrel D' Vind' Vrel' X c New,
    kpair0_sat_l(e,s,q) ∧ kpair0_sat_l(e',s',q') ∧
    SL_compile_d(te,tr,tv,tn,tc,tx,tw,ts,model,root,s) ∧
    SL_compile_d(te,tr,tv,tn,tc,tx,tw,ts,model',child,s') ∧
    SL_stateview_d(s,q,model,root,p,a,P,As) ∧
    SL_stateview_d(s',q',model',child,child,b,P',As') ∧
    SL_b_code_d(ts,p,X,child) ∧
    SL_modelcode_d(model,D,J,R,Vind,Vrel) ∧ SL_modelcode_d(model',D',J,R,Vind',Vrel') ∧
    SL_active_registry_d(D,AllInd,AllRel,Vind,Vrel) ∧
    SL_active_registry_d(D',AllInd,AllRel,Vind',Vrel') ∧
    rd_entry0_sat_l(X,c,AllRel) ∧ SL_config_range_d(c,New) ∧
    SL_domain_expand_d(D,New,D') ∧ a⊆b ∧ ∃ z, rd_entry0_sat_l(X,z,b)⟫

/- Model codes retain their exact native domains, interpretations,
and active registries. -/
omit Z in theoremₛ sl_modelcode_unique_l
    {m D J R Vind Vrel D' J' R' Vind' Vrel' : M.Domain}
    (h : SL_modelcode_d m D J R Vind Vrel)
    (h' : SL_modelcode_d m D' J' R' Vind' Vrel') :
    D=D' ∧ J=J' ∧ R=R' ∧ Vind=Vind' ∧ Vrel=Vrel' := by
  obtain_dep ⟨a,b,c,ha,hb,hc,hd⟩ := h
  obtain_dep ⟨a',b',c',ha',hb',hc',hd'⟩ := h'
  obtain ⟨eD,ea⟩ := kpair_injective_l M ha ha'
  subst a'
  obtain ⟨eJ,eb⟩ := kpair_injective_l M hb hb'
  subst b'
  obtain ⟨eR,ec⟩ := kpair_injective_l M hc hc'
  subst c'
  obtain ⟨eI,eV⟩ := kpair_injective_l M hd hd'
  exact ⟨eD,eJ,eR,eI,eV⟩

/-- Any compiled state really has its root in its support; every
well-typed assignment is a legitimate query at that root. -/
theoremₛ sl_compiled_root_query_l
    {te tr tv tn tc tx tw ts model root s D J R Vind Vrel a}
    (hc : SL_compile_d Z te tr tv tn tc tx tw ts model root s)
    (hm : SL_modelcode_d model D J R Vind Vrel)
    (ha : M.IsSetFunction I a)
    (valid : ∀ v z, M.PairMember I v z a → SL_value_d I D Vind Vrel v z) :
    ∃ q P As, KPair_d M q root a ∧ SL_stateview_d s q model root root a P As := by
  obtain_dep ⟨payload,data,D0,J0,R0,Vi0,Vr0,U,N,As,K,rk,Neg,Con,Ex,WF,Q,Base,SortNodes,
    P,VMap,WMap,SortVar,SortChild,hp,hpayload,hmodel,hstate,hU,hroot,support,hK,hSyn,parse,tables⟩ := hc
  obtain ⟨eD,eJ,eR,eVi,eVr⟩ := sl_modelcode_unique_l hmodel hm
  subst D0; subst J0; subst R0; subst Vi0; subst Vr0
  have hn : M.mem root N := (support root).mpr ⟨hroot,fun _ _ hr _ => hr⟩
  have hsub : M.MemberSubset a P := by
    intro x hx
    obtain_dep ⟨v,z,code⟩ := ha.1 x hx
    obtain_dep ⟨x',code',hx'⟩ := (tables.2.1 v z).mpr (valid v z ⟨x,code,hx⟩)
    exact (I.unique code' code) ▸ hx'
  have haAs := (tables.2.2.1 a).mpr ⟨ha,hsub⟩
  obtain_dep ⟨q,hq⟩ := I.total root a
  exact ⟨q,P,As,hq,payload,data,N,K,rk,Neg,Con,Ex,WF,Q,Base,SortNodes,VMap,WMap,SortVar,SortChild,
    hp,hpayload,hstate,hq,hn,haAs⟩

/-- Every legal choice of expanded domains and typed extending
assignment gives a genuine transition. Thus the transition relation
does not quantify over a restricted sample of enlarged structures. -/
theoremₛ sl_actual_expansion_exists_l
    {ω te tr tv tn tc tx tw ts AllInd AllRel AllVi AllVr AllSorts AllConf
      e s q model root p a P As D J R Vind Vrel X c New child D' S' DomSets' Vind' Vrel' Vi' Vr' Conf' b}
    (hω : M.IsOmega ω)
    (he : KPair_d M e s q)
    (hc : SL_compile_d Z te tr tv tn tc tx tw ts model root s)
    (view : SL_stateview_d s q model root p a P As)
    (code : SL_b_code_d ts p X child)
    (hm : SL_modelcode_d model D J R Vind Vrel)
    (old : SL_active_registry_d Z D AllInd AllRel Vind Vrel)
    (hX : Rd_entry_d X c AllRel) (hNew : SL_config_range_d Z c New)
    (expand : SL_domain_expand_d I D New D')
    (hD' : M.IsSetFunctionFromTo I D' S' DomSets')
    (_hI : M.IsSetFunctionFromTo I AllInd AllVi AllSorts)
    (_hR : M.IsSetFunctionFromTo I AllRel AllVr AllConf)
    (_hConf : ∀ c, M.mem c AllConf → ∃ n, M.mem n ω ∧ M.IsSetFunctionFromTo I c n AllSorts)
    (new : SL_active_registry_d Z D' AllInd AllRel Vind' Vrel')
    (hi' : M.IsSetFunctionFromTo I Vind' Vi' S')
    (hr' : M.IsSetFunctionFromTo I Vrel' Vr' Conf')
    (hConf' : ∀ c, M.mem c Conf' → ∃ n, M.mem n ω ∧ M.IsSetFunctionFromTo I c n S')
    (hb : M.IsSetFunction I b) (hExtends : M.MemberSubset a b)
    (legal : ∀ v z, Rd_entry_d v z b → SL_value_d I D' Vind' Vrel' v z)
    (chosen : ∃ z, Rd_entry_d X z b) :
    ∃ e' s' q', KPair_d M e' s' q' ∧ SL_actual_expand_d Z
      te tr tv tn tc tx tw ts AllInd AllRel e e' := by
  obtain_dep ⟨model',hm'⟩ := sl_modelcode_exists_l Z D' J R Vind' Vrel'
  obtain_dep ⟨s',hc'⟩ := sl_compile_exists_l Z hω (root:=child)
    (te:=te) (tr:=tr) (tv:=tv) (tn:=tn) (tc:=tc) (tx:=tx) (tw:=tw) (ts:=ts)
    hm' hD' hi' hr' hConf'
  obtain_dep ⟨q',P',As',hq',view'⟩ := sl_compiled_root_query_l Z hc' hm' hb legal
  obtain_dep ⟨e',he'⟩ := I.total s' q'
  exact ⟨e',s',q',he',s,q,s',q',model,root,p,a,P,As,model',child,b,P',As',
    D,J,R,Vind,Vrel,D',Vind',Vrel',X,c,New,he,he',hc,hc',view,view',code,hm,hm',
    old,new,hX,hNew,expand,hExtends,chosen⟩

/-- A concrete first-order schema for the actual unbounded sort
transition. The fixed tags and global variable registries are parameters. -/
noncomputable def slActualExpandSchema : BinarySchema 10 where
  code := closedₛ (sl_actual_expand_m (.bound 11) (.bound 10) (.bound 9) (.bound 8)
    (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)

def slExpandEnv (te tr tv tn tc tx tw ts AllInd AllRel : M.Domain) : Env M 10 :=
  (((((((((⟨fun _ => te,fun _ => te⟩ : Env M 1).push tr).push tv).push tn).push tc).push tx).push tw).push ts).push AllInd).push AllRel

theoremₛ slActualExpand_read_l
    (te tr tv tn tc tx tw ts AllInd AllRel e e' : M.Domain) :
    slActualExpandSchema.denote (slExpandEnv te tr tv tn tc tx tw ts AllInd AllRel) e e' ↔
    SL_actual_expand_d Z te tr tv tn tc tx tw ts AllInd AllRel e e' := by
  simp only [slActualExpandSchema,schema_read,sl_actual_expand_sat_l Z,slExpandEnv]
  rfl

#print axioms sl_compiled_root_query_l
#print axioms sl_actual_expansion_exists_l
#print axioms slActualExpand_read_l
end YesMetaZFC.SetTheory.Internal
