import SortLogicFullPullback
import ClubBerkeleyFixedParameterCompactness

/-!
The actual full typed model is pulled back along the elementary image of
its vocabulary. All original symbol and variable declarations,
constants, relations and function graphs are respected, the designated
relation's actual isomorphism type is unchanged, and actual fixed-level
sentence satisfaction transfers. No invariant about whole sort
satisfaction is assumed.
-/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
include Z

theoremₛ sl_full_model_pullback_fixed_l {ω zero one sort d Nbase Bbase te tr tv tn tc tx tw ts
    lam U N c R j μ τ τ' A A0}
    (hω : M.IsOmega ω) (hN : M.TransitiveSet N)
    (hm : Smem_d I c N R) (map : Smap_d I ω c c N N j)
    (hU : M.TransitiveSet U) (hUN : M.MemberSubset U N)
    (oLam : M.IsOrdinal lam) (hμLam : M.mem μ lam) (hμ : M.IsUncountableCardinal I ω μ)
    (fix : ∀ i, M.mem i μ → Rd_entry_d i i j)
    (indexBound : ∀ X ν g, M.MemberSubset X U → M.mem ν lam →
      M.IsSetInjectionFromTo I g X ν → M.mem g N)
    (tags : M.mem te ω ∧ M.mem tr ω ∧ M.mem tv ω ∧ M.mem tn ω ∧
      M.mem tc ω ∧ M.mem tx ω ∧ M.mem tw ω ∧ M.mem ts ω)
    (diff : tx≠tw) (hdf : Rd_entry_d d d j)
    (hτ : Rd_entry_d τ τ' j)
    (source : SL_full_modeltype_d Z ω zero one sort d Nbase Bbase τ A0)
    (target : SL_full_modeltype_d Z ω zero one sort d Nbase Bbase τ' A) :
    ∃ B L S Vi Vr Conf AllInd AllRel CL CT RL RT RConf FL FA,
      SL_full_modeltype_d Z ω zero one sort d Nbase Bbase τ B ∧
      SL_vocabcode_d τ L S Vi Vr Conf AllInd AllRel CL CT RL RT RConf FL FA ∧
      ∀ (k : Nat) φ φ', M.mem φ U →
        SL_legal_raw_d Z ω μ te tr tv tn tc tx tw ts L φ → Rd_entry_d φ φ' j →
        (slContextSatSchema k).denote (slContextEnv te tr tv tn tc tx tw ts) A φ' →
        (slContextSatSchema k).denote (slContextEnv te tr tv tn tc tx tw ts) B φ := by
  obtain_dep ⟨L,S,Vi,Vr,Conf,AI,AR,CL,CT,RL,RT,RC,FL,FA,_,_,_,_,_,_,hvocab,hframe,
    _,_,hdRL,_,_,_,_,_,_,_,_⟩ := source
  obtain_dep ⟨L',S',Vi',Vr',Conf',AI',AR',CL',CT',RL',RT',RC',FL',FA',m',D,J',Rav',VInd',VRel',
    hvocab',frame',context',hm',hdRL',dom',hIrel',hRrel',active',const',rel',fun',type'⟩ := target
  have sourceFrame := hframe
  obtain_dep ⟨hS,hVi,hVr,hCL,hRL,hFL,ai,ar,ct,rt,fa,conf,rconf,_,_,_,_⟩ := hframe
  obtain_dep ⟨hS0',_,_,_,_,_,ai',ar',ct',rt',fa',conf',rconf',_,_,_,_⟩ := frame'
  have fixedω := fix ω hμ.2
  have hωN := map.1.1.input_mem_of_pairMember fixedω
  obtain_dep ⟨jL,jS,jVi,jVr,jConf,jAI,jAR,jCL,jCT,jRL,jRT,jRC,jFL,jFA⟩ :=
    sl_vocab_fields_image_l Z hω hN hm map hτ hvocab hvocab'
  have eqS := sl_sortset_image_eq_l Z hω hωN hN hm map jS hS
  subst S'
  obtain_dep ⟨H,Lpoint,hH,_,readH,_⟩ := cb_image_bijection_l Z (X:=L) map
    (fun x hx => hN L (map.1.1.input_mem_of_pairMember jL) x hx)
  have fNat i (hi : M.mem i ω) := map.natural_l Z hω hN hN hm hm hωN i hi
  have fConf x (hx : M.mem x Conf) : Rd_entry_d x x j := by
    obtain_dep ⟨n,hn,fx⟩ := conf x hx
    exact sl_config_fixed_l Z hω hωN hN hm map hn
      (hN Conf (map.1.1.input_mem_of_pairMember jConf) x hx) fx
  have fRC x (hx : M.mem x RC) : Rd_entry_d x x j := by
    obtain_dep ⟨n,hn,fx⟩ := rconf x hx
    have fx' : M.IsSetFunctionFromTo I x n ω :=
      ⟨fx.1,fx.2.1,fun i hi => by
        obtain_dep ⟨y,hy,he⟩ := fx.2.2 i hi
        exact ⟨y,hS y hy,he⟩⟩
    exact sl_config_fixed_l Z hω hωN hN hm map hn
      (hN RC (map.1.1.input_mem_of_pairMember jRC) x hx) fx'
  have ind v v' z (h : Rd_entry_d v v' H) : Rd_entry_d v z AI ↔ Rd_entry_d v' z AI' :=
    sl_fixed_range_image_l Z hω hN hm map jVi fixedω jAI ai fNat ((readH v v').mp h).2 z
  have rel v v' z (h : Rd_entry_d v v' H) : Rd_entry_d v z AR ↔ Rd_entry_d v' z AR' :=
    sl_fixed_range_image_l Z hω hN hm map jVr jConf jAR ar fConf ((readH v v').mp h).2 z
  have ctype v v' z (h : Rd_entry_d v v' H) : Rd_entry_d v z CT ↔ Rd_entry_d v' z CT' :=
    sl_fixed_range_image_l Z hω hN hm map jCL jS jCT ct (fun z hz => fNat z (hS z hz))
      ((readH v v').mp h).2 z
  have rtype v v' z (h : Rd_entry_d v v' H) : Rd_entry_d v z RT ↔ Rd_entry_d v' z RT' :=
    sl_fixed_range_image_l Z hω hN hm map jRL jRC jRT rt fRC ((readH v v').mp h).2 z
  have arity v v' z (h : Rd_entry_d v v' H) : Rd_entry_d v z FA ↔ Rd_entry_d v' z FA' :=
    sl_fixed_range_image_l Z hω hN hm map jFL fixedω jFA fa fNat ((readH v v').mp h).2 z
  obtain_dep ⟨J,hJ,rJ,readJ⟩ := sl_pullback_function_l Z hH.1 const'.1
  obtain_dep ⟨Rav,hRav,rRav,readRav⟩ := sl_pullback_relation_l Z (E':=Rav') hH.1
  obtain_dep ⟨Domains,hD⟩ := sl_valid_domain_function_l Z dom'
  obtain_dep ⟨VInd,VRel,vi,vr,conf0,act,hi,hrr,hconf0⟩ :=
    sl_active_registry_exists_l Z hω hD ai ar conf
  have cv : SL_const_valid_d Z D J CT CL := by
    refine ⟨hJ,fun v => ?_,?_⟩
    · constructor
      · intro hv
        obtain_dep ⟨v',_,hvv'⟩ := hH.1.1.2.2 v (hCL v hv)
        have hvCL' := (map.member_l I Z hω hm hm ((readH v v').mp hvv').2 jCL).mp hv
        obtain_dep ⟨z,hz⟩ := (const'.2.1 v').mp hvCL'
        exact ⟨z,(readJ v v' z hvv').mpr hz⟩
      · rintro ⟨z,hz⟩
        obtain_dep ⟨v',hvv',hz'⟩ := (rJ v z).mp hz
        exact (map.member_l I Z hω hm hm ((readH v v').mp hvv').2 jCL).mpr ((const'.2.1 v').mpr ⟨z,hz'⟩)
    · intro v s B z hvs hsB hvz
      obtain_dep ⟨v',hvv',hvz'⟩ := (rJ v z).mp hvz
      exact const'.2.2 v' s B z ((ctype v v' s hvv').mp hvs) hsB hvz'
  have rv : SL_rel_valid_d Z D Rav RT := by
    refine ⟨hRav,fun v t h => ?_⟩
    obtain_dep ⟨v',hvv',ht'⟩ := (rRav v t).mp h
    obtain_dep ⟨c,hvc,hct⟩ := rel'.2 v' t ht'
    exact ⟨c,(rtype v v' c hvv').mpr hvc,hct⟩
  have fv : SL_fun_valid_d Z D Rav RT FA := by
    intro s n c hsn hsc
    have hsL := hRL s (hFL s (fa.input_mem_of_pairMember hsn))
    obtain_dep ⟨s',_,hss'⟩ := hH.1.1.2.2 s hsL
    obtain_dep ⟨c0,hc0,hfunc⟩ := fun' s' n c ((arity s s' n hss').mp hsn) ((rtype s s' c hss').mp hsc)
    refine ⟨c0,hc0,fun u hu => ?_⟩
    obtain_dep ⟨t,ht,htrest,huq⟩ := hfunc u hu
    exact ⟨t,(readRav s s' t hss').mpr ht,htrest,fun t' ht' hrest =>
      huq t' ((readRav s s' t' hss').mp ht') hrest⟩
  obtain_dep ⟨m,hm0⟩ := sl_modelcode_exists_l Z D J Rav VInd VRel
  obtain_dep ⟨B,hcontext⟩ := sl_contextmodel_exists_l Z m AI AR
  have hdH : Rd_entry_d d d H := (readH d d).mpr ⟨hRL d hdRL,hdf⟩
  have htypeB : SL_relation_type_d Z zero one B sort d Nbase Bbase := by
    obtain_dep ⟨m0,AI0,AR0,D0,J0,R0,Vi0,Vr0,X,E,h,ctx0,hm00,graph,iso⟩ := type'
    obtain ⟨em,ei,er⟩ := sl_contextmodel_unique_l ctx0 context'
    subst m0; subst AI0; subst AR0
    obtain ⟨ed,ej,eR,eVi,eVr⟩ := sl_modelcode_unique_l hm00 hm'
    subst D0; subst J0; subst R0; subst Vi0; subst Vr0
    have graphB : SL_designated_graph_d I zero one D Rav sort d X E := by
      refine ⟨graph.1,graph.2.1,fun x y => ?_⟩
      exact (graph.2.2 x y).trans
        (and_congr_right fun _ => and_congr_right fun _ => exists_congr fun t =>
          and_congr_right fun _ => (readRav d d t hdH).symm)
    exact ⟨m,AI,AR,D,J,Rav,VInd,VRel,X,E,h,hcontext,hm0,graphB,iso⟩
  have typeB : SL_full_modeltype_d Z ω zero one sort d Nbase Bbase τ B :=
    ⟨L,S,Vi,Vr,Conf,AI,AR,CL,CT,RL,RT,RC,FL,FA,m,D,J,Rav,VInd,VRel,
      hvocab,sourceFrame,hcontext,hm0,hdRL,dom',hi.1.1, hrr.1.1,act,cv,rv,fv,htypeB⟩
  let Ctx : SLImageContext Z :=
    ⟨ω,c,N,R,j,lam,μ,U,L,L',H,te,tr,tv,tn,tc,tx,tw,ts,AI,AR,AI',AR',
      Vi,Vr,Conf,Vi',Vr',Conf',J,J',Rav,Rav',
      hω,hωN,hN,hm,map,oLam,hμLam,fix,indexBound,hU,hUN,tags,diff,jL,hH.1.2,hH.1.1.1,readH,
      ind,rel,readJ,readRav,ai,ar,ai',ar',conf,conf',hVi,hVr⟩
  refine ⟨B,L,S,Vi,Vr,Conf,AI,AR,CL,CT,RL,RT,RC,FL,FA,typeB,hvocab,fun k φ φ' hφ leg hjφ hsat => ?_⟩
  obtain_dep ⟨m0,AI0,AR0,ctx,truth⟩ := (sl_context_sat_read_l Z k te tr tv tn tc tx tw ts A φ').mp hsat
  obtain ⟨em,ei,er⟩ := sl_contextmodel_unique_l ctx context'
  subst m0; subst AI0; subst AR0
  have modelTruth := sl_initial_sentence_pullback_l Z Ctx k hm0 hm' act active' hD hi hrr hconf0 hφ hjφ leg truth
  exact (sl_context_sat_read_l Z k te tr tv tn tc tx tw ts B φ).mpr ⟨m,AI,AR,hcontext,modelTruth⟩

#print axioms sl_full_model_pullback_fixed_l
end YesMetaZFC.SetTheory.Internal
