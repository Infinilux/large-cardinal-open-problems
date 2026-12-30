import SortLogicReverseVocabulary

/-! Actual source models and exact constant transport for the ordinal
fragment. The local models are obtained on the original set N, with
the given constant function and the genuine membership relation. Every
other model of the fixed type gives a genuine reduct isomorphism and
constant assignment in N. -/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
include Z

set_predicate SL_same_d / sl_same_m (x y) in M using Z.1 :=
  ⟪Formula.satisfies_extensionalEq_iff_eq(x,y)⟫

structure SLReverseModelData {ω zero one two P} (v : SLReverseVocabData Z ω zero one two P)
    (N B A : M.Domain) where
  m : M.Domain
  D : M.Domain
  J : M.Domain
  R : M.Domain
  X : M.Domain
  E : M.Domain
  h : M.Domain
  g : M.Domain
  DomSets : M.Domain
  type : SL_full_modeltype_d Z ω zero one zero P N B v.τ A
  context : SL_contextmodel_d A m v.AI zero
  mdl : SL_modelcode_d m D J R v.AI zero
  graph : SL_designated_graph_d I zero one D R zero P X E
  iso : SL_graph_iso_d I X E N B h
  Jfun : M.IsSetFunctionFromTo I J P X
  gfun : M.IsSetFunctionFromTo I g P N
  recode : Fseq_recode_d I h J g
  domains : M.IsSetFunctionFromTo I D v.S DomSets
  hInd : M.IsSetFunctionFromTo I v.AI v.W v.S
  hRel : M.IsSetFunctionFromTo I zero zero zero
  hConf : ∀ c, M.mem c zero → ∃ n, M.mem n ω ∧ M.IsSetFunctionFromTo I c n v.S
  perm : ∀ u, M.mem u v.W → ∀ z, SL_value_d I D v.AI zero u z ↔ M.mem z X
  disj : ∀ u z w, Rd_entry_d u z J → ¬ SL_value_d I D v.AI zero u w

/-- A single actual sort has exactly the declared variables available.
The value set of each is the entire actual domain. -/
theoremₛ sl_reverse_model_value_l {ω zero one two P}
    (v : SLReverseVocabData Z ω zero one two P) {D X}
    (hD : M.IsSetFunction I D) (hX : Rd_entry_d zero X D) (u z : M.Domain) :
    SL_value_d I D v.AI zero u z ↔ M.mem u v.W ∧ M.mem z X := by
  constructor
  · rintro (⟨s,B,hu,hB,hz⟩|⟨c,hc,_⟩)
    · obtain ⟨hw,hs⟩ := (v.readAI u s).mp hu
      subst s
      exact ⟨hw,(hD.2 zero B X hB hX) ▸ hz⟩
    · obtain ⟨q,_,hq⟩ := hc
      exact (v.empty q hq).elim
  · rintro ⟨hu,hz⟩
    exact Or.inl ⟨zero,X,(v.readAI u zero).mpr ⟨hu,rfl⟩,hX,hz⟩

/-- The recorded individual-variable map is genuinely a function into
the singleton sort set. -/
theoremₛ sl_reverse_var_function_l {ω zero one two P} (v : SLReverseVocabData Z ω zero one two P) :
    M.IsSetFunctionFromTo I v.AI v.W v.S := by
  have f := v.frame.2.2.2.2.2.2.1
  exact ⟨f.1,f.2.1,fun u hu => ⟨zero,(v.hS zero).mpr rfl,(v.readAI u zero).mpr ⟨hu,rfl⟩⟩⟩

/-- From full native type, recover all concrete model data used by the
ordinary and ordinal syntax bridges. -/
theoremₛ sl_reverse_model_read_l {ω zero one two P N B A}
    (v : SLReverseVocabData Z ω zero one two P)
    (h : SL_full_modeltype_d Z ω zero one zero P N B v.τ A) :
    Nonempty (SLReverseModelData Z v N B A) := by
  have htype := h
  obtain_dep ⟨L,S,Vi,Vr,Conf,AI,AR,CL,CT,RL,RT,RC,FL,FA,m,D,J,R,Vind,Vrel,hvocab,_,ctx,mdl,
    _,dom,irel,rrel,active,const,_,_,type⟩ := h
  obtain ⟨eL,eS,eVi,eVr,eConf,eAI,eAR,eCL,eCT,eRL,eRT,eRC,eFL,eFA⟩ := sl_vocabcode_unique_l hvocab v.vocab
  subst L; subst S; subst Vi; subst Vr; subst Conf; subst AI; subst AR; subst CL; subst CT; subst RL; subst RT; subst RC; subst FL; subst FA
  obtain_dep ⟨m0,AI0,AR0,D0,J0,R0,Vind0,Vrel0,X,E,h,ctx0,mdl0,graph,iso⟩ := type
  obtain ⟨em,ei,er⟩ := sl_contextmodel_unique_l ctx0 ctx
  subst m0; subst AI0; subst AR0
  obtain ⟨ed,ej,eR,eVi,eVr⟩ := sl_modelcode_unique_l mdl0 mdl
  subst D0; subst J0; subst R0; subst Vind0; subst Vrel0
  have ai := sl_reverse_var_function_l Z v
  have zr := sl_empty_function_l Z (T:=zero) v.empty
  have act : SL_active_registry_d Z D v.AI zero v.AI zero := by
    constructor
    · intro u s
      exact ⟨fun h => ⟨h,X,((v.readAI u s).mp h).2.symm ▸ graph.1⟩,And.left⟩
    · intro u c
      constructor
      · intro h
        obtain ⟨q,_,hq⟩ := h
        exact (v.empty q hq).elim
      · exact And.left
  obtain ⟨ei,er⟩ := sl_active_registry_unique_l Z active act irel rrel ai.1.1 zr.1.1
  subst Vind; subst Vrel
  have hfJ : M.IsSetFunctionFromTo I J P X := by
    refine ⟨const.1,const.2.1,fun u hu => ?_⟩
    obtain_dep ⟨z,huz⟩ := (const.2.1 u).mp hu
    exact ⟨z,const.2.2 u zero X z ((v.readCT u zero).mpr ⟨hu,rfl⟩) graph.1 huz,huz⟩
  obtain_dep ⟨g,hg,rec⟩ := sl_iso_constants_exists_l Z iso hfJ
  obtain_dep ⟨DomSets,hD⟩ := sl_valid_domain_function_l Z dom
  have pv := sl_reverse_model_value_l Z v hD.1 graph.1
  refine ⟨⟨m,D,J,R,X,E,h,g,DomSets,htype,ctx,mdl,graph,iso,hfJ,hg,rec,hD,ai,zr,fun c hc => (v.empty c hc).elim,
    fun u hu z => (pv u z).trans ⟨And.right,fun hz => ⟨hu,hz⟩⟩,?_⟩⟩
  intro u z w hu hv
  exact v.disjoint u ((pv u w).mp hv).1 (hfJ.input_mem_of_pairMember hu)

/-- Every true typed two-tuple of values in the unique sort has the
specified tuple code. Only the forward direction is needed for the
construction of the relation. -/
theoremₛ sl_reverse_tuple_l {ω zero one two P D X} (v : SLReverseVocabData Z ω zero one two P)
    (hd : Rd_entry_d zero X D) {t x y} (hxy : SL_two_tuple_d I zero one t x y)
    (hx : M.mem x X) (hy : M.mem y X) : SL_tuple_d I D v.cfg t := by
  have tf := sl_two_tuple_function_l Z v.zeroOne v.twoMem hxy hx hy
  refine ⟨tf.1,fun i => ((v.cfgFun.2.1 i).symm.trans (tf.2.1 i)),?_⟩
  intro i s z hs hz
  have e := (v.hS s).mp (v.cfgFun.output_mem_of_pairMember hs)
  subst s
  exact ⟨X,hd,tf.output_mem_of_pairMember hz⟩

/-- Construct a genuinely typed source model with any prescribed native
constant function on the original set. The isomorphism is the actual
identity graph, hence preserves this prescribed function exactly. -/
theoremₛ sl_reverse_model_exists_l {ω zero one two P N B g}
    (v : SLReverseVocabData Z ω zero one two P) (hω : M.IsOmega ω)
    (nonempty : ∃ x, M.mem x N) (hBrel : M.IsSetRelation I B)
    (endpts : ∀ x y, Rd_entry_d x y B → M.mem x N ∧ M.mem y N)
    (hg : M.IsSetFunctionFromTo I g P N) :
    ∃ A, ∃ data : SLReverseModelData Z v N B A, data.g=g := by
  obtainₛ DomSets,hDomSets := ⟪{N,N}⟫
  obtain_dep ⟨D,hD,readD⟩ := ZF.exists_constantFunction Z I (source:=v.S) (target:=DomSets) ((hDomSets N).mpr (Or.inl rfl))
  have hDN := (readD zero N).mpr ⟨(v.hS zero).mpr rfl,rfl⟩
  have dom : SL_domain_valid_d Z D v.S := by
    refine ⟨hD.1,hD.2.1,?_⟩
    intro s X h
    have e := ((readD s X).mp h).2
    exact e.symm ▸ nonempty
  obtain_dep ⟨T,readT⟩ := sl_tuple_space_exists_l I Z hω hD v.cfgFun v.twoNat
  obtainₛ U,hU := ⟪v.L ∪ T⟫
  obtainₛ R,hR,readR0 := ⟪s,t∈U | SL_same_d(s,P) ∧
      ∃ x y, SL_two_tuple_d(zero,one,t,x,y) ∧ rd_entry0_sat_l(x,y,B)⟫ using I
  have readR s t : Rd_entry_d s t R ↔ s=P ∧ ∃ x y, SL_two_tuple_d I zero one t x y ∧ Rd_entry_d x y B := by
    constructor
    · intro h
      exact ((readR0 s t).mp h).2.2
    · rintro ⟨hs,x,y,ht,hxy⟩
      subst s
      obtain ⟨hx,hy⟩ := endpts x y hxy
      have tT := (readT t).mpr (sl_reverse_tuple_l Z v hDN ht hx hy)
      exact (readR0 P t).mpr ⟨(hU P).mpr (Or.inl v.relIn),(hU t).mpr (Or.inr tT),rfl,x,y,ht,hxy⟩
  have const : SL_const_valid_d Z D g v.CT P := by
    refine ⟨hg.1,hg.2.1,?_⟩
    intro s x B z hCT hDB hgz
    have e := ((readD x B).mp hDB).2
    exact e.symm ▸ hg.output_mem_of_pairMember hgz
  have rel : SL_rel_valid_d Z D R v.RT := by
    refine ⟨hR.1,?_⟩
    intro s t hr
    obtain ⟨hs,x,y,ht,hxy⟩ := (readR s t).mp hr
    subst s
    obtain ⟨hx,hy⟩ := endpts x y hxy
    exact ⟨v.cfg,(v.readRT P v.cfg).mpr ⟨rfl,rfl⟩,sl_reverse_tuple_l Z v hDN ht hx hy⟩
  have funvalid : SL_fun_valid_d Z D R v.RT zero := by
    intro s n c h _
    obtain ⟨q,_,hq⟩ := h
    exact (v.empty q hq).elim
  have ai := sl_reverse_var_function_l Z v
  have zr := sl_empty_function_l Z (T:=zero) v.empty
  have active : SL_active_registry_d Z D v.AI zero v.AI zero := by
    constructor
    · intro u s
      exact ⟨fun h => ⟨h,N,((v.readAI u s).mp h).2.symm ▸ hDN⟩,And.left⟩
    · intro u c
      constructor
      · intro h
        obtain ⟨q,_,hq⟩ := h
        exact (v.empty q hq).elim
      · exact And.left
  have graph : SL_designated_graph_d I zero one D R zero P N B := by
    refine ⟨hDN,hBrel,fun x y => ?_⟩
    constructor
    · intro h
      obtain ⟨hx,hy⟩ := endpts x y h
      obtain_dep ⟨t,ht⟩ := sl_two_tuple_exists_l Z zero one x y
      exact ⟨hx,hy,t,ht,(readR P t).mpr ⟨rfl,x,y,ht,h⟩⟩
    · rintro ⟨hx,hy,t,ht,hr⟩
      obtain ⟨_,a,b,ht',he⟩ := (readR P t).mp hr
      obtain equalX | wrongX := (ht'.2 zero x).mp ((ht.2 zero x).mpr (Or.inl ⟨rfl,rfl⟩))
      · obtain equalY | wrongY := (ht'.2 one y).mp ((ht.2 one y).mpr (Or.inr ⟨rfl,rfl⟩))
        · exact (v.zeroOne equalY.1.symm).elim
        · rw [equalX.2,wrongY.2]; exact he
      · exact (v.zeroOne wrongX.1).elim
  obtainₛ h,hh,readh := ⟪x,y∈N | SL_same_d(x,y)⟫ using I
  have iso : SL_graph_iso_d I N B N B h := by
    refine ⟨⟨⟨⟨⟨hh.1,?_⟩,?_,?_⟩,?_⟩,?_⟩,?_⟩
    · intro x y z hy hz
      exact ((readh x y).mp hy).2.2.symm.trans ((readh x z).mp hz).2.2
    · intro x
      exact ⟨fun hx => ⟨x,(readh x x).mpr ⟨hx,hx,rfl⟩⟩,fun ⟨y,hy⟩ => ((readh x y).mp hy).1⟩
    · intro x hx
      exact ⟨x,hx,(readh x x).mpr ⟨hx,hx,rfl⟩⟩
    · intro x y z hx hy
      exact ((readh x z).mp hx).2.2.trans ((readh y z).mp hy).2.2.symm
    · intro x hx
      exact ⟨x,hx,(readh x x).mpr ⟨hx,hx,rfl⟩⟩
    · intro x y u w hx hy
      rw [←((readh x u).mp hx).2.2,←((readh y w).mp hy).2.2]
  have hrec : Fseq_recode_d I h g g := by
    refine ⟨hg.1.1,fun x y => ?_⟩
    constructor
    · intro hxy
      have hy := hg.output_mem_of_pairMember hxy
      exact ⟨y,hxy,(readh y y).mpr ⟨hy,hy,rfl⟩⟩
    · rintro ⟨z,hxz,hzy⟩
      exact ((readh z y).mp hzy).2.2 ▸ hxz
  obtain_dep ⟨m,mdl⟩ := sl_modelcode_exists_l Z D g R v.AI zero
  obtain_dep ⟨A,ctx⟩ := sl_contextmodel_exists_l Z m v.AI zero
  have ty : SL_full_modeltype_d Z ω zero one zero P N B v.τ A :=
    ⟨v.L,v.S,v.W,zero,zero,v.AI,zero,P,v.CT,v.RL,v.RT,v.RC,zero,zero,m,D,g,R,v.AI,zero,
      v.vocab,v.frame,ctx,mdl,(v.hRL P).mpr rfl,dom,ai.1.1,zr.1.1,active,const,rel,funvalid,
      m,v.AI,zero,D,g,R,v.AI,zero,N,B,h,ctx,mdl,graph,iso⟩
  have pv := sl_reverse_model_value_l Z v hD.1 hDN
  refine ⟨A,⟨m,D,g,R,N,B,h,g,DomSets,ty,ctx,mdl,graph,iso,hg,hg,hrec,hD,ai,zr,
    fun c hc => (v.empty c hc).elim,fun u hu z => (pv u z).trans ⟨And.right,fun hz => ⟨hu,hz⟩⟩,?_⟩,rfl⟩
  intro u z w hu hv
  exact v.disjoint u ((pv u w).mp hv).1 (hg.input_mem_of_pairMember hu)

#print axioms sl_reverse_model_read_l
#print axioms sl_reverse_model_exists_l
end YesMetaZFC.SetTheory.Internal
