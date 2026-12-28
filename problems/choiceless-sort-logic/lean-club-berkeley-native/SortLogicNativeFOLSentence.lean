import SortLogicNativeFOLClosure
import YesMetaZFC.Model.SetTheory.Internal.Isomorphism

/-! Complete semantic translation of native signed formulas to genuine
closed source sentences, including internal finite binder closure. -/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel UltraNative
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
include Z

section SentenceCode
variable {𝒞 : OrderedPairConvention} (J : 𝒞.Interpretation M)
set_predicate SL_fol_sentence_d / sl_fol_sentence_m
    (zero one te tr tn tc tx d pos neg tag V labels b F n r root) in M using J :=
  ⟪∃ G p base nb Q, SL_fol_program_d(zero,one,te,tr,tn,tc,tx,d,V,F,n,G) ∧
    Formula.satisfies_orderedPairMem_iff(r,p,G) ∧ SL_fol_closed_base_d(te,tn,tc,pos,neg,tag,V,labels,b,p,base) ∧
    Formula.satisfies_isSuccessor_iff(nb,b) ∧ SL_prefix_trace_d(zero,tx,V,base,nb,Q) ∧
    Formula.satisfies_orderedPairMem_iff(b,root,Q)⟫

set_predicate SL_fol_constraint_translate_d / sl_fol_constraint_translate_m
    (ω L zero one te tr tn tc tx d pos neg V q root) in M using J :=
  ⟪∃ a b labels tag n F r, FormulaRead_d(ω,L,q,a,b,labels,tag) ∧ Sformula_d(ω,a,n,F,r) ∧
    (Formula.satisfies_extensionalEq_iff_eq(tag,pos) ∨ Formula.satisfies_extensionalEq_iff_eq(tag,neg)) ∧
    SL_fol_sentence_d(zero,one,te,tr,tn,tc,tx,d,pos,neg,tag,V,labels,b,F,n,r,root)⟫
end SentenceCode

theoremₛ sl_fol_sentence_exists_l {ω zero one te tr tn tc tx d pos neg tag V W labels L b F n r}
    (hω : M.IsOmega ω) (hz : ∀ x, ¬M.mem x zero)
    (Vinj : M.IsSetInjectionFromTo I V ω W) (hl : M.IsSetFunctionFromTo I labels ω L)
    (hb : M.mem b ω) (hF : Sfm_d I ω n F) (hr : M.mem r n) (sign : tag=pos ∨ tag=neg) :
    ∃ root, SL_fol_sentence_d I zero one te tr tn tc tx d pos neg tag V labels b F n r root := by
  obtain_dep ⟨G,hG⟩ := sl_fol_program_exists_l Z (zero:=zero) (one:=one) (te:=te) (tr:=tr) (tn:=tn) (tc:=tc) (tx:=tx) (d:=d) Vinj.1 hF
  obtain_dep ⟨p,hp⟩ := (hG.1.2.2 r).mp hr
  obtain_dep ⟨base,A,h,hbase,hA,hinj⟩ := sl_fol_closed_base_exists_l Z (te:=te) (tn:=tn) (tc:=tc) (pos:=pos) (neg:=neg) (p:=p)
    Vinj hl ((hω.isOrdinal (ZF.modelsKP Z)).transitive b hb) sign
  obtain_dep ⟨nb,Q,root,hs,trace,entry⟩ := sl_prefix_trace_exists_l Z (tx:=tx) (base:=base) hω hz Vinj.1 hb
  exact ⟨root,G,p,base,nb,Q,hG,hp,hbase,hs,trace,entry⟩

/-- Every well-formed signed native constraint has an actual closed
source formula realization. -/
theoremₛ sl_fol_constraint_translate_exists_l {ω L zero one te tr tn tc tx d pos neg V W q a b labels tag}
    (hω : M.IsOmega ω) (hz : ∀ x, ¬M.mem x zero) (Vinj : M.IsSetInjectionFromTo I V ω W)
    (read : FormulaRead_d I ω L q a b labels tag) (sign : tag=pos ∨ tag=neg) :
    ∃ root, SL_fol_constraint_translate_d I ω L zero one te tr tn tc tx d pos neg V q root := by
  have read₀ := read
  obtain ⟨z,p,n,F,r,cd,hnum,hA,hBound,hb,hl,hpref⟩ := read₀
  obtain_dep ⟨root,hroot⟩ := sl_fol_sentence_exists_l Z hω hz Vinj hl hb hA.2.1 hA.2.2 sign
  exact ⟨root,a,b,labels,tag,n,F,r,read,hA,sign,hroot⟩

/-- Exact source truth at any real Tarski table of the translated
closed sentence. The actual FOL program and actual finite closure
are both instantiated rather than assumed semantically correct. -/
theoremₛ sl_fol_sentence_table_read_l
    {ω zero one te tr tv tn tc tx tw ts d pos neg tag V W labels L b F n r root f X R0 E
      D C R Vind Vrel Nodes As K rk Neg Con Ex WF Q Base SortNodes P VMap WMap SortVar SortChild At T a}
    (hω : M.IsOmega ω) (hz : ∀ x, ¬M.mem x zero) (tags : List.Nodup [te,tr,tv,tn,tc,tx,tw,ts])
    (hne : zero≠one) (hpn : pos≠neg)
    (Vinj : M.IsSetInjectionFromTo I V ω W) (hl : M.IsSetFunctionFromTo I labels ω L)
    (hb : M.mem b ω) (hF : Sfm_d I ω n F) (hr : M.mem r n) (bound : Sbound_d I F b)
    (translation : SL_fol_sentence_d I zero one te tr tn tc tx d pos neg tag V labels b F n r root)
    (hC : M.IsSetFunctionFromTo I C L X) (hE : M.IsFunctionSpace I E ω X)
    (hf : M.mem f E) (rec : Fseq_recode_d I C labels f)
    (perm : ∀ i u, Rd_entry_d i u V → ∀ z, SL_value_d I D Vind Vrel u z ↔ M.mem z X)
    (disj : ∀ u z w, Rd_entry_d u z C → ¬ SL_value_d I D Vind Vrel u w)
    (relRead : ∀ t x y, M.mem x X → M.mem y X → SL_two_tuple_d I zero one t x y →
      (Rd_entry_d d t R ↔ Rd_entry_d x y R0))
    (syn : RankedWFTruth.Syntax_d I Nodes K rk Neg Con Ex WF)
    (parse : SL_parse_tables_d tn tc tx tw ts Nodes Neg Con Ex WF VMap WMap SortVar SortChild SortNodes)
    (tables : SL_compiled_tables_d Z te tr tv D C R Vind Vrel Nodes As P VMap WMap Q Base)
    (hAt : ∀ p a, M.mem p Nodes → M.mem a As → ¬M.mem p SortNodes →
      (Rd_entry_d p a At ↔ SL_atom_d I te tr tv C R p a))
    (truth : RankedWFTruth.Truth_d I Nodes At As T Neg Con Ex WF Q)
    (rootN : M.mem root Nodes) (ha : M.mem a As) :
    Rd_entry_d root a T ↔ SL_fol_sign_truth_d I pos neg tag X R0 E F n r f := by
  obtain ⟨G,p,base,nb,G',program,hp,hbase,hs,trace,hroot⟩ := translation
  obtain_dep ⟨H,hH⟩ := seval_exists_l I Z X R0 E F hF.2.1.1
  have rowTruth := sl_fol_program_truth_bound_l Z hω tags hne Vinj hF bound program hE hH perm hC.1 disj relRead syn parse tables hAt truth
  have baseTruth (baseN : M.mem base Nodes) a (ha : M.mem a As) :=
    sl_fol_closed_base_truth_l Z tags hpn Vinj hl ((hω.isOrdinal (ZF.modelsKP Z)).transitive b hb) hC hE hf rec perm disj hbase hp (rowTruth r hr) syn parse tables hAt truth baseN ha
  have prefixTruth := sl_fol_prefix_truth_l Z hω hz hb hs tags Vinj ((hE f).mp hf) perm trace syn parse tables hAt truth baseTruth
  have h := prefixTruth b hs.predecessor_mem root hroot rootN a ha
  exact h.trans ⟨And.right,fun h => ⟨fun i hi no => (no hi).elim,h⟩⟩

/-- Internal FOL sentence satisfaction is exactly source satisfaction
at every fixed finite level of sort logic. The source variable registry
and actual interpretation of the designated binary symbol are retained. -/
theoremₛ sl_fol_sentence_state_read_l (level : Nat)
    {ω zero one te tr tv tn tc tx tw ts d pos neg tag V W labels L b F n r root f X R0 E
      AllInd AllRel model D C R Vind Vrel s q a P As}
    (hω : M.IsOmega ω) (hz : ∀ x, ¬M.mem x zero) (tags : List.Nodup [te,tr,tv,tn,tc,tx,tw,ts])
    (hne : zero≠one) (hpn : pos≠neg)
    (Vinj : M.IsSetInjectionFromTo I V ω W) (hl : M.IsSetFunctionFromTo I labels ω L)
    (hb : M.mem b ω) (hF : Sfm_d I ω n F) (hr : M.mem r n) (bound : Sbound_d I F b)
    (translation : SL_fol_sentence_d I zero one te tr tn tc tx d pos neg tag V labels b F n r root)
    (hC : M.IsSetFunctionFromTo I C L X) (hE : M.IsFunctionSpace I E ω X) (hf : M.mem f E)
    (rec : Fseq_recode_d I C labels f)
    (perm : ∀ i u, Rd_entry_d i u V → ∀ z, SL_value_d I D Vind Vrel u z ↔ M.mem z X)
    (disj : ∀ u z w, Rd_entry_d u z C → ¬ SL_value_d I D Vind Vrel u w)
    (relRead : ∀ t x y, M.mem x X → M.mem y X → SL_two_tuple_d I zero one t x y →
      (Rd_entry_d d t R ↔ Rd_entry_d x y R0))
    (mdl : SL_modelcode_d model D C R Vind Vrel)
    (comp : SL_compile_d Z te tr tv tn tc tx tw ts model root s)
    (view : SL_stateview_d s q model root root a P As) :
    (slSortSatSchema slActualExpandSchema level).denote
      (slExpandEnv te tr tv tn tc tx tw ts AllInd AllRel) s q ↔ SL_fol_sign_truth_d I pos neg tag X R0 E F n r f := by
  obtain ⟨payload,data,D0,C0,R00,Vi0,Vr0,U,Nodes,As0,K,rk,Neg,Con,Ex,WF,Q,Base,SortNodes,
    P0,VMap,WMap,SortVar,SortChild,hp,hpay,mdl0,state,trans,rootU,support,hK,syn,parse,tables⟩ := comp
  obtain ⟨eD,eC,eR,eVi,eVr⟩ := sl_modelcode_unique_l mdl mdl0
  subst D0; subst C0; subst R00; subst Vi0; subst Vr0
  obtain ⟨p',d',Nodes',K',rk',Neg',Con',Ex',WF',Q',Base',Sort',VM',WM',SV',SC',hp',pay',state',query,rootN,ha⟩ := view
  obtain ⟨eN,eAs,eK,erk,eNeg,eCon,eEx,eWF,eQ,eB,eSort⟩ := sl_state_unique_l state state'
  subst Nodes'; subst As0; subst K'; subst rk'; subst Neg'; subst Con'; subst Ex'; subst WF'; subst Q'; subst Base'; subst Sort'
  let ρ := slExpandEnv te tr tv tn tc tx tw ts AllInd AllRel
  let lower : Option (BinarySchema 10) := match level with
    | 0 => none
    | k'+1 => some (slSortSatSchema slActualExpandSchema k')
  have semEq : slSortSatSchema slActualExpandSchema level = slLevelSchema slActualExpandSchema lower := by
    cases level <;> rfl
  rw [semEq]
  obtain_dep ⟨At,T,hAt,atom,truth⟩ := sl_level_truth_exists_l Z slActualExpandSchema lower ρ
    (s:=s) (Base:=Base) (SortNodes:=SortNodes) (As:=As) (Q:=Q) hK syn
  have hOrd p a (hp : M.mem p Nodes) (ha : M.mem a As) (no : ¬M.mem p SortNodes) :
      Rd_entry_d p a At ↔ SL_atom_d I te tr tv C R p a := by
    rw [atom p a]
    simp only [hp,ha,true_and]
    have leaf : SLAtomSem slActualExpandSchema lower ρ s Base SortNodes p a ↔ Rd_entry_d p a Base := by
      cases lower <;> simp [SLAtomSem,no]
    exact leaf.trans ((tables.2.2.2.2.2 p a).trans ⟨fun h => h.2.2,fun h => ⟨hp,ha,h⟩⟩)
  have read := sl_level_truth_read_l Z slActualExpandSchema lower ρ state query rootN ha hK syn hAt atom truth
  exact read.trans (sl_fol_sentence_table_read_l Z hω hz tags hne hpn Vinj hl hb hF hr bound translation hC hE hf rec perm disj relRead syn parse tables hOrd truth rootN ha)

theoremₛ sl_fol_sentence_actual_sat_l (level : Nat)
    {ω zero one te tr tv tn tc tx tw ts d pos neg tag V W labels L b F n r root f X R0 E
      AllInd AllRel model S D DomSets C R Vi Vr Vind Vrel Conf}
    (hω : M.IsOmega ω) (hz : ∀ x, ¬M.mem x zero) (tags : List.Nodup [te,tr,tv,tn,tc,tx,tw,ts])
    (hne : zero≠one) (hpn : pos≠neg)
    (Vinj : M.IsSetInjectionFromTo I V ω W) (hl : M.IsSetFunctionFromTo I labels ω L)
    (hb : M.mem b ω) (hF : Sfm_d I ω n F) (hr : M.mem r n) (bound : Sbound_d I F b)
    (translation : SL_fol_sentence_d I zero one te tr tn tc tx d pos neg tag V labels b F n r root)
    (hC : M.IsSetFunctionFromTo I C L X) (hE : M.IsFunctionSpace I E ω X) (hf : M.mem f E)
    (rec : Fseq_recode_d I C labels f)
    (perm : ∀ i u, Rd_entry_d i u V → ∀ z, SL_value_d I D Vind Vrel u z ↔ M.mem z X)
    (disj : ∀ u z w, Rd_entry_d u z C → ¬ SL_value_d I D Vind Vrel u w)
    (relRead : ∀ t x y, M.mem x X → M.mem y X → SL_two_tuple_d I zero one t x y →
      (Rd_entry_d d t R ↔ Rd_entry_d x y R0))
    (mdl : SL_modelcode_d model D C R Vind Vrel)
    (hD : M.IsSetFunctionFromTo I D S DomSets) (hi : M.IsSetFunctionFromTo I Vind Vi S)
    (hR : M.IsSetFunctionFromTo I Vrel Vr Conf)
    (hConf : ∀ c, M.mem c Conf → ∃ n, M.mem n ω ∧ M.IsSetFunctionFromTo I c n S) :
    SLActualSat Z level te tr tv tn tc tx tw ts AllInd AllRel model root ↔ SL_fol_sign_truth_d I pos neg tag X R0 E F n r f := by
  constructor
  · rintro ⟨s,q,a,P,As,comp,view,empty,sat⟩
    exact (sl_fol_sentence_state_read_l Z level hω hz tags hne hpn Vinj hl hb hF hr bound translation hC hE hf rec perm disj relRead mdl comp view).mp sat
  · intro h
    obtain_dep ⟨s,q,a,P,As,comp,view,empty⟩ := sl_actual_sentence_query_exists_l Z
      (te:=te) (tr:=tr) (tv:=tv) (tn:=tn) (tc:=tc) (tx:=tx) (tw:=tw) (ts:=ts) (root:=root) hω mdl hD hi hR hConf
    exact ⟨s,q,a,P,As,comp,view,empty,
      (sl_fol_sentence_state_read_l Z level hω hz tags hne hpn Vinj hl hb hF hr bound translation hC hE hf rec perm disj relRead mdl comp view).mpr h⟩

#print axioms sl_fol_constraint_translate_exists_l
#print axioms sl_fol_sentence_actual_sat_l

/-- The ordinary signed source formula is invariant under the actual
relation-type isomorphism. This directly bridges the signed native
constraint (with potentially nonstandard formula code) to a real
source sort-logic sentence, evaluated on any isomorphic carrier. -/
theoremₛ sl_fol_constraint_actual_iso_l (level : Nat)
    {ω L zero one te tr tv tn tc tx tw ts d pos neg V W q root
      AllInd AllRel model S D DomSets C R Vi Vr Vind Vrel Conf X E0 sort N B c h g}
    (hω : M.IsOmega ω) (hz : ∀ x, ¬M.mem x zero) (tags : List.Nodup [te,tr,tv,tn,tc,tx,tw,ts])
    (hne : zero≠one) (hpn : pos≠neg) (Vinj : M.IsSetInjectionFromTo I V ω W)
    (transl : SL_fol_constraint_translate_d I ω L zero one te tr tn tc tx d pos neg V q root)
    (graph : SL_designated_graph_d I zero one D R sort d X E0)
    (iso : SL_graph_iso_d I X E0 N B h) (hM : Smdl_d I c N B)
    (hC : M.IsSetFunctionFromTo I C L X) (hg : M.IsSetFunctionFromTo I g L N)
    (recode : Fseq_recode_d I h C g)
    (perm : ∀ i u, Rd_entry_d i u V → ∀ z, SL_value_d I D Vind Vrel u z ↔ M.mem z X)
    (disj : ∀ u z w, Rd_entry_d u z C → ¬ SL_value_d I D Vind Vrel u w)
    (mdl : SL_modelcode_d model D C R Vind Vrel)
    (hD : M.IsSetFunctionFromTo I D S DomSets) (hi : M.IsSetFunctionFromTo I Vind Vi S)
    (hR : M.IsSetFunctionFromTo I Vrel Vr Conf)
    (hConf : ∀ c, M.mem c Conf → ∃ n, M.mem n ω ∧ M.IsSetFunctionFromTo I c n S) :
    SLActualSat Z level te tr tv tn tc tx tw ts AllInd AllRel model root ↔ SignedSat_d I ω L c g pos neg q := by
  obtain ⟨a,b,labels,tag,n,F,r,read,hA,sign,translation⟩ := transl
  have read₀ := read
  obtain ⟨z,p,n',F',r',cd,hnum,hA',bound',hb,hl,hpref⟩ := read₀
  obtain ⟨rfl,rfl,rfl⟩ := sformula_unique_l I Z.1 hA' hA
  obtain_dep ⟨f,hf,recf⟩ := ZF.fseq_compose_l I Z hC hl
  obtain_dep ⟨v,hv,recv⟩ := ZF.fseq_compose_l I Z hg hl
  obtain_dep ⟨w,hw,recw⟩ := ZF.fseq_compose_l I Z iso.1.1.1 hf
  have e := recode_assoc I Z.1 recode recf recv recw
  subst w
  have match₀ : Smap_assign_d I ω h f v := by
    intro i hi x y hfx hxy
    exact (recw.2 i y).mpr ⟨x,hfx,hxy⟩
  obtainₛ E,hE := ⟪ω ⟶ X⟫ using I
  obtainₛ K,hK := ⟪ω ⟶ N⟫ using I
  have hfE := (hE f).mpr hf
  have hvK := (hK v).mpr hv
  have source := sl_fol_sentence_actual_sat_l Z level (AllInd:=AllInd) (AllRel:=AllRel) hω hz tags hne hpn Vinj hl hb hA.2.1 hA.2.2 bound' translation
    hC hE hfE recf perm disj (fun _t _x _y hx hy ht => sl_designated_graph_read_l Z graph hx hy ht) mdl hD hi hR hConf
  have isoTruth := smap_row_l I Z iso.1 iso.2 hE hK hA.2.1 hA.2.2 f v hfE hvK match₀
  have dec := satisfies_decode_l I Z.1 (f:=v) hM hA hK
  have relTruth : Ssat_d I X E0 E F' n' r' f ↔ Satisfies_d I ω c a v := isoTruth.trans dec.symm
  have native := cb_signed_sat_l Z (pos:=pos) (neg:=neg) hω hM hg read recv
  exact source.trans ((or_congr (and_congr_right fun _ => relTruth)
    (and_congr_right fun _ => not_congr relTruth)).trans native.symm)

#print axioms sl_fol_constraint_actual_iso_l
end YesMetaZFC.SetTheory.Internal
