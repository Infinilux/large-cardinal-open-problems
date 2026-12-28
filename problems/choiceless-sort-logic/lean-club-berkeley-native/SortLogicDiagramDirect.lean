import SortLogicOrdinaryLegal

/-! Direct membership and inequality constraints of the native diagram
are actual ordinary source atoms/negated equality, with exact truth
transport through the designated relation isomorphism. -/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel UltraNative
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
include Z

section Codes
variable {𝒞 : OrderedPairConvention} (J : 𝒞.Interpretation M)
set_predicate SL_direct_translate_d / sl_direct_translate_m (L zero one te tr tn d mt nt q root) in M using J :=
  ⟪(∃ x∈L, ∃ y∈L, DirectCode_d(q,mt,x,y) ∧ ∃ f, SL_two_tuple_d(zero,one,f,x,y) ∧
    RankedRelationalTruth.BinTag_d(tr,root,d,f)) ∨
    (∃ x∈L, ∃ y∈L, DirectCode_d(q,nt,x,y) ∧ ∃ e, RankedRelationalTruth.BinTag_d(te,e,x,y) ∧
      OrderedPairConvention.Interpretation.satisfies_code_iff(root,tn,e))⟫
end Codes

theoremₛ sl_direct_translate_exists_l {L zero one te tr tn d mt nt q}
    (h : (∃ x, M.mem x L ∧ ∃ y, M.mem y L ∧ DirectCode_d I q mt x y) ∨
      (∃ x, M.mem x L ∧ ∃ y, M.mem y L ∧ DirectCode_d I q nt x y)) :
    ∃ root, SL_direct_translate_d I L zero one te tr tn d mt nt q root := by
  rcases h with ⟨x,hx,y,hy,hq⟩|⟨x,hx,y,hy,hq⟩
  · obtain_dep ⟨f,hf⟩ := sl_two_tuple_exists_l Z zero one x y
    obtain_dep ⟨w,hw⟩ := I.total d f
    obtain_dep ⟨root,hr⟩ := I.total tr w
    exact ⟨root,Or.inl ⟨x,hx,y,hy,hq,f,hf,w,hw,hr⟩⟩
  · obtain_dep ⟨w,hw⟩ := I.total x y
    obtain_dep ⟨e,he⟩ := I.total te w
    obtain_dep ⟨root,hr⟩ := I.total tn e
    exact ⟨root,Or.inr ⟨x,hx,y,hy,hq,e,⟨w,hw,he⟩,hr⟩⟩

theoremₛ sl_direct_translate_valid_l {ω L zero one te tr tn d pos neg mt nt q root}
    (transl : SL_direct_translate_d I L zero one te tr tn d mt nt q root) : Valid_d I ω L pos neg mt nt q := by
  rcases transl with ⟨x,hx,y,hy,hq,_⟩|⟨x,hx,y,hy,hq,_⟩
  · exact Or.inr (Or.inl ⟨x,hx,y,hy,hq⟩)
  · exact Or.inr (Or.inr ⟨x,hx,y,hy,hq⟩)

theoremₛ sl_direct_translate_legal_l {ω μ L Lall zero one two te tr tv tn tc tx tw ts d mt nt q root}
    (tags : List.Nodup [te,tr,tv,tn,tc,tx,tw,ts]) (hne : zero≠one)
    (hMem : ∀ i, M.mem i two ↔ i=zero ∨ i=one) (h2ω : M.mem two ω)
    (dL : M.mem d Lall) (hL : M.MemberSubset L Lall)
    (transl : SL_direct_translate_d I L zero one te tr tn d mt nt q root) :
    SL_legal_raw_d Z ω μ te tr tv tn tc tx tw ts Lall root := by
  rcases transl with ⟨x,hx,y,hy,hq,f,hf,hcode⟩|⟨x,hx,y,hy,hq,e,he,hcode⟩
  · exact sl_legal_rel_l Z tags hcode dL h2ω (sl_two_tuple_function_l Z hne hMem hf (hL x hx) (hL y hy))
  · exact sl_legal_neg_l Z tags hcode (sl_legal_eq_l Z tags he (hL x hx) (hL y hy))

/-- The actual truth of a direct membership or inequality in a source
Tarski table agrees with the native constraint on the prescribed
transitive membership domain via its genuine graph isomorphism. -/
theoremₛ sl_direct_table_iso_l {ω L zero one te tr tv tn tc tx tw ts d pos neg mt nt q root c
    D C R Vind Vrel X E0 sort N B h g Nodes As K rk Neg Con Ex WF Q Base SortNodes P VMap WMap SortVar SortChild At T a}
    (tags : List.Nodup [te,tr,tv,tn,tc,tx,tw,ts]) (hne : zero≠one)
    (sg : TagsDistinct_d pos neg mt nt)
    (transl : SL_direct_translate_d I L zero one te tr tn d mt nt q root)
    (graph : SL_designated_graph_d I zero one D R sort d X E0)
    (iso : SL_graph_iso_d I X E0 N B h)
    (base : ∀ x y, Rd_entry_d x y B ↔ M.mem x N ∧ M.mem y N ∧ M.mem x y)
    (hC : M.IsSetFunctionFromTo I C L X) (hg : M.IsSetFunctionFromTo I g L N) (rec : Fseq_recode_d I h C g)
    (disj : ∀ u z w, Rd_entry_d u z C → ¬ SL_value_d I D Vind Vrel u w)
    (syn : RankedWFTruth.Syntax_d I Nodes K rk Neg Con Ex WF)
    (parse : SL_parse_tables_d tn tc tx tw ts Nodes Neg Con Ex WF VMap WMap SortVar SortChild SortNodes)
    (tables : SL_compiled_tables_d Z te tr tv D C R Vind Vrel Nodes As P VMap WMap Q Base)
    (hAt : ∀ p a, M.mem p Nodes → M.mem a As → ¬M.mem p SortNodes →
      (Rd_entry_d p a At ↔ SL_atom_d I te tr tv C R p a))
    (truth : RankedWFTruth.Truth_d I Nodes At As T Neg Con Ex WF Q)
    (rootN : M.mem root Nodes) (ha : M.mem a As) :
    Rd_entry_d root a T ↔ ConstraintSat_d I ω L c g pos neg mt nt q := by
  obtain ⟨readAtom,readNeg,_,_⟩ := sl_ordinal_constructor_read_l Z tags parse hAt truth
  have ne₁ : te≠tr := fun h => (by decide : (0:Nat)≠1) (tags.eq_of_getElem_eq (i:=0) (j:=1) (by simp) (by simp) h)
  have ne₂ : te≠tv := fun h => (by decide : (0:Nat)≠2) (tags.eq_of_getElem_eq (i:=0) (j:=2) (by simp) (by simp) h)
  have ne₃ : tr≠tv := fun h => (by decide : (1:Nat)≠2) (tags.eq_of_getElem_eq (i:=1) (j:=2) (by simp) (by simp) h)
  have aff := ((tables.2.2.1 a).mp ha).1
  have forbid u z w (hCz : M.PairMember I u z C) (haW : M.PairMember I u w a) : False := by
    obtain_dep ⟨c0,hc0,hca⟩ := haW
    have p : Rd_entry_d u w P := ⟨c0,hc0,((tables.2.2.1 a).mp ha).2 c0 hca⟩
    exact disj u z w hCz ((tables.2.1 u w).mp p)
  have point l (hl : M.mem l L) : ∃ x, M.mem x X ∧ Rd_entry_d l x C ∧ ∃ y, M.mem y N ∧ Rd_entry_d x y h ∧ Rd_entry_d l y g := by
    obtain_dep ⟨x,hx,hcx⟩ := hC.2.2 l hl
    obtain_dep ⟨y,hy,hyx⟩ := iso.1.1.1.2.2 x hx
    exact ⟨x,hx,hcx,y,hy,hyx,(rec.2 l y).mpr ⟨x,hcx,hyx⟩⟩
  rcases transl with ⟨l,hl,r,hr,hcode,args,hargs,hroot⟩|⟨l,hl,r,hr,hcode,e,he,hroot⟩
  · obtain_dep ⟨x,hx,hcx,x',hx',hxx',hgx⟩ := point l hl
    obtain_dep ⟨y,hy,hcy,y',hy',hyy',hgy⟩ := point r hr
    obtain_dep ⟨t,ht⟩ := sl_two_tuple_exists_l Z zero one x y
    have rargs := sl_two_args_read_l Z hne hC.1 aff forbid hargs (Or.inl hcx) (Or.inl hcy) ht
    have hroot₀ := hroot
    obtain ⟨w,_,outer⟩ := hroot₀
    have src := (readAtom root a w tr rootN ha outer (Or.inr (Or.inl rfl))).trans
      ((sl_relation_atom_l I Z ⟨ne₁.symm,ne₃⟩ hroot rargs).trans (sl_designated_graph_read_l Z graph hx hy ht))
    have mem := (iso.2 x y x' y' hxx' hyy').trans ((base x' y').trans ⟨fun h => h.2.2,fun h => ⟨hx',hy',h⟩⟩)
    exact (src.trans mem).trans (pure_mem_constraint I sg hg.1 hcode hgx hgy).symm
  · obtain_dep ⟨x,hx,hcx,x',hx',hxx',hgx⟩ := point l hl
    obtain_dep ⟨y,hy,hcy,y',hy',hyy',hgy⟩ := point r hr
    obtain_dep ⟨j,_,hj⟩ := syn.1.2.2 root rootN
    have eN := ((syn.2 root rootN j hj).1 e ((parse.1 root e).mpr ⟨rootN,hroot⟩)).1
    have he₀ := he
    obtain ⟨w,_,outer⟩ := he₀
    have src := (readAtom e a w te eN ha outer (Or.inl rfl)).trans
      (sl_equality_atom_l I ⟨ne₁,ne₂⟩ hC.1 aff forbid he (Or.inl hcx) (Or.inl hcy))
    have eq : x=y ↔ x'=y' := ⟨fun e => iso.1.1.1.1.2 y x' y' (e ▸ hxx') hyy',
      fun e => iso.1.1.2 x y y' (e ▸ hxx') hyy'⟩
    exact (readNeg root a e rootN ha hroot).trans ((not_congr (src.trans eq)).trans
      (pure_ne_constraint I sg hg.1 hcode hgx hgy).symm)

/-- State wrapper for the actual source satisfaction schema. -/
theoremₛ sl_direct_state_iso_l (level : Nat)
    {ω L zero one te tr tv tn tc tx tw ts d pos neg mt nt q root c
      AllInd AllRel model D C R Vind Vrel X E0 sort N B h g s query a P As}
    (tags : List.Nodup [te,tr,tv,tn,tc,tx,tw,ts]) (hne : zero≠one) (sg : TagsDistinct_d pos neg mt nt)
    (transl : SL_direct_translate_d I L zero one te tr tn d mt nt q root)
    (graph : SL_designated_graph_d I zero one D R sort d X E0)
    (iso : SL_graph_iso_d I X E0 N B h)
    (base : ∀ x y, Rd_entry_d x y B ↔ M.mem x N ∧ M.mem y N ∧ M.mem x y)
    (hC : M.IsSetFunctionFromTo I C L X) (hg : M.IsSetFunctionFromTo I g L N) (rec : Fseq_recode_d I h C g)
    (disj : ∀ u z w, Rd_entry_d u z C → ¬ SL_value_d I D Vind Vrel u w)
    (mdl : SL_modelcode_d model D C R Vind Vrel)
    (comp : SL_compile_d Z te tr tv tn tc tx tw ts model root s)
    (view : SL_stateview_d s query model root root a P As) :
    (slSortSatSchema slActualExpandSchema level).denote
      (slExpandEnv te tr tv tn tc tx tw ts AllInd AllRel) s query ↔ ConstraintSat_d I ω L c g pos neg mt nt q := by
  obtain ⟨payload,data,D0,C0,R00,Vi0,Vr0,U,Nodes,As0,K,rk,Neg,Con,Ex,WF,Q,Base,SortNodes,
    P0,VMap,WMap,SortVar,SortChild,hp,hpay,mdl0,state,trans,rootU,support,hK,syn,parse,tables⟩ := comp
  obtain ⟨eD,eC,eR,eVi,eVr⟩ := sl_modelcode_unique_l mdl mdl0
  subst D0; subst C0; subst R00; subst Vi0; subst Vr0
  obtain ⟨p',d',Nodes',K',rk',Neg',Con',Ex',WF',Q',Base',Sort',VM',WM',SV',SC',hp',pay',state',qry,rootN,ha⟩ := view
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
  exact (sl_level_truth_read_l Z slActualExpandSchema lower ρ state qry rootN ha hK syn hAt atom truth).trans
    (sl_direct_table_iso_l Z tags hne sg transl graph iso base hC hg rec disj syn parse tables hOrd truth rootN ha)

theoremₛ sl_direct_actual_iso_l (level : Nat)
    {ω L zero one te tr tv tn tc tx tw ts d pos neg mt nt q root c
      AllInd AllRel model S D DomSets C R Vi Vr Vind Vrel Conf X E0 sort N B h g}
    (hω : M.IsOmega ω) (tags : List.Nodup [te,tr,tv,tn,tc,tx,tw,ts]) (hne : zero≠one) (sg : TagsDistinct_d pos neg mt nt)
    (transl : SL_direct_translate_d I L zero one te tr tn d mt nt q root)
    (graph : SL_designated_graph_d I zero one D R sort d X E0)
    (iso : SL_graph_iso_d I X E0 N B h)
    (base : ∀ x y, Rd_entry_d x y B ↔ M.mem x N ∧ M.mem y N ∧ M.mem x y)
    (hC : M.IsSetFunctionFromTo I C L X) (hg : M.IsSetFunctionFromTo I g L N) (rec : Fseq_recode_d I h C g)
    (disj : ∀ u z w, Rd_entry_d u z C → ¬ SL_value_d I D Vind Vrel u w)
    (mdl : SL_modelcode_d model D C R Vind Vrel)
    (hD : M.IsSetFunctionFromTo I D S DomSets) (hi : M.IsSetFunctionFromTo I Vind Vi S)
    (hR : M.IsSetFunctionFromTo I Vrel Vr Conf)
    (hConf : ∀ c, M.mem c Conf → ∃ n, M.mem n ω ∧ M.IsSetFunctionFromTo I c n S) :
    SLActualSat Z level te tr tv tn tc tx tw ts AllInd AllRel model root ↔ ConstraintSat_d I ω L c g pos neg mt nt q := by
  constructor
  · rintro ⟨s,q',a,P,As,comp,view,empty,sat⟩
    exact (sl_direct_state_iso_l Z level tags hne sg transl graph iso base hC hg rec disj mdl comp view).mp sat
  · intro hsat
    obtain_dep ⟨s,q',a,P,As,comp,view,empty⟩ := sl_actual_sentence_query_exists_l Z
      (te:=te) (tr:=tr) (tv:=tv) (tn:=tn) (tc:=tc) (tx:=tx) (tw:=tw) (ts:=ts) (root:=root) hω mdl hD hi hR hConf
    exact ⟨s,q',a,P,As,comp,view,empty,(sl_direct_state_iso_l Z level tags hne sg transl graph iso base hC hg rec disj mdl comp view).mpr hsat⟩

#print axioms sl_direct_actual_iso_l
end YesMetaZFC.SetTheory.Internal
