import ClubBerkeleyOrdinalSyntax
import SortLogicContextSatisfaction

/-! Native designated binary relation type, with actual set-coded
isomorphisms. The source model domain need not itself be transitive;
the isomorphism transports its interpreted constants to the prescribed
relation's domain. -/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
include Z

section Codes
variable {𝒞 : OrderedPairConvention} (J : 𝒞.Interpretation M)
set_predicate SL_designated_graph_d / sl_designated_graph_m (zero one D R sort d X E) in M using J :=
  ⟪Formula.satisfies_orderedPairMem_iff(sort,X,D) ∧ Formula.satisfies_isRelation_iff(E) ∧
    ∀ x y, Formula.satisfies_orderedPairMem_iff(x,y,E) ↔ x∈X ∧ y∈X ∧
      ∃ t, SL_two_tuple_d(zero,one,t,x,y) ∧ Formula.satisfies_orderedPairMem_iff(d,t,R)⟫
set_predicate SL_graph_iso_d / sl_graph_iso_m (X E N B h) in M using J :=
  ⟪Formula.satisfies_isBijectionFromTo_iff(h,X,N) ∧ ∀ x y u w,
    Formula.satisfies_orderedPairMem_iff(x,u,h) → Formula.satisfies_orderedPairMem_iff(y,w,h) →
    (Formula.satisfies_orderedPairMem_iff(x,y,E) ↔ Formula.satisfies_orderedPairMem_iff(u,w,B))⟫
end Codes

set_predicate SL_relation_type_d / sl_relation_type_m (zero one A sort d N B) in M using I, Z.1 :=
  ⟪∃ m AllInd AllRel D C R Vind Vrel X E h,
    SL_contextmodel_d(A,m,AllInd,AllRel) ∧ SL_modelcode_d(m,D,C,R,Vind,Vrel) ∧
    SL_designated_graph_d(zero,one,D,R,sort,d,X,E) ∧ SL_graph_iso_d(X,E,N,B,h)⟫

/-- The actual binary reduct is a genuine set graph obtained by
Separation of the square of the designated sort domain. -/
theoremₛ sl_designated_graph_exists_l {zero one D R sort d X}
    (hX : Rd_entry_d sort X D) : ∃ E, SL_designated_graph_d I zero one D R sort d X E := by
  obtainₛ E,hE,read := ⟪x,y∈X | ∃ t, SL_two_tuple_d(zero,one,t,x,y) ∧ Formula.satisfies_orderedPairMem_iff(d,t,R)⟫ using I
  exact ⟨E,hX,hE.1,fun x y => read x y⟩

/-- A concrete two-argument tuple evaluates exactly in the designated
binary reduct, not in an unspecified auxiliary relation. -/
theoremₛ sl_designated_graph_read_l {zero one D R sort d X E t x y}
    (hE : SL_designated_graph_d I zero one D R sort d X E)
    (hx : M.mem x X) (hy : M.mem y X) (ht : SL_two_tuple_d I zero one t x y) :
    Rd_entry_d d t R ↔ Rd_entry_d x y E := by
  constructor
  · intro h
    exact (hE.2.2 x y).mpr ⟨hx,hy,t,ht,h⟩
  · intro h
    obtain ⟨_,_,u,hu,hr⟩ := (hE.2.2 x y).mp h
    exact (sl_two_tuple_unique_l Z ht hu).symm ▸ hr

/-- Transporting interpretations of any set of constant labels uses
actual composition, with a genuine function to the original domain. -/
theoremₛ sl_iso_constants_exists_l {X E N B h L C}
    (iso : SL_graph_iso_d I X E N B h) (hC : M.IsSetFunctionFromTo I C L X) :
    ∃ g, M.IsSetFunctionFromTo I g L N ∧ Fseq_recode_d I h C g :=
  ZF.fseq_compose_l I Z iso.1.1.1 hC

/-- The ordinary ordinal clause on an arbitrary actual source reduct
is transported exactly by the relation-type isomorphism. No assertion
that the source model itself is transitive is used. -/
theoremₛ sl_iso_ordinal_clause_l {X E N B h L C g β}
    (iso : SL_graph_iso_d I X E N B h) (hn : M.TransitiveSet N)
    (base : ∀ x y, Rd_entry_d x y B ↔ M.mem x N ∧ M.mem y N ∧ M.mem x y)
    (hC : M.IsSetFunctionFromTo I C L X) (_hβ : M.mem β L)
    (rec : Fseq_recode_d I h C g) :
    (∃ x, Rd_entry_d β x C ∧ ∀ y, M.mem y X → Rd_entry_d y x E → ∃ α, M.mem α β ∧ Rd_entry_d α y C) ↔
      CB_ord_clause_d I g β := by
  constructor
  · rintro ⟨x,hx,upper⟩
    have hxX := hC.output_mem_of_pairMember hx
    obtain_dep ⟨x',hx'N,hxmap⟩ := iso.1.1.1.2.2 x hxX
    refine ⟨x',(rec.2 β x').mpr ⟨x,hx,hxmap⟩,?_⟩
    intro z hz
    have hzN := hn x' hx'N z hz
    obtain_dep ⟨y,hyX,hymap⟩ := iso.1.2 z hzN
    have hrel := (iso.2 y x z x' hymap hxmap).mpr ((base z x').mpr ⟨hzN,hx'N,hz⟩)
    obtain ⟨α,hα,hαy⟩ := upper y hyX hrel
    exact ⟨α,hα,(rec.2 α z).mpr ⟨y,hαy,hymap⟩⟩
  · rintro ⟨x',hx',upper⟩
    obtain ⟨x,hx,hxmap⟩ := (rec.2 β x').mp hx'
    refine ⟨x,hx,?_⟩
    intro y hyX hrel
    obtain_dep ⟨z,hzN,hymap⟩ := iso.1.1.1.2.2 y hyX
    have hz := ((base z x').mp ((iso.2 y x z x' hymap hxmap).mp hrel)).2.2
    obtain ⟨α,hα,hαz⟩ := upper z hz
    obtain ⟨y',hαy',hy'map⟩ := (rec.2 α z).mp hαz
    have eq := iso.1.1.2 y' y z hy'map hymap
    exact ⟨α,hα,eq ▸ hαy'⟩

#print axioms sl_designated_graph_exists_l
#print axioms sl_iso_ordinal_clause_l

/-! The ordinal evaluation is specialized to arbitrary designated graphs
rather than requiring the source carrier to be transitive. -/
theoremₛ sl_ord_chi_graph_table_read_l {zero one te tr tv tn tc tx tw ts v d β root D J R Vind Vrel
    Nodes As K rk Neg Con Ex WF Q Base SortNodes P VMap WMap SortVar SortChild At T a L X E}
    (code : SL_ord_chi_d I zero one te tr tn tc tx v d β root)
    (tags : List.Nodup [te,tr,tv,tn,tc,tx,tw,ts]) (hne : zero≠one)
    (hJ : M.IsSetFunctionFromTo I J L X) (hβL : M.mem β L)
    (predL : M.MemberSubset β L)
    (perm : ∀ z, SL_value_d I D Vind Vrel v z ↔ M.mem z X)
    (disj : ∀ u z w, Rd_entry_d u z J → ¬SL_value_d I D Vind Vrel u w)
    (relRead : ∀ t x y, M.mem x X → M.mem y X → SL_two_tuple_d I zero one t x y →
      (Rd_entry_d d t R ↔ Rd_entry_d x y E))
    (syn : RankedWFTruth.Syntax_d I Nodes K rk Neg Con Ex WF)
    (parse : SL_parse_tables_d tn tc tx tw ts Nodes Neg Con Ex WF VMap WMap SortVar SortChild SortNodes)
    (tables : SL_compiled_tables_d Z te tr tv D J R Vind Vrel Nodes As P VMap WMap Q Base)
    (hAt : ∀ p a, M.mem p Nodes → M.mem a As → ¬M.mem p SortNodes →
      (Rd_entry_d p a At ↔ SL_atom_d I te tr tv J R p a))
    (truth : RankedWFTruth.Truth_d I Nodes At As T Neg Con Ex WF Q)
    (rootN : M.mem root Nodes) (ha : M.mem a As) :
    Rd_entry_d root a T ↔ (∃ x, Rd_entry_d β x J ∧ ∀ y, M.mem y X → Rd_entry_d y x E → ∃ α, M.mem α β ∧ Rd_entry_d α y J) := by
  classical
  obtain ⟨args,rel,A,big,B,both,ex,hargs,hrel,hA,hbig,hB,hboth,hex,hroot⟩ := code
  obtain ⟨readAtom,readNeg,readCon,readEx⟩ := sl_ordinal_constructor_read_l Z tags parse hAt truth
  obtain ⟨rNeg,rCon,rEx,rWF,rV,rWM,rSV,rSC,rSort⟩ := parse
  have negChild p q (hp : M.mem p Nodes) (hc : KPair_d M p tn q) : M.mem q Nodes := by
    obtain_dep ⟨i,_,hpi⟩ := syn.1.2.2 p hp
    exact ((syn.2 p hp i hpi).1 q ((rNeg p q).mpr ⟨hp,hc⟩)).1
  have conChild p C q (hp : M.mem p Nodes) (hc : KPair_d M p tc C) (hq : M.mem q C) : M.mem q Nodes := by
    obtain_dep ⟨i,_,hpi⟩ := syn.1.2.2 p hp
    exact ((syn.2 p hp i hpi).2.1 C ((rCon p C).mpr ⟨hp,hc⟩) q hq).1
  have exN := negChild root ex rootN hroot
  have hex' : SL_b_code_d tx ex v both := by
    obtain ⟨w,h₁,h₂⟩ := hex
    exact ⟨w,h₂,h₁⟩
  have readBinary {tag p v q} (h : SL_b_code_d tag p v q) : RankedRelationalTruth.BinTag_d I tag p v q := by
    obtain ⟨w,h₁,h₂⟩ := h
    exact ⟨w,h₂,h₁⟩
  have bothN : M.mem both Nodes := by
    obtain_dep ⟨i,_,hpi⟩ := syn.1.2.2 ex exN
    exact ((syn.2 ex exN i hpi).2.2.1 both ((rEx ex both).mpr ⟨exN,v,hex'⟩)).1
  have relN := conChild both B rel bothN hboth ((hB rel).mpr (Or.inl rfl))
  have bigN := conChild both B big bothN hboth ((hB big).mpr (Or.inr rfl))
  have nte_tr : te≠tr := fun h => (by decide : (0:Nat)≠1) (tags.eq_of_getElem_eq (i:=0) (j:=1) (by simp) (by simp) h)
  have nte_tv : te≠tv := fun h => (by decide : (0:Nat)≠2) (tags.eq_of_getElem_eq (i:=0) (j:=2) (by simp) (by simp) h)
  have ntr_tv : tr≠tv := fun h => (by decide : (1:Nat)≠2) (tags.eq_of_getElem_eq (i:=1) (j:=2) (by simp) (by simp) h)
  have ntx_tw : tx≠tw := fun h => (by decide : (5:Nat)≠6) (tags.eq_of_getElem_eq (i:=5) (j:=6) (by simp) (by simp) h)
  have noWF : ∀ w, ¬Rd_entry_d ex w WMap := by
    intro w hw
    obtain ⟨_,q,hcode⟩ := (rWM ex w).mp hw
    exact ntx_tw (RankedRelationalTruth.tagged_injective I hex (readBinary hcode)).1
  have queries := tables.2.2.2.1
  have values := tables.2.1
  have valid := tables.2.2.1
  have Ventry : Rd_entry_d ex v VMap := (rV ex v).mpr ⟨exN,both,hex'⟩
  obtain_dep ⟨x,hx,gx⟩ := hJ.2.2 β hβL
  have access b (hb : M.mem b As) :
      RankedWFTruth.Access_d I Q ex a b ↔ SL_update_d I P a b v := by
    rw [sl_queries_ordinary_l Z queries noWF ha hb]
    constructor
    · rintro ⟨w,hw,cl⟩
      obtain ⟨_,q,hq⟩ := (rV ex w).mp hw
      have e := (RankedRelationalTruth.tagged_injective I hex (readBinary hq)).2.1
      exact e.symm ▸ cl
    · exact fun cl => ⟨v,Ventry,cl⟩
  have evalBoth b (hb : M.mem b As) z (hzX : M.mem z X) (hz : Rd_entry_d v z b) :
      Rd_entry_d both b T ↔ Rd_entry_d z x E ∧ ∀ α, M.mem α β → ¬Rd_entry_d α z J := by
    have hbfn := ((valid b).mp hb).1
    have bd u y w (hJy : M.PairMember I u y J) (hbw : M.PairMember I u w b) : False := by
      have hp : Rd_entry_d u w P := by
        obtain_dep ⟨c,hc,hcb⟩ := hbw
        exact ⟨c,hc,((valid b).mp hb).2 c hcb⟩
      exact disj u y w hJy ((values u w).mp hp)
    obtain_dep ⟨t,ht⟩ := sl_two_tuple_exists_l Z zero one z x
    have rargs := sl_two_args_read_l Z hne hJ.1 hbfn bd hargs (Or.inr hz) (Or.inl gx) ht
    have hrel0 := hrel
    obtain ⟨w,_,outer⟩ := hrel0
    have relread := (readAtom rel b w tr relN hb outer (Or.inr (Or.inl rfl))).trans
      ((sl_relation_atom_l I Z ⟨nte_tr.symm,ntr_tv⟩ hrel rargs).trans (relRead t z x hzX hx ht))
    have eqRead α (hα : M.mem α β) e (hc : RankedRelationalTruth.BinTag_d I te e v α) (eN : M.mem e Nodes) :
        Rd_entry_d e b T ↔ Rd_entry_d α z J := by
      obtain_dep ⟨y,hy,gy⟩ := hJ.2.2 α (predL α hα)
      have hc0 := hc
      obtain ⟨w,_,outer⟩ := hc0
      have h := (readAtom e b w te eN hb outer (Or.inl rfl)).trans
        (sl_equality_atom_l I ⟨nte_tr,nte_tv⟩ hJ.1 hbfn bd hc (Or.inr hz) (Or.inl gy))
      exact h.trans ⟨fun e => e.symm ▸ gy,fun h => (hJ.1.2 α y z gy h).symm⟩
    have largeRead : Rd_entry_d big b T ↔ ∀ α, M.mem α β → ¬Rd_entry_d α z J := by
      rw [readCon big b A bigN hb hbig]
      constructor
      · intro all α hα hJα
        have exCode : ∃ q, SL_neg_eq_d I te tn v α q := by
          -- The actual negated equality code can be constructed without a rank bound.
          obtain_dep ⟨u,hu⟩ := I.total v α
          obtain_dep ⟨e,he⟩ := I.total te u
          obtain_dep ⟨q,hq⟩ := I.total tn e
          exact ⟨q,e,⟨u,hu,he⟩,hq⟩
        obtain_dep ⟨q,hcode⟩ := exCode
        have hq := (hA q).mpr ⟨α,hα,hcode⟩
        have qN := conChild big A q bigN hbig hq
        obtain ⟨e,he,hneg⟩ := hcode
        have eN := negChild q e qN hneg
        exact (readNeg q b e qN hb hneg).mp (all q hq) ((eqRead α hα e he eN).mpr hJα)
      · intro all q hq
        obtain ⟨α,hα,e,he,hneg⟩ := (hA q).mp hq
        have qN := conChild big A q bigN hbig hq
        have eN := negChild q e qN hneg
        exact (readNeg q b e qN hb hneg).mpr (fun hs => all α hα ((eqRead α hα e he eN).mp hs))
    rw [readCon both b B bothN hb hboth]
    exact ⟨fun all => ⟨relread.mp (all rel ((hB rel).mpr (Or.inl rfl))),
        largeRead.mp (all big ((hB big).mpr (Or.inr rfl)))⟩,
      fun ⟨hr,hlarge⟩ q hq => ((hB q).mp hq).elim (fun e => e.symm ▸ relread.mpr hr)
        (fun e => e.symm ▸ largeRead.mpr hlarge)⟩
  have exRead : Rd_entry_d ex a T ↔ ∃ z, M.mem z X ∧ Rd_entry_d z x E ∧ ∀ α, M.mem α β → ¬Rd_entry_d α z J := by
    rw [readEx ex a v both exN ha hex]
    constructor
    · rintro ⟨b,hb,hacc,htrue⟩
      obtain ⟨_,_,z,hz,read⟩ := (access b hb).mp hacc
      have hbz := (read v z).mpr (Or.inl ⟨rfl,rfl⟩)
      have hzX := perm z |>.mp ((values v z).mp hz)
      exact ⟨z,hzX,(evalBoth b hb z hzX hbz).mp htrue⟩
    · rintro ⟨z,hzX,hz,hn⟩
      obtain_dep ⟨b,hb,upd,hbz⟩ := sl_quantifier_access I Z tables.1 valid ha ((values v z).mpr ((perm z).mpr hzX))
      exact ⟨b,hb,(access b hb).mpr upd,(evalBoth b hb z hzX hbz).mpr ⟨hz,hn⟩⟩
  rw [readNeg root a ex rootN ha hroot]
  constructor
  · intro no
    refine ⟨x,gx,?_⟩
    intro z hzX hz
    apply Classical.byContradiction
    intro n
    exact no (exRead.mpr ⟨z,hzX,hz,fun α hα h => n ⟨α,hα,h⟩⟩)
  · rintro ⟨x',gx',upper⟩ exTrue
    have eq := hJ.1.2 β x' x gx' gx
    obtain ⟨z,hzX,hz,hn⟩ := exRead.mp exTrue
    obtain ⟨α,hα,h⟩ := upper z hzX (eq.symm ▸ hz)
    exact hn α hα h

theoremₛ sl_ord_chi_graph_state_read_l (k : Nat)
    {zero one te tr tv tn tc tx tw ts AllInd AllRel v d β root model D J R Vind Vrel
      s q a P As L X E}
    (code : SL_ord_chi_d I zero one te tr tn tc tx v d β root)
    (tags : List.Nodup [te,tr,tv,tn,tc,tx,tw,ts]) (hne : zero≠one)
    (hJ : M.IsSetFunctionFromTo I J L X) (hβL : M.mem β L)
    (predL : M.MemberSubset β L)
    (perm : ∀ z, SL_value_d I D Vind Vrel v z ↔ M.mem z X)
    (disj : ∀ u z w, Rd_entry_d u z J → ¬SL_value_d I D Vind Vrel u w)
    (relRead : ∀ t x y, M.mem x X → M.mem y X → SL_two_tuple_d I zero one t x y →
      (Rd_entry_d d t R ↔ Rd_entry_d x y E))
    (mdl : SL_modelcode_d model D J R Vind Vrel)
    (comp : SL_compile_d Z te tr tv tn tc tx tw ts model root s)
    (view : SL_stateview_d s q model root root a P As) :
    (slSortSatSchema slActualExpandSchema k).denote
      (slExpandEnv te tr tv tn tc tx tw ts AllInd AllRel) s q ↔ (∃ x, Rd_entry_d β x J ∧ ∀ y, M.mem y X → Rd_entry_d y x E → ∃ α, M.mem α β ∧ Rd_entry_d α y J) := by
  obtain ⟨payload,data,D0,J0,R0,Vi0,Vr0,U,Nodes,As0,K,rk,Neg,Con,Ex,WF,Q,Base,SortNodes,
    P0,VMap,WMap,SortVar,SortChild,hp,hpay,mdl0,state,trans,rootU,support,hK,syn,parse,tables⟩ := comp
  obtain ⟨eD,eJ,eR,eVi,eVr⟩ := sl_modelcode_unique_l mdl mdl0
  subst D0; subst J0; subst R0; subst Vi0; subst Vr0
  obtain ⟨p',d',Nodes',K',rk',Neg',Con',Ex',WF',Q',Base',Sort',VM',WM',SV',SC',hp',pay',state',query,rootN,ha⟩ := view
  obtain ⟨eN,eAs,eK,erk,eNeg,eCon,eEx,eWF,eQ,eB,eSort⟩ := sl_state_unique_l state state'
  subst Nodes'; subst As0; subst K'; subst rk'; subst Neg'; subst Con'; subst Ex'; subst WF'; subst Q'; subst Base'; subst Sort'
  let ρ := slExpandEnv te tr tv tn tc tx tw ts AllInd AllRel
  let lower : Option (BinarySchema 10) := match k with
    | 0 => none
    | k'+1 => some (slSortSatSchema slActualExpandSchema k')
  have semEq : slSortSatSchema slActualExpandSchema k = slLevelSchema slActualExpandSchema lower := by
    cases k <;> rfl
  rw [semEq]
  obtain_dep ⟨At,T,hAt,atom,truth⟩ := sl_level_truth_exists_l Z slActualExpandSchema lower ρ
    (s:=s) (Base:=Base) (SortNodes:=SortNodes) (As:=As) (Q:=Q) hK syn
  have hOrd p a (hp : M.mem p Nodes) (ha : M.mem a As) (no : ¬M.mem p SortNodes) :
      Rd_entry_d p a At ↔ SL_atom_d I te tr tv J R p a := by
    rw [atom p a]
    simp only [hp,ha,true_and]
    have leaf : SLAtomSem slActualExpandSchema lower ρ s Base SortNodes p a ↔ Rd_entry_d p a Base := by
      cases lower <;> simp [SLAtomSem,no]
    exact leaf.trans ((tables.2.2.2.2.2 p a).trans ⟨fun h => h.2.2,fun h => ⟨hp,ha,h⟩⟩)
  have read := sl_level_truth_read_l Z slActualExpandSchema lower ρ state query rootN ha hK syn hAt atom truth
  exact read.trans (sl_ord_chi_graph_table_read_l Z code tags hne hJ hβL predL perm disj relRead syn parse tables hOrd truth rootN ha)

/-- For every fixed finite sort complexity n, the actual normalized
source sentence χβ is true iff the exact ordinal cut condition holds.
This is the translation bridge for the ordinal part of the reverse
compactness proof, not a postulated interpretation of a new tag. -/
theoremₛ sl_ord_chi_graph_actual_sat_l (k : Nat)
    {ω zero one te tr tv tn tc tx tw ts AllInd AllRel v d β root model S D DomSets J R Vi Vr Vind Vrel Conf L X E}
    (hω : M.IsOmega ω)
    (code : SL_ord_chi_d I zero one te tr tn tc tx v d β root)
    (tags : List.Nodup [te,tr,tv,tn,tc,tx,tw,ts]) (hne : zero≠one)
    (hJ : M.IsSetFunctionFromTo I J L X) (hβL : M.mem β L)
    (predL : M.MemberSubset β L)
    (perm : ∀ z, SL_value_d I D Vind Vrel v z ↔ M.mem z X)
    (disj : ∀ u z w, Rd_entry_d u z J → ¬SL_value_d I D Vind Vrel u w)
    (relRead : ∀ t x y, M.mem x X → M.mem y X → SL_two_tuple_d I zero one t x y →
      (Rd_entry_d d t R ↔ Rd_entry_d x y E))
    (mdl : SL_modelcode_d model D J R Vind Vrel)
    (hD : M.IsSetFunctionFromTo I D S DomSets) (hi : M.IsSetFunctionFromTo I Vind Vi S)
    (hr : M.IsSetFunctionFromTo I Vrel Vr Conf)
    (hConf : ∀ c, M.mem c Conf → ∃ n, M.mem n ω ∧ M.IsSetFunctionFromTo I c n S) :
    SLActualSat Z k te tr tv tn tc tx tw ts AllInd AllRel model root ↔ (∃ x, Rd_entry_d β x J ∧ ∀ y, M.mem y X → Rd_entry_d y x E → ∃ α, M.mem α β ∧ Rd_entry_d α y J) := by
  constructor
  · rintro ⟨s,q,a,P,As,comp,view,empty,sat⟩
    exact (sl_ord_chi_graph_state_read_l Z k code tags hne hJ hβL predL perm disj relRead mdl comp view).mp sat
  · intro h
    obtain_dep ⟨s,q,a,P,As,comp,view,empty⟩ := sl_actual_sentence_query_exists_l Z
      (te:=te) (tr:=tr) (tv:=tv) (tn:=tn) (tc:=tc) (tx:=tx) (tw:=tw) (ts:=ts) (root:=root) hω mdl hD hi hr hConf
    exact ⟨s,q,a,P,As,comp,view,empty,
      (sl_ord_chi_graph_state_read_l Z k code tags hne hJ hβL predL perm disj relRead mdl comp view).mpr h⟩

#print axioms sl_ord_chi_graph_actual_sat_l

/-- Complete source-model isomorphism bridge for the ordinal sentence.
The source model is not assumed to be a rank or transitive structure;
only its actual designated binary reduct has the specified relation type.
Its constant interpretation is composed with the internal isomorphism. -/
theoremₛ sl_ord_chi_actual_iso_l (k : Nat)
    {ω zero one te tr tv tn tc tx tw ts AllInd AllRel v d β root model S D DomSets J R Vi Vr Vind Vrel Conf L X E sort N B h g}
    (hω : M.IsOmega ω)
    (code : SL_ord_chi_d I zero one te tr tn tc tx v d β root)
    (tags : List.Nodup [te,tr,tv,tn,tc,tx,tw,ts]) (hne : zero≠one)
    (hn : M.TransitiveSet N)
    (base : ∀ x y, Rd_entry_d x y B ↔ M.mem x N ∧ M.mem y N ∧ M.mem x y)
    (graph : SL_designated_graph_d I zero one D R sort d X E)
    (iso : SL_graph_iso_d I X E N B h)
    (hJ : M.IsSetFunctionFromTo I J L X) (hβL : M.mem β L)
    (predL : M.MemberSubset β L) (rec : Fseq_recode_d I h J g)
    (perm : ∀ z, SL_value_d I D Vind Vrel v z ↔ M.mem z X)
    (disj : ∀ u z w, Rd_entry_d u z J → ¬SL_value_d I D Vind Vrel u w)
    (mdl : SL_modelcode_d model D J R Vind Vrel)
    (hD : M.IsSetFunctionFromTo I D S DomSets) (hi : M.IsSetFunctionFromTo I Vind Vi S)
    (hr : M.IsSetFunctionFromTo I Vrel Vr Conf)
    (hConf : ∀ c, M.mem c Conf → ∃ n, M.mem n ω ∧ M.IsSetFunctionFromTo I c n S) :
    SLActualSat Z k te tr tv tn tc tx tw ts AllInd AllRel model root ↔ CB_ord_clause_d I g β :=
  (sl_ord_chi_graph_actual_sat_l Z k hω code tags hne hJ hβL predL perm disj
    (fun _t _x _y hx hy ht => sl_designated_graph_read_l Z graph hx hy ht) mdl hD hi hr hConf).trans
    (sl_iso_ordinal_clause_l Z iso hn base hJ hβL rec)

#print axioms sl_ord_chi_actual_iso_l
end YesMetaZFC.SetTheory.Internal
