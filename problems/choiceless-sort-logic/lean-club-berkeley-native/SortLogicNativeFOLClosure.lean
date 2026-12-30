import SortLogicNativeFOLTranslation

/-! Truth of the actual finite binder closure of a native FOL program.
The outer prefix is recursively constructed in the object's omega.
Its semantics enforces precisely the named constant interpretation on
the original formula's internal finite support. -/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
include Z

section Codes
variable {𝒞 : OrderedPairConvention} (J : 𝒞.Interpretation M)
set_predicate SL_fol_sign_truth_d / sl_fol_sign_truth_m (pos neg tag X R E F n k f) in M using J :=
  ⟪(Formula.satisfies_extensionalEq_iff_eq(tag,pos) ∧ Ssat_d(X,R,E,F,n,k,f)) ∨
    (Formula.satisfies_extensionalEq_iff_eq(tag,neg) ∧ ¬ Ssat_d(X,R,E,F,n,k,f))⟫
set_predicate SL_fol_match_outside_d / sl_fol_match_outside_m (b i V f a) in M using J :=
  ⟪∀ j∈b, ¬j∈i → ∀ u z, Formula.satisfies_orderedPairMem_iff(j,u,V) →
    (Formula.satisfies_orderedPairMem_iff(j,z,f) ↔ Formula.satisfies_orderedPairMem_iff(u,z,a))⟫
set_predicate SL_fol_prefix_good_d / sl_fol_prefix_good_m (b V f pos neg tag X R E F n k G Nodes As T i) in M using J :=
  ⟪∀ q, Formula.satisfies_orderedPairMem_iff(i,q,G) → q∈Nodes → ∀ a∈As,
    Formula.satisfies_orderedPairMem_iff(q,a,T) ↔
      SL_fol_match_outside_d(b,i,V,f,a) ∧ SL_fol_sign_truth_d(pos,neg,tag,X,R,E,F,n,k,f)⟫
end Codes

/-- Exact truth of an equality between a bound variable label and a
constant label. A missing variable assignment is not treated as an
arbitrary value: the equality forces the intended assignment. -/
theoremₛ sl_variable_constant_eq_l {te tr tv C R p a u l z}
    (tags : te≠tr ∧ te≠tv) (hC : M.IsSetFunction I C)
    (noVarConstant : ∀ w, ¬ Rd_entry_d u w C)
    (noConstAssignment : ∀ w, ¬ Rd_entry_d l w a)
    (hcz : Rd_entry_d l z C) (code : RankedRelationalTruth.BinTag_d I te p u l) :
    SL_atom_d I te tr tv C R p a ↔ Rd_entry_d u z a := by
  constructor
  · rintro (⟨u',l',w,code',hu,hl⟩|⟨s,f,t,code',_,_⟩|⟨s,f,t,A,code',_,_,_⟩)
    · obtain ⟨_,rfl,rfl⟩ := RankedRelationalTruth.tagged_injective I code' code
      have hua := hu.resolve_left (noVarConstant w)
      have hlc := hl.resolve_right (noConstAssignment w)
      exact (hC.2 _ w z hlc hcz) ▸ hua
    · exact (tags.1 (RankedRelationalTruth.tagged_injective I code code').1).elim
    · exact (tags.2 (RankedRelationalTruth.tagged_injective I code code').1).elim
  · exact fun h => Or.inl ⟨u,l,z,code,Or.inr h,Or.inl hcz⟩

/-- Base conjunction truth is precisely the conjunction of support-match
and the original signed native truth, using the exact translated FOL row. -/
theoremₛ sl_fol_closed_base_truth_l {ω te tr tv tn tc tx tw ts pos neg tag V W labels L b p base r f
    X R0 E F n G D C R Vind Vrel Nodes As K rk Neg Con Ex WF Q Base SortNodes P VMap WMap SortVar SortChild At T a}
    (tags : List.Nodup [te,tr,tv,tn,tc,tx,tw,ts]) (hpn : pos≠neg)
    (Vinj : M.IsSetInjectionFromTo I V ω W) (hl : M.IsSetFunctionFromTo I labels ω L)
    (hb : M.MemberSubset b ω) (hC : M.IsSetFunctionFromTo I C L X)
    (hE : M.IsFunctionSpace I E ω X) (hf : M.mem f E) (rec : Fseq_recode_d I C labels f)
    (perm : ∀ i u, Rd_entry_d i u V → ∀ z, SL_value_d I D Vind Vrel u z ↔ M.mem z X)
    (disj : ∀ u z w, Rd_entry_d u z C → ¬ SL_value_d I D Vind Vrel u w)
    (code : SL_fol_closed_base_d I te tn tc pos neg tag V labels b p base)
    (hp : Rd_entry_d r p G) (good : SL_fol_good_bound_d I b V G F n X R0 E Nodes As T r)
    (syn : RankedWFTruth.Syntax_d I Nodes K rk Neg Con Ex WF)
    (parse : SL_parse_tables_d tn tc tx tw ts Nodes Neg Con Ex WF VMap WMap SortVar SortChild SortNodes)
    (tables : SL_compiled_tables_d Z te tr tv D C R Vind Vrel Nodes As P VMap WMap Q Base)
    (hAt : ∀ p a, M.mem p Nodes → M.mem a As → ¬M.mem p SortNodes →
      (Rd_entry_d p a At ↔ SL_atom_d I te tr tv C R p a))
    (truth : RankedWFTruth.Truth_d I Nodes At As T Neg Con Ex WF Q)
    (baseN : M.mem base Nodes) (ha : M.mem a As) :
    Rd_entry_d base a T ↔ SL_fol_match_bound_d I b V f a ∧ SL_fol_sign_truth_d I pos neg tag X R0 E F n r f := by
  classical
  obtain ⟨A,q,B,hA,hq,hB,hbase⟩ := code
  obtain ⟨readAtom,readNeg,readCon,_⟩ := sl_ordinal_constructor_read_l Z tags parse hAt truth
  obtain ⟨rNeg,rCon,rEx,rWF,rV,rWM,rSV,rSC,rSort⟩ := parse
  have negChild p q (hp : M.mem p Nodes) (hc : KPair_d M p tn q) : M.mem q Nodes := by
    obtain_dep ⟨j,_,hpj⟩ := syn.1.2.2 p hp
    exact ((syn.2 p hp j hpj).1 q ((rNeg p q).mpr ⟨hp,hc⟩)).1
  have conChild p C0 q (hp : M.mem p Nodes) (hc : KPair_d M p tc C0) (hq : M.mem q C0) : M.mem q Nodes := by
    obtain_dep ⟨j,_,hpj⟩ := syn.1.2.2 p hp
    exact ((syn.2 p hp j hpj).2.1 C0 ((rCon p C0).mpr ⟨hp,hc⟩) q hq).1
  have qN := conChild base B q baseN hbase ((hB q).mpr (Or.inr rfl))
  have ne₁ : te≠tr := fun h => (by decide : (0:Nat)≠1) (tags.eq_of_getElem_eq (i:=0) (j:=1) (by simp) (by simp) h)
  have ne₂ : te≠tv := fun h => (by decide : (0:Nat)≠2) (tags.eq_of_getElem_eq (i:=0) (j:=2) (by simp) (by simp) h)
  have values := tables.2.1
  have valid := tables.2.2.1
  have hff := (hE f).mp hf
  have aff := ((valid a).mp ha).1
  have oneEq i (hi : M.mem i b) e (hc : SL_fol_bind_eq_d I te V labels i e) :
      ∃ u z, Rd_entry_d i u V ∧ Rd_entry_d i z f ∧ (Rd_entry_d e a T ↔ Rd_entry_d u z a) := by
    obtain ⟨u,l,hu,hl₀,he⟩ := hc
    obtain_dep ⟨z,hz,hcz⟩ := hC.2.2 l (hl.output_mem_of_pairMember hl₀)
    have hfx := (rec.2 i z).mpr ⟨l,hl₀,hcz⟩
    have noVar w (h : Rd_entry_d u w C) : False := disj u w z h ((perm i u hu z).mpr hz)
    have noConst w (h : Rd_entry_d l w a) : False := by
      obtain_dep ⟨c,hc,hca⟩ := h
      have hp : Rd_entry_d l w P := ⟨c,hc,((valid a).mp ha).2 c hca⟩
      exact disj l z w hcz ((values l w).mp hp)
    have eN := conChild base B e baseN hbase ((hB e).mpr (Or.inl (hA e |>.mpr ⟨i,hi,u,l,hu,hl₀,he⟩)))
    have he₀ := he
    obtain ⟨w,_,outer⟩ := he₀
    exact ⟨u,z,hu,hfx,(readAtom e a w te eN ha outer (Or.inl rfl)).trans
      (sl_variable_constant_eq_l Z ⟨ne₁,ne₂⟩ hC.1 noVar noConst hcz he)⟩
  have eqTruth : (∀ e, M.mem e A → Rd_entry_d e a T) ↔ SL_fol_match_bound_d I b V f a := by
    constructor
    · intro all i hi u z hu
      obtain_dep ⟨e,hcode⟩ := sl_fol_bind_eq_exists_l Z Vinj.1 hl hb hi
      obtain_dep ⟨u',z',hu',hz',he⟩ := oneEq i hi e hcode
      have eqU := Vinj.1.1.2 i u' u hu' hu
      subst u'
      have hAz := he.mp (all e ((hA e).mpr ⟨i,hi,hcode⟩))
      exact ⟨fun hz => (hff.1.2 i z' z hz' hz) ▸ hAz,
        fun hz => (aff.2 u z' z hAz hz) ▸ hz'⟩
    · intro match₀ e he
      obtain ⟨i,hi,hc⟩ := (hA e).mp he
      obtain_dep ⟨u,z,hu,hz,h⟩ := oneEq i hi e hc
      exact h.mpr ((match₀ i hi u z hu).mp hz)
  have signed (match₀ : SL_fol_match_bound_d I b V f a) :
      Rd_entry_d q a T ↔ SL_fol_sign_truth_d I pos neg tag X R0 E F n r f := by
    rcases hq with ⟨e,e'⟩|⟨e,code⟩
    · have pN : M.mem p Nodes := e'.symm ▸ qN
      have h := good p hp pN f hf a ha match₀
      change Rd_entry_d q a T ↔ (tag=pos ∧ Ssat_d I X R0 E F n r f) ∨ (tag=neg ∧ ¬Ssat_d I X R0 E F n r f)
      rw [← e']
      simp only [e,hpn,true_and,false_and,or_false]
      exact h.symm
    · have pN := negChild q p qN code
      have h := good p hp pN f hf a ha match₀
      change Rd_entry_d q a T ↔ (tag=pos ∧ Ssat_d I X R0 E F n r f) ∨ (tag=neg ∧ ¬Ssat_d I X R0 E F n r f)
      simp only [e,Ne.symm hpn,true_and,false_and,false_or]
      exact (readNeg q a p qN ha code).trans (not_congr h.symm)
  rw [readCon base a B baseN ha hbase]
  constructor
  · intro h
    have match₀ := eqTruth.mp (fun e he => h e ((hB e).mpr (Or.inl he)))
    exact ⟨match₀,(signed match₀).mp (h q ((hB q).mpr (Or.inr rfl)))⟩
  · rintro ⟨match₀,hs⟩ w hw
    rcases (hB w).mp hw with h|e
    · exact eqTruth.mpr match₀ w h
    · exact e.symm ▸ (signed match₀).mpr hs

#print axioms sl_fol_closed_base_truth_l

/-- Binding one additional coordinate removes exactly that coordinate
from the required outer match. This is a genuine graph-update lemma. -/
theoremₛ sl_match_outside_step_l {b i j V ω W f X a a' P u z}
    (succ : M.SuccessorOf j i) (hi : M.mem i b)
    (Vinj : M.IsSetInjectionFromTo I V ω W) (hV : Rd_entry_d i u V)
    (hff : M.IsSetFunctionFromTo I f ω X)
    (upd : SL_update_d I P a a' u) (hz : Rd_entry_d u z a') :
    SL_fol_match_outside_d I b i V f a' ↔ SL_fol_match_outside_d I b j V f a ∧ Rd_entry_d i z f := by
  classical
  have upd₀ := upd
  obtain ⟨_,_,w,hw,read⟩ := upd₀
  obtain rfl := ((read u z).mp hz).elim And.right (fun h => (h.1 rfl).elim)
  have notSelf : ¬M.mem i i := KP.mem_irrefl_d (ZF.modelsKP Z) i
  have indep k v (hk : k≠i) (hkv : Rd_entry_d k v V) y :
      Rd_entry_d v y a' ↔ Rd_entry_d v y a := by
    have ne : v≠u := fun e => hk (Vinj.2 k i u (e ▸ hkv) hV)
    exact (read v y).trans ⟨fun h => h.elim (fun h => (ne h.1).elim) And.right,
      fun h => Or.inr ⟨ne,h⟩⟩
  constructor
  · intro m
    refine ⟨?_,(m i hi notSelf u z hV).mpr hz⟩
    intro k hkB hkJ v y hkv
    have hkI : ¬M.mem k i := fun h => hkJ ((succ k).mpr (Or.inl h))
    have ne : k≠i := fun e => hkJ (e.symm ▸ succ.predecessor_mem)
    exact (m k hkB hkI v y hkv).trans (indep k v ne hkv y)
  · rintro ⟨m,hfz⟩ k hkB hkI v y hkv
    by_cases e : k=i
    · subst k
      have ev := Vinj.1.1.2 i v u hkv hV
      subst v
      exact ⟨fun h => (hff.1.2 i z y hfz h) ▸ hz,
        fun h => upd.2.1.1.2 u z y hz h ▸ hfz⟩
    · have hkJ : ¬M.mem k j := fun h => ((succ k).mp h).elim hkI (fun he => e (Z.1.eq_of_same_members k i he))
      exact (m k hkB hkJ v y hkv).trans (indep k v e hkv y).symm

/-- Actual truth of the whole existential binder prefix. Each successor
is proved using the full variable-access graph and actual assignments;
induction is the internal natural-number induction with Separation. -/
theoremₛ sl_fol_prefix_truth_l {ω zero tx te tr tv tn tc tw ts b n V W f X pos neg tag R0 E F m r
    G base D C R Vind Vrel Nodes As K rk Neg Con Ex WF Q Base SortNodes P VMap WMap SortVar SortChild At T}
    (hω : M.IsOmega ω) (hz : ∀ x, ¬M.mem x zero) (hb : M.mem b ω) (hsn : M.SuccessorOf n b)
    (tags : List.Nodup [te,tr,tv,tn,tc,tx,tw,ts])
    (Vinj : M.IsSetInjectionFromTo I V ω W) (hff : M.IsSetFunctionFromTo I f ω X)
    (perm : ∀ i u, Rd_entry_d i u V → ∀ z, SL_value_d I D Vind Vrel u z ↔ M.mem z X)
    (trace : SL_prefix_trace_d I zero tx V base n G)
    (syn : RankedWFTruth.Syntax_d I Nodes K rk Neg Con Ex WF)
    (parse : SL_parse_tables_d tn tc tx tw ts Nodes Neg Con Ex WF VMap WMap SortVar SortChild SortNodes)
    (tables : SL_compiled_tables_d Z te tr tv D C R Vind Vrel Nodes As P VMap WMap Q Base)
    (hAt : ∀ p a, M.mem p Nodes → M.mem a As → ¬M.mem p SortNodes →
      (Rd_entry_d p a At ↔ SL_atom_d I te tr tv C R p a))
    (truth : RankedWFTruth.Truth_d I Nodes At As T Neg Con Ex WF Q)
    (baseTruth : M.mem base Nodes → ∀ a, M.mem a As →
      (Rd_entry_d base a T ↔ SL_fol_match_bound_d I b V f a ∧ SL_fol_sign_truth_d I pos neg tag X R0 E F m r f)) :
    ∀ i, M.mem i n → SL_fol_prefix_good_d I b V f pos neg tag X R0 E F m r G Nodes As T i := by
  have hnω : M.mem n ω := by
    obtain_dep ⟨n',hsn',hn'⟩ := hω.1.2 b hb
    exact (Structure.SuccessorOf.eq Z.1 hsn hsn') ▸ hn'
  obtain ⟨_,_,_,readEx⟩ := sl_ordinal_constructor_read_l Z tags parse hAt truth
  obtain ⟨rNeg,rCon,rEx,rWF,rV,rWM,rSV,rSC,rSort⟩ := parse
  have readBinary {tag p v q} (h : SL_b_code_d tag p v q) : RankedRelationalTruth.BinTag_d I tag p v q := by
    obtain ⟨w,h₁,h₂⟩ := h
    exact ⟨w,h₂,h₁⟩
  have bCode {tag p v q} (h : RankedRelationalTruth.BinTag_d I tag p v q) : SL_b_code_d tag p v q := by
    obtain ⟨w,h₁,h₂⟩ := h
    exact ⟨w,h₂,h₁⟩
  have exChild p v q (hp : M.mem p Nodes) (hc : RankedRelationalTruth.BinTag_d I tx p v q) : M.mem q Nodes := by
    obtain_dep ⟨j,_,hpj⟩ := syn.1.2.2 p hp
    exact ((syn.2 p hp j hpj).2.2.1 q ((rEx p q).mpr ⟨hp,v,bCode hc⟩)).1
  have ntx_tw : tx≠tw := fun h => (by decide : (5:Nat)≠6) (tags.eq_of_getElem_eq (i:=5) (j:=6) (by simp) (by simp) h)
  have queries := tables.2.2.2.1
  have values := tables.2.1
  have valid := tables.2.2.1
  have all : ∀ i, M.mem i ω → M.mem i n → SL_fol_prefix_good_d I b V f pos neg tag X R0 E F m r G Nodes As T i := by
    apply hω.induction (fun i => M.mem i n → SL_fol_prefix_good_d I b V f pos neg tag X R0 E F m r G Nodes As T i)
    · obtainₛ A,hA := ⟪i∈ω | i∈n → SL_fol_prefix_good_d(b,V,f,pos,neg,tag,X,R0,E,F,m,r,G,Nodes,As,T,i)⟫ using I
      exact ⟨A,hA⟩
    · intro z hz₀ _ q hq qN a ha
      have e := Z.1.eq_of_same_members z zero (fun x => iff_of_false (hz₀ x) (hz x))
      subst z
      have eq := trace.1.2.1.2 zero q base hq trace.2.1
      subst q
      have eqMatch : SL_fol_match_bound_d I b V f a ↔ SL_fol_match_outside_d I b zero V f a :=
        ⟨fun h i hi _ => h i hi,fun h i hi => h i hi (hz i)⟩
      exact (baseTruth qN a ha).trans (and_congr eqMatch Iff.rfl)
    · intro i hi ih j hs hjN q hq qN a ha
      have hiN := trace.1.1.transitive j hjN i hs.predecessor_mem
      have hiB : M.mem i b := ((hsn j).mp hjN).elim (fun hjB =>
        (hω.members_areOrdinals (ZF.modelsKP Z) b hb).transitive j hjB i hs.predecessor_mem)
        (fun e => e i |>.mp hs.predecessor_mem)
      obtain_dep ⟨p,hp⟩ := (trace.1.2.2 i).mp hiN
      obtain_dep ⟨u,hu,code⟩ := trace.2.2 i j p q hs hp hq
      have pN := exChild q u p qN code
      have noWF : ∀ w, ¬Rd_entry_d q w WMap := by
        intro w hw
        obtain ⟨_,r,hc'⟩ := (rWM q w).mp hw
        exact ntx_tw (RankedRelationalTruth.tagged_injective I code (readBinary hc')).1
      have Ventry := (rV q u).mpr ⟨qN,p,bCode code⟩
      have access a' (ha' : M.mem a' As) : RankedWFTruth.Access_d I Q q a a' ↔ SL_update_d I P a a' u := by
        rw [sl_queries_ordinary_l Z queries noWF ha ha']
        constructor
        · rintro ⟨w,hw,cl⟩
          obtain ⟨_,q',hc'⟩ := (rV q w).mp hw
          have e := (RankedRelationalTruth.tagged_injective I code (readBinary hc')).2.1
          exact e.symm ▸ cl
        · exact fun h => ⟨u,Ventry,h⟩
      change Rd_entry_d q a T ↔ _
      rw [readEx q a u p qN ha code]
      constructor
      · rintro ⟨a',ha',acc,ht⟩
        have upd := (access a' ha').mp acc
        have upd₀ := upd
        obtain ⟨_,_,z,hz,read⟩ := upd₀
        have haz := (read u z).mpr (Or.inl ⟨rfl,rfl⟩)
        obtain ⟨match₀,hsign⟩ := (ih hiN p hp pN a' ha').mp ht
        exact ⟨((sl_match_outside_step_l Z hs hiB Vinj hu hff upd haz).mp match₀).1,hsign⟩
      · rintro ⟨match₀,hsign⟩
        obtain_dep ⟨z,hz,hfz⟩ := hff.2.2 i hi
        have hval := (values u z).mpr ((perm i u hu z).mpr hz)
        obtain_dep ⟨a',ha',upd,haz⟩ := sl_quantifier_access I Z tables.1 valid ha hval
        have match' := (sl_match_outside_step_l Z hs hiB Vinj hu hff upd haz).mpr ⟨match₀,hfz⟩
        exact ⟨a',ha',(access a' ha').mpr upd,(ih hiN p hp pN a' ha').mpr ⟨match',hsign⟩⟩
  exact fun i hi => all i ((hω.isOrdinal (ZF.modelsKP Z)).transitive n hnω i hi) hi

#print axioms sl_fol_prefix_truth_l
end YesMetaZFC.SetTheory.Internal
