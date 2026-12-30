import SortLogicRelationType

/-! Genuine internal finite first-order programs are translated to
actual normalized source syntax by recursion over the model's own
finite ordinal. No standardness of its omega is assumed. -/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
include Z

section Codes
variable {𝒞 : OrderedPairConvention} (J : 𝒞.Interpretation M)
set_predicate SL_fol_row_d / sl_fol_row_m (zero one te tr tn tc tx d V H c q) in M using J :=
  ⟪(∃ i j u v f, Sop_d[0] (c,i,j) ∧ Formula.satisfies_orderedPairMem_iff(i,u,V) ∧
    Formula.satisfies_orderedPairMem_iff(j,v,V) ∧ SL_two_tuple_d(zero,one,f,u,v) ∧
    RankedRelationalTruth.BinTag_d(tr,q,d,f)) ∨
  (∃ i j u v, Sop_d[1] (c,i,j) ∧ Formula.satisfies_orderedPairMem_iff(i,u,V) ∧
    Formula.satisfies_orderedPairMem_iff(j,v,V) ∧ RankedRelationalTruth.BinTag_d(te,q,u,v)) ∨
  (∃ i j p r a b B, Sop_d[2] (c,i,j) ∧ Formula.satisfies_orderedPairMem_iff(i,p,H) ∧
    Formula.satisfies_orderedPairMem_iff(j,r,H) ∧ OrderedPairConvention.Interpretation.satisfies_code_iff(a,tn,p) ∧
    OrderedPairConvention.Interpretation.satisfies_code_iff(b,tn,r) ∧
    (∀ x, x∈B ↔ Formula.satisfies_extensionalEq_iff_eq(x,a) ∨ Formula.satisfies_extensionalEq_iff_eq(x,b)) ∧
    OrderedPairConvention.Interpretation.satisfies_code_iff(q,tc,B)) ∨
  (∃ i j u p, Sop_d[3] (c,i,j) ∧ Formula.satisfies_orderedPairMem_iff(i,u,V) ∧
    Formula.satisfies_orderedPairMem_iff(j,p,H) ∧ RankedRelationalTruth.BinTag_d(tx,q,u,p))⟫

set_predicate SL_fol_step_some_d / sl_fol_step_some_m (zero one te tr tn tc tx d V F H q) in M using J :=
  ⟪∃ i c, Formula.satisfies_isDomain_iff(i,H) ∧ Formula.satisfies_orderedPairMem_iff(i,c,F) ∧
    SL_fol_row_d(zero,one,te,tr,tn,tc,tx,d,V,H,c,q)⟫

set_predicate SL_fol_step_d / sl_fol_step_m (zero one te tr tn tc tx d V F H q) in M using J :=
  ⟪SL_fol_step_some_d(zero,one,te,tr,tn,tc,tx,d,V,F,H,q) ∨
    ((¬∃ p, SL_fol_step_some_d(zero,one,te,tr,tn,tc,tx,d,V,F,H,p)) ∧
      Formula.satisfies_extensionalEq_iff_eq(q,zero))⟫

set_predicate SL_fol_program_d / sl_fol_program_m (zero one te tr tn tc tx d V F n G) in M using J :=
  ⟪Formula.satisfies_isSequenceOfLength_iff(G,n) ∧
    ∀ i c q, Formula.satisfies_orderedPairMem_iff(i,c,F) → Formula.satisfies_orderedPairMem_iff(i,q,G) →
      SL_fol_row_d(zero,one,te,tr,tn,tc,tx,d,V,G,c,q)⟫
end Codes

/-- The outer tagged pairs are unique for fixed payloads. -/
theoremₛ sl_bin_tag_unique_l {t p p' x y}
    (h : RankedRelationalTruth.BinTag_d I t p x y) (h' : RankedRelationalTruth.BinTag_d I t p' x y) : p=p' := by
  obtain ⟨a,ha,hp⟩ := h
  obtain ⟨a',ha',hp'⟩ := h'
  have e := I.unique ha ha'
  subst a'
  exact I.unique hp hp'

/-- One legal internal FOL instruction has at most one translated code,
provided the previous translation and variable maps are functions. -/
theoremₛ sl_fol_row_unique_l {zero one te tr tn tc tx d V H c q q'}
    (hV : M.IsSetFunction I V) (hH : M.IsSetFunction I H)
    (h : SL_fol_row_d I zero one te tr tn tc tx d V H c q)
    (h' : SL_fol_row_d I zero one te tr tn tc tx d V H c q') : q=q' := by
  rcases h with ⟨i,j,u,v,f,op,hi,hj,hf,hq⟩|⟨i,j,u,v,op,hi,hj,hq⟩|
    ⟨i,j,p,r,a,b,B,op,hi,hj,ha,hb,hB,hq⟩|⟨i,j,u,p,op,hi,hj,hq⟩ <;>
  rcases h' with ⟨i',j',u',v',f',op',hi',hj',hf',hq'⟩|⟨i',j',u',v',op',hi',hj',hq'⟩|
    ⟨i',j',p',r',a',b',B',op',hi',hj',ha',hb',hB',hq'⟩|⟨i',j',u',p',op',hi',hj',hq'⟩
  all_goals first | exact False.elim (by have e := (sop_injective_l I (ZF.modelsKP Z) op op').1; omega) | skip
  · obtain ⟨_,rfl,rfl⟩ := sop_injective_l I (ZF.modelsKP Z) op op'
    obtain rfl := hV.2 i u u' hi hi'
    obtain rfl := hV.2 j v v' hj hj'
    obtain rfl := sl_two_tuple_unique_l Z hf hf'
    exact sl_bin_tag_unique_l Z hq hq'
  · obtain ⟨_,rfl,rfl⟩ := sop_injective_l I (ZF.modelsKP Z) op op'
    obtain rfl := hV.2 i u u' hi hi'
    obtain rfl := hV.2 j v v' hj hj'
    exact sl_bin_tag_unique_l Z hq hq'
  · obtain ⟨_,rfl,rfl⟩ := sop_injective_l I (ZF.modelsKP Z) op op'
    obtain rfl := hH.2 i p p' hi hi'
    obtain rfl := hH.2 j r r' hj hj'
    obtain rfl := I.unique ha ha'
    obtain rfl := I.unique hb hb'
    obtain rfl := Z.1.eq_of_same_members B B' (fun x => (hB x).trans (hB' x).symm)
    exact I.unique hq hq'
  · obtain ⟨_,rfl,rfl⟩ := sop_injective_l I (ZF.modelsKP Z) op op'
    obtain rfl := hV.2 i u u' hi hi'
    obtain rfl := hH.2 j p p' hj hj'
    exact sl_bin_tag_unique_l Z hq hq'

/-- Every well-formed row admits its translated code, using the actual
history on the preceding internal indices. -/
theoremₛ sl_fol_row_exists_l {ω zero one te tr tn tc tx d V W H i c}
    (hV : M.IsSetFunctionFromTo I V ω W) (hH : M.IsSequenceOfLength I H i)
    (hc : Sfm_node_d I ω i c) : ∃ q, SL_fol_row_d I zero one te tr tn tc tx d V H c q := by
  rcases hc with ⟨a,b,op,ha,hb⟩|⟨a,b,op,ha,hb⟩|⟨a,b,op,ha,hb⟩|⟨a,b,op,ha,hb⟩
  · obtain_dep ⟨u,_,hu⟩ := hV.2.2 a ha
    obtain_dep ⟨v,_,hv⟩ := hV.2.2 b hb
    obtain_dep ⟨f,hf⟩ := sl_two_tuple_exists_l Z zero one u v
    obtain_dep ⟨p,hp⟩ := I.total d f
    obtain_dep ⟨q,hq⟩ := I.total tr p
    exact ⟨q,Or.inl ⟨a,b,u,v,f,op,hu,hv,hf,p,hp,hq⟩⟩
  · obtain_dep ⟨u,_,hu⟩ := hV.2.2 a ha
    obtain_dep ⟨v,_,hv⟩ := hV.2.2 b hb
    obtain_dep ⟨p,hp⟩ := I.total u v
    obtain_dep ⟨q,hq⟩ := I.total te p
    exact ⟨q,Or.inr (Or.inl ⟨a,b,u,v,op,hu,hv,p,hp,hq⟩)⟩
  · obtain_dep ⟨p,hp⟩ := (hH.2.2 a).mp ha
    obtain_dep ⟨r,hr⟩ := (hH.2.2 b).mp hb
    obtain_dep ⟨u,hu⟩ := I.total tn p
    obtain_dep ⟨v,hv⟩ := I.total tn r
    obtainₛ B,hB := ⟪{u,v}⟫
    obtain_dep ⟨q,hq⟩ := I.total tc B
    exact ⟨q,Or.inr (Or.inr (Or.inl ⟨a,b,p,r,u,v,B,op,hp,hr,hu,hv,hB,hq⟩))⟩
  · obtain_dep ⟨u,_,hu⟩ := hV.2.2 a ha
    obtain_dep ⟨p,hp⟩ := (hH.2.2 b).mp hb
    obtain_dep ⟨w,hw⟩ := I.total u p
    obtain_dep ⟨q,hq⟩ := I.total tx w
    exact ⟨q,Or.inr (Or.inr (Or.inr ⟨a,b,u,p,op,hu,hp,w,hw,hq⟩))⟩

/-- A row depends positively on the earlier translation graph; weakening
from the exact prefix to the complete recursive graph preserves it. -/
theoremₛ sl_fol_row_mono_l {zero one te tr tn tc tx d V H G c q}
    (sub : ∀ i p, M.PairMember I i p H → M.PairMember I i p G)
    (h : SL_fol_row_d I zero one te tr tn tc tx d V H c q) :
    SL_fol_row_d I zero one te tr tn tc tx d V G c q := by
  rcases h with h|h|⟨i,j,p,r,a,b,B,op,hi,hj,ha,hb,hB,hq⟩|⟨i,j,u,p,op,hi,hj,hq⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl ⟨i,j,p,r,a,b,B,op,sub i p hi,sub j r hj,ha,hb,hB,hq⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨i,j,u,p,op,hi,sub j p hj,hq⟩))

noncomputable def slFOLStepSchema : BinarySchema 10 :=
  ⟨closedₛ sl_fol_step_m (𝒞:=kpair_convention_l) (.bound 11) (.bound 10) (.bound 9) (.bound 8)
    (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest⟩
noncomputable def slFOLStepEnv (zero one te tr tn tc tx d V F : M.Domain) : Env M 10 :=
  ((((((((((⟨Fin.elim0,fun _ => zero⟩ : Env M 0).push zero).push one).push te).push tr).push tn).push tc).push tx).push d).push V).push F

theoremₛ sl_fol_step_read_l (zero one te tr tn tc tx d V F H q : M.Domain) :
    slFOLStepSchema.denote (slFOLStepEnv zero one te tr tn tc tx d V F) H q ↔
      SL_fol_step_d I zero one te tr tn tc tx d V F H q := by
  simp only [slFOLStepSchema,schema_read,sl_fol_step_sat_l I Z.1,slFOLStepEnv,Definitional.Term.eval_newest]
  rfl

/-- The step relation is a total unique first-order operator on actual
transfinite histories. The fallback is irrelevant for legal rows, but
ensures we invoke native ZF recursion with its genuine preconditions. -/
theoremₛ sl_fol_step_class_l {zero one te tr tn tc tx d V F}
    (hV : M.IsSetFunction I V) (hF : M.IsSetFunction I F) :
    M.IsClassFunctionOnTransfiniteSequences I (SL_fol_step_d I zero one te tr tn tc tx d V F) := by
  classical
  intro H hH
  obtain ⟨i,hi⟩ := hH
  have unique q q' (h : SL_fol_step_some_d I zero one te tr tn tc tx d V F H q)
      (h' : SL_fol_step_some_d I zero one te tr tn tc tx d V F H q') : q=q' := by
    obtain ⟨r,c,hr,hc,hq⟩ := h
    obtain ⟨r',c',hr',hc',hq'⟩ := h'
    obtain rfl := hr.eq Z.1 hr'
    obtain rfl := hF.2 r c c' hc hc'
    exact sl_fol_row_unique_l Z hV hi.2.1 hq hq'
  by_cases h : ∃ q, SL_fol_step_some_d I zero one te tr tn tc tx d V F H q
  · obtain ⟨q,hq⟩ := h
    refine ⟨q,Or.inl hq,?_⟩
    rintro q' (hq'|⟨no,_⟩)
    · exact unique q' q hq' hq
    · exact (no ⟨q,hq⟩).elim
  · exact ⟨zero,Or.inr ⟨h,rfl⟩,fun q hq => hq.elim (fun hq => (h ⟨q,hq⟩).elim) And.right⟩

/-- There is one actual internal translation graph for every legal
internally finite FOL program, including nonstandard finite programs. -/
theoremₛ sl_fol_program_exists_l {ω zero one te tr tn tc tx d V W F n}
    (hV : M.IsSetFunctionFromTo I V ω W) (hF : Sfm_d I ω n F) :
    ∃ G, SL_fol_program_d I zero one te tr tn tc tx d V F n G := by
  let ρ := slFOLStepEnv zero one te tr tn tc tx d V F
  have eq : slFOLStepSchema.denote ρ = SL_fol_step_d I zero one te tr tn tc tx d V F :=
    funext fun H => funext fun q => propext (sl_fol_step_read_l Z ..)
  have proper : M.IsClassFunctionOnTransfiniteSequences I (slFOLStepSchema.denote ρ) := by
    rw [eq]
    exact sl_fol_step_class_l Z hV.1 hF.2.1.2.1
  obtain_dep ⟨G,hG⟩ := ZF.recursiveSequence_exists Z I ρ slFOLStepSchema proper hF.2.1.1
  rw [eq] at hG
  refine ⟨G,hG.1,?_⟩
  intro i c q hc hq
  have hi := (hG.1.2.2 i).mpr ⟨q,hq⟩
  obtain_dep ⟨H,res,step⟩ := hG.2 i hi q hq
  have hH := hG.restriction hi res
  have row := hF.2.2 i c hc
  have fallbackFalse : ∃ y, SL_fol_step_some_d I zero one te tr tn tc tx d V F H y := by
    obtain_dep ⟨y,hy⟩ := sl_fol_row_exists_l Z hV hH.1 row
    exact ⟨y,i,c,hH.1.2.2,hc,hy⟩
  rcases step with ⟨r,c',hr,hc',hrow⟩|⟨no,_⟩
  · have eqr := hr.eq Z.1 hH.1.2.2
    subst r
    have eqc := hF.2.1.2.1.2 i c' c hc' hc
    subst c'
    exact sl_fol_row_mono_l Z (fun j p hp => ((res.2 j p).mp hp).2) hrow
  · exact (no fallbackFalse).elim

#print axioms sl_fol_program_exists_l

section Semantics
variable {𝒞 : OrderedPairConvention} (J : 𝒞.Interpretation M)
set_predicate SL_fol_match_d / sl_fol_match_m (V f a) in M using J :=
  ⟪∀ i u z, Formula.satisfies_orderedPairMem_iff(i,u,V) →
    (Formula.satisfies_orderedPairMem_iff(i,z,f) ↔ Formula.satisfies_orderedPairMem_iff(u,z,a))⟫
set_predicate SL_fol_good_d / sl_fol_good_m (V G F n X R E Nodes As T i) in M using J :=
  ⟪∀ q, Formula.satisfies_orderedPairMem_iff(i,q,G) → q∈Nodes →
    ∀ f∈E, ∀ a∈As, SL_fol_match_d(V,f,a) →
      (Ssat_d(X,R,E,F,n,i,f) ↔ Formula.satisfies_orderedPairMem_iff(q,a,T))⟫
end Semantics

/-- A simultaneous native variable update preserves assignment
correspondence under an actual injective variable-label map. -/
theoremₛ sl_fol_match_update_l {V ω W f a i u z f' a' P}
    (Vinj : M.IsSetInjectionFromTo I V ω W) (hi : Rd_entry_d i u V)
    (match₀ : SL_fol_match_d I V f a)
    (uf : Senv_update_d I f i z f') (ua : SL_update_d I P a a' u)
    (ha'z : Rd_entry_d u z a') : SL_fol_match_d I V f' a' := by
  obtain ⟨_,_,w,hw,read⟩ := ua
  have ew : z=w := by
    have h := (read u z).mp ha'z
    exact h.elim And.right (fun h => (h.1 rfl).elim)
  subst w
  intro j v y hV
  rw [uf.2 j y,read v y]
  have eq : j=i ↔ v=u :=
    ⟨fun e => Vinj.1.1.2 j v u hV (e.symm ▸ hi),fun e => Vinj.2 j i u (e ▸ hV) hi⟩
  exact or_congr (and_congr_left fun _ => eq) (and_congr (not_congr eq) (match₀ j v y hV))

/-- Real source truth agrees with native internal FOL truth for EVERY
reachable translated row and every matched assignment. This proof is
induction over the object's ordinal n, by actual Separation of the
least bad row. It works for nonstandard internal finite programs. -/
theoremₛ sl_fol_program_truth_l {ω zero one te tr tv tn tc tx tw ts d V W F n G X R0 E H
    D C R Vind Vrel Nodes As K rk Neg Con Ex WF Q Base SortNodes P VMap WMap SortVar SortChild At T}
    (_hω : M.IsOmega ω) (tags : List.Nodup [te,tr,tv,tn,tc,tx,tw,ts]) (hne : zero≠one)
    (Vinj : M.IsSetInjectionFromTo I V ω W) (hF : Sfm_d I ω n F)
    (program : SL_fol_program_d I zero one te tr tn tc tx d V F n G)
    (hE : M.IsFunctionSpace I E ω X) (hH : Seval_d I X R0 E F n H)
    (perm : ∀ i u, Rd_entry_d i u V → ∀ z, SL_value_d I D Vind Vrel u z ↔ M.mem z X)
    (hC : M.IsSetFunction I C)
    (disj : ∀ u z w, Rd_entry_d u z C → ¬ SL_value_d I D Vind Vrel u w)
    (relRead : ∀ t x y, M.mem x X → M.mem y X → SL_two_tuple_d I zero one t x y →
      (Rd_entry_d d t R ↔ Rd_entry_d x y R0))
    (syn : RankedWFTruth.Syntax_d I Nodes K rk Neg Con Ex WF)
    (parse : SL_parse_tables_d tn tc tx tw ts Nodes Neg Con Ex WF VMap WMap SortVar SortChild SortNodes)
    (tables : SL_compiled_tables_d Z te tr tv D C R Vind Vrel Nodes As P VMap WMap Q Base)
    (hAt : ∀ p a, M.mem p Nodes → M.mem a As → ¬M.mem p SortNodes →
      (Rd_entry_d p a At ↔ SL_atom_d I te tr tv C R p a))
    (truth : RankedWFTruth.Truth_d I Nodes At As T Neg Con Ex WF Q) :
    ∀ i, M.mem i n → SL_fol_good_d I V G F n X R0 E Nodes As T i := by
  classical
  obtain ⟨readAtom,readNeg,readCon,readEx⟩ := sl_ordinal_constructor_read_l Z tags parse hAt truth
  obtain ⟨rNeg,rCon,rEx,rWF,rV,rWM,rSV,rSC,rSort⟩ := parse
  have negChild p q (hp : M.mem p Nodes) (hc : KPair_d M p tn q) : M.mem q Nodes := by
    obtain_dep ⟨j,_,hpj⟩ := syn.1.2.2 p hp
    exact ((syn.2 p hp j hpj).1 q ((rNeg p q).mpr ⟨hp,hc⟩)).1
  have conChild p C0 q (hp : M.mem p Nodes) (hc : KPair_d M p tc C0) (hq : M.mem q C0) : M.mem q Nodes := by
    obtain_dep ⟨j,_,hpj⟩ := syn.1.2.2 p hp
    exact ((syn.2 p hp j hpj).2.1 C0 ((rCon p C0).mpr ⟨hp,hc⟩) q hq).1
  have readBinary {tag p v q} (h : SL_b_code_d tag p v q) : RankedRelationalTruth.BinTag_d I tag p v q := by
    obtain ⟨w,h₁,h₂⟩ := h
    exact ⟨w,h₂,h₁⟩
  have bCode {tag p v q} (h : RankedRelationalTruth.BinTag_d I tag p v q) : SL_b_code_d tag p v q := by
    obtain ⟨w,h₁,h₂⟩ := h
    exact ⟨w,h₂,h₁⟩
  have exChild p v q (hp : M.mem p Nodes) (hc : RankedRelationalTruth.BinTag_d I tx p v q) : M.mem q Nodes := by
    obtain_dep ⟨j,_,hpj⟩ := syn.1.2.2 p hp
    exact ((syn.2 p hp j hpj).2.2.1 q ((rEx p q).mpr ⟨hp,v,bCode hc⟩)).1
  have nte_tr : te≠tr := fun h => (by decide : (0:Nat)≠1) (tags.eq_of_getElem_eq (i:=0) (j:=1) (by simp) (by simp) h)
  have nte_tv : te≠tv := fun h => (by decide : (0:Nat)≠2) (tags.eq_of_getElem_eq (i:=0) (j:=2) (by simp) (by simp) h)
  have ntr_tv : tr≠tv := fun h => (by decide : (1:Nat)≠2) (tags.eq_of_getElem_eq (i:=1) (j:=2) (by simp) (by simp) h)
  have ntx_tw : tx≠tw := fun h => (by decide : (5:Nat)≠6) (tags.eq_of_getElem_eq (i:=5) (j:=6) (by simp) (by simp) h)
  have queries := tables.2.2.2.1
  have values := tables.2.1
  have valid := tables.2.2.1
  have jd a (ha : M.mem a As) u y z (hJy : M.PairMember I u y C) (haz : M.PairMember I u z a) : False := by
    obtain_dep ⟨c,hc,hca⟩ := haz
    have hp : Rd_entry_d u z P := ⟨c,hc,((valid a).mp ha).2 c hca⟩
    exact disj u y z hJy ((values u z).mp hp)
  have prog_step i (hi : M.mem i n) (ih : ∀ j, M.mem j i → SL_fol_good_d I V G F n X R0 E Nodes As T j) :
      SL_fol_good_d I V G F n X R0 E Nodes As T i := by
    intro q hq qN f hf a ha match₀
    change Ssat_d I X R0 E F n i f ↔ Rd_entry_d q a T
    obtain_dep ⟨c,hc⟩ := (hF.2.1.2.2 i).mp hi
    have row := program.2 i c q hc hq
    have hrow := hF.2.2 i c hc
    have hff := (hE f).mp hf
    rcases row with ⟨i',j,u,v,args,op,hu,hv,hargs,hcode⟩|⟨i',j,u,v,op,hu,hv,hcode⟩|
      ⟨i',j,p,r,na,nb,B,op,hp,hr,hna,hnb,hB,hcode⟩|⟨i',j,u,p,op,hu,hp,hcode⟩
    · have iω := Vinj.1.input_mem_of_pairMember hu
      have jω := Vinj.1.input_mem_of_pairMember hv
      obtain_dep ⟨x,hx,hfx⟩ := hff.2.2 i' iω
      obtain_dep ⟨y,hy,hfy⟩ := hff.2.2 j jω
      have hax := (match₀ i' u x hu).mp hfx
      have hay := (match₀ j v y hv).mp hfy
      obtain_dep ⟨t,ht⟩ := sl_two_tuple_exists_l Z zero one x y
      have argsRead := sl_two_args_read_l Z hne hC ((valid a).mp ha).1 (jd a ha) hargs (Or.inr hax) (Or.inr hay) ht
      have hcode₀ := hcode
      obtain ⟨w,_,outer⟩ := hcode₀
      have source := (readAtom q a w tr qN ha outer (Or.inr (Or.inl rfl))).trans
        ((sl_relation_atom_l I Z ⟨nte_tr.symm,ntr_tv⟩ hcode argsRead).trans (relRead t x y hx hy ht))
      exact (ssat_rel_l I Z hF hH hc op hE hf hfx hfy).trans source.symm
    · have iω := Vinj.1.input_mem_of_pairMember hu
      have jω := Vinj.1.input_mem_of_pairMember hv
      obtain_dep ⟨x,hx,hfx⟩ := hff.2.2 i' iω
      obtain_dep ⟨y,hy,hfy⟩ := hff.2.2 j jω
      have hax := (match₀ i' u x hu).mp hfx
      have hay := (match₀ j v y hv).mp hfy
      have hcode₀ := hcode
      obtain ⟨w,_,outer⟩ := hcode₀
      have source := (readAtom q a w te qN ha outer (Or.inl rfl)).trans
        (sl_equality_atom_l I ⟨nte_tr,nte_tv⟩ hC ((valid a).mp ha).1 (jd a ha) hcode (Or.inr hax) (Or.inr hay))
      exact (ssat_eq_l I Z hF hH hc op hE hf hfx hfy).trans source.symm
    · obtain_dep ⟨hi',hj⟩ := hrow.refs_l I (ZF.modelsKP Z) op
      have naN := conChild q B na qN hcode ((hB na).mpr (Or.inl rfl))
      have nbN := conChild q B nb qN hcode ((hB nb).mpr (Or.inr rfl))
      have pN := negChild na p naN hna
      have rN := negChild nb r nbN hnb
      have ip := ih i' hi' p hp pN f hf a ha match₀
      have jr := ih j hj r hr rN f hf a ha match₀
      have ra := readNeg na a p naN ha hna
      have rb := readNeg nb a r nbN ha hnb
      rw [ssat_nor_l I Z hF hH hc op hf,ip,jr,readCon q a B qN ha hcode]
      constructor
      · intro h w hw
        rcases (hB w).mp hw with e|e
        · exact e.symm ▸ ra.mpr (fun h' => h (Or.inl h'))
        · exact e.symm ▸ rb.mpr (fun h' => h (Or.inr h'))
      · intro h hbad
        exact hbad.elim (ra.mp (h na ((hB na).mpr (Or.inl rfl)))) (rb.mp (h nb ((hB nb).mpr (Or.inr rfl))))
    · have iω := Vinj.1.input_mem_of_pairMember hu
      have hj := (hrow.refs_l I (ZF.modelsKP Z) op).2
      have pN := exChild q u p qN hcode
      have noWF : ∀ w, ¬Rd_entry_d q w WMap := by
        intro w hw
        obtain ⟨_,r,hc'⟩ := (rWM q w).mp hw
        exact ntx_tw (RankedRelationalTruth.tagged_injective I hcode (readBinary hc')).1
      have Ventry := (rV q u).mpr ⟨qN,p,bCode hcode⟩
      have access b (hb : M.mem b As) : RankedWFTruth.Access_d I Q q a b ↔ SL_update_d I P a b u := by
        rw [sl_queries_ordinary_l Z queries noWF ha hb]
        constructor
        · rintro ⟨w,hw,cl⟩
          obtain ⟨_,q',hc'⟩ := (rV q w).mp hw
          have e := (RankedRelationalTruth.tagged_injective I hcode (readBinary hc')).2.1
          exact e.symm ▸ cl
        · exact fun h => ⟨u,Ventry,h⟩
      rw [ssat_exists_l I Z hF hH hc op hf,readEx q a u p qN ha hcode]
      constructor
      · rintro ⟨z,f',hz,uf,ht⟩
        have hf'E := (hE f').mpr (uf.function_l I hff iω hz)
        have hval := (values u z).mpr ((perm i' u hu z).mpr hz)
        obtain_dep ⟨b,hb,upd,hbz⟩ := sl_quantifier_access I Z tables.1 valid ha hval
        have match' := sl_fol_match_update_l Z Vinj hu match₀ uf upd hbz
        exact ⟨b,hb,(access b hb).mpr upd,(ih j hj p hp pN f' hf'E b hb match').mp ht⟩
      · rintro ⟨b,hb,hacc,ht⟩
        have upd := (access b hb).mp hacc
        have upd₂ := upd
        obtain ⟨_,_,z,hz,read⟩ := upd₂
        have hbz := (read u z).mpr (Or.inl ⟨rfl,rfl⟩)
        have hzX := (perm i' u hu z).mp ((values u z).mp hz)
        obtain_dep ⟨f',uf,hf'⟩ := senv_update_exists_l I Z hff iω hzX
        have hf'E := (hE f').mpr hf'
        have match' := sl_fol_match_update_l Z Vinj hu match₀ uf upd hbz
        exact ⟨z,f',hzX,uf,(ih j hj p hp pN f' hf'E b hb match').mpr ht⟩
  intro i hi
  apply Classical.byContradiction
  intro bad
  obtainₛ B,hB := ⟪j∈n | ¬ SL_fol_good_d(V,G,F,n,X,R0,E,Nodes,As,T,j)⟫ using I
  obtain_dep ⟨k,hk,least⟩ := hF.2.1.1.least_eq_l Z.1 (fun j hj => ((hB j).mp hj).1)
    ⟨i,(hB i).mpr ⟨hi,bad⟩⟩
  have hkN := ((hB k).mp hk).1
  have ih j (hj : M.mem j k) : SL_fol_good_d I V G F n X R0 E Nodes As T j := by
    apply Classical.byContradiction
    intro hno
    have hjB := (hB j).mpr ⟨hF.2.1.1.transitive k hkN j hj,hno⟩
    rcases least j hjB with he|hm
    · exact KP.mem_irrefl_d (ZF.modelsKP Z) k (he ▸ hj)
    · exact KP.mem_irrefl_d (ZF.modelsKP Z) k ((hF.2.1.1.mem hkN).transitive j hj k hm)
  exact ((hB k).mp hk).2 (prog_step k hkN ih)

#print axioms sl_fol_program_truth_l

section BoundedSemantics
variable {𝒞 : OrderedPairConvention} (J : 𝒞.Interpretation M)
set_predicate SL_fol_match_bound_d / sl_fol_match_bound_m (bound V f a) in M using J :=
  ⟪∀ i∈bound, ∀ u z, Formula.satisfies_orderedPairMem_iff(i,u,V) →
    (Formula.satisfies_orderedPairMem_iff(i,z,f) ↔ Formula.satisfies_orderedPairMem_iff(u,z,a))⟫
set_predicate SL_fol_good_bound_d / sl_fol_good_bound_m (bound V G F n X R E Nodes As T i) in M using J :=
  ⟪∀ q, Formula.satisfies_orderedPairMem_iff(i,q,G) → q∈Nodes →
    ∀ f∈E, ∀ a∈As, SL_fol_match_bound_d(bound,V,f,a) →
      (Ssat_d(X,R,E,F,n,i,f) ↔ Formula.satisfies_orderedPairMem_iff(q,a,T))⟫
end BoundedSemantics

/-! Bounded-support form of the ordinary truth theorem: only the
actual internal finite bound on the original program's coordinates
needs assignment correspondence. This permits ordinary closed sentences. -/
theoremₛ sl_fol_match_update_bound_l {V ω W f a i u z f' a' P bound}
    (Vinj : M.IsSetInjectionFromTo I V ω W) (hi : Rd_entry_d i u V)
    (match₀ : SL_fol_match_bound_d I bound V f a)
    (uf : Senv_update_d I f i z f') (ua : SL_update_d I P a a' u)
    (ha'z : Rd_entry_d u z a') : SL_fol_match_bound_d I bound V f' a' := by
  obtain ⟨_,_,w,hw,read⟩ := ua
  have ew : z=w := by
    have h := (read u z).mp ha'z
    exact h.elim And.right (fun h => (h.1 rfl).elim)
  subst w
  intro j hj v y hV
  rw [uf.2 j y,read v y]
  have eq : j=i ↔ v=u :=
    ⟨fun e => Vinj.1.1.2 j v u hV (e.symm ▸ hi),fun e => Vinj.2 j i u (e ▸ hV) hi⟩
  exact or_congr (and_congr_left fun _ => eq) (and_congr (not_congr eq) (match₀ j hj v y hV))

theoremₛ sl_fol_program_truth_bound_l {ω zero one te tr tv tn tc tx tw ts d V W F n G X R0 E H
    D C R Vind Vrel Nodes As K rk Neg Con Ex WF Q Base SortNodes P VMap WMap SortVar SortChild At T bound}
    (_hω : M.IsOmega ω) (tags : List.Nodup [te,tr,tv,tn,tc,tx,tw,ts]) (hne : zero≠one)
    (Vinj : M.IsSetInjectionFromTo I V ω W) (hF : Sfm_d I ω n F)
    (hBound : Sbound_d I F bound)
    (program : SL_fol_program_d I zero one te tr tn tc tx d V F n G)
    (hE : M.IsFunctionSpace I E ω X) (hH : Seval_d I X R0 E F n H)
    (perm : ∀ i u, Rd_entry_d i u V → ∀ z, SL_value_d I D Vind Vrel u z ↔ M.mem z X)
    (hC : M.IsSetFunction I C)
    (disj : ∀ u z w, Rd_entry_d u z C → ¬ SL_value_d I D Vind Vrel u w)
    (relRead : ∀ t x y, M.mem x X → M.mem y X → SL_two_tuple_d I zero one t x y →
      (Rd_entry_d d t R ↔ Rd_entry_d x y R0))
    (syn : RankedWFTruth.Syntax_d I Nodes K rk Neg Con Ex WF)
    (parse : SL_parse_tables_d tn tc tx tw ts Nodes Neg Con Ex WF VMap WMap SortVar SortChild SortNodes)
    (tables : SL_compiled_tables_d Z te tr tv D C R Vind Vrel Nodes As P VMap WMap Q Base)
    (hAt : ∀ p a, M.mem p Nodes → M.mem a As → ¬M.mem p SortNodes →
      (Rd_entry_d p a At ↔ SL_atom_d I te tr tv C R p a))
    (truth : RankedWFTruth.Truth_d I Nodes At As T Neg Con Ex WF Q) :
    ∀ i, M.mem i n → SL_fol_good_bound_d I bound V G F n X R0 E Nodes As T i := by
  classical
  obtain ⟨readAtom,readNeg,readCon,readEx⟩ := sl_ordinal_constructor_read_l Z tags parse hAt truth
  obtain ⟨rNeg,rCon,rEx,rWF,rV,rWM,rSV,rSC,rSort⟩ := parse
  have negChild p q (hp : M.mem p Nodes) (hc : KPair_d M p tn q) : M.mem q Nodes := by
    obtain_dep ⟨j,_,hpj⟩ := syn.1.2.2 p hp
    exact ((syn.2 p hp j hpj).1 q ((rNeg p q).mpr ⟨hp,hc⟩)).1
  have conChild p C0 q (hp : M.mem p Nodes) (hc : KPair_d M p tc C0) (hq : M.mem q C0) : M.mem q Nodes := by
    obtain_dep ⟨j,_,hpj⟩ := syn.1.2.2 p hp
    exact ((syn.2 p hp j hpj).2.1 C0 ((rCon p C0).mpr ⟨hp,hc⟩) q hq).1
  have readBinary {tag p v q} (h : SL_b_code_d tag p v q) : RankedRelationalTruth.BinTag_d I tag p v q := by
    obtain ⟨w,h₁,h₂⟩ := h
    exact ⟨w,h₂,h₁⟩
  have bCode {tag p v q} (h : RankedRelationalTruth.BinTag_d I tag p v q) : SL_b_code_d tag p v q := by
    obtain ⟨w,h₁,h₂⟩ := h
    exact ⟨w,h₂,h₁⟩
  have exChild p v q (hp : M.mem p Nodes) (hc : RankedRelationalTruth.BinTag_d I tx p v q) : M.mem q Nodes := by
    obtain_dep ⟨j,_,hpj⟩ := syn.1.2.2 p hp
    exact ((syn.2 p hp j hpj).2.2.1 q ((rEx p q).mpr ⟨hp,v,bCode hc⟩)).1
  have nte_tr : te≠tr := fun h => (by decide : (0:Nat)≠1) (tags.eq_of_getElem_eq (i:=0) (j:=1) (by simp) (by simp) h)
  have nte_tv : te≠tv := fun h => (by decide : (0:Nat)≠2) (tags.eq_of_getElem_eq (i:=0) (j:=2) (by simp) (by simp) h)
  have ntr_tv : tr≠tv := fun h => (by decide : (1:Nat)≠2) (tags.eq_of_getElem_eq (i:=1) (j:=2) (by simp) (by simp) h)
  have ntx_tw : tx≠tw := fun h => (by decide : (5:Nat)≠6) (tags.eq_of_getElem_eq (i:=5) (j:=6) (by simp) (by simp) h)
  have queries := tables.2.2.2.1
  have values := tables.2.1
  have valid := tables.2.2.1
  have jd a (ha : M.mem a As) u y z (hJy : M.PairMember I u y C) (haz : M.PairMember I u z a) : False := by
    obtain_dep ⟨c,hc,hca⟩ := haz
    have hp : Rd_entry_d u z P := ⟨c,hc,((valid a).mp ha).2 c hca⟩
    exact disj u y z hJy ((values u z).mp hp)
  have prog_step i (hi : M.mem i n) (ih : ∀ j, M.mem j i → SL_fol_good_bound_d I bound V G F n X R0 E Nodes As T j) :
      SL_fol_good_bound_d I bound V G F n X R0 E Nodes As T i := by
    intro q hq qN f hf a ha match₀
    change Ssat_d I X R0 E F n i f ↔ Rd_entry_d q a T
    obtain_dep ⟨c,hc⟩ := (hF.2.1.2.2 i).mp hi
    have row := program.2 i c q hc hq
    have hrow := hF.2.2 i c hc
    have hff := (hE f).mp hf
    rcases row with ⟨i',j,u,v,args,op,hu,hv,hargs,hcode⟩|⟨i',j,u,v,op,hu,hv,hcode⟩|
      ⟨i',j,p,r,na,nb,B,op,hp,hr,hna,hnb,hB,hcode⟩|⟨i',j,u,p,op,hu,hp,hcode⟩
    · obtain ⟨iBound,jBound⟩ := hBound.operands_l I hc op
      have iω := Vinj.1.input_mem_of_pairMember hu
      have jω := Vinj.1.input_mem_of_pairMember hv
      obtain_dep ⟨x,hx,hfx⟩ := hff.2.2 i' iω
      obtain_dep ⟨y,hy,hfy⟩ := hff.2.2 j jω
      have hax := (match₀ i' iBound u x hu).mp hfx
      have hay := (match₀ j jBound v y hv).mp hfy
      obtain_dep ⟨t,ht⟩ := sl_two_tuple_exists_l Z zero one x y
      have argsRead := sl_two_args_read_l Z hne hC ((valid a).mp ha).1 (jd a ha) hargs (Or.inr hax) (Or.inr hay) ht
      have hcode₀ := hcode
      obtain ⟨w,_,outer⟩ := hcode₀
      have source := (readAtom q a w tr qN ha outer (Or.inr (Or.inl rfl))).trans
        ((sl_relation_atom_l I Z ⟨nte_tr.symm,ntr_tv⟩ hcode argsRead).trans (relRead t x y hx hy ht))
      exact (ssat_rel_l I Z hF hH hc op hE hf hfx hfy).trans source.symm
    · obtain ⟨iBound,jBound⟩ := hBound.operands_l I hc op
      have iω := Vinj.1.input_mem_of_pairMember hu
      have jω := Vinj.1.input_mem_of_pairMember hv
      obtain_dep ⟨x,hx,hfx⟩ := hff.2.2 i' iω
      obtain_dep ⟨y,hy,hfy⟩ := hff.2.2 j jω
      have hax := (match₀ i' iBound u x hu).mp hfx
      have hay := (match₀ j jBound v y hv).mp hfy
      have hcode₀ := hcode
      obtain ⟨w,_,outer⟩ := hcode₀
      have source := (readAtom q a w te qN ha outer (Or.inl rfl)).trans
        (sl_equality_atom_l I ⟨nte_tr,nte_tv⟩ hC ((valid a).mp ha).1 (jd a ha) hcode (Or.inr hax) (Or.inr hay))
      exact (ssat_eq_l I Z hF hH hc op hE hf hfx hfy).trans source.symm
    · obtain_dep ⟨hi',hj⟩ := hrow.refs_l I (ZF.modelsKP Z) op
      have naN := conChild q B na qN hcode ((hB na).mpr (Or.inl rfl))
      have nbN := conChild q B nb qN hcode ((hB nb).mpr (Or.inr rfl))
      have pN := negChild na p naN hna
      have rN := negChild nb r nbN hnb
      have ip := ih i' hi' p hp pN f hf a ha match₀
      have jr := ih j hj r hr rN f hf a ha match₀
      have ra := readNeg na a p naN ha hna
      have rb := readNeg nb a r nbN ha hnb
      rw [ssat_nor_l I Z hF hH hc op hf,ip,jr,readCon q a B qN ha hcode]
      constructor
      · intro h w hw
        rcases (hB w).mp hw with e|e
        · exact e.symm ▸ ra.mpr (fun h' => h (Or.inl h'))
        · exact e.symm ▸ rb.mpr (fun h' => h (Or.inr h'))
      · intro h hbad
        exact hbad.elim (ra.mp (h na ((hB na).mpr (Or.inl rfl)))) (rb.mp (h nb ((hB nb).mpr (Or.inr rfl))))
    · have iω := Vinj.1.input_mem_of_pairMember hu
      have hj := (hrow.refs_l I (ZF.modelsKP Z) op).2
      have pN := exChild q u p qN hcode
      have noWF : ∀ w, ¬Rd_entry_d q w WMap := by
        intro w hw
        obtain ⟨_,r,hc'⟩ := (rWM q w).mp hw
        exact ntx_tw (RankedRelationalTruth.tagged_injective I hcode (readBinary hc')).1
      have Ventry := (rV q u).mpr ⟨qN,p,bCode hcode⟩
      have access b (hb : M.mem b As) : RankedWFTruth.Access_d I Q q a b ↔ SL_update_d I P a b u := by
        rw [sl_queries_ordinary_l Z queries noWF ha hb]
        constructor
        · rintro ⟨w,hw,cl⟩
          obtain ⟨_,q',hc'⟩ := (rV q w).mp hw
          have e := (RankedRelationalTruth.tagged_injective I hcode (readBinary hc')).2.1
          exact e.symm ▸ cl
        · exact fun h => ⟨u,Ventry,h⟩
      rw [ssat_exists_l I Z hF hH hc op hf,readEx q a u p qN ha hcode]
      constructor
      · rintro ⟨z,f',hz,uf,ht⟩
        have hf'E := (hE f').mpr (uf.function_l I hff iω hz)
        have hval := (values u z).mpr ((perm i' u hu z).mpr hz)
        obtain_dep ⟨b,hb,upd,hbz⟩ := sl_quantifier_access I Z tables.1 valid ha hval
        have match' := sl_fol_match_update_bound_l Z Vinj hu match₀ uf upd hbz
        exact ⟨b,hb,(access b hb).mpr upd,(ih j hj p hp pN f' hf'E b hb match').mp ht⟩
      · rintro ⟨b,hb,hacc,ht⟩
        have upd := (access b hb).mp hacc
        have upd₂ := upd
        obtain ⟨_,_,z,hz,read⟩ := upd₂
        have hbz := (read u z).mpr (Or.inl ⟨rfl,rfl⟩)
        have hzX := (perm i' u hu z).mp ((values u z).mp hz)
        obtain_dep ⟨f',uf,hf'⟩ := senv_update_exists_l I Z hff iω hzX
        have hf'E := (hE f').mpr hf'
        have match' := sl_fol_match_update_bound_l Z Vinj hu match₀ uf upd hbz
        exact ⟨z,f',hzX,uf,(ih j hj p hp pN f' hf'E b hb match').mpr ht⟩
  intro i hi
  apply Classical.byContradiction
  intro bad
  obtainₛ B,hB := ⟪j∈n | ¬ SL_fol_good_bound_d(bound,V,G,F,n,X,R0,E,Nodes,As,T,j)⟫ using I
  obtain_dep ⟨k,hk,least⟩ := hF.2.1.1.least_eq_l Z.1 (fun j hj => ((hB j).mp hj).1)
    ⟨i,(hB i).mpr ⟨hi,bad⟩⟩
  have hkN := ((hB k).mp hk).1
  have ih j (hj : M.mem j k) : SL_fol_good_bound_d I bound V G F n X R0 E Nodes As T j := by
    apply Classical.byContradiction
    intro hno
    have hjB := (hB j).mpr ⟨hF.2.1.1.transitive k hkN j hj,hno⟩
    rcases least j hjB with he|hm
    · exact KP.mem_irrefl_d (ZF.modelsKP Z) k (he ▸ hj)
    · exact KP.mem_irrefl_d (ZF.modelsKP Z) k ((hF.2.1.1.mem hkN).transitive j hj k hm)
  exact ((hB k).mp hk).2 (prog_step k hkN ih)

#print axioms sl_fol_program_truth_bound_l

section Disagree
variable {𝒞 : OrderedPairConvention} (J : 𝒞.Interpretation M)
set_predicate SL_fol_disagree_d / sl_fol_disagree_m (G G' i) in M using J :=
  ⟪∃ q q', Formula.satisfies_orderedPairMem_iff(i,q,G) ∧ Formula.satisfies_orderedPairMem_iff(i,q',G') ∧
    ¬ Formula.satisfies_extensionalEq_iff_eq(q,q')⟫
end Disagree

/-- The actual translation graph is unique, needed to translate all the
sentences of a theory by Replacement without choosing witnesses. -/
theoremₛ sl_fol_program_unique_l {ω zero one te tr tn tc tx d V W F n G G'}
    (hV : M.IsSetFunctionFromTo I V ω W) (hF : Sfm_d I ω n F)
    (hG : SL_fol_program_d I zero one te tr tn tc tx d V F n G)
    (hG' : SL_fol_program_d I zero one te tr tn tc tx d V F n G') : G=G' := by
  classical
  have no : ¬ ∃ i, M.mem i n ∧ SL_fol_disagree_d I G G' i := by
    rintro ⟨i,hi,hd⟩
    obtainₛ B,hB := ⟪j∈n | SL_fol_disagree_d(G,G',j)⟫ using I
    obtain_dep ⟨k,hk,least⟩ := hF.2.1.1.least_eq_l Z.1
      (fun j hj => ((hB j).mp hj).1) ⟨i,(hB i).mpr ⟨hi,hd⟩⟩
    obtain ⟨hkN,q,q',hq,hq',hne⟩ := (hB k).mp hk
    have before j (hj : M.mem j k) p (hp : Rd_entry_d j p G) : Rd_entry_d j p G' := by
      have hjn := hF.2.1.1.transitive k hkN j hj
      obtain_dep ⟨p',hp'⟩ := (hG'.1.2.2 j).mp hjn
      have eq : p=p' := by
        apply Classical.byContradiction
        intro h
        rcases least j ((hB j).mpr ⟨hjn,p,p',hp,hp',h⟩) with he|hm
        · exact KP.mem_irrefl_d (ZF.modelsKP Z) k (he ▸ hj)
        · exact KP.mem_irrefl_d (ZF.modelsKP Z) k ((hF.2.1.1.mem hkN).transitive j hj k hm)
      exact eq.symm ▸ hp'
    obtain_dep ⟨c,hc⟩ := (hF.2.1.2.2 k).mp hkN
    have hrow := hF.2.2 k c hc
    have row := hG.2 k c q hc hq
    have row' : SL_fol_row_d I zero one te tr tn tc tx d V G' c q := by
      rcases row with hh|hh|⟨i,j,p,r,a,b,D,op,hi,hj,ha,hb,hD,hq⟩|⟨i,j,u,p,op,hi,hj,hq⟩
      · exact Or.inl hh
      · exact Or.inr (Or.inl hh)
      · obtain_dep ⟨h₁,h₂⟩ := hrow.refs_l I (ZF.modelsKP Z) op
        exact Or.inr (Or.inr (Or.inl ⟨i,j,p,r,a,b,D,op,before i h₁ p hi,before j h₂ r hj,ha,hb,hD,hq⟩))
      · have h₂ := (hrow.refs_l I (ZF.modelsKP Z) op).2
        exact Or.inr (Or.inr (Or.inr ⟨i,j,u,p,op,hi,before j h₂ p hj,hq⟩))
    exact hne (sl_fol_row_unique_l Z hV.1 hG'.1.2.1 row' (hG'.2 k c q' hc hq'))
  apply hG.1.2.1.1.eq_of_pairMember_iff Z.1 hG'.1.2.1.1
  intro i q
  constructor
  · intro h
    have hi := (hG.1.2.2 i).mpr ⟨q,h⟩
    obtain_dep ⟨q',hq'⟩ := (hG'.1.2.2 i).mp hi
    have eq : q=q' := Classical.byContradiction fun he => no ⟨i,hi,q,q',h,hq',he⟩
    exact eq.symm ▸ hq'
  · intro h
    have hi := (hG'.1.2.2 i).mpr ⟨q,h⟩
    obtain_dep ⟨q',hq'⟩ := (hG.1.2.2 i).mp hi
    have eq : q'=q := Classical.byContradiction fun he => no ⟨i,hi,q',q,hq',h,he⟩
    exact eq ▸ hq'

section Closure
variable {𝒞 : OrderedPairConvention} (J : 𝒞.Interpretation M)
set_predicate SL_fol_bind_eq_d / sl_fol_bind_eq_m (te V labels i q) in M using J :=
  ⟪∃ u l, Formula.satisfies_orderedPairMem_iff(i,u,V) ∧ Formula.satisfies_orderedPairMem_iff(i,l,labels) ∧
    RankedRelationalTruth.BinTag_d(te,q,u,l)⟫
set_predicate SL_fol_bind_set_d / sl_fol_bind_set_m (te V labels b A) in M using J :=
  ⟪∀ q, q∈A ↔ ∃ i∈b, SL_fol_bind_eq_d(te,V,labels,i,q)⟫
set_predicate SL_fol_signed_d / sl_fol_signed_m (tn pos neg tag p q) in M using J :=
  ⟪(Formula.satisfies_extensionalEq_iff_eq(tag,pos) ∧ Formula.satisfies_extensionalEq_iff_eq(p,q)) ∨
    (Formula.satisfies_extensionalEq_iff_eq(tag,neg) ∧ OrderedPairConvention.Interpretation.satisfies_code_iff(q,tn,p))⟫
set_predicate SL_fol_closed_base_d / sl_fol_closed_base_m (te tn tc pos neg tag V labels b p base) in M using J :=
  ⟪∃ A q B, SL_fol_bind_set_d(te,V,labels,b,A) ∧ SL_fol_signed_d(tn,pos,neg,tag,p,q) ∧
    (∀ w, w∈B ↔ w∈A ∨ Formula.satisfies_extensionalEq_iff_eq(w,q)) ∧
      OrderedPairConvention.Interpretation.satisfies_code_iff(base,tc,B)⟫
end Closure

/-- Actual equalities enforcing the interpretation of all variables in
the internal finite support. The index-to-equality map is definable. -/
theoremₛ sl_fol_bind_eq_exists_l {te V labels i b ω W L}
    (hV : M.IsSetFunctionFromTo I V ω W) (hlabels : M.IsSetFunctionFromTo I labels ω L)
    (hb : M.MemberSubset b ω) (hi : M.mem i b) : ∃ q, SL_fol_bind_eq_d I te V labels i q := by
  obtain_dep ⟨u,_,hu⟩ := hV.2.2 i (hb i hi)
  obtain_dep ⟨l,_,hl⟩ := hlabels.2.2 i (hb i hi)
  obtain_dep ⟨p,hp⟩ := I.total u l
  obtain_dep ⟨q,hq⟩ := I.total te p
  exact ⟨q,u,l,hu,hl,p,hp,hq⟩

theoremₛ sl_fol_bind_eq_unique_l {te V labels i q q'}
    (hV : M.IsSetFunction I V) (hl : M.IsSetFunction I labels)
    (h : SL_fol_bind_eq_d I te V labels i q) (h' : SL_fol_bind_eq_d I te V labels i q') : q=q' := by
  obtain ⟨u,l,hu,hl₀,hq⟩ := h
  obtain ⟨u',l',hu',hl',hq'⟩ := h'
  obtain rfl := hV.2 i u u' hu hu'
  obtain rfl := hl.2 i l l' hl₀ hl'
  exact sl_bin_tag_unique_l Z hq hq'

noncomputable def slBindSchema : BinarySchema 3 :=
  ⟨closedₛ sl_fol_bind_eq_m (𝒞:=kpair_convention_l) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest⟩
noncomputable def slBindEnv (te V labels : M.Domain) : Env M 3 :=
  (((⟨Fin.elim0,fun _ => te⟩ : Env M 0).push te).push V).push labels

theoremₛ sl_bind_schema_read_l (te V labels i q : M.Domain) :
    slBindSchema.denote (slBindEnv te V labels) i q ↔ SL_fol_bind_eq_d I te V labels i q := by
  simp only [slBindSchema,schema_read,sl_fol_bind_eq_sat_l I,slBindEnv,Definitional.Term.eval_newest]
  rfl

/-- Replacement/Separation supplies the genuine finite conjunction of
variable equalities, with an explicit injection into the support b. -/
theoremₛ sl_fol_bind_set_exists_l {te V labels b ω W L}
    (Vinj : M.IsSetInjectionFromTo I V ω W) (hl : M.IsSetFunctionFromTo I labels ω L)
    (hb : M.MemberSubset b ω) : ∃ A h, SL_fol_bind_set_d I te V labels b A ∧ M.IsSetInjectionFromTo I h A b := by
  have total : ∀ i, M.mem i b → ∃ q, slBindSchema.denote (slBindEnv te V labels) i q := by
    intro i hi
    obtain_dep ⟨q,hq⟩ := sl_fol_bind_eq_exists_l Z Vinj.1 hl hb hi
    exact ⟨q,(sl_bind_schema_read_l Z ..).mpr hq⟩
  obtain_dep ⟨Q,hQ⟩ := ZF.collection_exists_d Z slBindSchema (slBindEnv te V labels) b total
  obtainₛ A,hA := ⟪q∈Q | ∃ i∈b, SL_fol_bind_eq_d(te,V,labels,i,q)⟫ using I
  have read q : M.mem q A ↔ ∃ i, M.mem i b ∧ SL_fol_bind_eq_d I te V labels i q := by
    constructor
    · intro h; exact ((hA q).mp h).2
    · rintro ⟨i,hi,hq⟩
      obtain_dep ⟨q',hq',h⟩ := hQ i hi
      have eq := sl_fol_bind_eq_unique_l Z Vinj.1.1 hl.1 hq ((sl_bind_schema_read_l Z ..).mp h)
      exact (hA q).mpr ⟨eq.symm ▸ hq',i,hi,hq⟩
  obtainₛ (point) h,hf,he := ⟪q∈A ↦ i∈b | SL_fol_bind_eq_d(te,V,labels,i,q)⟫ using I
  case value =>
    intro q hq
    obtain_dep ⟨i,hi,h⟩ := (read q).mp hq
    refine ⟨i,hi,h,?_⟩
    intro i' h'
    obtain ⟨u,l,hu,hl₀,hq₀⟩ := h
    obtain ⟨u',l',hu',hl',hq'⟩ := h'
    obtain ⟨_,e,_⟩ := RankedRelationalTruth.tagged_injective I hq₀ hq'
    exact Vinj.2 i i' u hu (e.symm ▸ hu')
  exact ⟨A,h,read,⟨hf,fun q q' i hq hq' =>
    sl_fol_bind_eq_unique_l Z Vinj.1.1 hl.1 ((he q i).mp hq).2 ((he q' i).mp hq').2⟩⟩

/-- Starting from a translated FOL root, construct the conjunction of
its sign and every named-coordinate equality. Free variables are closed
by the actual finite binder recursion below. -/
theoremₛ sl_fol_closed_base_exists_l {ω te tn tc pos neg tag V W labels L b p}
    (Vinj : M.IsSetInjectionFromTo I V ω W) (hl : M.IsSetFunctionFromTo I labels ω L)
    (hb : M.MemberSubset b ω) (sign : tag=pos ∨ tag=neg) :
    ∃ base A h, SL_fol_closed_base_d I te tn tc pos neg tag V labels b p base ∧
      SL_fol_bind_set_d I te V labels b A ∧ M.IsSetInjectionFromTo I h A b := by
  obtain_dep ⟨A,h,hA,hinj⟩ := sl_fol_bind_set_exists_l Z Vinj hl hb
  have hasSigned : ∃ q, SL_fol_signed_d I tn pos neg tag p q := by
    rcases sign with eq|eq
    · exact ⟨p,Or.inl ⟨eq,rfl⟩⟩
    · obtain_dep ⟨q,hq⟩ := I.total tn p
      exact ⟨q,Or.inr ⟨eq,hq⟩⟩
  obtain_dep ⟨q,hq⟩ := hasSigned
  obtainₛ Q,hQ := ⟪{q,q}⟫
  obtainₛ B,hB := ⟪A ∪ Q⟫
  have read w : M.mem w B ↔ M.mem w A ∨ w=q :=
    (hB w).trans (or_congr Iff.rfl ((hQ w).trans ⟨fun h => h.elim id id,Or.inl⟩))
  obtain_dep ⟨base,hbase⟩ := I.total tc B
  exact ⟨base,A,h,⟨A,q,B,hA,hq,read,hbase⟩,hA,hinj⟩

#print axioms sl_fol_program_unique_l
#print axioms sl_fol_closed_base_exists_l

section PrefixClosure
variable {𝒞 : OrderedPairConvention} (J : 𝒞.Interpretation M)
set_predicate SL_prefix_some_d / sl_prefix_some_m (zero tx V base H q) in M using J :=
  ⟪∃ i, Formula.satisfies_isDomain_iff(i,H) ∧
    ((Formula.satisfies_isEmpty_iff(i) ∧ Formula.satisfies_extensionalEq_iff_eq(q,base)) ∨
     ∃ j u p, Formula.satisfies_isSuccessor_iff(i,j) ∧ Formula.satisfies_orderedPairMem_iff(j,u,V) ∧
      Formula.satisfies_orderedPairMem_iff(j,p,H) ∧ RankedRelationalTruth.BinTag_d(tx,q,u,p))⟫
set_predicate SL_prefix_step_d / sl_prefix_step_m (zero tx V base H q) in M using J :=
  ⟪SL_prefix_some_d(zero,tx,V,base,H,q) ∨ ((¬∃ p, SL_prefix_some_d(zero,tx,V,base,H,p)) ∧
    Formula.satisfies_extensionalEq_iff_eq(q,zero))⟫
set_predicate SL_prefix_trace_d / sl_prefix_trace_m (zero tx V base n G) in M using J :=
  ⟪Formula.satisfies_isSequenceOfLength_iff(G,n) ∧ Formula.satisfies_orderedPairMem_iff(zero,base,G) ∧
    ∀ i j p q, Formula.satisfies_isSuccessor_iff(j,i) → Formula.satisfies_orderedPairMem_iff(i,p,G) →
      Formula.satisfies_orderedPairMem_iff(j,q,G) →
        ∃ u, Formula.satisfies_orderedPairMem_iff(i,u,V) ∧ RankedRelationalTruth.BinTag_d(tx,q,u,p)⟫
end PrefixClosure

noncomputable def slPrefixSchema : BinarySchema 4 :=
  ⟨closedₛ sl_prefix_step_m (𝒞:=kpair_convention_l) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest⟩
noncomputable def slPrefixEnv (zero tx V base : M.Domain) : Env M 4 :=
  ((((⟨Fin.elim0,fun _ => zero⟩ : Env M 0).push zero).push tx).push V).push base

theoremₛ sl_prefix_schema_read_l (zero tx V base H q : M.Domain) :
    slPrefixSchema.denote (slPrefixEnv zero tx V base) H q ↔ SL_prefix_step_d I zero tx V base H q := by
  simp only [slPrefixSchema,schema_read,sl_prefix_step_sat_l I Z.1,slPrefixEnv,Definitional.Term.eval_newest]
  rfl

/-- Prefix construction has a genuinely definable total operator on
arbitrary ordinal histories, with a default outside the intended finite
successor steps. -/
theoremₛ sl_prefix_class_l {zero tx V base} (hV : M.IsSetFunction I V) :
    M.IsClassFunctionOnTransfiniteSequences I (SL_prefix_step_d I zero tx V base) := by
  classical
  intro H hH
  obtain ⟨i,hi⟩ := hH
  have unique q q' (h : SL_prefix_some_d I zero tx V base H q)
      (h' : SL_prefix_some_d I zero tx V base H q') : q=q' := by
    obtain ⟨r,hr,h⟩ := h
    obtain ⟨r',hr',h'⟩ := h'
    obtain rfl := hr.eq Z.1 hr'
    have ord : M.IsOrdinal r := (hr.eq Z.1 hi.2.2).symm ▸ hi.1
    rcases h with ⟨he,rfl⟩|⟨j,u,p,hj,hu,hp,hq⟩ <;>
      rcases h' with ⟨he',rfl⟩|⟨j',u',p',hj',hu',hp',hq'⟩
    · rfl
    · exact (he j' hj'.predecessor_mem).elim
    · exact (he' j hj.predecessor_mem).elim
    · obtain rfl := Structure.SuccessorOf.predecessor_eq Z.1 (ord.mem hj.predecessor_mem) hj hj'
      obtain rfl := hV.2 j u u' hu hu'
      obtain rfl := hi.2.1.2 j p p' hp hp'
      exact sl_bin_tag_unique_l Z hq hq'
  by_cases h : ∃ q, SL_prefix_some_d I zero tx V base H q
  · obtain ⟨q,hq⟩ := h
    refine ⟨q,Or.inl hq,?_⟩
    rintro q' (h'|⟨no,_⟩)
    · exact unique q' q h' hq
    · exact (no ⟨q,hq⟩).elim
  · exact ⟨zero,Or.inr ⟨h,rfl⟩,fun q hq => hq.elim (fun hq => (h ⟨q,hq⟩).elim) And.right⟩

/-- The actual finite prefix of all quantifiers exists on the object's
omega: `G(0)=base`, `G(i+1)=∃v_i G(i)`. No external list of binders is
assumed. The returned root is at the model-owned support bound b. -/
theoremₛ sl_prefix_trace_exists_l {ω zero tx V W base b}
    (hω : M.IsOmega ω) (hz : ∀ x, ¬M.mem x zero) (hV : M.IsSetFunctionFromTo I V ω W)
    (hb : M.mem b ω) : ∃ n G root, M.SuccessorOf n b ∧ SL_prefix_trace_d I zero tx V base n G ∧ Rd_entry_d b root G := by
  obtain_dep ⟨n,hn,hnω⟩ := hω.1.2 b hb
  have on := hω.members_areOrdinals (ZF.modelsKP Z) n hnω
  have zN : M.mem zero n := by
    obtain_dep ⟨z,hez,hzω⟩ := hω.1.1
    have eq := Z.1.eq_of_same_members zero z (fun x => iff_of_false (hz x) (hez x))
    have zω := eq.symm ▸ hzω
    have zsub : M.MemberSubset zero b := fun x hx => (hz x hx).elim
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) (hω.members_areOrdinals (ZF.modelsKP Z) zero zω)
      (hω.members_areOrdinals (ZF.modelsKP Z) b hb) with he|hh|hh
    · exact he.symm ▸ hn.predecessor_mem
    · exact on.transitive b hn.predecessor_mem zero hh
    · exact (hz b hh).elim
  let ρ := slPrefixEnv zero tx V base
  have eq : slPrefixSchema.denote ρ = SL_prefix_step_d I zero tx V base :=
    funext fun H => funext fun q => propext (sl_prefix_schema_read_l Z ..)
  have proper : M.IsClassFunctionOnTransfiniteSequences I (slPrefixSchema.denote ρ) := by
    rw [eq]
    exact sl_prefix_class_l Z hV.1
  obtain_dep ⟨G,hG⟩ := ZF.recursiveSequence_exists Z I ρ slPrefixSchema proper on
  rw [eq] at hG
  obtain_dep ⟨root,hroot⟩ := (hG.1.2.2 b).mp hn.predecessor_mem
  obtain_dep ⟨q,hq⟩ := (hG.1.2.2 zero).mp zN
  obtain_dep ⟨H,res,step⟩ := hG.2 zero zN q hq
  have hH := hG.restriction zN res
  have baseRead : Rd_entry_d zero base G := by
    rcases step with ⟨r,hr,h⟩|⟨no,_⟩
    · obtain rfl := hr.eq Z.1 hH.1.2.2
      rcases h with ⟨_,eq⟩|⟨j,u,p,hs,_,_,_⟩
      · exact eq ▸ hq
      · exact (hz j hs.predecessor_mem).elim
    · exact (no ⟨base,zero,hH.1.2.2,Or.inl ⟨hz,rfl⟩⟩).elim
  refine ⟨n,G,root,hn,⟨hG.1,baseRead,?_⟩,hroot⟩
  intro i j p q hs hp hqj
  have hj := (hG.1.2.2 j).mpr ⟨q,hqj⟩
  obtain_dep ⟨cut,rs,st⟩ := hG.2 j hj q hqj
  have hcut := hG.restriction hj rs
  have iω := (hω.isOrdinal (ZF.modelsKP Z)).transitive n hnω i (on.transitive j hj i hs.predecessor_mem)
  obtain_dep ⟨u,_,hu⟩ := hV.2.2 i iω
  have piCut := (rs.2 i p).mpr ⟨hs.predecessor_mem,hp⟩
  obtain_dep ⟨w,hw⟩ := I.total u p
  obtain_dep ⟨q',hq'⟩ := I.total tx w
  rcases st with ⟨r,hr,h⟩|⟨no,_⟩
  · obtain rfl := hr.eq Z.1 hcut.1.2.2
    rcases h with ⟨he,_⟩|⟨i',u',p',hs',hu',hp',hcode⟩
    · exact (he i hs.predecessor_mem).elim
    · obtain rfl := Structure.SuccessorOf.predecessor_eq Z.1 (hω.members_areOrdinals (ZF.modelsKP Z) i iω) hs hs'
      obtain rfl := hV.1.2 i u u' hu hu'
      obtain rfl := hcut.1.2.1.2 i p p' piCut hp'
      exact ⟨u,hu,hcode⟩
  · exact (no ⟨q',j,hcut.1.2.2,Or.inr ⟨i,u,p,hs,hu,piCut,w,hw,hq'⟩⟩).elim

#print axioms sl_prefix_trace_exists_l
end YesMetaZFC.SetTheory.Internal
