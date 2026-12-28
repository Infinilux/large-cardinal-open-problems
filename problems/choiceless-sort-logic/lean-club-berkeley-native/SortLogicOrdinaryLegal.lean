import SortLogicNativeFOLSentence
import SortLogicLegalNames

/-! Actual ordinary constructor legality for the source syntax. A
parent's legal child supports are collected by ZF Collection (without
choice) and the union is again a genuine full child-closed support. -/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
include Z

set_predicate SL_legal_support_d / sl_legal_support_m
    (ω μ te tr tv tn tc tx tw ts L p N) in M using I, Z.1, Z :=
  ⟪p∈N ∧ SL_full_closed_d(tn,tc,tx,tw,ts,N) ∧
    ∀ q∈N, SL_node_names_d(ω,te,tr,tv,tx,tw,ts,L,q) ∧
      ∀ A, SL_u_code_d(tc,q,A) → ∃ ν∈μ, ∃ g,
        Formula.satisfies_isInjectionFromTo_iff(g,A,ν)⟫

noncomputable def slLegalSupportSchema : BinarySchema 11 :=
  ⟨closedₛ sl_legal_support_m (.bound 12) (.bound 11) (.bound 10) (.bound 9) (.bound 8) (.bound 7)
    (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest⟩
noncomputable def slLegalSupportEnv (ω μ te tr tv tn tc tx tw ts L : M.Domain) : Env M 11 :=
  (((((((((((⟨Fin.elim0,fun _ => ω⟩ : Env M 0).push ω).push μ).push te).push tr).push tv).push tn).push tc).push tx).push tw).push ts).push L

theoremₛ sl_legal_support_schema_read_l (ω μ te tr tv tn tc tx tw ts L p N : M.Domain) :
    slLegalSupportSchema.denote (slLegalSupportEnv ω μ te tr tv tn tc tx tw ts L) p N ↔
      SL_legal_support_d Z ω μ te tr tv tn tc tx tw ts L p N := by
  simp only [slLegalSupportSchema,schema_read,sl_legal_support_sat_l Z,slLegalSupportEnv,Definitional.Term.eval_newest]
  rfl

/-- Actual legal-support combination at a node, with arbitrarily many
children. No selected sequence of child supports is presumed. -/
theoremₛ sl_legal_parent_l {ω μ te tr tv tn tc tx tw ts L p}
    (names : SL_node_names_d Z ω te tr tv tx tw ts L p)
    (width : ∀ A, SL_u_code_d tc p A → ∃ ν, M.mem ν μ ∧ ∃ g, M.IsSetInjectionFromTo I g A ν)
    (children : ∀ q, SL_full_child_d tn tc tx tw ts p q → SL_legal_raw_d Z ω μ te tr tv tn tc tx tw ts L q) :
    SL_legal_raw_d Z ω μ te tr tv tn tc tx tw ts L p := by
  obtainₛ D,hD := ⟪{p,p}⟫
  obtain_dep ⟨U,hU⟩ := ZF.tc_exists_l I Z D
  have pU := hU.1 D hU.2.1 p ((hD p).mpr (Or.inl rfl))
  obtainₛ Q,hQ := ⟪q∈U | SL_full_child_d(tn,tc,tx,tw,ts,p,q)⟫
  have all : ∀ q, M.mem q Q → ∃ B, slLegalSupportSchema.denote (slLegalSupportEnv ω μ te tr tv tn tc tx tw ts L) q B := by
    intro q hq
    obtain_dep ⟨B,hB⟩ := children q ((hQ q).mp hq).2
    exact ⟨B,(sl_legal_support_schema_read_l Z ..).mpr hB⟩
  obtain_dep ⟨W,hW⟩ := ZF.collection_exists_d Z slLegalSupportSchema (slLegalSupportEnv ω μ te tr tv tn tc tx tw ts L) Q all
  obtainₛ K,hK := ⟪B∈W | ∃ q∈Q, SL_legal_support_d(ω,μ,te,tr,tv,tn,tc,tx,tw,ts,L,q,B)⟫
  obtainₛ union,hUnion := ⟪⋃K⟫
  obtainₛ N,hN := ⟪D∪union⟫
  have pN := (hN p).mpr (Or.inl ((hD p).mpr (Or.inl rfl)))
  have inUnion x (hx : M.mem x union) : ∃ B, M.mem B K ∧ M.mem x B ∧
      ∃ q, M.mem q Q ∧ SL_legal_support_d Z ω μ te tr tv tn tc tx tw ts L q B := by
    obtain ⟨B,hB,hxB⟩ := (hUnion x).mp hx
    exact ⟨B,hB,hxB,((hK B).mp hB).2⟩
  refine ⟨N,pN,?_,?_⟩
  · intro x hx q hq
    rcases (hN x).mp hx with hx|hx
    · have eq := ((hD x).mp hx).elim id id
      subst x
      have qQ := (hQ q).mpr ⟨sl_full_child_transitive_l hU.1 pU hq,hq⟩
      obtain_dep ⟨B,hBW,hs⟩ := hW q qQ
      have hs' := (sl_legal_support_schema_read_l Z ..).mp hs
      have BK := (hK B).mpr ⟨hBW,q,qQ,hs'⟩
      exact (hN q).mpr (Or.inr ((hUnion q).mpr ⟨B,BK,hs'.1⟩))
    · obtain ⟨B,hBK,hxB,q',hq'Q,hs⟩ := inUnion x hx
      exact (hN q).mpr (Or.inr ((hUnion q).mpr ⟨B,hBK,hs.2.1 x hxB q hq⟩))
  · intro x hx
    rcases (hN x).mp hx with hx|hx
    · have eq := ((hD x).mp hx).elim id id
      subst x
      exact ⟨names,width⟩
    · obtain ⟨B,hBK,hxB,q',hq'Q,hs⟩ := inUnion x hx
      exact hs.2.2 x hxB

/-- A uniform helper for the three name-carrying ordinary tags.
Other source tags are excluded by the actual outer pair. -/
theoremₛ sl_ordinary_names_outer_l {ω te tr tv tx tw ts L p tag w}
    (outer : KPair_d M p tag w) (noTV : tag≠tv) (noWF : tag≠tw) (noSort : tag≠ts)
    (eqData : tag=te → ∀ x y, KPair_d M w x y → M.mem x L ∧ M.mem y L)
    (relData : tag=tr → ∀ s f, KPair_d M w s f → M.mem s L ∧ ∃ n, M.mem n ω ∧ M.IsSetFunctionFromTo I f n L)
    (exData : tag=tx → ∀ v q, KPair_d M w v q → M.mem v L) :
    SL_node_names_d Z ω te tr tv tx tw ts L p := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rintro x y ⟨u,hu,hp⟩
    obtain ⟨e,e'⟩ := kpair_injective_l M outer hp
    exact eqData e x y (e'.symm ▸ hu)
  · rintro s f ⟨u,hu,hp⟩
    obtain ⟨e,e'⟩ := kpair_injective_l M outer hp
    exact relData e s f (e'.symm ▸ hu)
  · rintro s f ⟨u,hu,hp⟩
    exact (noTV (kpair_injective_l M outer hp).1).elim
  · rintro v q ⟨u,hp,hu⟩
    obtain ⟨e,e'⟩ := kpair_injective_l M outer hp
    exact exData e v q (e'.symm ▸ hu)
  · rintro v q ⟨u,hp,hu⟩
    exact (noWF (kpair_injective_l M outer hp).1).elim
  · rintro v q ⟨u,hp,hu⟩
    exact (noSort (kpair_injective_l M outer hp).1).elim

/-- An ordinary equality atom is genuinely legal in a vocabulary
containing both of its variable/constant labels. -/
theoremₛ sl_legal_eq_l {ω μ te tr tv tn tc tx tw ts L p x y}
    (tags : List.Nodup [te,tr,tv,tn,tc,tx,tw,ts])
    (code : RankedRelationalTruth.BinTag_d I te p x y) (hx : M.mem x L) (hy : M.mem y L) :
    SL_legal_raw_d Z ω μ te tr tv tn tc tx tw ts L p := by
  obtain ⟨w,hw,outer⟩ := code
  have ntr : te≠tr := fun h => (by decide : (0:Nat)≠1) (tags.eq_of_getElem_eq (i:=0) (j:=1) (by simp) (by simp) h)
  have ntv : te≠tv := fun h => (by decide : (0:Nat)≠2) (tags.eq_of_getElem_eq (i:=0) (j:=2) (by simp) (by simp) h)
  have ntn : te≠tn := fun h => (by decide : (0:Nat)≠3) (tags.eq_of_getElem_eq (i:=0) (j:=3) (by simp) (by simp) h)
  have ntc : te≠tc := fun h => (by decide : (0:Nat)≠4) (tags.eq_of_getElem_eq (i:=0) (j:=4) (by simp) (by simp) h)
  have ntx : te≠tx := fun h => (by decide : (0:Nat)≠5) (tags.eq_of_getElem_eq (i:=0) (j:=5) (by simp) (by simp) h)
  have ntw : te≠tw := fun h => (by decide : (0:Nat)≠6) (tags.eq_of_getElem_eq (i:=0) (j:=6) (by simp) (by simp) h)
  have nts : te≠ts := fun h => (by decide : (0:Nat)≠7) (tags.eq_of_getElem_eq (i:=0) (j:=7) (by simp) (by simp) h)
  apply sl_legal_parent_l Z (sl_ordinary_names_outer_l Z outer ntv ntw nts
    (fun _ x' y' h => by obtain ⟨rfl,rfl⟩ := kpair_injective_l M h hw; exact ⟨hx,hy⟩)
    (fun e _ _ _ => (ntr e).elim) (fun e _ _ _ => (ntx e).elim))
  · intro A hc
    exact (ntc (kpair_injective_l M outer hc).1).elim
  · intro q hc
    have e := sl_full_child_outer_l outer hc
    simp only [ntn,ntc,ntx,ntw,nts,false_and,or_false] at e

/-- An actual finite-arity relation atom is legal. -/
theoremₛ sl_legal_rel_l {ω μ te tr tv tn tc tx tw ts L p d f n}
    (tags : List.Nodup [te,tr,tv,tn,tc,tx,tw,ts])
    (code : RankedRelationalTruth.BinTag_d I tr p d f) (hd : M.mem d L)
    (hn : M.mem n ω) (hf : M.IsSetFunctionFromTo I f n L) :
    SL_legal_raw_d Z ω μ te tr tv tn tc tx tw ts L p := by
  obtain ⟨w,hw,outer⟩ := code
  have nte : tr≠te := fun h => (by decide : (1:Nat)≠0) (tags.eq_of_getElem_eq (i:=1) (j:=0) (by simp) (by simp) h)
  have ntv : tr≠tv := fun h => (by decide : (1:Nat)≠2) (tags.eq_of_getElem_eq (i:=1) (j:=2) (by simp) (by simp) h)
  have ntn : tr≠tn := fun h => (by decide : (1:Nat)≠3) (tags.eq_of_getElem_eq (i:=1) (j:=3) (by simp) (by simp) h)
  have ntc : tr≠tc := fun h => (by decide : (1:Nat)≠4) (tags.eq_of_getElem_eq (i:=1) (j:=4) (by simp) (by simp) h)
  have ntx : tr≠tx := fun h => (by decide : (1:Nat)≠5) (tags.eq_of_getElem_eq (i:=1) (j:=5) (by simp) (by simp) h)
  have ntw : tr≠tw := fun h => (by decide : (1:Nat)≠6) (tags.eq_of_getElem_eq (i:=1) (j:=6) (by simp) (by simp) h)
  have nts : tr≠ts := fun h => (by decide : (1:Nat)≠7) (tags.eq_of_getElem_eq (i:=1) (j:=7) (by simp) (by simp) h)
  apply sl_legal_parent_l Z (sl_ordinary_names_outer_l Z outer ntv ntw nts
    (fun e _ _ _ => (nte e).elim)
    (fun _ s f' h => by obtain ⟨rfl,rfl⟩ := kpair_injective_l M h hw; exact ⟨hd,n,hn,hf⟩)
    (fun e _ _ _ => (ntx e).elim))
  · intro A hc
    exact (ntc (kpair_injective_l M outer hc).1).elim
  · intro q hc
    have e := sl_full_child_outer_l outer hc
    simp only [ntn,ntc,ntx,ntw,nts,false_and,or_false] at e

/-- Ordinary negation inherits the precise source child support. -/
theoremₛ sl_legal_neg_l {ω μ te tr tv tn tc tx tw ts L p q}
    (tags : List.Nodup [te,tr,tv,tn,tc,tx,tw,ts]) (code : KPair_d M p tn q)
    (hq : SL_legal_raw_d Z ω μ te tr tv tn tc tx tw ts L q) : SL_legal_raw_d Z ω μ te tr tv tn tc tx tw ts L p := by
  have nte : tn≠te := fun h => (by decide : (3:Nat)≠0) (tags.eq_of_getElem_eq (i:=3) (j:=0) (by simp) (by simp) h)
  have ntr : tn≠tr := fun h => (by decide : (3:Nat)≠1) (tags.eq_of_getElem_eq (i:=3) (j:=1) (by simp) (by simp) h)
  have ntv : tn≠tv := fun h => (by decide : (3:Nat)≠2) (tags.eq_of_getElem_eq (i:=3) (j:=2) (by simp) (by simp) h)
  have ntc : tn≠tc := fun h => (by decide : (3:Nat)≠4) (tags.eq_of_getElem_eq (i:=3) (j:=4) (by simp) (by simp) h)
  have ntx : tn≠tx := fun h => (by decide : (3:Nat)≠5) (tags.eq_of_getElem_eq (i:=3) (j:=5) (by simp) (by simp) h)
  have ntw : tn≠tw := fun h => (by decide : (3:Nat)≠6) (tags.eq_of_getElem_eq (i:=3) (j:=6) (by simp) (by simp) h)
  have nts : tn≠ts := fun h => (by decide : (3:Nat)≠7) (tags.eq_of_getElem_eq (i:=3) (j:=7) (by simp) (by simp) h)
  apply sl_legal_parent_l Z (sl_ordinary_names_outer_l Z code ntv ntw nts
    (fun e _ _ _ => (nte e).elim) (fun e _ _ _ => (ntr e).elim) (fun e _ _ _ => (ntx e).elim))
  · intro A hc
    exact (ntc (kpair_injective_l M code hc).1).elim
  · intro r hc
    have e := sl_full_child_outer_l code hc
    simp only [ntc,ntx,ntw,nts,false_and,or_false,true_and] at e
    exact e.symm ▸ hq

/-- A conjunction of genuinely legal children with a genuine small
constituent set is a legal source formula. -/
theoremₛ sl_legal_con_l {ω μ te tr tv tn tc tx tw ts L p A ν g}
    (tags : List.Nodup [te,tr,tv,tn,tc,tx,tw,ts]) (code : KPair_d M p tc A)
    (hν : M.mem ν μ) (inj : M.IsSetInjectionFromTo I g A ν)
    (children : ∀ q, M.mem q A → SL_legal_raw_d Z ω μ te tr tv tn tc tx tw ts L q) :
    SL_legal_raw_d Z ω μ te tr tv tn tc tx tw ts L p := by
  have nte : tc≠te := fun h => (by decide : (4:Nat)≠0) (tags.eq_of_getElem_eq (i:=4) (j:=0) (by simp) (by simp) h)
  have ntr : tc≠tr := fun h => (by decide : (4:Nat)≠1) (tags.eq_of_getElem_eq (i:=4) (j:=1) (by simp) (by simp) h)
  have ntv : tc≠tv := fun h => (by decide : (4:Nat)≠2) (tags.eq_of_getElem_eq (i:=4) (j:=2) (by simp) (by simp) h)
  have ntn : tc≠tn := fun h => (by decide : (4:Nat)≠3) (tags.eq_of_getElem_eq (i:=4) (j:=3) (by simp) (by simp) h)
  have ntx : tc≠tx := fun h => (by decide : (4:Nat)≠5) (tags.eq_of_getElem_eq (i:=4) (j:=5) (by simp) (by simp) h)
  have ntw : tc≠tw := fun h => (by decide : (4:Nat)≠6) (tags.eq_of_getElem_eq (i:=4) (j:=6) (by simp) (by simp) h)
  have nts : tc≠ts := fun h => (by decide : (4:Nat)≠7) (tags.eq_of_getElem_eq (i:=4) (j:=7) (by simp) (by simp) h)
  apply sl_legal_parent_l Z (sl_ordinary_names_outer_l Z code ntv ntw nts
    (fun e _ _ _ => (nte e).elim) (fun e _ _ _ => (ntr e).elim) (fun e _ _ _ => (ntx e).elim))
  · intro A' hc
    exact ⟨ν,hν,g,(kpair_injective_l M code hc).2 ▸ inj⟩
  · intro q hc
    have e := sl_full_child_outer_l code hc
    simp only [ntn,ntx,ntw,nts,false_and,or_false,false_or,true_and] at e
    exact children q e

/-- Ordinary existential quantification is legal when its variable label
belongs to the vocabulary and its sole child is legal. -/
theoremₛ sl_legal_ex_l {ω μ te tr tv tn tc tx tw ts L p v q}
    (tags : List.Nodup [te,tr,tv,tn,tc,tx,tw,ts]) (code : RankedRelationalTruth.BinTag_d I tx p v q)
    (hv : M.mem v L) (hq : SL_legal_raw_d Z ω μ te tr tv tn tc tx tw ts L q) :
    SL_legal_raw_d Z ω μ te tr tv tn tc tx tw ts L p := by
  obtain ⟨w,hw,outer⟩ := code
  have nte : tx≠te := fun h => (by decide : (5:Nat)≠0) (tags.eq_of_getElem_eq (i:=5) (j:=0) (by simp) (by simp) h)
  have ntr : tx≠tr := fun h => (by decide : (5:Nat)≠1) (tags.eq_of_getElem_eq (i:=5) (j:=1) (by simp) (by simp) h)
  have ntv : tx≠tv := fun h => (by decide : (5:Nat)≠2) (tags.eq_of_getElem_eq (i:=5) (j:=2) (by simp) (by simp) h)
  have ntn : tx≠tn := fun h => (by decide : (5:Nat)≠3) (tags.eq_of_getElem_eq (i:=5) (j:=3) (by simp) (by simp) h)
  have ntc : tx≠tc := fun h => (by decide : (5:Nat)≠4) (tags.eq_of_getElem_eq (i:=5) (j:=4) (by simp) (by simp) h)
  have ntw : tx≠tw := fun h => (by decide : (5:Nat)≠6) (tags.eq_of_getElem_eq (i:=5) (j:=6) (by simp) (by simp) h)
  have nts : tx≠ts := fun h => (by decide : (5:Nat)≠7) (tags.eq_of_getElem_eq (i:=5) (j:=7) (by simp) (by simp) h)
  apply sl_legal_parent_l Z (sl_ordinary_names_outer_l Z outer ntv ntw nts
    (fun e _ _ _ => (nte e).elim) (fun e _ _ _ => (ntr e).elim)
    (fun _ v' q' h => (kpair_injective_l M h hw).1.symm ▸ hv))
  · intro A hc
    exact (ntc (kpair_injective_l M outer hc).1).elim
  · intro r hc
    have e := sl_full_child_outer_l outer hc
    simp only [ntn,ntc,ntw,nts,false_and,or_false,false_or,true_and] at e
    obtain ⟨v',h⟩ := e
    exact (kpair_injective_l M h hw).2.symm ▸ hq

#print axioms sl_legal_parent_l
#print axioms sl_legal_ex_l

/-- Legal source rows for the actual internally finite FOL program.
Only binary conjunctions occur in the normalization of NOR. -/
set_predicate SL_program_legal_row_d / sl_program_legal_row_m
    (ω μ te tr tv tn tc tx tw ts L G i) in M using I, Z.1, Z :=
  ⟪∀ q, Formula.satisfies_orderedPairMem_iff(i,q,G) → SL_legal_raw_d(ω,μ,te,tr,tv,tn,tc,tx,tw,ts,L,q)⟫

theoremₛ sl_fol_program_legal_l {ω μ zero one two te tr tv tn tc tx tw ts d V W L F n G}
    (tags : List.Nodup [te,tr,tv,tn,tc,tx,tw,ts]) (hne : zero≠one)
    (hMem : ∀ x, M.mem x two ↔ x=zero ∨ x=one) (h2ω : M.mem two ω) (h2μ : M.mem two μ)
    (dL : M.mem d L) (Vinj : M.IsSetInjectionFromTo I V ω W) (hWL : M.MemberSubset W L)
    (hF : Sfm_d I ω n F) (prog : SL_fol_program_d I zero one te tr tn tc tx d V F n G) :
    ∀ i, M.mem i n → SL_program_legal_row_d Z ω μ te tr tv tn tc tx tw ts L G i := by
  classical
  have varL i u (hu : Rd_entry_d i u V) := hWL u (Vinj.1.output_mem_of_pairMember hu)
  have step i (hi : M.mem i n)
      (ih : ∀ j, M.mem j i → SL_program_legal_row_d Z ω μ te tr tv tn tc tx tw ts L G j) :
      SL_program_legal_row_d Z ω μ te tr tv tn tc tx tw ts L G i := by
    intro q hq
    obtain_dep ⟨c,hc⟩ := (hF.2.1.2.2 i).mp hi
    have hrow := hF.2.2 i c hc
    rcases prog.2 i c q hc hq with ⟨i',j,u,v,f,op,hu,hv,hf,hq⟩|⟨i',j,u,v,op,hu,hv,hq⟩|
      ⟨i',j,p,r,a,b,B,op,hp,hr,ha,hb,hB,hq⟩|⟨i',j,u,p,op,hu,hp,hq⟩
    · exact sl_legal_rel_l Z tags hq dL h2ω (sl_two_tuple_function_l Z hne hMem hf (varL i' u hu) (varL j v hv))
    · exact sl_legal_eq_l Z tags hq (varL i' u hu) (varL j v hv)
    · obtain_dep ⟨hi',hj⟩ := hrow.refs_l I (ZF.modelsKP Z) op
      obtain_dep ⟨hBsmall,injB⟩ := sl_doubleton_injection_l Z hB hne ((hMem zero).mpr (Or.inl rfl)) ((hMem one).mpr (Or.inr rfl))
      exact sl_legal_con_l Z tags hq h2μ injB (fun s hs => ((hB s).mp hs).elim
        (fun e => e.symm ▸ sl_legal_neg_l Z tags ha (ih i' hi' p hp))
        (fun e => e.symm ▸ sl_legal_neg_l Z tags hb (ih j hj r hr)))
    · have hj := (hrow.refs_l I (ZF.modelsKP Z) op).2
      exact sl_legal_ex_l Z tags hq (varL i' u hu) (ih j hj p hp)
  intro i hi
  apply Classical.byContradiction
  intro bad
  obtainₛ B,hB := ⟪j∈n | ¬ SL_program_legal_row_d(ω,μ,te,tr,tv,tn,tc,tx,tw,ts,L,G,j)⟫
  obtain_dep ⟨k,hk,least⟩ := hF.2.1.1.least_eq_l Z.1 (fun j hj => ((hB j).mp hj).1)
    ⟨i,(hB i).mpr ⟨hi,bad⟩⟩
  have hkN := ((hB k).mp hk).1
  have ih j (hj : M.mem j k) : SL_program_legal_row_d Z ω μ te tr tv tn tc tx tw ts L G j := by
    apply Classical.byContradiction
    intro hno
    have hjB := (hB j).mpr ⟨hF.2.1.1.transitive k hkN j hj,hno⟩
    rcases least j hjB with he|hm
    · exact KP.mem_irrefl_d (ZF.modelsKP Z) k (he ▸ hj)
    · exact KP.mem_irrefl_d (ZF.modelsKP Z) k ((hF.2.1.1.mem hkN).transitive j hj k hm)
  exact ((hB k).mp hk).2 (step k hkN ih)

/-- Adding one possible constituent to an actual small support uses a
native injection into b+1. If it duplicates an existing constituent,
its old index is retained. -/
set_predicate SL_adjoin_value_d / sl_adjoin_value_m (A h b x z) in M using I :=
  ⟪(x∈A ∧ Formula.satisfies_orderedPairMem_iff(x,z,h)) ∨
    (¬x∈A ∧ Formula.satisfies_extensionalEq_iff_eq(z,b))⟫

theoremₛ sl_adjoin_injection_l {A B q h b nb}
    (hB : ∀ w, M.mem w B ↔ M.mem w A ∨ w=q)
    (hs : M.SuccessorOf nb b) (inj : M.IsSetInjectionFromTo I h A b) :
    ∃ g, M.IsSetInjectionFromTo I g B nb := by
  classical
  obtainₛ (point) g,hg,read := ⟪x∈B ↦ z∈nb | SL_adjoin_value_d(A,h,b,x,z)⟫ using I
  case value =>
    intro x hx
    by_cases ha : M.mem x A
    · obtain_dep ⟨z,hzb,hxz⟩ := inj.1.2.2 x ha
      exact ⟨z,(hs z).mpr (Or.inl hzb),Or.inl ⟨ha,hxz⟩,fun z' h' => h'.elim
        (fun h => inj.1.1.2 x z z' hxz h.2) (fun h => (h.1 ha).elim)⟩
    · exact ⟨b,hs.predecessor_mem,Or.inr ⟨ha,rfl⟩,fun z' h' => h'.elim (fun h => (ha h.1).elim) (fun h => h.2.symm)⟩
  refine ⟨g,hg,?_⟩
  intro x y z hx hy
  obtain ⟨hxB,hx'⟩ := (read x z).mp hx
  obtain ⟨hyB,hy'⟩ := (read y z).mp hy
  rcases hx' with ⟨hxA,hxz⟩|⟨hxA,hz⟩ <;> rcases hy' with ⟨hyA,hyz⟩|⟨hyA,hz'⟩
  · exact inj.2 x y z hxz hyz
  · exact (KP.mem_irrefl_d (ZF.modelsKP Z) b (hz' ▸ inj.1.output_mem_of_pairMember hxz)).elim
  · exact (KP.mem_irrefl_d (ZF.modelsKP Z) b (hz ▸ inj.1.output_mem_of_pairMember hyz)).elim
  · exact (((hB x).mp hxB).resolve_left hxA).trans (((hB y).mp hyB).resolve_left hyA).symm

/-- Source legality of the closed-binder base (signed row and actual
internal finite conjunction of equalities). -/
theoremₛ sl_fol_base_legal_l {ω μ te tr tv tn tc tx tw ts L pos neg tag V W labels P b nb p base}
    (tags : List.Nodup [te,tr,tv,tn,tc,tx,tw,ts])
    (Vinj : M.IsSetInjectionFromTo I V ω W) (hl : M.IsSetFunctionFromTo I labels ω P)
    (hWL : M.MemberSubset W L) (hPL : M.MemberSubset P L) (hb : M.MemberSubset b ω)
    (hs : M.SuccessorOf nb b) (hnb : M.mem nb μ)
    (code : SL_fol_closed_base_d I te tn tc pos neg tag V labels b p base)
    (legal : SL_legal_raw_d Z ω μ te tr tv tn tc tx tw ts L p) :
    SL_legal_raw_d Z ω μ te tr tv tn tc tx tw ts L base := by
  obtain ⟨A,q,B,hA,hq,hB,hbase⟩ := code
  obtain_dep ⟨A',h,hA',hinj⟩ := sl_fol_bind_set_exists_l Z Vinj hl hb
  have eqA := Z.1.eq_of_same_members A' A (fun q => (hA' q).trans (hA q).symm)
  subst A'
  obtain_dep ⟨g,inj⟩ := sl_adjoin_injection_l Z hB hs hinj
  apply sl_legal_con_l Z tags hbase hnb inj
  intro w hw
  rcases (hB w).mp hw with h|e
  · obtain ⟨i,hi,u,l,hu,hl₀,he⟩ := (hA w).mp h
    exact sl_legal_eq_l Z tags he (hWL u (Vinj.1.output_mem_of_pairMember hu)) (hPL l (hl.output_mem_of_pairMember hl₀))
  · subst w
    rcases hq with ⟨_,rfl⟩|⟨_,code⟩
    · exact legal
    · exact sl_legal_neg_l Z tags code legal

/-- Every row of the actual finite binder prefix is source legal. -/
theoremₛ sl_prefix_legal_l {ω μ zero te tr tv tn tc tx tw ts L V W base n G}
    (hω : M.IsOmega ω) (hz : ∀ x, ¬M.mem x zero) (hnω : M.mem n ω)
    (tags : List.Nodup [te,tr,tv,tn,tc,tx,tw,ts])
    (Vinj : M.IsSetInjectionFromTo I V ω W) (hWL : M.MemberSubset W L)
    (trace : SL_prefix_trace_d I zero tx V base n G)
    (legal : SL_legal_raw_d Z ω μ te tr tv tn tc tx tw ts L base) :
    ∀ i, M.mem i n → SL_program_legal_row_d Z ω μ te tr tv tn tc tx tw ts L G i := by
  have all : ∀ i, M.mem i ω → M.mem i n → SL_program_legal_row_d Z ω μ te tr tv tn tc tx tw ts L G i := by
    apply hω.induction (fun i => M.mem i n → SL_program_legal_row_d Z ω μ te tr tv tn tc tx tw ts L G i)
    · obtainₛ A,hA := ⟪i∈ω | i∈n → SL_program_legal_row_d(ω,μ,te,tr,tv,tn,tc,tx,tw,ts,L,G,i)⟫
      exact ⟨A,hA⟩
    · intro z hz₀ _ q hq
      have e := Z.1.eq_of_same_members z zero (fun x => iff_of_false (hz₀ x) (hz x))
      subst z
      have eq := trace.1.2.1.2 zero q base hq trace.2.1
      exact eq.symm ▸ legal
    · intro i hi ih j hs hjN q hq
      have hiN := trace.1.1.transitive j hjN i hs.predecessor_mem
      obtain_dep ⟨p,hp⟩ := (trace.1.2.2 i).mp hiN
      obtain_dep ⟨u,hu,code⟩ := trace.2.2 i j p q hs hp hq
      exact sl_legal_ex_l Z tags code (hWL u (Vinj.1.output_mem_of_pairMember hu)) (ih hiN p hp)
  exact fun i hi => all i ((hω.isOrdinal (ZF.modelsKP Z)).transitive n hnω i hi) hi

/-- The actual closed translation is legal source syntax at every
μ whose elements include the model's internal naturals. -/
theoremₛ sl_fol_sentence_legal_l {ω μ zero one two te tr tv tn tc tx tw ts d pos neg tag V W labels P L b F n r root}
    (hω : M.IsOmega ω) (hz : ∀ x, ¬M.mem x zero) (hωμ : M.MemberSubset ω μ)
    (tags : List.Nodup [te,tr,tv,tn,tc,tx,tw,ts]) (hne : zero≠one)
    (hMem : ∀ x, M.mem x two ↔ x=zero ∨ x=one) (h2ω : M.mem two ω)
    (Vinj : M.IsSetInjectionFromTo I V ω W) (hl : M.IsSetFunctionFromTo I labels ω P)
    (dL : M.mem d L) (hWL : M.MemberSubset W L) (hPL : M.MemberSubset P L)
    (hb : M.mem b ω) (hF : Sfm_d I ω n F) (hr : M.mem r n)
    (translation : SL_fol_sentence_d I zero one te tr tn tc tx d pos neg tag V labels b F n r root) :
    SL_legal_raw_d Z ω μ te tr tv tn tc tx tw ts L root := by
  obtain ⟨G,p,base,nb,Q,prog,hp,hbase,hs,trace,entry⟩ := translation
  obtain_dep ⟨nb',hs',hnbω⟩ := hω.1.2 b hb
  have e := Structure.SuccessorOf.eq Z.1 hs hs'
  have nbω : M.mem nb ω := e.symm ▸ hnbω
  have legal := sl_fol_program_legal_l Z tags hne hMem h2ω (hωμ two h2ω) dL Vinj hWL hF prog r hr p hp
  have baselegal := sl_fol_base_legal_l Z tags Vinj hl hWL hPL ((hω.isOrdinal (ZF.modelsKP Z)).transitive b hb) hs (hωμ nb nbω) hbase legal
  exact sl_prefix_legal_l Z hω hz nbω tags Vinj hWL trace baselegal b hs.predecessor_mem root entry

theoremₛ sl_fol_constraint_legal_l {ω μ P zero one two te tr tv tn tc tx tw ts d pos neg V W L q root}
    (hω : M.IsOmega ω) (hz : ∀ x, ¬M.mem x zero) (hωμ : M.MemberSubset ω μ)
    (tags : List.Nodup [te,tr,tv,tn,tc,tx,tw,ts]) (hne : zero≠one)
    (hMem : ∀ x, M.mem x two ↔ x=zero ∨ x=one) (h2ω : M.mem two ω)
    (Vinj : M.IsSetInjectionFromTo I V ω W) (dL : M.mem d L) (hWL : M.MemberSubset W L) (hPL : M.MemberSubset P L)
    (transl : SL_fol_constraint_translate_d I ω P zero one te tr tn tc tx d pos neg V q root) :
    SL_legal_raw_d Z ω μ te tr tv tn tc tx tw ts L root := by
  obtain ⟨a,b,labels,tag,n,F,r,read,hA,sign,hroot⟩ := transl
  obtain ⟨z,p,n',F',r',cd,hnum,hA',bound,hb,hl,hpref⟩ := read
  exact sl_fol_sentence_legal_l Z hω hz hωμ tags hne hMem h2ω Vinj hl dL hWL hPL hb hA.2.1 hA.2.2 hroot

/-- Source legality of the ordinary infinitary ordinal definition,
using the actual constructor support combination and the real injection
of the large conjunction into β below μ. -/
theoremₛ sl_ord_chi_legal_l {ω μ zero one two te tr tv tn tc tx tw ts L v d β root A0 g}
    (tags : List.Nodup [te,tr,tv,tn,tc,tx,tw,ts]) (hne : zero≠one)
    (hMem : ∀ x, M.mem x two ↔ x=zero ∨ x=one) (h2ω : M.mem two ω) (h2μ : M.mem two μ) (hβμ : M.mem β μ)
    (hv : M.mem v L) (hd : M.mem d L) (hβ : M.mem β L) (hβL : M.MemberSubset β L)
    (code : SL_ord_chi_d I zero one te tr tn tc tx v d β root)
    (readA : ∀ q, M.mem q A0 ↔ ∃ α, M.mem α β ∧ SL_neg_eq_d I te tn v α q)
    (inj : M.IsSetInjectionFromTo I g A0 β) : SL_legal_raw_d Z ω μ te tr tv tn tc tx tw ts L root := by
  obtain ⟨args,rel,A,big,B,both,ex,hargs,hrel,hA,hbig,hB,hboth,hex,hroot⟩ := code
  have eqA := Z.1.eq_of_same_members A0 A (fun q => (readA q).trans (hA q).symm)
  subst A0
  have rlegal := sl_legal_rel_l Z (μ:=μ) tags hrel hd h2ω (sl_two_tuple_function_l Z hne hMem hargs hv hβ)
  have biglegal := sl_legal_con_l Z (ω:=ω) tags hbig hβμ inj (fun q hq => by
    obtain ⟨α,hα,e,he,hneg⟩ := (hA q).mp hq
    exact sl_legal_neg_l Z tags hneg (sl_legal_eq_l Z tags he hv (hβL α hα)))
  obtain_dep ⟨hBsmall,injB⟩ := sl_doubleton_injection_l Z hB hne ((hMem zero).mpr (Or.inl rfl)) ((hMem one).mpr (Or.inr rfl))
  have bothlegal := sl_legal_con_l Z tags hboth h2μ injB (fun q hq => ((hB q).mp hq).elim (fun e => e.symm ▸ rlegal) (fun e => e.symm ▸ biglegal))
  exact sl_legal_neg_l Z tags hroot (sl_legal_ex_l Z tags hex hv bothlegal)

#print axioms sl_fol_constraint_legal_l
#print axioms sl_ord_chi_legal_l
end YesMetaZFC.SetTheory.Internal
