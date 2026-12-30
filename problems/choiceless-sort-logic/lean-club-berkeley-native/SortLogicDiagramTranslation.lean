import SortLogicDiagramDirect
import SortLogicClubBerkeleyForward

/-! Uniform translation of the actual native reverse diagram into the
source normalized logic. The translation is allowed to have more than
one realization; Collection, not a global choice of representatives,
will construct a single actual source theory and its filtration. -/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel UltraNative
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
include Z

set_predicate SL_diagram_translate_d / sl_diagram_translate_m
    (ω μ P zero one te tr tn tc tx d pos neg mt nt ot V v q root) in M using I, Z.1 :=
  ⟪SL_fol_constraint_translate_d(ω,P,zero,one,te,tr,tn,tc,tx,d,pos,neg,V,q,root) ∨
    SL_direct_translate_d(P,zero,one,te,tr,tn,d,mt,nt,q,root) ∨
    (∃ β∈μ, β∈P ∧ β⊆P ∧ kpair0_sat_l(q,ot,β) ∧ ∃ A h,
      SL_ord_chi_d(zero,one,te,tr,tn,tc,tx,v,d,β,root) ∧
      (∀ r, r∈A ↔ ∃ α∈β, SL_neg_eq_d(te,tn,v,α,r)) ∧
      Formula.satisfies_isInjectionFromTo_iff(h,A,β))⟫

/-- All ordinal code constructors can be made in an auxiliary rank
containing their finite parameters, independently of the vocabulary. -/
theoremₛ sl_ord_chi_arbitrary_exists_l {ω zero one te tr tn tc tx v d β}
    (hω : M.IsOmega ω) (hte : M.mem te ω) (htn : M.mem tn ω) :
    ∃ root A h, SL_ord_chi_d I zero one te tr tn tc tx v d β root ∧
      (∀ q, M.mem q A ↔ ∃ α, M.mem α β ∧ SL_neg_eq_d I te tn v α q) ∧ M.IsSetInjectionFromTo I h A β := by
  obtainₛ D,hD := ⟪{v,β}⟫
  obtain_dep ⟨δ,W,lim,hW,DW,hωW⟩ := cb_ord_pool_exists_l Z (N:=D) hω
  exact sl_ord_chi_exists_l Z (zero:=zero) (one:=one) (tr:=tr) (tc:=tc) (tx:=tx) (d:=d) lim hW
    (v_transitive_l I hW ω hωW te hte) (v_transitive_l I hW ω hωW tn htn)
    (v_transitive_l I hW D DW v ((hD v).mpr (Or.inl rfl)))
    (v_transitive_l I hW D DW β ((hD β).mpr (Or.inr rfl)))

/-- Every actual stage constraint has a source realization, including
all internally finite formula codes and every ordinal β<μ. -/
theoremₛ sl_diagram_stage_translate_l {ω μ P N c zero one te tr tn tc tx d pos neg mt nt ot V W v i q}
    (hω : M.IsOmega ω) (hz : ∀ x, ¬M.mem x zero) (hte : M.mem te ω) (htn : M.mem tn ω)
    (NP : M.mem N P) (hNP : M.MemberSubset N P) (hN : M.TransitiveSet N)
    (hμN : M.mem μ N) (hi : M.mem i μ)
    (Vinj : M.IsSetInjectionFromTo I V ω W)
    (stage : CB_ord_stage_d I ω P N c pos neg mt nt ot μ i q) :
    ∃ root, SL_diagram_translate_d Z ω μ P zero one te tr tn tc tx d pos neg mt nt ot V v q root := by
  rcases stage with hd|⟨β,hβ,pair⟩|cd|⟨ξ,hξ,cd⟩
  · rcases hd with ⟨a,b,f,t,read,hf,hs⟩|⟨x,hx,y,hy,hne,cd⟩
    · obtain_dep ⟨root,hroot⟩ := sl_fol_constraint_translate_exists_l Z hω hz Vinj read
        (hs.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1))
      exact ⟨root,Or.inl hroot⟩
    · obtain_dep ⟨root,hroot⟩ := sl_direct_translate_exists_l Z (zero:=zero) (one:=one) (te:=te) (tr:=tr) (tn:=tn) (d:=d) (mt:=mt)
        (Or.inr ⟨x,hNP x hx,y,hNP y hy,cd⟩)
      exact ⟨root,Or.inr (Or.inl hroot)⟩
  · have βN := hN μ hμN β hβ
    obtain_dep ⟨root,A,h,code,read,inj⟩ := sl_ord_chi_arbitrary_exists_l Z (zero:=zero) (one:=one) (tr:=tr) (tc:=tc) (tx:=tx) (v:=v) (d:=d) (β:=β) hω hte htn
    exact ⟨root,Or.inr (Or.inr ⟨β,hβ,hNP β βN,fun α hα => hNP α (hN β βN α hα),pair,A,h,code,read,inj⟩)⟩
  · obtain_dep ⟨root,hroot⟩ := sl_direct_translate_exists_l Z (zero:=zero) (one:=one) (te:=te) (tr:=tr) (tn:=tn) (d:=d) (nt:=nt)
      (Or.inl ⟨N,NP,μ,hNP μ hμN,cd⟩)
    exact ⟨root,Or.inr (Or.inl hroot)⟩
  · have ξN := hN i (hN μ hμN i hi) ξ hξ
    obtain_dep ⟨root,hroot⟩ := sl_direct_translate_exists_l Z (zero:=zero) (one:=one) (te:=te) (tr:=tr) (tn:=tn) (d:=d) (nt:=nt)
      (Or.inl ⟨ξ,hNP ξ ξN,N,NP,cd⟩)
    exact ⟨root,Or.inr (Or.inl hroot)⟩

/-- Every such source realization satisfies the genuine source legal
name and small-constituent condition. -/
theoremₛ sl_diagram_translate_legal_l {ω μ P zero one two te tr tv tn tc tx tw ts L d pos neg mt nt ot V W v q root}
    (hω : M.IsOmega ω) (hz : ∀ x, ¬M.mem x zero) (hωμ : M.MemberSubset ω μ)
    (tags : List.Nodup [te,tr,tv,tn,tc,tx,tw,ts]) (hne : zero≠one)
    (hMem : ∀ x, M.mem x two ↔ x=zero ∨ x=one) (h2ω : M.mem two ω)
    (Vinj : M.IsSetInjectionFromTo I V ω W) (dL : M.mem d L) (vL : M.mem v L)
    (hWL : M.MemberSubset W L) (hPL : M.MemberSubset P L)
    (transl : SL_diagram_translate_d Z ω μ P zero one te tr tn tc tx d pos neg mt nt ot V v q root) :
    SL_legal_raw_d Z ω μ te tr tv tn tc tx tw ts L root := by
  rcases transl with h|h|⟨β,hβ,βP,subβ,pair,A,g,code,read,inj⟩
  · exact sl_fol_constraint_legal_l Z hω hz hωμ tags hne hMem h2ω Vinj dL hWL hPL h
  · exact sl_direct_translate_legal_l Z tags hne hMem h2ω dL hPL h
  · exact sl_ord_chi_legal_l Z tags hne hMem h2ω (hωμ two h2ω) hβ vL dL (hPL β βP)
      (fun x hx => hPL x (subβ x hx)) code read inj

/-- A valid signed code cannot also be one of the two direct atomic
formats. This reads exactly the same native constraint test. -/
theoremₛ sl_signed_as_constraint_l {ω P c g pos neg mt nt q a b f tag}
    (sg : TagsDistinct_d pos neg mt nt) (read : FormulaRead_d I ω P q a b f tag) (sign : tag=pos ∨ tag=neg) :
    ConstraintSat_d I ω P c g pos neg mt nt q ↔ SignedSat_d I ω P c g pos neg q := by
  constructor
  · rintro (h|⟨l,r,x,y,cd,_,_,_⟩|⟨l,r,x,y,cd,_,_,_⟩)
    · exact h
    · have e := formula_direct_tag I read cd
      exact (sign.elim (fun h => sg.2.1 (h.symm.trans e)) (fun h => sg.2.2.2.1 (h.symm.trans e))).elim
    · have e := formula_direct_tag I read cd
      exact (sign.elim (fun h => sg.2.2.1 (h.symm.trans e)) (fun h => sg.2.2.2.2.1 (h.symm.trans e))).elim
  · exact Or.inl

/-- Uniform exact semantics of every diagram realization in the actual
source logic. The source carrier may be an arbitrary isomorphic model. -/
theoremₛ sl_diagram_translate_actual_iso_l (level : Nat)
    {ω μ P zero one te tr tv tn tc tx tw ts d pos neg mt nt ot V W v q root c
      AllInd AllRel model S D DomSets C R Vi Vr Vind Vrel Conf X E0 sort N B h g}
    (hω : M.IsOmega ω) (hz : ∀ x, ¬M.mem x zero) (tags : List.Nodup [te,tr,tv,tn,tc,tx,tw,ts])
    (hne : zero≠one) (sg : CB_ord_five_tags_d pos neg mt nt ot)
    (Vinj : M.IsSetInjectionFromTo I V ω W) (vEntry : ∃ i, Rd_entry_d i v V)
    (transl : SL_diagram_translate_d Z ω μ P zero one te tr tn tc tx d pos neg mt nt ot V v q root)
    (graph : SL_designated_graph_d I zero one D R sort d X E0)
    (iso : SL_graph_iso_d I X E0 N B h) (hM : Smem_d I c N B) (hN : M.TransitiveSet N)
    (hC : M.IsSetFunctionFromTo I C P X) (hg : M.IsSetFunctionFromTo I g P N)
    (rec : Fseq_recode_d I h C g)
    (perm : ∀ i u, Rd_entry_d i u V → ∀ z, SL_value_d I D Vind Vrel u z ↔ M.mem z X)
    (disj : ∀ u z w, Rd_entry_d u z C → ¬ SL_value_d I D Vind Vrel u w)
    (mdl : SL_modelcode_d model D C R Vind Vrel)
    (hD : M.IsSetFunctionFromTo I D S DomSets) (hi : M.IsSetFunctionFromTo I Vind Vi S)
    (hR : M.IsSetFunctionFromTo I Vrel Vr Conf)
    (hConf : ∀ c, M.mem c Conf → ∃ n, M.mem n ω ∧ M.IsSetFunctionFromTo I c n S) :
    SLActualSat Z level te tr tv tn tc tx tw ts AllInd AllRel model root ↔ CB_ord_sat_d I ω P c g pos neg mt nt ot q := by
  rcases transl with hs|hd|⟨β,hβ,βP,subβ,pair,A,f,code,read,inj⟩
  · have hs₀ := hs
    obtain ⟨a,b,labels,tag,n,F,r,read,hA,sign,translation⟩ := hs₀
    have valid : Valid_d I ω P pos neg mt nt q := Or.inl ⟨a,b,labels,tag,read,sign⟩
    exact (sl_fol_constraint_actual_iso_l Z level hω hz tags hne sg.1.1 Vinj hs graph iso hM.1 hC hg rec perm disj mdl hD hi hR hConf).trans
      ((sl_signed_as_constraint_l Z sg.1 read sign).symm.trans (cb_ordinary_sat_read_l Z sg valid).symm)
  · exact (sl_direct_actual_iso_l Z level hω tags hne sg.1 hd graph iso hM.2 hC hg rec disj mdl hD hi hR hConf).trans
      (cb_ordinary_sat_read_l Z sg (sl_direct_translate_valid_l Z hd)).symm
  · obtain ⟨i,hiV⟩ := vEntry
    exact (sl_ord_chi_actual_iso_l Z level hω code tags hne hN hM.2 graph iso hC βP subβ rec (perm i v hiV) disj mdl hD hi hR hConf).trans
      (cb_ordinal_sat_read_l Z sg pair).symm

#print axioms sl_diagram_stage_translate_l
#print axioms sl_diagram_translate_legal_l
#print axioms sl_diagram_translate_actual_iso_l

noncomputable def slDiagTranslateSchema : BinarySchema 18 :=
  ⟨closedₛ sl_diagram_translate_m (.bound 19) (.bound 18) (.bound 17) (.bound 16) (.bound 15)
    (.bound 14) (.bound 13) (.bound 12) (.bound 11) (.bound 10) (.bound 9) (.bound 8)
    (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest⟩
noncomputable def slDiagTranslateEnv (ω μ P zero one te tr tn tc tx d pos neg mt nt ot V v : M.Domain) : Env M 18 :=
  ((((((((((((((((((⟨Fin.elim0,fun _ => ω⟩ : Env M 0).push ω).push μ).push P).push zero).push one).push te).push tr).push tn).push tc).push tx).push d).push pos).push neg).push mt).push nt).push ot).push V).push v

theoremₛ sl_diag_translate_schema_read_l (ω μ P zero one te tr tn tc tx d pos neg mt nt ot V v q root : M.Domain) :
    slDiagTranslateSchema.denote (slDiagTranslateEnv ω μ P zero one te tr tn tc tx d pos neg mt nt ot V v) q root ↔
      SL_diagram_translate_d Z ω μ P zero one te tr tn tc tx d pos neg mt nt ot V v q root := by
  simp only [slDiagTranslateSchema,schema_read,sl_diagram_translate_sat_l Z,slDiagTranslateEnv,Definitional.Term.eval_newest]
  rfl

set_predicate SL_diag_source_stage_d / sl_diag_source_stage_m
    (ω μ P N c zero one te tr tn tc tx d pos neg mt nt ot V v W i B) in M using I, Z.1, Z :=
  ⟪∀ root, root∈B ↔ root∈W ∧ ∃ q∈P, CB_ord_stage_d(ω,P,N,c,pos,neg,mt,nt,ot,μ,i,q) ∧
    SL_diagram_translate_d(ω,μ,P,zero,one,te,tr,tn,tc,tx,d,pos,neg,mt,nt,ot,V,v,q,root)⟫

/-- One actual pool of source realizations and a genuine source theory
and increasing chain exist without picking representatives by Choice.
Every original constraint appears in some translation in the pool. -/
theoremₛ sl_diag_source_chain_exists_l {ω μ P N c zero one te tr tn tc tx d pos neg mt nt ot V Xv v}
    (hω : M.IsOmega ω) (hz : ∀ x, ¬M.mem x zero) (hte : M.mem te ω) (htn : M.mem tn ω)
    (NP : M.mem N P) (hNP : M.MemberSubset N P) (hN : M.TransitiveSet N)
    (hμN : M.mem μ N) (hμ : M.IsOrdinal μ) (Vinj : M.IsSetInjectionFromTo I V ω Xv) :
    ∃ W f T, CB_global_increasing_d μ f ∧
      (∀ i, M.mem i μ → ∃ B, Rd_entry_d i B f) ∧
      (∀ i B, Rd_entry_d i B f → SL_diag_source_stage_d Z ω μ P N c zero one te tr tn tc tx d pos neg mt nt ot V v W i B) ∧
      (∀ root, M.mem root T ↔ M.mem root W ∧ ∃ i, M.mem i μ ∧ ∃ q, M.mem q P ∧
        CB_ord_stage_d I ω P N c pos neg mt nt ot μ i q ∧
        SL_diagram_translate_d Z ω μ P zero one te tr tn tc tx d pos neg mt nt ot V v q root) ∧
      (∀ i, M.mem i μ → ∀ q, M.mem q P → CB_ord_stage_d I ω P N c pos neg mt nt ot μ i q →
        ∃ root, M.mem root W ∧ SL_diagram_translate_d Z ω μ P zero one te tr tn tc tx d pos neg mt nt ot V v q root) := by
  obtainₛ Q,hQ := ⟪q∈P | ∃ i∈μ, CB_ord_stage_d(ω,P,N,c,pos,neg,mt,nt,ot,μ,i,q)⟫ using I
  have total : ∀ q, M.mem q Q → ∃ root, slDiagTranslateSchema.denote
      (slDiagTranslateEnv ω μ P zero one te tr tn tc tx d pos neg mt nt ot V v) q root := by
    intro q hq
    obtain ⟨_,i,hi,hstage⟩ := (hQ q).mp hq
    obtain_dep ⟨root,hroot⟩ := sl_diagram_stage_translate_l Z (zero:=zero) (one:=one) (tr:=tr) (tc:=tc) (tx:=tx) (d:=d) (ot:=ot) (v:=v)
      hω hz hte htn NP hNP hN hμN hi Vinj hstage
    exact ⟨root,(sl_diag_translate_schema_read_l Z ..).mpr hroot⟩
  obtain_dep ⟨W,hW⟩ := ZF.collection_exists_d Z slDiagTranslateSchema
    (slDiagTranslateEnv ω μ P zero one te tr tn tc tx d pos neg mt nt ot V v) Q total
  have realization i hi q hqP hstage := hW q ((hQ q).mpr ⟨hqP,i,hi,hstage⟩)
  obtainₛ PP,hPP := ⟪𝒫(W)⟫
  obtainₛ (point) f,hf,read := ⟪i∈μ ↦ B∈PP | SL_diag_source_stage_d(ω,μ,P,N,c,zero,one,te,tr,tn,tc,tx,d,pos,neg,mt,nt,ot,V,v,W,i,B)⟫ using I
  case value =>
    intro i hi
    obtainₛ B,hB := ⟪root∈W | ∃ q∈P, CB_ord_stage_d(ω,P,N,c,pos,neg,mt,nt,ot,μ,i,q) ∧
      SL_diagram_translate_d(ω,μ,P,zero,one,te,tr,tn,tc,tx,d,pos,neg,mt,nt,ot,V,v,q,root)⟫ using I
    exact ⟨B,(hPP B).mpr (fun root hr => ((hB root).mp hr).1),hB,
      fun B' hB' => Z.1.eq_of_same_members B B' (fun root => (hB root).trans (hB' root).symm)⟩
  obtainₛ T,hT := ⟪root∈W | ∃ i∈μ, ∃ q∈P, CB_ord_stage_d(ω,P,N,c,pos,neg,mt,nt,ot,μ,i,q) ∧
    SL_diagram_translate_d(ω,μ,P,zero,one,te,tr,tn,tc,tx,d,pos,neg,mt,nt,ot,V,v,q,root)⟫ using I
  have r i B (edge : Rd_entry_d i B f) := ((read i B).mp edge).2
  refine ⟨W,f,T,?_,?_,r,hT,?_⟩
  · intro i hi k hk hik A B hA hB root hr
    obtain ⟨hrW,q,hqP,hs,ht⟩ := (r i A hA root).mp hr
    exact (r k B hB root).mpr ⟨hrW,q,hqP,cb_ord_stage_increase_l Z (hμ.mem hk) hik hs,ht⟩
  · intro i hi
    obtain_dep ⟨B,_,edge⟩ := hf.2.2 i hi
    exact ⟨B,edge⟩
  · intro i hi q hqP hs
    obtain_dep ⟨root,hr,ht⟩ := realization i hi q hqP hs
    exact ⟨root,hr,(sl_diag_translate_schema_read_l Z ..).mp ht⟩

/-- Apply source compactness to the actually constructed source chain.
The model-construction hypotheses concern only the original individual
stage models and the actual source translations of those constraints,
not a union model. -/
theoremₛ sl_diag_source_compact_extract_l {n} (typ sat legal : BinarySchema n) (ρ : Env M n)
    {ω μ P N c zero one te tr tn tc tx d pos neg mt nt ot V Xv v τ}
    (hω : M.IsOmega ω) (hz : ∀ x, ¬M.mem x zero) (hte : M.mem te ω) (htn : M.mem tn ω)
    (NP : M.mem N P) (hNP : M.MemberSubset N P) (hN : M.TransitiveSet N)
    (hμN : M.mem μ N) (hμ : M.IsOrdinal μ) (Vinj : M.IsSetInjectionFromTo I V ω Xv)
    (compact : CbChainCompact typ sat legal ρ μ)
    (localModels : ∀ i, M.mem i μ → ∃ A, typ.denote ρ τ A ∧
      ∀ q, M.mem q P → CB_ord_stage_d I ω P N c pos neg mt nt ot μ i q →
      ∀ root, SL_diagram_translate_d Z ω μ P zero one te tr tn tc tx d pos neg mt nt ot V v q root → sat.denote ρ A root)
    (legalAll : ∀ k, KPair_d M k μ τ → ∀ q root,
      SL_diagram_translate_d Z ω μ P zero one te tr tn tc tx d pos neg mt nt ot V v q root → legal.denote ρ k root) :
    ∃ A, typ.denote ρ τ A ∧ ∀ i, M.mem i μ → ∀ q, M.mem q P →
      CB_ord_stage_d I ω P N c pos neg mt nt ot μ i q →
        ∃ root, SL_diagram_translate_d Z ω μ P zero one te tr tn tc tx d pos neg mt nt ot V v q root ∧ sat.denote ρ A root := by
  obtain_dep ⟨W,f,T,inc,total,read,hT,realization⟩ := sl_diag_source_chain_exists_l Z
    (zero:=zero) (one:=one) (tr:=tr) (tc:=tc) (tx:=tx) (d:=d) (pos:=pos) (neg:=neg) (mt:=mt) (nt:=nt) (ot:=ot) (v:=v) (c:=c)
      hω hz hte htn NP hNP hN hμN hμ Vinj
  obtain_dep ⟨k,hk⟩ := I.total μ τ
  have cover : ∀ root, M.mem root T → ∃ i, M.mem i μ ∧ ∃ B, Rd_entry_d i B f ∧ M.mem root B := by
    intro root hroot
    obtain ⟨hW,i,hi,q,hq,hs,ht⟩ := (hT root).mp hroot
    obtain_dep ⟨B,edge⟩ := total i hi
    exact ⟨i,hi,B,edge,(read i B edge root).mpr ⟨hW,q,hq,hs,ht⟩⟩
  have stages : ∀ i, M.mem i μ → ∃ B, Rd_entry_d i B f ∧ ∃ A, typ.denote ρ τ A ∧ ∀ root, M.mem root B → sat.denote ρ A root := by
    intro i hi
    obtain_dep ⟨B,edge⟩ := total i hi
    obtain_dep ⟨A,hA,hsat⟩ := localModels i hi
    refine ⟨B,edge,A,hA,?_⟩
    intro root hroot
    obtain ⟨_,q,hq,hs,ht⟩ := (read i B edge root).mp hroot
    exact hsat q hq hs root ht
  have leg (root : M.Domain) (hr : M.mem root T) : legal.denote ρ k root := by
    obtain ⟨_,i,hi,q,hq,hs,ht⟩ := (hT root).mp hr
    exact legalAll k hk q root ht
  obtain_dep ⟨A,hA,hsat⟩ := compact τ f T k hk inc cover stages leg
  refine ⟨A,hA,?_⟩
  intro i hi q hq hs
  obtain_dep ⟨root,hW,ht⟩ := realization i hi q hq hs
  exact ⟨root,ht,hsat root ((hT root).mpr ⟨hW,i,hi,q,hq,hs,ht⟩)⟩

#print axioms sl_diag_source_chain_exists_l
#print axioms sl_diag_source_compact_extract_l
end YesMetaZFC.SetTheory.Internal
