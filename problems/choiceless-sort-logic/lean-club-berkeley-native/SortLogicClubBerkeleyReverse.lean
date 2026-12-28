import SortLogicDiagramTranslation
import SortLogicReverseModels

/-! Reverse compactness characterization using a genuine source
vocabulary and set-coded theory of ordinary infinitary sentences.
The ordinal-clause and full FOL elementary diagram are satisfied in
one actual model of the prescribed reduct type, not separate models. -/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel UltraNative
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
include Z

theoremₛ sl_reverse_translated_sat_l (k : Nat)
    {ω zero one two P N B A c μ te tr tv tn tc tx tw ts pos neg mt nt ot v q root}
    (voc : SLReverseVocabData Z ω zero one two P)
    (data : SLReverseModelData Z voc N B A)
    (hω : M.IsOmega ω) (tags : List.Nodup [te,tr,tv,tn,tc,tx,tw,ts])
    (sg : CB_ord_five_tags_d pos neg mt nt ot)
    (vEntry : ∃ i, Rd_entry_d i v voc.V)
    (hm : Smem_d I c N B) (hN : M.TransitiveSet N)
    (transl : SL_diagram_translate_d Z ω μ P zero one te tr tn tc tx P pos neg mt nt ot voc.V v q root) :
    (slSourceSatSchema k).denote (slSourceEnv ω zero one zero P N B te tr tv tn tc tx tw ts) A root ↔
      CB_ord_sat_d I ω P c data.g pos neg mt nt ot q := by
  have actual := sl_diagram_translate_actual_iso_l Z k (AllInd:=voc.AI) (AllRel:=zero)
    hω voc.empty tags voc.zeroOne sg voc.variableInj vEntry transl
    data.graph data.iso hm hN data.Jfun data.gfun data.recode
    (fun i u edge z => data.perm u (voc.variableInj.1.output_mem_of_pairMember edge) z)
    data.disj data.mdl data.domains data.hInd data.hRel data.hConf
  rw [sl_source_sat_read_l,sl_context_sat_read_l Z]
  constructor
  · rintro ⟨m,AI,AR,hctx,hs⟩
    obtain ⟨em,ei,er⟩ := sl_contextmodel_unique_l hctx data.context
    subst m; subst AI; subst AR
    exact actual.mp hs
  · intro hs
    exact ⟨data.m,voc.AI,zero,data.context,actual.mpr hs⟩

/-- Every infinite initial ordinal contains all finite ordinals of the
object model; no external standardness hypothesis is used. -/
theoremₛ sl_infinite_contains_omega_l {ω μ} (hω : M.IsOmega ω)
    (inf : M.IsInfiniteCardinal I ω μ) : M.MemberSubset ω μ := by
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) (hω.isOrdinal (ZF.modelsKP Z)) inf.1.1 with eq | lt | gt
  · rw [← eq]; exact fun _ h => h
  · exact inf.1.1.transitive ω lt
  · exact (ZF.omega_not_le_finite_l I Z hω μ gt inf.2).elim

/-- Actual source chain compactness forces the exact critical point in
the specified club, on each transitive N containing λ. The source
condition is required only at infinite cardinals, and only for the
original normalized syntax with ordinary/infinitary formulas needed
by the elementary diagram. -/
theoremₛ sl_club_berkeley_sort_reverse_l (k : Nat)
    {ω lam zero one two te tr tv tn tc tx tw ts}
    (hω : M.IsOmega ω) (reg : M.IsRegularCardinal I lam)
    (hz : ∀ x, ¬M.mem x zero) (hzero : M.mem zero ω) (htwo : M.mem two ω)
    (hne : zero≠one) (hTwo : ∀ i, M.mem i two ↔ i=zero∨i=one)
    (tags : List.Nodup [te,tr,tv,tn,tc,tx,tw,ts])
    (hte : M.mem te ω) (htn : M.mem tn ω)
    (compact : ∀ C N B d, CbClub lam C →
      ∃ μ, M.mem μ C ∧ M.IsInfiniteCardinal I ω μ ∧
        CbChainCompact slSourceTypeSchema (slSourceSatSchema k) slSourceLegalSchema
          (slSourceEnv ω zero one zero d N B te tr tv tn tc tx tw ts) μ) :
    CbBerkeley Z ω lam := by
  refine ⟨reg,?_⟩
  intro C hC N hN hlamN
  obtain_dep ⟨c,B,mdl,read⟩ := smdl_membership_l I Z ⟨lam,hlamN⟩
  have hm : Smem_d I c N B := ⟨mdl,read⟩
  obtain_dep ⟨δ,P,limP,hV,NP,hωP⟩ := cb_ord_pool_exists_l Z (N:=N) hω
  have hP : M.TransitiveSet P := v_transitive_l I hV
  have hNP : M.MemberSubset N P := fun x hx => hP N NP x hx
  obtain ⟨voc⟩ := sl_reverse_vocab_exists_l Z hP hz hzero htwo hne hTwo
  obtain ⟨v,hvW,hvEnt⟩ := voc.variableInj.1.2.2 zero hzero
  have vEntry : ∃ i, Rd_entry_d i v voc.V := ⟨zero,hvEnt⟩
  obtain_dep ⟨pos,neg,mt,nt,ot,hp,hn,hm',hnt,hot,sg⟩ := cb_ord_tags_exists_l Z hω
  obtain_dep ⟨μ,hμC,inf,hCP⟩ := compact C N B P hC
  have hμN := hN lam hlamN μ (hC.1 μ hμC)
  have limμ := ZF.infiniteCardinal_isLimitOrdinal Z I hω (ZF.omega_cardinal_l I Z hω) inf
  have hωμ := sl_infinite_contains_omega_l Z hω inf
  have inP t ht := hP ω hωP t ht
  let ρ := slSourceEnv ω zero one zero P N B te tr tv tn tc tx tw ts
  have localModels : ∀ i, M.mem i μ → ∃ A, slSourceTypeSchema.denote ρ voc.τ A ∧
      ∀ q, M.mem q P → CB_ord_stage_d I ω P N c pos neg mt nt ot μ i q →
        ∀ root, SL_diagram_translate_d Z ω μ P zero one te tr tn tc tx P pos neg mt nt ot voc.V v q root →
          (slSourceSatSchema k).denote ρ A root := by
    intro i hi
    obtain_dep ⟨g,hg,hs⟩ := cb_ord_stage_local_l Z hω hNP hN NP hμN hm sg hi
    obtain ⟨A,data,eq⟩ := sl_reverse_model_exists_l Z voc hω ⟨lam,hlamN⟩ mdl.2.2.1 mdl.2.2.2 hg
    refine ⟨A,(sl_source_type_read_l Z ..).mpr data.type,?_⟩
    intro q _ hstage root htrans
    exact (sl_reverse_translated_sat_l Z k voc data hω tags sg vEntry hm hN htrans).mpr
      (eq.symm ▸ hs q hstage)
  have legalAll : ∀ key, KPair_d M key μ voc.τ → ∀ q root,
      SL_diagram_translate_d Z ω μ P zero one te tr tn tc tx P pos neg mt nt ot voc.V v q root →
        slSourceLegalSchema.denote ρ key root := by
    intro key hkey q root htrans
    apply (sl_source_legal_read_l Z ..).mpr
    exact ⟨μ,voc.τ,voc.L,voc.S,voc.W,zero,zero,voc.AI,zero,P,voc.CT,voc.RL,voc.RT,voc.RC,zero,zero,
      hkey,voc.vocab,sl_diagram_translate_legal_l Z hω hz hωμ tags hne hTwo htwo voc.variableInj
      voc.relIn (voc.varIn v hvW) voc.varIn voc.nameIn htrans⟩
  obtain_dep ⟨A,hA,hs⟩ := sl_diag_source_compact_extract_l Z
    slSourceTypeSchema (slSourceSatSchema k) slSourceLegalSchema ρ hω hz hte htn NP hNP hN hμN inf.1.1
    voc.variableInj hCP localModels legalAll
  obtain ⟨data⟩ := sl_reverse_model_read_l Z voc ((sl_source_type_read_l Z ..).mp hA)
  have final : ∀ i, M.mem i μ → ∀ q, M.mem q P →
      CB_ord_stage_d I ω P N c pos neg mt nt ot μ i q →
      CB_ord_sat_d I ω P c data.g pos neg mt nt ot q := by
    intro i hi q hq hstage
    obtain_dep ⟨root,ht,hSat⟩ := hs i hi q hq hstage
    exact (sl_reverse_translated_sat_l Z k voc data hω tags sg vEntry hm hN ht).mp hSat
  obtain_dep ⟨j,μ',map,entry,move,fix⟩ := cb_ord_union_critical_l Z hω limP hV hωP NP hN hμN limμ hm
    data.gfun sg (inP pos hp) (inP neg hn) (inP mt hm') (inP nt hnt) (inP ot hot) final
  exact ⟨c,B,j,μ,μ',hm,map,hμC,entry,move,fix⟩

#print axioms sl_reverse_translated_sat_l
#print axioms sl_club_berkeley_sort_reverse_l
end YesMetaZFC.SetTheory.Internal
