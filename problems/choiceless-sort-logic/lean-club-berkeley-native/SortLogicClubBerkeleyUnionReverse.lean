import SortLogicClubBerkeleyReverse
import SortLogicUnionReverseModels
import SortLogicUnionForward

/-! Exact source converse for relation type on the whole underlying
union of sort domains. Only a concrete one-sort vocabulary is needed
to extract the critical point, and both type notions coincide there. -/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel UltraNative
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
include Z

/-- Actual source chain compactness forces the exact critical point in
the specified club, on each transitive N containing λ. The source
condition is required only at infinite cardinals, and only for the
original normalized syntax with ordinary/infinitary formulas needed
by the elementary diagram. -/
theoremₛ sl_club_berkeley_union_reverse_l (k : Nat)
    {ω lam zero one two te tr tv tn tc tx tw ts}
    (hω : M.IsOmega ω) (reg : M.IsRegularCardinal I lam)
    (hz : ∀ x, ¬M.mem x zero) (hzero : M.mem zero ω) (htwo : M.mem two ω)
    (hne : zero≠one) (hTwo : ∀ i, M.mem i two ↔ i=zero∨i=one)
    (tags : List.Nodup [te,tr,tv,tn,tc,tx,tw,ts])
    (hte : M.mem te ω) (htn : M.mem tn ω)
    (compact : ∀ C N B d, CbClub lam C →
      ∃ μ, M.mem μ C ∧ M.IsInfiniteCardinal I ω μ ∧
        CbChainCompact slUnionTypeSchema (slSourceSatSchema k) slSourceLegalSchema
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
  have localModels : ∀ i, M.mem i μ → ∃ A, slUnionTypeSchema.denote ρ voc.τ A ∧
      ∀ q, M.mem q P → CB_ord_stage_d I ω P N c pos neg mt nt ot μ i q →
        ∀ root, SL_diagram_translate_d Z ω μ P zero one te tr tn tc tx P pos neg mt nt ot voc.V v q root →
          (slSourceSatSchema k).denote ρ A root := by
    intro i hi
    obtain_dep ⟨g,hg,hs⟩ := cb_ord_stage_local_l Z hω hNP hN NP hμN hm sg hi
    obtain ⟨A,data,eq⟩ := sl_reverse_model_exists_l Z voc hω ⟨lam,hlamN⟩ mdl.2.2.1 mdl.2.2.2 hg
    refine ⟨A,(sl_union_type_read_l Z ..).mpr ((sl_union_single_sort_type_iff_l Z voc).mpr data.type),?_⟩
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
    slUnionTypeSchema (slSourceSatSchema k) slSourceLegalSchema ρ hω hz hte htn NP hNP hN hμN inf.1.1
    voc.variableInj hCP localModels legalAll
  obtain ⟨data⟩ := sl_reverse_model_read_l Z voc ((sl_union_single_sort_type_iff_l Z voc).mp ((sl_union_type_read_l Z ..).mp hA))
  have final : ∀ i, M.mem i μ → ∀ q, M.mem q P →
      CB_ord_stage_d I ω P N c pos neg mt nt ot μ i q →
      CB_ord_sat_d I ω P c data.g pos neg mt nt ot q := by
    intro i hi q hq hstage
    obtain_dep ⟨root,ht,hSat⟩ := hs i hi q hq hstage
    exact (sl_reverse_translated_sat_l Z k voc data hω tags sg vEntry hm hN ht).mp hSat
  obtain_dep ⟨j,μ',map,entry,move,fix⟩ := cb_ord_union_critical_l Z hω limP hV hωP NP hN hμN limμ hm
    data.gfun sg (inP pos hp) (inP neg hn) (inP mt hm') (inP nt hnt) (inP ot hot) final
  exact ⟨c,B,j,μ,μ',hm,map,hμC,entry,move,fix⟩

#print axioms sl_club_berkeley_union_reverse_l
end YesMetaZFC.SetTheory.Internal
