import Goldberg.MahloReduction
import Goldberg.ScottAbsolute
import Goldberg.FixedOrdinals

/-! A separate sufficient criterion for weak Mahloness using an elementary
rank embedding which jumps at a regular closure point. No uniform choice of
cofinal sequences is used. Existence of such a jump above the rank Berkeley
cardinal is not established here. -/
set_option autoImplicit false
set_option warningAsError true
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.Ideal
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

set_predicate ShortCofinalMap / shortCofinalMap_m (a i f) in M satisfies shortCofinalMap_sat :=
  ⟪i ∈ a ∧ fn0_sat_l(i,a,f) ∧ ∀ b ∈ a, ∃ j ∈ i, ∃ v ∈ a,
    rd_entry0_sat_l(j,v,f) ∧ b ∈ v⟫

theorem shortCofinalMap_delta {n : Nat} (a i f : Term n) :
    Formula.IsDelta0 (shortCofinalMap_m a i f) :=
  .conj (.mem ..) (.conj (fn0_delta_l ..)
    (.forallMem _ (.existsMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..) (.mem ..))))))

theorem shortMap_of_nonregular {a : M.Domain} (lim : M.IsLimitOrdinal a)
    (nr : ¬ M.IsRegularCardinal J a) :
    ∃ i f, ShortCofinalMap (M := M) a i f := by
  obtain ⟨i,ci⟩ := ZF.cofinality_exists_l J z lim
  have ia : M.mem i a := by
    obtain ⟨g,hg⟩ := lim.hasCofinalOrdinalSequence_self z J
    rcases ci.2.2 a ⟨g,hg⟩ with eq | lt
    · exact (nr (eq ▸ ci)).elim
    · exact lt
  obtain ⟨f,hf⟩ := ci.2.1
  have ff := hf.isSetFunctionFromTo
  obtain ⟨R,rr,ru⟩ := hf.isLimit.2.2
  refine ⟨i,f,ia,fn0_of_function_l (ZF.modelsKP z) ff,?_⟩
  intro b ba
  obtain ⟨v,vr,bv⟩ := (ru b).mp ba
  obtain ⟨j,jv⟩ := (rr v).mp vr
  exact ⟨j,ff.input_mem_of_pairMember jv,v,ff.output_mem_of_pairMember jv,jv,bv⟩

theorem shortMap_not_regular {a i f : M.Domain} (reg : M.IsRegularCardinal J a)
    (sc : ShortCofinalMap (M := M) a i f) : False := by
  have ff := fn0_function_l (ZF.modelsKP z) sc.2.1
  obtain ⟨b,ba,bound⟩ := ZF.ord_range_bound_l J z reg sc.1
    (ZF.exists_inclusionInjection z J (fun _ h => h)) ff
  obtain ⟨j,_,v,_,jv,bv⟩ := sc.2.2 b ba
  exact KP.mem_irrefl_d (ZF.modelsKP z) b
    ((reg.1.1.mem ba).transitive v (bound.output_mem_of_pairMember jv) b bv)

private noncomputable def badLimitClub_m {n : Nat} (C : Term n) : Formula 1 n :=
  Formula.forallMem C (.existsE (.existsE (shortCofinalMap_m (.bound 2) (.bound 1) .newest)))

private theorem badLimitClub_iff {α V : M.Domain}
    (hv : V_d J α V) (lim : M.IsLimitOrdinal α)
    (ne : Nonempty {x : M.Domain // M.mem x V})
    {n : Nat} (ρ : Env (rt_model_l V ne) n) (C : Term n) :
    Formula.satisfies ρ (badLimitClub_m C) ↔
      ∀ a, M.mem a (C.eval ρ).val → ∃ i f, ShortCofinalMap (M := M) a i f := by
  have tr := v_transitive_l J hv
  have ex := rt_model_ext_l z.1 tr ne
  have read (η : Env (rt_model_l V ne) (n+3)) :
      Formula.satisfies η (shortCofinalMap_m (.bound 2) (.bound 1) .newest) ↔
        ShortCofinalMap (M := M) (η.bound 2).val (η.bound 1).val (η.bound 0).val := by
    have h := rt_model_delta_l tr ne
      (shortCofinalMap_delta (.bound 2) (.bound 1) .newest) η
    rw [shortCofinalMap_sat z.1] at h
    exact h
  simp only [badLimitClub_m,Formula.satisfies_forallMem_iff,Formula.satisfies_exists_iff,read]
  constructor
  · intro h a ha
    obtain ⟨i,f,hf⟩ := h ⟨a,tr _ (C.eval ρ).property a ha⟩ ha
    exact ⟨i.val,f.val,hf⟩
  · intro h a ha
    obtain ⟨i,f,hf⟩ := h a.val ha
    have iv := tr a.val a.property i hf.1
    have ff := fn0_function_l (ZF.modelsKP z) hf.2.1
    obtain ⟨B,hB,iB,aB⟩ := v_joint_bound_l J hv iv a.property
    have fv := v_relation_mem_l J hv lim hB (fun t ht => by
      obtain ⟨j,v,jv⟩ := ff.1.1 t ht
      have e : M.PairMember J j v f := ⟨t,jv,ht⟩
      exact ⟨j,iB j (ff.input_mem_of_pairMember e),v,aB v (ff.output_mem_of_pairMember e),jv⟩)
    exact ⟨⟨i,iv⟩,⟨f,fv⟩,hf⟩

/-- A regular closure point jumped over by an elementary graph is weakly
Mahlo, regardless of the critical point. The closure-point condition concerns
every ordinal below δ, not merely the image of an arbitrary cofinal sequence. -/
theorem weaklyMahlo_of_regular_closure_jump
    {ω δ δ' α β V W c d R T g : M.Domain}
    (hw : M.IsOmega ω) (wδ : M.mem ω δ) (reg : M.IsRegularCardinal J δ)
    (hv : V_d J α V) (lv : M.IsLimitOrdinal α)
    (hx : V_d J β W) (lw : M.IsLimitOrdinal β)
    (src : Smem_d J c V R) (dst : Smem_d J d W T)
    (map : Smap_d J ω c d V W g)
    (de : Rd_entry_d δ δ' g) (jump : M.mem δ δ')
    (closure : ∀ a b, M.mem a δ → Rd_entry_d a b g → M.mem b δ) :
    WeaklyMahlo z ω δ := by
  refine ⟨wδ,reg,?_⟩
  intro C club
  apply Classical.byContradiction
  intro no
  obtain ⟨L,lclub,lsub,llim⟩ := club_accumulation z hw wδ reg club
  have bad a (ha : M.mem a L) : ¬ M.IsRegularCardinal J a :=
    fun r => no ⟨a,lsub a ha,r⟩
  have tv := v_transitive_l J hv
  have tw := v_transitive_l J hx
  have δV := map.1.1.input_mem_of_pairMember de
  have δ'W := map.1.1.output_mem_of_pairMember de
  have lV := v_subset_mem_l J hv δV lclub.1.1
  obtain ⟨L',lW,le⟩ := map.1.1.2.2 L lV
  have bound : GraphDelta0 g := graphDelta0_of_smap z hw tv tw src dst map
  have lc := bound (oc_club_m (.bound 0) (.bound 1)) (oc_club_delta_l ..) (by decide)
    (⟨Fin.cases δ (fun _ => L),fun _ => δ⟩ : Env M 2)
    (⟨Fin.cases δ' (fun _ => L'),fun _ => δ'⟩ : Env M 2) (Fin.cases de (fun _ => le))
  rw [oc_club_sat_l,oc_club_sat_l] at lc
  have od := reg.1.1
  have lmem : M.mem δ L' := by
    apply (lc.mp lclub).mem_of_limit_subset_l reg.isLimitOrdinal jump
    intro b hb
    obtain ⟨a,ha,ba⟩ := lclub.2 b hb
    have ad := lclub.1.1 a ha
    obtain ⟨v,_,av⟩ := map.1.1.2.2 a (tv δ δV a ad)
    have vd := closure a v ad av
    have vL := (map.member_l J z hw src dst av le).mp ha
    have ge := map.ordinal_le_l z hw tv tw src dst av (od.mem ad)
    exact ⟨v,vd,ge b ba,vL⟩
  let vn : Nonempty {x : M.Domain // M.mem x V} := ⟨⟨L,lV⟩⟩
  let wn : Nonempty {x : M.Domain // M.mem x W} := ⟨⟨L',lW⟩⟩
  let ρ : Env (rt_model_l V vn) 1 := ⟨fun _ => ⟨L,lV⟩,fun _ => ⟨L,lV⟩⟩
  let η : Env (rt_model_l W wn) 1 := ⟨fun _ => ⟨L',lW⟩,fun _ => ⟨L',lW⟩⟩
  obtainₛ e,he := ⟪∅[M]⟫
  have transfer := spred_source_l J z hw
    ⟨c,R,d,T,src.empty_pred_l J he,dst.empty_pred_l J he,map⟩ vn wn
    (badLimitClub_m (.bound 0)) (by decide) ρ η (fun _ => le)
  have small := (badLimitClub_iff z hv lv vn ρ (.bound 0)).mpr
    (fun a ha => shortMap_of_nonregular z (llim a ha) (bad a ha))
  obtain ⟨i,f,sc⟩ := (badLimitClub_iff z hx lw wn η (.bound 0)).mp
    (transfer.mp small) δ lmem
  exact shortMap_not_regular z reg sc

#print axioms weaklyMahlo_of_regular_closure_jump
end Goldberg.Internal
