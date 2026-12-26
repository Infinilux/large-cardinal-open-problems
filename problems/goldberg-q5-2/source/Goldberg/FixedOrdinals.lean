import Goldberg.FixedQuotient

/-! The true fixed ordinals below a regular fixed δ form an internal
ω-club. The increasing bounds used for unboundedness are internal ω
iterates of a least ordinal operation; no external cofinality is used. -/
set_option autoImplicit false
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel YesMetaZFC.SetTheory.Ideal
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

private set_predicate CofinalCover / cofinalCover_m (b D) in M satisfies cofinalCover_sat :=
  ⟪∀ x ∈ b, ∃ t ∈ D, x ∈ t⟫

private theorem countable_union_fixed {ω δ α V c R e b D f : M.Domain}
    (hw : M.IsOmega ω) (hv : V_d J α V) (lim : M.IsLimitOrdinal α)
    (src : Smem_d J c V R) (map : Smap_d J ω c c V V e)
    (w : Rd_entry_d ω ω e) (fixed : ∀ n, M.mem n ω → Rd_entry_d n n e)
    (dV : M.mem δ V) (od : M.IsOrdinal δ) (bd : M.mem b δ) (dd : M.MemberSubset D δ)
    (fn : M.IsSetFunctionFromTo J f ω D) (onto : M.IsSetSurjectiveOnto J f ω D)
    (cover : CofinalCover (M := M) b D)
    (upper : ∀ t t', M.mem t D → Rd_entry_d t t' e → M.MemberSubset t' b) :
    Rd_entry_d b b e := by
  have tr := v_transitive_l J hv
  obtain ⟨b',_,be⟩ := map.1.1.2.2 b (tr δ dV b bd)
  obtain ⟨D',_,De⟩ := map.1.1.2.2 D (v_subset_mem_l J hv dV dd)
  have full := omega_surjective_full z hw hv lim src map w fixed De fn onto
  have bounded : GraphDelta0 e := graphDelta0_of_smap z hw tr tr src src map
  have φ := bounded (cofinalCover_m (.bound 0) (.bound 1))
    (.forallMem _ (.existsMem _ (.mem ..))) (by decide)
    (⟨Fin.cases b (fun _ => D),fun _ => b⟩ : Env M 2)
    (⟨Fin.cases b' (fun _ => D'),fun _ => b'⟩ : Env M 2) (Fin.cases be (fun _ => De))
  rw [cofinalCover_sat,cofinalCover_sat] at φ
  have lower := map.ordinal_le_l z hw tr tr src src be (od.mem bd)
  have eq := z.1.eq_of_same_members b b' (fun x => ⟨lower x,fun hx => by
    obtain ⟨t',ht',xt'⟩ := φ.mp cover x hx
    obtain ⟨t,ht,tt'⟩ := full t' ht'
    exact upper t t' ht tt' x xt'⟩)
  exact eq.symm ▸ be

private set_predicate AboveImage / aboveImage_m (e a b) in M :=
  ⟪a ∈ b ∧ ∃ v ∈ b, rd_entry0_sat_l(a,v,e)⟫

/-- The ω-club consists precisely of all genuine fixed ordinals below δ. -/
theorem fixedOrdinals_omegaClub {ω δ α V c R e : M.Domain}
    (hw : M.IsOmega ω) (wd : M.mem ω δ) (reg : M.IsRegularCardinal J δ)
    (hv : V_d J α V) (lim : M.IsLimitOrdinal α)
    (src : Smem_d J c V R) (map : Smap_d J ω c c V V e)
    (w : Rd_entry_d ω ω e) (fixed : ∀ n, M.mem n ω → Rd_entry_d n n e)
    (de : Rd_entry_d δ δ e) :
    ∃ C, OmegaClub J ω δ C ∧ ∀ t, M.mem t C ↔ M.mem t δ ∧ Rd_entry_d t t e := by
  have tr := v_transitive_l J hv
  have dV := map.1.1.input_mem_of_pairMember de
  have od := reg.isCardinal.1
  have ld := reg.isLimitOrdinal
  obtainₛ C,cC := ⟪t ∈ δ | rd_entry0_sat_l(t,t,e)⟫
  refine ⟨C,⟨fun t ht => ((cC t).mp ht).1,?_,?_⟩,cC⟩
  · let φ : BinarySchema 1 := ⟨closedₛ aboveImage_m (.bound 2) (.bound 1) .newest⟩
    let ρ : Env M 1 := (⟨Fin.elim0,fun _ => e⟩ : Env M 0).push e
    have sat a b : φ.denote ρ a b ↔ AboveImage (M := M) e a b := readₛ aboveImage_sat_l z.1 ..
    obtain ⟨G,hG,read⟩ := zf_least_in_ordinal_l z φ ρ (X := δ) od (fun a ha => by
      obtain ⟨v,_,av⟩ := map.1.1.2.2 a (tr δ dV a ha)
      have dv := (map.member_l J z hw src src av de).mp ha
      obtain ⟨s,sd,vs⟩ := ld.2.2 v dv
      have ge := map.ordinal_le_l z hw tr tr src src av (od.mem ha)
      have as' := ordinal_down_l (ZF.modelsKP z) (od.mem ha) (od.mem sd) ge vs
      exact ⟨s,sd,(sat a s).mpr ⟨as',v,vs,av⟩⟩)
    have gf := fn0_function_l (ZF.modelsKP z) hG
    intro a ha
    obtain ⟨a₀,h₀,aa₀⟩ := ld.2.2 a ha
    obtain ⟨f,fn,start,next⟩ := ZFC.iterate_l J z hw gf h₀
    obtainₛ D,hD := ⟪ranₛ(f)⟫ using J
    obtainₛ b,hb := ⟪⋃D⟫
    obtain ⟨c₀,cd,upper⟩ := (reg.range_bounded_of_domain_mem z J wd fn hD).exists_bound
    have dd : M.MemberSubset D δ := fun t ht => ((hD t).mp ht).elim (fun _ et => fn.output_mem_of_pairMember et)
    have ob := Structure.IsOrdinal.of_union (ZF.modelsKP z) hb (fun t ht => od.mem (dd t ht))
    have bd := ordinal_down_l (ZF.modelsKP z) ob od (fun x hx => by
      obtain ⟨r,hr,xr⟩ := (hb x).mp hx
      exact (upper r hr).elim (fun eq => eq ▸ xr) (fun rc => (od.mem cd).transitive r rc x xr)) cd
    obtain ⟨zero,hzero,_⟩ := hw.1.1
    have ab := (hb a).mpr ⟨a₀,(hD a₀).mpr ⟨zero,start zero hzero⟩,aa₀⟩
    have fD : M.IsSetFunctionFromTo J f ω D := ⟨fn.1,fn.2.1,fun n hn => by
      obtain ⟨t,_,nt⟩ := fn.2.2 n hn
      exact ⟨t,(hD t).mpr ⟨n,nt⟩,nt⟩⟩
    refine ⟨b,(cC b).mpr ⟨bd,countable_union_fixed z hw hv lim src map w fixed dV od bd dd fD
      (fun t ht => ((hD t).mp ht).imp fun n nt => ⟨fn.input_mem_of_pairMember nt,nt⟩)
      (fun x hx => (hb x).mp hx) ?_⟩,ab⟩
    intro t t' ht tt' x hx
    obtain ⟨n,nt⟩ := (hD t).mp ht
    obtain ⟨m,mn,hm⟩ := hw.1.2 n (fn.input_mem_of_pairMember nt)
    obtain ⟨s,sd,ms⟩ := fn.2.2 m hm
    obtain ⟨_,v,vs,tv⟩ := (sat t s).mp (read t s (next n m t s mn nt ms)).2.2
    have ts : M.mem t' s := (map.1.1.1.2 t v t' tv tt') ▸ vs
    exact (hb x).mpr ⟨s,(hD s).mpr ⟨m,ms⟩,(od.mem sd).transitive t' ts x hx⟩
  · intro b bd co acc
    obtain ⟨f,cf⟩ := co
    obtain ⟨D,hD,_⟩ := cf.isLimit.2.2
    have coD := cf.range_isCofinalSubset z.1 hD
    have sq := cf.isIncreasing.1.1
    have fn : M.IsSetFunctionFromTo J f ω D := ⟨sq.2.1,sq.2.2,fun n hn => by
      obtain ⟨t,nt⟩ := (sq.2.2 n).mp hn
      exact ⟨t,(hD t).mpr ⟨n,nt⟩,nt⟩⟩
    refine (cC b).mpr ⟨bd,countable_union_fixed z hw hv lim src map w fixed dV od bd
      (fun t ht => od.transitive b bd t (coD.2.1 t ht)) fn
      (fun t ht => ((hD t).mp ht).imp fun n nt => ⟨fn.input_mem_of_pairMember nt,nt⟩)
      (fun x hx => (coD.2.2 x).mp hx) ?_⟩
    intro t t' ht tt' x hx
    obtain ⟨u,ub,tu,uc⟩ := acc t (coD.2.1 t ht)
    have t'u := (map.member_l J z hw src src tt' ((cC u).mp uc).2).mp tu
    exact (od.mem bd).transitive u ub x ((coD.1.1.mem ub).transitive t' t'u x hx)
end Goldberg.Internal