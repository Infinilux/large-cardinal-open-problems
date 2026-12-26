import Goldberg.Q52ClosureJump
import Goldberg.ScottFromBerkeley

set_option autoImplicit false
set_option warningAsError true
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.FilterZF
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

private set_predicate RangeInRegInterval / rangeInRegInterval_m (k b r f) in M :=
  ⟪∀ i ∈ k, ∃ y ∈ r, b ∈ y ∧ AltRegular(y) ∧ rd_entry0_sat_l(i,y,f)⟫

private set_predicate OutputHasPreimage / outputHasPreimage_m (k y f) in M :=
  ⟪∃ i ∈ k, rd_entry0_sat_l(i,y,f)⟫

/-- A rank selfembedding with small critical point cannot fix a long block of true regulars.
The block endpoint can be singular: only its cofinality must exceed the critical point. -/
theorem selfmap_moves_high_regular_in_long_block
    {ω μ χ ν b bI k k' α V c R g : M.Domain}
    (hw : M.IsOmega ω) (hV : V_d J α V) (lV : M.IsLimitOrdinal α)
    (src : Smem_d J c V R) (map : Smap_d J ω c c V V g)
    (cf : M.IsCofinality J χ μ) (eμ : Rd_entry_d μ ν g)
    (bμ : M.mem b μ) (eb : Rd_entry_d b bI g)
    (kχ : M.mem k χ) (ek : Rd_entry_d k k' g) (kk' : M.mem k k')
    (crit : ∀ i, M.mem i k → Rd_entry_d i i g)
    (cof : ∀ x, M.mem x μ → ∃ r, M.mem x r ∧ M.mem r μ ∧ M.IsRegularCardinal J r) :
    ∃ r, M.mem r V ∧ M.mem b r ∧ M.IsRegularCardinal J r ∧ ¬Rd_entry_d r r g := by
  classical
  apply Classical.byContradiction
  intro no
  have fix (r) (rV : M.mem r V) (br : M.mem b r) (rr : M.IsRegularCardinal J r) :
      Rd_entry_d r r g := Classical.byContradiction (fun nf => no ⟨r,rV,br,rr,nf⟩)
  have kp := ZF.modelsKP z
  have om := (cf.hasCofinalSequence.choose_spec.isLimitOrdinal).1
  have ob := om.mem bμ
  have kμ := (cf.minimal (cf.hasCofinalSequence.choose_spec.isLimitOrdinal.hasCofinalOrdinalSequence_self z J)).elim
    (fun eq => eq ▸ kχ) (fun lt => om.transitive χ lt k kχ)
  have tv := v_transitive_l J hV
  have tw := tv
  have bd : GraphDelta0 g := graphDelta0_of_smap z hw tv tv src src map
  have μV := map.1.1.input_mem_of_pairMember eμ
  have tail (x) (xm : M.mem x μ) : ∃ r, M.mem x r ∧ M.mem b r ∧ M.mem r μ ∧ M.IsRegularCardinal J r := by
    rcases om.compare_eq_l z.1 xm bμ with eq | xb | bx
    · obtain ⟨r,xr,rm,rr⟩ := cof x xm
      exact ⟨r,xr,eq ▸ xr,rm,rr⟩
    · obtain ⟨r,br,rm,rr⟩ := cof b bμ
      exact ⟨r,(om.mem rm).transitive b br x xb,br,rm,rr⟩
    · obtain ⟨r,xr,rm,rr⟩ := cof x xm
      exact ⟨r,xr,(om.mem rm).transitive x xr b bx,rm,rr⟩
  obtainₛ S,hS := ⟪r ∈ μ | b ∈ r ∧ Formula.satisfies_isRegularCardinal_iff(r)⟫ using J
  have sub : M.MemberSubset S μ := fun r hr => ((hS r).mp hr).1
  obtain ⟨p,F,cp,bj⟩ := ZF.bounded_cardinal_l J z om (ZF.exists_inclusionInjection z J sub)
  have fst := bj.1.1
  have fμ : M.IsSetFunctionFromTo J F p μ := ⟨fst.1,fst.2.1,fun i hi => by
    obtain ⟨y,ys,iy⟩ := fst.2.2 i hi
    exact ⟨y,sub y ys,iy⟩⟩
  have ksub : M.MemberSubset k p := by
    rcases KP.ordinal_trichotomy_l kp (om.mem kμ) cp.1 with e | h | h
    · exact e ▸ fun _ => id
    · exact cp.1.transitive k h
    · obtainₛ Z,hZ := ⟪ranₛ(F)⟫ using J via fμ
      obtain ⟨t,tm,fb⟩ := (cf.range_bounded_of_domain_mem z J (cf.1.1.transitive k kχ p h) fμ hZ).exists_bound
      obtain ⟨r,tr,br,rm,rr⟩ := tail t tm
      obtain ⟨i,_,ir⟩ := bj.2 r ((hS r).mpr ⟨rm,br,rr⟩)
      exact (KP.mem_irrefl_d kp t ((fb r ((hZ r).mpr ⟨i,ir⟩)).elim (fun eq => eq ▸ tr) (fun rt => (om.mem tm).transitive r rt t tr))).elim
  obtainₛ f,hf := ⟪F ↾ k⟫ using J
  have fn := hf.isSetFunctionFromTo fμ ksub
  have finj : M.IsSetInjectionFromTo J f k μ := ⟨fn,fun i j y iy jy =>
    bj.1.2 i j y ((hf.2 i y).mp iy).2 ((hf.2 j y).mp jy).2⟩
  have fV : M.mem f V := v_relation_mem_l J hV lV μV (fun q hq => by
    obtain ⟨i,y,pr⟩ := fn.1.1 q hq
    have iy : M.PairMember J i y f := ⟨q,pr,hq⟩
    exact ⟨i,om.transitive k kμ i (fn.input_mem_of_pairMember iy),y,fn.output_mem_of_pairMember iy,pr⟩)
  obtain ⟨f',f'W,ef⟩ := map.1.1.2.2 f fV
  have inj := bd (co_inj0_m (.bound 0 : Term 3) (.bound 1) (.bound 2)) (co_inj0_delta_l ..) (by decide)
    (triple M k μ f) (triple M k' ν f') (Fin.cases ek (Fin.cases eμ (Fin.cases ef (fun j => Fin.elim0 j))))
  rw [co_inj0_sat_l z.1,co_inj0_sat_l z.1] at inj
  have inj' := (co_inj0_iff_l kp).mp (inj.mp ((co_inj0_iff_l kp).mpr finj))
  have kV := map.1.1.input_mem_of_pairMember ek
  have k'W := map.1.1.output_mem_of_pairMember ek
  have bV := map.1.1.input_mem_of_pairMember eb
  have bIW := map.1.1.output_mem_of_pairMember eb
  have rV := μV
  have rIW := map.1.1.output_mem_of_pairMember eμ
  let vn : Nonempty {x : M.Domain // M.mem x V} := ⟨⟨k,kV⟩⟩
  let wn : Nonempty {x : M.Domain // M.mem x V} := ⟨⟨k',k'W⟩⟩
  let ρ : Env (rt_model_l V vn) 4 :=
    ⟨Fin.cases ⟨k,kV⟩ (Fin.cases ⟨b,bV⟩ (Fin.cases ⟨μ,rV⟩ (fun _ => ⟨f,fV⟩))),fun _ => ⟨k,kV⟩⟩
  let τ : Env (rt_model_l V wn) 4 :=
    ⟨Fin.cases ⟨k',k'W⟩ (Fin.cases ⟨bI,bIW⟩ (Fin.cases ⟨ν,rIW⟩ (fun _ => ⟨f',f'W⟩))),fun _ => ⟨k',k'W⟩⟩
  obtainₛ e,he := ⟪∅[M]⟫
  have tr := spred_source_l J z hw
    ⟨c,R,c,R,src.empty_pred_l J he,src.empty_pred_l J he,map⟩ vn wn
    (rangeInRegInterval_m (.bound 0) (.bound 1) (.bound 2) (.bound 3)) (by decide) ρ τ
    (Fin.cases ek (Fin.cases eb (Fin.cases eμ (fun _ => ef))))
  rw [rangeInRegInterval_sat_l (rt_model_ext_l z.1 tv vn),rangeInRegInterval_sat_l (rt_model_ext_l z.1 tw wn)] at tr
  have arv : RangeInRegInterval (M := rt_model_l V vn) ⟨k,kV⟩ ⟨b,bV⟩ ⟨μ,rV⟩ ⟨f,fV⟩ := by
    intro i ik
    obtain ⟨y,_,iy⟩ := fn.2.2 i.val ik
    have yS := fst.output_mem_of_pairMember ((hf.2 i.val y).mp iy).2
    obtain ⟨_,by',ry⟩ := (hS y).mp yS
    have yr := fn.output_mem_of_pairMember iy
    let yv : (rt_model_l V vn).Domain := ⟨y,tv μ rV y yr⟩
    have ent := rt_model_delta_l tv vn (rd_entry0_delta_l (.bound 0 : Term 3) (.bound 1) (.bound 2))
      (triple (rt_model_l V vn) i yv ⟨f,fV⟩)
    rw [rd_entry0_sat_l (rt_model_ext_l z.1 tv vn),rd_entry0_sat_l z.1] at ent
    exact ⟨yv,yr,by',(altRegular_limitRank_iff z hV lV vn yv).mpr ry,ent.mpr iy⟩
  let kw : (rt_model_l V wn).Domain := ⟨k,tw k' k'W k kk'⟩
  obtain ⟨y,yr,by',ry,kyw⟩ := tr.mp arv kw kk'
  have byReal : M.mem b y.val := ordinal_down_l kp ob ((altRegular_limitRank_iff z hV lV wn y).mp ry).1.1 (map.ordinal_le_l z hw tv tv src src eb ob) by'
  have ey := fix y.val y.property byReal ((altRegular_limitRank_iff z hV lV wn y).mp ry)
  have ent := rt_model_delta_l tw wn (rd_entry0_delta_l (.bound 0 : Term 3) (.bound 1) (.bound 2))
    (triple (rt_model_l V wn) kw y ⟨f',f'W⟩)
  rw [rd_entry0_sat_l (rt_model_ext_l z.1 tw wn),rd_entry0_sat_l z.1] at ent
  have ky : Rd_entry_d k y.val f' := ent.mp kyw
  have t := bd (outputHasPreimage_m (.bound 0 : Term 3) (.bound 1) (.bound 2))
    (.existsMem _ (rd_entry0_delta_l ..)) (by decide)
    (triple M k y.val f) (triple M k' y.val f') (Fin.cases ek (Fin.cases ey (Fin.cases ef (fun i => Fin.elim0 i))))
  rw [outputHasPreimage_sat_l z.1,outputHasPreimage_sat_l z.1] at t
  obtain ⟨i,ik,iy⟩ := t.mpr ⟨k,kk',ky⟩
  have iy' := (map.entry_l z hw tv tw src src (crit i ik) ey ef).mp iy
  exact KP.mem_irrefl_d kp k ((inj'.2 i k y.val iy' ky) ▸ ik)

/-- Unbounded high triples gamma < j(gamma) < j²(gamma) of actual regulars
on one genuine rank selfembedding with a critical point in any prescribed
tail below lambda. No ordinal above the critical point is assumed fixed. -/
theorem rankBerkeley_iterable_high_regular {ω lam b t : M.Domain}
    (hw : M.IsOmega ω) (rb : OrdinaryRankBerkeley J ω lam) (ob : M.IsOrdinal b) (tl : M.mem t lam) :
    ∃ α V c R g k k' γ μ ν, V_d J α V ∧ M.IsLimitOrdinal α ∧ Smem_d J c V R ∧
      Smap_d J ω c c V V g ∧ M.mem t k ∧ M.mem k lam ∧ Rd_entry_d k k' g ∧ M.mem k k' ∧
      M.IsOrdinal k ∧ (∀ i, M.mem i k → Rd_entry_d i i g) ∧
      M.mem b γ ∧ M.IsRegularCardinal J γ ∧ Rd_entry_d γ μ g ∧ M.mem γ μ ∧
      M.IsRegularCardinal J μ ∧ Rd_entry_d μ ν g ∧ M.mem μ ν ∧ M.IsRegularCardinal J ν := by
  obtainₛ P,hP := ⟪{lam,lam}⟫
  obtain ⟨a,oa,ba,up⟩ := ordinal_member_bound z ob P
  have la := up lam ((hP lam).mpr (.inl rfl)) rb.1
  obtain ⟨χ,aχ,rχ⟩ := unbounded_regulars_of_rankBerkeley z hw rb a oa
  obtain ⟨σ,T,typ,_⟩ := scottType_exists J z ω
  have elig : EligibleType J ω lam T := ⟨ω,σ,omega_tailClosed_of_ordinary z hw rb,typ⟩
  obtain ⟨η,asc,cf⟩ := calibrated_of_eligible z hw rb.1 rb.2.1 elig rχ
  have le := cf.hasCofinalSequence.choose_spec.isLimitOrdinal
  have ax := cf.minimal (le.hasCofinalOrdinalSequence_self z J)
  have aη := ax.elim (fun eq => eq ▸ aχ) (fun lt => le.1.transitive χ lt a aχ)
  have bη := le.1.transitive a aη b ba
  have lχ := rχ.1.1.transitive a aχ lam la
  have regcof := regulars_unbounded_below_asc_marker z hw rb le.1
    (fun ξ α V A hξ hη hV lim hA => asc ξ hξ α V A hη hV lim hA)
  obtain ⟨α,V,hV,lV,ηV,bV,lamV,_⟩ :=
    limit_rank_for_parameters z (A := η) (ρ := b) (lam := lam) (ζ := t)
  obtain ⟨c,R,g,k,k',src,map,tk,kl,ek,kk',ok,fix⟩ :=
    rb.2.2 t tl α V (ZF.v_ordinal_height_l z hV rb.1 lamV) hV
  obtain ⟨η',_,eη⟩ := map.1.1.2.2 η ηV
  obtain ⟨b',_,eb⟩ := map.1.1.2.2 b bV
  obtain ⟨γ,γV,bγ,rγ,nfix⟩ := selfmap_moves_high_regular_in_long_block z hw hV lV src map cf eη
    bη eb (rχ.1.1.transitive lam lχ k kl) ek kk' fix regcof
  obtain ⟨μ,μV,eγ⟩ := map.1.1.2.2 γ γV
  obtain ⟨ν,_,eμ⟩ := map.1.1.2.2 μ μV
  have rμ := (reg_iff_of_limit_rank_map z hw hV lV hV lV src src map eγ).mp rγ
  have rν := (reg_iff_of_limit_rank_map z hw hV lV hV lV src src map eμ).mp rμ
  have γμ : M.mem γ μ := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP z) rγ.1.1 rμ.1.1 with eq | lt | gt
    · exact (nfix (eq.symm ▸ eγ)).elim
    · exact lt
    · have h := map.ordinal_le_l z hw (v_transitive_l J hV) (v_transitive_l J hV) src src eγ rγ.1.1
      exact (KP.mem_irrefl_d (ZF.modelsKP z) μ (h μ gt)).elim
  exact ⟨α,V,c,R,g,k,k',γ,μ,ν,hV,lV,src,map,tk,kl,ek,kk',ok,fix,bγ,rγ,eγ,γμ,rμ,eμ,
    (map.member_l J z hw src src eγ eμ).mp γμ,rν⟩

#print axioms rankBerkeley_iterable_high_regular

set_predicate ExactSeedCof / exactSeedCof_m (b x) in M :=
  ⟪Formula.satisfies_isLimitOrdinal_iff(x) ∧ (∀ i ∈ b, JumpCofTail(i,x)) ∧ ¬ JumpCofTail(b,x)⟫

theorem exactSeedCof_iff {b x : M.Domain} (ob : M.IsOrdinal b) :
    ExactSeedCof (M := M) b x ↔ M.IsCofinality J b x := by
  constructor
  · intro ⟨lim,lower,upper⟩
    obtain ⟨k,cf⟩ := ZF.cofinality_exists_l J z lim
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP z) ob cf.1.1 with eq | bk | kb
    · exact eq.symm ▸ cf
    · exact (upper ((jumpCofTail_iff z ob).mpr ⟨k,bk,cf⟩)).elim
    · obtain ⟨l,kl,cf'⟩ := (jumpCofTail_iff z cf.1.1).mp (lower k kb)
      exact (KP.mem_irrefl_d (ZF.modelsKP z) k ((cf'.eq cf) ▸ kl)).elim
  · intro cf
    refine ⟨cf.hasCofinalSequence.choose_spec.isLimitOrdinal,fun i ib => (jumpCofTail_iff z (ob.mem ib)).mpr ⟨b,ib,cf⟩,?_⟩
    intro tail
    obtain ⟨k,bk,cf'⟩ := (jumpCofTail_iff z ob).mp tail
    exact KP.mem_irrefl_d (ZF.modelsKP z) b ((cf'.eq cf) ▸ bk)

private theorem exactSeedCof_abs {α V : M.Domain} (hV : V_d J α V) (lV : M.IsLimitOrdinal α)
    (nv : Nonempty {x : M.Domain // M.mem x V}) (b x : (rt_model_l V nv).Domain) :
    ExactSeedCof (M := rt_model_l V nv) b x ↔ ExactSeedCof (M := M) b.val x.val := by
  have tr := v_transitive_l J hV
  constructor
  · rintro ⟨lim,l,u⟩
    exact ⟨(rt_limit_l tr nv (ZF.modelsKP z) x).mp lim, fun i hi =>
      (jumpCofTail_abs z hV lV nv ⟨i,tr b.val b.property i hi⟩ x).mp (l ⟨i,tr b.val b.property i hi⟩ hi),
      fun h => u ((jumpCofTail_abs z hV lV nv b x).mpr h)⟩
  · rintro ⟨lim,l,u⟩
    exact ⟨(rt_limit_l tr nv (ZF.modelsKP z) x).mpr lim, fun i hi =>
      (jumpCofTail_abs z hV lV nv i x).mpr (l i.val hi),fun h => u ((jumpCofTail_abs z hV lV nv b x).mp h)⟩

private set_predicate ExactStratumContains / exactStratumContains_m (m b X) in M :=
  ⟪∀ x ∈ m, ExactSeedCof(b,x) → x ∈ X⟫

/-- The seed contains the actual set of ordinals of cofinality b whenever the image of b is cf(theta). -/
theorem seed_contains_exact_cofinality_of_image
    {ω μ ν θ U b b' α β V W c d R T g : M.Domain}
    (hw : M.IsOmega ω) (hV : V_d J α V) (lV : M.IsLimitOrdinal α)
    (hW : V_d J β W) (lW : M.IsLimitOrdinal β)
    (src : Smem_d J c V R) (dst : Smem_d J d W T) (map : Smap_d J ω c d V W g)
    (eμ : Rd_entry_d μ ν g) (eb : Rd_entry_d b b' g) (θν : M.mem θ ν)
    (cfθ : M.IsCofinality J μ θ) (ob : M.IsOrdinal b) (same : b' = μ)
    (memU : ∀ X, M.mem X U ↔ M.MemberSubset X μ ∧ ∃ Y, Rd_entry_d X Y g ∧ M.mem θ Y) :
    ∃ X, M.mem X U ∧ ∀ x, M.mem x X ↔ M.mem x μ ∧ M.IsCofinality J b x := by
  obtainₛ X,hX := ⟪x ∈ μ | ExactSeedCof(b,x)⟫
  have sX : M.MemberSubset X μ := fun x hx => ((hX x).mp hx).1
  have tv := v_transitive_l J hV
  have tw := v_transitive_l J hW
  have μV := map.1.1.input_mem_of_pairMember eμ
  have νW := map.1.1.output_mem_of_pairMember eμ
  have bV := map.1.1.input_mem_of_pairMember eb
  have b'W := map.1.1.output_mem_of_pairMember eb
  have XV := v_subset_mem_l J hV μV sX
  obtain ⟨Y,YW,eX⟩ := map.1.1.2.2 X XV
  let vn : Nonempty {x : M.Domain // M.mem x V} := ⟨⟨μ,μV⟩⟩
  let wn : Nonempty {x : M.Domain // M.mem x W} := ⟨⟨ν,νW⟩⟩
  let ρ := triple (rt_model_l V vn) ⟨μ,μV⟩ ⟨b,bV⟩ ⟨X,XV⟩
  let τ := triple (rt_model_l W wn) ⟨ν,νW⟩ ⟨b',b'W⟩ ⟨Y,YW⟩
  obtainₛ e,he := ⟪∅[M]⟫
  have tr := spred_source_l J z hw
    ⟨c,R,d,T,src.empty_pred_l J he,dst.empty_pred_l J he,map⟩ vn wn
    (exactStratumContains_m (.bound 0) (.bound 1) (.bound 2)) (by decide) ρ τ
    (Fin.cases eμ (Fin.cases eb (Fin.cases eX (fun i => Fin.elim0 i))))
  rw [exactStratumContains_sat_l (rt_model_ext_l z.1 tv vn),exactStratumContains_sat_l (rt_model_ext_l z.1 tw wn)] at tr
  have sx : ExactStratumContains (M := rt_model_l V vn) ⟨μ,μV⟩ ⟨b,bV⟩ ⟨X,XV⟩ := fun x xm ht =>
    (hX x.val).mpr ⟨xm,(exactSeedCof_abs z hV lV vn _ x).mp ht⟩
  let t : (rt_model_l W wn).Domain := ⟨θ,tw ν νW θ θν⟩
  have ht := (exactSeedCof_iff z (same.symm ▸ cfθ.1.1)).mpr (same.symm ▸ cfθ)
  exact ⟨X,(memU X).mpr ⟨sX,Y,eX,tr.mp sx t θν ((exactSeedCof_abs z hW lW wn _ t).mpr ht)⟩,fun x => (hX x).trans (and_congr_right (fun _ => exactSeedCof_iff z ob))⟩



private set_predicate SeedIntersection / seedIntersection_m (m l P f X) in M :=
  ⟪∀ x ∈ m, (∀ i ∈ l, ∃ A ∈ P, rd_entry0_sat_l(i,A,f) ∧ x ∈ A) → x ∈ X⟫

/-- Actual completeness of the derived ultrafilter below the critical point
of the same rank map. The input is a model-internal sequence, and the output
is its literal intersection on the carrier. -/
theorem exact_seed_complete_at_critical_point
    {ω μ ν θ U k α V c R g : M.Domain}
    (hw : M.IsOmega ω) (hV : V_d J α V) (lim : M.IsLimitOrdinal α)
    (src : Smem_d J c V R) (map : Smap_d J ω c c V V g)
    (eμ : Rd_entry_d μ ν g) (θν : M.mem θ ν) (ok : M.IsOrdinal k)
    (fixed : ∀ i, M.mem i k → Rd_entry_d i i g)
    (memU : ∀ X, M.mem X U ↔ M.MemberSubset X μ ∧ ∃ Y, Rd_entry_d X Y g ∧ M.mem θ Y) :
    OrdComplete z k U := by
  intro l f lk fn
  have tv := v_transitive_l J hV
  have eL := fixed l lk
  have lV := map.1.1.input_mem_of_pairMember eL
  have μV := map.1.1.input_mem_of_pairMember eμ
  obtainₛ P,hP := ⟪𝒫(μ)⟫
  have PV := v_power_mem_l J hV lim μV hP
  obtain ⟨P',_,eP⟩ := map.1.1.2.2 P PV
  obtain ⟨Z,ZV,lZ,PZ⟩ := v_joint_bound_l J hV lV PV
  have fV : M.mem f V := v_relation_mem_l J hV lim ZV (fun q hq => by
    obtain ⟨i,A,pr⟩ := fn.1.1 q hq
    have iA : M.PairMember J i A f := ⟨q,pr,hq⟩
    exact ⟨i,lZ i (fn.input_mem_of_pairMember iA),A,PZ A ((hP A).mpr
      (((memU A).mp (fn.output_mem_of_pairMember iA)).1)),pr⟩)
  obtain ⟨f',_,ef⟩ := map.1.1.2.2 f fV
  obtainₛ X,hX := ⟪x ∈ μ | ∀ i ∈ l, ∃ A ∈ P, rd_entry0_sat_l(i,A,f) ∧ x ∈ A⟫
  have sub : M.MemberSubset X μ := fun x hx => ((hX x).mp hx).1
  obtain ⟨X',_,eX⟩ := map.1.1.2.2 X (v_subset_mem_l J hV μV sub)
  let five (a b c d e : M.Domain) : Env M 5 :=
    ⟨Fin.cases a (Fin.cases b (Fin.cases c (Fin.cases d (fun _ => e)))),fun _ => a⟩
  have bd : GraphDelta0 g := graphDelta0_of_smap z hw tv tv src src map
  have push := bd (seedIntersection_m (.bound 0 : Term 5) (.bound 1) (.bound 2) (.bound 3) (.bound 4))
    (.forallMem _ (.imp (.forallMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..) (.mem ..)))) (.mem ..))) (by decide)
    (five μ l P f X) (five ν l P' f' X')
    (Fin.cases eμ (Fin.cases eL (Fin.cases eP (Fin.cases ef (Fin.cases eX (fun i => Fin.elim0 i))))))
  rw [seedIntersection_sat_l z.1,seedIntersection_sat_l z.1] at push
  have row : SeedIntersection (M := M) μ l P f X := fun x xm good => (hX x).mpr ⟨xm,good⟩
  refine ⟨X,(memU X).mpr ⟨sub,X',eX,push.mp row θ θν (fun i il => ?_)⟩,?_⟩
  · obtain ⟨A,AU,iA⟩ := fn.2.2 i il
    obtain ⟨sA,A',eA,hit⟩ := (memU A).mp AU
    exact ⟨A',(map.member_l J z hw src src eA eP).mp ((hP A).mpr sA),
      (map.entry_l z hw tv tv src src (fixed i (ok.transitive l lk i il)) eA ef).mp iA,hit⟩
  · intro i A il iA x hx
    obtain ⟨B,_,iB,xb⟩ := ((hX x).mp hx).2 i il
    exact (fn.1.2 i B A iB iA) ▸ xb

#print axioms exact_seed_complete_at_critical_point

/-- Positive departure from the first-jump obstruction: at unbounded true regulars
the native supremum seed concentrates on one real source cofinality stratum,
with that cofinality itself above the prescribed bound. -/
theorem rankBerkeley_unbounded_single_stratum_weak_normal_seed
    {ω lam b t : M.Domain} (hw : M.IsOmega ω) (rb : OrdinaryRankBerkeley J ω lam)
    (ob : M.IsOrdinal b) (tl : M.mem t lam) :
    ∃ α V c R g k k' γ μ ν θ U S, V_d J α V ∧ M.IsLimitOrdinal α ∧ Smem_d J c V R ∧
      Smap_d J ω c c V V g ∧ M.mem t k ∧ M.mem k lam ∧ Rd_entry_d k k' g ∧ M.mem k k' ∧
      M.IsOrdinal k ∧ (∀ i, M.mem i k → Rd_entry_d i i g) ∧
      M.mem b γ ∧ M.IsRegularCardinal J γ ∧ Rd_entry_d γ μ g ∧ M.mem γ μ ∧
      M.IsRegularCardinal J μ ∧ Rd_entry_d μ ν g ∧ M.mem μ ν ∧ M.IsRegularCardinal J ν ∧
      M.mem θ ν ∧ M.IsCofinality J μ θ ∧
      (∀ X, M.mem X U ↔ M.MemberSubset X μ ∧ ∃ Y, Rd_entry_d X Y g ∧ M.mem θ Y) ∧
      Maximal_d (ℳ := M) μ U ∧ (∀ C, Oc_club_d μ C → M.mem C U) ∧ SeedWeakNormal z μ U ∧
      OrdComplete z k U ∧ M.mem S U ∧ (∀ x, M.mem x S ↔ M.mem x μ ∧ M.IsCofinality J γ x) := by
  obtain ⟨α,V,c,R,g,k,k',γ,μ,ν,rk,lim,src,map,tk,kl,ek,kk,ok,fixed,bγ,rγ,eγ,γμ,rμ,eμ,μν,rν⟩ :=
    rankBerkeley_iterable_high_regular z hw rb ob tl
  obtain ⟨θ,U,θν,cf,memU,maxU,clubs,wn⟩ :=
    regular_image_weakly_normal_seed z hw rk lim rk src src map rμ rν eμ μν
  obtain ⟨S,SU,spec⟩ := seed_contains_exact_cofinality_of_image z hw rk lim rk lim src src map eμ eγ θν cf rγ.1.1 rfl memU
  exact ⟨α,V,c,R,g,k,k',γ,μ,ν,θ,U,S,rk,lim,src,map,tk,kl,ek,kk,ok,fixed,bγ,rγ,eγ,γμ,rμ,eμ,μν,rν,θν,cf,memU,maxU,clubs,wn,exact_seed_complete_at_critical_point z hw rk lim src map eμ θν ok fixed memU,SU,spec⟩

#print axioms rankBerkeley_unbounded_single_stratum_weak_normal_seed

/-- If the actual large carrier H is fixed, its elements cannot all be fixed.
This is ambient internal injection, not a metatheoretic enumeration. -/
theorem selfmap_moves_member_of_fixed_large_carrier
    {ω lam k k' H F α V c R g : M.Domain}
    (hw : M.IsOmega ω) (rk : V_d J α V) (lim : M.IsLimitOrdinal α)
    (src : Smem_d J c V R) (map : Smap_d J ω c c V V g)
    (ol : M.IsOrdinal lam) (kl : M.mem k lam) (ek : Rd_entry_d k k' g)
    (jump : M.mem k k') (fixed : ∀ i, M.mem i k → Rd_entry_d i i g)
    (eH : Rd_entry_d H H g) (big : M.IsSetInjectionFromTo J F lam H) :
    ∃ x, M.mem x H ∧ ¬ Rd_entry_d x x g := by
  apply Classical.byContradiction
  intro no
  have fix x (xH : M.mem x H) : Rd_entry_d x x g :=
    Classical.byContradiction (fun h => no ⟨x,xH,h⟩)
  obtainₛ f,r := ⟪F ↾ k⟫ using J
  have fn := r.isSetFunctionFromTo big.1 (ol.transitive k kl)
  have inj : M.IsSetInjectionFromTo J f k H := ⟨fn,fun i j y iy jy =>
    big.2 i j y ((r.2 i y).mp iy).2 ((r.2 j y).mp jy).2⟩
  have tv := v_transitive_l J rk
  have HV := map.1.1.input_mem_of_pairMember eH
  have kV := map.1.1.input_mem_of_pairMember ek
  obtain ⟨Z,ZV,kZ,HZ⟩ := v_joint_bound_l J rk kV HV
  have fV := v_relation_mem_l J rk lim ZV (F := f) (fun q hq => by
    obtain ⟨i,y,pr⟩ := fn.1.1 q hq
    have iy : M.PairMember J i y f := ⟨q,pr,hq⟩
    exact ⟨i,kZ i (fn.input_mem_of_pairMember iy),y,HZ y (fn.output_mem_of_pairMember iy),pr⟩)
  obtain ⟨f',_,ef⟩ := map.1.1.2.2 f fV
  have bd : GraphDelta0 g := graphDelta0_of_smap z hw tv tv src src map
  have q := bd (co_inj0_m (.bound 0 : Term 3) (.bound 1) (.bound 2)) (co_inj0_delta_l ..) (by decide)
    (triple M k H f) (triple M k' H f') (Fin.cases ek (Fin.cases eH (Fin.cases ef (fun i => Fin.elim0 i))))
  rw [co_inj0_sat_l z.1,co_inj0_sat_l z.1] at q
  have inj' := (co_inj0_iff_l (ZF.modelsKP z)).mp (q.mp ((co_inj0_iff_l (ZF.modelsKP z)).mpr inj))
  obtain ⟨y,yH,ky⟩ := inj'.1.2.2 k jump
  have ey := fix y yH
  have tr := bd (outputHasPreimage_m (.bound 0 : Term 3) (.bound 1) (.bound 2))
    (.existsMem _ (rd_entry0_delta_l ..)) (by decide)
    (triple M k y f) (triple M k' y f') (Fin.cases ek (Fin.cases ey (Fin.cases ef (fun i => Fin.elim0 i))))
  rw [outputHasPreimage_sat_l z.1,outputHasPreimage_sat_l z.1] at tr
  obtain ⟨i,ik,iy⟩ := tr.mpr ⟨k,jump,ky⟩
  exact KP.mem_irrefl_d (ZF.modelsKP z) k ((inj'.2 i k y ((map.entry_l z hw tv tv src src (fixed i ik) ey ef).mp iy) ky) ▸ ik)

private set_predicate CoverComplement / coverComplement_m (δ f i B) in M :=
  ⟪∃ X, rd_entry0_sat_l(i,X,f) ∧ ∀ a, a ∈ B ↔ a ∈ δ ∧ ¬ a ∈ X⟫

/-- Any actual short ordinal-indexed cover of a U-member has a selected row.
There is no choice of representatives: f must already be an internal graph.
The rows need not be disjoint for the selection assertion itself. -/
theorem complete_ultra_selects_actual_cover
    {μ k n U S f P : M.Domain}
    (ul : Maximal_d (ℳ := M) μ U) (complete : OrdComplete z k U) (nk : M.mem n k)
    (pow : M.IsPowerSetOf P μ) (fn : M.IsSetFunctionFromTo J f n P) (SU : M.mem S U)
    (cover : ∀ x, M.mem x S → ∃ i X, M.mem i n ∧ M.PairMember J i X f ∧ M.mem x X) :
    ∃ i X, M.mem i n ∧ M.PairMember J i X f ∧ M.mem X U := by
  apply Classical.byContradiction
  intro no
  obtainₛ h,hf,read := ⟪i ∈ n ↦ B ∈ U | CoverComplement(μ,f,i,B) ∧ B ∈ U⟫
  · intro i hi
    obtain ⟨X,XP,iX⟩ := fn.2.2 i hi
    obtainₛ B,br := ⟪a ∈ μ | ¬ a ∈ X⟫
    rcases maximal_decides_d (ZF.modelsKP z) pow ul ((pow X).mp XP) br with XU | BU
    · exact (no ⟨i,X,hi,iX,XU⟩).elim
    · exact ⟨B,⟨X,iX,br⟩,BU⟩
  · intro i _ A B ha hb
    obtain ⟨⟨X,iX,ar⟩,_⟩ := ha
    obtain ⟨⟨Y,iY,br⟩,_⟩ := hb
    obtain rfl := fn.1.2 i X Y iX iY
    exact z.1.eq_of_same_members A B (fun a => (ar a).trans (br a).symm)
  obtain ⟨D,DU,all⟩ := complete n h nk hf
  obtain ⟨A,AU,aD,aS⟩ := ul.1.2.2.2 D S DU SU
  obtain ⟨x,xa⟩ := ul.2.1 A AU
  obtain ⟨i,X,hi,iX,xX⟩ := cover x (aS x xa)
  obtain ⟨B,_,iB⟩ := hf.2.2 i hi
  obtain ⟨⟨Y,iY,br⟩,_⟩ := ((read i B).mp iB).2
  obtain rfl := fn.1.2 i X Y iX iY
  exact ((br x).mp (all i B hi iB x (aD x xa))).2 xX

#print axioms selfmap_moves_member_of_fixed_large_carrier
#print axioms complete_ultra_selects_actual_cover

/-- Endpoint of homogenizing the *length of an actual atom decomposition*. If the
large H is fixed by j and its pairs admit covers of size below a fixed v<crit(j),
the real supremum seed selects a piece having the stated property. The covers
need only exist one pair at a time, and need only cover modulo a native club.
In particular this does not claim to produce the marked homogeneous H. -/
theorem orbit_seed_selects_actual_piece
    {ω lam k k' H F α V c R g b v : M.Domain}
    (Piece : M.Domain → M.Domain → M.Domain → Prop)
    (hw : M.IsOmega ω) (rk : V_d J α V) (lim : M.IsLimitOrdinal α)
    (src : Smem_d J c V R) (map : Smap_d J ω c c V V g)
    (ol : M.IsOrdinal lam) (kl : M.mem k lam) (ek : Rd_entry_d k k' g)
    (jump : M.mem k k') (fixed : ∀ i, M.mem i k → Rd_entry_d i i g)
    (eH : Rd_entry_d H H g) (big : M.IsSetInjectionFromTo J F lam H)
    (members : ∀ x, M.mem x H → M.mem b x ∧ M.IsRegularCardinal J x) (vk : M.mem v k)
    (covers : ∀ γ μ, M.mem γ H → M.mem μ H → M.mem γ μ → ∃ C f P,
      Oc_club_d μ C ∧ M.IsPowerSetOf P μ ∧ M.IsSetFunctionFromTo J f v P ∧
      (∀ x, M.mem x C → M.IsCofinality J γ x →
        ∃ i X, M.mem i v ∧ M.PairMember J i X f ∧ M.mem x X) ∧
      ∀ i X, M.mem i v → M.PairMember J i X f → Piece γ μ X) :
    ∃ γ μ ν U X, M.mem γ H ∧ M.mem μ H ∧ M.mem ν H ∧ M.mem b γ ∧
      Rd_entry_d γ μ g ∧ M.mem γ μ ∧ Rd_entry_d μ ν g ∧ M.mem μ ν ∧
      Maximal_d (ℳ := M) μ U ∧ (∀ C, Oc_club_d μ C → M.mem C U) ∧
      SeedWeakNormal z μ U ∧ OrdComplete z k U ∧ M.mem X U ∧ Piece γ μ X := by
  obtain ⟨γ,γH,ne⟩ :=
    selfmap_moves_member_of_fixed_large_carrier z hw rk lim src map ol kl ek jump fixed eH big
  have tr := v_transitive_l J rk
  have HV := map.1.1.input_mem_of_pairMember eH
  obtain ⟨μ,μV,eγ⟩ := map.1.1.2.2 γ (tr H HV γ γH)
  obtain ⟨ν,_,eμ⟩ := map.1.1.2.2 μ μV
  have μH := (map.member_l J z hw src src eγ eH).mp γH
  have νH := (map.member_l J z hw src src eμ eH).mp μH
  obtain ⟨bγ,rγ⟩ := members γ γH
  have rμ := (members μ μH).2
  have γμ : M.mem γ μ := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP z) rγ.1.1 rμ.1.1 with eq | up | down
    · exact (ne (eq.symm ▸ eγ)).elim
    · exact up
    · exact (KP.mem_irrefl_d (ZF.modelsKP z) μ (map.ordinal_le_l z hw tr tr src src eγ rγ.1.1 μ down)).elim
  have μν := (map.member_l J z hw src src eγ eμ).mp γμ
  obtain ⟨θ,U,θν,cf,memU,ul,clubs,wn⟩ := regular_image_weakly_normal_seed z hw rk lim rk
    src src map rμ (members ν νH).2 eμ μν
  obtain ⟨S,SU,spec⟩ := seed_contains_exact_cofinality_of_image z hw rk lim rk lim
    src src map eμ eγ θν cf rγ.1.1 rfl memU
  have complete := exact_seed_complete_at_critical_point z hw rk lim src map eμ θν (ol.mem kl) fixed memU
  obtain ⟨C,f,P,cb,pow,fn,covered,good⟩ := covers γ μ γH μH γμ
  obtain ⟨A,AU,aC,aS⟩ := ul.1.2.2.2 C S (clubs C cb) SU
  obtain ⟨i,X,hi,iX,XU⟩ := complete_ultra_selects_actual_cover z ul complete vk pow fn AU
    (fun x hx => covered x (aC x hx) (((spec x).mp (aS x hx)).2))
  exact ⟨γ,μ,ν,U,X,γH,μH,νH,bγ,eγ,γμ,eμ,μν,ul,clubs,wn,complete,XU,good i X hi iX⟩

#print axioms orbit_seed_selects_actual_piece

def stratumUnary (H : M.Domain) : Env M 1 := ⟨fun _ => H,fun _ => H⟩

/-- Any set uniquely defined by a parameter-free formula is fixed by an
actual self-map on an arbitrarily high finite-reflection rank, with any
prescribed lower bound on the same critical point. No closure of a given
rank, sorting of maps, or assumption j(H)=H is required. -/
theorem rankBerkeley_fixes_canonical_mark
    {ω lam t τ H : M.Domain} (hw : M.IsOmega ω) (rb : OrdinaryRankBerkeley J ω lam)
    (tl : M.mem t lam) (oτ : M.IsOrdinal τ)
    (φ : Formula 1 1) (closed : φ.FreeClosed)
    (read : Formula.satisfies (stratumUnary H) φ)
    (unique : ∀ H', Formula.satisfies (stratumUnary H') φ → H' = H) :
    ∃ α V c R g k k', M.mem τ α ∧ V_d J α V ∧ M.IsLimitOrdinal α ∧
      Smem_d J c V R ∧ Smap_d J ω c c V V g ∧ M.mem t k ∧ M.mem k lam ∧
      Rd_entry_d k k' g ∧ M.mem k k' ∧ (∀ i, M.mem i k → Rd_entry_d i i g) ∧ Rd_entry_d H H g := by
  obtainₛ T,hT := ⟪{H,lam}⟫
  obtainₛ p,hp := ⟪{T,τ}⟫
  let code : Lr_formula := ⟨1,φ,closed⟩
  obtain ⟨α,V,rk,lim,pV,reflect⟩ := ZF.lr_finite_l J z [code] p
  have tr := v_transitive_l J rk
  have TV := tr p pV T ((hp T).mpr (.inl rfl))
  have HV := tr T TV H ((hT H).mpr (.inl rfl))
  have Lα := ZF.v_ordinal_height_l z rk rb.1 (tr T TV lam ((hT lam).mpr (.inr rfl)))
  obtain ⟨c,R,g,k,k',src,map,tk,kl,ek,kk',_,fixed⟩ := rb.2.2 t tl α V Lα rk
  obtain ⟨H',_,eH⟩ := map.1.1.2.2 H HV
  have transfer := graph_reflected_transfer z hw tr src map φ closed (reflect code (by simp))
    (stratumUnary H) (stratumUnary H') (fun _ => eH)
  exact ⟨α,V,c,R,g,k,k',ZF.v_ordinal_height_l z rk oτ (tr p pV τ ((hp τ).mpr (.inr rfl))),
    rk,lim,src,map,tk,kl,ek,kk',fixed,(unique H' (transfer.mp read)) ▸ eH⟩

/-- Reduced homogenization endpoint. A unique first-order definition and a
true long homogeneous carrier with short row-covers suffice. The rank map,
its critical point above the common color, and the selected piece are all
outputs. This is not the assertion that such covers exist. -/
theorem selected_seed_from_canonical_homogeneous_cover
    {ω lam b v H F : M.Domain} (hw : M.IsOmega ω) (rb : OrdinaryRankBerkeley J ω lam)
    (vl : M.mem v lam)
    (φ : Formula 1 1) (closed : φ.FreeClosed)
    (read : Formula.satisfies (stratumUnary H) φ)
    (unique : ∀ H', Formula.satisfies (stratumUnary H') φ → H' = H)
    (big : M.IsSetInjectionFromTo J F lam H)
    (members : ∀ x, M.mem x H → M.mem b x ∧ M.IsRegularCardinal J x)
    (Piece : M.Domain → M.Domain → M.Domain → Prop)
    (covers : ∀ γ μ, M.mem γ H → M.mem μ H → M.mem γ μ → ∃ C f P,
      Oc_club_d μ C ∧ M.IsPowerSetOf P μ ∧ M.IsSetFunctionFromTo J f v P ∧
      (∀ x, M.mem x C → M.IsCofinality J γ x →
        ∃ i X, M.mem i v ∧ M.PairMember J i X f ∧ M.mem x X) ∧
      ∀ i X, M.mem i v → M.PairMember J i X f → Piece γ μ X) :
    ∃ γ μ ν k U X, M.mem γ H ∧ M.mem μ H ∧ M.mem ν H ∧ M.mem b γ ∧ M.mem γ μ ∧ M.mem μ ν ∧
      M.mem v k ∧ M.mem k lam ∧ Maximal_d (ℳ := M) μ U ∧ (∀ C, Oc_club_d μ C → M.mem C U) ∧
      SeedWeakNormal z μ U ∧ OrdComplete z k U ∧ M.mem X U ∧ Piece γ μ X := by
  obtain ⟨α,V,c,R,g,k,k',_,rk,lim,src,map,vk,kl,ek,jump,fixed,eH⟩ :=
    rankBerkeley_fixes_canonical_mark z hw rb vl rb.1 φ closed read unique
  obtain ⟨γ,μ,ν,U,X,γH,μH,νH,bγ,_,γμ,_,μν,ul,clubs,wn,complete,XU,good⟩ :=
    orbit_seed_selects_actual_piece z Piece hw rk lim src map rb.1 kl ek jump fixed eH big members vk covers
  exact ⟨γ,μ,ν,k,U,X,γH,μH,νH,bγ,γμ,μν,vk,kl,ul,clubs,wn,complete,XU,good⟩

#print axioms rankBerkeley_fixes_canonical_mark
#print axioms selected_seed_from_canonical_homogeneous_cover

end Goldberg.Internal
