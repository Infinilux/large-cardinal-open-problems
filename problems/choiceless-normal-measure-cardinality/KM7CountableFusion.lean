import KM7CountableFamilySupplement
import Karagila7Kaplan.FusionProof
import Karagila7Kaplan.FusionTailOperations
import YesMetaZFC.SetTheory.InaccessibleHierarchy
import Karagila7Kaplan.FusionOrdinalDense
import Karagila7Kaplan.HeadFusionRead
import Karagila7Kaplan.FusionHistory
import KM7FreezeUnion

/-! Generalize the actual fusion proof to a label ordinal L below each inaccessible stage, without adding a fusion assumption. -/
set_option autoImplicit false

namespace Karagila7.Native
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open LargeCardinal Ideal InnerModel Model.Forcing.Internal
universe u
variable {M : Structure.{u}}

theorem kaplanCountableHeadPool_small (ZC : M.Models ZFC)
    {ω L κ X J B a ν : M.Domain}
    (hw : M.IsOmega ω) (wν : M.mem ω ν) (lν : M.mem L ν)
    (reg : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ν)
    (strong : M.IsStrongLimitCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ν)
    (ha : M.mem a ν)
    (ok : M.IsOrdinal κ) (ak : M.mem a κ) (coord : M.MemberSubset X κ)
    (pool : ∀ p, M.mem p B ↔ KapCondition_d
      (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) X L J p) :
    ∃ T μ, M.mem μ ν ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) T μ ∧
      ∀ p, M.mem p T ↔ M.mem p B ∧ KaplanHeadOnly_d a p := by
  let Z := ZFC.models_zf_l ZC
  let K := ZF.modelsKP Z
  let I := kp_pair_l K
  let oν := reg.isCardinal.1
  obtain ⟨s,hsν,as⟩ := reg.isLimitOrdinal.2.2 a ha
  obtain ⟨V,hV⟩ := ZF.v_exists_l I Z oν
  obtainₛ W,hW := ⟪s × L⟫ using I
  obtainₛ P,hP := ⟪𝒫(W)⟫
  obtainₛ T,hT := ⟪p ∈ B | KaplanHeadOnly_d(a, p)⟫
  have wV := ZF.v_product_mem_l I Z hV reg.isLimitOrdinal
    (ZF.v_ordinal_mem_l I Z hV hsν) (ZF.v_ordinal_mem_l I Z hV lν) hW
  have pV := v_power_mem_l I hV reg.isLimitOrdinal wV hP
  have sub : M.MemberSubset T P := by
    intro p hp
    obtain ⟨pB,head⟩ := (hT p).mp hp
    have cap := (pool p).mp pB
    apply (hP p).mpr
    intro x hx
    obtain ⟨b,i,pair⟩ := cap.1.1.1 x hx
    have e : Entry_d M b i p := ⟨x,pair,hx⟩
    have mems := cap.1.2 b i e
    have hbs : M.mem b s := by
      rcases ok.compare_eq_l Z.1 (coord b mems.1) ak with he | h | h
      · exact he.symm ▸ as
      · exact (oν.mem hsν).transitive a as b h
      · exact (head b i e h).elim
    exact (hW x).mpr ⟨b,hbs,i,mems.2,pair⟩
  obtain ⟨μ,hμ,small⟩ := ZFC.inaccessible_member_small_l ZC hw wν reg strong hV
    (v_subset_mem_l I hV pV sub)
  exact ⟨T,μ,hμ,small,hT⟩

end Karagila7.Native


/-! The one-stage head-densification operation of Kaplan's fusion lemma.
The tail gets stronger; not a single coordinate at or below the cutoff
changes. All head tests and tail graphs are actual ground-model sets. -/
set_option autoImplicit false

namespace Karagila7.Native
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open LargeCardinal Ideal InnerModel Model.Forcing.Internal
universe u
variable {M : Structure.{u}}

private set_predicate CfitsHead_d / cfitsHead_m (B a D h t) in M :=
  ⟪∃ r ∈ D, r ∈ B ∧ h ⊆ r ∧
    ∀ x y, a ∈ x → (Entry_d(x, y, r) ↔ Entry_d(x, y, t))⟫

private set_predicate CmeetsHead_d / cmeetsHead_m (B a D I j t) in M :=
  ⟪∀ h, rd_entry0_sat_l(h, j, I) → CfitsHead_d(B, a, D, h, t)⟫

theorem kaplanCountableHeadDensify (ZC : M.Models ZFC)
    {ω L κ X J B R z a ν p D : M.Domain}
    (hw : M.IsOmega ω) (hwκ : M.mem ω κ)
    (reg : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) κ)
    (localReg : ∀ γ, M.mem γ X → M.mem ω γ ∧
      M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) γ)
    (vStrong : M.IsStrongLimitCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ν)
    (vX : M.mem ν X) (av : M.mem a ν) (lν : M.mem L ν)
    (nearest : ∀ γ, M.mem γ X → M.mem a γ → γ = ν ∨ M.mem ν γ)
    (coord : M.MemberSubset X κ)
    (hJ : ∀ D, M.mem D J ↔ KaplanSmall_d κ X D)
    (pool : ∀ p, M.mem p B ↔ KapCondition_d
      (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) X L J p)
    (rel : ∀ p q, Entry_d M p q R ↔ M.mem p B ∧ M.mem q B ∧ M.MemberSubset q p)
    (hz : ¬ M.mem z B)
    (unionSmall : ∀ d d' w, M.mem d J → M.mem d' J →
      (∀ x, M.mem x w ↔ M.mem x d ∨ M.mem x d') → M.mem w J)
    (hp : M.mem p B)
    (dense : K7.Seed.DenseOpen (M := M) B R z D) :
    ∃ q, Below_d M B R z q p ∧
      (∀ x y, Entry_d M x y q → ¬ M.mem a x → Entry_d M x y p) ∧
      DenseAtCut B R z D a q := by
  classical
  let Z := ZFC.models_zf_l ZC
  let K := ZF.modelsKP Z
  let I := kp_pair_l K
  let ok := reg.isCardinal.1
  have vκ := coord ν vX
  have ak := ok.transitive ν vκ a av
  have vr := (localReg ν vX).2
  have below {u v : M.Domain} (uB : M.mem u B) (vB : M.mem v B) (sub : M.MemberSubset v u) :
      Below_d M B R z u v := ⟨uB,fun eq => hz (eq ▸ uB),(rel u v).mpr ⟨uB,vB,sub⟩⟩
  have sub_of_entry {u v : M.Domain} (vB : M.mem v B)
      (ent : ∀ x y, Entry_d M x y v → Entry_d M x y u) : M.MemberSubset v u := by
    intro w hw
    obtain ⟨x,y,hxy⟩ := ((pool v).mp vB).1.1.1 w hw
    obtain ⟨w',hxy',memw'⟩ := ent x y ⟨w,hxy,hw⟩
    exact (I.unique hxy' hxy) ▸ memw'
  obtain ⟨h₀,t₀,h₀B,t₀B,hread,tread⟩ := kaplanSplit Z (a := a) hJ pool hp
  obtain ⟨H,μ,μν,⟨E,Ei⟩,hH⟩ := kaplanCountableHeadPool_small ZC hw (localReg ν vX).1 lν vr vStrong
    av ok ak coord pool
  obtainₛ T,hT := ⟪t ∈ B | t₀ ⊆ t ∧ ∀ x y, Entry_d(x, y, t) → a ∈ x⟫
  have t₀T : M.mem t₀ T := (hT t₀).mpr ⟨t₀B,fun _ h => h,fun x y xy => ((tread x y).mp xy).2⟩
  have tailOf {t} (ht : M.mem t T) x y xy := ((hT t).mp ht).2.2 x y xy
  have tail_ext {h t : M.Domain} (hB : M.mem h B) (head : KaplanHeadOnly_d a h)
      (tT : M.mem t T) :
      ∃ q, M.mem q B ∧ M.MemberSubset h q ∧ M.MemberSubset t q ∧
      ∀ x y, Entry_d M x y q ↔ Entry_d M x y h ∨ Entry_d M x y t := by
    obtain ⟨q,qB,dom,entry⟩ := kaplanMerge_exists Z pool unionSmall hB ((hT t).mp tT).1
      (fun x y y' hy hy' => (head x y hy (tailOf tT x y' hy')).elim)
    exact ⟨q,qB,fun w hw => (dom w).mpr (Or.inl hw),fun w hw => (dom w).mpr (Or.inr hw),entry⟩
  have transferDense {h t} (hH₀ : M.mem h H) (tT : M.mem t T) :
      ∃ u, M.mem u T ∧ M.MemberSubset t u ∧ CfitsHead_d B a D h u := by
    obtain ⟨hB,honly⟩ := (hH h).mp hH₀
    obtain ⟨v,vB,hv,tv,_⟩ := tail_ext hB honly tT
    obtain ⟨r,rD,rv⟩ := dense.1 v vB (fun eq => hz (eq ▸ vB))
    have vr := ((rel r v).mp rv.2.2).2.2
    obtain ⟨_,u,_,uB,_,readU⟩ := kaplanSplit Z (a := a) hJ pool rv.1
    have tu : M.MemberSubset t u := sub_of_entry ((hT t).mp tT).1
      (fun x y xy => (readU x y).mpr ⟨let ⟨w,wc,wm⟩ := xy
        ⟨w,wc,vr w (tv w wm)⟩,tailOf tT x y xy⟩)
    exact ⟨u,(hT u).mpr ⟨uB,fun w hw => tu w (((hT t).mp tT).2.1 w hw),
      fun x y xy => ((readU x y).mp xy).2⟩,tu,
      r,rD,rv.1,fun w hw => vr w (hv w hw),fun x y ax =>
        ⟨fun e => (readU x y).mpr ⟨e,ax⟩,fun e => ((readU x y).mp e).1⟩⟩
  have transferOpen {h t u} (hu : M.mem u T) (tu : M.MemberSubset t u)
      (fits : CfitsHead_d B a D h t) : CfitsHead_d B a D h u := by
    obtain ⟨r,rD,rB,hr,readR⟩ := fits
    obtain ⟨s,_,sB,_,hs,_⟩ := kaplanSplit Z (a := a) hJ pool rB
    obtain ⟨v,vB,sv,uv,rd⟩ := tail_ext sB (fun x y xy => ((hs x y).mp xy).2) hu
    have rv : M.MemberSubset r v := sub_of_entry rB (fun x y xy => by
      by_cases ax : M.mem a x
      · obtain ⟨w,wc,wm⟩ := (readR x y ax).mp xy
        exact ⟨w,wc,uv w (tu w wm)⟩
      · exact (rd x y).mpr (Or.inl ((hs x y).mpr ⟨xy,ax⟩)))
    refine ⟨v,dense.2 r rD v (below vB rB rv),vB,fun w hw => rv w (hr w hw),fun x y ax => ?_⟩
    exact (rd x y).trans ⟨fun h => h.resolve_left (fun e => ((hs x y).mp e).2 ax),Or.inr⟩
  obtainₛ P,hP := ⟪𝒫(T)⟫
  let ρ : Env M 5 := ⟨fun i => [E,D,a,B,T].get i,fun _ => B⟩
  let φ : BinarySchema 5 := { code := closedₛ .forallE (.iff (.mem .newest (.bound 1)) (.conj
      (.mem .newest (.bound 7)) (cmeetsHead_m (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) .newest))) }
  have form j A : φ.denote ρ j A ↔ ∀ t, M.mem t A ↔ M.mem t T ∧ CmeetsHead_d B a D E j t := by
    simp only [φ,schema_eval,Formula.satisfies_forall_iff,Formula.satisfies_iff_iff,
      Formula.satisfies_mem_iff,Formula.satisfies_conj_iff,cmeetsHead_sat_l Z.1]
    rfl
  obtain ⟨F,hF,rows⟩ := ZFC.uniformize_formula_l I ZC φ ρ (X := μ) (Y := P) (fun j _ => by
    obtainₛ A,hA := ⟪t ∈ T | CmeetsHead_d(B,a,D,E,j,t)⟫
    exact ⟨A,(hP A).mpr (fun t ht => ((hA t).mp ht).1),(form j A).mpr hA⟩)
  have fnF := fn0_of_function_l K hF
  have cl l G (hμ : l = μ ∨ M.mem l μ) (fn : Fn0_d l T G)
      (chain : ∀ i j p q, Rd_entry_d i p G → Rd_entry_d j q G →
        M.mem i j → M.MemberSubset p q) :
      ∃ u, M.mem u T ∧ M.MemberSubset t₀ u ∧ ∀ i p, Rd_entry_d i p G → M.MemberSubset p u := by
    have lv : M.mem l ν := hμ.elim (fun eq => eq ▸ μν) (fun e => vr.isCardinal.1.transitive μ μν l e)
    have lκ := ok.transitive ν vκ l lv
    let ol := vr.isCardinal.1.mem lv
    have fB := fn0_of_function_l K ((fn0_function_l K fn).mono_target_l I
      (fun t ht => ((hT t).mp ht).1))
    have stage γ (hγ : M.mem γ X) :
        M.mem l γ ∨ ∀ j p x y, Rd_entry_d j p G → Entry_d M x y p → ¬ M.mem x γ := by
      by_cases ll : M.mem l γ
      · exact Or.inl ll
      · refine Or.inr (fun j p x y jp xy xγ => ll ?_)
        have ax := tailOf (fn.bound_l jp).2 x y xy
        have aγ := ((localReg γ hγ).2.isCardinal.1).transitive x xγ a ax
        exact (nearest γ hγ aγ).elim (fun eq => eq.symm ▸ lv)
          (fun vg => ((localReg γ hγ).2.isCardinal.1).transitive ν vg l lv)
    have compat (i j p q x y y' : M.Domain) (ip : Rd_entry_d i p G) (jq : Rd_entry_d j q G)
        (ep : Entry_d M x y p) (eq : Entry_d M x y' q) : y = y' := by
      rcases ol.compare_eq_l Z.1 (fn.bound_l ip).1 (fn.bound_l jq).1 with he | ij | ji
      · subst j
        have e := fn.2.2 i (fn.bound_l ip).1 p (fn.bound_l ip).2 q (fn.bound_l jq).2 ip jq
        exact ((pool q).mp (fB.bound_l jq).2).1.1.2 x y y' (e ▸ ep) eq
      · obtain ⟨w,wc,wp⟩ := ep
        exact ((pool q).mp (fB.bound_l jq).2).1.1.2 x y y' ⟨w,wc,chain i j p q ip jq ij w wp⟩ eq
      · obtain ⟨w,wc,wq⟩ := eq
        exact ((pool p).mp (fB.bound_l ip).2).1.1.2 x y y' ep ⟨w,wc,chain j i q p jq ip ji w wq⟩
    obtain ⟨v,vB,vu⟩ := kaplanTailUnion_exists ZC hw hwκ reg localReg hJ pool lκ stage fB compat
    obtain ⟨u,uB,um,ue⟩ := kaplanMerge_exists Z pool unionSmall t₀B vB (fun x y y' xy xy' => by
      obtain ⟨j,p,e,ep⟩ := (vu x y').mp xy'
      obtain ⟨w,wc,wm⟩ := xy
      exact ((pool p).mp (fB.bound_l e).2).1.1.2 x y y'
        ⟨w,wc,((hT p).mp (fn.bound_l e).2).2.1 w wm⟩ ep)
    exact ⟨u,(hT u).mpr ⟨uB,fun w hw => (um w).mpr (Or.inl hw),fun x y xy =>
      ((ue x y).mp xy).elim (fun e => ((tread x y).mp e).2)
        (fun e => let ⟨_,_,jp,ep⟩ := (vu x y).mp e; tailOf (fn.bound_l jp).2 x y ep)⟩,
      fun w hw => (um w).mpr (Or.inl hw),fun j p jp =>
        sub_of_entry (fB.bound_l jp).2 (fun x y xy => (ue x y).mpr (Or.inr ((vu x y).mpr ⟨j,p,jp,xy⟩)))⟩
  obtain ⟨t,tT,t₀t,meet⟩ := ordinal_dense_intersection ZC
    (vr.isCardinal.1.mem μν) t₀T fnF
      (fun j A jA t ht => by
        by_cases h : ∃ h, Rd_entry_d h j E
        · obtain ⟨h,eh⟩ := h
          obtain ⟨v,vT,tv,fits⟩ := transferDense (Ei.1.input_mem_of_pairMember eh) ht
          exact ⟨v,vT,tv,((form j A).mp (rows j A jA) v).mpr ⟨vT,fun h' eh' =>
            (Ei.2 h h' j eh eh') ▸ fits⟩⟩
        · exact ⟨t,ht,fun _ e => e,((form j A).mp (rows j A jA) t).mpr ⟨ht,fun h' eh' =>
            (h ⟨h',eh'⟩).elim⟩⟩)
      (fun j A jA t u tA uT tu => by
        have ht := ((form j A).mp (rows j A jA) t).mp tA
        exact ((form j A).mp (rows j A jA) u).mpr
          ⟨uT,fun h e => transferOpen uT tu (ht.2 h e)⟩)
      cl
  obtain ⟨q,qB,hq,tq,readQ⟩ := tail_ext h₀B (fun x y xy => ((hread x y).mp xy).2) tT
  have pq : M.MemberSubset p q := sub_of_entry hp (fun x y xy => by
    by_cases ax : M.mem a x
    · obtain ⟨w,wc,wm⟩ := (tread x y).mpr ⟨xy,ax⟩
      exact ⟨w,wc,tq w (t₀t w wm)⟩
    · obtain ⟨w,wc,wm⟩ := (hread x y).mpr ⟨xy,ax⟩
      exact ⟨w,wc,hq w wm⟩)
  have qt x y (ax : M.mem a x) : Entry_d M x y q ↔ Entry_d M x y t :=
    (readQ x y).trans ⟨fun h => h.elim (fun eh => (((hread x y).mp eh).2 ax).elim) id,Or.inr⟩
  refine ⟨q,below qB hp pq,fun x y xy ax => ((readQ x y).mp xy).elim
    (fun e => ((hread x y).mp e).1) (fun e => (ax (tailOf tT x y e)).elim),fun s cut => ?_⟩
  obtain ⟨h,_,hB,_,sh,_⟩ := kaplanSplit Z (a := a) hJ pool cut.1.1
  have h' := (hH h).mpr ⟨hB,fun x y e => ((sh x y).mp e).2⟩
  obtain ⟨j,hj,hjE⟩ := Ei.1.2.2 h h'
  obtain ⟨A,_,jA⟩ := fnF.2.1 j hj
  obtain ⟨r,rD,rB,hr,rt⟩ := (((form j A).mp (rows j A jA) t).mp (meet j A jA)).2 h hjE
  have sr := sub_of_entry cut.1.1 (u := r) (fun x y xy => by
    by_cases ax : M.mem a x
    · exact (rt x y ax).mpr ((qt x y ax).mp (cut.2 x y xy ax))
    · obtain ⟨w,wc,wm⟩ := (sh x y).mpr ⟨xy,ax⟩
      exact ⟨w,wc,hr w wm⟩)
  exact ⟨r,⟨below rB qB (fun w hw => sr w (((rel s q).mp cut.1.2.2).2.2 w hw)),
    fun x y xy ax => (qt x y ax).mpr ((rt x y ax).mp xy)⟩,
    below rB cut.1.1 sr,rD⟩

end Karagila7.Native


/-! The actual Kaplan history from one normal measure. The local closure
input of the history runner is now discharged by the nowhere-stationary
diagonal union argument in the same model. -/
set_option autoImplicit false

namespace Karagila7.Native
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open LargeCardinal Ideal InnerModel Model.Forcing.Internal
universe u
variable {M : Structure.{u}}

theorem kaplanCountableActualHistory (ZC : M.Models ZFC)
    {ω L κ U X J B R z p : M.Domain}
    (hw : M.IsOmega ω) (ok : M.IsOrdinal κ) (hwκ : M.mem ω κ)
    (m : Nm_measure_d κ U)
    (hX : ∀ γ, M.mem γ X ↔ M.mem γ κ ∧ M.mem ω γ ∧
      M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) γ ∧
      M.IsStrongLimitCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) γ)
    (belowLabel : ∀ γ, M.mem γ X → M.mem L γ)
    (hJ : ∀ D, M.mem D J ↔ KaplanSmall_d κ X D)
    (pool : ∀ p, M.mem p B ↔ KapCondition_d
      (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) X L J p)
    (rel : ∀ p q, Entry_d M p q R ↔ M.mem p B ∧ M.mem q B ∧ M.MemberSubset q p)
    (hz : ¬ M.mem z B)
    (unionSmall : ∀ d d' w, M.mem d J → M.mem d' J →
      (∀ x, M.mem x w ↔ M.mem x d ∨ M.mem x d') → M.mem w J)
    (pB : M.mem p B)
    (F : Nu_rep_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) κ) :
    ∃ G, Fn0_d κ B G ∧ ∀ i q, Rd_entry_d i q G → KaplanRunCandidate_d B R z F.graph p i G q := by
  let Z := ZFC.models_zf_l ZC
  let I := kp_pair_l (ZF.modelsKP Z)
  have meas : Measurable_d I κ :=
    ⟨ed_cardinal_l I Z ok m.ultra m.nonprincipal m.complete,ω,U,hw,hwκ,m.ultra,m.nonprincipal,m.complete⟩
  have reg := meas.regular_l I Z
  obtain ⟨X',_,hX',unbounded'⟩ := nm_inaccessible_reflect_l ZC hw hwκ reg (meas.strong_limit_l I ZC)
    m.ultra m.nonprincipal m.complete m.normal
  have eq : X' = X := Z.1.eq_of_same_members X' X (fun x => (hX' x).trans (hX x).symm)
  have unbounded : ∀ a, M.mem a κ → ∃ ν, M.mem ν X ∧ M.mem a ν := eq ▸ unbounded'
  have coords : M.MemberSubset X κ := fun x hx => ((hX x).mp hx).1
  have localReg x (hx : M.mem x X) : M.mem ω x ∧ M.IsRegularCardinal I x := ⟨((hX x).mp hx).2.1,((hX x).mp hx).2.2.1⟩
  have one i D t (iκ : M.mem i κ) (tB : M.mem t B) (dense : K7.Seed.DenseOpen (M := M) B R z D) :
      ∃ q, Below_d M B R z q t ∧ (∀ x y, Entry_d M x y q → ¬ M.mem i x → Entry_d M x y t) ∧
        DenseAtCut B R z D i q := by
    obtainₛ A,hA := ⟪γ ∈ X | i ∈ γ⟫
    obtain ⟨x,hx,ix⟩ := unbounded i iκ
    obtain ⟨ν,hν,least⟩ := ok.wellOrder.least A (fun γ hγ => coords γ ((hA γ).mp hγ).1)
      ⟨x,(hA x).mpr ⟨hx,ix⟩⟩
    obtain ⟨νX,iν⟩ := (hA ν).mp hν
    have near γ (γX : M.mem γ X) (iγ : M.mem i γ) : γ = ν ∨ M.mem ν γ :=
      (least γ ((hA γ).mpr ⟨γX,iγ⟩)).imp (fun he => (Z.1.eq_of_same_members ν γ he).symm) id
    exact kaplanCountableHeadDensify ZC hw hwκ reg localReg ((hX ν).mp νX).2.2.2 νX iν (belowLabel ν νX) near
      coords hJ pool rel hz unionSmall tB dense
  have closure : FrozenPrefixClosure κ B p :=
    fun δ G dκ fn base mono freeze =>
      kaplanFreezeUnion ZC hw hwκ reg localReg hJ pool (ok.mem dκ) pB fn base mono
        (fun i q x y e xy ix => (freeze i q x y e xy ix).imp id
          (fun ⟨j,ji,r,jr,er⟩ => ⟨j,r,ji,jr,er⟩))
  exact kaplanHistory_exists ZC ok pB (fun q qB => ((pool q).mp qB).1.1.1) rel one closure F

end Karagila7.Native

set_option autoImplicit false

namespace Karagila7.Native
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open LargeCardinal Ideal InnerModel Model.Forcing.Internal
universe u
variable {M : Structure.{u}}

theorem kaplanCountableHeadLaw_actual (ZC : M.Models ZFC)
    {ω L κ U X J : M.Domain} (hw : M.IsOmega ω) (ok : M.IsOrdinal κ)
    (hwκ : M.mem ω κ) (m : Nm_measure_d κ U)
    (hX : ∀ γ, M.mem γ X ↔ M.mem γ κ ∧ M.mem ω γ ∧
      M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) γ ∧
      M.IsStrongLimitCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) γ)
    (belowLabel : ∀ γ, M.mem γ X → M.mem L γ)
    (hJ : ∀ D, M.mem D J ↔ KaplanSmall_d κ X D) :
    KM7.KaplanHeadLaw ZC X J L κ := by
  let Z := ZFC.models_zf_l ZC
  let I := kp_pair_l (ZF.modelsKP Z)
  have meas : Measurable_d I κ :=
    ⟨ed_cardinal_l I Z ok m.ultra m.nonprincipal m.complete,ω,U,hw,hwκ,m.ultra,m.nonprincipal,m.complete⟩
  have reg := meas.regular_l I Z
  have localReg γ (γX : M.mem γ X) : M.mem ω γ ∧ M.IsRegularCardinal I γ :=
    ⟨((hX γ).mp γX).2.1,((hX γ).mp γX).2.2.1⟩
  obtain ⟨X',J',e,hX',hJ',_,_,_,un,_⟩ := kaplanActualGround_exists ZC hw ok hwκ m
  have ex : X' = X := Z.1.eq_of_same_members X' X (fun a => (hX' a).trans (hX a).symm)
  subst X'
  have ej : J' = J := Z.1.eq_of_same_members J' J (fun a => (hJ' a).trans (hJ a).symm)
  subst J'
  intro B R z pool rel hz _ F p hp _
  obtain ⟨G,fn,stage⟩ := kaplanCountableActualHistory ZC hw ok hwκ m hX belowLabel hJ pool rel hz un hp F
  exact kaplanFreezeFinish ZC (F := F) hw hwκ reg localReg hJ pool rel hz un hp fn
    (fun i q e => (stage i q e).1)
    (fun i j q r e f ij => (stage j r f).2.1 i ij q e)
    (fun i q x y e xy ix => ((stage i q e).2.2.1 x y xy ix).imp id
      (fun ⟨j,ji,r,jr,er⟩ => ⟨j,r,ji,jr,er⟩))
    (fun a q e => (stage a q e).2.2.2)

end Karagila7.Native



set_option autoImplicit false
namespace KM7
open YesMetaZFC YesMetaZFC.SetTheory
open Definitional.Project InnerModel LargeCardinal Model.Forcing.Internal Karagila7.Native
universe u
variable {M : Structure.{u}}

theorem countableFusionLawOfHead (C : M.Models ZFC) {X J ω L κ U : M.Domain}
    (hw : M.IsOmega ω) (ord : M.IsOrdinal κ) (ωκ : M.mem ω κ) (μ : Nm_measure_d κ U)
    (hX : let I := kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))
      ∀ α, M.mem α X ↔ M.mem α κ ∧ M.mem ω α ∧
        M.IsRegularCardinal I α ∧ M.IsStrongLimitCardinal I α)
    (lκ : M.mem L κ)
    (hJ : ∀ A, M.mem A J ↔ KaplanSmall_d κ X A)
    (head : KaplanHeadLaw C X J L κ) : KaplanFusionLaw C X J L κ U := by
  let Z := ZFC.models_zf_l C
  let I := kp_pair_l (ZF.modelsKP Z)
  obtain ⟨X',J',_,rX,rJ,large,_,_,un,_⟩ := kaplanActualGround_exists C hw ord ωκ μ
  have ex := C.1.eq_of_same_members X' X (fun a => (rX a).trans (hX a).symm)
  subst X'
  have ej := C.1.eq_of_same_members J' J (fun a => (rJ a).trans (hJ a).symm)
  subst J'
  have meas : Measurable_d I κ :=
    ⟨ed_cardinal_l I Z ord μ.ultra μ.nonprincipal μ.complete,
      ω,U,hw,ωκ,μ.ultra,μ.nonprincipal,μ.complete⟩
  have lim := (meas.regular_l I Z).isLimitOrdinal
  have single := kaplanSmall_singletons Z lim
    (fun γ hγ => ((hX γ).mp hγ).2.2.1.isLimitOrdinal) hJ
  intro B R z pool rel hz O i hi
  exact K7.Seed.fusionOfHead C μ lim large lκ hJ pool rel hz single un hi
    (kaplanHeadFusion_of_head_density C pool rel hz lim μ large single un hi
      (head B R z pool rel hz O))


end KM7

namespace Karagila7.Native
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open LargeCardinal Ideal InnerModel Model.Forcing.Internal
universe u
variable {M : Structure.{u}}

theorem hartogsOmega_below_inaccessible (ZC : M.Models ZFC) {ω L ν : M.Domain}
    (hw : M.IsOmega ω)
    (hartogs : M.IsHartogsNumber (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) L ω)
    (wν : M.mem ω ν)
    (reg : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ν)
    (strong : M.IsStrongLimitCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ν) : M.mem L ν := by
  let Z := ZFC.models_zf_l ZC
  let I := kp_pair_l (ZF.modelsKP Z)
  obtain ⟨V,hV⟩ := ZF.v_exists_l I Z reg.isCardinal.1
  obtainₛ P,hP := ⟪𝒫(ω)⟫
  have pV := v_power_mem_l I hV reg.isLimitOrdinal (ZF.v_ordinal_mem_l I Z hV wν) hP
  obtain ⟨μ,μν,small⟩ := ZFC.inaccessible_member_small_l ZC hw wν reg strong hV pV
  have noncountable : ¬ M.CardinalLessOrEqual I P ω := by
    intro h
    have cant := ZF.cardinalLess_powerSet Z I hP
    exact cant.2 (ZF.equinumerous_of_cardinalLessOrEqual Z I cant.1 h)
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) hartogs.1 reg.isCardinal.1 with same | lt | gt
  · have μL := same.symm ▸ μν
    obtain ⟨f,ff⟩ := small
    obtain ⟨g,gg⟩ := (hartogs.2 μ (reg.isCardinal.1.mem μν)).mp μL
    exact (noncountable (ZF.exists_compositionInjection Z I ff gg)).elim
  · exact lt
  · have μL := hartogs.1.transitive ν gt μ μν
    obtain ⟨f,ff⟩ := small
    obtain ⟨g,gg⟩ := (hartogs.2 μ (reg.isCardinal.1.mem μν)).mp μL
    exact (noncountable (ZF.exists_compositionInjection Z I ff gg)).elim

#print axioms hartogsOmega_below_inaccessible
#print axioms kaplanCountableHeadPool_small
#print axioms kaplanCountableHeadLaw_actual
end Karagila7.Native

namespace KM7
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project InnerModel LargeCardinal Model.Forcing.Internal
open Karagila7.Native KY.Guarded
universe u
variable {M : Structure.{u}}

/-- Actual measurable-cardinal relative-consistency preparation for the DC
measure family: the larger label ordinal is the internal Hartogs of ω. -/
theorem dcFamily_from_normal_measure (ZC : M.Models ZFC)
    (enumerate : Nat → M.Domain) (surj : Function.Surjective enumerate)
    {ω κ U : M.Domain} (hw : M.IsOmega ω) (ok : M.IsOrdinal κ) (hwκ : M.mem ω κ)
    (μ : Nm_measure_d κ U) :
    ∃ (N : Structure.{u}) (NZ : N.Models ZFDC) (κ w A : N.Domain), N.IsOmega w ∧
      Measurable_d (kp_pair_l (ZF.modelsKP (ZFDC.models_zf_l NZ))) κ ∧
      K7.Countable.Amorphous (ZFDC.models_zf_l NZ) w A ∧
      (∀ μ, N.mem μ A → Nm_measure_d κ μ) ∧
      ∃ V, K7.Countable.IsAverage (ZFDC.models_zf_l NZ) w A κ V ∧ Nm_measure_d κ V := by
  let Z := ZFC.models_zf_l ZC
  let I := kp_pair_l (ZF.modelsKP Z)
  have meas : Measurable_d I κ := ⟨ed_cardinal_l I Z ok μ.ultra μ.nonprincipal μ.complete,
    ω,U,hw,hwκ,μ.ultra,μ.nonprincipal,μ.complete⟩
  have reg := meas.regular_l I Z
  obtain ⟨L,hL⟩ := ZF.exists_hartogsNumber Z I ω
  have lκ := hartogsOmega_below_inaccessible ZC hw hL hwκ reg (meas.strong_limit_l I ZC)
  obtain ⟨X,J,e,hX,hJ,large,he,eJ,unionSmall,properSmall,shrink⟩ :=
    kaplanActualGround_exists ZC hw ok hwκ μ
  have localReg γ (hγ : M.mem γ X) : M.mem ω γ ∧ M.IsRegularCardinal I γ := ⟨((hX γ).mp hγ).2.1,((hX γ).mp hγ).2.2.1⟩
  have lb γ (hγ : M.mem γ X) := hartogsOmega_below_inaccessible ZC hw hL
    ((hX γ).mp hγ).2.1 ((hX γ).mp hγ).2.2.1 ((hX γ).mp hγ).2.2.2
  have head := kaplanCountableHeadLaw_actual ZC hw ok hwκ μ hX lb hJ
  have fusion := countableFusionLawOfHead ZC hw ok hwκ μ hX lκ hJ head
  exact countableAmorphousFamily_from_prepared ZC enumerate surj hw ok hwκ reg localReg hJ
    (hL.not_cardinalLessOrEqual (ZF.modelsKP Z)) (fun x hx => ((hX x).mp hx).1)
    ⟨κ,μ.ultra.1.2.1⟩ eJ he unionSmall properSmall shrink (splitLawOfFusion ZC μ ok large fusion)

theorem model_countableAmorphousFamily (con : Consistent KY.Source) :
    ∃ (N : Structure.{0}) (NZ : N.Models ZFDC) (κ w A : N.Domain), N.IsOmega w ∧
      Measurable_d (kp_pair_l (ZF.modelsKP (ZFDC.models_zf_l NZ))) κ ∧
      K7.Countable.Amorphous (ZFDC.models_zf_l NZ) w A ∧
      (∀ μ, N.mem μ A → Nm_measure_d κ μ) ∧
      ∃ V, K7.Countable.IsAverage (ZFDC.models_zf_l NZ) w A κ V ∧ Nm_measure_d κ V := by
  obtain ⟨N,C,κ,meas,enum,surj⟩ := KY.countableSource con
  obtain ⟨U,ul,np,cc,norm⟩ := measurable_normal_l _ (ZFC.models_zfdc_l C) meas
  have μ : Nm_measure_d κ U := ⟨ul,np,cc,norm⟩
  obtain ⟨card,ω,_,hw,ωκ,_⟩ := meas
  exact dcFamily_from_normal_measure C enum surj hw card.1 ωκ μ

#print axioms dcFamily_from_normal_measure
#print axioms model_countableAmorphousFamily
end KM7
