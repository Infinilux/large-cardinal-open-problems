import Goldberg.ClosedParameterAnswer
import Goldberg.CommonScottTheta
import Goldberg.BerkeleyQuotient
import YesMetaZFC.SetTheory.Card.BoundedComparison

/-! A cofinal sequence of length γ below an almost-supercompact bound
gives an onto map from one actual earlier rank times α to μ. -/
set_option autoImplicit false
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

private set_predicate AscEvalValue / ascEvalValue_m (p g α μ y) in M :=
  ⟪∃ a x t, KPair_d(p,a,x) ∧ rd_entry0_sat_l(a,t,g) ∧
    (∃ v ∈ μ, fn0_sat_l(α,v,t)) ∧ rd_entry0_sat_l(x,y,t) ∧ y ∈ μ⟫

/-- If each target ordinal has a witnessed evaluation by the image of
some source function, the entire evaluation/default map is an actual
set of the model. No family of representative functions is chosen. -/
private theorem evaluation_onto
    {V α μ P g H : M.Domain} (fn : Fn0_d V H g) (am : M.mem α μ)
    (prod : M.IsCartesianProduct J P V α)
    (cover : ∀ y, M.mem y μ → ∃ a x t v, M.mem a V ∧ M.mem x α ∧
      Rd_entry_d a t g ∧ M.mem v μ ∧ Fn0_d α v t ∧ Rd_entry_d x y t) :
    ModelOnto z P μ := by
  have unique (p y y' : M.Domain) (hy : AscEvalValue (M := M) p g α μ y)
      (hy' : AscEvalValue (M := M) p g α μ y') : y = y' := by
    obtain ⟨a,x,t,ax,at₀,⟨v,_,ft⟩,xy,_⟩ := hy
    obtain ⟨a',x',t',ax',at₀',_,xy',_⟩ := hy'
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M ax ax'
    have eq := (fn0_function_l (ZF.modelsKP z) fn).1.2 a t t' at₀ at₀'
    subst t'
    exact (fn0_function_l (ZF.modelsKP z) ft).1.2 x y y' xy xy'
  obtainₛ f,ff,read := ⟪p ∈ P ↦ y ∈ μ |
    AscEvalValue(p,g,α,μ,y) ∨ (y = α ∧ ¬ ∃ u, AscEvalValue(p,g,α,μ,u))⟫ using J
  · intro p _
    by_cases e : ∃ u, AscEvalValue (M := M) p g α μ u
    · obtain ⟨u,h⟩ := e
      exact ⟨u,.inl h⟩
    · exact ⟨α,.inr ⟨rfl,e⟩⟩
  · intro p _ y y' hy hy'
    rcases hy with h | ⟨rfl,h⟩ <;> rcases hy' with h' | ⟨rfl,h'⟩
    · exact unique p y y' h h'
    · exact (h' ⟨y,h⟩).elim
    · exact (h ⟨y',h'⟩).elim
    · rfl
  · intro p y _ h
    rcases h with h | ⟨rfl,_⟩
    · exact h.choose_spec.choose_spec.choose_spec.2.2.2.2
    · exact am
  · refine ⟨f,ff,?_⟩
    intro y hy
    obtain ⟨a,x,t,v,av,xa,at₀,vm,ft,xy⟩ := cover y hy
    obtain ⟨p,hp⟩ := (kp_pair_l (ZF.modelsKP z)).total a x
    have pp := (prod p).mpr ⟨a,av,x,xa,hp⟩
    exact ⟨p,pp,(read p y).mpr ⟨pp,.inl ⟨a,x,t,hp,at₀,⟨v,vm,ft⟩,xy,hy⟩⟩⟩

/-- Pull back the existence of an on-to graph and then move that very
graph forward. The target witness is bounded in its limit rank. -/
theorem onto_in_image
    {ω β α V H c d R T g a a' v v' : M.Domain}
    (hw : M.IsOmega ω) (hv : V_d J β V) (hh : V_d J α H) (lim : M.IsLimitOrdinal α)
    (src : Smem_d J c V R) (dst : Smem_d J d H T) (map : Smap_d J ω c d V H g)
    (ae : Rd_entry_d a a' g) (ve : Rd_entry_d v v' g)
    (surj : ModelOnto z a' v') :
    ∃ u t, M.mem u V ∧ Rd_entry_d u t g ∧ Fn0_d a' v' t ∧ Onto0 (M := M) a' v' t := by
  have tv := v_transitive_l J hv
  have th := v_transitive_l J hh
  obtain ⟨f,ff,fo⟩ := surj
  obtain ⟨Z,zH,aZ,vZ⟩ := v_joint_bound_l J hh (map.1.1.output_mem_of_pairMember ae)
    (map.1.1.output_mem_of_pairMember ve)
  have fH := v_relation_mem_l J hh lim zH (F := f) (fun p hp => by
    obtain ⟨x,y,pair⟩ := ff.1.1 p hp
    have xy : M.PairMember J x y f := ⟨p,pair,hp⟩
    exact ⟨x,aZ x (ff.input_mem_of_pairMember xy),y,vZ y (ff.output_mem_of_pairMember xy),pair⟩)
  let φ : Formula 1 3 := .conj (fn0_m (.bound 1) (.bound 2) (.bound 0))
    (onto0_m (.bound 1) (.bound 2) (.bound 0))
  let env (p q : M.Domain) : Env M 2 := ⟨Fin.cases p (fun _ => q),fun _ => p⟩
  have sat p q f : Formula.satisfies ((env p q).push f) φ ↔ Fn0_d p q f ∧ Onto0 (M := M) p q f := by
    rw [show φ = .conj (fn0_m (.bound 1) (.bound 2) (.bound 0))
      (onto0_m (.bound 1) (.bound 2) (.bound 0)) from rfl,
      Formula.satisfies_conj_iff,fn0_sat_l z.1,onto0_sat z.1]
    exact Iff.rfl
  have ex := map.exists_delta_l z hw tv th src dst φ (by decide)
    (.conj (fn0_delta_l ..) (onto0_bdd ..)) (env a v) (env a' v') (Fin.cases ae (fun _ => ve))
  obtain ⟨u,uv,hu⟩ := ex.mpr ⟨f,fH,(sat a' v' f).mpr ⟨fn0_of_function_l (ZF.modelsKP z) ff,fo⟩⟩
  obtain ⟨t,_,ut⟩ := map.1.1.2.2 u uv
  have bounded : GraphDelta0 g := graphDelta0_of_smap z hw tv th src dst map
  have move := bounded φ (.conj (fn0_delta_l ..) (onto0_bdd ..)) (by decide)
    ((env a v).push u) ((env a' v').push t) (Fin.cases ut (Fin.cases ae (fun _ => ve)))
  exact ⟨u,t,uv,ut,(sat a' v' t).mp (move.mp hu)⟩

/-- A short cofinal sequence into a successor-like ordinal, each of
whose nonzero initial segments is an onto image of α, forces a single
low rank times α to surject onto μ. -/
theorem asc_product_onto_of_short_cofinality
    {ω η γ α μ f : M.Domain} (hw : M.IsOmega ω) (oe : M.IsOrdinal η)
    (asc : AlmostSupercompactLimit z ω η) (ge : M.mem γ η)
    (og : M.IsOrdinal γ) (am : M.mem α μ)
    (co : M.IsCofinalOrdinalSequence J f γ μ)
    (onto : ∀ v, M.mem v μ → (∃ y, M.mem y v) → ModelOnto z α v) :
    ∃ β V P, M.mem β η ∧ V_d J β V ∧ M.IsCartesianProduct J P V α ∧ ModelOnto z P μ := by
  have om := co.isLimitOrdinal.1
  obtain ⟨p₀,hp₀⟩ := (kp_pair_l (ZF.modelsKP z)).total α μ
  obtain ⟨p,hp⟩ := (kp_pair_l (ZF.modelsKP z)).total p₀ f
  obtain ⟨h,H,rH,lH,pH,ηH,_,_⟩ := limit_rank_for_parameters z (A := p) (ρ := η) (lam := η) (ζ := η)
  have eh := ZF.v_ordinal_height_l z rH oe ηH
  obtain ⟨β,V,c,d,R,T,g,p',be,rV,lV,src,dst,map,fixγ,pp⟩ := asc γ h H p ge eh rH lH pH
  have tv := v_transitive_l J rV
  have th := v_transitive_l J rH
  obtain ⟨u,v,_,_,_,up₀,vf⟩ := map.kpair_preimage_l z hw tv th src dst pp hp
  obtain ⟨a,m,_,_,_,ea,em⟩ := map.kpair_preimage_l z hw tv th src dst up₀ hp₀
  have ff := co.isSetFunctionFromTo
  have ff' : Fn0_d γ μ f := fn0_of_function_l (ZF.modelsKP z) ff
  have fa := (map.function_l z hw tv th src dst fixγ em vf).mpr ff'
  have γV := map.1.1.input_mem_of_pairMember fixγ
  have γH := map.1.1.output_mem_of_pairMember fixγ
  obtainₛ P,prod := ⟪V × α⟫ using J
  refine ⟨β,V,P,be,rV,prod,evaluation_onto z (fn0_of_function_l (ZF.modelsKP z) map.1.1) am prod ?_⟩
  intro y hy
  obtain ⟨D,rD,uD⟩ := co.isLimit.2.2
  obtain ⟨w,wD,yw⟩ := (uD y).mp hy
  obtain ⟨i,iw⟩ := (rD w).mp wD
  have ig := ff.input_mem_of_pairMember iw
  obtain ⟨i',_,ie⟩ := map.1.1.2.2 i (tv γ γV i ig)
  have i'g := (map.member_l J z hw src dst ie fixγ).mp ig
  have ile := map.ordinal_le_l z hw tv th src dst ie (og.mem ig)
  obtain ⟨b,bm,ib⟩ := fa.2.1 i ig
  obtain ⟨b',_,bb⟩ := map.1.1.2.2 b (tv m (map.1.1.input_mem_of_pairMember em) b bm)
  have i'b' := (map.entry_l z hw tv th src dst ie bb vf).mp ib
  have b'μ := ff.output_mem_of_pairMember i'b'
  have yb' : M.mem y b' := by
    rcases og.compare_eq_l z.1 ig i'g with eq | lt | gt
    · exact ff.1.2 i w b' iw (eq.symm ▸ i'b') ▸ yw
    · exact (om.mem b'μ).transitive w (co.isIncreasing.2 i ig i' i'g lt w b' iw i'b') y yw
    · exact (KP.mem_irrefl_d (ZF.modelsKP z) i' (ile i' gt)).elim
  have surj := onto b' b'μ ⟨y,yb'⟩
  obtain ⟨s,t,sv,st,ft,ot⟩ := onto_in_image z hw rV rH lH src dst map ea bb surj
  obtain ⟨x,xa,xy⟩ := ot y yb'
  exact ⟨s,x,t,b',sv,xa,st,b'μ,ft,xy⟩

/-- Even the single parameter ω is tail-closed under ordinary rank
Berkeley: simply take the critical point above both ω and γ. -/
theorem omega_tailClosed_of_ordinary {ω lam : M.Domain}
    (hw : M.IsOmega ω) (rb : OrdinaryRankBerkeley J ω lam) :
    TailClosedRankBerkeley J ω lam ω := by
  have ol := rb.1
  have wl := rb.2.1
  refine ⟨ω,hw.isOrdinal (ZF.modelsKP z),fun γ gl α V _ la _ v _ => ?_⟩
  have mx : ∃ i, M.mem i lam ∧ (ω = i ∨ M.mem ω i) ∧ (γ = i ∨ M.mem γ i) := by
    rcases ol.compare_eq_l z.1 wl gl with eq | wg | gw
    · exact ⟨γ,gl,.inl eq,.inl rfl⟩
    · exact ⟨γ,gl,.inr wg,.inl rfl⟩
    · exact ⟨ω,wl,.inl rfl,.inr gw⟩
  obtain ⟨i,il,wi,gi⟩ := mx
  obtain ⟨c,R,e,k,k',src,map,ik,kl,crit,moved,ok,fixed⟩ := rb.2.2 i il α V la v
  have wk := wi.elim (fun eq => eq.symm ▸ ik) (fun u => ok.transitive i ik ω u)
  have gk := gi.elim (fun eq => eq.symm ▸ ik) (fun u => ok.transitive i ik γ u)
  exact ⟨c,R,e,ω,k,k',src,map,fixed ω wk,
    fun n hn => ⟨n,hn,fixed n (ok.transitive ω wk n hn)⟩,gk,kl,crit,moved,ok,fixed⟩

/-- Almost-supercompact bounds are unbounded, using only the already
proved common Scott threshold and an actual tail-closed parameter ω.
No regular cardinals above a specified bound are assumed. -/
theorem asc_unbounded_of_ordinary {ω lam b : M.Domain} (hw : M.IsOmega ω)
    (rb : OrdinaryRankBerkeley J ω lam) (ob : M.IsOrdinal b) :
    ∃ η, M.mem b η ∧ M.IsOrdinal η ∧ AlmostSupercompactLimit z ω η := by
  obtainₛ P,p := ⟪{ω,ω}⟫
  obtain ⟨b',ob',bb',up⟩ := ordinal_member_bound z ob P
  have wb' := up ω ((p ω).mpr (.inl rfl)) (hw.isOrdinal (ZF.modelsKP z))
  obtain ⟨η,be,common⟩ := common_scott_theta_unbounded z hw rb.1 rb.2.1 ob'
  refine ⟨η,common.1.transitive b' be b bb',common.1,?_⟩
  intro γ α V A ge ea rV lim aV
  have ωα := lim.1.transitive η ea ω (common.1.transitive b' be ω wb')
  have ωV := ZF.v_ordinal_mem_l J z rV ωα
  exact (common.2 ω (omega_tailClosed_of_ordinary z hw rb) γ ge α V ea lim rV ωV).2 A aV

end Goldberg.Internal
