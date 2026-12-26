import Goldberg.QuotientBad

/-! From ordinary unmarked rank Berkeley to simultaneous Scott-type
closure. Minimize all four ordinal parameters of a counterexample.
A single Levy reflection of six particular ambient formulas then fixes
the marked parameters by uniqueness and supplies native restrictions. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

include z in
private theorem pack_parameters (w : M.Domain) (xs : List M.Domain) :
    ∃ p, ∀ H, M.TransitiveSet H → M.mem p H → ∀ x ∈ xs, M.mem x H := by
  induction xs with
  | nil => exact ⟨w,fun _ _ _ _ h => by cases h⟩
  | cons x xs ih =>
    obtain ⟨p,hp⟩ := ih
    obtainₛ t,ht := ⟪{x,p}⟫
    refine ⟨t,fun H tr tH y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl | h
    · exact tr t tH y ((ht y).mpr (.inl rfl))
    · exact hp H tr (tr t tH p ((ht p).mpr (.inr rfl))) y h

noncomputable abbrev leastQuotientBadFormula : Formula 1 5 :=
  leastQuotientBad_m (𝒞 := kpair_convention_l) (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)

private theorem least_closed : leastQuotientBadFormula.FreeClosed :=
  leastQuotientBad_m_freeClosed kpair_convention_l (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)
    rfl rfl rfl rfl rfl

/-- No least obstruction exists. The self-map is obtained from the
ordinary rank-Berkeley hypothesis at an arbitrarily high reflecting
rank. All formula-code satisfaction, including nonstandard codes, is
preserved when restricting to the actual lower rank. -/
theorem no_quotient_bad {ω : M.Domain} (hw : M.IsOmega ω) :
    ¬ ∃ l d a g, QuotientBad J ω l d a g := by
  intro failure
  obtain ⟨l,d,a,g,least⟩ := leastQuotientBad_exists z failure
  obtain ⟨rb,wd,reg,la,la',gl,P,F,Q,ρ,T,V,quot,type,hV,qV,tV,bad⟩ := least.1
  let ps : List M.Domain := [l,d,a,g,P,F,Q,ρ,T,V]
  obtain ⟨p,hp⟩ := pack_parameters z ω ps
  let qs : Lr_formula := ⟨4,satFormula,by decide⟩
  let qm : Lr_formula := ⟨3,smemFormula,by decide⟩
  let qr : Lr_formula := ⟨2,rankFormula,by decide⟩
  let qq : Lr_formula := ⟨5,exactQuotientFormula,exactQuotientFormula_closed⟩
  let qt : Lr_formula := ⟨3,scottTypeFormula,by decide⟩
  let qb : Lr_formula := ⟨5,leastQuotientBadFormula,least_closed⟩
  obtain ⟨β,H,hH,lim,pH,ref⟩ := ZF.lr_finite_l J z [qs,qm,qr,qq,qt,qb] p
  have tr := v_transitive_l J hH
  have loc := hp H tr pH
  have lH : M.mem l H := loc l (by simp [ps])
  have dH : M.mem d H := loc d (by simp [ps])
  have aH : M.mem a H := loc a (by simp [ps])
  have gH : M.mem g H := loc g (by simp [ps])
  have vH : M.mem V H := loc V (by simp [ps])
  have lβ := ZF.v_ordinal_height_l z hH rb.1 lH
  have mx : ∃ i, M.mem i l ∧ (ω = i ∨ M.mem ω i) ∧ (g = i ∨ M.mem g i) := by
    rcases rb.1.compare_eq_l z.1 rb.2.1 gl with eq | wg | gw
    · exact ⟨g,gl,.inl eq,.inl rfl⟩
    · exact ⟨g,gl,.inr wg,.inl rfl⟩
    · exact ⟨ω,rb.2.1,.inl rfl,.inr gw⟩
  obtain ⟨i,il,wi,gi⟩ := mx
  obtain ⟨c,R,e,k,k',src,map,ik,kl,crit,moved,ok,fixed⟩ := rb.2.2 i il β H lβ hH
  have wk := wi.elim (fun eq => eq.symm ▸ ik) (fun u => ok.transitive i ik ω u)
  have gk := gi.elim (fun eq => eq.symm ▸ ik) (fun u => ok.transitive i ik g u)
  have we := fixed ω wk
  have wfixed := fun n (hn : M.mem n ω) => fixed n (ok.transitive ω wk n hn)
  obtain ⟨l',_,le⟩ := map.1.1.2.2 l lH
  obtain ⟨d',_,de⟩ := map.1.1.2.2 d dH
  obtain ⟨a',_,ae⟩ := map.1.1.2.2 a aH
  obtain ⟨g',_,ge⟩ := map.1.1.2.2 g gH
  let env (ll dd aa gg : M.Domain) : Env M 5 :=
    ⟨Fin.cases ω (Fin.cases ll (Fin.cases dd (Fin.cases aa (fun _ => gg)))),fun _ => ω⟩
  have move := graph_reflected_transfer z hw tr src map leastQuotientBadFormula least_closed (ref qb (by simp))
    (env l d a g) (env l' d' a' g') (Fin.cases we (Fin.cases le (Fin.cases de (Fin.cases ae (fun _ => ge)))))
  rw [leastQuotientBad_sat_l J z.1,leastQuotientBad_sat_l J z.1] at move
  obtain ⟨el,ed,ea,eg⟩ := leastQuotientBad_unique z least (move.mp least)
  have df : Rd_entry_d d d e := ed.symm ▸ de
  have af : Rd_entry_d a a e := ea.symm ▸ ae
  obtain ⟨qf,qqf⟩ := exactQuotient_pointwise_fixed z hw wd reg hH lim src map we wfixed df quot
    (loc P (by simp [ps])) (loc F (by simp [ps])) (loc Q (by simp [ps])) (ref qq (by simp))
  obtain ⟨tf,full⟩ := scottType_fixed_of_full z hw hH lim src map qf (fun y hy => ⟨y,hy,qqf y hy⟩)
    (loc ρ (by simp [ps])) (loc T (by simp [ps])) type (ref qt (by simp))
  obtain ⟨W,_,Ve⟩ := map.1.1.2.2 V vH
  have klim := critical_limit z hw tr src map ok ⟨ω,wk⟩ crit moved fixed
  have wV := ZF.v_ordinal_mem_l J z hV (la.1.transitive l la' ω rb.2.1)
  obtain ⟨c₀,c₁,R₀,R₁,j,hW,src₀,src₁,jmap,read⟩ := restrict_rank_of_reflected_satisfaction z hw
    hH lim src map crit klim wk fixed hV ⟨ω,wV⟩ af Ve (ref qs (by simp)) (ref qm (by simp)) (ref qr (by simp))
  obtain rfl := ZF.v_unique_l J z hW hV
  obtain ⟨cc,rr⟩ := smem_unique_l J z.1 src₁ src₀
  subst c₁
  subst R₁
  have tv := v_transitive_l J hV
  have kV := ZF.v_ordinal_mem_l J z hV (la.1.transitive l la' k kl)
  apply bad
  refine ⟨c₀,R₀,j,k,k',src₀,jmap,gk,kl,(read k k').mpr ⟨kV,crit⟩,moved,ok,
    fun t ht => (read t t).mpr ⟨tv k kV t ht,fixed t ht⟩,(read Q Q).mpr ⟨qV,qf⟩,
    fun q hq => (read q q).mpr ⟨tv Q qV q hq,qqf q hq⟩,(read T T).mpr ⟨tV,tf⟩,?_⟩
  intro Y hY
  obtain ⟨Y',ye,yfull⟩ := full Y hY
  have yV := tv T tV Y hY
  refine ⟨Y',(read Y Y').mpr ⟨yV,ye⟩,fun y hy => ?_⟩
  obtain ⟨x,hx,xy⟩ := yfull y hy
  exact ⟨x,hx,(read x y).mpr ⟨tv Y yV x hx,xy⟩⟩

/-- At every limit rank containing the quotient and its Scott family
above λ, a *single* self-map serves all members of the family. -/
theorem quotientScott_at_of_ordinary {ω l d a g P F Q ρ T V : M.Domain}
    (hw : M.IsOmega ω) (rb : OrdinaryRankBerkeley J ω l)
    (wd : M.mem ω d) (reg : M.IsRegularCardinal J d)
    (quot : ExactQuotient J ω d P F Q) (typ : ScottType J Q ρ T)
    (la : M.IsLimitOrdinal a) (la' : M.mem l a) (gl : M.mem g l)
    (hV : V_d J a V) (qV : M.mem Q V) (tV : M.mem T V) :
    QuotientScottAt J ω l g V Q T := by
  apply Classical.byContradiction
  intro no
  exact no_quotient_bad z hw ⟨l,d,a,g,rb,wd,reg,la,la',gl,P,F,Q,ρ,T,V,quot,typ,hV,qV,tV,no⟩

/-- The actual quotient and each actual set of its exact Scott family
are eventually closed rank-Berkeley parameters. The cutoff is uniform
over the entire family, and the stronger preceding theorem gives joint
closure, not only separately-chosen witnesses. -/
theorem quotientScott_tailClosed {ω l d P F Q ρ T : M.Domain}
    (hw : M.IsOmega ω) (rb : OrdinaryRankBerkeley J ω l)
    (wd : M.mem ω d) (reg : M.IsRegularCardinal J d)
    (quot : ExactQuotient J ω d P F Q) (typ : ScottType J Q ρ T) :
    TailClosedRankBerkeley J ω l Q ∧
      ∀ Y, M.mem Y T → TailClosedRankBerkeley J ω l Y := by
  obtainₛ B,hB := ⟪{Q,T}⟫
  obtain ⟨ζ,U,hU,bU⟩ := ZF.v_cover_l J z B
  have zord := v_ordinal_l J hU
  have tu := v_transitive_l J hU
  have qU := tu B bU Q ((hB Q).mpr (.inl rfl))
  have tU := tu B bU T ((hB T).mpr (.inr rfl))
  have joint {γ α V : M.Domain} (gl : M.mem γ l) (za : M.mem ζ α) (la : M.mem l α)
      (al : M.IsLimitOrdinal α) (v : V_d J α V) : QuotientScottAt J ω l γ V Q T := by
    have sub := ZF.v_mono_l J z hU v (al.1.transitive ζ za)
    exact quotientScott_at_of_ordinary z hw rb wd reg quot typ al la gl v (sub Q qU) (sub T tU)
  constructor
  · refine ⟨ζ,zord,fun γ gl α V za la al v _ => ?_⟩
    obtain ⟨c,R,e,k,k',src,map,gk,kl,crit,moved,ok,fixed,qe,qfull,_⟩ := joint gl za la al v
    exact ⟨c,R,e,Q,k,k',src,map,qe,fun q hq => ⟨q,hq,qfull q hq⟩,gk,kl,crit,moved,ok,fixed⟩
  · intro Y hY
    refine ⟨ζ,zord,fun γ gl α V za la al v _ => ?_⟩
    obtain ⟨c,R,e,k,k',src,map,gk,kl,crit,moved,ok,fixed,_,_,_,allY⟩ := joint gl za la al v
    obtain ⟨Y',entry,full⟩ := allY Y hY
    exact ⟨c,R,e,Y',k,k',src,map,entry,full,gk,kl,crit,moved,ok,fixed⟩

end Goldberg.Internal