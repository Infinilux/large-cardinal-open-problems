import Goldberg.FailureRecursion

/-! The failure-recursion contradiction from a tail closed rank-Berkeley
parameter. Least bad parameters are fixed by actual reflected formulas;
the recursion value at the critical point catches a literal bad height. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

noncomputable abbrev leastBadFormula : Formula 1 4 :=
  leastFailureFrom_m (𝒞 := kpair_convention_l) (.bound 0) (.bound 1) (.bound 2) (.bound 3)
noncomputable abbrev failureRecFormula : Formula 1 6 :=
  failureRecursion_m (𝒞 := kpair_convention_l) (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)

/-- Lexicographically least bad γ and lower cutoff b, obtained by two
bounded ordinal Separations rather than a class choice. -/
theorem leastFailure_exists {ω T : M.Domain}
    (h : ∃ γ b, FailureFrom J ω T γ b) :
    ∃ γ b, LeastFailureFrom J ω T γ b := by
  obtain ⟨γ₀,b₀,f₀⟩ := h
  obtainₛ a,ha := ⟪succₛ(γ₀)⟫
  have oa := KP.successor_isOrdinal (ZF.modelsKP z) f₀.1 ha
  obtainₛ S,hS := ⟪γ ∈ a | ∃ b, FailureFrom(ω,T,γ,b)⟫ using J
  obtain ⟨γ,hγ,gmin⟩ := oa.least_eq_l z.1 (fun x hx => ((hS x).mp hx).1)
    ⟨γ₀,(hS γ₀).mpr ⟨ha.predecessor_mem,b₀,f₀⟩⟩
  obtain ⟨γa,b₁,f₁⟩ := (hS γ).mp hγ
  obtainₛ d,hd := ⟪succₛ(b₁)⟫
  have od := KP.successor_isOrdinal (ZF.modelsKP z) f₁.2.1 hd
  obtainₛ D,hD := ⟪b ∈ d | FailureFrom(ω,T,γ,b)⟫ using J
  obtain ⟨b,hb,bmin⟩ := od.least_eq_l z.1 (fun x hx => ((hD x).mp hx).1)
    ⟨b₁,(hD b₁).mpr ⟨hd.predecessor_mem,f₁⟩⟩
  have ba := ((hD b).mp hb).1
  refine ⟨γ,b,((hD b).mp hb).2,?_ ,?_⟩
  · intro x hx ⟨t,ft⟩
    rcases gmin x ((hS x).mpr ⟨oa.transitive γ γa x hx,t,ft⟩) with eq | lt
    · exact KP.mem_irrefl_d (ZF.modelsKP z) γ (eq.symm ▸ hx)
    · exact KP.mem_irrefl_d (ZF.modelsKP z) γ ((oa.mem γa).transitive x hx γ lt)
  · intro x hx fx
    rcases bmin x ((hD x).mpr ⟨od.transitive b ba x hx,fx⟩) with eq | lt
    · exact KP.mem_irrefl_d (ZF.modelsKP z) b (eq.symm ▸ hx)
    · exact KP.mem_irrefl_d (ZF.modelsKP z) b ((od.mem ba).transitive x hx b lt)

theorem leastFailure_unique {ω T γ b γ' b' : M.Domain}
    (f : LeastFailureFrom J ω T γ b) (f' : LeastFailureFrom J ω T γ' b') :
    γ = γ' ∧ b = b' := by
  have eq : γ = γ' := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP z) f.1.1 f'.1.1 with eq | lt | gt
    · exact eq
    · exact (f'.2.1 γ lt ⟨b,f.1⟩).elim
    · exact (f.2.1 γ' gt ⟨b',f'.1⟩).elim
  subst γ'
  refine ⟨rfl,?_⟩
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP z) f.1.2.1 f'.1.2.1 with eq | lt | gt
  · exact eq
  · exact (f'.2.2 b lt f.1).elim
  · exact (f.2.2 b' gt f'.1).elim

/-- The 2.4/2.10 diagonal contradiction. Even though the closed
rank-Berkeley parameter A itself may be moved, its exact Scott family
is fixed and remains pointwise closed at each member. A single finite
reflection bundle contains the actual recursion values for every i<λ. -/
theorem no_failureFrom_of_tailClosed {ω lam A ρ T : M.Domain}
    (hw : M.IsOmega ω) (ol : M.IsOrdinal lam) (ωl : M.mem ω lam)
    (closed : TailClosedRankBerkeley J ω lam A) (type : ScottType J A ρ T) :
    ¬ ∃ γ b, FailureFrom J ω T γ b := by
  intro h
  obtain ⟨γ,b,least⟩ := leastFailure_exists z h
  have fail := least.1
  have vals : ∀ i, M.mem i lam → ∃ η, FailureRecursion J ω T γ b i η :=
    fun i hi => failureRecursion_exists z fail (ol.mem hi)
  obtainₛ (via [vals]) D,hD := ⟪∀ i ∈ lam, ∃ η ∈ D, FailureRecursion(ω,T,γ,b,i,η)⟫ using J
  obtain ⟨ζ,oζ,tail⟩ := closed
  obtainₛ U₁,hU₁ := ⟪{lam,ζ}⟫
  obtainₛ U₂,hU₂ := ⟪{ω, A}⟫
  obtainₛ U₃,hU₃ := ⟪{ρ,T}⟫
  obtainₛ U₄,hU₄ := ⟪{γ,b}⟫
  obtainₛ U₅,hU₅ := ⟪{U₁,U₂}⟫
  obtainₛ U₆,hU₆ := ⟪{U₃,U₄}⟫
  obtainₛ U₇,hU₇ := ⟪{U₅,U₆}⟫
  obtainₛ P,hP := ⟪{U₇,D}⟫
  let ps : Lr_formula := ⟨4,satFormula,by decide⟩
  let pm : Lr_formula := ⟨3,smemFormula,by decide⟩
  let pr : Lr_formula := ⟨2,rankFormula,by decide⟩
  let pd : Lr_formula := ⟨5,smallWitnessFormula,by decide⟩
  let pt : Lr_formula := ⟨3,scottTypeFormula,by decide⟩
  have badClosed : leastBadFormula.FreeClosed := leastFailureFrom_m_freeClosed kpair_convention_l (.bound 0) (.bound 1) (.bound 2) (.bound 3) rfl rfl rfl rfl
  let pb : Lr_formula := ⟨4,leastBadFormula,badClosed⟩
  have recClosed : failureRecFormula.FreeClosed := failureRecursion_m_freeClosed kpair_convention_l (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) rfl rfl rfl rfl rfl rfl
  let pf : Lr_formula := ⟨6,failureRecFormula,recClosed⟩
  obtain ⟨α,H,hH,hl,pH,ref⟩ := ZF.lr_finite_l J z [ps,pm,pr,pd,pt,pb,pf] P
  have tr := v_transitive_l J hH
  have dH := tr P pH D ((hP D).mpr (.inr rfl))
  have u7H := tr P pH U₇ ((hP U₇).mpr (.inl rfl))
  have u5H := tr U₇ u7H U₅ ((hU₇ U₅).mpr (.inl rfl))
  have u6H := tr U₇ u7H U₆ ((hU₇ U₆).mpr (.inr rfl))
  have u1H := tr U₅ u5H U₁ ((hU₅ U₁).mpr (.inl rfl))
  have u2H := tr U₅ u5H U₂ ((hU₅ U₂).mpr (.inr rfl))
  have u3H := tr U₆ u6H U₃ ((hU₆ U₃).mpr (.inl rfl))
  have u4H := tr U₆ u6H U₄ ((hU₆ U₄).mpr (.inr rfl))
  have lH := tr U₁ u1H lam ((hU₁ lam).mpr (.inl rfl))
  have zH := tr U₁ u1H ζ ((hU₁ ζ).mpr (.inr rfl))
  have aH := tr U₂ u2H A ((hU₂ A).mpr (.inr rfl))
  have ρH := tr U₃ u3H ρ ((hU₃ ρ).mpr (.inl rfl))
  have TH := tr U₃ u3H T ((hU₃ T).mpr (.inr rfl))
  have γH := tr U₄ u4H γ ((hU₄ γ).mpr (.inl rfl))
  have bH := tr U₄ u4H b ((hU₄ b).mpr (.inr rfl))
  obtain ⟨c,R,e,A',k,k',src,map,a,full,ωk,klam,crit,moved,ok,fixed⟩ := tail ω ωl α H
    (ZF.v_ordinal_height_l z hH oζ zH) (ZF.v_ordinal_height_l z hH ol lH) hl hH aH
  have klim := critical_limit z hw tr src map ok ⟨ω,ωk⟩ crit moved fixed
  obtain ⟨Tfix,Tfull⟩ := scottType_fixed_of_full z hw hH hl src map a full ρH TH type (ref pt (by simp))
  obtain ⟨γ',_,gγ⟩ := map.1.1.2.2 γ γH
  obtain ⟨b',_,gb⟩ := map.1.1.2.2 b bH
  have badmove := graph_reflected_transfer z hw tr src map leastBadFormula badClosed (ref pb (by simp))
    (quadruple M ω T γ b) (quadruple M ω T γ' b')
    (Fin.cases (fixed ω ωk) (Fin.cases Tfix (Fin.cases gγ (Fin.cases gb (fun i => Fin.elim0 i)))))
  rw [leastFailureFrom_sat_l J z.1,leastFailureFrom_sat_l J z.1] at badmove
  obtain ⟨eg,eb⟩ := leastFailure_unique z least (badmove.mp least)
  have γfix : Rd_entry_d γ γ e := eg.symm ▸ gγ
  have bfix : Rd_entry_d b b e := eb.symm ▸ gb
  obtain ⟨θ,hθD,hθ⟩ := hD k klam
  obtain ⟨θ',_,θedge⟩ := map.1.1.2.2 θ (tr D dH θ hθD)
  let env : Env M 6 := ⟨Fin.cases ω (Fin.cases T (Fin.cases γ (Fin.cases b (Fin.cases k (fun _ => θ))))),fun _ => ω⟩
  let env' : Env M 6 := ⟨Fin.cases ω (Fin.cases T (Fin.cases γ (Fin.cases b (Fin.cases k' (fun _ => θ'))))),fun _ => ω⟩
  have recmove := graph_reflected_transfer z hw tr src map failureRecFormula recClosed (ref pf (by simp)) env env'
    (Fin.cases (fixed ω ωk) (Fin.cases Tfix (Fin.cases γfix (Fin.cases bfix (Fin.cases crit (fun _ => θedge))))))
  rw [failureRecursion_sat_l J z.1,failureRecursion_sat_l J z.1] at recmove
  obtain ⟨ν,V,bad,rise⟩ := failureRecursion_catches_prior z fail moved hθ (recmove.mp hθ)
  have νH := tr θ' (map.1.1.output_mem_of_pairMember θedge) ν rise
  have να := ZF.v_ordinal_height_l z hH bad.2.1.1 νH
  have θV := ZF.v_ordinal_mem_l J z bad.2.2.1 bad.1
  exact bad.2.2.2.2.2.2 (joint_good_at_from_high z hw hH hl src map crit klim ωk fixed
    bad.2.2.1 bad.2.1 να θV bad.2.2.2.2.1 bad.2.2.2.2.2.1 bad.2.2.2.1
    θedge rise γfix Tfix Tfull (ref ps (by simp)) (ref pm (by simp)) (ref pr (by simp)) (ref pd (by simp)))

end Goldberg.Internal

