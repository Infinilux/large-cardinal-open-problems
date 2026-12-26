import Goldberg.ScottTypeFixed

/-! Actual transfinite failure recursion for the Goldberg 2.4/2.10
argument. The operator is total on arbitrary internal ordinal histories;
all bounds use ZF Collection and least ordinals. -/
set_option autoImplicit false
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate JointFailureAt / jointFailureAt_m[𝒞] (ω T γ θ ν V) in M using I :=
  ⟪θ ∈ ν ∧ Formula.satisfies_isLimitOrdinal_iff(ν) ∧ v_sat_l(ν,V) ∧
    ω ∈ V ∧ γ ∈ V ∧ T ∈ V ∧ ¬ JointExtendibilityAt(ω,T,γ,θ,ν,V)⟫

set_predicate FailureFrom / failureFrom_m[𝒞] (ω T γ b) in M using I :=
  ⟪Formula.satisfies_isOrdinal_iff(γ) ∧ Formula.satisfies_isOrdinal_iff(b) ∧
    ∀ θ, Formula.satisfies_isOrdinal_iff(θ) → b ∈ θ →
      ∃ ν V, JointFailureAt(ω,T,γ,θ,ν,V)⟫

set_predicate LeastFailureFrom / leastFailureFrom_m[𝒞] (ω T γ b) in M using I :=
  ⟪FailureFrom(ω,T,γ,b) ∧
    (∀ h ∈ γ, ¬ ∃ t, FailureFrom(ω,T,h,t)) ∧
    ∀ a ∈ b, ¬ FailureFrom(ω,T,γ,a)⟫

set_predicate PriorEligible / priorEligible_m[𝒞] (b F x) in M using I :=
  ⟪Formula.satisfies_isOrdinal_iff(x) ∧ b ∈ x ∧ ∃ i, rd_entry0_sat_l(i,x,F)⟫

set_predicate FailureBound / failureBound_m[𝒞] (ω T γ b F η) in M using I :=
  ⟪Formula.satisfies_isOrdinal_iff(η) ∧ b ∈ η ∧
    ∀ x, PriorEligible(b,F,x) →
      ∃ ν V, JointFailureAt(ω,T,γ,x,ν,V) ∧ ν ∈ η⟫

set_predicate FailureStep / failureStep_m[𝒞] (ω T γ b F η) in M using I :=
  ⟪FailureBound(ω,T,γ,b,F,η) ∧ ∀ t ∈ η, ¬ FailureBound(ω,T,γ,b,F,t)⟫

noncomputable def failureOperator (𝒞 : OrderedPairConvention) : BinarySchema 4 :=
  {code := closedₛ failureStep_m (𝒞 := 𝒞) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}

variable (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

noncomputable def failureEnv (ω T γ b : M.Domain) : Env M 4 :=
  quadruple M b γ T ω

theorem failureOperator_denote (hE : Extensional M) (ρ : Env M 4) :
    (failureOperator 𝒞).denote ρ = FailureStep I (ρ.bound 3) (ρ.bound 2) (ρ.bound 1) (ρ.bound 0) := by
  funext F η
  apply propext
  simp only [schema_read,failureOperator]
  exact failureStep_sat_l I hE ((ρ.push F).push η) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest

section
variable (hE : Extensional M)
set_predicate FailureRecursion / failureRecursion_m[𝒞] (ω T γ b i η) in M using I, hE,
    (failureOperator 𝒞), (fun v : Fin 4 → M.Domain => FailureStep I (v 3) (v 2) (v 1) (v 0)),
    (failureOperator_denote I hE) :=
  ⟪Formula.satisfies_recursion_read_l(rowₛ[b,γ,T,ω], i, η)⟫
end

/-- Existential collection of failure heights, then union of successor
ordinals, gives a strict upper bound for every eligible prior value. -/
theorem failureBound_exists {ω T γ b F d : M.Domain}
    (failure : FailureFrom J ω T γ b) (fn : M.IsSetFunction J F) (dom : M.IsDomainOf J d F) :
    ∃ η, FailureBound J ω T γ b F η := by
  obtainₛ R,hR := ⟪ranₛ(F)⟫ using J via fn,dom
  obtainₛ D,hD := ⟪x ∈ R | Formula.satisfies_isOrdinal_iff(x) ∧ b ∈ x⟫
  have only : ∀ x, M.mem x D →
      ∃ t, M.IsOrdinal t ∧ ∃ ν V, JointFailureAt J ω T γ x ν V ∧ M.mem ν t := by
    intro x hx
    obtain ⟨ν,V,hν⟩ := failure.2.2 x ((hD x).mp hx).2.1 ((hD x).mp hx).2.2
    obtainₛ t,ht := ⟪succₛ(ν)⟫
    exact ⟨t,KP.successor_isOrdinal (ZF.modelsKP z) hν.2.1.1 ht,ν,V,hν,ht.predecessor_mem⟩
  obtainₛ (via [only]) L,hL := ⟪∀ x ∈ D, ∃ t ∈ L, Formula.satisfies_isOrdinal_iff(t) ∧
    ∃ ν V, JointFailureAt(ω,T,γ,x,ν,V) ∧ ν ∈ t⟫ using J
  obtainₛ E,hE := ⟪t ∈ L | Formula.satisfies_isOrdinal_iff(t)⟫
  obtainₛ e,he := ⟪⋃E⟫
  have oe := Structure.IsOrdinal.of_union (ZF.modelsKP z) he (fun t ht => ((hE t).mp ht).2)
  obtainₛ p,hp := ⟪{b,e}⟫
  obtainₛ u,hu := ⟪⋃p⟫
  have ou := Structure.IsOrdinal.of_union (ZF.modelsKP z) hu (fun t ht =>
    ((hp t).mp ht).elim (fun h => h.symm ▸ failure.2.1) (fun h => h.symm ▸ oe))
  obtainₛ η,hη := ⟪succₛ(u)⟫
  have oη := KP.successor_isOrdinal (ZF.modelsKP z) ou hη
  have lower (x : M.Domain) (ox : M.IsOrdinal x) (sub : M.MemberSubset x u) : M.mem x η := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP z) ox ou with eq | lt | gt
    · exact eq.symm ▸ hη.predecessor_mem
    · exact (hη x).mpr (.inl lt)
    · exact (KP.mem_irrefl_d (ZF.modelsKP z) u (sub u gt)).elim
  refine ⟨η,oη,lower b failure.2.1 (fun x hx => (hu x).mpr ⟨b,(hp b).mpr (.inl rfl),hx⟩),?_⟩
  intro x hx
  obtain ⟨ox,bx,i,edge⟩ := hx
  have xD := (hD x).mpr ⟨(hR x).mpr ⟨i,edge⟩,ox,bx⟩
  obtain ⟨t,ht,ot,ν,V,fail,νt⟩ := hL x xD
  have νe := (he ν).mpr ⟨t,(hE t).mpr ⟨ht,ot⟩,νt⟩
  have νu := (hu ν).mpr ⟨e,(hp e).mpr (.inr rfl),νe⟩
  exact ⟨ν,V,fail,(hη ν).mpr (.inl νu)⟩

/-- Leastness makes the failure-step operator a total class function on
all internal transfinite sequences. -/
theorem failureStep_total {ω T γ b : M.Domain}
    (failure : FailureFrom J ω T γ b) :
    M.IsClassFunctionOnTransfiniteSequences J (FailureStep J ω T γ b) := by
  intro F hF
  obtain ⟨d,seq⟩ := hF
  obtain ⟨u,hu⟩ := failureBound_exists z (F := F) failure seq.2.1 seq.2.2
  have ou := hu.1
  obtainₛ a,ha := ⟪succₛ(u)⟫
  have oa := KP.successor_isOrdinal (ZF.modelsKP z) ou ha
  obtainₛ D,hD := ⟪t ∈ a | FailureBound(ω,T,γ,b,F,t)⟫ using J
  obtain ⟨η,hη,least⟩ := oa.least_eq_l z.1 (fun x hx => ((hD x).mp hx).1)
    ⟨u,(hD u).mpr ⟨ha.predecessor_mem,hu⟩⟩
  have ηa := ((hD η).mp hη).1
  have bη := ((hD η).mp hη).2
  have hleast : ∀ t, M.mem t η → ¬ FailureBound J ω T γ b F t := by
    intro t ht h
    rcases least t ((hD t).mpr ⟨oa.transitive η ηa t ht,h⟩) with eq | lt
    · exact KP.mem_irrefl_d (ZF.modelsKP z) η (eq.symm ▸ ht)
    · exact KP.mem_irrefl_d (ZF.modelsKP z) η ((oa.mem ηa).transitive t ht η lt)
  refine ⟨η,⟨bη,hleast⟩,?_⟩
  intro other h
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP z) h.1.1 bη.1 with eq | lt | gt
  · exact eq
  · exact (hleast other lt h.1).elim
  · exact (h.2 η gt bη).elim

theorem failureRecursion_exists {ω T γ b i : M.Domain}
    (fail : FailureFrom J ω T γ b) (oi : M.IsOrdinal i) :
    ∃ η, FailureRecursion J ω T γ b i η := by
  let env := failureEnv (M := M) ω T γ b
  have read := failureOperator_denote J z.1 env
  have total : M.IsClassFunctionOnTransfiniteSequences J ((failureOperator kpair_convention_l).denote env) := by
    rw [read]
    exact failureStep_total z fail
  obtain ⟨η,hη⟩ := ZF.recursionValue_exists z J env (failureOperator kpair_convention_l) total oi
  rw [read] at hη
  exact ⟨η,hη⟩

/-- If the recursion at a later index has value η', then its bound
contains a genuine failure of the value η at any earlier index. This
uses uniqueness of real internal recursion, not external monotonicity. -/
theorem failureRecursion_catches_prior {ω T γ b i i' η η' : M.Domain}
    (fail : FailureFrom J ω T γ b) (ii' : M.mem i i')
    (hη : FailureRecursion J ω T γ b i η)
    (hη' : FailureRecursion J ω T γ b i' η') :
    ∃ ν V, JointFailureAt J ω T γ η ν V ∧ M.mem ν η' := by
  let env := failureEnv (M := M) ω T γ b
  have read := failureOperator_denote J z.1 env
  have total : M.IsClassFunctionOnTransfiniteSequences J ((failureOperator kpair_convention_l).denote env) := by
    rw [read]
    exact failureStep_total z fail
  obtain ⟨F,seq,current⟩ := hη'
  obtain ⟨v,iv⟩ := (seq.1.2.2 i).mp ii'
  have earlier := seq.recursionValue_of_pairMember ii' iv
  have ea : η = v := ZF.recursionValue_unique z J env (failureOperator kpair_convention_l) total
    (by rw [read]; exact hη) (by rw [read]; exact earlier)
  have hstep : FailureStep J ω T γ b F η' := current
  obtain ⟨G,_,old⟩ := hη
  exact hstep.1.2.2 η ⟨old.1.1,old.1.2.1,i,ea.symm ▸ iv⟩

end Goldberg.Internal

