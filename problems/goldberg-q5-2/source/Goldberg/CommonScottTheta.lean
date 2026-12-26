import Goldberg.ScottFromBerkeley
import YesMetaZFC.SetTheory.Card.Properties.Regularity

/-! All eligible Scott types form one internal set. A common θ therefore
supplies the upward and downward properties at every higher limit rank,
for the original parameters themselves (not just for equinumerous
representatives). -/
set_option autoImplicit false
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate ParamExtendibilityAt / paramExtendibilityAt_m[𝒞] (ω A γ θ ν V) in M using I :=
  ⟪∃ μ W c d R S g θ' A', v_sat_l(μ,W) ∧ smem_sat_l(c,V,R) ∧ smem_sat_l(d,W,S) ∧
      smap_sat_l(ω,c,d,V,W,g) ∧ rd_entry0_sat_l(γ,γ,g) ∧
      rd_entry0_sat_l(θ,θ',g) ∧ ν ∈ θ' ∧ rd_entry0_sat_l(A,A',g) ∧ GraphFull(A,A',g)⟫

/-- Object-language all-parameter statement, suitable for further
finite-formula reflection inside the target model. -/
set_predicate CommonScottTheta / commonScottTheta_m[𝒞] (ω lam θ) in M using I :=
  ⟪Formula.satisfies_isOrdinal_iff(θ) ∧ ∀ A, TailClosedRankBerkeley(ω,lam,A) → ∀ γ ∈ θ,
      ∀ ν V, θ ∈ ν → Formula.satisfies_isLimitOrdinal_iff(ν) → v_sat_l(ν,V) → A ∈ V →
        ParamExtendibilityAt(ω,A,γ,θ,ν,V) ∧ ∀ p ∈ V, SmallRankWitness(ω,θ,V,γ,p)⟫

variable (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

/-- The class of eligible Scott types has an exact internal set, not
a metatheoretically chosen list of representatives. -/
theorem eligible_types_set {ω lam : M.Domain}
    (hw : M.IsOmega ω) (ol : M.IsOrdinal lam) (ωl : M.mem ω lam) :
    ∃ S, ∀ T, M.mem T S ↔ EligibleType J ω lam T := by
  obtain ⟨_,W,_,small⟩ := uniform_small_parameters z hw ol ωl
  have vals : ∀ Y, M.mem Y W → ∃ T ρ, ScottType J Y ρ T := by
    intro Y _
    obtain ⟨ρ,T,type,_⟩ := scottType_exists J z Y
    exact ⟨T,ρ,type⟩
  obtainₛ (via [vals]) D,hD := ⟪∀ Y ∈ W, ∃ T ∈ D, ∃ ρ, ScottType(Y,ρ,T)⟫ using J
  obtainₛ S,hS := ⟪T ∈ D | EligibleType(ω,lam,T)⟫ using J
  refine ⟨S,fun T => ⟨fun h => ((hS T).mp h).2,fun eligible => ?_⟩⟩
  obtain ⟨A,ρ,ha,ta⟩ := eligible
  obtain ⟨Y,hY,equi⟩ := small A ha
  obtain ⟨U,hU,σ,tu⟩ := hD Y hY
  have eq := (scottType_equinumerous z equi tu ta).2
  exact (hS T).mpr ⟨eq ▸ hU,A,ρ,ha,ta⟩

/-- An elementary graph fully covering a representative of an actual
Scott type fully covers the original parameter in the same source. -/
theorem paramExtendibility_of_type {ω A ρ T γ θ ν V : M.Domain}
    (hw : M.IsOmega ω) (rank : V_d J ν V) (lim : M.IsLimitOrdinal ν)
    (aV : M.mem A V) (tV : M.mem T V)
    (ta : ScottType J A ρ T) (up : TypeExtendibilityAt J ω T γ θ ν V) :
    ParamExtendibilityAt J ω A γ θ ν V := by
  obtain ⟨μ,W,c,d,R,S,g,θ',hW,src,dst,map,fix,θedge,rise,_,full⟩ := up
  obtain ⟨U,hU,members⟩ := ta.2
  obtain ⟨Y,sub,eq⟩ := low_equinumerous_of_scottBound J z hU ta.1.1
  have hY := (members Y).mpr ⟨sub,eq⟩
  have tr := v_transitive_l J rank
  have yV := tr T tV Y hY
  obtain ⟨Y',edge,fy⟩ := full Y hY
  obtain ⟨A',_,a⟩ := map.1.1.2.2 A aV
  obtain ⟨f,hf⟩ := eq
  have fn := hf.1.1
  obtain ⟨K,hK,yK,aK⟩ := v_joint_bound_l J rank yV aV
  have fV := v_relation_mem_l J rank lim hK (fun p hp => by
    obtain ⟨y,x,xy⟩ := fn.1.1 p hp
    have e : M.PairMember J y x f := ⟨p,xy,hp⟩
    exact ⟨y,yK y (fn.input_mem_of_pairMember e),x,aK x (fn.output_mem_of_pairMember e),xy⟩)
  obtain ⟨f',_,fedge⟩ := map.1.1.2.2 f fV
  exact ⟨μ,W,c,d,R,S,g,θ',A',hW,src,dst,map,fix,θedge,rise,a,
    graphFull_of_smap_surjection z tr map (graphDelta0_of_smap z hw tr (v_transitive_l J hW) src dst map)
      edge a fedge (fn0_of_function_l (ZF.modelsKP z) fn) hf.2 fy⟩

/-- For every lower bound and prescribed regular cofinality, one θ
works at once for every eventual Berkeley parameter, every γ<θ,
and every larger limit rank containing the original parameter.
The downward witnesses may target any p in that rank. -/
theorem common_scott_theta {ω lam b k : M.Domain} (hw : M.IsOmega ω)
    (ol : M.IsOrdinal lam) (ωl : M.mem ω lam) (ob : M.IsOrdinal b)
    (reg : M.IsCofinality J k k) :
    ∃ θ, M.mem b θ ∧ M.IsCofinality J k θ ∧
      ∀ A, TailClosedRankBerkeley J ω lam A → ∀ γ, M.mem γ θ →
      ∀ ν V, M.mem θ ν → M.IsLimitOrdinal ν → V_d J ν V → M.mem A V →
        ParamExtendibilityAt J ω A γ θ ν V ∧ ∀ p, M.mem p V → SmallRankWitness J ω θ V γ p := by
  obtain ⟨S,hS⟩ := eligible_types_set z hw ol ωl
  obtainₛ P,hP := ⟪{ω,S}⟫
  obtain ⟨r,W,rank,pW⟩ := ZF.v_cover_l J z P
  have tr := v_transitive_l J rank
  have ωW := tr P pW ω ((hP ω).mpr (.inl rfl))
  have sW := tr P pW S ((hP S).mpr (.inr rfl))
  obtainₛ D,hD := ⟪{r,r}⟫
  obtain ⟨h,oh,bh,upper⟩ := ordinal_member_bound z ob D
  have rh := upper r ((hD r).mpr (.inl rfl)) (v_ordinal_l J rank)
  obtain ⟨θ,hθ,cf,joint⟩ := common_joint_closure z hw ol ωl (fun T ht => (hS T).mp ht) oh reg
  obtain ⟨_,co⟩ := cf.hasCofinalSequence
  refine ⟨θ,co.isLimitOrdinal.1.transitive h hθ b bh,cf,fun A ha γ γθ ν V θν lim hv aV => ?_⟩
  obtain ⟨ρ,T,ta,_⟩ := scottType_exists J z A
  have tS := (hS T).mpr ⟨A,ρ,ha,ta⟩
  have rν := lim.1.transitive h (lim.1.transitive θ θν h hθ) r rh
  have WV := ZF.v_mono_l J z rank hv (lim.1.transitive r rν)
  have tV := WV T (tr S sW T tS)
  have γV := ZF.v_ordinal_mem_l J z hv (lim.1.transitive θ θν γ γθ)
  obtain ⟨up,down⟩ := jointGamma_at z (joint γ γθ T tS) θν lim hv (WV ω ωW) γV tV
  exact ⟨paramExtendibility_of_type z hw hv lim aV tV ta up,down⟩

/-- Unbounded common thresholds, with no input regular cardinal. -/
theorem common_scott_theta_unbounded {ω lam b : M.Domain}
    (hw : M.IsOmega ω) (ol : M.IsOrdinal lam) (ωl : M.mem ω lam) (ob : M.IsOrdinal b) :
    ∃ θ, M.mem b θ ∧ CommonScottTheta J ω lam θ := by
  obtain ⟨k,cf⟩ := ZF.cofinality_exists_l J z (hw.isLimitOrdinal (ZF.modelsKP z))
  obtain ⟨θ,bθ,kθ,common⟩ := common_scott_theta z hw ol ωl ob (cf.isRegularCardinal z J)
  obtain ⟨_,co⟩ := kθ.hasCofinalSequence
  exact ⟨θ,bθ,co.isLimitOrdinal.1,common⟩

end Goldberg.Internal
