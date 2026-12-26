import Goldberg.FailureContradiction

/-! Fixed-γ joint extendibility is upward closed. The no-failure theorem
therefore supplies an unbounded class for every γ and every Scott type
of a tail closed rank-Berkeley parameter. -/
set_option autoImplicit false
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate JointGamma / jointGamma_m[𝒞] (ω T γ θ) in M using I :=
  ⟪Formula.satisfies_isOrdinal_iff(θ) ∧ ¬ ∃ ν V, JointFailureAt(ω,T,γ,θ,ν,V)⟫

set_predicate EligibleType / eligibleType_m[𝒞] (ω lam T) in M using I :=
  ⟪∃ A ρ, TailClosedRankBerkeley(ω,lam,A) ∧ ScottType(A,ρ,T)⟫

variable (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

theorem jointGamma_at {ω T γ θ ν V : M.Domain}
    (h : JointGamma J ω T γ θ) (θn : M.mem θ ν)
    (lim : M.IsLimitOrdinal ν) (rank : V_d J ν V)
    (ωV : M.mem ω V) (γV : M.mem γ V) (TV : M.mem T V) :
    JointExtendibilityAt J ω T γ θ ν V := by
  apply Classical.byContradiction
  intro no
  exact h.2 ⟨ν,V,θn,lim,rank,ωV,γV,TV,no⟩

/-- A larger θ keeps all witnesses of the fixed-γ joint property:
the upward map sends it higher still and the downward source is already
below the smaller bound. -/
theorem jointGamma_upward {ω T γ θ θ' : M.Domain}
    (hw : M.IsOmega ω) (h : JointGamma J ω T γ θ)
    (ot : M.IsOrdinal θ') (lt : M.mem θ θ') :
    JointGamma J ω T γ θ' := by
  refine ⟨ot,?_⟩
  rintro ⟨ν,V,θ'n,lim,rank,ωV,γV,TV,notGood⟩
  have θn := lim.1.transitive θ' θ'n θ lt
  obtain ⟨up,down⟩ := jointGamma_at z h θn lim rank ωV γV TV
  apply notGood
  refine ⟨?_,?_⟩
  · obtain ⟨μ,W,c,d,R,S,g,θimage,hwRank,src,dst,map,γfix,θedge,rise,Tfix,full⟩ := up
    obtain ⟨θnew,_,edge⟩ := map.1.1.2.2 θ' (ZF.v_ordinal_mem_l J z rank θ'n)
    have tr := v_transitive_l J rank
    have tw := v_transitive_l J hwRank
    have onew := map.ordinal_l z hw tr tw src dst edge ot
    have oldnew := (map.member_l J z hw src dst θedge edge).mp lt
    exact ⟨μ,W,c,d,R,S,g,θnew,hwRank,src,dst,map,γfix,edge,
      onew.transitive θimage oldnew ν rise,Tfix,full⟩
  · intro A hA
    obtain ⟨β,U,c,d,R,S,g,B,bθ,rank,lim,src,dst,map,fix,edge⟩ := down A hA
    exact ⟨β,U,c,d,R,S,g,B,ot.transitive θ lt β bθ,rank,lim,src,dst,map,fix,edge⟩

/-- The least-failure contradiction yields the actual fixed-γ unbounded
joint property on each eligible Scott type. -/
theorem jointGamma_unbounded {ω lam T γ b : M.Domain}
    (hw : M.IsOmega ω) (ol : M.IsOrdinal lam) (ωl : M.mem ω lam)
    (eligible : EligibleType J ω lam T) (og : M.IsOrdinal γ) (ob : M.IsOrdinal b) :
    ∃ θ, M.mem b θ ∧ JointGamma J ω T γ θ := by
  obtain ⟨A,ρ,closed,type⟩ := eligible
  apply Classical.byContradiction
  intro no
  apply no_failureFrom_of_tailClosed z hw ol ωl closed type
  refine ⟨γ,b,og,ob,fun θ ot bt => ?_⟩
  apply Classical.byContradiction
  intro n
  exact no ⟨θ,bt,ot,n⟩


end Goldberg.Internal
