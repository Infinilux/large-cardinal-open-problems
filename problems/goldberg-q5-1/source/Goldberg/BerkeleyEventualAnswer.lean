import Goldberg.QuotientCommonTheta
import Goldberg.ClosedParameterAnswer

/-! From the ordinary rank Berkeley hypothesis to the original eventual
atomicity assertion. The exact quotient, a uniform low Scott
representative, its full crossing, the rank-size bound, and the final
frame are all produced by the preceding native ZF theorems. -/
set_option autoImplicit false
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

/-- The actual quotient has a closed low representative, with one
threshold chosen independently of any later regular cardinal. -/
theorem uniformClosed_of_rankBerkeley {ω lam : M.Domain}
    (hw : M.IsOmega ω) (rb : OrdinaryRankBerkeley J ω lam) :
    ∃ θ, M.IsLimitOrdinal θ ∧ UniformClosedRepresentatives z ω θ := by
  obtain ⟨θ,W,wθ,lim,w,uniform⟩ :=
    quotient_common_theta z hw rb (hw.isOrdinal (ZF.modelsKP z))
  refine ⟨θ,lim,fun δ wd _ reg X S F P Q pres pow quot => ?_⟩
  have ex : ExactQuotient J ω δ P F Q := ⟨X,S,(presented_iff J).mpr pres,pow,quot⟩
  obtain ⟨ρ,T,typ,_⟩ := scottType_exists J z Q
  obtain ⟨_,⟨B,bT,bW,eq⟩,joint⟩ := uniform δ P F Q wd reg ex ρ T typ
  obtain ⟨f,bij⟩ := eq
  refine ⟨B,W,w,bW,⟨f,bij.1.1,bij.2⟩,fun ν L θν nlim rL _ => ?_⟩
  obtain ⟨up,_⟩ := (joint ω wθ ν L θν nlim rL).1
  obtain ⟨μ,H,c,d,R,U,h,θ',rank,src,dst,map,_,edge,rise,_,full⟩ := up
  obtain ⟨B',b,fb⟩ := full B bT
  exact ⟨μ,H,c,d,R,U,h,θ',B',rank,src,dst,map,edge,rise,b,fb⟩

/-- The manuscript's eventual statement for every sufficiently large
regular cardinal. It is not merely a conditional reduction with a
supplied frame or supplied closure. -/
theorem eventual_answer_of_rankBerkeley {ω lam : M.Domain}
    (hw : M.IsOmega ω) (rb : OrdinaryRankBerkeley J ω lam) :
    ∃ a, M.IsOrdinal a ∧ ∀ δ, M.mem a δ → M.IsRegularCardinal J δ →
      M.mem ω δ ∧ AnswerAt J ω δ := by
  obtain ⟨θ,lim,uniform⟩ := uniformClosed_of_rankBerkeley z hw rb
  exact eventual_of_uniform_closed z Classical.em hw lim.1 uniform

end Goldberg.Internal
