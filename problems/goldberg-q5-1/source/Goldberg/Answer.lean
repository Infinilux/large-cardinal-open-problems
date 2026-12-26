import Goldberg.CommonThetaAnswer
import Goldberg.UnboundedRegulars
import Goldberg.BerkeleyEventualAnswer

/-! # Goldberg Question 5.1

The uniform Scott parameter argument and the regular-cardinal supply are
both consequences of ordinary rank Berkeley. Together with the actual
native reflection, common club and atomicity theorems, this discharges
the remaining input of the earlier conditional reduction. -/
set_option autoImplicit false
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

/-- Some regular uncountable cardinal has the exact generated
countable-subset filter proper and atomic. No regular-cardinal supply,
reflection frame, or object-level selection principle is assumed. -/
theorem question_of_ordinary_rankBerkeley {ω lam : M.Domain}
    (hw : M.IsOmega ω) (rb : OrdinaryRankBerkeley J ω lam) :
    ∃ δ, M.mem ω δ ∧ M.IsRegularCardinal J δ ∧ AnswerAt J ω δ := by
  obtain ⟨a,oa,all⟩ := eventual_answer_of_rankBerkeley z hw rb
  obtain ⟨δ,ad,reg⟩ := unbounded_regulars_of_rankBerkeley z hw rb a oa
  exact ⟨δ,(all δ ad reg).1,reg,(all δ ad reg).2⟩

/-- The positive answer under the ordinary cardinal-and-embedding
formulation of rank Berkeley. -/
theorem question_of_rankBerkeley {ω lam : M.Domain}
    (hw : M.IsOmega ω) (rb : RankBerkeley z ω lam) :
    ∃ δ, M.mem ω δ ∧ M.IsRegularCardinal J δ ∧ AnswerAt J ω δ :=
  question_of_ordinary_rankBerkeley z hw (ordinary_of_rankBerkeley z hw rb)

/-- The original existential formulation of Question 5.1 in a model
of ZF, with the countable-subset space and filter supplied by AnswerAt. -/
theorem question_5_1
    (input : ∃ ω lam, M.IsOmega ω ∧ RankBerkeley z ω lam) :
    ∃ ω δ, M.IsOmega ω ∧ M.mem ω δ ∧ M.IsRegularCardinal J δ ∧ AnswerAt J ω δ := by
  obtain ⟨ω,lam,hw,rb⟩ := input
  obtain ⟨δ,wd,reg,ans⟩ := question_of_rankBerkeley z hw rb
  exact ⟨ω,δ,hw,wd,reg,ans⟩

end Goldberg.Internal
