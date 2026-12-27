import KY.Code
import KY.Inner
import KY.Closure
import KY.SplitTransfer
import KY.FromLift
import KY.Definable
import KY.EastonGround

/-! Main results for the paper. Read the inputs, in particular Lift and
Action.Interpretation, before interpreting the scope of these statements. -/
namespace KY
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {ω κ J X V A C : M.Domain}

/-- Simultaneous separation in a realization of the symmetric construction.
The omission is witnessed internally in the raw quotient presentation, and
also holds for arbitrary critical rank maps (with no link to the lift). -/
theorem joint (hw : M.IsOmega ω) (lift : Lift Z ω κ J)
    (rank : V_d I κ V) (power : M.IsPowerSetOf X V)
    (sub : M.MemberSubset A κ) (cof : Cof κ A)
    (s : Action M ω κ A) (r : s.Interpretation) (c : s.Cohen Z V C)
    (ground : r.ground (s.Orbit c.base)) :
    (∃ U, ∃ up : Ultrapower Z κ U, UncodedInTarget Z up ω V) ∧
    Missing Z ω κ X V ∧ MissingClass Z ω κ X V ∧ Im_measurable_d Z ∧
    (WellFounded M.mem → ∃ Y j k, Pure Z ω X Y j ∧ M.TransitiveSet Y ∧ Wd_crit_d I X j κ k) := by
  obtain ⟨⟨U,up⟩,meas,missing,classes,existsMap⟩ := separation Z hw lift rank power sub cof s r c ground
  have lim := (meas.regular_l I Z).isLimitOrdinal
  obtain ⟨O,data⟩ := s.makeData c r ground lim sub cof rank power
  obtain ⟨_,_,_,wk,_⟩ := derive Z hw (asRestrictions Z lift)
  have raw := rawOmitted Z up lim.1 wk data (s.noChoice c)
  exact ⟨⟨U,up,codeOmission Z up raw⟩,missing,classes,innerMeasurable Z meas,existsMap⟩

end KY
