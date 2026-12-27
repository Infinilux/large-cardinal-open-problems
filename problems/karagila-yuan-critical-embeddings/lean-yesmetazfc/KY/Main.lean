import KY.Restriction

/-! Joint conclusion, with explicit hypotheses at the forcing boundary.
X is the internal power set of V = Vκ. The very same κ witnesses all
clauses, and the same U witnesses every clause in Ultrapower. -/
namespace KY
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {ω κ J X V A C : M.Domain}

def Missing (ω κ X V : M.Domain) : Prop :=
  ∀ Y j k, Pure Z ω X Y j → M.TransitiveSet Y → Wd_crit_d I X j κ k →
    ∃ W w, Rd_entry_d V W j ∧ Fn0_d ω W w ∧ M.MemberSubset w W ∧ ¬ M.mem w Y

def MissingClass (ω κ X V : M.Domain) : Prop :=
  ∀ Y j k, Pure Z ω X Y j → M.TransitiveSet Y → Wd_crit_d I X j κ k →
    ∀ T : M.Domain → Prop, (∀ x, M.mem x Y → T x) →
      (∀ W, Rd_entry_d V W j → ∀ w, T w → M.MemberSubset w W → M.mem w Y) →
      ∃ W w, Rd_entry_d V W j ∧ Fn0_d ω W w ∧ (∀ x, M.mem x W → T x) ∧ ¬ T w

/-- The separation relative to a realization of the product and lift.
External well-foundedness is NOT used for the universal conclusions. -/
theorem separation (hw : M.IsOmega ω) (lift : Lift Z ω κ J)
    (rank : V_d I κ V) (power : M.IsPowerSetOf X V)
    (sub : M.MemberSubset A κ) (cof : Cof κ A)
    (s : Action M ω κ A) (r : s.Interpretation) (c : s.Cohen Z V C)
    (ground : r.ground (s.Orbit c.base)) :
    (∃ U, Ultrapower Z κ U) ∧ Measurable_d I κ ∧
    Missing Z ω κ X V ∧ MissingClass Z ω κ X V ∧
    (WellFounded M.mem → ∃ Y j k, Pure Z ω X Y j ∧ M.TransitiveSet Y ∧ Wd_crit_d I X j κ k) := by
  obtain ⟨U,up,meas⟩ := ultrapower Z hw (asRestrictions Z lift) (s.layers r)
  have lim := (meas.regular_l I Z).isLimitOrdinal
  obtain ⟨O,data⟩ := s.makeData c r ground lim sub cof rank power
  have tx := transPower Z rank power
  refine ⟨⟨U,up⟩,meas,?_,?_,fun wf => rankCritical Z wf hw lift rank power⟩
  · intro Y j k pure ty crit
    obtain ⟨z,e⟩ := asPredicate Z pure
    exact smallMissingGraph Z hw e tx ty crit rank data
  · intro Y j k pure ty crit
    obtain ⟨z,e⟩ := asPredicate Z pure
    exact classMiss Z hw e tx ty crit rank data

/-- This implication does not require the construction, choice, or a lift. -/
theorem lowerBound (hw : M.IsOmega ω) (rank : V_d I κ V)
    (power : M.IsPowerSetOf X V)
    (critical : ∃ Y j k, Pure Z ω X Y j ∧ M.TransitiveSet Y ∧ Wd_crit_d I X j κ k) :
    Measurable_d I κ := by
  obtain ⟨Y,j,k,pure,ty,hc⟩ := critical
  obtain ⟨z,e⟩ := asPredicate Z pure
  exact criticalMeasurable Z hw e (transPower Z rank power) ty hc rank power
end KY
