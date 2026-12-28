import KYPortableGroundUltraLiteralSeed

/-! The proved literal seed meets the concrete tail chart's input. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF.PortableGroundUltrapower
open InternalLos KYGroundModel GroundDischarge GroundHS ZFSyntax
open KYGroundModel.PortableMeasure (CompleteMeasure PressesDown)
open InternalSeed (FunctionCode Edge)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 425000

universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R) {K U : A}
variable (hU : CompleteMeasure R M K U) (C : PortableCandidate.Certificate R M K U)

include hU C in
theorem value_of_identity_literal (hK : CodedInitial R M K) (hω : R (InternalOmega.omega R M) K)
    (hN : PressesDown R M K U) :
    PortableCandidate.Value R M K U (PortableCandidate.repCode R M (actualIdentityRep R M K)) K := by
  let f : Representative R M K := actualIdentityRep R M K
  have he := actual_seed_literal R M hU C hK hω hN
  change (PortableCandidate.repCollapse R M C f).val=K at he
  have hh := PortableCandidate.repCollapse_value R M C f
  generalize hy : (PortableCandidate.repCollapse R M C f).val = y at hh
  have hyK : y=K := hy.symm.trans he
  rw [hyK] at hh
  exact hh

#print axioms value_of_identity_literal
end KaragilaYuan.SyntacticForcingModel.InternalZF.PortableGroundUltrapower
