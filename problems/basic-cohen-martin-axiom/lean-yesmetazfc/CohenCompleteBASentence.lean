import CohenCompletion

namespace BasicCohenNative
open YesMetaZFC.SetTheory InnerModel Definitional.Project
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
include Z

/-- First-order ZF proof of the stronger complete-Boolean-algebra bridge,
with the same exact hypothesis on the set of Cohen reals. -/
set_predicate CohenBABridge_d / cohenbabridge_m () bound in M using Z,I :=
  ⟪∀ ω A, Formula.satisfies_isOmega_iff(ω) → InfiniteCylinders_d(ω,A) →
    NoSplit_d(ω,A) → CompleteBACounterexample_d(ω)⟫

noncomputable def cohenBABridgeSentence : Sentence := ⟨cohenbabridge_m,cohenbabridge_m_freeClosed⟩

omit Z
theorem cohenbabridge_models (Z : M.Models ZF) : M.SatisfiesSentence cohenBABridgeSentence := by
  intro free
  exact (cohenbabridge_sat_l Z Z.1 ⟨Fin.elim0,free⟩).mpr
    (fun ω A hw hA hs => irresolvable_reals_imply_not_MA_completeBA Z hw hA hs)

theorem cohenbabridge_derives_ZF : Derives ZF cohenBABridgeSentence := by
  apply FirstOrderSemantics.complete_l
  · apply YesMetaZFC.Logic.FirstOrder.Derives.theory_axiom
    exact ⟨Axioms.extensionality,.extensionality,rfl⟩
  · intro N hN
    exact cohenbabridge_models hN

#print axioms cohenbabridge_derives_ZF
#print axioms cohenbridge_derives_ZF

end BasicCohenNative
