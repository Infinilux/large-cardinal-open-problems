
import KYLiteralGlobalFamily
import KYConcreteGroundOmega
import KYCanonicalDecoder

/-! The literal source inputs in the canonical decoder. Ground ω is
derived from Infinity, so the only supplied source sets are the actual
Easton condition set and the actual κ ordinal code. -/
namespace KYGroundModel.GroundOrbit

open KYForcingNames GroundDischarge GroundForcing
open KYFinalRank (ωSet coordinateSet globalFamily)
open KaragilaYuan.GroundUltrapower.Actual.GroundConditions

universe u
variable {κ : Cardinal.{u}}

theorem literalSourceInputs_of_groundZF
    (V : Set ZFSet.{u}) (hV : ∀ {a b}, a∈b → b∈V → a∈V)
    (M : GroundModelZF (CanonicalDecoder.codedGround (conditionCode (κ := κ))
      conditionCode_injective V hV))
    (hP : forcingCode κ∈V) (hκ : κ.ord.toZFSet∈V) (top : GroundCondition κ) :
    let C := CanonicalDecoder.codedGround (conditionCode (κ := κ)) conditionCode_injective V hV
    coordinateSet (literalStage (κ := κ))∈V ∧
    C.arena.admits (globalFamily top ordinalColumn) ∧
    Nonempty (SelectedOneBits C ordinalColumn (literalZeroSelector (κ := κ))) := by
  intro C
  let D := CanonicalDecoder.rootCoding (conditionCode (κ := κ)) conditionCode_injective
    V hV (forcingCode κ) hP (fun p => ZFSet.mem_range_self p)
  have hω : ωSet∈C.ground := omega_eq_ωSet ▸ actual_omega_in_ground C M
  exact ⟨literalStageSet_ground_of_forcingCode C M top hκ hP,
    literalGlobalFamily_and_zeroSelectedBits_of_groundPoset C M D top rfl hP hκ hω⟩

#print axioms KYGroundModel.GroundOrbit.literalSourceInputs_of_groundZF
end KYGroundModel.GroundOrbit

