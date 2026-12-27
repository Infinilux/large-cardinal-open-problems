import KYPriorActualTailGeneric
import KYPriorCardinalCompression

set_option maxHeartbeats 1000000
set_option Elab.async false

/-! Combine the actual internal GCH-sized dense enumeration with the
native ordinal recursion and high-tail closure to construct the
same prior-owned target-generic filter used by product forcing. -/

namespace KYGroundModel.PriorDenseDescent

open GroundDischarge
open PriorGroundUltrapower (GroundWellOrdering)
open PriorEastonTransport
open PriorEastonStages (Regular SuccCard InternalPower Bij)
open PriorEastonAssembly (StageData bits)
open PriorEastonConditions (Condition)
open PriorInternalInjection (Injection)
open PriorEastonForcingCodes (Typed code ExternalF)
open PriorFunctionCardinality (GraphInjective)
open UltrapowerSentence (NormalOn)
open scoped Classical

universe u
variable {P : Type u} {C : CodedGround P} (M : GroundModelZF C)
variable {K Ω U : GroundType C} (AC : GroundWellOrdering C)
variable (hΩ : Ω.val = KYFinalRank.ωSet) (hΩK : Ω.val ∈ K.val) (hU : NormalOn C K U)
local notation "V₁" => liftedGround M AC hΩ hΩK hU
local notation "Z₁" => liftedZF M AC hΩ hΩK hU
local notation "J" => j M AC hΩ hΩK hU

/-- Ordinary graph injectivity is a consequence of an actual internal
injection, since entry bounds imply all three coordinates are admitted. -/
theorem graphInjective_of_internal {F A B : GroundType C} (hF : Injection C F A B) :
    GraphInjective F.val := by
  intro x y z hx hy
  obtain ⟨a,ha,b,hb,e⟩ := hF.1.entries _ hx
  obtain ⟨c,hc,d,_,e'⟩ := hF.1.entries _ hy
  have hxa : x ∈ A.val := (ZFSet.pair_inj.mp e).1.symm ▸ ha
  have hyc : y ∈ A.val := (ZFSet.pair_inj.mp e').1.symm ▸ hc
  have hzb : z ∈ B.val := (ZFSet.pair_inj.mp e).2.symm ▸ hb
  exact congrArg Subtype.val (hF.2 ⟨x,C.transitive hxa A.property⟩ hxa
    ⟨y,C.transitive hyc A.property⟩ hyc ⟨z,C.transitive hzb B.property⟩ hzb ⟨hx,hy⟩)

theorem actual_prior_owned_high_generic_of_internal_GCH (hK : Regular C K)
    {A L R Q Θ B Pw G : GroundType C} (hStages : StageData C Ω K A L R)
    (hQ : ∀ p : GroundType C, p.val ∈ Q.val ↔ Condition C p A Ω L (bits C M) R)
    (hΘ : SuccCard C B K Θ) (hPw : InternalPower C K Pw) (hG : Bij C G Θ Pw)
    (qcode sq : GroundType C) (hqc : Injection C qcode Q K)
    (hsq : Injection C sq ⟨ZFSet.prod K.val K.val,prod_ground C M K.property K.property⟩ K)
    (square : ∀ a : GroundType V₁, a.val ∈ (J A).val → K.val ∈ a.val →
      ∃ F : GroundType V₁, Injection V₁ F
        ⟨ZFSet.prod a.val a.val,prod_ground V₁ Z₁ a.property a.property⟩ a) :
    let H := actualHighPool M AC hΩ hΩK hU hK.1.1 Q
    ∃ D : Set (Typed H.val), ∃ S : GroundType C, ExternalF V₁ H D ∧
      ∀ p : Typed H.val, code p ∈ S.val ↔ p ∈ D := by
  obtain ⟨D,E,hD,hE,surj⟩ := PriorDenseCandidates.actual_prior_high_dense_enumeration M AC hΩ hΩK hU
    Q Θ Pw G sq qcode hK.1.1 hPw hG hsq.1 (graphInjective_of_internal hsq) hqc.1
    (graphInjective_of_internal hqc)
  exact actual_prior_owned_high_generic M AC hΩ hΩK hU hK hStages hQ hΘ square D hD E hE surj

#print axioms graphInjective_of_internal
#print axioms actual_prior_owned_high_generic_of_internal_GCH

end KYGroundModel.PriorDenseDescent
