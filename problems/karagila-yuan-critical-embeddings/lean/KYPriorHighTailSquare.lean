import KYPriorHighTailUnion
import KYPriorHighChoicePacking

set_option maxHeartbeats 1000000
set_option Elab.async false

namespace KYGroundModel.PriorEastonTransport
open GroundDischarge
open KYGroundModel.CriticalSentenceParts (GraphFunction)
open KYGroundModel.UltrapowerSentence (NormalOn)
open KYGroundModel.PriorGroundUltrapower (GroundWellOrdering)
open KYGroundModel.PriorEastonStages (Regular)
open KYGroundModel.PriorEastonAssembly (StageData bits)
open KYGroundModel.PriorEastonConditions (Condition)
open KYGroundModel.PriorEastonForcingCodes (Typed code)
open KYGroundModel.PriorHighFamily (Descending UnionRows internalSmallUnion_of_square)
open KYGroundModel.PriorInternalInjection (Injection)
open KYGroundModel.PriorGroundWellOrderTransfer (lifted_groundWellOrdering)
open scoped Classical

universe u
variable {P : Type u} {C : CodedGround P} (M : GroundModelZF C)
variable {K Ω U : GroundType C}
variable (AC : GroundWellOrdering C) (hΩ : Ω.val = KYFinalRank.ωSet)
variable (hΩK : Ω.val ∈ K.val) (hU : NormalOn C K U)

local notation "V₁" => liftedGround M AC hΩ hΩK hU
local notation "Z₁" => liftedZF M AC hΩ hΩK hU
local notation "J" => j M AC hΩ hΩK hU

/-- The actual high-tail lower union reduces only to one owned
square injection a × a → a at each strictly high active ordinal.
All owned graph selection and successor reduction have been proved. -/
theorem actual_high_tail_union_of_square (hK : Regular C K)
    {A L R Q : GroundType C} (hS : StageData C Ω K A L R)
    (hQ : ∀ p : GroundType C, p.val ∈ Q.val ↔ Condition C p A Ω L (bits C M) R)
    (α F : GroundType V₁) (hα : α.val.IsOrdinal)
    (hle : α.val ∈ K.val ∨ α.val = K.val)
    (hF : GraphFunction F.val α.val (actualHighPool M AC hΩ hΩK hU hK.1.1 Q).val)
    (hd : Descending V₁ F α (actualHighPool M AC hΩ hΩK hU hK.1.1 Q))
    (square : ∀ a : GroundType V₁, a.val ∈ (J A).val → K.val ∈ a.val →
      ∃ T : GroundType V₁, Injection V₁ T
        ⟨ZFSet.prod a.val a.val,prod_ground V₁ Z₁ a.property a.property⟩ a) :
    ∃ q : Typed (actualHighPool M AC hΩ hΩK hU hK.1.1 Q).val,
      (∀ z, z ∈ code q ↔ UnionRows V₁ α F (actualHighPool M AC hΩ hΩK hU hK.1.1 Q) z) ∧
      (∀ (i : GroundType V₁) (p : Typed (actualHighPool M AC hΩ hΩK hU hK.1.1 Q).val),
        i.val ∈ α.val → ZFSet.pair i.val (code p) ∈ F.val → q ≤ p) := by
  apply actual_high_tail_union_of_internal_local M AC hΩ hΩK hU hK hS hQ α F hα hle hF hd
  intro a b haκ hpair
  have hT := PriorEastonAssembly.stage_data_transfer C M AC hΩ hΩK hU A L R hS
  obtain ⟨ha,hs⟩ := (hT.successor a b).1 hpair
  have hao := ((hT.active a).1 ha).2.1.2.1.1.1
  have hακ : α.val ⊆ K.val := hle.elim (fun h => hK.1.1.subset_of_mem h) (fun e _ h => e ▸ h)
  exact internalSmallUnion_of_square V₁ Z₁ (lifted_groundWellOrdering AC hΩ hΩK hU)
    hα hao (fun _ h => hao.isTransitive.mem_trans (hακ h) haκ) hs (square a ha haκ)

#print axioms actual_high_tail_union_of_square
end KYGroundModel.PriorEastonTransport
