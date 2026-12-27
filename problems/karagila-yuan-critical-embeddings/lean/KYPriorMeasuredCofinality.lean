import KYPriorActiveCofinality
import KYPriorLiteralRegular

set_option maxHeartbeats 1300000
set_option Elab.async false

/-! The active stages are genuinely cofinal below the actual measured
ordinal, via the relative prior ultrapower, not an ambient measurable
cardinal assumption. -/
namespace KYGroundModel.PriorMeasuredCofinality

open KYForcingNames GroundDischarge GroundHS GroundOrbit
open KaragilaYuan.InternalLos
open UltrapowerSentence
open PriorGroundUltrapower ActualPriorGroundCollapse
open PriorEastonTransport PriorEastonStages PriorEastonAssembly PriorActiveCofinality
open scoped Classical
noncomputable section
universe u
variable {P : Type u} (C : CodedGround P) (M : GroundModelZF C)
local notation "T" => GroundType C
variable {K Ω U : GroundType C}
variable (AC : GroundWellOrdering C) (hΩ : Ω.val=KYFinalRank.ωSet)
variable (hΩK : Ω.val∈K.val) (hU : NormalOn C K U)
local notation "V₁" => liftedGround M AC hΩ hΩK hU
local notation "Z₁" => liftedZF M AC hΩ hΩK hU
local notation "J" => j M AC hΩ hΩK hU
local notation "T₁" => GroundType V₁

def strongWitnessAt {k} (a p β f : Fin k) : Formula k :=
  (internalPowerAt a p).and ((cardAt β).and (bijAt f p β))

theorem literalIndex_strongLimit (hK : K.val.IsOrdinal) (h : StrongLimit C K) :
    StrongLimit V₁ (literalIndexInTarget M AC hΩ hΩK hU hK) := by
  intro a ha
  let a' : T := ⟨a.val,C.transitive ha K.property⟩
  obtain ⟨p,β,f,hp,hβ,hcard,hf⟩ := h a' ha
  have haFixed : J a'=a :=
    Subtype.ext (relativeJ_fixes_below AC hΩ hΩK hU hK a' ha)
  have hβFixed : (J β).val=β.val :=
    relativeJ_fixes_below AC hΩ hΩK hU hK β hβ
  let ρ : Fin 4 → T := ![a',p,β,f]
  let φ := strongWitnessAt (0 : Fin 4) 1 2 3
  have src : realize GroundMem φ ρ := by
    simp only [φ,strongWitnessAt,realize,realize_internalPowerAt C,
      realize_cardAt C (M:=M),realize_bijAt C (M:=M)]
    exact ⟨hp,hcard,hf⟩
  have tgt := (j_elementary M AC hΩ hΩK hU φ ρ).2 src
  simp only [φ,strongWitnessAt,realize,realize_internalPowerAt V₁,
    realize_cardAt V₁ (M:=Z₁),realize_bijAt V₁ (M:=Z₁)] at tgt
  change InternalPower V₁ (J a') (J p) ∧ Cardinal V₁ (J β) ∧ Bij V₁ (J f) (J p) (J β) at tgt
  exact ⟨J p,J β,J f,haFixed ▸ tgt.1,hβFixed.symm ▸ hβ,tgt.2.1,tgt.2.2⟩

theorem literalIndex_inaccessible (hK : Inaccessible C Ω K) :
    Inaccessible V₁ (J Ω) (literalIndexInTarget M AC hΩ hΩK hU hK.2.1.1.1) := by
  have hΩFix : (J Ω).val=Ω.val :=
    relativeJ_fixes_below AC hΩ hΩK hU hK.2.1.1.1 Ω hΩK
  exact ⟨hΩFix.symm ▸ hΩK,literalIndex_regular M AC hΩ hΩK hU hK.2.1,
    literalIndex_strongLimit C M AC hΩ hΩK hU hK.2.1.1.1 hK.2.2⟩

def noInaccessibleAboveAt {k} (b Ω K : Fin k) : Formula k :=
  boundedAll K (Axioms.imp (.mem b.succ 0) (.not (inaccessibleAt Ω.succ 0)))

include M in
theorem realize_noInaccessibleAboveAt {k} (b Ω K : Fin k) (ρ : Fin k → T) :
    realize GroundMem (noInaccessibleAboveAt b Ω K) ρ ↔
      ∀ a : T, a.val∈(ρ K).val → (ρ b).val∈a.val → ¬ Inaccessible C (ρ Ω) a := by
  simp only [noInaccessibleAboveAt,realize_boundedAll C,Axioms.realize_imp,realize,
    realize_inaccessibleAt C (M:=M)]
  rfl

include M AC hΩ hΩK hU in
theorem inaccessible_unbounded_of_relative_measure (hK : Inaccessible C Ω K) :
    ∀ b : T, b.val∈K.val → ∃ a : T,
      a.val∈K.val ∧ b.val∈a.val ∧ Inaccessible C Ω a := by
  intro b hb
  by_contra! h
  let ρ : Fin 3 → T := ![b,Ω,K]
  let φ := noInaccessibleAboveAt (0 : Fin 3) 1 2
  have src := (realize_noInaccessibleAboveAt C M 0 1 2 ρ).mpr h
  have tgt := (realize_noInaccessibleAboveAt V₁ Z₁ 0 1 2 (fun i => J (ρ i))).mp
    ((j_elementary M AC hΩ hΩK hU φ ρ).2 src)
  let κt := literalIndexInTarget M AC hΩ hΩK hU hK.2.1.1.1
  have ht : κt.val∈(J K).val := literal_index_in_j_image AC hΩ hΩK hU hK.2.1.1.1
  have hbFixed := relativeJ_fixes_below (M:=M) AC hΩ hΩK hU hK.2.1.1.1 b hb
  exact tgt κt ht (hbFixed.symm ▸ hb) (literalIndex_inaccessible C M AC hΩ hΩK hU hK)

include M AC hΩ hΩK hU in
theorem active_cofinal_of_relative_measure (hK : Inaccessible C Ω K) {A L R : T}
    (stages : StageData C Ω K A L R) :
    KYFinalRank.UnboundedIn A.val K.val :=
  active_cofinal_from_inaccessible_unbounded C M hΩ hK.2.1.1.1 stages
    (inaccessible_unbounded_of_relative_measure C M AC hΩ hΩK hU hK)

#print axioms literalIndex_inaccessible
#print axioms active_cofinal_of_relative_measure

end
end KYGroundModel.PriorMeasuredCofinality
