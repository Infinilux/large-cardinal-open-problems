import KYPortableOrdinaryPreparation
import KYPortableTrivialCollapseChoice
import KYSyntacticHartogs

/-! Reduction of the exact Q4.2 source-preparation obligation to ZF in
the concrete ordinary collapse. No additional ground large cardinal,
external well-foundedness, or supplied ordinary Choice is required. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTrivial
open FirstOrder InternalLos InternalZF
open KYGroundModel ZFSyntax Q42Theory Q42Composition
open KYGroundModel.CriticalSentenceParts (omegaAt)
open KYGroundModel.GlobalUltrapowerSentence (uncountableCardinalAt)
open KYGroundModel.UltrapowerSentence (normalMeasureAt)
open KYGroundModel.PortableMeasure
open scoped FirstOrder Classical
set_option Elab.async false
set_option maxHeartbeats 1500000
noncomputable section

/-- The exact remaining ordinary set-forcing obligation, restricted to
the preparatory collapse pools of the original Q4.2 argument. -/
def LiteralMeasuredCollapseForcesZF : Prop :=
  ∀ (A : Type) [Countable A] (R : A → A → Prop) (M : WModelOfZF R)
    (K D Q : A), CodedCollapsePool R M K D (power R M K) Q →
    OrdinaryForcesZF R M Q

theorem sourcePreparation_of_literal_collapse_ZF
    (ordinaryZF : LiteralMeasuredCollapseForcesZF) : SourcePreparation := by
  intro A hCount
  let R : A → A → Prop := membershipRelation
  have hSource : A ⊨ mathlibTheory sourceTheory := inferInstance
  have H : RealizesTheory R sourceTheory := (mathlibTheory_models_iff sourceTheory).1 hSource
  obtain ⟨M,hAC,_⟩ := (realizes_source_iff R).1 H
  have hc := (realize_namedChoice R M).1 hAC
  have hNormal := source_realizes_normal R H
  change ∃ Ω K U : A, realize R (omegaAt 2) (![U,K,Ω] : Fin 3 → A) ∧
    realize R (uncountableCardinalAt 1 2) (![U,K,Ω] : Fin 3 → A) ∧
    realize R (normalMeasureAt 1 0) (![U,K,Ω] : Fin 3 → A) at hNormal
  obtain ⟨Ω,K,U,hΩ,hK,hU⟩ := hNormal
  have hΩeq : Ω=InternalOmega.omega R M :=
    (realize_omegaAt_internal R M 2 (![U,K,Ω] : Fin 3 → A)).1 hΩ
  have hKData := (realize_uncountableCardinalAt_internal R M 1 2
    (![U,K,Ω] : Fin 3 → A)).1 hK
  have hOK : R (InternalOmega.omega R M) K := hΩeq ▸ hKData.2.1
  obtain ⟨hMeas,hNorm⟩ := (realize_normal_measure R M 1 0 (![U,K,Ω] : Fin 3 → A)).1 hU
  obtain ⟨bound,D,hD⟩ := exists_coded_successor_cardinal R M hKData.1
  obtain ⟨Q,pool,_⟩ := exists_literal_measured_collapse_closed R M hc D (power R M K)
    hKData.1 hMeas
  exact @ordinary_measured_collapse_prepared A R M Q hCount hc K U D bound pool hMeas hNorm hD hOK
    (@ordinaryZF A hCount R M K D Q pool)
    (fun F hF meet N => ordinary_collapse_realizes_choice R M Q pool F hF meet N hAC)

#print axioms sourcePreparation_of_literal_collapse_ZF
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTrivial
