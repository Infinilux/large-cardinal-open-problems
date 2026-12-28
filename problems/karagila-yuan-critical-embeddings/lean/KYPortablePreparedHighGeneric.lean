import KYPortableChartHighGeneric
import KYPortableChartCutAgreement
import KYSyntacticMeasuredSquare

/-! Use the actual normal seed and the identified target κ⁺ in the
high-filter construction. This closes the model-ownership loop without
any externally chosen high generic. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF.PortableGroundUltrapower

open InternalLos KYGroundModel ZFSyntax GroundDischarge GroundHS
open InternalAtomic.PortableEaston (Pool HighPool CodedStrongLimit realize_internal_power)
open PortableCandidate (Certificate diagonalMap)
open KYGroundModel.PortableMeasure (NamedChoice CompleteMeasure PressesDown)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1400000
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R) {K U : A}
local notation "Tgt" => ChartTarget (K:=K) (U:=U) R
local notation "S" => (FiniteRowTransfer.On (N:=FiniteRowTransfer.Range R K U) R)
variable (C : Certificate R M K U)
local notation "N" => (chartTarget_ZF R M C)
local notation "j" => (diagonalMap R M C)

theorem coded_GCH_of_actual_local_formula
    (h : realize R (Q42Theory.localGCHAt 0) (fun _ : Fin 1 => K)) :
    ∃ W Θ G, CodedSuccessorCard R M W K Θ ∧ CodedBijection R M Θ (power R M K) G := by
  simp only [Q42Theory.localGCHAt,realize,realize_succCardAt_internal R M,
    realize_internal_power R M,realize_bijAt_internal R M] at h
  obtain ⟨W,Θ,P,G,hΘ,hP,hG⟩ := h
  exact ⟨W,Θ,G,hΘ,hP ▸ hG⟩

theorem source_owned_high_easton_filter_of_prepared_data {Q J : A}
    {D Ω Ctab Bit Cuts T k anchor : Tgt}
    (AC : NamedChoice R M) (hU : CompleteMeasure R M K U) (hK : CodedInitial R M K)
    (hω : R (InternalOmega.omega R M) K) (hNormal : PressesDown R M K U)
    (hGCH : realize R (Q42Theory.localGCHAt 0) (fun _ : Fin 1 => K))
    (hk : k.val=K) (pool : Pool S N (j Q) D Ω Ctab Bit Cuts)
    (hHigh : HighPool S N (j Q) T D k) (hAnchor : S anchor T)
    (hCuts : ∀ d, S d Cuts → S (InternalOmega.zero S N) d ∧
      realize S (PriorEastonStages.regularAt 0) (fun _ : Fin 1 => d))
    (hStage : ∀ a, S a D → CodedInitial S N a ∧ S (InternalOmega.omega S N) a ∧ CodedStrongLimit S N a)
    (hNext : ∀ a, S a D → ∃ L V, FiniteRowTransfer.Edge S Ctab a L ∧
      (∀ L', FiniteRowTransfer.Edge S Ctab a L' → L'=L) ∧ CodedSuccessorCard S N V a L)
    (hQ : CodedInjection R M Q K J) :
    ∃ H, OwnedForcingFilter R T.val H ∧ R anchor.val H ∧
      ∀ d, CodedDenseSubset S T d → ∃ t, R t H ∧ R t d.val := by
  obtain ⟨W,Θ,G,hΘ,hG⟩ := coded_GCH_of_actual_local_formula R M hGCH
  obtain ⟨I,seed,_,hFix,_,V,Θt,hΘt,hΘeq⟩ := actual_chart_measured_cut R M C AC hU hK hω hNormal hΘ
  have ek : k = literalK R M seed := Subtype.ext hk
  obtain ⟨Sq,hSq⟩ := coded_square_of_completeMeasure R M hU hK.1
  exact source_owned_actual_high_easton_filter R M C AC seed hFix hΘ hΘeq hΘt pool
    (ek ▸ hHigh) hAnchor hCuts hStage hNext hQ hSq hG

#print axioms coded_GCH_of_actual_local_formula
#print axioms source_owned_high_easton_filter_of_prepared_data
end KaragilaYuan.SyntacticForcingModel.InternalZF.PortableGroundUltrapower
