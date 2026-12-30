import KYPortableTailShortRanges
import KYPortableActualChartSeed
import KYSyntacticSuccessorAgreement
import KYSyntacticInaccessibleReflection
import KYPortableMeasuredInaccessible

/-! Literal small-cut agreement for the actual normal ground ultrapower
of an arbitrary ZFC model (including externally non-well-founded models). -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF.PortableGroundUltrapower
open InternalLos KYGroundModel GroundDischarge GroundHS ZFSyntax
open KYGroundModel.PortableMeasure (CompleteMeasure PressesDown NamedChoice)
open PriorEastonStages (inaccessibleAt)
open InternalAtomic.PortableEaston (realizes_measured_inaccessible)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 570000

universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R) {K U : A}
variable (C : PortableCandidate.Certificate R M K U)
local notation "Tgt" => ChartTarget (K:=K) (U:=U) R
local notation "S" => (FiniteRowTransfer.On (N:=FiniteRowTransfer.Range R K U) R)
local notation "e" => chartTarget_inclusion R M (K:=K) (U:=U)
local notation "N" => chartTarget_ZF R M C
local notation "j" => PortableCandidate.diagonalMap R M C

theorem chart_owns_small_cut {I : A} (AC : NamedChoice R M)
    (seed : ChartIdentitySeed R M (K:=K) (U:=U) I)
    (hFix : ∀ x, R x K → (j x).val=x) :
    ∀ X : A, (∀ p, R p X → ∃ z : Tgt, (e).map z=p) →
      (∃ F, CodedInjection R M X ((e).map (literalK R M seed)) F) → ∃ z : Tgt, (e).map z=X := by
  intro X hPts hSmall
  obtain ⟨F,hF⟩ := hSmall
  have hIn (p : A) (hp : R p X) : FiniteRowTransfer.Range R K U p := by
    obtain ⟨z,hz⟩ := hPts p hp
    exact hz ▸ z.property
  have hX := chart_contains_old_small_set R M C AC seed hFix hF hIn
  exact ⟨⟨X,hX⟩,rfl⟩

theorem chart_literal_successor_cardinal {I Θ b : A}
    (AC : NamedChoice R M) (seed : ChartIdentitySeed R M (K:=K) (U:=U) I)
    (hFix : ∀ x, R x K → (j x).val=x)
    (hΘ : CodedSuccessorCard R M b K Θ) :
    ∃ b' Θ' : Tgt, CodedSuccessorCard S N b' (literalK R M seed) Θ' ∧ Θ'.val=Θ :=
  EndExtension.codedSuccessorCard_identified S N R e M hΘ
    (chart_owns_small_cut R M C AC seed hFix)

theorem chart_literal_inaccessible {I Ω : A}
    (AC : NamedChoice R M) (seed : ChartIdentitySeed R M (K:=K) (U:=U) I)
    (hFix : ∀ x, R x K → (j x).val=x)
    (hOld : realize R (inaccessibleAt (0 : Fin 2) 1) ![Ω,K]) :
    realize S (inaccessibleAt (0 : Fin 2) 1) ![j Ω,literalK R M seed] := by
  apply EndExtension.inaccessibleAt_reflect_of_small_sets S N R e M
  · change realize R (inaccessibleAt (0 : Fin 2) 1) ![(j Ω).val,K]
    rw [hFix Ω hOld.1]
    exact hOld
  · exact chart_owns_small_cut R M C AC seed hFix

theorem actual_chart_measured_cut (AC : NamedChoice R M)
    (hU : CompleteMeasure R M K U) (hK : CodedInitial R M K)
    (hω : R (InternalOmega.omega R M) K) (hN : PressesDown R M K U)
    {Θ b : A} (hΘ : CodedSuccessorCard R M b K Θ) :
    ∃ I, ∃ seed : ChartIdentitySeed R M (K:=K) (U:=U) I,
      S (literalK R M seed) (j K) ∧
      (∀ x, R x K → (j x).val=x) ∧
      realize S (inaccessibleAt (0 : Fin 2) 1) ![j (InternalOmega.omega R M),literalK R M seed] ∧
      ∃ b' Θ' : Tgt, CodedSuccessorCard S N b' (literalK R M seed) Θ' ∧ Θ'.val=Θ := by
  obtain ⟨I,seed⟩ := exists_actual_chart_identity_seed R M hU C hK hω hN
  have fix := actual_diagonal_literal_below R M hU C hK.1
  exact ⟨I,seed,actual_diagonal_moves_index R M hU C hK hω hN,fix,
    chart_literal_inaccessible R M C AC seed fix (realizes_measured_inaccessible R M hU hK AC hω),
    chart_literal_successor_cardinal R M C AC seed fix hΘ⟩

#print axioms chart_owns_small_cut
#print axioms chart_literal_successor_cardinal
#print axioms chart_literal_inaccessible
#print axioms actual_chart_measured_cut
end KaragilaYuan.SyntacticForcingModel.InternalZF.PortableGroundUltrapower
