import KYPortablePreparedHighGeneric
import KYPortableLiteralSourceGeometry
import KYPortableSourceEastonSize
import KYSyntacticPreparedEndpoint

/-! Exact transfer of the actual source Easton stage, regular-cut and
successor tables to the very same normal chart target. In particular
the high generic can use the literal image of src.Q, not a rebuilt or
supplied poset having merely the same abstract order. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF.PortableGroundUltrapower

open InternalLos KYGroundModel ZFSyntax GroundDischarge GroundHS
open InternalAtomic.PortableEaston
open PortableCandidate (Certificate diagonalMap diagonal_elementary_native)
open KYGroundModel.PortableMeasure (NamedChoice CompleteMeasure PressesDown)
open KYGroundModel.UltrapowerSentence (boundedAll)
open KYGroundModel.CriticalSentenceParts (omegaAt)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1450000
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R) {K U : A}
local notation "Tgt" => ChartTarget (K:=K) (U:=U) R
local notation "S" => (FiniteRowTransfer.On (N:=FiniteRowTransfer.Range R K U) R)
variable (C : Certificate R M K U)
local notation "N" => (chartTarget_ZF R M C)
local notation "j" => (diagonalMap R M C)
local notation "ω₀" => (InternalOmega.omega R M)
local notation "bit₀" => (upair R M (InternalOmega.zero R M) (InternalOmega.succ R M (InternalOmega.zero R M)))

theorem chart_internal_omega_image : j ω₀ = InternalOmega.omega S N := by
  have h := (diagonal_elementary_native R M C (omegaAt (0 : Fin 1)) (fun _ => ω₀)).2
    ((realize_omegaAt_internal R M 0 (fun _ => ω₀)).2 rfl)
  exact (realize_omegaAt_internal S N 0 _).1 h

private def stagePackAt {n} (D Ω : Fin n) : Formula n :=
  boundedAll D (PriorEastonStages.activeAt Ω.succ 0)

private def cutsPackAt {n} (D Ω : Fin n) : Formula n :=
  boundedAll D (PriorEastonStages.cutoffAt Ω.succ 0)

private def successorPackAt {n} (D CT K : Fin n) : Formula n :=
  boundedAll D (.ex ((pairMemAt CT.succ.succ 1 0).and
    ((PriorEastonStages.succCardAt K.succ.succ 1 0).and
      (Axioms.all (Axioms.imp (pairMemAt CT.succ.succ.succ 2 0) (.eq 0 1))))))

private theorem realize_successorPackAt {n} (D CT K : Fin n) (ρ : Fin n → A) :
    realize R (successorPackAt D CT K) ρ ↔ ∀ a, R a (ρ D) → ∃ L,
      FiniteRowTransfer.Edge R (ρ CT) a L ∧ CodedSuccessorCard R M (ρ K) a L ∧
      ∀ L', FiniteRowTransfer.Edge R (ρ CT) a L' → L'=L := by
  simp only [successorPackAt,realize_model_boundedAll R,realize,
    FiniteRowTransfer.realize_edge R,realize_succCardAt_internal R M,
    Axioms.realize_all,Axioms.realize_imp]
  rfl

structure ChartEastonTables (Q D Ω CT Bit Cuts : Tgt) : Prop where
  pool : Pool S N Q D Ω CT Bit Cuts
  cuts : ∀ d, S d Cuts → S (InternalOmega.zero S N) d ∧
    realize S (PriorEastonStages.regularAt 0) (fun _ : Fin 1 => d)
  stage : ∀ a, S a D → CodedInitial S N a ∧ S (InternalOmega.omega S N) a ∧ CodedStrongLimit S N a
  next : ∀ a, S a D → ∃ L V, FiniteRowTransfer.Edge S CT a L ∧
    (∀ L', FiniteRowTransfer.Edge S CT a L' → L'=L) ∧ CodedSuccessorCard S N V a L

theorem literal_source_easton_chart_tables {D CT Cuts : A} (src : ActualSource R M D CT Cuts K)
    (hCuts : ExactRegularCutoffs R M ω₀ K Cuts)
    (active : ∀ a, R a D → realize R (PriorEastonStages.activeAt 1 0) ![a,ω₀])
    (hNext : ∀ a L, FiniteRowTransfer.Edge R CT a L → CodedSuccessorCard R M K a L) :
    ChartEastonTables R M C (j src.Q) (j D) (j ω₀) (j CT) (j bit₀) (j Cuts) := by
  have hPoolR := (realize_pool R M 0 1 2 3 4 5 ![src.Q,D,ω₀,CT,bit₀,Cuts]).2 src.conditions
  have hPoolT := (diagonal_elementary_native R M C (PriorEastonConditions.poolAt 0 1 2 3 4 5)
    ![src.Q,D,ω₀,CT,bit₀,Cuts]).2 hPoolR
  refine ⟨(realize_pool S N 0 1 2 3 4 5 _).1 hPoolT,?_,?_,?_⟩
  · have hC : realize R (cutsPackAt 0 1) ![Cuts,ω₀] := by
      apply (realize_model_boundedAll R _ _ _).2
      intro d hd
      exact (realize_literalCutoff R M 2 0 (extend d ![Cuts,ω₀])).2 ((hCuts d).1 hd).2
    have hT := (diagonal_elementary_native R M C (cutsPackAt 0 1) ![Cuts,ω₀]).2 hC
    intro d hd
    have hd' := (realize_model_boundedAll S _ _ _).1 hT d hd
    have ⟨hHalf,hReg⟩ := (realize_literalCutoff S N 2 0 _).1 hd'
    have hReg' : LiteralRegular S N d := hReg
    have hHalf' : j ω₀=d ∨ S (j ω₀) d := hHalf
    have hz : S (InternalOmega.zero S N) (j ω₀) := by
      rw [chart_internal_omega_image R M C]
      exact (InternalOmega.omega_inductive S N).1
    refine ⟨?_,(realize_literalRegular S N 0 (fun _ => d)).2 hReg'⟩
    rcases hHalf' with e | h
    · exact e ▸ hz
    · exact hReg'.1.1.1 _ _ hz h
  · have hA : realize R (stagePackAt 0 1) ![D,ω₀] := by
      apply (realize_model_boundedAll R _ _ _).2
      intro a ha
      exact active a ha
    have hT := (diagonal_elementary_native R M C (stagePackAt 0 1) ![D,ω₀]).2 hA
    intro a ha
    have ht := (realize_model_boundedAll S _ _ _).1 hT a ha
    have h : realize S (PriorEastonStages.activeAt 1 0) ![a,j ω₀] := ht
    obtain ⟨hω,hI,hStrong⟩ := literal_active_geometry S N h
    rw [chart_internal_omega_image R M C] at hω
    exact ⟨hI,hω,hStrong⟩
  · have hNextR : realize R (successorPackAt 0 1 2) ![D,CT,K] := by
      apply (realize_successorPackAt R M 0 1 2 _).2
      intro a ha
      obtain ⟨L,he⟩ := src.geometry.cutoffs.total a ha
      exact ⟨L,he,hNext a L he,fun L' he' => src.geometry.cutoffs.functional a L' L he' he⟩
    have hT := (diagonal_elementary_native R M C (successorPackAt 0 1 2) ![D,CT,K]).2 hNextR
    intro a ha
    obtain ⟨L,he,hs,hUnique⟩ := (realize_successorPackAt S N 0 1 2 _).1 hT a ha
    exact ⟨L,j K,he,hUnique,hs⟩

#print axioms literal_source_easton_chart_tables
end KaragilaYuan.SyntacticForcingModel.InternalZF.PortableGroundUltrapower
