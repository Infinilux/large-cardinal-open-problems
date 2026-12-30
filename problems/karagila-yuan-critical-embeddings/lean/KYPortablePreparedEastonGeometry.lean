import KYPortableExactStageImage
import KYPortableLiteralSourceFromInaccessibles
import KYPortableChartLiteralMahlo
import KYPortableChartEastonTables
import KYPortableInaccessibleReflection
import KYPortablePreparedInputs
import KYPortableGroundUltraCertificate

/-! The same measurable cardinal and normal measure in an arbitrary
Prepared model yield the canonical source and literal chart target
stage data, with no added hypotheses of transitivity or well-foundedness. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF.PortableGroundUltrapower
open InternalLos InternalSeed KYGroundModel GroundDischarge GroundHS ZFSyntax FiniteRowTransfer
open PortableCandidate (Certificate diagonalMap diagonal_elementary_native)
open InternalAtomic.PortableEaston
open Q42Composition (ActualPrepared)
open PriorEastonStages (activeAt mahloAt)
open GroundOrbit (relabel realize_relabel)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1400000
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R) {K U : A}
variable (C : Certificate R M K U)
local notation "Tgt" => ChartTarget (K:=K) (U:=U) R
local notation "S" => (FiniteRowTransfer.On (N:=FiniteRowTransfer.Range R K U) R)
local notation "N" => chartTarget_ZF R M C
local notation "j" => diagonalMap R M C
local notation "ω" => InternalOmega.omega R M
local notation "bit" => (upair R M (InternalOmega.zero R M) (InternalOmega.succ R M (InternalOmega.zero R M)))

structure ActualEastonGeometry where
  identity : A
  seed : ChartIdentitySeed R M (K:=K) (U:=U) identity
  stages : A
  successors : A
  cuts : A
  source : ActualSource R M stages successors cuts K
  sourceExact : ExactStageTables R M ω K stages successors cuts
  targetExact : ExactStageTables S N (j ω) (j K) (j stages) (j successors) (j cuts)
  below_fixed : ∀ x, R x K → (j x).val = x
  kappa_moves : S (literalK R M seed) (j K)
  kappa_inaccessible : IsInaccessible S (j ω) (literalK R M seed)
  kappa_cut : S (literalK R M seed) (j cuts)
  kappa_not_stage : ¬ S (literalK R M seed) (j stages)

variable (G : ActualEastonGeometry R M C)
include G in
theorem ActualEastonGeometry.chart_tables :
    ChartEastonTables R M C (j G.source.Q) (j G.stages) (j ω) (j G.successors) (j bit) (j G.cuts) :=
  literal_source_easton_chart_tables R M C G.source G.sourceExact.cutoffs
    (fun a ha => ((G.sourceExact.stages a).1 ha).2)
    (fun a b h => ((G.sourceExact.successors a b).1 h).2)

include G in
theorem ActualEastonGeometry.target_kappa_ordinal :
    CodedOrdinal S (literalK R M G.seed) :=
  (inaccessible_initial S N G.kappa_inaccessible).2.1.1

include G in
theorem ActualEastonGeometry.target_top_ordinal : CodedOrdinal S (j K) :=
  (inaccessible_initial S N G.targetExact.inaccessible).2.1.1

include G in
theorem ActualEastonGeometry.target_cuts_ordinal (δ : Tgt) (hδ : S δ (j G.cuts)) :
    CodedOrdinal S δ :=
  G.targetExact.cutoffs.ordinal S N hδ

include G in
theorem ActualEastonGeometry.target_cut_lifts :
    ∀ δ, R δ G.cuts → ∃ t : Tgt, S t (j G.cuts) ∧ t.val = δ := by
  intro δ hδ
  rcases ((G.sourceExact.cutoffs δ).1 hδ).1 with hLt | e
  · have he := diagonal_elementary_native R M C (Formula.mem 0 1) (![δ,G.cuts] : Fin 2 → A)
    change (S (j δ) (j G.cuts) ↔ R δ G.cuts) at he
    exact ⟨j δ,he.2 hδ,G.below_fixed δ hLt⟩
  · exact ⟨literalK R M G.seed,G.kappa_cut,e.symm⟩

theorem exists_actual_easton_geometry (H : ActualPrepared R M K U) :
    Nonempty (ActualEastonGeometry R M C) := by
  obtain ⟨I,seed⟩ := exists_actual_chart_identity_seed R M H.complete C H.initial H.omega_mem H.normal
  let k := literalK R M seed
  have hMove : S k (j K) := actual_diagonal_moves_index R M H.complete C H.initial H.omega_mem H.normal
  have fix := actual_diagonal_literal_below R M H.complete C H.initial.1
  have hSource : IsInaccessible R ω K := Q42Composition.ActualPrepared.inaccessible R H
  have hTarget : IsInaccessible S (j ω) k := chart_literal_inaccessible R M C H.choice seed fix hSource
  have hBelow (x : A) (hx : R x K) : S (j x) k := by
    change R (j x).val K
    rwa [fix x hx]
  have hElem : Elementary R S j := diagonal_elementary_native R M C
  have unc := source_inaccessibles_cofinal_of_target R S j hElem hMove hTarget hBelow
  obtain ⟨D,CT,Cuts,⟨src⟩,hD,hCT,hCuts⟩ := exists_literal_source_from_unbounded_inaccessibles R M hSource unc
  let old : ExactStageTables R M ω K D CT Cuts := ⟨hSource,hD,src.geometry.cofinal,hCT,hCuts⟩
  have new : ExactStageTables S N (j ω) (j K) (j D) (j CT) (j Cuts) := exact_stage_tables_image R M S N j hElem src.geometry.cutoffs old
  have hInactive : ¬ realize S (activeAt 1 0) (![k,j ω] : Fin 2 → Tgt) := by
    intro h
    let sw : Fin 2 → Fin 2 := ![1,0]
    have eCode : relabel sw (activeAt 1 0) = activeAt 0 1 := rfl
    have eEnv : (![j ω,k] : Fin 2 → Tgt) ∘ sw = (![k,j ω] : Fin 2 → Tgt) := by
      funext i
      fin_cases i <;> rfl
    have h' : realize S (activeAt 0 1) (![j ω,k] : Fin 2 → Tgt) := by
      rw [← eCode,realize_relabel,eEnv]
      exact h
    exact actual_chart_literal_not_active R M C H.choice H.complete H.initial H.omega_mem H.normal seed h'
  obtain ⟨hCut,hNotStage⟩ := new.critical_cut_not_active S N hMove hTarget hInactive
  exact ⟨⟨I,seed,D,CT,Cuts,src,old,new,fix,hMove,hTarget,hCut,hNotStage⟩⟩

/-- Read Prepared's original sentence and construct the real chart
certificate and geometry for those exact same witnesses. -/
theorem exists_prepared_easton_geometry (H : Q42Theory.RealizesTheory R Q42Theory.preparedTheory) :
    ∃ (M : WModelOfZF R) (K U : A), ∃ H : ActualPrepared R M K U,
      Nonempty (ActualEastonGeometry R M
        (actual_ground_candidate_certificate R M H.choice H.complete H.omega_mem)) := by
  obtain ⟨M,K,U,H⟩ := Q42Composition.actual_prepared_of_model R H
  exact ⟨M,K,U,H,exists_actual_easton_geometry R M _ H⟩

#print axioms ActualEastonGeometry.target_cut_lifts
#print axioms exists_actual_easton_geometry
#print axioms exists_prepared_easton_geometry
end KaragilaYuan.SyntacticForcingModel.InternalZF.PortableGroundUltrapower

