import KYPortableChartEastonTables

/-! The ordinary high generic in the exact source geometry from the
paper. All local size/cutoff/closure/enumeration inputs are proved from
the literal source and its actual normal chart. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF.PortableGroundUltrapower

open InternalLos KYGroundModel ZFSyntax GroundDischarge GroundHS
open InternalAtomic.PortableEaston
open PortableCandidate (Certificate diagonalMap)
open KYGroundModel.PortableMeasure (NamedChoice CompleteMeasure PressesDown)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1550000
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R) {K U : A}
local notation "Tgt" => ChartTarget (K:=K) (U:=U) R
local notation "S" => (FiniteRowTransfer.On (N:=FiniteRowTransfer.Range R K U) R)
variable (C : Certificate R M K U)
local notation "N" => (chartTarget_ZF R M C)
local notation "j" => (diagonalMap R M C)
local notation "ω₀" => (InternalOmega.omega R M)

theorem actual_source_owned_normal_easton_high_generic {D CT Cuts : A}
    (src : ActualSource R M D CT Cuts K)
    (AC : NamedChoice R M) (hU : CompleteMeasure R M K U) (hNormal : PressesDown R M K U)
    (hGCH : realize R (Q42Theory.localGCHAt 0) (fun _ : Fin 1 => K))
    (hCuts : ExactRegularCutoffs R M ω₀ K Cuts)
    (active : ∀ a, R a D → realize R (PriorEastonStages.activeAt 1 0) ![a,ω₀])
    (hNext : ∀ a L, FiniteRowTransfer.Edge R CT a L → CodedSuccessorCard R M K a L) :
    ∃ k T : Tgt, k.val=K ∧ HighPool S N (j src.Q) T (j D) k ∧
      ∃ H, OwnedForcingFilter R T.val H ∧ R (InternalOmega.zero S N).val H ∧
        ∀ d, CodedDenseSubset S T d → ∃ t, R t H ∧ R t d.val := by
  obtain ⟨I,seed⟩ := exists_actual_chart_identity_seed R M hU C src.geometry.kappaInitial
    src.geometry.omegaKappa hNormal
  let k := literalK R M seed
  obtain ⟨T,hT⟩ := exists_highPool S N (j src.Q) (j D) k
  have tables := literal_source_easton_chart_tables R M C src hCuts active hNext
  have hZeroCut (a : Tgt) (ha : S a (j D)) :
      ∃ L, FiniteRowTransfer.Edge S (j CT) a L ∧ S (InternalOmega.zero S N) L := by
    obtain ⟨L,V,he,_,hS⟩ := tables.next a ha
    obtain ⟨hCard,hΩ,_⟩ := tables.stage a ha
    have h0a := hCard.1.1 _ _ (InternalOmega.omega_inductive S N).1 hΩ
    exact ⟨L,he,hS.2.1.1.1 _ _ h0a hS.2.2.1⟩
  have h0 : S (InternalOmega.zero S N) T :=
    (hT _).2 ⟨(pool_top S N tables.pool (fun δ hδ => (tables.cuts δ hδ).1) hZeroCut).1,
      fun α _ h => by
        obtain ⟨v,hv⟩ := h
        exact (InternalOmega.not_mem_zero S N _ hv).elim⟩
  have hκ := realizes_measured_inaccessible R M hU src.geometry.kappaInitial AC src.geometry.omegaKappa
  have hStrong := strongLimit_of_formula R M 1 ![ω₀,K] hκ.2.2
  obtain ⟨QI,hQI⟩ := ActualSource.condition_pool_injects_into_measured_cut R M src AC hU hStrong
  obtain ⟨H,hH,hAnchor,hMeet⟩ := source_owned_high_easton_filter_of_prepared_data R M C AC
    hU src.geometry.kappaInitial src.geometry.omegaKappa hNormal hGCH (k:=k) rfl
    tables.pool hT h0 tables.cuts tables.stage tables.next hQI
  exact ⟨k,T,rfl,hT,H,hH,hAnchor,hMeet⟩

#print axioms actual_source_owned_normal_easton_high_generic
end KaragilaYuan.SyntacticForcingModel.InternalZF.PortableGroundUltrapower
