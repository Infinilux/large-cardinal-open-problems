import KYOriginalHighClosure
import KYOriginalChartHighGeneric
import KYOriginalLowHead
import KYPortablePreparedEastonGeometry

/-! Prepare the original forcing's high generic in the same measurable
ground. The active-stage and regular-cut tables are shared with Q4.2;
the width identity and high-tail closure use the original α-sized rows. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF.PortableGroundUltrapower
open InternalLos InternalSeed KYGroundModel ZFSyntax GroundDischarge GroundHS
open InternalAtomic.PortableEaston
open InternalAtomic.PortableEaston.Original
open PortableCandidate (Certificate diagonalMap diagonal_elementary_native)
open Q42Composition (ActualPrepared)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1500000
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R) {K U : A}
local notation "Tgt" => ChartTarget (K:=K) (U:=U) R
local notation "S" => (FiniteRowTransfer.On (N:=FiniteRowTransfer.Range R K U) R)
variable (C : Certificate R M K U)
local notation "N" => (chartTarget_ZF R M C)
local notation "j" => (diagonalMap R M C)
local notation "ω₀" => InternalOmega.omega R M
local notation "z₀" => InternalOmega.zero R M

theorem prepared_original_owned_high_filter {J : A} (H₀ : ActualPrepared R M K U)
    (G : ActualEastonGeometry R M C) (X : OriginalAction R M G.stages G.cuts)
    (hQ : CodedInjection R M X.Q K J) :
    ∃ T : Tgt, HighPool S N (j X.Q) T (j G.stages) (literalK R M G.seed) ∧
      ∃ H, OwnedForcingFilter R T.val H ∧ R (InternalOmega.zero S N).val H ∧
        ∀ d, CodedDenseSubset S T d → ∃ t, R t H ∧ R t d.val := by
  have elem : Elementary R S j := diagonal_elementary_native R M C
  let k := literalK R M G.seed
  obtain ⟨T,hT⟩ := exists_highPool S N (j X.Q) (j G.stages) k
  have pool := image_literal_condition_pool S N R M j elem (X.pool R M)
  have width := image_widthIdentity S R j elem X.width
  have cut (δ : Tgt) (hd : S δ (j G.cuts)) :
      S (InternalOmega.zero S N) δ ∧
        realize S (PriorEastonStages.regularAt 0) (fun _ : Fin 1 => δ) := by
    have hExact := G.targetExact.cutoffs
    rw [chart_internal_omega_image R M C] at hExact
    exact ⟨hExact.nonzero S N hd,(realize_literalRegular S N 0 _).2
      ((hExact δ).1 hd).2.2⟩
  have active (a : Tgt) (ha : S a (j G.stages)) :
      S (InternalOmega.zero S N) a ∧
        realize S (PriorEastonStages.regularAt 0) (fun _ : Fin 1 => a) ∧ CodedStrongLimit S N a := by
    have act : realize S (PriorEastonStages.activeAt (1 : Fin 2) 0)
        (![a,j ω₀] : Fin 2 → Tgt) := ((G.targetExact.stages a).1 ha).2
    obtain ⟨hw,hI,hL⟩ := literal_active_geometry S N act
    have hZero : S (InternalOmega.zero S N) (j ω₀) := by
      rw [chart_internal_omega_image R M C]
      exact (InternalOmega.omega_inductive S N).1
    have hh : LiteralRegular S N a := (realize_literalRegular S N 0 (![a,j ω₀] : Fin 2 → Tgt)).1 act.1.2.1
    exact ⟨hI.1.1 _ _ hZero hw,(realize_literalRegular S N 0 _).2 hh,hL⟩
  have hZeroCut (a : Tgt) (ha : S a (j G.stages)) :
      ∃ L, FiniteRowTransfer.Edge S (j X.L) a L ∧ S (InternalOmega.zero S N) L :=
    ⟨a,(width a a).2 ⟨ha,rfl⟩,(active a ha).1⟩
  have h0 : S (InternalOmega.zero S N) T :=
    (hT _).2 ⟨(pool_top S N pool (fun δ hδ => (cut δ hδ).1) hZeroCut).1,
      fun α _ h => by
        obtain ⟨v,hv⟩ := h
        exact (InternalOmega.not_mem_zero S N _ hv).elim⟩
  exact ⟨T,hT,source_owned_original_high_filter R M C H₀.choice H₀.complete H₀.initial H₀.omega_mem
    H₀.normal H₀.gch rfl hT h0 (fun _ _ hΘ =>
      original_high_easton_prefix_closed S N (chart_target_choice R M C H₀.choice)
        pool hT hΘ width cut active) hQ⟩

#print axioms prepared_original_owned_high_filter
end KaragilaYuan.SyntacticForcingModel.InternalZF.PortableGroundUltrapower
