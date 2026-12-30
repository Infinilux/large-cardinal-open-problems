import KYPortableActualSourceHighGeneric
import KYPortableActualHeadOwnership

/-! The very same given source head filter and one genuinely
source-owned H meet every dense subset of the literal target head ×
high product. The factor-isomorphism then reindexes this same
product, rather than introducing another high generic. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF.PortableGroundUltrapower

open InternalLos KYGroundModel ZFSyntax GroundDischarge GroundHS
open InternalAtomic.PortableEaston
open PortableCandidate (Certificate diagonalMap)
open KYGroundModel.PortableMeasure (NamedChoice CompleteMeasure PressesDown)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1250000
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R) {K U : A}
local notation "Tgt" => ChartTarget (K:=K) (U:=U) R
local notation "S" => (FiniteRowTransfer.On (N:=FiniteRowTransfer.Range R K U) R)
variable (C : Certificate R M K U)
local notation "N" => (chartTarget_ZF R M C)
local notation "j" => (diagonalMap R M C)
local notation "ω₀" => (InternalOmega.omega R M)

theorem actual_same_head_and_owned_high_meet_product {D CT Cuts : A}
    (src : ActualSource R M D CT Cuts K)
    (AC : NamedChoice R M) (hU : CompleteMeasure R M K U) (hNormal : PressesDown R M K U)
    (hGCH : realize R (Q42Theory.localGCHAt 0) (fun _ : Fin 1 => K))
    (hCuts : ExactRegularCutoffs R M ω₀ K Cuts)
    (active : ∀ a, R a D → realize R (PriorEastonStages.activeAt 1 0) ![a,ω₀])
    (hNext : ∀ a L, FiniteRowTransfer.Edge R CT a L → CodedSuccessorCard R M K a L)
    (F : Set A) (headMeet : ∀ d, CodedDenseSubset R src.Q d → ∃ p, p∈F ∧ R p d) :
    ∃ k P T : Tgt, k.val=K ∧ P.val=src.Q ∧ HighPool S N (j src.Q) T (j D) k ∧
      ∃ H, OwnedForcingFilter R T.val H ∧ R (InternalOmega.zero S N).val H ∧
        (∀ d, CodedDenseSubset S T d → ∃ t, R t H ∧ R t d.val) ∧
        ∀ d, CodedProductDense S N P T d → ∃ p∈F, ∃ t,
          R p src.Q ∧ R t H ∧ R t T.val ∧ R (pair R M p t) d.val := by
  obtain ⟨k,T,hk,hT,H,hH,hTop,hMeet⟩ :=
    actual_source_owned_normal_easton_high_generic R M C src AC hU hNormal hGCH hCuts active hNext
  obtain ⟨I,seed⟩ := exists_actual_chart_identity_seed R M hU C src.geometry.kappaInitial
    src.geometry.omegaKappa hNormal
  have hFix := actual_diagonal_literal_below R M hU C src.geometry.kappaInitial.1
  have hκ := realizes_measured_inaccessible R M hU src.geometry.kappaInitial AC src.geometry.omegaKappa
  have hStrong := strongLimit_of_formula R M 1 ![ω₀,K] hκ.2.2
  have hP := actual_source_chart_contains_old_condition_pool R M C src AC hU hStrong seed hFix
  let P : Tgt := ⟨src.Q,hP⟩
  let inc := chartTarget_inclusion R M (K:=K) (U:=U)
  refine ⟨k,P,T,hk,rfl,hT,H,hH,hTop,hMeet,?_⟩
  intro d hd
  exact head_tail_meet_target_dense R S M N inc hd H hH hMeet F headMeet

#print axioms actual_same_head_and_owned_high_meet_product
end KaragilaYuan.SyntacticForcingModel.InternalZF.PortableGroundUltrapower
