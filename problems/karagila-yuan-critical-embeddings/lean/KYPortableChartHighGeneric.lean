import KYPortableChartHighClosureTransport
import KYPortableTailGenericSections
import KYPortableTailChartDecode
import KYSyntacticCollapseReady

/-! Produce the same actual old high-tail filter needed by the
Karagila–Yuan lift. The target's all-dense pool is formed internally;
an old local-GCH Θ enumeration is built using the literal chart
decoders; and the strict internal descending recursion yields H. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF.PortableGroundUltrapower

open InternalLos KYGroundModel ZFSyntax GroundDischarge GroundHS
open InternalAtomic.PortableEaston (Pool HighPool CodedStrongLimit actual_high_easton_prefix_closed
  realize_internal_power)
open PortableCandidate (Certificate diagonalMap diagonal_elementary_native)
open KYGroundModel.PortableMeasure (NamedChoice realize_namedChoice)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1700000
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R) {K U : A}
local notation "Tgt" => ChartTarget (K:=K) (U:=U) R
local notation "S" => (FiniteRowTransfer.On (N:=FiniteRowTransfer.Range R K U) R)
variable (C : Certificate R M K U)
local notation "N" => (chartTarget_ZF R M C)
local notation "j" => (diagonalMap R M C)

theorem chart_target_choice (AC : NamedChoice R M) : NamedChoice S N := by
  have h := (diagonal_elementary_native R M C _ Axioms.emptyEnv).2
    ((realize_namedChoice R M).2 AC)
  have e : j ∘ Axioms.emptyEnv = Axioms.emptyEnv :=
    funext (fun i => i.elim0)
  rw [e] at h
  exact (realize_namedChoice S N).1 h

theorem chart_diagonal_power (Q : A) : j (power R M Q) = power S N (j Q) := by
  let φ : Formula 2 := PriorEastonStages.internalPowerAt 0 1
  have h := (diagonal_elementary_native R M C φ ![Q,power R M Q]).2
    ((realize_internal_power R M 0 1 ![Q,power R M Q]).2 rfl)
  exact (realize_internal_power S N 0 1 _).1 h

theorem source_owned_chart_high_filter {I Θ W Q J Sq G : A} {Θt T anchor : Tgt}
    (AC : NamedChoice R M) (seed : ChartIdentitySeed R M (K:=K) (U:=U) I)
    (hFix : ∀ x, R x K → (j x).val=x)
    (hΘ : CodedSuccessorCard R M W K Θ) (hΘt : Θt.val=Θ)
    (hSub : sub S T (j Q)) (hAnchor : S anchor T)
    (hQ : CodedInjection R M Q K J) (hSq : CodedInjection R M (product R M K K) K Sq)
    (hG : CodedBijection R M Θ (power R M K) G)
    (hClosed : CodedPrefixClosure S N Θt T) :
    ∃ H, OwnedForcingFilter R T.val H ∧ R anchor.val H ∧
      ∀ d, CodedDenseSubset S T d → ∃ t, R t H ∧ R t d.val := by
  let inc := chartTarget_inclusion R M (K:=K) (U:=U)
  obtain ⟨D,hD⟩ := exists_all_coded_dense_subsets S N T
  have hT : S T D := (hD T).2 ⟨(fun _ h => h),fun p hp => ⟨p,hp,hp,fun _ h => h⟩⟩
  have hCover : sub R D.val (j (power R M Q)).val := by
    intro d hd
    obtain ⟨d',hd',rfl⟩ := inc.lift_member D d hd
    have hSub' : sub S d' (j Q) := fun x hx => hSub x (((hD d').1 hd').1 x hx)
    have hPow : S d' (power S N (j Q)) := (mem_power S N _ _).2 hSub'
    have hLit : S d' (j (power R M Q)) := (chart_diagonal_power R M C Q).symm ▸ hPow
    exact hLit
  obtain ⟨B,E,hB,hE⟩ := coded_subsetFunction_enumeration_of_GCH R M hQ hSq hG
  obtain ⟨F,hF⟩ := chart_decode_old_enumeration R M K C hB hE hCover hT
  have hOld := chart_source_prefixClosure R M C AC seed hFix hΘ hΘt hClosed
  obtain ⟨L,hWF,hLin⟩ := coded_wellOrder_of_namedChoice R M AC T.val
  exact source_owned_H_meets_target R S M inc hD hΘ.2.1.1 ⟨K,hΘ.2.2.1⟩ hAnchor
    hWF hLin hOld hF.toFunctionCode hF.onto

/-- Exact high-only Easton instantiation: no high-closure or dense
enumeration hypotheses beyond the actual stage tables and size bound
already used by the paper. -/
theorem source_owned_actual_high_easton_filter {I Θ W Q J Sq G : A}
    {Θt ΘBound D Ω Ctab Bit Cuts T anchor : Tgt}
    (AC : NamedChoice R M) (seed : ChartIdentitySeed R M (K:=K) (U:=U) I)
    (hFix : ∀ x, R x K → (j x).val=x)
    (hΘ : CodedSuccessorCard R M W K Θ) (hΘeq : Θt.val=Θ)
    (hΘt : CodedSuccessorCard S N ΘBound (literalK R M seed) Θt)
    (pool : Pool S N (j Q) D Ω Ctab Bit Cuts)
    (hHigh : HighPool S N (j Q) T D (literalK R M seed))
    (hAnchor : S anchor T)
    (hCuts : ∀ d, S d Cuts → S (InternalOmega.zero S N) d ∧
      realize S (PriorEastonStages.regularAt 0) (fun _ : Fin 1 => d))
    (hStage : ∀ a, S a D → CodedInitial S N a ∧ S (InternalOmega.omega S N) a ∧ CodedStrongLimit S N a)
    (hNext : ∀ a, S a D → ∃ L V, FiniteRowTransfer.Edge S Ctab a L ∧
      (∀ L', FiniteRowTransfer.Edge S Ctab a L' → L'=L) ∧ CodedSuccessorCard S N V a L)
    (hQ : CodedInjection R M Q K J) (hSq : CodedInjection R M (product R M K K) K Sq)
    (hG : CodedBijection R M Θ (power R M K) G) :
    ∃ H, OwnedForcingFilter R T.val H ∧ R anchor.val H ∧
      ∀ d, CodedDenseSubset S T d → ∃ t, R t H ∧ R t d.val :=
  source_owned_chart_high_filter R M C AC seed hFix hΘ hΘeq (fun p hp => ((hHigh p).1 hp).1)
    hAnchor hQ hSq hG
    (actual_high_easton_prefix_closed S N (chart_target_choice R M C AC) pool hHigh hΘt hCuts hStage hNext)

#print axioms source_owned_chart_high_filter
#print axioms source_owned_actual_high_easton_filter
end KaragilaYuan.SyntacticForcingModel.InternalZF.PortableGroundUltrapower
