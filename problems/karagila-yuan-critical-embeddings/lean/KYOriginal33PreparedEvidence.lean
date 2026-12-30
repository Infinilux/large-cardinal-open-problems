import KYOriginal33PairedEvidence
import KYPortablePreparedEastonGeometry
import KYPortableActualLiteralFactorGeometry
import KYPortableActualSameHeadHigh
import KYPortableNativeImageProductRead
import KYPortableActualPairedEquality
import KYOriginal33Paired

/-! The rank statement on the native uniform-support alternative,
compiled using existing forcing geometry. This uses the weak-looking
negative statement about countable closure but it quantifies every
rank-critical graph. Internal nonstandard Tarski coding is not claimed. -/
namespace KYGroundModel.Q42Composition

open KaragilaYuan.InternalLos
open KaragilaYuan.SyntacticForcingModel
open InternalZF InternalSeed InternalAtomic
open PortableGroundUltrapower PortableCandidate
open PortableEaston PortableTail
open KYGroundModel ZFSyntax Q42Theory Q42Deduction
open FirstOrder
open scoped FirstOrder Classical
attribute [local instance] memOrder
set_option Elab.async false
set_option maxHeartbeats 500000
noncomputable section


theorem native_rank33_from_actual_prepared {A : Type} [Countable A]
    (R : A → A → Prop) (M : WModelOfZF R) (K U : A) (H₀ : ActualPrepared R M K U) :
    ∃ (W : Type) (V : W → W → Prop) (hW : WModelOfZF V) (κ : W), Nonempty (NativeRankLift V hW κ) ∧ Semantic33At V hW κ := by
  let C := actual_ground_candidate_certificate R M H₀.choice H₀.complete H₀.omega_mem
  let S := FiniteRowTransfer.On (N:=FiniteRowTransfer.Range R K U) R
  let N := chartTarget_ZF R M C
  let E := chartTarget_inclusion R M (K:=K) (U:=U)
  let j := diagonalMap R M C
  have elem : Elementary R S j := diagonal_elementary_native R M C
  obtain ⟨G⟩ := exists_actual_easton_geometry R M C H₀
  let X := G.source
  let ω := InternalOmega.omega R M
  let z := InternalOmega.zero R M
  have active (a : A) (ha : R a G.stages) := ((G.sourceExact.stages a).1 ha).2
  have next (a l : A) (he : FiniteRowTransfer.Edge R G.successors a l) :=
    ((G.sourceExact.successors a l).1 he).2
  obtain ⟨k,Tail,kEq,tail,H,hH,hTop,tailMeet⟩ := actual_source_owned_normal_easton_high_generic
    R M C X H₀.choice H₀.complete H₀.normal H₀.gch G.sourceExact.cutoffs active next
  have kLiteral : k=literalK R M G.seed := Subtype.ext kEq
  let Head : ChartTarget (K:=K) (U:=U) R :=
    ⟨X.Q,actual_source_chart_contains_old_condition_pool R M C X H₀.choice H₀.complete
      (strongLimit_of_formula R M 1 ![ω,K] ((H₀.inaccessible R).2.2)) G.seed G.below_fixed⟩
  have headEq : Head.val=X.Q := rfl
  have fixHead := ActualSource.ground_image_fixes_conditions S N R M E j elem X G.below_fixed
  have hStage (a l : ChartTarget (K:=K) (U:=U) R)
      (hL : FiniteRowTransfer.Edge S (j G.successors) a l) :
      ∃ B₀, S (InternalOmega.omega S N) a ∧ CodedInitial S N a ∧
        CodedStrongLimit S N a ∧ CodedSuccessorCard S N B₀ a l := by
    obtain ⟨ha,hL'⟩ := (G.targetExact.successors a l).1 hL
    have hAct : realize S (PriorEastonStages.activeAt (1 : Fin 2) 0)
        (![a,j ω] : Fin 2 → ChartTarget (K:=K) (U:=U) R) := ((G.targetExact.stages a).1 ha).2
    obtain ⟨hω,hI,hStrong⟩ := literal_active_geometry S N hAct
    exact ⟨j K,(chart_internal_omega_image R M C) ▸ hω,hI,hStrong,hL'⟩
  obtain ⟨i,literal,high⟩ := ActualSource.exact_image_order_factor_from_geometry S N R M j elem E X
    Head Tail (literalK R M G.seed) (j X.G) (j ω) (j X.Inc) (j X.Act) rfl headEq
    G.below_fixed fixHead (ActualEastonGeometry.target_cut_lifts R M C G)
    (kLiteral ▸ tail) G.kappa_moves G.kappa_not_stage hStage
    (ActualEastonGeometry.target_cuts_ordinal R M C G)
  obtain ⟨Z⟩ := exists_native_image_product S N R M E (j X.Q) Head Tail (j X.G) (j ω)
    (j X.Inc) (j X.Act) H headEq i literal
  have hHigh := end_high_entries S N R M E Tail high
  have diag := NativeImageProduct.diagonal S N R M E j elem X Z fixHead G.below_fixed hHigh
  let slice := actual_target_slice R M S N E j elem X G.below_fixed Z.projection Z.typed diag
  have sliceRead := actual_target_slice_exact R M S N E j elem X G.below_fixed Z.projection Z.typed diag
  obtain ⟨F,f,_,W,meet⟩ := ActualSource.head_model_exists R M X
  let top : LiteralCond S Tail := ⟨InternalOmega.zero S N,hH.typed _ hTop⟩
  have hEq := actual_paired_eventual_equality R M S N E j X Head Tail headEq i literal
    (Z.outerPresentation R M headEq) (Z.outerLiteral R M headEq) H Z.projection
    (Z.outerProj R M headEq) F hH tailMeet slice sliceRead
  have readAll := NativeImageProduct.paired_projection_read R M S N E j X Head Tail headEq
    i literal H Z

  have bound (a L : A) (he : FiniteRowTransfer.Edge R G.successors a L) : R L K := (next a L he).1
  have result := actual_paired_native_rank33_evidence R M X C Head Tail headEq bound H₀.complete H₀.normal G.seed
    i literal fixHead F f meet W H hH tailMeet top rfl hTop Z.projection Z.typed readAll
    slice sliceRead hEq diag
  exact ⟨_,_,W,_,result⟩

/-- A genuine symmetric model with a model-owned rank witness and no
closed rank-critical target, relative to bare syntactic consistency of
the measurable source, for the external standard-formula interpretation. -/
theorem native_rank33_of_source_consistent (h : SyntacticallyConsistent sourceTheory) :
    ∃ (A : Type) (R : A → A → Prop) (W : WModelOfZF R) (K : A), Nonempty (NativeRankLift R W K) ∧ Semantic33At R W K := by
  have hP := prepared_satisfiable_of_source sourcePreparation (Q42Henkin.sourceCompleteness h)
  obtain ⟨A,hA⟩ := countable_model_of_satisfiable Prepared hP
  let R : A → A → Prop := membershipRelation
  have hp : A ⊨ mathlibTheory preparedTheory := inferInstance
  obtain ⟨M,K,U,H⟩ := actual_prepared_of_model R ((mathlibTheory_models_iff _).1 hp)
  exact @native_rank33_from_actual_prepared A hA R M K U H

#print axioms native_rank33_of_source_consistent
end
end KYGroundModel.Q42Composition
