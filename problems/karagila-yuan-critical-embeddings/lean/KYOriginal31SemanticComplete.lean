import KYOriginal31NativeEvidence
import KYOriginalPreparedProduct

/-! The original literal symmetric Easton construction, for the
external standard-formula interpretation of the rank embedding. -/
namespace KYGroundModel.Q42Composition
open KaragilaYuan.InternalLos
open KaragilaYuan.SyntacticForcingModel
open InternalZF InternalSeed InternalAtomic
open PortableTail PortableGroundUltrapower PortableCandidate PortableEaston.Original
open Q42Theory Q42Deduction FirstOrder ZFSyntax
open scoped FirstOrder Classical
attribute [local instance] memOrder
set_option Elab.async false
set_option maxHeartbeats 3500000
noncomputable section

theorem native_rank31_from_actual_prepared {A : Type} [Countable A]
    (R : A → A → Prop) (M : WModelOfZF R) (K U : A) (H₀ : ActualPrepared R M K U) :
    ∃ (B : Type) (S : B → B → Prop) (W : WModelOfZF S) (k : B),
      Nonempty (NativeRankLift S W k) ∧
      ¬ realize S (OriginalSection3.someMeasureWithChoiceAt (0 : Fin 1)) (fun _ => k) := by
  let C := actual_ground_candidate_certificate R M H₀.choice H₀.complete H₀.omega_mem
  obtain ⟨G⟩ := exists_actual_easton_geometry R M C H₀
  obtain ⟨Y⟩ := exists_prepared_original_system R M C G
  obtain ⟨P₀⟩ := exists_prepared_original_product R M C G Y H₀
  obtain ⟨F,f,W,_,meet⟩ := Y.exists_ZF_source R M
  have below (a : A) (ha : R a G.stages) := ((G.sourceExact.stages a).1 ha).1
  have strictCof := G.strict_source_cofinal R M C H₀
  obtain ⟨k,h⟩ := OriginalPair.actual_paired_native_rank31_evidence R M Y C P₀.Head P₀.Tail P₀.headEq
    H₀.initial H₀.omega_mem below strictCof H₀.complete H₀.normal G.seed
    P₀.i P₀.literal P₀.fixHead F f meet W P₀.H P₀.hH P₀.tailMeet
    (P₀.tailTop R M C G Y) rfl (P₀.tailTop_in R M C G Y)
    P₀.Z.projection P₀.Z.typed (P₀.projectionRead R M C G Y) P₀.slice P₀.sliceRead
    (P₀.pairedEquality R M C G Y F) P₀.diag
  exact ⟨_,_,W,k,h⟩

theorem semantic_rank31_from_actual_prepared {A : Type} [Countable A]
    (R : A → A → Prop) (M : WModelOfZF R) (K U : A) (H₀ : ActualPrepared R M K U) :
    ∃ (B : Type) (S : B → B → Prop) (W : WModelOfZF S) (k : B), Semantic31At S W k := by
  obtain ⟨B,S,W,k,⟨L⟩,neg⟩ := native_rank31_from_actual_prepared R M K U H₀
  exact ⟨B,S,W,k,L.semantic31 neg⟩

theorem semantic_rank31_of_source_consistent (h : SyntacticallyConsistent sourceTheory) :
    ∃ (A : Type) (R : A → A → Prop) (W : WModelOfZF R) (K : A), Semantic31At R W K := by
  have hP := prepared_satisfiable_of_source sourcePreparation (Q42Henkin.sourceCompleteness h)
  obtain ⟨A,hA⟩ := countable_model_of_satisfiable Prepared hP
  let R : A → A → Prop := membershipRelation
  have hp : A ⊨ mathlibTheory preparedTheory := inferInstance
  obtain ⟨M,K,U,H⟩ := actual_prepared_of_model R ((mathlibTheory_models_iff _).1 hp)
  exact @semantic_rank31_from_actual_prepared A hA R M K U H

#print axioms semantic_rank31_of_source_consistent
end
end KYGroundModel.Q42Composition
