import KYPortableQ42Prepared
import KYPortableMeasuredInaccessible
import KYPortablePreparedHighGeneric

/-! Read the original prepared sentence once and keep the same measured
cardinal, normal measure, and local GCH together to the concrete
semantic construction. No further global GCH or choice is asserted. -/
namespace KYGroundModel.Q42Composition
open FirstOrder KaragilaYuan.InternalLos ZFSyntax Q42Theory Q42Deduction
open KaragilaYuan.SyntacticForcingModel
open KaragilaYuan.SyntacticForcingModel.InternalZF
open KaragilaYuan.SyntacticForcingModel.InternalZF.PortableGroundUltrapower
open KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston
open KYGroundModel.PortableMeasure
open KYGroundModel.CriticalSentenceParts (omegaAt)
open KYGroundModel.UltrapowerSentence (normalMeasureAt)
open KYGroundModel.GlobalUltrapowerSentence (uncountableCardinalAt)
open KYGroundModel.PriorEastonStages (inaccessibleAt)
open scoped FirstOrder Classical
set_option Elab.async false
set_option maxHeartbeats 1800000
universe u
variable {A : Type u} (R : A → A → Prop)

structure ActualPrepared (M : WModelOfZF R) (K U : A) : Prop where
  choice : NamedChoice R M
  initial : CodedInitial R M K
  omega_mem : R (InternalOmega.omega R M) K
  complete : CompleteMeasure R M K U
  normal : PressesDown R M K U
  gch : realize R (localGCHAt 0) (fun _ : Fin 1 => K)

theorem actual_prepared_of_model (H : RealizesTheory R preparedTheory) :
    ∃ (M : WModelOfZF R) (K U : A), ActualPrepared R M K U := by
  obtain ⟨M,ac,h⟩ := (realizes_prepared_iff R).1 H
  obtain ⟨Ω,K,U,hΩ,hK,hN,hGCH⟩ := h
  have hΩeq := (realize_omegaAt_internal R M 2 (![U,K,Ω] : Fin 3 → A)).1 hΩ
  have hs := (realize_uncountableCardinalAt_internal R M 1 2 (![U,K,Ω] : Fin 3 → A)).1 hK
  obtain ⟨m,n⟩ := (realize_normal_measure R M 1 0 (![U,K,Ω] : Fin 3 → A)).1 hN
  have hi : CodedInitial R M K := by
    refine ⟨hs.1,?_⟩
    rintro a ha ⟨F,hF⟩
    obtain ⟨G,hG⟩ := coded_inverse_bijection R M hF
    exact hs.2.2 a ha ⟨G,hG.toCodedInjection⟩
  let idx : Fin 1 → Fin 3 := fun _ => 1
  have er : GroundOrbit.relabel idx (localGCHAt 0) = localGCHAt 1 := rfl
  rw [← er,GroundOrbit.realize_relabel] at hGCH
  exact ⟨M,K,U,(realize_namedChoice R M).1 ac,hi,hΩeq ▸ hs.2.1,m,n,hGCH⟩

theorem ActualPrepared.inaccessible {M : WModelOfZF R} {K U : A}
    (h : ActualPrepared R M K U) :
    realize R (inaccessibleAt (0 : Fin 2) 1) (![InternalOmega.omega R M,K] : Fin 2 → A) :=
  realizes_measured_inaccessible R M h.complete h.initial h.choice h.omega_mem

/-- For a semantic proof using one explicit product generic, the target
model itself suffices; there is no need to add an all-generics hypothesis. -/
theorem relative_Con_of_actual_semantic_construction
    (build : ∀ (T : Type) [Countable T] (r : T → T → Prop)
      (M : WModelOfZF r) (K U : T), ActualPrepared r M K U → Target.IsSatisfiable)
    (h : SyntacticallyConsistent sourceTheory) : SyntacticallyConsistent targetTheory := by
  have hP := prepared_satisfiable_of_source sourcePreparation (Q42Henkin.sourceCompleteness h)
  obtain ⟨T,hT⟩ := countable_model_of_satisfiable Prepared hP
  let r : T → T → Prop := membershipRelation
  have hp : T ⊨ mathlibTheory preparedTheory := inferInstance
  obtain ⟨M,K,U,H⟩ := actual_prepared_of_model r ((mathlibTheory_models_iff _).1 hp)
  exact syntacticCon_of_satisfiable targetTheory (@build T hT r M K U H)

#print axioms actual_prepared_of_model
#print axioms relative_Con_of_actual_semantic_construction
end KYGroundModel.Q42Composition
