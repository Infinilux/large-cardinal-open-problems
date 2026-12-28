import KYOriginalLowHead
import KYPortableExactStageImage
import KYPortablePreparedInputs
import KYPortableSourceEastonSize

/-! The original Easton forcing is small at the measurable cut. We use
only its own bounded tuple conditions, not the Q4.2 successor-width pool. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF.PortableGroundUltrapower
open InternalLos InternalSeed KYGroundModel ZFSyntax GroundDischarge GroundHS
open InternalAtomic.PortableEaston
open InternalAtomic.PortableEaston.Original
open InternalAtomic.PortableCohen (internal_initial_succ_closed)
open Q42Composition (ActualPrepared)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1500000
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R) {K U : A}
local notation "ω₀" => InternalOmega.omega R M

theorem original_source_injects_into_measured_cut {D CT Cuts : A}
    (H₀ : ActualPrepared R M K U)
    (E : ExactStageTables R M ω₀ K D CT Cuts) (X : OriginalAction R M D Cuts) :
    ∃ J, CodedInjection R M X.Q K J := by
  have hκ := H₀.initial.1
  have hStrong := (inaccessible_initial R M E.inaccessible).2.2
  have hCofinal (s : A) (hs : R s K) : ∃ a, R a D ∧ R s a := by
    let t := InternalOmega.succ R M s
    have hst : R s t := (InternalOmega.mem_succ R M s s).2 (.inl rfl)
    have ht : R t K := internal_initial_succ_closed R M H₀.initial H₀.omega_mem hs
    obtain ⟨a,ha,ha'⟩ := E.cofinal t ht
    exact ⟨a,ha,ha'.elim
      (fun h => (CodedOrdinal.member R M hκ (((E.stages a).1 ha).1)).1 s t hst h)
      (fun e => e ▸ hst)⟩
  have hAct (a : A) (ha : R a D) : R ω₀ a :=
    (literal_active_geometry R M ((E.stages a).1 ha).2).1
  obtain ⟨Sq,hSq⟩ := coded_square_of_completeMeasure R M H₀.complete hκ
  have hCut : R K Cuts := E.cutoffs.contains_kappa R M E.inaccessible
  have below : sub R D K := fun a ha => ((E.stages a).1 ha).1
  exact source_Easton_literal_size R M H₀.choice hκ hStrong hSq
    (fun _ hp => X.condition_tupleBound R M hκ hCut below hCofinal hAct hp)

#print axioms original_source_injects_into_measured_cut
end KaragilaYuan.SyntacticForcingModel.InternalZF.PortableGroundUltrapower
