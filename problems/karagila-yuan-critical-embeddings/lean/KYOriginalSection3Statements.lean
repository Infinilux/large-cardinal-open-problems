import KYPortablePreparedInputs
import KYSyntacticHierarchyStageSyntax
import KYTarskiElementarity

/-! First-order targets for the two original theorems in §3.
The positive rank-critical witness is not required to be an ultrapower.
This module sets the proof targets and shares the exact measurable-source
preparation; it does not assert the symmetric-model construction. -/
namespace KYGroundModel.OriginalSection3

open FirstOrder ZFSyntax Q42Theory Q42Deduction
open KaragilaYuan.InternalLos
open KaragilaYuan.SyntacticForcingModel.InternalZF
open CriticalSentenceParts (ordinalAt omegaAt succAt arrowAt criticalMovementAt countablyClosedAt)
open Q42Composition
open GroundRank (transAt)
open scoped FirstOrder Classical
set_option Elab.async false
set_option maxHeartbeats 1000000
universe u

def rankAtSuccessor {n} (κ d : Fin n) : Formula n :=
  .ex ((succAt κ.succ 0).and (hierarchyStageAt 0 d.succ))

def rankCriticalAt {n} (κ Ω d N g : Fin n) : Formula n :=
  (ordinalAt κ).and ((rankAtSuccessor κ d).and ((transAt N).and
    ((arrowAt g d N).and ((criticalMovementAt κ g).and
      (TarskiElementarity.elementaryAt Ω d N g)))))

def someRankCriticalAt {n} (κ Ω : Fin n) : Formula n :=
  .ex (.ex (.ex (rankCriticalAt κ.succ.succ.succ Ω.succ.succ.succ 2 1 0)))

def someCountablyClosedRankCriticalAt {n} (κ Ω : Fin n) : Formula n :=
  .ex (.ex (.ex ((rankCriticalAt κ.succ.succ.succ Ω.succ.succ.succ 2 1 0).and
    (countablyClosedAt Ω.succ.succ.succ 1))))

def someMeasureWithChoiceAt {n} (κ : Fin n) : Formula n :=
  .ex ((GlobalUltrapowerSentence.measureAt κ.succ 0).and
    (UltrapowerChoiceSentence.choiceAt κ.succ 0))

def phi31 : Formula 0 :=
  .ex (.ex ((omegaAt 0).and ((someRankCriticalAt 1 0).and
    (.not (someMeasureWithChoiceAt 1)))))

def phi33 : Formula 0 :=
  .ex (.ex ((omegaAt 0).and ((someRankCriticalAt 1 0).and
    (.not (someCountablyClosedRankCriticalAt 1 0)))))

def originalTheory (φ : Formula 0) : StandardTheory := insert φ zfTheory

theorem realizes_originalTheory_iff {A : Type u} (R : A → A → Prop) (φ : Formula 0) :
    RealizesTheory R (originalTheory φ) ↔ WModelOfZF R ∧ realize R φ Axioms.emptyEnv := by
  unfold RealizesTheory originalTheory zfTheory WModelOfZF
  simp only [Set.mem_insert_iff,Set.mem_ofPred_eq]
  exact ⟨fun h => ⟨fun ψ hψ => h ψ (.inr hψ),h _ (.inl rfl)⟩,
    fun ⟨h,hφ⟩ ψ hψ => hψ.elim (fun e => e.symm ▸ hφ) (h ψ)⟩

theorem original_satisfiable_of_relation {A : Type u} [Nonempty A] (R : A → A → Prop)
    (φ : Formula 0) (hZF : WModelOfZF R) (hφ : realize R φ Axioms.emptyEnv) :
    (mathlibTheory (originalTheory φ)).IsSatisfiable :=
  theory_satisfiable_of_relation R _ ((realizes_originalTheory_iff R φ).mpr ⟨hZF,hφ⟩)

/-- Last proof-composition step once the actual symmetric construction
proves the selected sentence over every countable prepared model. -/
theorem relative_consistency_of_original_construction (φ : Formula 0)
    (build : ∀ (T : Type) [Countable T] (r : T → T → Prop)
      (M : WModelOfZF r) (K U : T), ActualPrepared r M K U →
        (mathlibTheory (originalTheory φ)).IsSatisfiable)
    (h : SyntacticallyConsistent sourceTheory) : SyntacticallyConsistent (originalTheory φ) := by
  have hP := Q42Composition.prepared_satisfiable_of_source Q42Composition.sourcePreparation
    (Q42Henkin.sourceCompleteness h)
  obtain ⟨T,hT⟩ := countable_model_of_satisfiable Prepared hP
  let r : T → T → Prop := membershipRelation
  have hp : T ⊨ mathlibTheory preparedTheory := inferInstance
  obtain ⟨M,K,U,H⟩ := Q42Composition.actual_prepared_of_model r ((mathlibTheory_models_iff _).1 hp)
  exact syntacticCon_of_satisfiable _ (@build T hT r M K U H)

#print axioms relative_consistency_of_original_construction
end KYGroundModel.OriginalSection3
