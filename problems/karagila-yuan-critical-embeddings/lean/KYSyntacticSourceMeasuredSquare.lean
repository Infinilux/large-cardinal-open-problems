import KYSyntacticSourceOrdinal
import KYSyntacticMeasuredSquare
import KYSyntacticEndExtension

/-! Exact pure measurable-source instantiation of the square lemma,
and the resulting transport of the no-new-subsets conclusion. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF
open InternalLos KYGroundModel GroundDischarge GroundHS ZFSyntax
open GlobalUltrapowerSentence (uncountableCardinalAt measureAt)
open CriticalClosedBound (injectsAt)
open UltrapowerSentence (oneToOneAt)
open KYGroundModel.PortableMeasure (realize_arrow realize_measure realize_normal_measure)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 700000

universe u v
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

theorem realize_injectsAt_internal {n} (d b : Fin n) (env : Fin n → A) :
    realize R (injectsAt d b) env ↔ ∃ F, CodedInjection R M (env d) (env b) F := by
  simp only [injectsAt,oneToOneAt,realize,realize_arrow R M,
    realize_model_boundedAll R,Axioms.realize_imp,realize_pairMemAt_any R M]
  constructor
  · rintro ⟨F,hF,hI⟩
    refine ⟨F,⟨hF.total,hF.entries,hF.single,fun x y z hx hy => ?_⟩⟩
    obtain ⟨hxd,hzb⟩ := KYGroundModel.PortableMeasure.edge_read R M hF hx
    obtain ⟨hyd,_⟩ := KYGroundModel.PortableMeasure.edge_read R M hF hy
    exact hI x hxd y hyd z hzb ⟨hx,hy⟩
  · rintro ⟨F,hF⟩
    exact ⟨F,⟨hF.total,hF.entries,hF.single⟩,
      fun x _ y _ z _ h => hF.one x y z h.1 h.2⟩

theorem coded_square_of_source_formula {n} (K Ω U : Fin n) (env : Fin n → A)
    (hK : realize R (uncountableCardinalAt K Ω) env)
    (hU : realize R (measureAt K U) env) :
    ∃ F, CodedInjection R M (product R M (env K) (env K)) (env K) F :=
  coded_square_of_completeMeasure R M ((realize_measure R M K U env).1 hU)
    (codedOrdinal_of_internal_uncountableCardinal R M K Ω env hK)

theorem coded_square_of_prepared_source_formula {n} (K Ω U : Fin n) (env : Fin n → A)
    (hK : realize R (uncountableCardinalAt K Ω) env)
    (hU : realize R (UltrapowerSentence.normalMeasureAt K U) env) :
    ∃ F, CodedInjection R M (product R M (env K) (env K)) (env K) F :=
  coded_square_of_source_formula R M K Ω U env hK
    ((realize_measure R M K U env).2 ((realize_normal_measure R M K U env).1 hU).1)

theorem measured_source_sentence_square
    (h : realize R Q42Theory.measurableSentence Axioms.emptyEnv) :
    ∃ Ω K U F : A, realize R (uncountableCardinalAt 1 2) ![U,K,Ω] ∧
      realize R (measureAt 1 0) ![U,K,Ω] ∧
      CodedInjection R M (product R M K K) K F := by
  obtain ⟨Ω,K,U,_,hK,hU⟩ := h
  have ev : extend U (extend K (extend Ω Axioms.emptyEnv)) = ![U,K,Ω] := by
    funext i
    fin_cases i <;> rfl
  rw [ev] at hK hU
  obtain ⟨F,hF⟩ := coded_square_of_source_formula R M 1 2 0 ![U,K,Ω] hK hU
  exact ⟨Ω,K,U,F,hK,hU,hF⟩

variable {B : Type v} (S : B → B → Prop) (e : EndExtension R S) (N : WModelOfZF S)

include N in
/-- In a model with the actual source measurable, a no-new-subsets
conclusion at κ protects the square of every old d injecting into κ. -/
theorem EndExtension.noNewSquare_of_measured_source {n} (d K Ω U : Fin n)
    (env : Fin n → A)
    (hK : realize R (uncountableCardinalAt K Ω) env)
    (hU : realize R (measureAt K U) env)
    (hE : realize R (injectsAt d K) env)
    (hNoNew : NoNewSubsetsAt R S e (env K)) :
    NoNewSubsetsAt R S e (product R M (env d) (env d)) := by
  obtain ⟨E,hE⟩ := (realize_injectsAt_internal R M d K env).1 hE
  obtain ⟨F,hF⟩ := coded_square_of_source_formula R M K Ω U env hK hU
  obtain ⟨c,g,hInto,hGraph,hInj⟩ := coded_small_square R M hE hF
  exact EndExtension.noNewSubsetsAt_of_old_injection R S e M N hNoNew g hInto hGraph hInj

#print axioms realize_injectsAt_internal
#print axioms coded_square_of_source_formula
#print axioms measured_source_sentence_square
#print axioms EndExtension.noNewSquare_of_measured_source
end KaragilaYuan.SyntacticForcingModel.InternalZF
