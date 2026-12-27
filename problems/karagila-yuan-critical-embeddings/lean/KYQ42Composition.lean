import KYQ42Theory
import KYQ42Deduction

/-! Q4.2 composition, with its logically distinct missing inputs
named precisely. Model-theoretic satisfiability and finitary syntactic
consistency are kept separate throughout. -/
namespace KYGroundModel.Q42Composition

open FirstOrder
open KaragilaYuan.InternalLos
open KYFinalRank (memLanguage)
open Q42Theory Q42Deduction
open KYGroundModel.GlobalUltrapowerSentence (PhiKY)
open scoped FirstOrder Classical

set_option maxHeartbeats 1200000
set_option Elab.async false
set_option linter.style.haveILetI false

private instance : Countable memLanguage.Symbols := by
  change Countable ((Σ n : ℕ, Empty) ⊕ (Σ n : ℕ, PLift (n=2)))
  infer_instance

theorem membershipLanguage_card_le : memLanguage.card ≤ Cardinal.aleph0 :=
  Cardinal.mk_le_aleph0

/-- Ordinary semantic Löwenheim–Skolem for the finite signature.
No external well-foundedness of its output is asserted. -/
theorem countable_model_of_satisfiable (T : memLanguage.Theory) (hT : T.IsSatisfiable) :
    ∃ M : Language.Theory.ModelType.{0,0,0} T, Countable M := by
  obtain ⟨M⟩ := hT
  by_cases h : Countable M
  · exact ⟨M,h⟩
  have hlarge : Cardinal.aleph0 ≤ Cardinal.mk M :=
    (lt_of_not_ge (fun hc : Cardinal.mk M ≤ Cardinal.aleph0 => h (Cardinal.mk_le_aleph0_iff.mp hc))).le
  obtain ⟨N,⟨e⟩,hN⟩ := Language.exists_elementaryEmbedding_card_eq_of_le memLanguage M
    (Cardinal.aleph0 : Cardinal.{0}) le_rfl (by simpa only [Cardinal.lift_id] using membershipLanguage_card_le)
      (by simpa only [Cardinal.lift_id] using hlarge)
  have hm : N ⊨ T := (e.theory_model_iff T).mpr inferInstance
  have hne : Nonempty N := Cardinal.mk_ne_zero_iff.mp (by rw [hN]; exact Cardinal.aleph0_ne_zero)
  letI := hne
  exact ⟨hm.bundled,Cardinal.mk_le_aleph0_iff.mp hN.le⟩

/-- The model-conversion direction is closed. This is soundness, not
the converse completeness theorem for the specified proof calculus. -/
theorem syntacticCon_of_satisfiable (T : StandardTheory) (h : (mathlibTheory T).IsSatisfiable) :
    SyntacticallyConsistent T := by
  obtain ⟨M⟩ := h
  have hm : M ⊨ mathlibTheory T := inferInstance
  exact syntacticallyConsistent_of_model membershipRelation ((mathlibTheory_models_iff T).mp hm)

/-- An actual certificate for the already checked generic term
quotient. The forcing assertions here must be proved for the native
frame in an arbitrary prepared model, not filled by a transitive
carrier assumption. -/
structure ForcedZFFrame (special : Formula 0) where
  Conditions : Type
  Names : Type
  order : Preorder Conditions
  countableConditions : Countable Conditions
  countableNames : Countable Names
  frame : @KaragilaYuan.SyntacticForcingModel.Frame Conditions Names order
  p₀ : Conditions
  someName : Names
  forceZF : ∀ φ : Formula 0, ZFSyntax.IsZFAxiom φ →
    @KaragilaYuan.SyntacticForcingModel.Force Conditions Names order frame 0 φ p₀ Axioms.emptyEnv
  forceSpecial : @KaragilaYuan.SyntacticForcingModel.Force Conditions Names order frame 0
    special p₀ Axioms.emptyEnv

/-- The term quotient realizes the exact arbitrary additional
sentence, paired with every standard ZF axiom. -/
theorem realizable_of_forcedZF_frame {special : Formula 0} (B : ForcedZFFrame special) :
    ∃ A : Type, ∃ r : A → A → Prop, Nonempty A ∧
      ZFSyntax.WModelOfZF r ∧ realize r special Axioms.emptyEnv := by
  letI := B.order
  letI := B.countableConditions
  letI := B.countableNames
  obtain ⟨F,hF,hZ,hSpecial⟩ := KaragilaYuan.SyntacticForcingModel.countable_frame_model_of_forcing_ZF
    B.frame B.p₀ special B.forceZF B.forceSpecial
  exact ⟨_,KaragilaYuan.SyntacticForcingModel.genericMem B.frame F hF,
    ⟨KaragilaYuan.SyntacticForcingModel.classOf B.frame F hF B.someName⟩,hZ,hSpecial⟩

abbrev ForcedTargetFrame := ForcedZFFrame (PhiKY false)

/-- All remaining generic-quotient consequences are discharged once
the native countable frame forces the exact target. -/
theorem target_satisfiable_of_forced_frame (B : ForcedTargetFrame) : Target.IsSatisfiable := by
  obtain ⟨A,r,hA,hZF,hΦ⟩ := realizable_of_forcedZF_frame B
  letI := hA
  exact target_satisfiable_of_relation r hZF hΦ

/-- Choice and local preparation are one additional closed sentence
at the same condition as all standard ZF instances. -/
abbrev ForcedPreparedFrame :=
  ForcedZFFrame (.and PriorGroundWellOrderTransfer.groundWellOrderingSentence normalGCHSentence)

theorem prepared_satisfiable_of_forced_frame (B : ForcedPreparedFrame) : Prepared.IsSatisfiable := by
  obtain ⟨A,r,hA,hZF,hAC,hGCH⟩ := realizable_of_forcedZF_frame B
  letI := hA
  exact theory_satisfiable_of_relation r preparedTheory ((realizes_prepared_iff r).mpr ⟨hZF,hAC,hGCH⟩)

/-- The preliminary local-GCH forcing and normalization must produce
a prepared model from an arbitrary countable model of the plain
one-measurable theory. The result can live on a new carrier. -/
def SourcePreparation : Prop :=
  ∀ M : Language.Theory.ModelType.{0,0,0} Source, Countable M → Prepared.IsSatisfiable

/-- A precise forcing-level implementation of the preliminary
measure normalization and local-GCH stage suffices for preparation. -/
def SourcePreparationForcing : Prop :=
  ∀ M : Language.Theory.ModelType.{0,0,0} Source, Countable M → Nonempty ForcedPreparedFrame

theorem sourcePreparation_of_forcing (prepare : SourcePreparationForcing) : SourcePreparation := by
  intro M hM
  obtain ⟨B⟩ := prepare M hM
  exact prepared_satisfiable_of_forced_frame B

/-- The separate native forcing obligation, quantified over all
countable prepared models, not just well-founded ones. -/
def PreparedForcing : Prop :=
  ∀ M : Language.Theory.ModelType.{0,0,0} Prepared, Countable M → Nonempty ForcedTargetFrame

/-- The independent first-order completeness input for this standard
finitary derivation relation and the exact source. -/
def SourceCompleteness : Prop :=
  SyntacticallyConsistent sourceTheory → Source.IsSatisfiable

theorem prepared_satisfiable_of_source (prepare : SourcePreparation) (h : Source.IsSatisfiable) :
    Prepared.IsSatisfiable := by
  obtain ⟨M,hM⟩ := countable_model_of_satisfiable Source h
  exact prepare M hM

theorem target_satisfiable_of_prepared (force : PreparedForcing) (h : Prepared.IsSatisfiable) :
    Target.IsSatisfiable := by
  obtain ⟨M,hM⟩ := countable_model_of_satisfiable Prepared h
  obtain ⟨B⟩ := force M hM
  exact target_satisfiable_of_forced_frame B

theorem semantic_upper_of_preparation_forcing (prepare : SourcePreparation)
    (force : PreparedForcing) (h : Source.IsSatisfiable) :
    Target.IsSatisfiable :=
  target_satisfiable_of_prepared force (prepared_satisfiable_of_source prepare h)

/-- Conditional composition of the three independent obligations.
In particular there is no assertion that mere consistency gives a
transitive or externally well-founded prior model. -/
theorem relative_Con_of_completeness_preparation_forcing (complete : SourceCompleteness)
    (prepare : SourcePreparation) (force : PreparedForcing)
    (h : SyntacticallyConsistent sourceTheory) :
    SyntacticallyConsistent targetTheory :=
  syntacticCon_of_satisfiable targetTheory (semantic_upper_of_preparation_forcing prepare force (complete h))

#print axioms countable_model_of_satisfiable
#print axioms syntacticCon_of_satisfiable
#print axioms target_satisfiable_of_forced_frame
#print axioms prepared_satisfiable_of_forced_frame
#print axioms semantic_upper_of_preparation_forcing
#print axioms relative_Con_of_completeness_preparation_forcing
end KYGroundModel.Q42Composition
