import KYPortableTrivialCollapseFrame
import KYPortableCollapsePreparedModel
import KYPortableNormalizeMeasure

/-! All literal preparation operations are joined in one ordinary quotient.
The remaining inputs are the ordinary forcing of each standard ZF axiom
and Choice in that very quotient; neither claims the conclusion. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTrivial
open InternalLos InternalZF
open KYGroundModel ZFSyntax
open KYGroundModel.PriorGroundWellOrderTransfer (groundWellOrderingSentence)
open KYGroundModel.PortableMeasure (CompleteMeasure PressesDown NamedChoice)
open KYForcingNames.Atomic (GenericOver)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1400000
noncomputable section

variable {A : Type} (R : A → A → Prop) (M : WModelOfZF R) (Q : A)
local notation "z₀" => InternalOmega.zero R M
local notation "d" => ordinaryValues R M Q
local notation "Laws" => ordinaryLaws R M Q
local notation "P₀" => Cond R nativeLanguage d
local notation "A₀" => HSCode R nativeLanguage d
local notation "B₀" => codeFrame R nativeLanguage d Laws
local instance : Preorder P₀ := codePreorder R nativeLanguage d Laws
local instance : Fact (CodeLaws R nativeLanguage d) := ⟨Laws⟩

def OrdinaryForcesZF : Prop :=
  ∀ (ht : R z₀ Q) (φ : Formula 0), IsZFAxiom φ → Force B₀ φ ⟨z₀,ht⟩ Axioms.emptyEnv

def OrdinaryGenericChoice : Prop :=
  ∀ (F : Set P₀) (hF : GenericOver (obligations B₀) F),
    (∀ E : A, (∀ p : P₀, ∃ q≤p, R q.val E) → ∃ q∈F, R q.val E) →
    WModelOfZF (genericMem B₀ F hF) →
    realize (genericMem B₀ F hF) groundWellOrderingSentence Axioms.emptyEnv

variable [Countable A]

theorem ordinary_measured_collapse_prepared
    (AC : NamedChoice R M) {K U D bound : A}
    (pool : CodedCollapsePool R M K D (power R M K) Q)
    (hU : CompleteMeasure R M K U) (hNorm : PressesDown R M K U)
    (hD : CodedSuccessorCard R M bound K D) (hOK : R (InternalOmega.omega R M) K)
    (zf : OrdinaryForcesZF R M Q) (ch : OrdinaryGenericChoice R M Q) :
    Q42Theory.Prepared.IsSatisfiable := by
  obtain ⟨ht,htop⟩ := empty_condition_top R M pool
  obtain ⟨F,hTop,hF,meet⟩ := PortableCheck.exists_native_generic_meeting R M Q
    (unitGroup R M) (unitIndex R M) (unitIncidence R M) (identityAction R M Q) ⟨z₀,ht⟩
  let S := genericMem B₀ F hF
  have N : WModelOfZF S := by
    intro φ hφ
    have h := (truth B₀ F hF φ Axioms.emptyEnv).1 ⟨⟨z₀,ht⟩,hTop,zf ht φ hφ⟩
    simpa only [show classOf B₀ F hF ∘ (Axioms.emptyEnv : Fin 0 → A₀) =
      Axioms.emptyEnv from funext (fun i => i.elim0)] using h
  have hLocal := ordinary_measured_collapse_realizes_normalGCH R M Q
    AC pool hU hNorm hD hOK F hF meet N
  have hChoice := ch F hF meet N
  let hNE : Nonempty (GenericModel B₀ F hF) :=
    ⟨classOf B₀ F hF (PortableCheck.literalCheck R M Q
      (unitGroup R M) (unitIndex R M) (unitIncidence R M) (identityAction R M Q) z₀
      ht z₀ (unitIndex_nonempty R M) (fun g hg => identityAction_fixed R M Q g hg z₀ ht) K)⟩
  exact @Q42Theory.theory_satisfiable_of_relation _ S hNE Q42Theory.preparedTheory
    ((Q42Theory.realizes_prepared_iff S).2 ⟨N,hChoice,hLocal⟩)

#print axioms ordinary_measured_collapse_prepared
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTrivial
