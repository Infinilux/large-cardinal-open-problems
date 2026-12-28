import KYSyntacticInternalHistory
import KYSyntacticSourceOrdinal

/-! Model-internal dependent choice for a specified ordinal length.
The relation is applied to the whole previous function, not just the last
entry. All graphs and restrictions here are literal objects of the ZF model. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF
open InternalLos InternalSeed KYGroundModel GroundDischarge GroundHS ZFSyntax
open KYGroundModel.CriticalSentenceParts (arrowAt)
open KYGroundModel.UltrapowerSentence (boundedAll boundedEx)
open KYGroundModel.PriorPureRecursion (restrictAt)
set_option Elab.async false
set_option maxHeartbeats 1300000
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

def DCTotal (μ X D : A) : Prop :=
  ∀ i, R i μ → ∀ H, FunctionCode R M H i X →
    ∃ x, R x X ∧ Edge R M D H x

abbrev DCSolution (μ X D F : A) : Prop :=
  HistoryRun R M (fun _ H x => Edge R M D H x) X μ F

def DependentChoice (μ : A) : Prop :=
  ∀ X D, (∃ x, R x X) → DCTotal R M μ X D → ∃ F, DCSolution R M μ X D F

def DependentChoiceBelow (limit : A) : Prop :=
  ∀ μ, R μ limit → DependentChoice R M μ

def dcTotalAt {n : ℕ} (μ X D : Fin n) : Formula n :=
  boundedAll μ (Axioms.all (Axioms.imp (arrowAt 0 1 X.succ.succ)
    (boundedEx X.succ.succ (pairMemAt D.succ.succ.succ 1 0))))

def dcSolutionAt {n : ℕ} (μ X D F : Fin n) : Formula n :=
  (arrowAt F μ X).and
    (boundedAll μ (boundedAll X.succ
      (Axioms.imp (pairMemAt F.succ.succ 1 0)
        (.ex ((restrictAt F.succ.succ.succ 2 0).and (pairMemAt D.succ.succ.succ 0 1))))))

def dcAt {n : ℕ} (μ : Fin n) : Formula n :=
  Axioms.all (Axioms.all (Axioms.imp
    ((Formula.ex (.mem 0 2)).and (dcTotalAt μ.succ.succ 1 0))
    (.ex (dcSolutionAt μ.succ.succ.succ 2 1 0))))

def dcBelowAt {n : ℕ} (limit : Fin n) : Formula n :=
  boundedAll limit (dcAt 0)

theorem realize_dcTotalAt {n : ℕ} (μ X D : Fin n) (ρ : Fin n → A) :
    realize R (dcTotalAt μ X D) ρ ↔ DCTotal R M (ρ μ) (ρ X) (ρ D) := by
  simp only [dcTotalAt,DCTotal,realize_model_boundedAll R,realize_model_boundedEx R,
    Axioms.realize_all,Axioms.realize_imp,realize_arrowAt_any R M,realize_pairMemAt_any R M]
  rfl

theorem realize_dcSolutionAt {n : ℕ} (μ X D F : Fin n) (ρ : Fin n → A) :
    realize R (dcSolutionAt μ X D F) ρ ↔ DCSolution R M (ρ μ) (ρ X) (ρ D) (ρ F) := by
  simp only [dcSolutionAt,realize,realize_model_boundedAll R,Axioms.realize_imp,
    realize_arrowAt_any R M,realize_pairMemAt_any R M,realize_restrictAt_model R M]
  exact ⟨fun ⟨h,h'⟩ => ⟨h,fun i x hi hx => h' i hi x hx⟩,
    fun h => ⟨h.fn,fun i hi x hx => h.steps i x hi hx⟩⟩

theorem realize_dcAt {n : ℕ} (μ : Fin n) (ρ : Fin n → A) :
    realize R (dcAt μ) ρ ↔ DependentChoice R M (ρ μ) := by
  simp only [dcAt,DependentChoice,Axioms.realize_all,Axioms.realize_imp,realize,
    realize_dcTotalAt R M,realize_dcSolutionAt R M]
  exact ⟨fun h X D hX hD => h X D ⟨hX,hD⟩,fun h X D e => h X D e.1 e.2⟩

theorem realize_dcBelowAt {n : ℕ} (limit : Fin n) (ρ : Fin n → A) :
    realize R (dcBelowAt limit) ρ ↔ DependentChoiceBelow R M (ρ limit) := by
  simp only [dcBelowAt,DependentChoiceBelow,realize_model_boundedAll R,realize_dcAt R M]
  rfl

#print axioms realize_dcAt
#print axioms realize_dcBelowAt
end KaragilaYuan.SyntacticForcingModel.InternalZF
