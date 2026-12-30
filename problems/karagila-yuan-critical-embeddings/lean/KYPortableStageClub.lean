import KYSyntacticLiteralEastonStagePacks
import KYPortableCohenFreshPool
import KYSyntacticLeastOwnedOrdinal

/-! The actual cofinal set of non-Mahlo inaccessible stages used by
the paper, from the unboundedness of inaccessible stages. A least
inaccessible above x has an internally owned club disjoint from
the inaccessibles: the final segment strictly above x. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston
open InternalLos InternalZF
open KYGroundModel ZFSyntax GroundDischarge GroundHS
open UltrapowerSentence (boundedAll boundedEx)
open CriticalSentenceParts (emptyAt)
open PriorEastonStages (unboundedInAt limitAt clubAt mahloAt inaccessibleAt activeAt regularAt cardAt)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 230000
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

def Unbounded (S a : A) : Prop :=
  ∀ x, R x a → ∃ y, R y S ∧ R x y ∧ R y a

def ClosedUnbounded (S a : A) : Prop :=
  sub R S a ∧ Unbounded R S a ∧ ∀ γ, R γ a →
    ((∃ z, R z γ) ∧ Unbounded R γ γ) ∧ Unbounded R S γ → R γ S

theorem realize_unbounded {n} (S a : Fin n) (ρ : Fin n → A) :
    realize R (unboundedInAt S a) ρ ↔ Unbounded R (ρ S) (ρ a) := by
  simp only [unboundedInAt,Unbounded,realize_model_boundedAll R,realize_model_boundedEx R,realize]
  constructor <;> intro h x hx <;> obtain ⟨y,hy,h'⟩ := h x hx
  · exact ⟨y,hy,h'.1,h'.2⟩
  · exact ⟨y,hy,h'.1,h'.2⟩

theorem realize_limit {n} (a : Fin n) (ρ : Fin n → A) :
    realize R (limitAt a) ρ ↔ (∃ z, R z (ρ a)) ∧ Unbounded R (ρ a) (ρ a) := by
  simp only [limitAt,emptyAt,Axioms.realize_all,realize,realize_unbounded R,not_forall,not_not]
  rfl

theorem realize_club {n} (S a : Fin n) (ρ : Fin n → A) :
    realize R (clubAt S a) ρ ↔ ClosedUnbounded R (ρ S) (ρ a) := by
  simp only [clubAt,ClosedUnbounded,GroundRelationRecursion.subsetsAt,
    realize_model_boundedAll R,realize,realize_unbounded R,realize_limit R,
    Axioms.realize_all,Axioms.realize_imp]
  rfl


end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston
