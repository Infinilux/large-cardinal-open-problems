import KYPortableNativeGeneric
import KYSyntacticPreparedEndpoint
import KYQ42Composition

/-! Exact main Q4.2 endpoint for the existing pure membership sentence.
The two clauses consume the same native generic and cardinal; there is no
interchange of generics between the positive and negative arguments. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTarget
open InternalLos InternalZF
open KYGroundModel ZFSyntax
open KYGroundModel.GlobalUltrapowerSentence
open KYForcingNames.Atomic (GenericOver)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1000000

universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

theorem realizes_exact_q42 {κ : A}
    (hcard : realize R (uncountableCardinalAt 1 0) (![InternalOmega.omega R M,κ] : Fin 2 → A))
    (positive : ∃ K U, realize R (globalCriticalUltrapowerAt 3 1 0)
      (![U,K,InternalOmega.omega R M,κ] : Fin 4 → A))
    (negative : ∀ K U, realize R (globalCriticalUltrapowerAt 3 1 0)
      (![U,K,InternalOmega.omega R M,κ] : Fin 4 → A) →
      ¬ realize R (successorClosedAt 3 1 0 2)
        (![U,K,InternalOmega.omega R M,κ] : Fin 4 → A)) :
    realize R (PhiKY false) Axioms.emptyEnv := by
  refine ⟨κ,InternalOmega.omega R M,?_,hcard,positive,?_⟩
  · exact (realize_omegaAt_internal R M 0
      (![InternalOmega.omega R M,κ] : Fin 2 → A)).2 rfl
  · rintro ⟨K,U,h₁,h₂⟩
    exact negative K U h₁ h₂

#print axioms realizes_exact_q42
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTarget
