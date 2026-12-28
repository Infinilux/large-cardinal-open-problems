import KYPortableCohenCandidateNegative
import KYPortableExactQ42Target

/-! A literal renaming adapter between the native Cohen obstruction and
the exact parameter order of the existing pure Q4.2 target. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTarget
open InternalLos KYGroundModel
open GroundOrbit (relabel realize_relabel)
open GlobalUltrapowerSentence
set_option Elab.async false
set_option maxHeartbeats 500000

universe u
variable {A : Type u} (R : A → A → Prop)

private def κUOrder : Fin 4 → Fin 4 := ![3,1,0,2]

private theorem κUOrder_env (κ K U Ω : A) :
    (![U,K,Ω,κ] : Fin 4 → A) ∘ κUOrder = ![κ,K,U,Ω] := by
  funext i
  fin_cases i <;> rfl

theorem candidate_permute (κ K U Ω : A) :
    realize R (globalCriticalUltrapowerAt 3 1 0) (![U,K,Ω,κ] : Fin 4 → A) ↔
      realize R (globalCriticalUltrapowerAt 0 1 2) (![κ,K,U,Ω] : Fin 4 → A) := by
  have he : relabel κUOrder (globalCriticalUltrapowerAt 0 1 2) = globalCriticalUltrapowerAt 3 1 0 := by rfl
  rw [←he,realize_relabel,κUOrder_env]

theorem closure_permute (κ K U Ω : A) :
    realize R (successorClosedAt 3 1 0 2) (![U,K,Ω,κ] : Fin 4 → A) ↔
      realize R (successorClosedAt 0 1 2 3) (![κ,K,U,Ω] : Fin 4 → A) := by
  have he : relabel κUOrder (successorClosedAt 0 1 2 3) = successorClosedAt 3 1 0 2 := by rfl
  rw [←he,realize_relabel,κUOrder_env]

theorem negative_for_exact_q42 (κ Ω : A)
    (h : ∀ K U, realize R (globalCriticalUltrapowerAt 0 1 2) (![κ,K,U,Ω] : Fin 4 → A) →
      ¬ realize R (successorClosedAt 0 1 2 3) (![κ,K,U,Ω] : Fin 4 → A)) :
    ∀ K U, realize R (globalCriticalUltrapowerAt 3 1 0) (![U,K,Ω,κ] : Fin 4 → A) →
      ¬ realize R (successorClosedAt 3 1 0 2) (![U,K,Ω,κ] : Fin 4 → A) := by
  intro K U hc hcl
  exact h K U ((candidate_permute R κ K U Ω).1 hc) ((closure_permute R κ K U Ω).1 hcl)

#print axioms negative_for_exact_q42
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTarget
