import PAConsistencyComparison
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FFL.FirstOrder.Arithmetic.HamkinsStonestrom
open FFL.Entailment Bootstrapping

/-- The dual-box formula is the arithmetic consistency predicate for an actual
single axiom extension. -/
theorem adjoin_consistency (χ : ArithmeticSentence) :
    𝗣𝗔 ⊢ (𝗣𝗔 ∪ {χ}).consistent.val 🡘 ∼provabilityPred 𝗣𝗔 (∼χ) := by
  let C : ArithmeticSentence → ArithmeticSentence := fun t ↦ (𝗣𝗔 ∪ {t}).consistent.val
  change 𝗣𝗔 ⊢ C χ 🡘 ∼provabilityPred 𝗣𝗔 (∼χ)
  have h : 𝗣𝗔 ⊢ C (∼∼χ) 🡘 ∼provabilityPred 𝗣𝗔 (∼χ) :=
    adjoin_neg_consistency (T := 𝗣𝗔) (∼χ)
  rwa [show (∼∼χ : ArithmeticSentence) = χ from FirstOrder.Semiformula.neg_neg χ] at h

/-- Downward closure of membership (or nonmembership) gives the required
direction of the *PA-provable* consistency comparison. -/
theorem consistency_of_imp {χ ψ : ArithmeticSentence} (h : 𝗣𝗔 ⊢ χ 🡒 ψ) :
    𝗣𝗔 ⊢ (𝗣𝗔 ∪ {χ}).consistent.val 🡒 (𝗣𝗔 ∪ {ψ}).consistent.val := by
  have hm : 𝗜𝚺₁ ⊢ provabilityPred 𝗣𝗔 (∼ψ) 🡒 provabilityPred 𝗣𝗔 (∼χ) :=
    𝗣𝗔.standardProvability.mono (contra h)
  have hmp : 𝗣𝗔 ⊢ provabilityPred 𝗣𝗔 (∼ψ) 🡒 provabilityPred 𝗣𝗔 (∼χ) :=
    WeakerThan.pbl hm
  exact C_trans (K_left (adjoin_consistency χ)) (C_trans (contra hmp) (K_right (adjoin_consistency ψ)))

/-- A standard incorrect comparison cannot coexist with PA deciding its
source axiom positively and its target axiom negatively. -/
theorem unprovable_cross_comparison {χ ψ : ArithmeticSentence}
    (hχ : 𝗣𝗔 ⊢ χ) (hψ : 𝗣𝗔 ⊢ ∼ψ) :
    𝗣𝗔 ⊬ (𝗣𝗔 ∪ {χ}).consistent.val 🡒 (𝗣𝗔 ∪ {ψ}).consistent.val := by
  intro h
  have hnχ : 𝗣𝗔 ⊬ ∼χ := by
    intro hc
    have h₁ := models_of_provable (M := ℕ) (inferInstance : ℕ↓[ℒₒᵣ] ⊧* 𝗣𝗔) hχ
    have h₂ := models_of_provable (M := ℕ) (inferInstance : ℕ↓[ℒₒᵣ] ⊧* 𝗣𝗔) hc
    simp [models_iff] at h₁ h₂
    exact h₂ h₁
  have hc : 𝗣𝗔 ⊢ ∼provabilityPred 𝗣𝗔 (∼χ) 🡒 ∼provabilityPred 𝗣𝗔 (∼ψ) :=
    C_trans (K_right (adjoin_consistency χ)) (C_trans h (K_left (adjoin_consistency ψ)))
  have hmod := models_of_provable (M := ℕ) (inferInstance : ℕ↓[ℒₒᵣ] ⊧* 𝗣𝗔) hc
  simp [models_iff] at hmod
  exact hmod hnχ hψ

#print axioms adjoin_consistency
#print axioms consistency_of_imp
#print axioms unprovable_cross_comparison
end FFL.FirstOrder.Arithmetic.HamkinsStonestrom
