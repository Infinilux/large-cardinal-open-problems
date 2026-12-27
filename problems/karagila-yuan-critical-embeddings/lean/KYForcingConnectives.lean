import KYFirstOrderForcing

/-! Derived connectives in the ordinary first-order forcing language. -/

namespace KYForcingNames.FirstOrder

open Name Atomic
open scoped Classical

universe u

namespace Formula

def all (φ : Formula (n+1)) : Formula n := .neg (.exists_ (.neg φ))
def implies (φ ψ : Formula n) : Formula n := .neg (.conj φ (.neg ψ))
def disj (φ ψ : Formula n) : Formula n := .neg (.conj (.neg φ) (.neg ψ))

end Formula

theorem sat_all {M : Set ZFSet.{u}} {n} {φ : Formula (n+1)} {ρ : Fin n → ZFSet.{u}} :
    Sat M (.all φ) ρ ↔ ∀ a ∈ M, Sat M φ (Fin.cons a ρ) := by
  change (¬ ∃ a ∈ M, ¬ Sat M φ (Fin.cons a ρ)) ↔ _
  push Not
  rfl

theorem sat_implies {M : Set ZFSet.{u}} {n} {φ ψ : Formula n} {ρ : Fin n → ZFSet.{u}} :
    Sat M (.implies φ ψ) ρ ↔ (Sat M φ ρ → Sat M ψ ρ) := by
  change (¬ (Sat M φ ρ ∧ ¬ Sat M ψ ρ)) ↔ _
  push Not
  rfl

theorem sat_disj {M : Set ZFSet.{u}} {n} {φ ψ : Formula n} {ρ : Fin n → ZFSet.{u}} :
    Sat M (.disj φ ψ) ρ ↔ Sat M φ ρ ∨ Sat M ψ ρ := by
  change (¬ (¬ Sat M φ ρ ∧ ¬ Sat M ψ ρ)) ↔ _
  rw [not_and_or, not_not, not_not]

variable {P : Type u} [Preorder P]

/-- Failure to force has a stronger condition forcing the negation. -/
theorem exists_force_neg {W : Set (Name P)} {n} {φ : Formula n} {p : P}
    {ρ : Fin n → Name P} (h : ¬ Forces W φ p ρ) : ∃ q ≤ p, Forces W (.neg φ) q ρ := by
  have h' : ¬ DenseBelow {q | Forces W φ q ρ} p := fun hd ↦ h (forces_dense W φ p ρ hd)
  unfold DenseBelow at h'
  push Not at h'
  exact h'

/-- The standard universal forcing clause is derived from the primitive ones. -/
theorem force_all_iff {W : Set (Name P)} {n} {φ : Formula (n+1)} {p : P}
    {ρ : Fin n → Name P} :
    Forces W (.all φ) p ρ ↔ ∀ x ∈ W, Forces W φ p (Fin.cons x ρ) := by
  change (∀ q ≤ p, ¬ Forces W (.exists_ (.neg φ)) q ρ) ↔ _
  constructor
  · intro h x hx
    by_contra hn
    obtain ⟨q, hq, hf⟩ := exists_force_neg hn
    exact h q hq (force_exists_of_witness ⟨x, hx, hf⟩)
  · intro h q hq he
    obtain ⟨r, hr, x, hx, hn⟩ := he q le_rfl
    exact hn r le_rfl (forces_mono W φ (hr.trans hq) _ (h x hx))

/-- The standard implication forcing clause is derived from the primitive ones. -/
theorem force_implies_iff {W : Set (Name P)} {n} {φ ψ : Formula n} {p : P}
    {ρ : Fin n → Name P} :
    Forces W (.implies φ ψ) p ρ ↔ ∀ q ≤ p, Forces W φ q ρ → Forces W ψ q ρ := by
  change (∀ q ≤ p, ¬ (Forces W φ q ρ ∧ Forces W (.neg ψ) q ρ)) ↔ _
  constructor
  · intro h q hq hf
    by_contra hn
    obtain ⟨r, hr, hg⟩ := exists_force_neg hn
    exact h r (hr.trans hq) ⟨forces_mono W φ hr ρ hf, hg⟩
  · intro h q hq hg
    exact hg.2 q le_rfl (h q hq hg.1)

/-- Disjunction is forced exactly when forcing one of its sides is dense below p. -/
theorem force_disj_iff {W : Set (Name P)} {n} {φ ψ : Formula n} {p : P}
    {ρ : Fin n → Name P} :
    Forces W (.disj φ ψ) p ρ ↔ DenseBelow {q | Forces W φ q ρ ∨ Forces W ψ q ρ} p := by
  change (∀ q ≤ p, ¬ (Forces W (.neg φ) q ρ ∧ Forces W (.neg ψ) q ρ)) ↔ _
  constructor
  · intro h q hq
    by_contra hn
    have hf : Forces W (.neg φ) q ρ := fun r hr hf ↦ hn ⟨r, hr, .inl hf⟩
    have hg : Forces W (.neg ψ) q ρ := fun r hr hg ↦ hn ⟨r, hr, .inr hg⟩
    exact h q hq ⟨hf, hg⟩
  · intro h q hq hg
    obtain ⟨r, hr, hf | hf⟩ := h q hq
    · exact hg.1 r hr hf
    · exact hg.2 r hr hf

#print axioms force_all_iff
#print axioms force_implies_iff
#print axioms force_disj_iff

end KYForcingNames.FirstOrder
