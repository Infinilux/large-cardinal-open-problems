import Cores.Lower

/-!
# Bounds at every input budget

Optimal means optimal over arbitrary formulas of the binary basis,
using distinct subformulas for size. The hard instance need not use
the whole budget. Both frame classes are instantiated explicitly.
-/
namespace Modal

def WorstCase (r : Prop) :=
  ∀ m : Nat, 12 ≤ m →
    (∀ φ K, dag φ ≤ m → (∀ p, p ∈ K → Sig φ p) →
      ∃ I, Uniform r φ K I ∧ dag I ≤ 2^(20*m+60)) ∧
    (∃ φ K, dag φ ≤ m ∧ (∀ p, p ∈ K → Sig φ p) ∧
      ∀ I, Uniform r φ K I → 2^((m-12)/60)-1 ≤ dag I)

theorem budgets (r : Prop) : WorstCase r := by
  intro m hm
  constructor
  · intro φ K h scope
    obtain ⟨I,good,cost⟩ := upper r φ K scope
    exact ⟨I,good,Nat.le_trans cost (Nat.pow_le_pow_right (by decide) (by omega))⟩
  · obtain ⟨φ,K,hφ,hK,hard⟩ := lower r ((m-12)/60)
    exact ⟨φ,K,by omega,hK,hard⟩

theorem gl_grz : WorstCase False ∧ WorstCase True := ⟨budgets _,budgets _⟩

end Modal
