import Mathlib.Topology.Basic
import Mathlib.Data.Set.Basic

namespace ParafiniteCongruence

/-- Σ⁰₃ 集：可数个 Gδ 集之并（Gδ = 可数个开集之交）。 -/
def Sigma03 {X : Type*} [TopologicalSpace X] (s : Set X) : Prop :=
  ∃ U : ℕ → ℕ → Set X, (∀ n i, IsOpen (U n i)) ∧ s = ⋃ n, ⋂ i, U n i

/-- Π⁰₂ 集：Gδ 集，可数个开集之交。 -/
def Pi02 {X : Type*} [TopologicalSpace X] (s : Set X) : Prop :=
  ∃ U : ℕ → Set X, (∀ n, IsOpen (U n)) ∧ s = ⋂ n, U n

/-- Σ⁰₂ 集：Fσ 集，可数个闭集之并。 -/
def Sigma02 {X : Type*} [TopologicalSpace X] (s : Set X) : Prop :=
  ∃ F : ℕ → Set X, (∀ n, IsClosed (F n)) ∧ s = ⋃ n, F n

end ParafiniteCongruence
