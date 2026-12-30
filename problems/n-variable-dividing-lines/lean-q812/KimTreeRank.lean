import Mathlib.ModelTheory.Satisfiability

namespace KimTreeInstability
/-- Finite binary splitting rank for actual formula realizations. -/
def TreeRank {X Y : Type*} (φ : X → Y → Prop) : ℕ → Set X → Prop
  | 0, S => S.Nonempty
  | n+1, S => ∃ y : Y, TreeRank φ n {x ∈ S | φ x y} ∧
      TreeRank φ n {x ∈ S | ¬φ x y}

end KimTreeInstability
