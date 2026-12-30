import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Logic.Equiv.Basic
import Mathlib.Data.Finset.Lattice.Fold

/-! Finite cutting-stock instance credited to Ripatti–Kartak (2020),
Table 1. All finite checks here use kernel reduction, not native_decide. -/
namespace FiniteDivision

def weight : Fin 6 → ℕ := ![2,2,3,7,8,10]
abbrev Item := Σ r : Fin 6, Fin (weight r)

/-- Assignment of the two labeled copies to the four labeled bins. -/
def doubleBin (e : Fin 2) (r : Fin 6) : Fin 2 × Fin 2 :=
  if r = 5 then (0,e)
  else if r = 2 then (0,0)
  else if r = 0 then (0,1)
  else if r = 1 then (e,1)
  else if r = 4 then (1,0)
  else (1,1)

/- The table above cannot be divided into two bins of capacity 16. -/
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem no_two_bins :
    ∀ d : Fin 6 → Fin 2, ∃ j : Fin 2, 16 < Fintype.card {s : Item // d s.1 = j} := by
  decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem doubled_bins :
    ∀ j : Fin 2 × Fin 2, Fintype.card {s : Fin 2 × Item // doubleBin s.1 s.2.1 = j} = 16 := by
  decide

def nearBin (r : Fin 6) : Fin 2 := if r=3 ∨ r=5 then 0 else 1

theorem near_bins : ∀ j : Fin 2, Fintype.card {s : Item // nearBin s.1 = j} ≤ 17 := by
  decide

#print axioms no_two_bins
#print axioms doubled_bins
#print axioms near_bins

end FiniteDivision
