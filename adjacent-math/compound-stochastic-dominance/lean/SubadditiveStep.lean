/-
Formalization of one elementary step from
`adjacent-math/compound-stochastic-dominance/paper/IndependentValueAtRisk.md`
in Infinilux/xiaoti-kuangzuo: the subadditivity of the staircase function
`s(t) = ⌊t⌋ + min(10{t}, 1)` used in the first paragraph of the H*
counterexample construction.

Scope: only `s(t + u) ≤ s(t) + s(u)` for `t, u ≥ 0` (in fact the proof
needs no sign hypothesis). The VaR statements, the distributions built from
`s`, and the rest of the counterexample are not formalized.
-/
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

namespace CompoundStochasticDominance

/-- The staircase function `s(t) = ⌊t⌋ + min(10{t}, 1)` from the paper. -/
noncomputable def s (t : ℝ) : ℝ := ⌊t⌋ + min (10 * Int.fract t) 1

/-- Fractional-part inequality when there is no carry: for `α, β ∈ [0, 1)`
with `α + β < 1`, `min(10(α+β), 1) ≤ min(10α, 1) + min(10β, 1)`. -/
private lemma min_add_le {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    min (10 * (α + β)) 1 ≤ min (10 * α) 1 + min (10 * β) 1 := by
  rcases le_total (1 : ℝ) (10 * α) with h1 | h1 <;>
    rcases le_total (1 : ℝ) (10 * β) with h2 | h2 <;>
    simp only [min_eq_left h1, min_eq_right h1, min_eq_left h2, min_eq_right h2] <;>
    · have h3 : min (10 * (α + β)) 1 ≤ 1 := min_le_right _ _
      have h4 : min (10 * (α + β)) 1 ≤ 10 * (α + β) := min_le_left _ _
      linarith

/-- Fractional-part inequality with a carry: for `α, β ∈ [0, 1)` with
`α + β ≥ 1`, `1 + min(10(α+β-1), 1) ≤ min(10α, 1) + min(10β, 1)`.
Indeed the larger of `α, β` is at least `1/2`, so its `min` term equals `1`,
and `α + β - 1` is below the smaller one. -/
private lemma one_add_min_sub_le {α β : ℝ} (hα : α < 1) (hβ : β < 1)
    (h : 1 ≤ α + β) :
    1 + min (10 * (α + β - 1)) 1 ≤ min (10 * α) 1 + min (10 * β) 1 := by
  rcases le_total α β with hab | hab
  · -- β ≥ 1/2, so min(10β, 1) = 1, and α + β - 1 ≤ α.
    have hβ' : (1 : ℝ) ≤ 10 * β := by linarith
    rw [min_eq_right hβ']
    have h5 : min (10 * (α + β - 1)) 1 ≤ min (10 * α) 1 :=
      min_le_min (by linarith) le_rfl
    linarith
  · -- Symmetric: α ≥ 1/2, so min(10α, 1) = 1, and α + β - 1 ≤ β.
    have hα' : (1 : ℝ) ≤ 10 * α := by linarith
    rw [min_eq_right hα']
    have h5 : min (10 * (α + β - 1)) 1 ≤ min (10 * β) 1 :=
      min_le_min (by linarith) le_rfl
    linarith

/-- Main statement: the staircase function `s` is subadditive on
nonnegative reals, as asserted in the H* counterexample paragraph. -/
theorem s_subadditive {t u : ℝ} (_ht : 0 ≤ t) (_hu : 0 ≤ u) :
    s (t + u) ≤ s t + s u := by
  set α := Int.fract t with hαdef
  set β := Int.fract u with hβdef
  have hα0 : 0 ≤ α := Int.fract_nonneg t
  have hβ0 : 0 ≤ β := Int.fract_nonneg u
  have hα1 : α < 1 := Int.fract_lt_one t
  have hβ1 : β < 1 := Int.fract_lt_one u
  have ht' : t = ⌊t⌋ + α := (Int.floor_add_fract t).symm
  have hu' : u = ⌊u⌋ + β := (Int.floor_add_fract u).symm
  unfold s
  rcases lt_or_ge (α + β) 1 with h | h
  · -- No carry: ⌊t + u⌋ = ⌊t⌋ + ⌊u⌋ and {t + u} = α + β.
    have hfloor : ⌊t + u⌋ = ⌊t⌋ + ⌊u⌋ := by
      rw [Int.floor_eq_iff]
      constructor <;> push_cast <;> linarith
    have hfract : Int.fract (t + u) = α + β := by
      rw [Int.fract, hfloor]
      push_cast
      linarith [ht', hu']
    rw [hfloor, hfract]
    push_cast
    have := min_add_le hα0 hβ0
    linarith
  · -- Carry: ⌊t + u⌋ = ⌊t⌋ + ⌊u⌋ + 1 and {t + u} = α + β - 1.
    have hfloor : ⌊t + u⌋ = ⌊t⌋ + ⌊u⌋ + 1 := by
      rw [Int.floor_eq_iff]
      constructor <;> push_cast <;> linarith
    have hfract : Int.fract (t + u) = α + β - 1 := by
      rw [Int.fract, hfloor]
      push_cast
      linarith [ht', hu']
    rw [hfloor, hfract]
    push_cast
    have := one_add_min_sub_le hα1 hβ1 h
    linarith

end CompoundStochasticDominance
