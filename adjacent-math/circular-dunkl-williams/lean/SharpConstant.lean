/-
Formalization scope: only the final one-variable optimization step of
`adjacent-math/circular-dunkl-williams/paper/SharpComplexL1PlaneConstant.md`
in Infinilux/xiaoti-kuangzuo.

The paper reduces the sharp circular Dunkl–Williams constant of the complex
ℓ¹ plane to the bound `(a+b)√(1+c) ≤ (1+e)√(2-e²)` with `e = a/b ∈ [0,1]`,
and then asserts that the last function attains its maximum on `[0,1]` at
the unique interior critical point `d = (√17 - 1)/4`, the root in `[0,1]`
of `2 - e - 2e² = 0`.  This file formalizes exactly that last step:

  for `e ∈ [0,1]`, `(1+e)√(2-e²) ≤ (1+d)√(2-d²)`, with equality iff `e = d`.

The Banach-space argument (dual formula, disk-to-circle maximum, the
segment estimate (1), and the case analysis in `r`) is NOT formalized here.

Proof: squaring, with `f(x) = (1+x)²(2-x²)` and `2d² + d - 2 = 0`, the
exact identity

  f(d) - f(e) = (d-e)² · (e² + 2e + 2 + d(2e + 5/2))
                - (d-e)(d + 3e + 4)(2d² + d - 2)/2

holds, and the bracketed factor is positive for `e, d ≥ 0`.  Hence
`f(e) ≤ f(d)` with equality iff `e = d`, and the claim follows since both
sides are nonnegative.
-/

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace CircularDunklWilliams

/-- The critical point `d = (√17 - 1)/4` from the paper. -/
noncomputable def d : ℝ := (Real.sqrt 17 - 1) / 4

lemma sqrt17_sq : Real.sqrt 17 ^ 2 = 17 :=
  Real.sq_sqrt (by norm_num)

lemma sqrt17_bounds : 4 < Real.sqrt 17 ∧ Real.sqrt 17 < 5 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

lemma d_pos : 0 < d := by
  unfold d
  have h := sqrt17_bounds.1
  linarith

lemma d_lt_one : d < 1 := by
  unfold d
  have h := sqrt17_bounds.2
  linarith

/-- `d` is the root in `[0,1]` of `2 - e - 2e² = 0`, i.e. `2d² + d - 2 = 0`. -/
lemma d_equation : 2 * d ^ 2 + d - 2 = 0 := by
  unfold d
  have h := sqrt17_sq
  nlinarith [h]

/-- The squared function `f(x) = ((1+x)√(2-x²))² = (1+x)²(2-x²)`. -/
lemma sq_eq (x : ℝ) (hx : x ^ 2 ≤ 2) :
    ((1 + x) * Real.sqrt (2 - x ^ 2)) ^ 2 = (1 + x) ^ 2 * (2 - x ^ 2) := by
  rw [mul_pow, Real.sq_sqrt (by linarith)]

/-- Key identity: `f(d) - f(e)` is `(d-e)²` times a factor that is
positive for `e ≥ 0`, using `2d² + d - 2 = 0`. -/
lemma sq_diff_eq (e : ℝ) :
    (1 + d) ^ 2 * (2 - d ^ 2) - (1 + e) ^ 2 * (2 - e ^ 2)
      = (d - e) ^ 2 * (e ^ 2 + 2 * e + 2 + d * (2 * e + 5 / 2)) := by
  have h := d_equation
  linear_combination (-(d - e) * (d + 3 * e + 4) / 2) * h

lemma factor_pos {e : ℝ} (he : 0 ≤ e) :
    0 < e ^ 2 + 2 * e + 2 + d * (2 * e + 5 / 2) := by
  have hd := d_pos
  positivity

/-- Main step: on `[0,1]`, `(1+e)√(2-e²)` is maximized at `e = d`. -/
theorem le_sharpConstant {e : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1) :
    (1 + e) * Real.sqrt (2 - e ^ 2) ≤ (1 + d) * Real.sqrt (2 - d ^ 2) := by
  have hd0 : 0 ≤ d := d_pos.le
  have hd1 : d ≤ 1 := d_lt_one.le
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_eq e (by nlinarith), sq_eq d (by nlinarith)]
  have hdiff := sq_diff_eq e
  have hnonneg : 0 ≤ (d - e) ^ 2 * (e ^ 2 + 2 * e + 2 + d * (2 * e + 5 / 2)) :=
    mul_nonneg (sq_nonneg _) (factor_pos he0).le
  linarith

/-- Equality holds exactly at `e = d`. -/
theorem eq_sharpConstant_iff {e : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1) :
    (1 + e) * Real.sqrt (2 - e ^ 2) = (1 + d) * Real.sqrt (2 - d ^ 2)
      ↔ e = d := by
  constructor
  · intro hEq
    have hd0 : 0 ≤ d := d_pos.le
    have hd1 : d ≤ 1 := d_lt_one.le
    have hsq : (1 + e) ^ 2 * (2 - e ^ 2) = (1 + d) ^ 2 * (2 - d ^ 2) := by
      have h := congrArg (· ^ 2) hEq
      rwa [sq_eq e (by nlinarith), sq_eq d (by nlinarith)] at h
    have hdiff := sq_diff_eq e
    have hprod : (d - e) ^ 2 * (e ^ 2 + 2 * e + 2 + d * (2 * e + 5 / 2)) = 0 := by
      linarith
    rcases mul_eq_zero.mp hprod with h | h
    · have : d - e = 0 := pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0) |>.mp h
      linarith
    · exact absurd h (ne_of_gt (factor_pos he0))
  · intro h
    rw [h]

end CircularDunklWilliams
