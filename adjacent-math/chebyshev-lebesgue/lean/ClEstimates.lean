import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# 切比雪夫–勒贝格曲率：初等三角估计（原文 §2）

原文 `adjacent-math/chebyshev-lebesgue/paper/UniqueTransitions.md` §2 用到的
三条初等估计：`tan x / x` 在 `(0, π/2)` 严格递增（由此 `x ≤ π/4` 时
`tan x ≤ (4/π) x`）、`y / sin y ≥ 1 + y²/6`（`0 < y < π`，原文用 Euler
乘积，此处用等价的二阶导数论证）、平方和公式。
-/

open Real Finset

namespace ChebyshevLebesgue

/-- `sin x * cos x < x`（`x > 0`），由 `sin (2x) < 2x`。 -/
lemma cl_sin_mul_cos_lt {x : ℝ} (hx : 0 < x) : sin x * cos x < x := by
  have h := Real.sin_lt (show (0:ℝ) < 2 * x by linarith)
  rw [Real.sin_two_mul] at h
  linarith

/-- `tan x / x` 在 `(0, π/2)` 上的导数为正：
导数分子为 `x - sin x * cos x > 0`。 -/
lemma cl_deriv_tan_div_pos {x : ℝ} (hx : x ∈ Set.Ioo 0 (π / 2)) :
    0 < deriv (fun t => tan t / t) x := by
  obtain ⟨hx0, hx1⟩ := hx
  have hcos : 0 < cos x := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hx1⟩
  have hsin : 0 < sin x := sin_pos_of_pos_of_lt_pi hx0 (by linarith [pi_pos])
  -- tan = sin / cos，先算商的导数
  have htan : HasDerivAt tan (1 / cos x ^ 2) x := by
    have h := (Real.hasDerivAt_sin x).div (Real.hasDerivAt_cos x) (ne_of_gt hcos)
    have heq : tan = sin / cos := funext fun t => Real.tan_eq_sin_div_cos t
    rw [heq]
    convert h using 1
    field_simp
    have hsc := Real.sin_sq_add_cos_sq x
    linarith
  have h := htan.div (hasDerivAt_id' x) (ne_of_gt hx0)
  have hderiv : deriv (fun t => tan t / t) x
      = (1 / cos x ^ 2 * x - tan x * 1) / x ^ 2 := h.deriv
  rw [hderiv]
  rw [div_pos_iff]
  left
  constructor
  · -- (1/cos²)·x - tan x > 0
    rw [Real.tan_eq_sin_div_cos, sub_pos]
    simp only [mul_one]
    rw [div_lt_iff₀ hcos]
    have heq : (1 / cos x ^ 2 * x) * cos x = x / cos x := by
      field_simp
    rw [heq, lt_div_iff₀ hcos]
    exact cl_sin_mul_cos_lt hx0
  · positivity

/-- `x ∈ (0, π/4]` 时 `tan x ≤ (4/π) * x`（原文 §2：`tan` 凸性，
此处用 `tan x / x` 递增，`tan (π/4) / (π/4) = 4/π`）。 -/
lemma cl_tan_le {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ π / 4) :
    tan x ≤ (4 / π) * x := by
  rcases eq_or_lt_of_le hx1 with rfl | hlt
  · rw [Real.tan_pi_div_four]
    have h1 : (4 : ℝ) / π * (π / 4) = 1 := by field_simp
    rw [h1]
  · have hmono : StrictMonoOn (fun t => tan t / t) (Set.Icc x (π / 4)) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc x (π / 4))
      · apply ContinuousOn.div
        · intro t ht
          rw [Set.mem_Icc] at ht
          exact (Real.continuousAt_tan.mpr (by
            have hc : 0 < cos t :=
              cos_pos_of_mem_Ioo ⟨by linarith [pi_pos, hx0, ht.1], by linarith [pi_pos, ht.2]⟩
            exact ne_of_gt hc)).continuousWithinAt
        · exact continuousOn_id
        · intro t ht
          rw [Set.mem_Icc] at ht
          exact ne_of_gt (by linarith : (0:ℝ) < t)
      · intro t ht
        rw [interior_Icc] at ht
        exact cl_deriv_tan_div_pos ⟨by linarith [ht.1], by linarith [pi_pos, ht.2]⟩
    have hle := hmono (Set.left_mem_Icc.mpr (le_of_lt hlt))
      (Set.right_mem_Icc.mpr (le_of_lt hlt)) hlt
    change tan x / x < tan (π / 4) / (π / 4) at hle
    rw [Real.tan_pi_div_four] at hle
    have hπ : (0:ℝ) < π := pi_pos
    have hle2 : tan x < (1 / (π / 4)) * x := (div_lt_iff₀ hx0).mp hle
    have heq : (1 : ℝ) / (π / 4) = 4 / π := by field_simp
    rw [heq] at hle2
    exact le_of_lt hle2

/-- 辅助函数 `g t = 1 - (t/3) sin t - (1 + t²/6) cos t` 在 `(0, π)` 为正：
`g 0 = 0`，`g' t = (2/3 + t²/6) sin t - (2t/3) cos t > 0`
（`t < π/2` 用 `tan t ≥ t`，`t ≥ π/2` 用 `cos t ≤ 0`）。 -/
lemma cl_g_pos {y : ℝ} (hy0 : 0 < y) (hy1 : y < π) :
    0 < 1 - (y / 3) * sin y - (1 + y ^ 2 / 6) * cos y := by
  set g : ℝ → ℝ := fun t => 1 - (t / 3) * sin t - (1 + t ^ 2 / 6) * cos t with hg
  have hderiv : ∀ t : ℝ, HasDerivAt g
      ((2 / 3 + t ^ 2 / 6) * sin t - (2 * t / 3) * cos t) t := by
    intro t
    have h1 : HasDerivAt (fun t => (t / 3) * sin t)
        ((1 / 3) * sin t + (t / 3) * cos t) t := by
      have h := ((hasDerivAt_id' t).div_const 3).mul (Real.hasDerivAt_sin t)
      convert h using 1 <;> ring
    have h2 : HasDerivAt (fun t => (1 + t ^ 2 / 6) * cos t)
        ((t / 3) * cos t - (1 + t ^ 2 / 6) * sin t) t := by
      have hp : HasDerivAt (fun t : ℝ => 1 + t ^ 2 / 6) (t / 3) t := by
        have h := ((hasDerivAt_id' t).pow 2).div_const 6
        have h' := (hasDerivAt_const t (1:ℝ)).add h
        convert h' using 1 <;> ring
      have h := hp.mul (Real.hasDerivAt_cos t)
      convert h using 1 <;> ring
    have h := ((hasDerivAt_const t (1:ℝ)).sub h1).sub h2
    refine h.congr_deriv ?_
    ring
  have hmono : StrictMonoOn g (Set.Icc 0 y) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 y)
    · intro t _
      exact (hderiv t).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hderiv t).deriv]
      have hsin : 0 < sin t := sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2, hy1])
      rcases lt_or_ge t (π / 2) with ht2 | ht2
      · have hcos : 0 < cos t := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos, ht.1], ht2⟩
        have htan : t ≤ tan t := Real.le_tan (le_of_lt ht.1) ht2
        rw [Real.tan_eq_sin_div_cos, le_div_iff₀ hcos] at htan
        nlinarith [htan, hsin, ht.1, sq_pos_of_pos ht.1]
      · have hcos : cos t ≤ 0 := by
          rcases eq_or_lt_of_le ht2 with rfl | hlt
          · simp [Real.cos_pi_div_two]
          · exact le_of_lt (Real.cos_neg_of_pi_div_two_lt_of_lt hlt (by linarith [ht.2, hy1]))
        nlinarith [hsin, hcos, ht.1, sq_pos_of_pos ht.1]
  have hlt := hmono (Set.left_mem_Icc.mpr (le_of_lt hy0))
    (Set.right_mem_Icc.mpr (le_of_lt hy0)) hy0
  have hg0 : g 0 = 0 := by simp [hg]
  rw [hg0] at hlt
  exact hlt

/-- `1 + y²/6 ≤ y / sin y`（`0 < y < π`），原文 §2 由 Euler 乘积得到；
此处对 `f y = y - (1 + y²/6) sin y` 用 `f' = g > 0`、`f 0 = 0`。 -/
lemma cl_sin_bound {y : ℝ} (hy0 : 0 < y) (hy1 : y < π) :
    1 + y ^ 2 / 6 ≤ y / sin y := by
  set f : ℝ → ℝ := fun t => t - (1 + t ^ 2 / 6) * sin t with hf
  have hderiv : ∀ t : ℝ, HasDerivAt f
      (1 - (t / 3) * sin t - (1 + t ^ 2 / 6) * cos t) t := by
    intro t
    have hp : HasDerivAt (fun t : ℝ => 1 + t ^ 2 / 6) (t / 3) t := by
      have h := ((hasDerivAt_id' t).pow 2).div_const 6
      have h' := (hasDerivAt_const t (1:ℝ)).add h
      convert h' using 1 <;> ring
    have h := (hasDerivAt_id' t).sub (hp.mul (Real.hasDerivAt_sin t))
    refine h.congr_deriv ?_
    ring
  have hmono : StrictMonoOn f (Set.Icc 0 y) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 y)
    · intro t _
      exact (hderiv t).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hderiv t).deriv]
      exact cl_g_pos ht.1 (by linarith [ht.2, hy1])
  have hlt := hmono (Set.left_mem_Icc.mpr (le_of_lt hy0))
    (Set.right_mem_Icc.mpr (le_of_lt hy0)) hy0
  have hf0 : f 0 = 0 := by simp [hf]
  rw [hf0] at hlt
  have hsin : 0 < sin y := sin_pos_of_pos_of_lt_pi hy0 hy1
  rw [le_div_iff₀ hsin]
  have : f y = y - (1 + y ^ 2 / 6) * sin y := rfl
  rw [this] at hlt
  linarith

/-- 平方和 `Σ_{l=1}^j l² = j (j+1) (2j+1) / 6`。 -/
lemma cl_sum_sq (j : ℕ) :
    ∑ r ∈ Finset.range j, ((r : ℝ) + 1) ^ 2
      = (j : ℝ) * (j + 1) * (2 * j + 1) / 6 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

end ChebyshevLebesgue
