/-
Finite-dimensional criterion for maximal first-sphere eccentricity.

Source: `adjacent-math/double-sphere-property/paper/FirstSphereDualFaceCriterion.md`
in the xiaoti-kuangzuo repository (Peralta–Saavedra, Problem 10.13).

Scope of this file: only the opening criterion. For a unit vector `x` in a
finite-dimensional real normed space, there is a unit vector `y` with
`‖x + y‖ = ‖x - y‖ = 2` if and only if the dual face
`J(x) = {f : ‖f‖ = 1, f x = 1}` has diameter two, i.e. there are unit
functionals `f, g` with `f x = g x = 1` and `‖f - g‖ = 2`.

Not formalized: the real-planar classification (smooth or parallelogram unit
ball) and the finite polyhedral edge-length criterion from the same note.
-/

import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Module.FiniteDimension

open Metric

namespace DoubleSphereProperty

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- A unit functional applied to a unit vector is at most `1`. -/
private lemma apply_le_one {f : StrongDual ℝ E} {z : E}
    (hf : ‖f‖ = 1) (hz : ‖z‖ = 1) : f z ≤ 1 := by
  have h := f.le_opNorm z
  rw [hf, hz, mul_one] at h
  exact le_trans (le_abs_self _) h

/-- Forward direction: norming functionals for `x + y` and `x - y` lie in the
dual face `J(x)` at distance two. This direction needs no finite
dimensionality. -/
theorem exists_dual_face_pair_of_exists_unit {x : E} (hx : ‖x‖ = 1)
    (h : ∃ y : E, ‖y‖ = 1 ∧ ‖x + y‖ = 2 ∧ ‖x - y‖ = 2) :
    ∃ f g : StrongDual ℝ E, ‖f‖ = 1 ∧ ‖g‖ = 1 ∧ f x = 1 ∧ g x = 1 ∧
      ‖f - g‖ = 2 := by
  obtain ⟨y, hy, hplus, hminus⟩ := h
  -- Norming functional for `x + y`.
  obtain ⟨g, hg, hgxy⟩ := exists_dual_vector ℝ (x + y) (by rw [hplus]; norm_num)
  rw [hplus, map_add] at hgxy
  norm_num at hgxy
  have hgx : g x ≤ 1 := apply_le_one hg hx
  have hgy : g y ≤ 1 := apply_le_one hg hy
  have hg_x : g x = 1 := by linarith
  have hg_y : g y = 1 := by linarith
  -- Norming functional for `x - y`.
  obtain ⟨f, hf, hfxy⟩ := exists_dual_vector ℝ (x - y) (by rw [hminus]; norm_num)
  rw [hminus, map_sub] at hfxy
  norm_num at hfxy
  have hfx : f x ≤ 1 := apply_le_one hf hx
  have hfy : -1 ≤ f y := by
    have := apply_le_one hf (z := -y) (by rw [norm_neg]; exact hy)
    rw [map_neg] at this
    linarith
  have hf_x : f x = 1 := by linarith
  have hf_y : f y = -1 := by linarith
  refine ⟨f, g, hf, hg, hf_x, hg_x, le_antisymm ?_ ?_⟩
  · calc ‖f - g‖ ≤ ‖f‖ + ‖g‖ := norm_sub_le f g
      _ = 2 := by rw [hf, hg]; norm_num
  · have h := (f - g).le_opNorm y
    rw [hy, mul_one] at h
    have hval : (f - g) y = -2 := by
      rw [sub_apply, hf_y, hg_y]; norm_num
    rw [hval] at h
    simpa using h

/-- Reverse direction: finite dimensionality makes the closed unit ball
compact, so `f - g` attains its norm `2` at some `y` in the ball; then
`f y = 1`, `g y = -1`, `‖y‖ = 1`, and `‖x ± y‖ = 2`. -/
theorem exists_unit_of_exists_dual_face_pair {x : E} (hx : ‖x‖ = 1)
    (h : ∃ f g : StrongDual ℝ E, ‖f‖ = 1 ∧ ‖g‖ = 1 ∧ f x = 1 ∧ g x = 1 ∧
      ‖f - g‖ = 2) :
    ∃ y : E, ‖y‖ = 1 ∧ ‖x + y‖ = 2 ∧ ‖x - y‖ = 2 := by
  obtain ⟨f, g, hf, hg, hfx, hgx, hfg⟩ := h
  -- `f - g` attains its maximum on the compact closed unit ball.
  obtain ⟨y, hyball, hymax⟩ :=
    (isCompact_closedBall (0 : E) 1).exists_isMaxOn
      ⟨0, by simp⟩ (f - g).continuous.continuousOn
  rw [mem_closedBall, dist_zero_right] at hyball
  -- The maximum value is `‖f - g‖ = 2`: the maximizer bounds the operator norm.
  have h0 : (0 : ℝ) ≤ (f - g) y := by
    have := hymax (mem_closedBall_self (by norm_num : (0:ℝ) ≤ 1))
    simpa using this
  have hnorm_le : ‖f - g‖ ≤ (f - g) y := by
    apply ContinuousLinearMap.opNorm_le_bound _ h0
    intro z
    by_cases hz : z = 0
    · simp [hz]
    · have hzn : (0 : ℝ) < ‖z‖ := norm_pos_iff.mpr hz
      have key : ∀ w : E, ‖w‖ ≤ 1 → (f - g) w ≤ (f - g) y := by
        intro w hw
        exact hymax (by rwa [mem_closedBall, dist_zero_right])
      have h1 := key (‖z‖⁻¹ • z) (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hzn),
          inv_mul_cancel₀ (ne_of_gt hzn)])
      have h2 := key (-(‖z‖⁻¹ • z)) (by
        rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hzn),
          inv_mul_cancel₀ (ne_of_gt hzn)])
      rw [map_smul] at h1
      rw [map_neg, map_smul] at h2
      simp only [smul_eq_mul] at h1 h2
      have habs : |(f - g) z| ≤ (f - g) y * ‖z‖ := by
        rw [abs_le]
        constructor
        · have h2' := mul_le_mul_of_nonneg_left h2 (le_of_lt hzn)
          rw [mul_neg, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt hzn), one_mul] at h2'
          linarith
        · have h1' := mul_le_mul_of_nonneg_left h1 (le_of_lt hzn)
          rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hzn), one_mul] at h1'
          linarith
      rwa [Real.norm_eq_abs]
  have hval : (f - g) y = 2 := by
    have hle : (f - g) y ≤ 2 := by
      have h := (f - g).le_opNorm y
      rw [hfg] at h
      refine le_trans (le_abs_self _) (le_trans h ?_)
      nlinarith [hyball]
    rw [hfg] at hnorm_le
    linarith
  rw [sub_apply] at hval
  -- Hence `f y = 1` and `g y = -1`, and `y` is a unit vector.
  have hfy : f y ≤ 1 := by
    have h := f.le_opNorm y
    rw [hf, one_mul] at h
    exact le_trans (le_abs_self _) (le_trans h hyball)
  have hgy : -1 ≤ g y := by
    have h := g.le_opNorm y
    rw [hg, one_mul] at h
    have := neg_le_of_abs_le (le_trans h hyball)
    linarith
  have hf_y : f y = 1 := by linarith
  have hg_y : g y = -1 := by linarith
  have hy : ‖y‖ = 1 := by
    have h := f.le_opNorm y
    rw [hf, one_mul, hf_y] at h
    simp at h
    linarith
  refine ⟨y, hy, le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · calc ‖x + y‖ ≤ ‖x‖ + ‖y‖ := norm_add_le x y
      _ = 2 := by rw [hx, hy]; norm_num
  · have h := f.le_opNorm (x + y)
    rw [hf, one_mul, map_add, hfx, hf_y] at h
    norm_num at h
    exact h
  · calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
      _ = 2 := by rw [hx, hy]; norm_num
  · have h := g.le_opNorm (x - y)
    rw [hg, one_mul, map_sub, hgx, hg_y] at h
    norm_num at h
    exact h

/-- The criterion: for a unit vector `x` in a finite-dimensional real normed
space, some unit `y` satisfies `‖x + y‖ = ‖x - y‖ = 2` (maximal first-sphere
eccentricity) if and only if the dual face `J(x)` has diameter two. -/
theorem exists_unit_iff_exists_dual_face_pair {x : E} (hx : ‖x‖ = 1) :
    (∃ y : E, ‖y‖ = 1 ∧ ‖x + y‖ = 2 ∧ ‖x - y‖ = 2) ↔
    ∃ f g : StrongDual ℝ E, ‖f‖ = 1 ∧ ‖g‖ = 1 ∧ f x = 1 ∧ g x = 1 ∧
      ‖f - g‖ = 2 :=
  ⟨exists_dual_face_pair_of_exists_unit hx,
   exists_unit_of_exists_dual_face_pair hx⟩

end DoubleSphereProperty
