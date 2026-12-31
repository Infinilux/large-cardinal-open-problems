import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic.Linarith

/-!
# 对偶空间 SBCP 的抽象充分条件

形式化范围：原文 `UniformRadiusCircleCover.md` 补充段第一段的抽象几何充分条件。
设 `Y` 为实赋范空间（原文设 Banach，证明不用完备性，故取最弱强度），
可数集 `Γ ⊆ S_Y` 正分离非零泛函，且有公共常数 `c > 0` 使每点 `x ∈ Γ`
配有单位泛函 `g_x` 满足 `1 - g_x y ≥ c‖y - x‖`（`y ∈ B_Y`），
则对偶 `Y*` 有 SBCP：存在 `R > 0` 与可数个范数恰为 `R` 的中心，
半径 `R` 的开球覆盖 `S_{Y*}`。

未做部分：弦距离 Lipschitz 圆 `Lip₀(T)` 本身的构造与估计、
自由空间 `F(T)` 上分子集验证该条件、UBCP 失败的引用结论。
-/

namespace Sbcp

universe u

variable {Y : Type u} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- SBCP：存在 `R > 0` 与可数族中心（范数恰为 `R`），
半径 `R` 的开球覆盖对偶单位球面。 -/
def HasSbcp (Y : Type u) [NormedAddCommGroup Y] [NormedSpace ℝ Y] : Prop :=
  ∃ R > 0, ∃ (ι : Type u) (_ : Countable ι) (f : ι → (Y →L[ℝ] ℝ)),
    (∀ i, ‖f i‖ = R) ∧ ∀ φ : Y →L[ℝ] ℝ, ‖φ‖ = 1 → ∃ i, ‖φ - f i‖ < R

/-- 抽象充分条件（原文补充段）：可数 `Γ ⊆ S_Y` 正分离非零泛函，
且有公共 `c > 0` 使每 `x ∈ Γ` 有单位泛函 `g_x` 满足
`c‖y - x‖ ≤ 1 - g_x y` 对一切 `y ∈ B_Y`，则 `Y*` 有 SBCP。 -/
theorem sbcp_of_sep_gap {Γ : Set Y} (hΓ : Γ.Countable)
    (hΓs : ∀ x ∈ Γ, ‖x‖ = 1)
    (hsep : ∀ φ : Y →L[ℝ] ℝ, φ ≠ 0 → ∃ x ∈ Γ, 0 < φ x)
    {c : ℝ} (hc : 0 < c)
    (hg : ∀ x ∈ Γ, ∃ g : Y →L[ℝ] ℝ, ‖g‖ = 1 ∧
      ∀ y : Y, ‖y‖ ≤ 1 → c * ‖y - x‖ ≤ 1 - g y) :
    HasSbcp Y := by
  -- 每点取定一个 `g_x`；中心族以 `Γ` 本身为指标，可数性即 `hΓ`
  choose g hg₁ hg₂ using fun x : Γ => hg x x.2
  -- 原文取 `R ≥ 1/c`；再与 `1` 取大，保证 `R - φ x ≥ 0`
  set R := max c⁻¹ 1 with hR
  have hR0 : 0 < R := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hRc : 1 ≤ R * c := by
    have h := mul_le_mul_of_nonneg_right (le_max_left c⁻¹ 1) hc.le
    rwa [inv_mul_cancel₀ hc.ne'] at h
  refine ⟨R, hR0, ↥Γ, hΓ.to_subtype, fun x => R • g x, fun x => ?_, fun φ hφ => ?_⟩
  · rw [norm_smul, hg₁ x, mul_one, Real.norm_of_nonneg hR0.le]
  · -- 正分离给出 `x ∈ Γ` 使 `φ x > 0`，用中心 `R • g_x` 的球覆盖 `φ`
    obtain ⟨x, hxΓ, hx⟩ := hsep φ (fun h => by simp [h] at hφ)
    refine ⟨⟨x, hxΓ⟩, ?_⟩
    -- 核心估计：`y ∈ B_Y` 时 `(R • g_x - φ) y ≤ R - φ x`。
    -- 原文：`R g_x y - φ y ≤ R - φ x - (R c - 1)‖y - x‖ ≤ R - φ x`
    have key : ∀ y : Y, ‖y‖ ≤ 1 → (R • g ⟨x, hxΓ⟩ - φ) y ≤ R - φ x := by
      intro y hy
      have h1 : R * g ⟨x, hxΓ⟩ y ≤ R - R * c * ‖y - x‖ := by
        have h := mul_le_mul_of_nonneg_left (hg₂ ⟨x, hxΓ⟩ y hy) hR0.le
        linarith [h]
      have h2 : φ x - ‖y - x‖ ≤ φ y := by
        have h := ContinuousLinearMap.le_opNorm φ (y - x)
        rw [hφ, one_mul, Real.norm_eq_abs] at h
        have h' : φ y = φ x + φ (y - x) := by
          rw [map_sub]; ring
        linarith [neg_le_of_abs_le h]
      simp only [sub_apply, smul_apply,
        smul_eq_mul]
      nlinarith [norm_nonneg (y - x)]
    -- 对称性（`y ↦ -y`）把单侧估计变成范数估计，缩放推广到一切 `y`
    have hφx : φ x ≤ R := by
      have h := ContinuousLinearMap.le_opNorm φ x
      rw [hφ, hΓs x hxΓ, mul_one, Real.norm_eq_abs] at h
      exact le_trans (le_trans (le_abs_self _) h) (le_max_right _ _)
    have hnorm : ‖R • g ⟨x, hxΓ⟩ - φ‖ ≤ R - φ x := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun y => ?_
      rcases eq_or_ne y 0 with rfl | hy
      · simp
      · set z := ‖y‖⁻¹ • y with hz
        have hz1 : ‖z‖ = 1 := by
          rw [hz, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg y)),
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]
        have habs : |(R • g ⟨x, hxΓ⟩ - φ) z| ≤ R - φ x := by
          refine abs_le.mpr ⟨?_, key z hz1.le⟩
          have h := key (-z) (by rw [norm_neg, hz1])
          rw [map_neg] at h
          linarith
        have hyz : y = ‖y‖ • z := by
          rw [hz, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hy), one_smul]
        calc ‖(R • g ⟨x, hxΓ⟩ - φ) y‖
            = ‖y‖ * |(R • g ⟨x, hxΓ⟩ - φ) z| := by
              nth_rewrite 1 [hyz]; rw [map_smul, norm_smul, Real.norm_of_nonneg (norm_nonneg y),
                Real.norm_eq_abs]
          _ ≤ ‖y‖ * (R - φ x) :=
              mul_le_mul_of_nonneg_left habs (norm_nonneg y)
          _ = (R - φ x) * ‖y‖ := mul_comm _ _
    rw [norm_sub_rev]
    linarith

end Sbcp
