import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# 弦距离 Lipschitz 圆的 SBCP（整题）

原文 `UniformRadiusCircleCover.md` 主定理：弦距离 `d(z,w)=|z-w|` 下
`X = Lip₀(T)` 有 SBCP。编码：`T` 用角度坐标 `ℝ` 表示，`Lip₀(T)` 的元即
`2π` 周期、`f 0 = 0` 的实函数，范数即弦斜率上确界
`sup |f x - f y| / chord x y`，其中 `chord x y = 2|sin((x-y)/2)|` 为弦距离、
`arc x y` 为较短弧距离。主定理 `lcs_main` 给出 `R > 0` 与可数族周期函数
`g_j`（`g_j 0 = 0`、斜率 `≤ 1` 且在某有序对取等，即范数恰为一），使每个
斜率 `≤ 1` 的非常值周期 `f`（特别每个单位球面元）满足
`‖R g_j - f‖ ≤ R - δ < R`（斜率形式），即半径 `R` 的球 `B(R g_j, R)`
覆盖单位球面。证明完全按原文：profile `g_L`、唯一赋范对、一致局部斜率
间隙、一致远程间隙（小弧长用 `c₁` 界、大弧长用紧性）、稠密对分离。

补充段抽象充分条件见文件末 `lcs_sbcp_of_sep_gap`。补充段中自由空间
`F(T)` 分子验证与引用源定理的 UBCP 失败不在本文件（原文自注
「Supplement, not separately counted」；UBCP 失败为引用结论）。
-/

open Real Set

namespace Lcs

/-- 弦距离（角度坐标）。 -/
noncomputable def lcs_chord (x y : ℝ) : ℝ := 2 * |sin ((x - y) / 2)|

/-- 较短弧距离。 -/
noncomputable def lcs_arc (x y : ℝ) : ℝ := ‖((x - y : ℝ) : AddCircle (2 * π))‖

/-- 斜率 `≤ 1`（范数 `≤ 1` 的斜率形式）。 -/
noncomputable def lcs_Lip (f : ℝ → ℝ) : Prop := ∀ x y, |f x - f y| ≤ lcs_chord x y

/-- `D_L = 2 sin(L/2)`。 -/
noncomputable def lcs_D (L : ℝ) : ℝ := 2 * sin (L / 2)

/-- `c₁ = D_L / L`。 -/
noncomputable def lcs_c₁ (L : ℝ) : ℝ := lcs_D L / L

/-- `c₂ = D_L / (2π - L)`。 -/
noncomputable def lcs_c₂ (L : ℝ) : ℝ := lcs_D L / (2 * π - L)

/-- profile `g_L` 在 `[0, 2π]` 上的公式，写成两仿射函数之 max
（原文分段定义与此恒等），便于连续性与 Lipschitz 估计。 -/
noncomputable def lcs_G (L θ : ℝ) : ℝ := max (lcs_D L - lcs_c₁ L * θ) (lcs_c₂ L * (θ - L))

/-- 角度代表元 `[0, 2π)`。 -/
noncomputable def lcs_rep (θ : ℝ) : ℝ := toIcoMod (show (0 : ℝ) < 2 * π by positivity) 0 θ

/-- 周期化 profile。 -/
noncomputable def lcs_g (L θ : ℝ) : ℝ := lcs_G L (lcs_rep θ)

variable {L : ℝ}

lemma lcs_L_pos (hL : L ∈ Icc (π / 2) π) : 0 < L := by linarith [hL.1, pi_pos]

lemma lcs_D_pos (hL : L ∈ Icc (π / 2) π) : 0 < lcs_D L := by
  unfold lcs_D
  have h1 : 0 < L / 2 := by linarith [hL.1, pi_pos]
  have h2 : L / 2 ≤ π / 2 := by linarith [hL.2]
  have : 0 < sin (L / 2) := sin_pos_of_pos_of_lt_pi h1 (by linarith [pi_pos])
  positivity

lemma lcs_c₁_pos (hL : L ∈ Icc (π / 2) π) : 0 < lcs_c₁ L :=
  div_pos (lcs_D_pos hL) (lcs_L_pos hL)

lemma lcs_c₂_pos (hL : L ∈ Icc (π / 2) π) : 0 < lcs_c₂ L := by
  apply div_pos (lcs_D_pos hL)
  linarith [hL.2, pi_pos]

lemma lcs_c₂_le_c₁ (hL : L ∈ Icc (π / 2) π) : lcs_c₂ L ≤ lcs_c₁ L := by
  unfold lcs_c₂ lcs_c₁
  apply div_le_div_of_nonneg_left (lcs_D_pos hL).le (lcs_L_pos hL)
  linarith [hL.2]

lemma lcs_c₁_mul (hL : L ∈ Icc (π / 2) π) : lcs_c₁ L * L = lcs_D L :=
  div_mul_cancel₀ _ (lcs_L_pos hL).ne'

lemma lcs_c₂_mul (hL : L ∈ Icc (π / 2) π) : lcs_c₂ L * (2 * π - L) = lcs_D L := by
  apply div_mul_cancel₀
  linarith [hL.2, pi_pos]

/-- `sin z / z` 在 `(0, π/2]` 严格递减（原文斜率严格小于一的依据）。 -/
lemma lcs_strictAnti_sin_div : StrictAntiOn (fun z => sin z / z) (Ioc 0 (π / 2)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioc 0 (π / 2))
  · -- 连续性：`Ioc` 上分母非零
    apply ContinuousOn.div continuous_sin.continuousOn continuousOn_id
    intro z hz
    exact ne_of_gt hz.1
  · intro z hz
    rw [interior_Ioc] at hz
    have hz0 : 0 < z := hz.1
    have hz2 : z < π / 2 := hz.2
    have hcos : 0 < cos z := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hz2⟩
    have htan : z < tan z := lt_tan hz0 hz2
    have hsin : z * cos z < sin z := by
      rw [tan_eq_sin_div_cos] at htan
      have := (lt_div_iff₀ hcos).mp htan
      linarith [this]
    have hderiv : deriv (fun z => sin z / z) z = (z * cos z - sin z) / z ^ 2 := by
      have h := ((hasDerivAt_sin z).div (hasDerivAt_id z) (ne_of_gt hz0)).deriv
      rw [show (fun z => sin z / z) = sin / id from rfl, h]
      simp; ring
    rw [hderiv]
    apply div_neg_of_neg_of_pos _ (by positivity)
    linarith [hsin]

/-- `c₁ = sin(L/2)/(L/2) ≤ 91/100`（原文 `c₁ ≤ 2√2/π < 1` 的数值形式）。 -/
lemma lcs_c₁_le (hL : L ∈ Icc (π / 2) π) : lcs_c₁ L ≤ 91 / 100 := by
  have hz : π / 4 ≤ L / 2 := by linarith [hL.1]
  have hz2 : L / 2 ≤ π / 2 := by linarith [hL.2]
  have hanti := lcs_strictAnti_sin_div.antitoneOn
    (show π / 4 ∈ Ioc 0 (π / 2) by constructor <;> linarith [pi_pos])
    (show L / 2 ∈ Ioc 0 (π / 2) by constructor <;> linarith [hL.1, pi_pos])
    hz
  -- `c₁ = sin(L/2)/(L/2) ≤ sin(π/4)/(π/4) = 2√2/π ≤ 91/100`
  have hc₁ : lcs_c₁ L = sin (L / 2) / (L / 2) := by
    unfold lcs_c₁ lcs_D
    field_simp
  have hsin4 : sin (π / 4) = Real.sqrt 2 / 2 := sin_pi_div_four
  rw [hc₁]
  refine le_trans hanti ?_
  rw [hsin4]
  have hsqrt : Real.sqrt 2 < 1.42 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hpi : (3.14 : ℝ) < π := pi_gt_d2
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < π / 4)]
  nlinarith [hsqrt, hpi, pi_pos]

/-! ## 弧距离、弦距离、代表元 -/

lemma lcs_arc_nonneg (x y : ℝ) : 0 ≤ lcs_arc x y := norm_nonneg _

lemma lcs_arc_le_pi (x y : ℝ) : lcs_arc x y ≤ π := by
  unfold lcs_arc
  have h := AddCircle.norm_le_half_period (2 * π)
    (x := ((x - y : ℝ) : AddCircle (2 * π))) (ne_of_gt (by positivity))
  rw [abs_of_pos (by positivity : (0:ℝ) < 2 * π)] at h
  linarith [h]

lemma lcs_arc_le_abs (x y : ℝ) : lcs_arc x y ≤ |x - y| := by
  by_cases h : |x - y| ≤ π
  · unfold lcs_arc
    have heq : ‖((x - y : ℝ) : AddCircle (2 * π))‖ = |x - y| :=
      (AddCircle.norm_coe_eq_abs_iff (2 * π) (ne_of_gt (by positivity))).mpr (by
        rw [abs_of_pos (by positivity : (0:ℝ) < 2 * π)]; linarith [h])
    exact le_of_eq heq
  · exact le_trans (lcs_arc_le_pi x y) (le_of_not_ge h)

lemma lcs_chord_nonneg (x y : ℝ) : 0 ≤ lcs_chord x y := by
  unfold lcs_chord; positivity

lemma lcs_chord_le_two (x y : ℝ) : lcs_chord x y ≤ 2 := by
  unfold lcs_chord
  have := abs_sin_le_one ((x - y) / 2)
  linarith

/-- 弦距离由弧距离决定：`chord = 2 sin(arc/2)`。 -/
lemma lcs_chord_eq (x y : ℝ) : lcs_chord x y = 2 * sin (lcs_arc x y / 2) := by
  set k := round ((2 * π)⁻¹ * (x - y)) with hk
  have harc : lcs_arc x y = |(x - y) - k * (2 * π)| := by
    unfold lcs_arc
    rw [AddCircle.norm_eq]
  have hu : |((x - y) / 2) - k * π| ≤ π / 2 := by
    have h1 : ((x - y) / 2) - k * π = ((x - y) - k * (2 * π)) / 2 := by ring
    rw [h1, abs_div]
    have h2 := lcs_arc_le_pi x y
    rw [harc] at h2
    norm_num
    linarith [h2]
  have hsinabs : sin |((x - y) / 2) - k * π| = |sin ((x - y) / 2)| := by
    have h1 := sin_sub_int_mul_pi ((x - y) / 2) k
    have habs : |sin (((x - y) / 2) - k * π)| = |sin ((x - y) / 2)| := by
      rw [h1]; simp [abs_mul]
    by_cases hs : 0 ≤ ((x - y) / 2) - k * π
    · rw [abs_of_nonneg hs]
      exact (abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi hs
        (le_trans (le_abs_self _) (le_trans hu (by linarith [pi_pos]))))).symm.trans habs
    · push_neg at hs
      rw [abs_of_neg hs]
      have h2 : sin (-(((x - y) / 2) - k * π)) =
          |sin (((x - y) / 2) - k * π)| := by
        rw [← abs_neg (sin (((x - y) / 2) - k * π)), ← sin_neg]
        exact (abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi (by linarith [hs])
          (le_trans (neg_le_abs _) (le_trans hu (by linarith [pi_pos]))))).symm
      exact h2.trans habs
  unfold lcs_chord
  rw [harc]
  have h1 : |(x - y) - k * (2 * π)| / 2 = |((x - y) / 2) - k * π| := by
    rw [show (x - y) / 2 - k * π = ((x - y) - k * (2 * π)) / 2 by ring, abs_div]
    norm_num
  rw [h1, hsinabs]

lemma lcs_chord_le_arc (x y : ℝ) : lcs_chord x y ≤ lcs_arc x y := by
  rw [lcs_chord_eq]
  have h := sin_le (show (0:ℝ) ≤ lcs_arc x y / 2 by
    have := lcs_arc_nonneg x y; linarith)
  linarith

lemma lcs_rep_mem (θ : ℝ) : lcs_rep θ ∈ Ico 0 (2 * π) :=
  toIcoMod_mem_Ico' _ _

lemma lcs_rep_eq_self {θ : ℝ} (hθ : θ ∈ Ico 0 (2 * π)) : lcs_rep θ = θ := by
  unfold lcs_rep
  exact (toIcoMod_eq_self _).mpr (by simpa using hθ)

/-- `θ` 与代表元差 `2π` 整数倍。 -/
lemma lcs_exists_sub_rep (θ : ℝ) : ∃ k : ℤ, θ = lcs_rep θ + k * (2 * π) := by
  refine ⟨toIcoDiv (show (0:ℝ) < 2 * π by positivity) 0 θ, ?_⟩
  have h := toIcoMod_add_toIcoDiv_mul (show (0:ℝ) < 2 * π by positivity) (0 : ℝ) θ
  unfold lcs_rep
  exact h.symm

/-- 余类加 `2π` 整数倍不变。 -/
lemma lcs_coe_add_zsmul (x : ℝ) (k : ℤ) :
    ((x + k * (2 * π) : ℝ) : AddCircle (2 * π)) = (x : AddCircle (2 * π)) := by
  rw [show x + k * (2 * π) = x + k • (2 * π) by simp [zsmul_eq_mul],
    AddCircle.coe_add, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, add_zero]

lemma lcs_arc_add_period_left (x y : ℝ) : lcs_arc (x + 2 * π) y = lcs_arc x y := by
  unfold lcs_arc
  congr 1
  have : ((x + 2 * π - y : ℝ) : AddCircle (2 * π)) = ((x - y : ℝ) : AddCircle (2 * π)) := by
    rw [show x + 2 * π - y = (x - y) + 2 * π by ring, AddCircle.coe_add_period]
  rw [this]

lemma lcs_arc_add_zsmul_left (x y : ℝ) (k : ℤ) :
    lcs_arc (x + k * (2 * π)) y = lcs_arc x y := by
  unfold lcs_arc
  congr 1
  rw [show x + k * (2 * π) - y = (x - y) + k * (2 * π) by ring, lcs_coe_add_zsmul]

lemma lcs_arc_add_zsmul_right (x y : ℝ) (k : ℤ) :
    lcs_arc x (y + k * (2 * π)) = lcs_arc x y := by
  unfold lcs_arc
  congr 1
  have hform : x - (y + k * (2 * π)) = (x - y) + (-k : ℤ) * (2 * π) := by
    push_cast; ring
  rw [hform]
  exact lcs_coe_add_zsmul _ _

lemma lcs_chord_eq_of_sub (x x' y : ℝ) (k : ℤ) (h : x = x' + k * (2 * π)) :
    lcs_chord x y = lcs_chord x' y := by
  unfold lcs_chord
  rw [h, show (x' + k * (2 * π) - y) / 2 = (x' - y) / 2 + k * π by ring,
    sin_add_int_mul_pi]
  simp [abs_mul]

lemma lcs_arc_rep (x y : ℝ) : lcs_arc (lcs_rep x) (lcs_rep y) = lcs_arc x y := by
  obtain ⟨k, hk⟩ := lcs_exists_sub_rep x
  obtain ⟨m, hm⟩ := lcs_exists_sub_rep y
  have h1 : lcs_arc x y = lcs_arc (lcs_rep x) y := by
    nth_rewrite 1 [hk]; exact lcs_arc_add_zsmul_left _ _ _
  have h2 : lcs_arc (lcs_rep x) y = lcs_arc (lcs_rep x) (lcs_rep y) := by
    nth_rewrite 1 [hm]; exact lcs_arc_add_zsmul_right _ _ _
  rw [h1, h2]

lemma lcs_g_periodic (L θ : ℝ) : lcs_g L (θ + 2 * π) = lcs_g L θ := by
  unfold lcs_g lcs_rep
  congr 1
  exact toIcoMod_periodic _ _ θ

/-- 代表元处弧距离公式。 -/
lemma lcs_arc_rep_eq (x y : ℝ) :
    lcs_arc x y = min |lcs_rep x - lcs_rep y| (2 * π - |lcs_rep x - lcs_rep y|) := by
  rw [← lcs_arc_rep x y]
  set a := lcs_rep x; set b := lcs_rep y
  have ha := lcs_rep_mem x; have hb := lcs_rep_mem y
  have hab : |a - b| < 2 * π := by
    rw [abs_lt]; constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
  by_cases h : |a - b| ≤ π
  · rw [min_eq_left (by linarith [abs_nonneg (a - b), pi_pos, h])]
    unfold lcs_arc
    exact (AddCircle.norm_coe_eq_abs_iff (2 * π) (ne_of_gt (by positivity))).mpr (by
      rw [abs_of_pos (by positivity : (0:ℝ) < 2 * π)]; linarith [h])
  · have hge : π ≤ |a - b| := le_of_not_ge h
    rw [min_eq_right (by linarith [abs_nonneg (a - b), pi_pos, hge, hab])]
    -- 平移 `∓2π` 后绝对值变为 `2π - |a-b| ≤ π`
    set d := if 0 ≤ a - b then (a - b) - 2 * π else (a - b) + 2 * π with hd_def
    have hd : |d| = 2 * π - |a - b| := by
      by_cases hsign : 0 ≤ a - b <;> simp only [hd_def, hsign, if_true, if_false]
      · rw [abs_of_nonpos (by linarith [ha.2, hb.1, pi_pos] : a - b - 2 * π ≤ 0),
          abs_of_nonneg hsign]; ring
      · push_neg at hsign
        rw [abs_of_nonneg (by linarith [ha.1, hb.2, pi_pos] : (0:ℝ) ≤ a - b + 2 * π),
          abs_of_neg hsign]; ring
    have hcoe : ((a - b : ℝ) : AddCircle (2 * π)) = (d : AddCircle (2 * π)) := by
      by_cases hsign : 0 ≤ a - b <;> simp only [hd_def, hsign, if_true, if_false]
      · rw [show a - b - 2 * π = (a - b) + (-1 : ℤ) * (2 * π) by push_cast; ring,
          lcs_coe_add_zsmul]
      · rw [show a - b + 2 * π = (a - b) + (1 : ℤ) * (2 * π) by push_cast; ring,
          lcs_coe_add_zsmul]
    unfold lcs_arc
    rw [hcoe]
    have heq : ‖(d : AddCircle (2 * π))‖ = |d| :=
      (AddCircle.norm_coe_eq_abs_iff (2 * π) (ne_of_gt (by positivity))).mpr (by
        rw [abs_of_pos (by positivity : (0:ℝ) < 2 * π), hd]; linarith [hge, pi_pos])
    rw [heq, hd]

lemma lcs_arc_zero_of_mem {θ : ℝ} (hθ : θ ∈ Icc 0 (2 * π)) :
    lcs_arc θ 0 = min θ (2 * π - θ) := by
  by_cases h : θ < 2 * π
  · have hrep : lcs_rep θ = θ := lcs_rep_eq_self ⟨hθ.1, h⟩
    have h0 : lcs_rep (0 : ℝ) = 0 := lcs_rep_eq_self ⟨le_rfl, by positivity⟩
    rw [lcs_arc_rep_eq, hrep, h0]
    simp [abs_of_nonneg hθ.1]
  · have hθ2 : θ = 2 * π := le_antisymm hθ.2 (le_of_not_gt h)
    rw [hθ2]
    have harcz : lcs_arc (2 * π) 0 = 0 := by
      unfold lcs_arc
      rw [sub_zero, AddCircle.coe_period, norm_zero]
    rw [harcz]
    simp [pi_pos.le]

/-! ## profile 的值与间隙界 -/

lemma lcs_G_of_le (hL : L ∈ Icc (π / 2) π) {θ : ℝ} (hθ : θ ≤ L) :
    lcs_G L θ = lcs_D L - lcs_c₁ L * θ := by
  unfold lcs_G
  apply max_eq_left
  have h1 : lcs_c₂ L * (θ - L) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (lcs_c₂_pos hL).le (by linarith)
  have h2 : 0 ≤ lcs_D L - lcs_c₁ L * θ := by
    have := mul_le_mul_of_nonneg_left hθ (lcs_c₁_pos hL).le
    rw [lcs_c₁_mul hL] at this
    linarith
  linarith

lemma lcs_G_of_ge (hL : L ∈ Icc (π / 2) π) {θ : ℝ} (hθ : L ≤ θ) :
    lcs_G L θ = lcs_c₂ L * (θ - L) := by
  unfold lcs_G
  apply max_eq_right
  have h1 : lcs_D L - lcs_c₁ L * θ ≤ 0 := by
    have := mul_le_mul_of_nonneg_left hθ (lcs_c₁_pos hL).le
    rw [lcs_c₁_mul hL] at this
    linarith
  have h2 : 0 ≤ lcs_c₂ L * (θ - L) :=
    mul_nonneg (lcs_c₂_pos hL).le (by linarith)
  linarith

lemma lcs_G_nonneg (hL : L ∈ Icc (π / 2) π) {θ : ℝ} (hθ : θ ∈ Icc 0 (2 * π)) :
    0 ≤ lcs_G L θ := by
  by_cases h : θ ≤ L
  · rw [lcs_G_of_le hL h]
    have := mul_le_mul_of_nonneg_left h (lcs_c₁_pos hL).le
    rw [lcs_c₁_mul hL] at this
    linarith
  · rw [lcs_G_of_ge hL (le_of_not_ge h)]
    exact mul_nonneg (lcs_c₂_pos hL).le (by linarith [le_of_not_ge h])

lemma lcs_G_le_D (hL : L ∈ Icc (π / 2) π) {θ : ℝ} (hθ : θ ∈ Icc 0 (2 * π)) :
    lcs_G L θ ≤ lcs_D L := by
  by_cases h : θ ≤ L
  · rw [lcs_G_of_le hL h]
    have := mul_nonneg (lcs_c₁_pos hL).le hθ.1
    linarith
  · rw [lcs_G_of_ge hL (le_of_not_ge h)]
    have h1 : lcs_c₂ L * (θ - L) ≤ lcs_c₂ L * (2 * π - L) :=
      mul_le_mul_of_nonneg_left (by linarith [hθ.2]) (lcs_c₂_pos hL).le
    rwa [lcs_c₂_mul hL] at h1

/-- 最大值点间隙下界：`D_L - G(θ) ≥ c₂ · arc(θ,0)`。 -/
lemma lcs_gap_max (hL : L ∈ Icc (π / 2) π) {θ : ℝ} (hθ : θ ∈ Icc 0 (2 * π)) :
    lcs_c₂ L * lcs_arc θ 0 ≤ lcs_D L - lcs_G L θ := by
  rw [lcs_arc_zero_of_mem hθ]
  by_cases h : θ ≤ L
  · rw [lcs_G_of_le hL h]
    have h1 : lcs_c₂ L * min θ (2 * π - θ) ≤ lcs_c₂ L * θ :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) (lcs_c₂_pos hL).le
    have h2 : lcs_c₂ L * θ ≤ lcs_c₁ L * θ :=
      mul_le_mul_of_nonneg_right (lcs_c₂_le_c₁ hL) hθ.1
    linarith
  · rw [lcs_G_of_ge hL (le_of_not_ge h)]
    have h1 : lcs_c₂ L * min θ (2 * π - θ) ≤ lcs_c₂ L * (2 * π - θ) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (lcs_c₂_pos hL).le
    have h2 : lcs_D L - lcs_c₂ L * (θ - L) = lcs_c₂ L * (2 * π - θ) := by
      have := lcs_c₂_mul hL
      linarith [this]
    linarith

/-- 最大值点间隙上界：`D_L - G(θ) ≤ c₁ · arc(θ,0)`（跨界 Lipschitz 用）。 -/
lemma lcs_gap_max_le (hL : L ∈ Icc (π / 2) π) {θ : ℝ} (hθ : θ ∈ Icc 0 (2 * π)) :
    lcs_D L - lcs_G L θ ≤ lcs_c₁ L * lcs_arc θ 0 := by
  rw [lcs_arc_zero_of_mem hθ]
  by_cases h : θ ≤ L
  · rw [lcs_G_of_le hL h]
    have hmin : min θ (2 * π - θ) = θ :=
      min_eq_left (by linarith [h, hL.2, pi_pos])
    rw [hmin]
    linarith
  · have hθL : L ≤ θ := le_of_not_ge h
    rw [lcs_G_of_ge hL hθL]
    have h2 : lcs_D L - lcs_c₂ L * (θ - L) = lcs_c₂ L * (2 * π - θ) := by
      have := lcs_c₂_mul hL
      linarith [this]
    rw [h2]
    by_cases hmin : 2 * π - θ ≤ θ
    · rw [min_eq_right hmin]
      exact mul_le_mul_of_nonneg_right (lcs_c₂_le_c₁ hL) (by linarith [hθ.2])
    · rw [min_eq_left (le_of_not_ge hmin)]
      -- `c₂(2π-θ) ≤ c₁θ` ⟺ `L(2π-θ) ≤ θ(2π-L)` ⟺ `L ≤ θ`
      unfold lcs_c₂ lcs_c₁
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div,
        div_le_div_iff₀ (by linarith [hL.2, pi_pos]) (lcs_L_pos hL)]
      have hD := (lcs_D_pos hL).le
      nlinarith [mul_nonneg (mul_nonneg hD pi_pos.le) (sub_nonneg.mpr hθL)]

/-- 最小值点间隙：`G(θ) ≥ c₂ · arc(θ,L)`。 -/
lemma lcs_gap_min (hL : L ∈ Icc (π / 2) π) {θ : ℝ} (hθ : θ ∈ Icc 0 (2 * π)) :
    lcs_c₂ L * lcs_arc θ L ≤ lcs_G L θ := by
  have harcle : lcs_arc θ L ≤ |θ - L| := lcs_arc_le_abs θ L
  by_cases h : θ ≤ L
  · rw [lcs_G_of_le hL h]
    have h1 : lcs_c₂ L * lcs_arc θ L ≤ lcs_c₂ L * (L - θ) := by
      apply mul_le_mul_of_nonneg_left _ (lcs_c₂_pos hL).le
      refine le_trans harcle ?_
      rw [abs_of_nonpos (by linarith : θ - L ≤ 0)]; ring_nf; exact le_rfl
    have h2 : lcs_c₂ L * (L - θ) ≤ lcs_c₁ L * (L - θ) :=
      mul_le_mul_of_nonneg_right (lcs_c₂_le_c₁ hL) (by linarith)
    have h3 := lcs_c₁_mul hL
    linarith
  · rw [lcs_G_of_ge hL (le_of_not_ge h)]
    apply mul_le_mul_of_nonneg_left _ (lcs_c₂_pos hL).le
    refine le_trans harcle ?_
    rw [abs_of_nonneg (by linarith [le_of_not_ge h] : (0:ℝ) ≤ θ - L)]

/-- `G` 是 `c₁`-Lipschitz（两仿射函数之 max，斜率绝对值 `≤ c₁`）。 -/
lemma lcs_G_lip_abs (hL : L ∈ Icc (π / 2) π) (x y : ℝ) :
    |lcs_G L x - lcs_G L y| ≤ lcs_c₁ L * |x - y| := by
  have key : ∀ a b a' b' : ℝ, |max a b - max a' b'| ≤ max |a - a'| |b - b'| := by
    intro a b a' b'
    have hM1 : |a - a'| ≤ max |a - a'| |b - b'| := le_max_left _ _
    have hM2 : |b - b'| ≤ max |a - a'| |b - b'| := le_max_right _ _
    rw [abs_le]
    constructor
    · -- `-(max |a-a'| |b-b'|) ≤ max a b - max a' b'`
      have h1 : a' - max a b ≤ |a - a'| := by
        have := le_max_left a b
        have := neg_le_abs (a - a')
        linarith
      have h2 : b' - max a b ≤ |b - b'| := by
        have := le_max_right a b
        have := neg_le_abs (b - b')
        linarith
      have h3 : max a' b' - max a b ≤ max |a - a'| |b - b'| := by
        rw [sub_le_iff_le_add]
        apply max_le <;> linarith [h1, h2, hM1, hM2]
      linarith [h3]
    · have h1 : a - max a' b' ≤ |a - a'| := by
        have := le_max_left a' b'
        have := le_abs_self (a - a')
        linarith
      have h2 : b - max a' b' ≤ |b - b'| := by
        have := le_max_right a' b'
        have := le_abs_self (b - b')
        linarith
      have h3 : max a b - max a' b' ≤ max |a - a'| |b - b'| := by
        rw [sub_le_iff_le_add]
        apply max_le <;> linarith [h1, h2, hM1, hM2]
      exact h3
  unfold lcs_G
  refine le_trans (key _ _ _ _) ?_
  have e1 : |(lcs_D L - lcs_c₁ L * x) - (lcs_D L - lcs_c₁ L * y)| = lcs_c₁ L * |x - y| := by
    rw [show (lcs_D L - lcs_c₁ L * x) - (lcs_D L - lcs_c₁ L * y) =
      -(lcs_c₁ L * (x - y)) by ring, abs_neg, abs_mul,
      abs_of_nonneg (lcs_c₁_pos hL).le]
  have e2 : |lcs_c₂ L * (x - L) - lcs_c₂ L * (y - L)| = lcs_c₂ L * |x - y| := by
    rw [show lcs_c₂ L * (x - L) - lcs_c₂ L * (y - L) = lcs_c₂ L * (x - y) by ring,
      abs_mul, abs_of_nonneg (lcs_c₂_pos hL).le]
  rw [e1, e2, max_eq_left]
  exact mul_le_mul_of_nonneg_right (lcs_c₂_le_c₁ hL) (abs_nonneg _)

/-- 周期 profile 对弧距离 `c₁`-Lipschitz。 -/
lemma lcs_g_lip_arc (hL : L ∈ Icc (π / 2) π) (x y : ℝ) :
    |lcs_g L x - lcs_g L y| ≤ lcs_c₁ L * lcs_arc x y := by
  set a := lcs_rep x; set b := lcs_rep y
  have ha := lcs_rep_mem x; have hb := lcs_rep_mem y
  have ha' : a ∈ Icc 0 (2 * π) := ⟨ha.1, ha.2.le⟩
  have hb' : b ∈ Icc 0 (2 * π) := ⟨hb.1, hb.2.le⟩
  rw [lcs_arc_rep_eq]
  by_cases h : |a - b| ≤ π
  · rw [min_eq_left (by linarith [abs_nonneg (a - b), pi_pos, h])]
    exact lcs_G_lip_abs hL a b
  · have hge : π ≤ |a - b| := le_of_not_ge h
    have hab : |a - b| < 2 * π := by
      rw [abs_lt]; constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
    rw [min_eq_right (by linarith [abs_nonneg (a - b), pi_pos, hge, hab])]
    -- 跨界：`|G a - G b| ≤ max (D - G a) (D - G b) ≤ c₁ max (arc a 0) (arc b 0)`
    have hdiff : |lcs_G L a - lcs_G L b| ≤
        max (lcs_D L - lcs_G L a) (lcs_D L - lcs_G L b) := by
      rw [abs_le]
      constructor
      · have h1 := le_max_left (lcs_D L - lcs_G L a) (lcs_D L - lcs_G L b)
        have h2 := lcs_G_le_D hL hb'
        linarith
      · have h1 := le_max_right (lcs_D L - lcs_G L a) (lcs_D L - lcs_G L b)
        have h2 := lcs_G_le_D hL ha'
        linarith
    refine le_trans hdiff ?_
    have hmaxarc : max (lcs_arc a 0) (lcs_arc b 0) ≤ 2 * π - |a - b| := by
      rw [lcs_arc_zero_of_mem ha', lcs_arc_zero_of_mem hb']
      apply max_le
      · by_cases hab2 : a ≤ b
        · rw [abs_of_nonpos (by linarith : a - b ≤ 0)]
          have h1 : min a (2 * π - a) ≤ a := min_le_left _ _
          linarith [hb.2.le]
        · push_neg at hab2
          rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ a - b)]
          have h1 : min a (2 * π - a) ≤ 2 * π - a := min_le_right _ _
          linarith [hb.1]
      · by_cases hab2 : a ≤ b
        · rw [abs_of_nonpos (by linarith : a - b ≤ 0)]
          have h1 : min b (2 * π - b) ≤ 2 * π - b := min_le_right _ _
          linarith [ha.1]
        · push_neg at hab2
          rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ a - b)]
          have h1 : min b (2 * π - b) ≤ b := min_le_left _ _
          linarith [ha.2.le]
    have hg1 := lcs_gap_max_le hL ha'
    have hg2 := lcs_gap_max_le hL hb'
    have h3 : max (lcs_D L - lcs_G L a) (lcs_D L - lcs_G L b) ≤
        lcs_c₁ L * max (lcs_arc a 0) (lcs_arc b 0) := by
      apply max_le
      · exact le_trans hg1 (mul_le_mul_of_nonneg_left (le_max_left _ _)
          (lcs_c₁_pos hL).le)
      · exact le_trans hg2 (mul_le_mul_of_nonneg_left (le_max_right _ _)
          (lcs_c₁_pos hL).le)
    exact le_trans h3 (mul_le_mul_of_nonneg_left hmaxarc (lcs_c₁_pos hL).le)

/-- `g_L` 值域在 `[0, D_L]`。 -/
lemma lcs_g_mem (hL : L ∈ Icc (π / 2) π) (θ : ℝ) :
    lcs_g L θ ∈ Icc 0 (lcs_D L) := by
  have h := lcs_rep_mem θ
  exact ⟨lcs_G_nonneg hL ⟨h.1, h.2.le⟩, lcs_G_le_D hL ⟨h.1, h.2.le⟩⟩

/-- 弦斜率 `≤ 1`：`|g_L x - g_L y| ≤ chord x y`。 -/
lemma lcs_g_lip_chord (hL : L ∈ Icc (π / 2) π) (x y : ℝ) :
    |lcs_g L x - lcs_g L y| ≤ lcs_chord x y := by
  set ℓ := lcs_arc x y with hℓdef
  have hℓ0 : 0 ≤ ℓ := lcs_arc_nonneg x y
  have hℓπ : ℓ ≤ π := lcs_arc_le_pi x y
  rw [lcs_chord_eq, ← hℓdef]
  by_cases hℓ : ℓ ≤ L
  · by_cases hℓz : ℓ = 0
    · have h := lcs_g_lip_arc hL x y
      have harcz : lcs_arc x y = 0 := hℓz
      rw [harcz, mul_zero] at h
      rw [hℓz]
      simp only [zero_div, sin_zero, mul_zero]
      exact h
    · have hℓpos : 0 < ℓ := lt_of_le_of_ne hℓ0 (Ne.symm hℓz)
      have hanti := lcs_strictAnti_sin_div.antitoneOn
        (show ℓ / 2 ∈ Ioc 0 (π / 2) by constructor <;> linarith)
        (show L / 2 ∈ Ioc 0 (π / 2) by constructor <;> linarith [hL.1, hL.2, pi_pos])
        (by linarith [hℓ])
      -- `c₁ ℓ = ℓ · sin(L/2)/(L/2) ≤ ℓ · sin(ℓ/2)/(ℓ/2) = 2 sin(ℓ/2)`
      have hc₁ : lcs_c₁ L = sin (L / 2) / (L / 2) := by
        unfold lcs_c₁ lcs_D; field_simp
      have hbound : lcs_c₁ L * ℓ ≤ 2 * sin (ℓ / 2) := by
        rw [hc₁]
        have h := mul_le_mul_of_nonneg_left hanti hℓ0
        have e1 : ℓ * (sin (ℓ / 2) / (ℓ / 2)) = 2 * sin (ℓ / 2) := by field_simp
        have e2 : ℓ * (sin (L / 2) / (L / 2)) = sin (L / 2) / (L / 2) * ℓ := by ring
        linarith [h, e1, e2]
      exact le_trans (lcs_g_lip_arc hL x y) hbound
  · have hℓL : L ≤ ℓ := le_of_not_ge hℓ
    have hdiff : |lcs_g L x - lcs_g L y| ≤ lcs_D L := by
      have hx := lcs_g_mem hL x
      have hy := lcs_g_mem hL y
      rw [abs_le]
      constructor <;> linarith [hx.1, hx.2, hy.1, hy.2, (lcs_D_pos hL).le]
    refine le_trans hdiff ?_
    unfold lcs_D
    have hsin : sin (L / 2) ≤ sin (ℓ / 2) := by
      apply sin_le_sin_of_le_of_le_pi_div_two (by linarith [hL.1, pi_pos])
        (by linarith [hℓπ]) (by linarith [hℓL])
    linarith

/-- 赋范对：`g_L 0 - g_L L = D_L = chord 0 L`。 -/
lemma lcs_g_norming (hL : L ∈ Icc (π / 2) π) :
    lcs_g L 0 - lcs_g L L = lcs_chord 0 L := by
  have hrep0 : lcs_rep 0 = 0 := lcs_rep_eq_self ⟨le_rfl, by positivity⟩
  have hrepL : lcs_rep L = L :=
    lcs_rep_eq_self ⟨by linarith [hL.1, pi_pos], by linarith [hL.2, pi_pos]⟩
  unfold lcs_g
  rw [hrep0, hrepL, lcs_G_of_le hL (by linarith [hL.1, pi_pos]),
    lcs_G_of_ge hL le_rfl]
  simp only [mul_zero, sub_zero, sub_self]
  unfold lcs_chord lcs_D
  rw [show (0 - L) / 2 = -(L / 2) by ring, sin_neg, abs_neg,
    abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi
      (by linarith [hL.1, pi_pos] : (0:ℝ) ≤ L / 2) (by linarith [hL.2, pi_pos]))]

/-- 严格性：远程对的带符号斜率严格小于一（原文唯一赋范对）。
`x y ∈ [0, 2π]`、`arc x y ≥ 1/2`、且 `x` 远离 `0` 或 `y` 远离 `L`。 -/
lemma lcs_G_strict (hL : L ∈ Icc (π / 2) π) {ε x y : ℝ} (hε : 0 < ε)
    (hx : x ∈ Icc 0 (2 * π)) (hy : y ∈ Icc 0 (2 * π))
    (harc : 1 / 2 ≤ lcs_arc x y)
    (hremote : ε ≤ lcs_arc x 0 ∨ ε ≤ lcs_arc y L) :
    lcs_G L x - lcs_G L y < lcs_chord x y := by
  -- `g_L` 在 `[0,2π]` 上与 `G` 一致（`2π` 处两值同为 `D_L`）
  have hg_eq : ∀ θ ∈ Icc 0 (2 * π), lcs_g L θ = lcs_G L θ := by
    intro θ hθ
    by_cases h : θ < 2 * π
    · unfold lcs_g
      rw [lcs_rep_eq_self ⟨hθ.1, h⟩]
    · have hθ2 : θ = 2 * π := le_antisymm hθ.2 (le_of_not_gt h)
      rw [hθ2]
      have h1 : lcs_g L (2 * π) = lcs_D L := by
        have := lcs_g_periodic L 0
        simp only [zero_add] at this
        rw [this]
        unfold lcs_g
        rw [lcs_rep_eq_self ⟨le_rfl, by positivity⟩,
          lcs_G_of_le hL (by linarith [hL.1, pi_pos])]
        simp
      rw [h1, lcs_G_of_ge hL (by linarith [hL.2, pi_pos])]
      have := lcs_c₂_mul hL
      linarith [this]
  set ℓ := lcs_arc x y with hℓdef
  have hℓpos : 0 < ℓ := by linarith [harc]
  have hℓπ : ℓ ≤ π := lcs_arc_le_pi x y
  have hΔlip : lcs_G L x - lcs_G L y ≤ lcs_c₁ L * ℓ := by
    have h := lcs_g_lip_arc hL x y
    rw [hg_eq x hx, hg_eq y hy] at h
    exact le_trans (le_abs_self _) h
  have hΔD : lcs_G L x - lcs_G L y ≤ lcs_D L := by
    have h1 := lcs_G_le_D hL hx
    have h2 := lcs_G_nonneg hL hy
    linarith
  rw [lcs_chord_eq, ← hℓdef]
  rcases lt_trichotomy ℓ L with hℓ | hℓ | hℓ
  · -- `ℓ < L`：`c₁ℓ < 2 sin(ℓ/2)`（`sin z/z` 严格递减）
    have hstrict := lcs_strictAnti_sin_div
      (show ℓ / 2 ∈ Ioc 0 (π / 2) by constructor <;> linarith)
      (show L / 2 ∈ Ioc 0 (π / 2) by constructor <;> linarith [hL.1, hL.2, pi_pos])
      (by linarith [hℓ] : ℓ / 2 < L / 2)
    have hc₁ : lcs_c₁ L = sin (L / 2) / (L / 2) := by
      unfold lcs_c₁ lcs_D; field_simp
    have hbound : lcs_c₁ L * ℓ < 2 * sin (ℓ / 2) := by
      rw [hc₁]
      have h := mul_lt_mul_of_pos_left hstrict hℓpos
      dsimp only at h
      have e1 : ℓ * (sin (ℓ / 2) / (ℓ / 2)) = 2 * sin (ℓ / 2) := by field_simp
      have e2 : ℓ * (sin (L / 2) / (L / 2)) = sin (L / 2) / (L / 2) * ℓ := by ring
      linarith [h, e1, e2]
    linarith [hΔlip, hbound]
  · -- `ℓ = L`：等号迫使 `x` 在最大值点、`y` 在最小值点，与远程矛盾
    have hchord : 2 * sin (ℓ / 2) = lcs_D L := by rw [hℓ]; rfl
    rw [hchord]
    by_contra hcon
    push_neg at hcon
    have hΔ : lcs_G L x - lcs_G L y = lcs_D L := le_antisymm hΔD hcon
    have hgap1 := lcs_gap_max hL hx
    have hgap2 := lcs_gap_min hL hy
    have hc₂ := lcs_c₂_pos hL
    have harcx : lcs_arc x 0 = 0 := by
      have h1 : lcs_c₂ L * lcs_arc x 0 ≤ 0 := by
        have h2 := lcs_G_nonneg hL hy
        linarith [hgap1, hΔ, h2]
      have h3 := mul_nonneg hc₂.le (lcs_arc_nonneg x 0)
      have h4 : lcs_c₂ L * lcs_arc x 0 = 0 := le_antisymm h1 h3
      exact (mul_eq_zero.mp h4).resolve_left (ne_of_gt hc₂)
    have harcy : lcs_arc y L = 0 := by
      have h1 : lcs_c₂ L * lcs_arc y L ≤ 0 := by
        have h2 := lcs_G_le_D hL hx
        linarith [hgap2, hΔ, h2]
      have h3 := mul_nonneg hc₂.le (lcs_arc_nonneg y L)
      have h4 : lcs_c₂ L * lcs_arc y L = 0 := le_antisymm h1 h3
      exact (mul_eq_zero.mp h4).resolve_left (ne_of_gt hc₂)
    rcases hremote with hr | hr <;> linarith [hε, hr, harcx, harcy]
  · -- `ℓ > L`：`Δ ≤ D_L = 2 sin(L/2) < 2 sin(ℓ/2)`
    have hsin : sin (L / 2) < sin (ℓ / 2) := by
      apply sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [hL.1, pi_pos])
        (by linarith [hℓπ]) (by linarith [hℓ])
    unfold lcs_D at hΔD
    linarith [hΔD, hsin]

lemma lcs_chord_comm (x y : ℝ) : lcs_chord x y = lcs_chord y x := by
  unfold lcs_chord
  rw [show (y - x) / 2 = -((x - y) / 2) by ring, sin_neg, abs_neg]

lemma lcs_chord_rep (x y : ℝ) : lcs_chord (lcs_rep x) (lcs_rep y) = lcs_chord x y := by
  obtain ⟨k, hk⟩ := lcs_exists_sub_rep x
  obtain ⟨m, hm⟩ := lcs_exists_sub_rep y
  have h1 : lcs_chord x y = lcs_chord (lcs_rep x) y := by
    nth_rewrite 1 [hk]; exact lcs_chord_eq_of_sub _ _ _ _ rfl
  have h2 : lcs_chord (lcs_rep x) y = lcs_chord (lcs_rep x) (lcs_rep y) := by
    rw [lcs_chord_comm, lcs_chord_comm (lcs_rep x) (lcs_rep y)]
    nth_rewrite 1 [hm]; exact lcs_chord_eq_of_sub _ _ _ _ rfl
  rw [h1, h2]

/-- Taylor 界（原文二阶导数有界，小增量版）：
`|w| ≤ 1` 时 `|2sin(a+w/2) - 2sin a - w cos a| ≤ w²/2`。 -/
lemma lcs_taylor (a w : ℝ) (hw : |w| ≤ 1) :
    |2 * sin (a + w / 2) - 2 * sin a - cos a * w| ≤ w ^ 2 / 2 := by
  set h := w / 2 with hh
  have hexp : 2 * sin (a + w / 2) - 2 * sin a - cos a * w =
      2 * sin a * (cos h - 1) + 2 * cos a * (sin h - h) := by
    rw [show a + w / 2 = a + h from rfl, sin_add]
    ring
  have hcos : |cos h - 1| ≤ h ^ 2 / 2 := by
    rw [abs_le]
    constructor
    · have := one_sub_sq_div_two_le_cos (x := h)
      linarith
    · have := cos_le_one h
      have : (0:ℝ) ≤ h ^ 2 / 2 := by positivity
      linarith
  have hsin : |sin h - h| ≤ |h| ^ 3 / 6 := by
    have h1 := abs_sub_sin_le h
    rwa [abs_sub_comm] at h1
  have hhabs : |h| ≤ 1 / 2 := by
    rw [hh, abs_div]
    norm_num
    linarith [hw]
  calc |2 * sin (a + w / 2) - 2 * sin a - cos a * w|
      ≤ |2 * sin a * (cos h - 1)| + |2 * cos a * (sin h - h)| := by
        rw [hexp]; exact abs_add_le _ _
    _ ≤ 2 * (h ^ 2 / 2) + 2 * (|h| ^ 3 / 6) := by
        apply add_le_add
        · rw [abs_mul]
          have h1 : |2 * sin a| ≤ 2 := by
            rw [abs_mul]
            have h2 := abs_sin_le_one a
            norm_num
            linarith [h2]
          exact mul_le_mul h1 hcos (abs_nonneg _) (by norm_num)
        · rw [abs_mul]
          have h1 : |2 * cos a| ≤ 2 := by
            rw [abs_mul]
            have h2 := abs_cos_le_one a
            norm_num
            linarith [h2]
          exact mul_le_mul h1 hsin (abs_nonneg _) (by norm_num)
    _ ≤ w ^ 2 / 2 := by
        have h1 : |h| ^ 3 ≤ h ^ 2 / 2 := by
          rw [← sq_abs h]
          have h2 : |h| ^ 3 = |h| * |h| ^ 2 := by ring
          rw [h2]
          have h3 : (0:ℝ) ≤ |h| ^ 2 := by positivity
          nlinarith [hhabs, h3]
        have h2 : h ^ 2 = w ^ 2 / 4 := by rw [hh]; ring
        nlinarith [h1, h2, sq_nonneg w]

/-! ## 一致局部斜率间隙 -/

/-- 存在一致 `ε, η > 0`：近赋范对处 `chord - Δ ≥ η(s+t)`
（原文 Uniform local slope gap）。 -/
lemma lcs_local_gap :
    ∃ ε η : ℝ, 0 < ε ∧ 0 < η ∧ ε < π / 8 ∧
      ∀ L ∈ Icc (π / 2) π, ∀ x y : ℝ,
        lcs_arc x 0 ≤ ε → lcs_arc y L ≤ ε →
        η * (lcs_arc x 0 + lcs_arc y L) ≤ lcs_chord x y - (lcs_g L x - lcs_g L y) := by
  -- 系数 `c₁ - cos(L/2)` 在紧区间上连续且正，取公共下界 `m`
  set A : ℝ → ℝ := fun L => lcs_c₁ L - cos (L / 2) with hA
  have hAcont : ContinuousOn A (Icc (π / 2) π) := by
    rw [hA]
    apply ContinuousOn.sub _ (continuous_cos.comp (continuous_id.div_const 2)).continuousOn
    unfold lcs_c₁ lcs_D
    apply ContinuousOn.div₀
    · exact (continuous_const.mul (continuous_sin.comp
        (continuous_id.div_const 2))).continuousOn
    · exact continuousOn_id
    · intro L hL
      exact ne_of_gt (by linarith [hL.1, pi_pos] : (0:ℝ) < L)
  have hApos : ∀ L ∈ Icc (π / 2) π, 0 < A L := by
    intro L hL
    have hc₁ : lcs_c₁ L = sin (L / 2) / (L / 2) := by
      unfold lcs_c₁ lcs_D; field_simp
    rw [hA]
    simp only []
    rw [hc₁]
    by_cases hLπ : L = π
    · rw [hLπ]
      have : cos (π / 2) = 0 := cos_pi_div_two
      rw [this, sub_zero]
      apply div_pos (sin_pos_of_pos_of_lt_pi (by linarith [pi_pos])
        (by linarith [pi_pos])) (by linarith [pi_pos])
    · have hz : L / 2 < π / 2 := by
        have : L < π := lt_of_le_of_ne hL.2 hLπ
        linarith
      have hz0 : (0:ℝ) < L / 2 := by linarith [hL.1, pi_pos]
      have hcos : 0 < cos (L / 2) :=
        cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hz⟩
      have htan : L / 2 < tan (L / 2) := lt_tan hz0 hz
      rw [tan_eq_sin_div_cos] at htan
      have hsin : L / 2 * cos (L / 2) < sin (L / 2) := by
        have := (lt_div_iff₀ hcos).mp htan
        linarith [this]
      rw [sub_pos, lt_div_iff₀ hz0]
      linarith [hsin]
  obtain ⟨L₀, hL₀, hmin⟩ := isCompact_Icc.exists_isMinOn
    ⟨π / 2, by constructor <;> linarith [pi_pos]⟩ hAcont
  set m₁ := A L₀ with hm₁
  have hm₁pos : 0 < m₁ := hApos L₀ hL₀
  -- `c₂ + cos(L/2) ≥ c₂ ≥ √2/(3π/2)`
  have hc₂bound : ∀ L ∈ Icc (π / 2) π, Real.sqrt 2 / (3 * π / 2) ≤ lcs_c₂ L + cos (L / 2) := by
    intro L hL
    have hcos : 0 ≤ cos (L / 2) :=
      cos_nonneg_of_mem_Icc ⟨by linarith [hL.1, pi_pos], by linarith [hL.2]⟩
    have hD : Real.sqrt 2 ≤ lcs_D L := by
      unfold lcs_D
      have hsin : sin (π / 4) ≤ sin (L / 2) :=
        sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos])
          (by linarith [hL.2]) (by linarith [hL.1])
      rw [sin_pi_div_four] at hsin
      linarith [hsin]
    have hc₂ : Real.sqrt 2 / (3 * π / 2) ≤ lcs_c₂ L := by
      unfold lcs_c₂
      exact div_le_div₀ (le_trans (Real.sqrt_nonneg 2) hD) hD
        (by linarith [hL.2, pi_pos]) (by linarith [hL.1, pi_pos])
    linarith [hc₂, hcos]
  set m := min m₁ (Real.sqrt 2 / (3 * π / 2)) with hm
  have hmpos : 0 < m := by
    apply lt_min hm₁pos
    positivity
  refine ⟨min (m / 2) (π / 16), m / 2, lt_min (by linarith [hmpos]) (by positivity), by linarith [hmpos],
    by have := min_le_right (m / 2) (π / 16); linarith [pi_pos, this], ?_⟩
  intro L hL x y hs ht
  set ε := min (m / 2) (π / 16) with hεdef
  have hεm : ε ≤ m / 2 := min_le_left _ _
  have hεπ : ε ≤ π / 16 := min_le_right _ _
  have hεpos : 0 < ε := lt_min (by linarith [hmpos]) (by positivity)
  -- 带符号代表元 `u`（近 `0`）与 `v`（近 `L`）
  set a := lcs_rep x; set b := lcs_rep y
  have ha := lcs_rep_mem x; have hb := lcs_rep_mem y
  have harca : lcs_arc a 0 = lcs_arc x 0 := by
    have h0 : lcs_rep (0 : ℝ) = 0 := lcs_rep_eq_self ⟨le_rfl, by positivity⟩
    have := lcs_arc_rep x 0
    rwa [h0] at this
  have harcb : lcs_arc b L = lcs_arc y L := by
    have hrepL : lcs_rep L = L :=
      lcs_rep_eq_self ⟨by linarith [hL.1, pi_pos], by linarith [hL.2, pi_pos]⟩
    have := lcs_arc_rep y L
    rwa [hrepL] at this
  -- `u`：`a` 的带符号代表，`|u| = arc x 0`，`g_L x` 公式
  set u := if a ≤ π then a else a - 2 * π with hu_def
  have hu_abs : |u| = lcs_arc x 0 := by
    rw [← harca, lcs_arc_zero_of_mem ⟨ha.1, ha.2.le⟩]
    by_cases h : a ≤ π <;> simp only [hu_def, h, if_true, if_false]
    · rw [abs_of_nonneg ha.1, min_eq_left (by linarith [h, pi_pos])]
    · push_neg at h
      rw [abs_of_nonpos (by linarith [ha.2.le] : a - 2 * π ≤ 0),
        min_eq_right (by linarith [h, pi_pos])]
      ring
  have hg_x : lcs_g L x = lcs_D L - lcs_c₁ L * max u 0 + lcs_c₂ L * min u 0 := by
    unfold lcs_g
    change lcs_G L a = _
    by_cases h : a ≤ π
    · have hu : u = a := if_pos h
      have haL : a ≤ L := by
        have h1 : a = lcs_arc x 0 := by rw [← hu_abs, hu, abs_of_nonneg ha.1]
        linarith [hs, hεπ, hL.1, pi_pos, h1.le]
      rw [lcs_G_of_le hL haL, hu]
      rw [max_eq_left ha.1, min_eq_right ha.1]; simp only [mul_zero, add_zero]; rfl
    · push_neg at h
      have hu : u = a - 2 * π := if_neg (not_le.mpr h)
      have haL : L ≤ a := by linarith [h, hL.2]
      have hu0 : u ≤ 0 := by rw [hu]; linarith [ha.2.le]
      rw [lcs_G_of_ge hL haL, max_eq_right hu0, min_eq_left hu0, hu]
      have hc₂ := lcs_c₂_mul hL
      linarith [hc₂]
  -- `v = b - L`，`|v| = arc y L`，`g_L y` 公式
  set v := b - L with hv_def
  have hv_abs : |v| = lcs_arc y L := by
    rw [← harcb]
    have hrep_b : lcs_rep b = b := lcs_rep_eq_self hb
    have hrepL : lcs_rep L = L :=
      lcs_rep_eq_self ⟨by linarith [hL.1, pi_pos], by linarith [hL.2, pi_pos]⟩
    have h := lcs_arc_rep_eq b L
    rw [hrep_b, hrepL] at h
    rw [h]
    have hble : |b - L| ≤ 3 * π / 2 := by
      rw [abs_le]
      constructor <;> linarith [hb.1, hb.2, hL.1, hL.2, pi_pos]
    have hmin : min |b - L| (2 * π - |b - L|) = |b - L| := by
      by_contra hcon
      have h2 : min |b - L| (2 * π - |b - L|) = 2 * π - |b - L| := by
        rcases min_choice |b - L| (2 * π - |b - L|) with hc | hc
        · exact absurd hc hcon
        · exact hc
      have h3 : lcs_arc b L ≤ ε := by rw [harcb]; exact ht
      rw [h, h2] at h3
      linarith [h3, hble, hεπ, pi_pos]
    rw [hmin]
  have hg_y : lcs_g L y = lcs_c₂ L * max v 0 + lcs_c₁ L * max (-v) 0 := by
    unfold lcs_g
    change lcs_G L b = _
    by_cases h : 0 ≤ v
    · have hbL : L ≤ b := by linarith [h]
      rw [lcs_G_of_ge hL hbL]
      rw [max_eq_left h, max_eq_right (by linarith [h] : -v ≤ 0), hv_def]; simp
    · push_neg at h
      have hbL : b ≤ L := by linarith [h]
      rw [lcs_G_of_le hL hbL]
      rw [max_eq_right h.le, max_eq_left (by linarith [h] : (0:ℝ) ≤ -v)]
      have hc₁ := lcs_c₁_mul hL
      simp only [hv_def] at *
      linarith [hc₁]
  -- 弦距离公式
  have hchord : lcs_chord x y = 2 * sin ((L + (v - u)) / 2) := by
    rw [← lcs_chord_rep x y]
    unfold lcs_chord
    have harg : (a - b) / 2 = -(L + (v - u)) / 2 ∨ (a - b) / 2 = -(L + (v - u)) / 2 + π := by
      by_cases h : a ≤ π
      · left
        have hu : u = a := if_pos h
        simp only [hv_def]
        rw [hu]; ring
      · right
        have hu : u = a - 2 * π := if_neg h
        simp only [hv_def]
        rw [hu]; ring
    have hsinnn : 0 ≤ sin ((L + (v - u)) / 2) := by
      apply sin_nonneg_of_nonneg_of_le_pi
      · have h1 : |u| ≤ ε := by rw [hu_abs]; exact hs
        have h2 : |v| ≤ ε := by rw [hv_abs]; exact ht
        have hu' := abs_le.mp h1
        have hv' := abs_le.mp h2
        linarith [hL.1, pi_pos, hεπ, hu'.1, hu'.2, hv'.1, hv'.2]
      · have h1 : |u| ≤ ε := by rw [hu_abs]; exact hs
        have h2 : |v| ≤ ε := by rw [hv_abs]; exact ht
        have hu' := abs_le.mp h1
        have hv' := abs_le.mp h2
        linarith [hL.2, pi_pos, hεπ, hu'.1, hu'.2, hv'.1, hv'.2]
    rcases harg with harg | harg
    · rw [harg, show -(L + (v - u)) / 2 = -((L + (v - u)) / 2) by ring, sin_neg, abs_neg,
        abs_of_nonneg hsinnn]
    · rw [harg, show -(L + (v - u)) / 2 + π = -((L + (v - u)) / 2) + π by ring,
        sin_add_pi, abs_neg, sin_neg, abs_neg, abs_of_nonneg hsinnn]
  -- 组装估计
  set s := lcs_arc x 0; set t := lcs_arc y L
  have hsε : s ≤ ε := hs
  have htε : t ≤ ε := ht
  have hA : m ≤ lcs_c₁ L - cos (L / 2) := by
    have h1 : m₁ ≤ A L := hmin hL
    have h2 : m ≤ m₁ := min_le_left _ _
    rw [hA] at h1
    simp only [] at h1
    linarith [h1, h2]
  have hB : m ≤ lcs_c₂ L + cos (L / 2) := by
    have h1 := hc₂bound L hL
    have h2 : m ≤ Real.sqrt 2 / (3 * π / 2) := min_le_right _ _
    linarith [h1, h2]
  have htay := lcs_taylor (L / 2) (v - u) (by
    have h1 : |u| ≤ ε := by rw [hu_abs]; exact hs
    have h2 : |v| ≤ ε := by rw [hv_abs]; exact ht
    calc |v - u| ≤ |v| + |u| := abs_sub v u
      _ ≤ ε + ε := by linarith [h1, h2]
      _ ≤ 1 := by linarith [hεπ, pi_lt_d2])
  have hchord_lb : lcs_D L + cos (L / 2) * (v - u) - (s + t) ^ 2 / 2 ≤ lcs_chord x y := by
    rw [hchord]
    have h1 : (L + (v - u)) / 2 = L / 2 + (v - u) / 2 := by ring
    rw [h1]
    have h2 : (v - u) ^ 2 ≤ (s + t) ^ 2 := by
      have hu : |u| = s := hu_abs
      have hv : |v| = t := hv_abs
      have h3 : |v - u| ≤ s + t := by
        calc |v - u| ≤ |v| + |u| := abs_sub v u
          _ = s + t := by rw [hu, hv]; ring
      have h4 : (0:ℝ) ≤ s + t := by
        have := lcs_arc_nonneg x 0
        have := lcs_arc_nonneg y L
        linarith
      nlinarith [h3, h4, abs_nonneg (v - u), sq_abs (v - u)]
    unfold lcs_D
    have h5 := neg_le_of_abs_le htay
    linarith [h5, h2]
  -- `Δ = D - c₁A' - c₂B'`，`A' + B' = s + t`，`v - u = B' - A'`
  set A' := max u 0 + max (-v) 0 with hA'def
  set B' := max (-u) 0 + max v 0 with hB'def
  have hAB : A' + B' = s + t := by
    have hu : max u 0 + max (-u) 0 = s := by
      rw [← hu_abs]
      rcases le_total 0 u with h | h
      · rw [max_eq_left h, max_eq_right (by linarith [h] : -u ≤ 0), abs_of_nonneg h]
        simp
      · rw [max_eq_right h, max_eq_left (by linarith [h] : (0:ℝ) ≤ -u),
          abs_of_nonpos h]
        simp
    have hv : max v 0 + max (-v) 0 = t := by
      rw [← hv_abs]
      rcases le_total 0 v with h | h
      · rw [max_eq_left h, max_eq_right (by linarith [h] : -v ≤ 0), abs_of_nonneg h]
        simp
      · rw [max_eq_right h, max_eq_left (by linarith [h] : (0:ℝ) ≤ -v),
          abs_of_nonpos h]
        simp
    rw [hA'def, hB'def]
    linarith only [hu, hv]
  have hBA : v - u = B' - A' := by
    have hu : max u 0 - max (-u) 0 = u := by
      rcases le_total 0 u with h | h
      · rw [max_eq_left h, max_eq_right (by linarith [h] : -u ≤ 0)]; simp
      · rw [max_eq_right h, max_eq_left (by linarith [h] : (0:ℝ) ≤ -u)]; simp
    have hv : max v 0 - max (-v) 0 = v := by
      rcases le_total 0 v with h | h
      · rw [max_eq_left h, max_eq_right (by linarith [h] : -v ≤ 0)]; simp
      · rw [max_eq_right h, max_eq_left (by linarith [h] : (0:ℝ) ≤ -v)]; simp
    rw [hA'def, hB'def]
    linarith only [hu, hv]
  have hΔ : lcs_g L x - lcs_g L y = lcs_D L - lcs_c₁ L * A' - lcs_c₂ L * B' := by
    rw [hg_x, hg_y]
    have hminu : min u 0 = -max (-u) 0 := by
      rcases le_total 0 u with h | h
      · rw [min_eq_right h, max_eq_right (by linarith [h] : -u ≤ 0)]; simp
      · rw [min_eq_left h, max_eq_left (by linarith [h] : (0:ℝ) ≤ -u)]; ring
    rw [hminu, hA'def, hB'def]
    ring
  have hA'nn : 0 ≤ A' := by positivity
  have hB'nn : 0 ≤ B' := by positivity
  have hst : s + t ≤ m := by linarith [hsε, htε, hεm]
  have hstnn : (0:ℝ) ≤ s + t := by
    have := lcs_arc_nonneg x 0
    have := lcs_arc_nonneg y L
    linarith
  -- `chord - Δ ≥ (c₁-cos)A' + (c₂+cos)B' - (s+t)²/2 ≥ m(s+t) - (s+t)²/2 ≥ (m/2)(s+t)`
  have key : m * (s + t) - (s + t) ^ 2 / 2 ≤ lcs_chord x y - (lcs_g L x - lcs_g L y) := by
    have h1 : m * A' ≤ (lcs_c₁ L - cos (L / 2)) * A' :=
      mul_le_mul_of_nonneg_right hA hA'nn
    have h2 : m * B' ≤ (lcs_c₂ L + cos (L / 2)) * B' :=
      mul_le_mul_of_nonneg_right hB hB'nn
    have key1 : (lcs_c₁ L - cos (L / 2)) * A' + (lcs_c₂ L + cos (L / 2)) * B'
        - (s + t) ^ 2 / 2 ≤ lcs_chord x y - (lcs_g L x - lcs_g L y) := by
      rw [hΔ]
      have hcos : cos (L / 2) * (v - u) = cos (L / 2) * B' - cos (L / 2) * A' := by
        rw [hBA]; ring
      have hexp : (lcs_c₁ L - cos (L / 2)) * A' + (lcs_c₂ L + cos (L / 2)) * B' =
          lcs_c₁ L * A' + lcs_c₂ L * B' + cos (L / 2) * B' - cos (L / 2) * A' := by ring
      rw [hexp]
      linarith only [hchord_lb, hcos]
    have key2 : m * (s + t) - (s + t) ^ 2 / 2 ≤
        (lcs_c₁ L - cos (L / 2)) * A' + (lcs_c₂ L + cos (L / 2)) * B'
        - (s + t) ^ 2 / 2 := by
      have hmAB : m * (s + t) = m * A' + m * B' := by rw [← hAB]; ring
      linarith only [h1, h2, hmAB]
    exact le_trans key2 key1
  have hfin : m / 2 * (s + t) ≤ m * (s + t) - (s + t) ^ 2 / 2 := by
    nlinarith only [hst, hstnn, hmpos]
  linarith only [key, hfin]

/-! ## 一致远程间隙 -/

/-- `G` 对 `(L, θ)` 联合连续（`L ∈ [π/2, π]`），参数化版本。 -/
lemma lcs_G_continuousOn {α : Type*} [TopologicalSpace α] {s : Set α} {u v : α → ℝ}
    (hu : ContinuousOn u s) (hv : ContinuousOn v s)
    (hL : ∀ x ∈ s, u x ∈ Icc (π / 2) π) :
    ContinuousOn (fun x => lcs_G (u x) (v x)) s := by
  have hD : ContinuousOn (fun L => lcs_D L) (Icc (π / 2) π) := by
    unfold lcs_D
    exact (continuous_const.mul (continuous_sin.comp
      (continuous_id.div_const 2))).continuousOn
  have hc₁ : ContinuousOn (fun L => lcs_c₁ L) (Icc (π / 2) π) := by
    unfold lcs_c₁
    apply ContinuousOn.div₀ hD continuousOn_id
    intro L hL'
    exact ne_of_gt (by linarith only [hL'.1, pi_pos] : (0:ℝ) < L)
  have hc₂ : ContinuousOn (fun L => lcs_c₂ L) (Icc (π / 2) π) := by
    unfold lcs_c₂
    apply ContinuousOn.div₀ hD _ _
    · exact (continuous_const.sub continuous_id).continuousOn
    · intro L hL'
      exact ne_of_gt (by linarith only [hL'.2, pi_pos] : (0:ℝ) < 2 * π - L)
  have hcomp : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc (π / 2) π) →
      ContinuousOn (fun x => f (u x)) s :=
    fun hf => hf.comp hu hL
  unfold lcs_G
  apply ContinuousOn.sup
  · exact (hcomp hD).sub ((hcomp hc₁).mul hv)
  · exact (hcomp hc₂).mul (hv.sub hu)

/-- 存在一致 `β > 0`：远程对带符号斜率 `≤ 1 - β`
（原文 Uniform remote gap；小弧长用 `c₁` 界，大弧长用紧性与唯一赋范对）。 -/
lemma lcs_remote_gap {ε : ℝ} (hε : 0 < ε) (hεπ : ε ≤ π / 8) :
    ∃ β : ℝ, 0 < β ∧ ∀ L ∈ Icc (π / 2) π, ∀ x y : ℝ,
      (ε ≤ lcs_arc x 0 ∨ ε ≤ lcs_arc y L) →
      lcs_g L x - lcs_g L y ≤ (1 - β) * lcs_chord x y := by
  -- 紧集上的比值最大值 `< 1`
  set K : Set (ℝ × ℝ × ℝ) := {p | p.1 ∈ Icc (π / 2) π ∧ p.2.1 ∈ Icc 0 (2 * π) ∧
    p.2.2 ∈ Icc 0 (2 * π) ∧ 1 / 2 ≤ lcs_arc p.2.1 p.2.2 ∧
    (ε ≤ lcs_arc p.2.1 0 ∨ ε ≤ lcs_arc p.2.2 p.1)} with hK
  have hcoe : Continuous (fun t : ℝ => ((t : ℝ) : AddCircle (2 * π))) := by
    fun_prop
  have harcc : Continuous (fun p : ℝ × ℝ × ℝ => lcs_arc p.2.1 p.2.2) :=
    continuous_norm.comp (hcoe.comp
      ((continuous_fst.comp continuous_snd).sub (continuous_snd.comp continuous_snd)))
  have harcc0 : Continuous (fun p : ℝ × ℝ × ℝ => lcs_arc p.2.1 0) :=
    continuous_norm.comp (hcoe.comp
      ((continuous_fst.comp continuous_snd).sub continuous_const))
  have harccL : Continuous (fun p : ℝ × ℝ × ℝ => lcs_arc p.2.2 p.1) :=
    continuous_norm.comp (hcoe.comp
      ((continuous_snd.comp continuous_snd).sub continuous_fst))
  have hKcompact : IsCompact K := by
    have hbox : IsCompact (Icc (π / 2) π ×ˢ Icc 0 (2 * π) ×ˢ Icc 0 (2 * π)) :=
      isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
    -- `K` 是盒与三个闭条件的交
    have e : K = (Icc (π / 2) π ×ˢ Icc 0 (2 * π) ×ˢ Icc 0 (2 * π)) ∩
        ({p | 1 / 2 ≤ lcs_arc p.2.1 p.2.2} ∩
        ({p | ε ≤ lcs_arc p.2.1 0} ∪ {p | ε ≤ lcs_arc p.2.2 p.1})) := by
      ext p
      simp only [hK, mem_setOf_eq, mem_inter_iff, mem_prod, mem_univ, true_and,
        mem_union]
      tauto
    rw [e]
    exact hbox.inter_right ((isClosed_le continuous_const harcc).inter
      ((isClosed_le continuous_const harcc0).union
        (isClosed_le continuous_const harccL)))
  have hKne : K.Nonempty := by
    have harcπ : lcs_arc π 0 = π := by
      rw [lcs_arc_zero_of_mem ⟨pi_pos.le, by linarith [pi_pos]⟩,
        min_eq_left (by linarith [pi_pos])]
    refine ⟨(π, π, 0), ⟨⟨by linarith [pi_pos], le_rfl⟩,
      ⟨pi_pos.le, by linarith [pi_pos]⟩, ⟨le_rfl, by linarith [pi_pos]⟩,
      by rw [harcπ]; linarith [pi_gt_d2],
      Or.inl (by rw [harcπ]; linarith [hεπ, pi_pos])⟩⟩
  -- 比值函数在 `K` 上连续
  set F : ℝ × ℝ × ℝ → ℝ := fun p =>
    (lcs_G p.1 p.2.1 - lcs_G p.1 p.2.2) / lcs_chord p.2.1 p.2.2 with hF
  have hchord_pos : ∀ p ∈ K, 0 < lcs_chord p.2.1 p.2.2 := by
    intro p hp
    rw [lcs_chord_eq]
    have h1 : (1:ℝ) / 4 ≤ lcs_arc p.2.1 p.2.2 / 2 := by linarith only [hp.2.2.2.1]
    have h2 : lcs_arc p.2.1 p.2.2 / 2 ≤ π / 2 := by
      have h3 := lcs_arc_le_pi p.2.1 p.2.2
      linarith only [h3]
    have hsin : sin (1 / 4) ≤ sin (lcs_arc p.2.1 p.2.2 / 2) :=
      sin_le_sin_of_le_of_le_pi_div_two (by linarith only [pi_pos]) h2 h1
    have hsinpos : 0 < sin (1 / 4 : ℝ) :=
      sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [pi_pos])
    linarith only [hsin, hsinpos]
  have hFcont : ContinuousOn F K := by
    have hG1 : ContinuousOn (fun p : ℝ × ℝ × ℝ => lcs_G p.1 p.2.1) K :=
      lcs_G_continuousOn continuousOn_fst
        (continuous_fst.comp continuous_snd).continuousOn (fun p hp => hp.1)
    have hG2 : ContinuousOn (fun p : ℝ × ℝ × ℝ => lcs_G p.1 p.2.2) K :=
      lcs_G_continuousOn continuousOn_fst
        (continuous_snd.comp continuous_snd).continuousOn (fun p hp => hp.1)
    apply ContinuousOn.div₀
    · exact hG1.sub hG2
    · have hcont : Continuous (fun p : ℝ × ℝ × ℝ => lcs_chord p.2.1 p.2.2) := by
        unfold lcs_chord
        fun_prop
      exact hcont.continuousOn
    · intro p hp
      exact ne_of_gt (hchord_pos p hp)
  obtain ⟨p₀, hp₀, hmax⟩ := hKcompact.exists_isMaxOn hKne hFcont
  have hFlt : F p₀ < 1 := by
    have hstrict := lcs_G_strict hp₀.1 hε hp₀.2.1 hp₀.2.2.1 hp₀.2.2.2.1 hp₀.2.2.2.2
    have hpos := hchord_pos p₀ hp₀
    rw [hF]
    simp only []
    rw [div_lt_one hpos]
    exact hstrict
  refine ⟨min (1 / 20) (1 - F p₀), lt_min (by norm_num) (by linarith [hFlt]), ?_⟩
  intro L hL x y hremote
  set β := min (1 / 20) (1 - F p₀)
  have hβ1 : β ≤ 1 / 20 := min_le_left _ _
  have hβ2 : β ≤ 1 - F p₀ := min_le_right _ _
  set ℓ := lcs_arc x y with hℓdef
  have hℓ0 : 0 ≤ ℓ := lcs_arc_nonneg x y
  have hchordnn : 0 ≤ lcs_chord x y := lcs_chord_nonneg x y
  have hΔlip : lcs_g L x - lcs_g L y ≤ lcs_c₁ L * ℓ :=
    le_trans (le_abs_self _) (lcs_g_lip_arc hL x y)
  by_cases hℓ : ℓ ≤ 1 / 2
  · -- 小弧长：`Δ ≤ c₁ℓ ≤ (91/100)ℓ`，`chord ≥ 95ℓ/96`
    have hchord_lb : 95 * ℓ / 96 ≤ lcs_chord x y := by
      rw [lcs_chord_eq, ← hℓdef]
      have hsin := sin_ge_sub_cube (show (0:ℝ) ≤ ℓ / 2 by linarith [hℓ0])
      have hℓ3 : ℓ ^ 3 / 24 ≤ ℓ / 96 := by
        have h1 : ℓ ^ 2 ≤ 1 / 4 := by nlinarith [hℓ, hℓ0]
        nlinarith [h1, hℓ0]
      linarith [hsin, hℓ3]
    have hc₁ := lcs_c₁_le hL
    have hΔ : lcs_g L x - lcs_g L y ≤ (19 / 20) * lcs_chord x y := by
      have h1 : lcs_g L x - lcs_g L y ≤ 91 / 100 * ℓ :=
        le_trans hΔlip (mul_le_mul_of_nonneg_right hc₁ hℓ0)
      nlinarith [h1, hchord_lb, hchordnn, hℓ0]
    have h2 : (19 / 20) * lcs_chord x y ≤ (1 - β) * lcs_chord x y := by
      apply mul_le_mul_of_nonneg_right _ hchordnn
      linarith [hβ1]
    exact le_trans hΔ h2
  · -- 大弧长：化到代表元，用紧集最大值
    have hℓ2 : 1 / 2 ≤ ℓ := le_of_not_ge hℓ
    set a := lcs_rep x; set b := lcs_rep y
    have ha := lcs_rep_mem x; have hb := lcs_rep_mem y
    have hpK : (L, a, b) ∈ K := by
      refine ⟨hL, ⟨ha.1, ha.2.le⟩, ⟨hb.1, hb.2.le⟩, ?_, ?_⟩
      · have h1 : lcs_arc a b = ℓ := lcs_arc_rep x y
        rw [h1]; exact hℓ2
      · rcases hremote with hr | hr
        · left
          show ε ≤ lcs_arc a 0
          have h0 : lcs_rep (0 : ℝ) = 0 := lcs_rep_eq_self ⟨le_rfl, by positivity⟩
          have h1 := lcs_arc_rep x 0
          rw [h0] at h1
          rw [h1]; exact hr
        · right
          show ε ≤ lcs_arc b L
          have hrepL : lcs_rep L = L :=
            lcs_rep_eq_self ⟨by linarith [hL.1, pi_pos], by linarith [hL.2, pi_pos]⟩
          have h1 := lcs_arc_rep y L
          rw [hrepL] at h1
          rw [h1]; exact hr
    have hFle : F (L, a, b) ≤ F p₀ := hmax hpK
    have hpos : 0 < lcs_chord a b := hchord_pos (L, a, b) hpK
    have hΔ : lcs_G L a - lcs_G L b ≤ (1 - β) * lcs_chord a b := by
      have h1 : (lcs_G L a - lcs_G L b) / lcs_chord a b ≤ 1 - β := by
        have h2 : F (L, a, b) = (lcs_G L a - lcs_G L b) / lcs_chord a b := rfl
        rw [← h2]
        linarith [hFle, hβ2]
      exact (div_le_iff₀ hpos).mp h1
    have hg_eq : lcs_g L x = lcs_G L a ∧ lcs_g L y = lcs_G L b := ⟨rfl, rfl⟩
    rw [hg_eq.1, hg_eq.2, ← lcs_chord_rep x y]
    exact hΔ

/-! ## 分离：稠密对 -/

lemma lcs_arc_comm (x y : ℝ) : lcs_arc x y = lcs_arc y x := by
  unfold lcs_arc
  rw [show y - x = -(x - y) by ring, AddCircle.coe_neg, norm_neg]

lemma lcs_arc_triangle (x y z : ℝ) : lcs_arc x z ≤ lcs_arc x y + lcs_arc y z := by
  have h : ∀ a b : ℝ, lcs_arc a b = dist (a : AddCircle (2 * π)) (b : AddCircle (2 * π)) := by
    intro a b
    unfold lcs_arc
    rw [dist_eq_norm, ← AddCircle.coe_sub]
  rw [h, h, h]
  exact dist_triangle _ _ _

lemma lcs_rep_add_zsmul (θ : ℝ) (k : ℤ) : lcs_rep (θ + k * (2 * π)) = lcs_rep θ := by
  unfold lcs_rep
  rw [show θ + k * (2 * π) = θ + k • (2 * π) by simp [zsmul_eq_mul]]
  exact toIcoMod_add_zsmul _ _ _ _

lemma lcs_arc_eq_min_rep_sub (x y : ℝ) :
    lcs_arc x y = min (lcs_rep (x - y)) (2 * π - lcs_rep (x - y)) := by
  obtain ⟨k, hk⟩ := lcs_exists_sub_rep (x - y)
  have h1 : lcs_arc x y = lcs_arc (lcs_rep (x - y)) 0 := by
    have h2 : lcs_arc (x - y) 0 = lcs_arc x y := by
      unfold lcs_arc
      rw [sub_zero]
    rw [← h2]
    nth_rewrite 1 [hk]
    exact lcs_arc_add_zsmul_left _ _ _
  rw [h1, lcs_arc_zero_of_mem ⟨(lcs_rep_mem _).1, (lcs_rep_mem _).2.le⟩]

/-- 分离：斜率 `≤ 1` 的非常值周期函数在某稠密（有理角）对上取正差，
弧距离 `> π/2`（原文 positive separation）。 -/
lemma lcs_separation {f : ℝ → ℝ} (hLip : lcs_Lip f) (hnonconst : ∃ u v, f u ≠ f v) :
    ∃ a b : ℚ, π / 2 < lcs_arc (a : ℝ) (b : ℝ) ∧ 0 < f (a : ℝ) - f (b : ℝ) := by
  -- 先取实数对 `p q`，`f p > f q`，弧距离 `≥ π/2`（对径点论证）
  obtain ⟨u, v, huv⟩ := hnonconst
  obtain ⟨p, q, hpq⟩ : ∃ p q, f q < f p := by
    rcases lt_or_gt_of_ne huv with h | h
    · exact ⟨v, u, h⟩
    · exact ⟨u, v, h⟩
  obtain ⟨p, q, hpq, harc⟩ : ∃ p q, f q < f p ∧ π / 2 ≤ lcs_arc p q := by
    by_cases h : π / 2 ≤ lcs_arc p q
    · exact ⟨p, q, hpq, h⟩
    · push_neg at h
      by_cases h2 : f (p + π) < f p
      · refine ⟨p, p + π, h2, ?_⟩
        have harcp : lcs_arc p (p + π) = π := by
          rw [lcs_arc_comm, lcs_arc_eq_min_rep_sub]
          have hrep : lcs_rep (p + π - p) = π := by
            rw [show p + π - p = π by ring]
            exact lcs_rep_eq_self ⟨pi_pos.le, by linarith [pi_pos]⟩
          rw [hrep, min_eq_left (by linarith [pi_pos])]
        rw [harcp]
        linarith [pi_pos]
      · push_neg at h2
        refine ⟨p + π, q, by linarith [hpq, h2], ?_⟩
        have harcp : lcs_arc (p + π) p = π := by
          rw [lcs_arc_eq_min_rep_sub]
          have hrep : lcs_rep (p + π - p) = π := by
            rw [show p + π - p = π by ring]
            exact lcs_rep_eq_self ⟨pi_pos.le, by linarith [pi_pos]⟩
          rw [hrep, min_eq_left (by linarith [pi_pos])]
        have htri := lcs_arc_triangle (p + π) q p
        rw [harcp, lcs_arc_comm q p] at htri
        linarith only [htri, h]
  -- 把 `p q` 沿圆弧推开 `η`，弧距离 `≥ π/2 + η`，再有理逼近
  set δ := lcs_rep (q - p) with hδdef
  have hδmem : δ ∈ Ico 0 (2 * π) := lcs_rep_mem _
  have hδ : δ ∈ Icc (π / 2) (3 * π / 2) := by
    have h1 : lcs_arc q p = min δ (2 * π - δ) := lcs_arc_eq_min_rep_sub q p
    rw [lcs_arc_comm] at h1
    constructor
    · by_contra hcon
      push_neg at hcon
      have : min δ (2 * π - δ) ≤ δ := min_le_left _ _
      linarith only [harc, h1, this, hcon]
    · by_contra hcon
      push_neg at hcon
      have : min δ (2 * π - δ) ≤ 2 * π - δ := min_le_right _ _
      linarith only [harc, h1, this, hcon, pi_pos]
  obtain ⟨k, hk⟩ := lcs_exists_sub_rep (q - p)
  -- `η` 小量
  set η := min (π / 16) ((f p - f q) / 8) with hηdef
  have hηpos : 0 < η := lt_min (by linarith [pi_pos]) (by linarith [hpq])
  have hηπ : η ≤ π / 16 := min_le_left _ _
  have hηf : η ≤ (f p - f q) / 8 := min_le_right _ _
  -- 推开方向按 `δ` 所在半边选
  obtain ⟨p₁, q₁, hp₁, hq₁, harc₁⟩ : ∃ p₁ q₁ : ℝ,
      |p₁ - p| = η ∧ |q₁ - q| = η ∧ π / 2 + η ≤ lcs_arc p₁ q₁ := by
    by_cases hδ2 : δ ≤ π
    · refine ⟨p - η, q + η, by rw [abs_of_nonpos (by linarith [hηpos] : p - η - p ≤ 0)]; ring,
        by rw [abs_of_nonneg (by linarith [hηpos] : (0:ℝ) ≤ q + η - q)]; ring, ?_⟩
      have hrep : lcs_rep ((q + η) - (p - η)) = δ + 2 * η := by
        have hform : (q + η) - (p - η) = (δ + 2 * η) + k * (2 * π) := by
          have hk' : q - p = δ + k * (2 * π) := hk
          linarith [hk']
        rw [hform, lcs_rep_add_zsmul]
        exact lcs_rep_eq_self ⟨by linarith [hδ.1, hηpos, pi_pos],
          by linarith [hδ2, hηπ, pi_pos]⟩
      rw [lcs_arc_comm, lcs_arc_eq_min_rep_sub, hrep]
      apply le_min <;> linarith [hδ.1, hδ2, hηπ, pi_pos]
    · push_neg at hδ2
      refine ⟨p + η, q - η, by rw [abs_of_nonneg (by linarith [hηpos] : (0:ℝ) ≤ p + η - p)]; ring,
        by rw [abs_of_nonpos (by linarith [hηpos] : q - η - q ≤ 0)]; ring, ?_⟩
      have hrep : lcs_rep ((q - η) - (p + η)) = δ - 2 * η := by
        have hform : (q - η) - (p + η) = (δ - 2 * η) + k * (2 * π) := by
          have hk' : q - p = δ + k * (2 * π) := hk
          linarith [hk']
        rw [hform, lcs_rep_add_zsmul]
        exact lcs_rep_eq_self ⟨by linarith [hδ2, hηπ, pi_pos],
          by linarith [hδ.2, pi_pos]⟩
      rw [lcs_arc_comm, lcs_arc_eq_min_rep_sub, hrep]
      apply le_min <;> linarith [hδ.1, hδ.2, hδ2, hηπ, pi_pos]
  -- 有理逼近
  obtain ⟨a, ha⟩ := exists_rat_near p₁ (show (0:ℝ) < η / 4 by linarith [hηpos])
  obtain ⟨b, hb⟩ := exists_rat_near q₁ (show (0:ℝ) < η / 4 by linarith [hηpos])
  refine ⟨a, b, ?_, ?_⟩
  · have htri := lcs_arc_triangle p₁ (a : ℝ) (b : ℝ)
    have htri2 := lcs_arc_triangle (a : ℝ) (b : ℝ) q₁
    have harca : lcs_arc p₁ (a : ℝ) ≤ η / 4 :=
      le_trans (lcs_arc_le_abs p₁ (a : ℝ)) ha.le
    have harcb : lcs_arc (b : ℝ) q₁ ≤ η / 4 :=
      le_trans (lcs_arc_le_abs (b : ℝ) q₁) (by
        rw [abs_sub_comm]; exact hb.le)
    have htri3 := lcs_arc_triangle p₁ (b : ℝ) q₁
    linarith [harc₁, htri, harca, harcb, hηpos]
  · have hflip : ∀ s t : ℝ, |f s - f t| ≤ |s - t| := by
      intro s t
      exact le_trans (hLip s t) (le_trans (lcs_chord_le_arc s t) (lcs_arc_le_abs s t))
    have h1 : |f (a : ℝ) - f p| ≤ η + η / 4 := by
      calc |f (a : ℝ) - f p| ≤ |(a : ℝ) - p| := hflip _ _
        _ ≤ |(a : ℝ) - p₁| + |p₁ - p| := abs_sub_le _ _ _
        _ ≤ η / 4 + η := by
            have h2 : |(a : ℝ) - p₁| < η / 4 := by rwa [abs_sub_comm]
            linarith [h2.le, hp₁.le]
        _ = η + η / 4 := by ring
    have h2 : |f (b : ℝ) - f q| ≤ η + η / 4 := by
      calc |f (b : ℝ) - f q| ≤ |(b : ℝ) - q| := hflip _ _
        _ ≤ |(b : ℝ) - q₁| + |q₁ - q| := abs_sub_le _ _ _
        _ ≤ η / 4 + η := by
            have h3 : |(b : ℝ) - q₁| < η / 4 := by rwa [abs_sub_comm]
            linarith only [h3.le, hq₁.le]
        _ = η + η / 4 := by ring
    have h3 := neg_le_of_abs_le h1
    have h4 := le_of_abs_le h2
    linarith only [hpq, hηf, h3, h4, hηpos]

/-! ## 稠密对 profile 与主定理 -/

/-- 有序对 `(a, b)` 的旋转/反射 profile（减基点值）。 -/
noncomputable def lcs_pair (a b t : ℝ) : ℝ :=
  if lcs_rep (b - a) = lcs_arc a b then
    lcs_g (lcs_arc a b) (t - a) - lcs_g (lcs_arc a b) (-a)
  else
    lcs_g (lcs_arc a b) (a - t) - lcs_g (lcs_arc a b) a

/-- profile 化到标准位置：差、弦距离、近/远参数与 `g_L` 一致。 -/
lemma lcs_pair_spec {a b : ℝ} (hab : π / 2 < lcs_arc a b) (x y : ℝ) :
    ∃ X Y : ℝ, lcs_arc X 0 = lcs_arc x a ∧ lcs_arc Y (lcs_arc a b) = lcs_arc y b ∧
      lcs_chord X Y = lcs_chord x y ∧
      lcs_pair a b x - lcs_pair a b y =
        lcs_g (lcs_arc a b) X - lcs_g (lcs_arc a b) Y := by
  set L := lcs_arc a b with hLdef
  have hL : L ∈ Icc (π / 2) π := ⟨hab.le, lcs_arc_le_pi a b⟩
  obtain ⟨k, hk⟩ := lcs_exists_sub_rep (b - a)
  by_cases hrep : lcs_rep (b - a) = L
  · refine ⟨x - a, y - a, by unfold lcs_arc; rw [sub_zero], ?_, ?_, ?_⟩
    · -- `arc (y-a) L = arc y b`，因 `b - a = L + k·2π`
      have hk' : b - a = L + k * (2 * π) := by rw [hk, hrep]
      unfold lcs_arc
      have hform : y - a - L = (y - b) + k * (2 * π) := by linarith only [hk']
      rw [hform, lcs_coe_add_zsmul]
    · unfold lcs_chord
      rw [show x - a - (y - a) = x - y by ring]
    · unfold lcs_pair
      rw [if_pos hrep, if_pos hrep]
      ring
  · have hrep2 : lcs_rep (b - a) = 2 * π - L := by
      have h1 : lcs_arc b a = min (lcs_rep (b - a)) (2 * π - lcs_rep (b - a)) :=
        lcs_arc_eq_min_rep_sub b a
      rw [lcs_arc_comm] at h1
      rcases min_choice (lcs_rep (b - a)) (2 * π - lcs_rep (b - a)) with hc | hc
      · rw [hc] at h1
        exact absurd h1.symm hrep
      · rw [hc] at h1
        have h2 : 2 * π - lcs_rep (b - a) = L := h1.symm
        linarith only [h2]
    refine ⟨a - x, a - y, ?_, ?_, ?_, ?_⟩
    · unfold lcs_arc
      rw [sub_zero, show a - x = -(x - a) by ring, AddCircle.coe_neg, norm_neg]
    · have hk' : b - a = (2 * π - L) + k * (2 * π) := by rw [hk, hrep2]
      unfold lcs_arc
      have hform : a - y - L = (-(y - b)) + ((-(k + 1) : ℤ) : ℝ) * (2 * π) := by
        push_cast
        linarith only [hk']
      rw [hform, lcs_coe_add_zsmul, AddCircle.coe_neg, norm_neg]
    · unfold lcs_chord
      rw [show a - x - (a - y) = -(x - y) by ring,
        show (-(x - y)) / 2 = -((x - y) / 2) by ring, sin_neg, abs_neg]
    · unfold lcs_pair
      rw [if_neg hrep, if_neg hrep]
      ring

lemma lcs_pair_periodic {a b : ℝ} (t : ℝ) :
    lcs_pair a b (t + 2 * π) = lcs_pair a b t := by
  unfold lcs_pair
  by_cases hrep : lcs_rep (b - a) = lcs_arc a b
  · rw [if_pos hrep, if_pos hrep,
      show t + 2 * π - a = (t - a) + 2 * π by ring, lcs_g_periodic]
  · rw [if_neg hrep, if_neg hrep, show a - (t + 2 * π) = (a - t) - 2 * π by ring]
    have h := lcs_g_periodic (lcs_arc a b) (a - t - 2 * π)
    rw [show a - t - 2 * π + 2 * π = a - t by ring] at h
    rw [← h]

lemma lcs_pair_zero {a b : ℝ} : lcs_pair a b 0 = 0 := by
  unfold lcs_pair
  by_cases hrep : lcs_rep (b - a) = lcs_arc a b
  · rw [if_pos hrep]; simp
  · rw [if_neg hrep]; simp

lemma lcs_pair_lip {a b : ℝ} (hab : π / 2 < lcs_arc a b) : lcs_Lip (lcs_pair a b) := by
  intro x y
  obtain ⟨X, Y, -, -, hchord, hΔ⟩ := lcs_pair_spec hab x y
  have hL : lcs_arc a b ∈ Icc (π / 2) π := ⟨hab.le, lcs_arc_le_pi a b⟩
  rw [hΔ, ← hchord]
  exact lcs_g_lip_chord hL X Y

lemma lcs_pair_norming {a b : ℝ} (hab : π / 2 < lcs_arc a b) :
    lcs_pair a b a - lcs_pair a b b = lcs_chord a b := by
  set L := lcs_arc a b with hLdef
  have hL : L ∈ Icc (π / 2) π := ⟨hab.le, lcs_arc_le_pi a b⟩
  have hchord : lcs_chord a b = lcs_D L := by
    rw [lcs_chord_eq]
    rfl
  rw [hchord]
  obtain ⟨k, hk⟩ := lcs_exists_sub_rep (b - a)
  by_cases hrep : lcs_rep (b - a) = L
  · have h1 : lcs_pair a b a = lcs_D L - lcs_g L (-a) := by
      unfold lcs_pair
      rw [if_pos hrep]
      have hg0 : lcs_g L (a - a) = lcs_D L := by
        rw [sub_self]
        unfold lcs_g
        rw [lcs_rep_eq_self ⟨le_rfl, by positivity⟩,
          lcs_G_of_le hL (by linarith only [hL.1, pi_pos])]
        simp
      rw [hg0]
    have h2 : lcs_pair a b b = -lcs_g L (-a) := by
      unfold lcs_pair
      rw [if_pos hrep]
      have hgL : lcs_g L (b - a) = 0 := by
        unfold lcs_g
        rw [hrep, lcs_G_of_ge hL le_rfl]
        simp
      rw [hgL]
      ring
    rw [h1, h2]
    ring
  · have hrep2 : lcs_rep (b - a) = 2 * π - L := by
      have h1 : lcs_arc b a = min (lcs_rep (b - a)) (2 * π - lcs_rep (b - a)) :=
        lcs_arc_eq_min_rep_sub b a
      rw [lcs_arc_comm] at h1
      rcases min_choice (lcs_rep (b - a)) (2 * π - lcs_rep (b - a)) with hc | hc
      · rw [hc] at h1
        exact absurd h1.symm hrep
      · rw [hc] at h1
        have h2 : 2 * π - lcs_rep (b - a) = L := h1.symm
        linarith only [h2]
    have h1 : lcs_pair a b a = lcs_D L - lcs_g L a := by
      unfold lcs_pair
      rw [if_neg hrep]
      have hg0 : lcs_g L (a - a) = lcs_D L := by
        rw [sub_self]
        unfold lcs_g
        rw [lcs_rep_eq_self ⟨le_rfl, by positivity⟩,
          lcs_G_of_le hL (by linarith only [hL.1, pi_pos])]
        simp
      rw [hg0]
    have h2 : lcs_pair a b b = -lcs_g L a := by
      unfold lcs_pair
      rw [if_neg hrep]
      have hgL : lcs_g L (a - b) = 0 := by
        unfold lcs_g
        have hrepab : lcs_rep (a - b) = L := by
          have hk' : b - a = (2 * π - L) + k * (2 * π) := by rw [hk, hrep2]
          have hform : a - b = L + ((-(k + 1) : ℤ) : ℝ) * (2 * π) := by
            push_cast
            linarith only [hk']
          rw [hform, lcs_rep_add_zsmul]
          exact lcs_rep_eq_self ⟨by linarith only [hL.1, pi_pos],
            by linarith only [hL.2, pi_pos]⟩
        rw [hrepab, lcs_G_of_ge hL le_rfl]
        simp
      rw [hgL]
      ring
    rw [h1, h2]
    ring

/-- 主定理：弦距离 `Lip₀(T)` 有 SBCP。斜率形式陈述（见文件头编码说明）：
存在 `R > 0` 与可数族范数恰为一的周期 profile，使每个斜率 `≤ 1`
非常值周期 `f` 被某半径 `R` 球覆盖，距离 `≤ R - δ < R`。 -/
theorem lcs_main :
    ∃ R : ℝ, 0 < R ∧ ∃ (ι : Type) (_ : Countable ι) (g : ι → ℝ → ℝ),
      (∀ i, (∀ t, g i (t + 2 * π) = g i t) ∧ g i 0 = 0 ∧ lcs_Lip (g i) ∧
        ∃ x y, g i x - g i y = lcs_chord x y) ∧
      ∀ f : ℝ → ℝ, (∀ t, f (t + 2 * π) = f t) → f 0 = 0 → lcs_Lip f →
        (∃ u v, f u ≠ f v) →
        ∃ i, ∃ δ : ℝ, 0 < δ ∧ ∀ x y,
          (R * g i x - f x) - (R * g i y - f y) ≤ (R - δ) * lcs_chord x y := by
  obtain ⟨ε, η, hε, hη, hεπ, hlocal⟩ := lcs_local_gap
  obtain ⟨β, hβ, hremote⟩ := lcs_remote_gap hε hεπ.le
  set R := max η⁻¹ (2 / β) with hRdef
  have hRpos : 0 < R := lt_of_lt_of_le (by positivity : (0:ℝ) < 2 / β) (le_max_right _ _)
  have hRη : 1 ≤ R * η := by
    have h1 : η⁻¹ ≤ R := le_max_left _ _
    have h2 := mul_le_mul_of_nonneg_right h1 hη.le
    rwa [inv_mul_cancel₀ hη.ne'] at h2
  have hRβ : 2 ≤ R * β := by
    have h1 : 2 / β ≤ R := le_max_right _ _
    have h2 := mul_le_mul_of_nonneg_right h1 hβ.le
    rwa [div_mul_cancel₀ 2 hβ.ne'] at h2
  refine ⟨R, hRpos, {p : ℚ × ℚ // π / 2 < lcs_arc (p.1 : ℝ) (p.2 : ℝ)}, inferInstance,
    fun i => lcs_pair (i.1.1 : ℝ) (i.1.2 : ℝ), ?_, ?_⟩
  · intro i
    exact ⟨fun t => lcs_pair_periodic t, lcs_pair_zero, lcs_pair_lip i.2,
      (i.1.1 : ℝ), (i.1.2 : ℝ), lcs_pair_norming i.2⟩
  · intro f _hfper _hf0 hfLip hfnonconst
    obtain ⟨a, b, hab, hh⟩ := lcs_separation hfLip hfnonconst
    set i : {p : ℚ × ℚ // π / 2 < lcs_arc (p.1 : ℝ) (p.2 : ℝ)} := ⟨(a, b), hab⟩
    set h := f (a : ℝ) - f (b : ℝ) with hhdef
    refine ⟨i, min (h / 2) (R * β - 1),
      lt_min (by linarith only [hh]) (by linarith only [hRβ]), ?_⟩
    intro x y
    set L := lcs_arc (a : ℝ) (b : ℝ) with hLdef
    have hL : L ∈ Icc (π / 2) π := ⟨hab.le, lcs_arc_le_pi _ _⟩
    obtain ⟨X, Y, hX, hY, hchord, hΔ⟩ := lcs_pair_spec hab x y
    set s := lcs_arc x (a : ℝ)
    set t := lcs_arc y (b : ℝ)
    have hchordnn : 0 ≤ lcs_chord x y := lcs_chord_nonneg x y
    have hδ1 : min (h / 2) (R * β - 1) ≤ h / 2 := min_le_left _ _
    have hδ2 : min (h / 2) (R * β - 1) ≤ R * β - 1 := min_le_right _ _
    -- 目标化为 `RΔ - (f x - f y) ≤ (R - δ) chord`
    have hgoal : (R * lcs_pair (a : ℝ) (b : ℝ) x - f x) -
        (R * lcs_pair (a : ℝ) (b : ℝ) y - f y) =
        R * (lcs_pair (a : ℝ) (b : ℝ) x - lcs_pair (a : ℝ) (b : ℝ) y) - (f x - f y) := by
      ring
    rw [hgoal, hΔ]
    by_cases hnear : s ≤ ε ∧ t ≤ ε
    · -- 近对：局部间隙
      have hloc := hlocal L hL X Y (by rw [hX]; exact hnear.1) (by rw [hY]; exact hnear.2)
      rw [hX, hY, hchord] at hloc
      have hfxy : h - (s + t) ≤ f x - f y := by
        have h1 : f (a : ℝ) - f x ≤ s := by
          refine le_trans (le_abs_self _) (le_trans (hfLip (a : ℝ) x) ?_)
          exact le_trans (lcs_chord_le_arc _ _) (by rw [lcs_arc_comm])
        have h2 : f y - f (b : ℝ) ≤ t :=
          le_trans (le_abs_self _) (le_trans (hfLip y (b : ℝ)) (lcs_chord_le_arc _ _))
        linarith only [h1, h2, hhdef.le]
      have hstnn : (0:ℝ) ≤ s + t := by
        have h1 := lcs_arc_nonneg x (a : ℝ)
        have h2 := lcs_arc_nonneg y (b : ℝ)
        linarith only [h1, h2]
      have hchord2 : lcs_chord x y ≤ 2 := lcs_chord_le_two x y
      nlinarith only [hloc, hfxy, hRη, hstnn, hchord2, hchordnn, hh, hδ1, hRpos]
    · -- 远程对：远程间隙
      have hrem : ε ≤ s ∨ ε ≤ t := by
        by_contra hcon
        push_neg at hcon
        exact hnear ⟨hcon.1.le, hcon.2.le⟩
      have hrem' : ε ≤ lcs_arc X 0 ∨ ε ≤ lcs_arc Y L := by
        rw [hX, hY]
        exact hrem
      have hΔbound := hremote L hL X Y hrem'
      rw [hchord] at hΔbound
      have hfxy : -(f x - f y) ≤ lcs_chord x y :=
        le_trans (neg_le_abs _) (hfLip x y)
      nlinarith only [hΔbound, hfxy, hchordnn, hδ2, hRpos]

/-! ## 补充段：抽象几何充分条件 -/

/-- SBCP（对偶空间版）：存在 `R > 0` 与可数族范数恰为 `R` 的中心，
半径 `R` 开球覆盖对偶单位球面。 -/
def lcs_HasSbcp.{u} (Y : Type u) [NormedAddCommGroup Y] [NormedSpace ℝ Y] : Prop :=
  ∃ R > 0, ∃ (ι : Type u) (_ : Countable ι) (f : ι → (Y →L[ℝ] ℝ)),
    (∀ i, ‖f i‖ = R) ∧ ∀ φ : Y →L[ℝ] ℝ, ‖φ‖ = 1 → ∃ i, ‖φ - f i‖ < R

/-- 抽象充分条件（原文补充段第一段）：可数 `Γ ⊆ S_Y` 正分离非零泛函，
且有公共 `c > 0` 使每 `x ∈ Γ` 有单位泛函 `g_x` 满足
`c‖y - x‖ ≤ 1 - g_x y`（`y ∈ B_Y`），则 `Y*` 有 SBCP。
原文设 `Y` Banach，证明不用完备性，取赋范空间。 -/
theorem lcs_sbcp_of_sep_gap {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {Γ : Set Y} (hΓ : Γ.Countable)
    (hΓs : ∀ x ∈ Γ, ‖x‖ = 1)
    (hsep : ∀ φ : Y →L[ℝ] ℝ, φ ≠ 0 → ∃ x ∈ Γ, 0 < φ x)
    {c : ℝ} (hc : 0 < c)
    (hg : ∀ x ∈ Γ, ∃ g : Y →L[ℝ] ℝ, ‖g‖ = 1 ∧
      ∀ y : Y, ‖y‖ ≤ 1 → c * ‖y - x‖ ≤ 1 - g y) :
    lcs_HasSbcp Y := by
  choose g hg₁ hg₂ using fun x : Γ => hg x x.2
  set R := max c⁻¹ 1 with hR
  have hR0 : 0 < R := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hRc : 1 ≤ R * c := by
    have h := mul_le_mul_of_nonneg_right (le_max_left c⁻¹ 1) hc.le
    rwa [inv_mul_cancel₀ hc.ne'] at h
  refine ⟨R, hR0, ↥Γ, hΓ.to_subtype, fun x => R • g x, fun x => ?_, fun φ hφ => ?_⟩
  · rw [norm_smul, hg₁ x, mul_one, Real.norm_of_nonneg hR0.le]
  · obtain ⟨x, hxΓ, hx⟩ := hsep φ (fun h => by simp [h] at hφ)
    refine ⟨⟨x, hxΓ⟩, ?_⟩
    have key : ∀ y : Y, ‖y‖ ≤ 1 → (R • g ⟨x, hxΓ⟩ - φ) y ≤ R - φ x := by
      intro y hy
      have h1 : R * g ⟨x, hxΓ⟩ y ≤ R - R * c * ‖y - x‖ := by
        have h := mul_le_mul_of_nonneg_left (hg₂ ⟨x, hxΓ⟩ y hy) hR0.le
        linarith only [h]
      have h2 : φ x - ‖y - x‖ ≤ φ y := by
        have h := ContinuousLinearMap.le_opNorm φ (y - x)
        rw [hφ, one_mul, Real.norm_eq_abs] at h
        have h' : φ y = φ x + φ (y - x) := by
          rw [map_sub]; ring
        have h3 := neg_le_of_abs_le h
        linarith only [h3, h']
      simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
        smul_eq_mul]
      nlinarith only [h1, h2, hRc, norm_nonneg (y - x)]
    have hφx : φ x ≤ R := by
      have h := ContinuousLinearMap.le_opNorm φ x
      rw [hφ, hΓs x hxΓ, mul_one, Real.norm_eq_abs] at h
      exact le_trans (le_trans (le_abs_self _) h) (le_max_right _ _)
    have hnorm : ‖R • g ⟨x, hxΓ⟩ - φ‖ ≤ R - φ x := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by linarith only [hφx]) fun y => ?_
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
          linarith only [h]
        have hyz : y = ‖y‖ • z := by
          rw [hz, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hy), one_smul]
        calc ‖(R • g ⟨x, hxΓ⟩ - φ) y‖
            = ‖y‖ * |(R • g ⟨x, hxΓ⟩ - φ) z| := by
              nth_rewrite 1 [hyz]
              rw [map_smul, norm_smul, Real.norm_of_nonneg (norm_nonneg y),
                Real.norm_eq_abs]
          _ ≤ ‖y‖ * (R - φ x) :=
              mul_le_mul_of_nonneg_left habs (norm_nonneg y)
          _ = (R - φ x) * ‖y‖ := mul_comm _ _
    rw [norm_sub_rev]
    exact lt_of_le_of_lt hnorm (sub_lt_self R hx)

end Lcs
