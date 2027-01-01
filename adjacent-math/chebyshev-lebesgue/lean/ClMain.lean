import ClRPos
import StrictlyIncreasingA
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# 唯一反射曲率跃迁（原文主定理）

原文 `UniqueTransitions.md` 主定理：每个 `j ≥ 1`，在 `n ≥ 2j+1` 中
恰有一个阈值 `n_j` 使 `D(n-j) > 0 ⟺ n ≥ n_j`，且 `n > 2j+1` 时
归一化量 `(h D(n-j)) / cos ((2j+1) h)` 关于 `n` 严格递增。

引用输入（原文亦为引用，作具名假设 `hcenter`、`hformula`、`hlim`）：
源论文 §3.2 的中心值 `D(j+1) = -((2j+1)²-1)/3`、Proposition 3.1 的
精确曲率恒等式、Theorem 4.1 的渐近 `h D(n-j) = log n - K_j + o(1)`
（此处只用其推论 `h D(n-j) → +∞`）。其余——恒等式化为
`F_n = a_n - R(h)`、`a_n` 递增、`R` 递增、唯一阈值——全部证明。
-/

open Real Finset Filter

namespace ChebyshevLebesgue

/-- `h = π / (2n)`。 -/
noncomputable def cl_h (n : ℕ) : ℝ := π / (2 * n)

/-- `P_r = Σ_{m=1}^r cot (m h)`（`h = π/(2n)`）。 -/
noncomputable def cl_P (n r : ℕ) : ℝ :=
  ∑ i ∈ Finset.range r, cos (((i + 1 : ℕ) : ℝ) * cl_h n) / sin (((i + 1 : ℕ) : ℝ) * cl_h n)

/-- `Q_r = Σ_{m=1}^r cot² (m h)`。 -/
noncomputable def cl_Q (n r : ℕ) : ℝ :=
  ∑ i ∈ Finset.range r, (cos (((i + 1 : ℕ) : ℝ) * cl_h n) / sin (((i + 1 : ℕ) : ℝ) * cl_h n)) ^ 2

/-- 归一化曲率 `F_n = h D(n-j) / cos (q h)`。 -/
noncomputable def cl_F (j : ℕ) (D : ℕ → ℝ) (n : ℕ) : ℝ :=
  cl_h n * D (n - j) / cos (cl_q j * cl_h n)

lemma cl_h_pos {n : ℕ} (hn : 0 < n) : 0 < cl_h n := by
  rw [cl_h]; positivity

lemma cl_nh {n : ℕ} (hn : 0 < n) : (n : ℝ) * cl_h n = π / 2 := by
  rw [cl_h]
  field_simp

lemma cl_P_add (n a b : ℕ) :
    cl_P n (a + b) = cl_P n a
      + ∑ i ∈ Finset.range b,
          cos (((a + 1 + i : ℕ) : ℝ) * cl_h n) / sin (((a + 1 + i : ℕ) : ℝ) * cl_h n) := by
  have h := Finset.sum_range_add
    (fun i => cos (((i + 1 : ℕ) : ℝ) * cl_h n) / sin (((i + 1 : ℕ) : ℝ) * cl_h n)) a b
  refine h.trans (congrArg (HAdd.hAdd _) ?_)
  exact Finset.sum_congr rfl fun i _ => by
    rw [show a + i + 1 = a + 1 + i from by omega]

lemma cl_Q_add (n a b : ℕ) :
    cl_Q n (a + b) = cl_Q n a
      + ∑ i ∈ Finset.range b,
          (cos (((a + 1 + i : ℕ) : ℝ) * cl_h n) / sin (((a + 1 + i : ℕ) : ℝ) * cl_h n)) ^ 2 := by
  have h := Finset.sum_range_add
    (fun i => (cos (((i + 1 : ℕ) : ℝ) * cl_h n) / sin (((i + 1 : ℕ) : ℝ) * cl_h n)) ^ 2) a b
  refine h.trans (congrArg (HAdd.hAdd _) ?_)
  exact Finset.sum_congr rfl fun i _ => by
    rw [show a + i + 1 = a + 1 + i from by omega]

/-- 尾段反射：`cot ((n-l) h) = tan (l h)`（`n h = π/2`）。 -/
lemma cl_P_tail {j n : ℕ} (hj : 1 ≤ j) (hn : 2 * j + 1 < n) :
    (∑ i ∈ Finset.range j,
        cos (((n - j + i : ℕ) : ℝ) * cl_h n) / sin (((n - j + i : ℕ) : ℝ) * cl_h n))
      = ∑ r ∈ Finset.range j, tan (((r + 1 : ℕ) : ℝ) * cl_h n) := by
  have hn0 : 0 < n := by omega
  have hrefl := Finset.sum_range_reflect
    (fun i => cos (((n - j + i : ℕ) : ℝ) * cl_h n)
      / sin (((n - j + i : ℕ) : ℝ) * cl_h n)) j
  rw [← hrefl]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  have hidx : n - j + (j - 1 - i) = n - 1 - i := by omega
  rw [hidx]
  have hangle : ((n - 1 - i : ℕ) : ℝ) * cl_h n
      = π / 2 - ((i + 1 : ℕ) : ℝ) * cl_h n := by
    have hcast : ((n - 1 - i : ℕ) : ℝ) = (n : ℝ) - ((i + 1 : ℕ) : ℝ) := by
      have h1 : n - 1 - i = n - (i + 1) := by omega
      rw [h1, Nat.cast_sub (by omega : i + 1 ≤ n)]
    rw [hcast, sub_mul, cl_nh hn0]
  rw [hangle, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub,
    Real.tan_eq_sin_div_cos]

lemma cl_Q_tail {j n : ℕ} (hj : 1 ≤ j) (hn : 2 * j + 1 < n) :
    (∑ i ∈ Finset.range j,
        (cos (((n - j + i : ℕ) : ℝ) * cl_h n) / sin (((n - j + i : ℕ) : ℝ) * cl_h n)) ^ 2)
      = ∑ r ∈ Finset.range j, (tan (((r + 1 : ℕ) : ℝ) * cl_h n)) ^ 2 := by
  have hn0 : 0 < n := by omega
  have hrefl := Finset.sum_range_reflect
    (fun i => (cos (((n - j + i : ℕ) : ℝ) * cl_h n)
      / sin (((n - j + i : ℕ) : ℝ) * cl_h n)) ^ 2) j
  rw [← hrefl]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  have hidx : n - j + (j - 1 - i) = n - 1 - i := by omega
  rw [hidx]
  have hangle : ((n - 1 - i : ℕ) : ℝ) * cl_h n
      = π / 2 - ((i + 1 : ℕ) : ℝ) * cl_h n := by
    have hcast : ((n - 1 - i : ℕ) : ℝ) = (n : ℝ) - ((i + 1 : ℕ) : ℝ) := by
      have h1 : n - 1 - i = n - (i + 1) := by omega
      rw [h1, Nat.cast_sub (by omega : i + 1 ≤ n)]
    rw [hcast, sub_mul, cl_nh hn0]
  rw [hangle, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub,
    Real.tan_eq_sin_div_cos]

/-- 已有形式化的 `a_n` 即 `h * P_{n-1}`。 -/
lemma cl_a_eq (n : ℕ) : a n = cl_h n * cl_P n (n - 1) := by
  show (π / (2 * n)) * ∑ m ∈ Finset.Ico 1 n, cos (m * π / (2 * n)) / sin (m * π / (2 * n))
      = (π / (2 * n)) * ∑ i ∈ Finset.range (n - 1),
          cos (((i + 1 : ℕ) : ℝ) * (π / (2 * n))) / sin (((i + 1 : ℕ) : ℝ) * (π / (2 * n)))
  rw [Finset.sum_Ico_eq_sum_range]
  refine congrArg (HMul.hMul _) (Finset.sum_congr rfl fun i _ => ?_)
  have hangle : ((1 + i : ℕ) : ℝ) * π / (2 * n)
      = ((i + 1 : ℕ) : ℝ) * (π / (2 * n)) := by
    push_cast
    ring
  rw [hangle]

/-- 原文 §1：由 Proposition 3.1 的恒等式化得 `F_n = a_n - R(h)`。 -/
lemma cl_F_eq {j n : ℕ} {D : ℕ → ℝ} (hj : 1 ≤ j) (hn : 2 * j + 1 < n)
    (hformula : D (n - j) = cos (cl_q j * cl_h n)
        * (cl_P n j + cl_P n (n - j - 1) - cl_P n (2 * j))
      - sin (cl_q j * cl_h n)
        * ((cl_Q n (2 * j) - cl_Q n j - cl_Q n (n - 1) + cl_Q n (n - j - 1))
          + ((n : ℝ) ^ 2 - 1) / 3)) :
    cl_F j D n = a n - cl_R j (cl_h n) := by
  have hn0 : 0 < n := by omega
  have hh : 0 < cl_h n := cl_h_pos hn0
  have hq0 : (0:ℝ) < cl_q j := cl_q_pos j
  have hqn : cl_q j < n := by
    rw [cl_q]; push_cast
    have : (2 * j + 1 : ℕ) < n := hn
    exact_mod_cast this
  have hqh : cl_q j * cl_h n < π / 2 := by
    have h1 : cl_q j * cl_h n < (n : ℝ) * cl_h n :=
      mul_lt_mul_of_pos_right hqn hh
    rwa [cl_nh hn0] at h1
  have hcosq : 0 < cos (cl_q j * cl_h n) :=
    cos_pos_of_mem_Ioo ⟨by linarith [pi_pos, mul_pos hq0 hh], hqh⟩
  -- P、Q 的分段
  have hP2j : cl_P n (2 * j) = cl_P n j
      + ∑ r ∈ Finset.range j,
          cos (((j + 1 + r : ℕ) : ℝ) * cl_h n) / sin (((j + 1 + r : ℕ) : ℝ) * cl_h n) := by
    have h1 : 2 * j = j + j := by ring
    rw [h1, cl_P_add]
  have hPn : cl_P n (n - 1) = cl_P n (n - j - 1)
      + ∑ r ∈ Finset.range j, tan (((r + 1 : ℕ) : ℝ) * cl_h n) := by
    have h1 : n - 1 = (n - j - 1) + j := by omega
    rw [h1, cl_P_add]
    refine congrArg (HAdd.hAdd _) ?_
    have h2 : (∑ i ∈ Finset.range j,
          cos (((n - j - 1 + 1 + i : ℕ) : ℝ) * cl_h n)
            / sin (((n - j - 1 + 1 + i : ℕ) : ℝ) * cl_h n))
        = ∑ i ∈ Finset.range j,
          cos (((n - j + i : ℕ) : ℝ) * cl_h n) / sin (((n - j + i : ℕ) : ℝ) * cl_h n) := by
      apply Finset.sum_congr rfl
      intro i _
      have : n - j - 1 + 1 + i = n - j + i := by omega
      rw [this]
    rw [h2, cl_P_tail hj hn]
  have hQ2j : cl_Q n (2 * j) = cl_Q n j
      + ∑ r ∈ Finset.range j,
          (cos (((j + 1 + r : ℕ) : ℝ) * cl_h n) / sin (((j + 1 + r : ℕ) : ℝ) * cl_h n)) ^ 2 := by
    have h1 : 2 * j = j + j := by ring
    rw [h1, cl_Q_add]
  have hQn : cl_Q n (n - 1) = cl_Q n (n - j - 1)
      + ∑ r ∈ Finset.range j, (tan (((r + 1 : ℕ) : ℝ) * cl_h n)) ^ 2 := by
    have h1 : n - 1 = (n - j - 1) + j := by omega
    rw [h1, cl_Q_add]
    refine congrArg (HAdd.hAdd _) ?_
    have h2 : (∑ i ∈ Finset.range j,
          (cos (((n - j - 1 + 1 + i : ℕ) : ℝ) * cl_h n)
            / sin (((n - j - 1 + 1 + i : ℕ) : ℝ) * cl_h n)) ^ 2)
        = ∑ i ∈ Finset.range j,
          (cos (((n - j + i : ℕ) : ℝ) * cl_h n) / sin (((n - j + i : ℕ) : ℝ) * cl_h n)) ^ 2 := by
      apply Finset.sum_congr rfl
      intro i _
      have : n - j - 1 + 1 + i = n - j + i := by omega
      rw [this]
    rw [h2, cl_Q_tail hj hn]
  -- Σ u、Σ v 与 h 乘尾段和的关系
  have hSu : (∑ r ∈ Finset.range j, cl_u (j + 1 + r) (cl_h n))
      = cl_h n * ∑ r ∈ Finset.range j,
          cos (((j + 1 + r : ℕ) : ℝ) * cl_h n) / sin (((j + 1 + r : ℕ) : ℝ) * cl_h n) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    rw [cl_u]; ring
  have hSv : (∑ r ∈ Finset.range j, cl_v (r + 1) (cl_h n))
      = cl_h n * ∑ r ∈ Finset.range j, tan (((r + 1 : ℕ) : ℝ) * cl_h n) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    rw [cl_v]
  have hSu2 : (∑ r ∈ Finset.range j, (cl_u (j + 1 + r) (cl_h n)) ^ 2)
      = cl_h n ^ 2 * ∑ r ∈ Finset.range j,
          (cos (((j + 1 + r : ℕ) : ℝ) * cl_h n) / sin (((j + 1 + r : ℕ) : ℝ) * cl_h n)) ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    rw [cl_u]; ring
  have hSv2 : (∑ r ∈ Finset.range j, (cl_v (r + 1) (cl_h n)) ^ 2)
      = cl_h n ^ 2 * ∑ r ∈ Finset.range j, (tan (((r + 1 : ℕ) : ℝ) * cl_h n)) ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    rw [cl_v]; ring
  have ha : a n = cl_h n * cl_P n (n - j - 1)
      + cl_h n * ∑ r ∈ Finset.range j, tan (((r + 1 : ℕ) : ℝ) * cl_h n) := by
    rw [cl_a_eq, hPn]; ring
  have hU : cl_h n * (cl_P n j + cl_P n (n - j - 1) - cl_P n (2 * j))
      = a n - (∑ r ∈ Finset.range j, cl_u (j + 1 + r) (cl_h n))
        - (∑ r ∈ Finset.range j, cl_v (r + 1) (cl_h n)) := by
    linear_combination -ha + hSu + hSv - cl_h n * hP2j
  have hB : cl_B j (cl_h n) = cl_h n ^ 2
      * ((cl_Q n (2 * j) - cl_Q n j - cl_Q n (n - 1) + cl_Q n (n - j - 1))
        + ((n : ℝ) ^ 2 - 1) / 3) := by
    have hnh2 : cl_h n ^ 2 * ((n : ℝ) ^ 2 - 1) / 3
        = π ^ 2 / 12 - cl_h n ^ 2 / 3 := by
      have h1 := cl_nh hn0
      have h2 : ((n : ℝ) * cl_h n) ^ 2 = (π / 2) ^ 2 := by rw [h1]
      nlinarith [h2]
    rw [cl_B]
    linear_combination hSu2 - hSv2 - cl_h n ^ 2 * hQ2j + cl_h n ^ 2 * hQn
      - hnh2
  calc cl_F j D n
      = cl_h n * (cl_P n j + cl_P n (n - j - 1) - cl_P n (2 * j))
        - cl_A j (cl_h n) * cl_B j (cl_h n) := by
        have hhne : cl_h n ≠ 0 := ne_of_gt hh
        have hcosne : cos (cl_q j * cl_h n) ≠ 0 := ne_of_gt hcosq
        have hcosne2 : cos (cl_h n * cl_q j) ≠ 0 := by
          rwa [mul_comm]
        rw [cl_F, hformula, cl_A, hB, Real.tan_eq_sin_div_cos]
        field_simp
    _ = a n - cl_R j (cl_h n) := by
        rw [cl_R, hU]; ring

/-- 原文主定理。引用输入为具名假设（见文件头）。 -/
theorem cl_main {j : ℕ} (hj : 1 ≤ j) (D : ℕ → ℝ)
    (hcenter : D (j + 1) = -(((2 * j + 1 : ℕ) : ℝ) ^ 2 - 1) / 3)
    (hformula : ∀ n, 2 * j + 1 < n → D (n - j)
      = cos (cl_q j * cl_h n)
          * (cl_P n j + cl_P n (n - j - 1) - cl_P n (2 * j))
        - sin (cl_q j * cl_h n)
          * ((cl_Q n (2 * j) - cl_Q n j - cl_Q n (n - 1) + cl_Q n (n - j - 1))
            + ((n : ℝ) ^ 2 - 1) / 3))
    (hlim : Tendsto (fun n => cl_h n * D (n - j)) atTop atTop) :
    StrictMonoOn (cl_F j D) {n | 2 * j + 1 < n}
      ∧ ∃! t, ∀ n, 2 * j + 1 ≤ n → (0 < D (n - j) ↔ t ≤ n) := by
  -- F 严格递增
  have hFmono : StrictMonoOn (cl_F j D) {n | 2 * j + 1 < n} := by
    intro n1 hn1 n2 hn2 hlt
    rw [Set.mem_setOf_eq] at hn1 hn2
    rw [cl_F_eq hj hn1 (hformula n1 hn1), cl_F_eq hj hn2 (hformula n2 hn2)]
    have ha : a n1 < a n2 :=
      a_strictMonoOn (by rw [Set.mem_Ici]; omega) (by rw [Set.mem_Ici]; omega) hlt
    have hh1 : 0 < cl_h n1 := cl_h_pos (by omega)
    have hh2 : 0 < cl_h n2 := cl_h_pos (by omega)
    have hhlt : cl_h n2 < cl_h n1 := by
      rw [cl_h, cl_h]
      apply div_lt_div_of_pos_left pi_pos
        (mul_pos (by norm_num) (by exact_mod_cast (by omega : 0 < n1)))
      have : (n1 : ℝ) < n2 := by exact_mod_cast hlt
      linarith
    have hR : cl_R j (cl_h n2) < cl_R j (cl_h n1) := by
      rcases eq_or_lt_of_le hj with rfl | hj2
      · apply cl_R_strictMonoOn_Ioc_one _ _ hhlt
        · constructor
          · exact hh2
          · rw [cl_h]
            apply div_le_div_of_nonneg_left pi_pos.le (by norm_num)
            have : (4 : ℝ) ≤ n2 := by exact_mod_cast (by omega : 4 ≤ n2)
            linarith
        · constructor
          · exact hh1
          · rw [cl_h]
            apply div_le_div_of_nonneg_left pi_pos.le (by norm_num)
            have : (4 : ℝ) ≤ n1 := by exact_mod_cast (by omega : 4 ≤ n1)
            linarith
      · have hmem : ∀ n, 2 * j + 1 < n → cl_h n ∈ Set.Ioo 0 (π / (2 * cl_q j)) := by
          intro n hn
          constructor
          · exact cl_h_pos (by omega)
          · rw [cl_h]
            apply div_lt_div_of_pos_left pi_pos (mul_pos (by norm_num) (cl_q_pos j))
            have hqn : cl_q j < n := by
              rw [cl_q]; push_cast
              exact_mod_cast hn
            linarith [cl_q_pos j]
        exact cl_R_strictMonoOn_Ioo hj2 (hmem n2 hn2) (hmem n1 hn1) hhlt
    linarith
  -- 符号：n > q 时 D(n-j) > 0 ⟺ F n > 0
  have hsign : ∀ n, 2 * j + 1 < n → (0 < D (n - j) ↔ 0 < cl_F j D n) := by
    intro n hn
    have hh : 0 < cl_h n := cl_h_pos (by omega)
    have hq0 : (0:ℝ) < cl_q j := cl_q_pos j
    have hqn : cl_q j < n := by
      rw [cl_q]; push_cast; exact_mod_cast hn
    have hqh : cl_q j * cl_h n < π / 2 := by
      have h1 : cl_q j * cl_h n < (n : ℝ) * cl_h n :=
        mul_lt_mul_of_pos_right hqn hh
      rwa [cl_nh (by omega)] at h1
    have hcosq : 0 < cos (cl_q j * cl_h n) :=
      cos_pos_of_mem_Ioo ⟨by linarith [pi_pos, mul_pos hq0 hh], hqh⟩
    constructor
    · intro hD
      rw [cl_F]
      exact div_pos (mul_pos hh hD) hcosq
    · intro hF
      rw [cl_F] at hF
      have h1 : 0 < cl_h n * D (n - j) :=
        (div_pos_iff_of_pos_right hcosq).mp hF
      exact (mul_pos_iff_of_pos_left hh).mp h1
  -- 中心值负
  have hcenter_neg : D (j + 1) < 0 := by
    rw [hcenter]
    have h1 : (3:ℝ) ≤ ((2 * j + 1 : ℕ) : ℝ) := by
      have : 3 ≤ 2 * j + 1 := by omega
      exact_mod_cast this
    nlinarith [h1]
  -- 存在大 n 使 D(n-j) > 0（由 hlim）
  have hexists : ∃ n, 2 * j + 1 ≤ n ∧ 0 < D (n - j) := by
    obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp
      (hlim.eventually (Filter.eventually_gt_atTop 0))
    refine ⟨max N0 (2 * j + 2), by omega, ?_⟩
    have h1 := hN0 (max N0 (2 * j + 2)) (le_max_left _ _)
    have hh : 0 < cl_h (max N0 (2 * j + 2)) := cl_h_pos (by omega)
    exact (mul_pos_iff_of_pos_left hh).mp h1
  obtain ⟨ht, hmin⟩ : (2 * j + 1 ≤ Nat.find hexists ∧ 0 < D (Nat.find hexists - j))
      ∧ ∀ m, 2 * j + 1 ≤ m → m < Nat.find hexists → ¬ 0 < D (m - j) :=
    ⟨Nat.find_spec hexists, fun m hm hlt hD =>
      Nat.find_min hexists hlt ⟨hm, hD⟩⟩
  set t := Nat.find hexists with ht_def
  have htq : 2 * j + 1 < t := by
    rcases eq_or_lt_of_le ht.1 with heq | hlt
    · exfalso
      have hidx : t - j = j + 1 := by omega
      rw [hidx] at ht
      linarith [ht.2, hcenter_neg]
    · exact hlt
  have hiff : ∀ n, 2 * j + 1 ≤ n → (0 < D (n - j) ↔ t ≤ n) := by
    intro n hn
    constructor
    · intro hD
      by_contra hlt
      push_neg at hlt
      exact hmin n hn hlt hD
    · intro htn
      rcases eq_or_lt_of_le htn with rfl | hlt
      · exact ht.2
      · have hF := hFmono htq (by omega : 2 * j + 1 < n) hlt
        have hFt : 0 < cl_F j D t := (hsign t htq).mp ht.2
        exact (hsign n (by omega)).mpr (by linarith)
  refine ⟨hFmono, t, hiff, ?_⟩
  intro t' ht'
  have htq' : 2 * j + 1 < t' := by
    by_contra hle
    push_neg at hle
    have h1 := (ht' (2 * j + 1) le_rfl).mpr hle
    have hidx : 2 * j + 1 - j = j + 1 := by omega
    rw [hidx] at h1
    linarith [h1, hcenter_neg]
  apply le_antisymm
  · exact (ht' t ht.1).mp ht.2
  · exact (hiff t' (le_of_lt htq')).mp ((ht' t' (le_of_lt htq')).mpr le_rfl)

end ChebyshevLebesgue
