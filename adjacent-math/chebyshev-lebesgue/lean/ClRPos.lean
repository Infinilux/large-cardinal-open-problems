import ClR

/-!
# `R'(h) > 0` 与 `R` 的严格递增（原文 §2–§3）

承 `ClR` 的定义与逐项估计：`B` 的平方和差由配对
`m + l = q`、`cot (m h) > tan (l h)` 得非负；`-B' ≤ h C`；
再按原文分 `j ≥ 2` 与 `j = 1` 两情形得到 `R'(h) > 0`。
-/

open Real Finset

namespace ChebyshevLebesgue

/-- 角度范围：`r < j`、`q h < π/2` 时 `(j+1+r) h < π/2`、`(r+1) h < π/4`。 -/
lemma cl_angle_facts {j r : ℕ} (hr : r < j) {h : ℝ} (hh : 0 < h)
    (hqh : cl_q j * h < π / 2) :
    ((j + 1 + r : ℕ) : ℝ) * h < π / 2 ∧ ((r + 1 : ℕ) : ℝ) * h ≤ π / 4
      ∧ 0 < ((j + 1 + r : ℕ) : ℝ) * h ∧ 0 < ((r + 1 : ℕ) : ℝ) * h := by
  have hr' : (r : ℝ) < j := by exact_mod_cast hr
  have hj' : (0:ℝ) ≤ j := by positivity
  rw [cl_q] at hqh
  push_cast at hqh
  push_cast
  refine ⟨?_, ?_, by positivity, by positivity⟩
  · have hlt : ((j : ℝ) + 1 + r) * h < (2 * j + 1) * h :=
      mul_lt_mul_of_pos_right (by linarith) hh
    linarith
  · have hle : ((r : ℝ) + 1) * h ≤ j * h :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hr) hh.le
    have hlt : (2 * (j : ℝ)) * h < (2 * j + 1) * h :=
      mul_lt_mul_of_pos_right (by linarith) hh
    linarith [pi_pos]

/-- `R` 在 `h > 0`、`q h < π/2` 处可导。 -/
lemma cl_R_differentiable {j : ℕ} {h : ℝ} (hj : 1 ≤ j) (hh : 0 < h)
    (hqh : cl_q j * h < π / 2) : DifferentiableAt ℝ (cl_R j) h := by
  have hcosq : cos (cl_q j * h) ≠ 0 := by
    have hq0 : (0:ℝ) < cl_q j := cl_q_pos j
    exact ne_of_gt (cos_pos_of_mem_Ioo
      ⟨by linarith [pi_pos, mul_pos hq0 hh], hqh⟩)
  refine (cl_R_hasDerivAt (ne_of_gt hh) hcosq ?_ ?_).differentiableAt
  · intro r hr
    rw [Finset.mem_range] at hr
    obtain ⟨h1, -, h3, -⟩ := cl_angle_facts hr hh hqh
    exact ne_of_gt (sin_pos_of_pos_of_lt_pi h3 (by linarith [pi_pos]))
  · intro r hr
    rw [Finset.mem_range] at hr
    obtain ⟨-, h2, -, h4⟩ := cl_angle_facts hr hh hqh
    exact ne_of_gt (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos, h4], by linarith [pi_pos]⟩)

/-- 配对估计（原文 §2）：`Σ v_l² ≤ Σ u_m²`，因 `m + l = q` 时
`cot (m h) > tan (l h)`（等价于 `cos (q h) > 0`）。 -/
lemma cl_B_sq_le {j : ℕ} {h : ℝ} (hj : 1 ≤ j) (hh : 0 < h)
    (hqh : cl_q j * h < π / 2) :
    (∑ r ∈ Finset.range j, (cl_v (r + 1) h) ^ 2)
      ≤ ∑ r ∈ Finset.range j, (cl_u (j + 1 + r) h) ^ 2 := by
  have hrefl := Finset.sum_range_reflect (fun r => (cl_u (j + 1 + r) h) ^ 2) j
  rw [← hrefl]
  apply Finset.sum_le_sum
  intro r hr
  rw [Finset.mem_range] at hr
  -- 目标项：(v (r+1))² ≤ (u (j+1+(j-1-r)))²，且 j+1+(j-1-r) = 2j-r
  have hidx : j + 1 + (j - 1 - r) = 2 * j - r := by omega
  rw [hidx]
  obtain ⟨h1, h2, h3, h4⟩ := cl_angle_facts hr hh hqh
  have hv0 : 0 ≤ cl_v (r + 1) h := by
    rw [cl_v]
    have htan : 0 < tan (((r + 1 : ℕ) : ℝ) * h) :=
      tan_pos_of_pos_of_lt_pi_div_two h4 (by linarith [pi_pos])
    exact mul_nonneg hh.le htan.le
  have hle : cl_v (r + 1) h ≤ cl_u (2 * j - r) h := by
    have hr' : (r : ℝ) < j := by exact_mod_cast hr
    have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
    have hcastA : ((2 * j - r : ℕ) : ℝ) = 2 * j - r := by
      rw [Nat.cast_sub (by omega : r ≤ 2 * j)]; push_cast; ring
    have hcastB : ((r + 1 : ℕ) : ℝ) = r + 1 := by push_cast; ring
    set A : ℝ := ((2 * j - r : ℕ) : ℝ) * h with hA
    set B : ℝ := ((r + 1 : ℕ) : ℝ) * h with hB
    have hA0 : 0 < A := by
      rw [hA, hcastA]
      exact mul_pos (by linarith) hh
    have hA1 : A < π / 2 := by
      rw [hA, hcastA]
      have hlt : (2 * (j : ℝ) - r) * h ≤ (2 * j) * h :=
        mul_le_mul_of_nonneg_right (by linarith) hh.le
      have hlt2 : (2 * (j : ℝ)) * h < cl_q j * h := by
        rw [cl_q]; push_cast
        exact mul_lt_mul_of_pos_right (by linarith) hh
      linarith
    have hB0 : 0 < B := h4
    have hB1 : B < π / 2 := by linarith [pi_pos]
    have hsinA : 0 < sin A :=
      sin_pos_of_pos_of_lt_pi hA0 (by linarith [pi_pos])
    have hcosB : 0 < cos B := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hB1⟩
    have hsum : A + B = cl_q j * h := by
      rw [hA, hB, hcastA, hcastB, cl_q]; push_cast; ring
    have hcosAB : 0 < cos (A + B) := by
      rw [hsum]
      have hq0 : (0:ℝ) < cl_q j := cl_q_pos j
      exact cos_pos_of_mem_Ioo ⟨by linarith [pi_pos, mul_pos hq0 hh], hqh⟩
    rw [Real.cos_add] at hcosAB
    have htanle : tan B ≤ cos A / sin A := by
      rw [Real.tan_eq_sin_div_cos, div_le_div_iff₀ hcosB hsinA]
      linarith [hcosAB]
    rw [cl_v, cl_u]
    show h * tan B ≤ h * cos A / sin A
    calc h * tan B ≤ h * (cos A / sin A) :=
          mul_le_mul_of_nonneg_left htanle hh.le
      _ = h * cos A / sin A := by ring
  exact pow_le_pow_left₀ hv0 hle 2

/-- `B ≥ π²/12 - h²/3`（平方和差非负）。 -/
lemma cl_B_ge {j : ℕ} {h : ℝ} (hj : 1 ≤ j) (hh : 0 < h)
    (hqh : cl_q j * h < π / 2) :
    π ^ 2 / 12 - h ^ 2 / 3 ≤ cl_B j h := by
  rw [cl_B]
  have hle := cl_B_sq_le hj hh hqh
  linarith

/-- 原文 §2：`-B' ≤ h C`，`C = 2/3 + 2j + 9h² Σ_{l=1}^j l²`。 -/
lemma cl_B'_le {j : ℕ} {h : ℝ} (hj : 1 ≤ j) (hh : 0 < h)
    (hqh : cl_q j * h < π / 2) :
    -(cl_B' j h) ≤ h * (2 / 3 + 2 * j
      + 9 * h ^ 2 * ∑ r ∈ Finset.range j, ((r : ℝ) + 1) ^ 2) := by
  have hsum_u : (∑ r ∈ Finset.range j, 2 * cl_u (j + 1 + r) h * cl_u' (j + 1 + r) h)
      ≥ ∑ r ∈ Finset.range j, (-2 * h) := by
    apply Finset.sum_le_sum
    intro r hr
    rw [Finset.mem_range] at hr
    obtain ⟨h1, -, -, -⟩ := cl_angle_facts hr hh hqh
    have hb := (cl_u_bounds (m := j + 1 + r) (by omega) hh h1).2.2.2
    linarith
  have hsum_v : (∑ r ∈ Finset.range j, 2 * cl_v (r + 1) h * cl_v' (r + 1) h)
      ≤ ∑ r ∈ Finset.range j, 9 * ((r : ℝ) + 1) ^ 2 * h ^ 3 := by
    apply Finset.sum_le_sum
    intro r hr
    rw [Finset.mem_range] at hr
    obtain ⟨-, h2, -, -⟩ := cl_angle_facts hr hh hqh
    have hb := (cl_v_bounds (l := r + 1) (by omega) hh h2).2.2.2.2
    have hcast : ((r + 1 : ℕ) : ℝ) = r + 1 := by push_cast; ring
    rwa [hcast] at hb
  rw [Finset.sum_const, Finset.card_range] at hsum_u
  simp only [nsmul_eq_mul] at hsum_u
  have hsum_v' : (∑ r ∈ Finset.range j, 9 * ((r : ℝ) + 1) ^ 2 * h ^ 3)
      = 9 * h ^ 3 * ∑ r ∈ Finset.range j, ((r : ℝ) + 1) ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    ring
  rw [cl_B']
  have hj' : (0:ℝ) ≤ j := by positivity
  nlinarith [hsum_u, hsum_v, hsum_v']


/-- 抽象数值引理：`j ≥ 2` 时 `(2/3) q² B - C > j`（原文 §3 的常数比较）。 -/
lemma cl_bracket_aux {q B C j : ℝ} (hB_lb : (π ^ 2 / 12) * (1 - 1 / q ^ 2) ≤ B)
    (hC_le : C ≤ 2 / 3 + 17 * j / 4) (hqeq : q = 2 * j + 1) (hj2' : 2 ≤ j)
    (hπ2_gt : 9 < π ^ 2) (hqne : q ≠ 0) :
    j < (2 / 3) * q ^ 2 * B - C := by
  have h1 : (2 / 3) * q ^ 2 * ((π ^ 2 / 12) * (1 - 1 / q ^ 2))
      ≤ (2 / 3) * q ^ 2 * B :=
    mul_le_mul_of_nonneg_left hB_lb (mul_nonneg (by norm_num) (sq_nonneg _))
  have heq : (2 / 3) * q ^ 2 * ((π ^ 2 / 12) * (1 - 1 / q ^ 2))
      = π ^ 2 * (q ^ 2 - 1) / 18 := by
    field_simp
    ring
  have hq2 : (1:ℝ) < q ^ 2 := by rw [hqeq]; nlinarith [hj2']
  have h2 : (q ^ 2 - 1) / 2 < π ^ 2 * (q ^ 2 - 1) / 18 := by
    have hpos1 : (0:ℝ) < q ^ 2 - 1 := by linarith only [hq2]
    have hmul := mul_lt_mul_of_pos_right hπ2_gt hpos1
    calc (q ^ 2 - 1) / 2 = 9 * (q ^ 2 - 1) / 18 := by ring
      _ < π ^ 2 * (q ^ 2 - 1) / 18 :=
          div_lt_div_of_pos_right hmul (by norm_num : (0:ℝ) < 18)
  have h3 : (q ^ 2 - 1) / 2 = 2 * j * (j + 1) := by rw [hqeq]; ring
  have hjj : (4:ℝ) * j ≤ 2 * j ^ 2 := by
    nlinarith [mul_nonneg (show (0:ℝ) ≤ j by linarith)
      (show (0:ℝ) ≤ j - 2 by linarith)]
  linarith only [h1, heq, h2, h3, hC_le, hjj, hj2']

/-- 抽象数值引理：导数下界的最后组装。 -/
lemma cl_assemble_aux {Su Sv P A B C q h j : ℝ}
    (hSu : -(2 * j ^ 2 * h) ≤ Su) (hSv : 0 ≤ Sv)
    (hAB : A * h * ((2 / 3) * q ^ 2 * B - C) ≤ P)
    (hpos : q * h * j < A * h * ((2 / 3) * q ^ 2 * B - C))
    (hqeq : q = 2 * j + 1) (hj : 0 < j) (hh : 0 < h) :
    0 < Su + Sv + P := by
  have hqhj : q * h * j = (2 * j + 1) * h * j := by rw [hqeq]
  rw [hqhj] at hpos
  linarith only [hSu, hSv, hAB, hpos, mul_pos hj hh]

/-- 原文 §3：`R'(h) > 0`。`j ≥ 2` 时 `q h < π/2` 即可；
`j = 1` 时另需 `h ≤ π/8`。 -/
lemma cl_R_deriv_pos {j : ℕ} {h : ℝ} (hj : 1 ≤ j) (hh : 0 < h)
    (hqh : cl_q j * h < π / 2) (hj1 : j = 1 → h ≤ π / 8) :
    0 < deriv (cl_R j) h := by
  have hq0 : (0:ℝ) < cl_q j := cl_q_pos j
  have hcosq : cos (cl_q j * h) ≠ 0 :=
    ne_of_gt (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos, mul_pos hq0 hh], hqh⟩)
  have hderiv := cl_R_hasDerivAt (ne_of_gt hh) hcosq
    (fun r hr => by
      rw [Finset.mem_range] at hr
      obtain ⟨h1, -, h3, -⟩ := cl_angle_facts hr hh hqh
      exact ne_of_gt (sin_pos_of_pos_of_lt_pi h3 (by linarith [pi_pos])))
    (fun r hr => by
      rw [Finset.mem_range] at hr
      obtain ⟨-, h2, -, h4⟩ := cl_angle_facts hr hh hqh
      exact ne_of_gt (cos_pos_of_mem_Ioo
        ⟨by linarith [pi_pos, h4], by linarith [pi_pos]⟩))
  rw [hderiv.deriv]
  -- 逐项界
  have hSu : -(2 * (j : ℝ) ^ 2 * h)
      ≤ ∑ r ∈ Finset.range j, cl_u' (j + 1 + r) h := by
    have hle : (∑ r ∈ Finset.range j, (-(2 * (j : ℝ) * h)))
        ≤ ∑ r ∈ Finset.range j, cl_u' (j + 1 + r) h := by
      apply Finset.sum_le_sum
      intro r hr
      rw [Finset.mem_range] at hr
      obtain ⟨h1, -, -, -⟩ := cl_angle_facts hr hh hqh
      have hb := (cl_u_bounds (m := j + 1 + r) (by omega) hh h1).2.2.1
      have hr' : (r : ℝ) < j := by exact_mod_cast hr
      have hcast : ((j + 1 + r : ℕ) : ℝ) = j + 1 + r := by push_cast; ring
      rw [hcast] at hb
      have hmul : ((j : ℝ) + 1 + r) * h ≤ (2 * j) * h :=
        mul_le_mul_of_nonneg_right
          (by have h1 : (r : ℝ) + 1 ≤ j := by
                exact_mod_cast Nat.succ_le_of_lt hr
              linarith) hh.le
      linarith [hb, hmul]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hle
    have : (j : ℝ) * (-(2 * j * h)) = -(2 * j ^ 2 * h) := by ring
    rwa [this] at hle
  have hSv : 0 ≤ ∑ r ∈ Finset.range j, cl_v' (r + 1) h := by
    apply Finset.sum_nonneg
    intro r hr
    rw [Finset.mem_range] at hr
    obtain ⟨-, h2, -, -⟩ := cl_angle_facts hr hh hqh
    exact (cl_v_bounds (l := r + 1) (by omega) hh h2).2.2.1
  obtain ⟨hA_ge, hA_pos, hA'⟩ := cl_A_bounds hh hqh
  have hB_ge := cl_B_ge hj hh hqh
  have hB' := cl_B'_le hj hh hqh
  set C : ℝ := 2 / 3 + 2 * j
    + 9 * h ^ 2 * ∑ r ∈ Finset.range j, ((r : ℝ) + 1) ^ 2 with hC
  -- (AB)' ≥ A h [(2/3) q² B - C]，前提 B > 0 在两情形分别给出
  have hAB : ∀ hBpos : 0 < cl_B j h,
      cl_A j h * h * ((2 / 3) * cl_q j ^ 2 * cl_B j h - C)
        ≤ cl_A' j h * cl_B j h + cl_A j h * cl_B' j h := by
    intro hBpos
    have h1 : cl_A j h * ((2 / 3) * cl_q j ^ 2 * h) * cl_B j h
        ≤ cl_A' j h * cl_B j h :=
      mul_le_mul_of_nonneg_right hA' hBpos.le
    have h2 : cl_A j h * (-(h * C)) ≤ cl_A j h * cl_B' j h :=
      mul_le_mul_of_nonneg_left (by linarith [hB']) hA_pos.le
    nlinarith [h1, h2]
  have hπ2_gt : (9:ℝ) < π ^ 2 := by
    have := Real.pi_gt_three
    nlinarith [pi_pos]
  have hπ2_lt : π ^ 2 < 10 := by
    have h1 := Real.pi_lt_d2
    nlinarith [pi_pos]
  rcases eq_or_lt_of_le hj with rfl | hj2
  · -- j = 1，q = 3，h ≤ π/8
    have hh8 : h ≤ π / 8 := hj1 rfl
    have hq3 : cl_q 1 = 3 := by rw [cl_q]; norm_num
    have hBpos : 0 < cl_B 1 h := by
      have h2 : h ^ 2 ≤ π ^ 2 / 64 := by
        have := pow_le_pow_left₀ hh.le hh8 2
        calc h ^ 2 ≤ (π / 8) ^ 2 := this
          _ = π ^ 2 / 64 := by ring
      nlinarith [hB_ge, h2, hπ2_gt]
    have hbracket : 0 < (2 / 3) * cl_q 1 ^ 2 * cl_B 1 h - C := by
      have h2 : h ^ 2 ≤ π ^ 2 / 64 := by
        have := pow_le_pow_left₀ hh.le hh8 2
        calc h ^ 2 ≤ (π / 8) ^ 2 := this
          _ = π ^ 2 / 64 := by ring
      have hC1 : C ≤ 8 / 3 + 9 * π ^ 2 / 64 := by
        rw [hC, cl_sum_sq]
        norm_num
        nlinarith [h2]
      have hB1 : 5 * π ^ 2 / 64 ≤ cl_B 1 h := by linarith [hB_ge, h2]
      rw [hq3]
      nlinarith [hB1, hC1, hπ2_gt]
    have hSu1 : -(2 * h) ≤ ∑ r ∈ Finset.range 1, cl_u' (1 + 1 + r) h := by
      rw [Finset.sum_range_one]
      have hb := (cl_u_bounds (m := 1 + 1 + 0) (by norm_num) hh
        (by push_cast; linarith [pi_pos, hh8])).2.2.1
      norm_num at hb ⊢
      linarith [hb]
    have hSv1 : 2 * h ≤ ∑ r ∈ Finset.range 1, cl_v' (r + 1) h := by
      rw [Finset.sum_range_one]
      exact cl_v'_one_ge hh (by linarith [pi_pos, hh8])
    have hpos : 0 < cl_A 1 h * h * ((2 / 3) * cl_q 1 ^ 2 * cl_B 1 h - C) :=
      mul_pos (mul_pos hA_pos hh) hbracket
    linarith only [hSu1, hSv1, hAB hBpos, hpos]
  · -- j ≥ 2
    have hj2' : (2:ℝ) ≤ j := by exact_mod_cast hj2
    have hqeq : cl_q j = 2 * j + 1 := by rw [cl_q]
    have hB_lb : (π ^ 2 / 12) * (1 - 1 / cl_q j ^ 2) ≤ cl_B j h := by
      have hh2 : h ^ 2 < π ^ 2 / (4 * cl_q j ^ 2) := by
        have hlt : h < π / (2 * cl_q j) := by
          rw [lt_div_iff₀ (mul_pos (by norm_num) (cl_q_pos j))]
          linarith [hqh]
        have := pow_lt_pow_left₀ hlt hh.le (by norm_num : (2:ℕ) ≠ 0)
        calc h ^ 2 < (π / (2 * cl_q j)) ^ 2 := this
          _ = π ^ 2 / (4 * cl_q j ^ 2) := by ring
      have hqne : cl_q j ≠ 0 := ne_of_gt hq0
      have heq : (π ^ 2 / 12) * (1 - 1 / cl_q j ^ 2)
          = π ^ 2 / 12 - π ^ 2 / (12 * cl_q j ^ 2) := by
        field_simp
      rw [heq]
      have : h ^ 2 / 3 ≤ π ^ 2 / (12 * cl_q j ^ 2) := by
        rw [div_le_div_iff₀ (by norm_num : (0:ℝ) < 3)
          (by positivity : (0:ℝ) < 12 * cl_q j ^ 2)]
        have hh2' : h ^ 2 * (4 * cl_q j ^ 2) < π ^ 2 :=
          (lt_div_iff₀ (by positivity : (0:ℝ) < 4 * cl_q j ^ 2)).mp hh2
        nlinarith [hh2']
      linarith [hB_ge, this]
    have hBpos : 0 < cl_B j h := by
      have h1 : (0:ℝ) < (π ^ 2 / 12) * (1 - 1 / cl_q j ^ 2) := by
        have hq2 : (1:ℝ) < cl_q j ^ 2 := by
          rw [hqeq]; nlinarith [hj2']
        have : 1 / cl_q j ^ 2 < 1 := by
          rw [div_lt_one (by positivity : (0:ℝ) < cl_q j ^ 2)]
          exact hq2
        exact mul_pos (by positivity) (by linarith)
      linarith [hB_lb, h1]
    have hC_le : C ≤ 2 / 3 + 17 * j / 4 := by
      have hsum : (∑ r ∈ Finset.range j, ((r : ℝ) + 1) ^ 2)
          = j * (j + 1) * cl_q j / 6 := by
        rw [cl_sum_sq, hqeq]
      have hkey : h ^ 2 * cl_q j * (j + 1) ≤ 3 / 2 := by
        have hqh2 : (cl_q j * h) ^ 2 < (π / 2) ^ 2 :=
          pow_lt_pow_left₀ hqh (mul_pos hq0 hh).le (by norm_num)
        have h1 : 5 * ((j : ℝ) + 1) ≤ 3 * cl_q j := by
          rw [hqeq]; linarith [hj2']
        have h2 := mul_le_mul_of_nonneg_left h1
          (show (0:ℝ) ≤ h ^ 2 * cl_q j by positivity)
        have hqh2' : cl_q j ^ 2 * h ^ 2 < 5 / 2 := by
          nlinarith [hqh2, hπ2_lt]
        nlinarith [h2, hqh2']
      have hmul := mul_le_mul_of_nonneg_left hkey
        (show (0:ℝ) ≤ j by linarith)
      have hrewrite : 9 * h ^ 2 * (j * (j + 1) * cl_q j / 6)
          = (3 / 2) * (j * (h ^ 2 * cl_q j * (j + 1))) := by ring
      rw [hC, hsum, hrewrite]
      linarith [hmul]
    clear_value C
    have hbracket : (j : ℝ) < (2 / 3) * cl_q j ^ 2 * cl_B j h - C :=
      cl_bracket_aux hB_lb hC_le hqeq hj2' hπ2_gt (ne_of_gt hq0)
    have hpos : cl_q j * h * j
        < cl_A j h * h * ((2 / 3) * cl_q j ^ 2 * cl_B j h - C) := by
      have h1 : cl_q j * h * j < cl_q j * h
          * ((2 / 3) * cl_q j ^ 2 * cl_B j h - C) :=
        mul_lt_mul_of_pos_left hbracket (mul_pos hq0 hh)
      have h2 : cl_q j * h * ((2 / 3) * cl_q j ^ 2 * cl_B j h - C)
          ≤ cl_A j h * h * ((2 / 3) * cl_q j ^ 2 * cl_B j h - C) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hA_ge hh.le) (by linarith [hbracket, hj2'])
      linarith only [h1, h2]
    exact cl_assemble_aux hSu hSv (hAB hBpos) hpos hqeq
      (by exact_mod_cast (by omega : 0 < j)) hh

/-- `j ≥ 2` 时 `R` 在 `(0, π/(2q))` 严格递增。 -/
lemma cl_R_strictMonoOn_Ioo {j : ℕ} (hj : 2 ≤ j) :
    StrictMonoOn (cl_R j) (Set.Ioo 0 (π / (2 * cl_q j))) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo 0 (π / (2 * cl_q j)))
  · intro x hx
    obtain ⟨hx0, hx1⟩ := hx
    have hqx : cl_q j * x < π / 2 := by
      rw [lt_div_iff₀ (mul_pos (by norm_num) (cl_q_pos j))] at hx1
      linarith
    exact (cl_R_differentiable (by omega) hx0 hqx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioo] at hx
    obtain ⟨hx0, hx1⟩ := hx
    have hqx : cl_q j * x < π / 2 := by
      rw [lt_div_iff₀ (mul_pos (by norm_num) (cl_q_pos j))] at hx1
      linarith
    exact cl_R_deriv_pos (by omega) hx0 hqx
      (fun h => False.elim (by omega))

/-- `j = 1` 时 `R` 在 `(0, π/8]` 严格递增。 -/
lemma cl_R_strictMonoOn_Ioc_one :
    StrictMonoOn (cl_R 1) (Set.Ioc 0 (π / 8)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioc 0 (π / 8))
  · intro x hx
    obtain ⟨hx0, hx1⟩ := hx
    have hqx : cl_q 1 * x < π / 2 := by
      have hq3 : cl_q 1 = 3 := by rw [cl_q]; norm_num
      rw [hq3]; linarith [pi_pos]
    exact (cl_R_differentiable le_rfl hx0 hqx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioc] at hx
    obtain ⟨hx0, hx1⟩ := hx
    have hqx : cl_q 1 * x < π / 2 := by
      have hq3 : cl_q 1 = 3 := by rw [cl_q]; norm_num
      rw [hq3]; linarith [pi_pos]
    exact cl_R_deriv_pos le_rfl hx0 hqx (fun _ => hx1.le)

end ChebyshevLebesgue
