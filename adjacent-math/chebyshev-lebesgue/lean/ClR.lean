import ClEstimates
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# `R(h)` 的严格递增（原文 §1–§3）

固定 `j ≥ 1`，`q = 2j+1`。按原文定义
`u_m = h cot (m h)`、`v_l = h tan (l h)`、`A = tan (q h) / h`、
`B = π²/12 - h²/3 + Σ_{m=j+1}^{2j} u_m² - Σ_{l=1}^j v_l²`、
`R(h) = Σ u_m + Σ v_l + A B`，证明 `R'(h) > 0`
（`j ≥ 2` 时 `h ∈ (0, π/(2q))`；`j = 1` 时 `h ≤ π/8`），
从而 `R` 在相应区间严格递增。估计常数与原文 §2–§3 一致；
`Σ u'_m` 的下界用粗界 `-2j²h` 代替原文的精确和，仍足够。
-/

open Real Finset

namespace ChebyshevLebesgue

/-- `q = 2j+1`（实数）。 -/
noncomputable def cl_q (j : ℕ) : ℝ := 2 * j + 1

/-- `u_m(h) = h cot (m h)`。 -/
noncomputable def cl_u (m : ℕ) (h : ℝ) : ℝ := h * cos (m * h) / sin (m * h)

/-- `u_m'(h) = (sin (m h) cos (m h) - m h) / sin² (m h)`。 -/
noncomputable def cl_u' (m : ℕ) (h : ℝ) : ℝ :=
  (sin (m * h) * cos (m * h) - m * h) / sin (m * h) ^ 2

/-- `v_l(h) = h tan (l h)`。 -/
noncomputable def cl_v (l : ℕ) (h : ℝ) : ℝ := h * tan (l * h)

/-- `v_l'(h) = tan (l h) + l h / cos² (l h)`。 -/
noncomputable def cl_v' (l : ℕ) (h : ℝ) : ℝ := tan (l * h) + l * h / cos (l * h) ^ 2

/-- `A(h) = tan (q h) / h`。 -/
noncomputable def cl_A (j : ℕ) (h : ℝ) : ℝ := tan (cl_q j * h) / h

/-- `A'(h) = (q h / cos² (q h) - tan (q h)) / h²`。 -/
noncomputable def cl_A' (j : ℕ) (h : ℝ) : ℝ :=
  (cl_q j * h / cos (cl_q j * h) ^ 2 - tan (cl_q j * h)) / h ^ 2

/-- `B(h) = π²/12 - h²/3 + Σ_{m=j+1}^{2j} u_m² - Σ_{l=1}^j v_l²`。 -/
noncomputable def cl_B (j : ℕ) (h : ℝ) : ℝ :=
  π ^ 2 / 12 - h ^ 2 / 3
    + ∑ r ∈ Finset.range j, (cl_u (j + 1 + r) h) ^ 2
    - ∑ r ∈ Finset.range j, (cl_v (r + 1) h) ^ 2

/-- `B'(h) = -2h/3 + Σ 2 u_m u_m' - Σ 2 v_l v_l'`。 -/
noncomputable def cl_B' (j : ℕ) (h : ℝ) : ℝ :=
  -2 * h / 3
    + ∑ r ∈ Finset.range j, 2 * cl_u (j + 1 + r) h * cl_u' (j + 1 + r) h
    - ∑ r ∈ Finset.range j, 2 * cl_v (r + 1) h * cl_v' (r + 1) h

/-- `R(h) = Σ_{m=j+1}^{2j} u_m + Σ_{l=1}^j v_l + A(h) B(h)`。 -/
noncomputable def cl_R (j : ℕ) (h : ℝ) : ℝ :=
  (∑ r ∈ Finset.range j, cl_u (j + 1 + r) h)
    + (∑ r ∈ Finset.range j, cl_v (r + 1) h)
    + cl_A j h * cl_B j h

lemma cl_q_pos (j : ℕ) : 0 < cl_q j := by
  rw [cl_q]; positivity

/-- `tan` 的导数（Mathlib 无现成 `HasDerivAt` 版，由商法则得）。 -/
lemma cl_hasDerivAt_tan {x : ℝ} (hx : cos x ≠ 0) :
    HasDerivAt tan (1 / cos x ^ 2) x := by
  have h := (Real.hasDerivAt_sin x).div (Real.hasDerivAt_cos x) hx
  have heq : tan = sin / cos := funext fun t => Real.tan_eq_sin_div_cos t
  rw [heq]
  convert h using 1
  field_simp
  have hsc := Real.sin_sq_add_cos_sq x
  linarith

lemma cl_u_hasDerivAt {m : ℕ} {h : ℝ} (hm : sin (m * h) ≠ 0) :
    HasDerivAt (cl_u m) (cl_u' m h) h := by
  have hnum : HasDerivAt (fun t => t * cos (m * t))
      (cos (m * h) - h * (m * sin (m * h))) h := by
    have hc : HasDerivAt (fun t => cos (m * t)) (-(m * sin (m * h))) h := by
      have h1 := (Real.hasDerivAt_cos ((m : ℝ) * h)).comp h
        ((hasDerivAt_id' h).const_mul (m : ℝ))
      refine h1.congr_deriv ?_
      ring
    have h2 := (hasDerivAt_id' h).mul hc
    convert h2 using 1 <;> ring
  have hden : HasDerivAt (fun t => sin (m * t)) (m * cos (m * h)) h := by
    have h1 := (Real.hasDerivAt_sin ((m : ℝ) * h)).comp h
      ((hasDerivAt_id' h).const_mul (m : ℝ))
    refine h1.congr_deriv ?_
    ring
  have h3 := hnum.div hden hm
  have hsc := Real.sin_sq_add_cos_sq ((m : ℝ) * h)
  refine h3.congr_deriv ?_
  rw [cl_u']
  field_simp
  linear_combination (-((m : ℝ) * h)) * hsc

lemma cl_v_hasDerivAt {l : ℕ} {h : ℝ} (hl : cos (l * h) ≠ 0) :
    HasDerivAt (cl_v l) (cl_v' l h) h := by
  have ht : HasDerivAt (fun t => tan (l * t)) (l / cos (l * h) ^ 2) h := by
    have h1 := (cl_hasDerivAt_tan hl).comp h ((hasDerivAt_id' h).const_mul (l : ℝ))
    refine h1.congr_deriv ?_
    ring
  have h2 := (hasDerivAt_id' h).mul ht
  refine h2.congr_deriv ?_
  rw [cl_v']; ring

lemma cl_A_hasDerivAt {j : ℕ} {h : ℝ} (hh : h ≠ 0)
    (hq : cos (cl_q j * h) ≠ 0) :
    HasDerivAt (cl_A j) (cl_A' j h) h := by
  have ht : HasDerivAt (fun t => tan (cl_q j * t))
      (cl_q j / cos (cl_q j * h) ^ 2) h := by
    have h1 := (cl_hasDerivAt_tan hq).comp h
      ((hasDerivAt_id' h).const_mul (cl_q j))
    refine h1.congr_deriv ?_
    ring
  have h2 := ht.div (hasDerivAt_id' h) hh
  refine h2.congr_deriv ?_
  rw [cl_A']; field_simp

lemma cl_B_hasDerivAt {j : ℕ} {h : ℝ}
    (hu : ∀ r ∈ Finset.range j, sin ((j + 1 + r : ℕ) * h) ≠ 0)
    (hv : ∀ r ∈ Finset.range j, cos ((r + 1 : ℕ) * h) ≠ 0) :
    HasDerivAt (cl_B j) (cl_B' j h) h := by
  have hsum_u : HasDerivAt (fun t => ∑ r ∈ Finset.range j, (cl_u (j + 1 + r) t) ^ 2)
      (∑ r ∈ Finset.range j, 2 * cl_u (j + 1 + r) h * cl_u' (j + 1 + r) h) h := by
    apply HasDerivAt.fun_sum
    intro r hr
    have h1 := (cl_u_hasDerivAt (hu r hr)).pow 2
    refine h1.congr_deriv ?_; ring
  have hsum_v : HasDerivAt (fun t => ∑ r ∈ Finset.range j, (cl_v (r + 1) t) ^ 2)
      (∑ r ∈ Finset.range j, 2 * cl_v (r + 1) h * cl_v' (r + 1) h) h := by
    apply HasDerivAt.fun_sum
    intro r hr
    have h1 := (cl_v_hasDerivAt (hv r hr)).pow 2
    refine h1.congr_deriv ?_; ring
  have hpoly : HasDerivAt (fun t : ℝ => π ^ 2 / 12 - t ^ 2 / 3) (-2 * h / 3) h := by
    have h1 := ((hasDerivAt_id' h).pow 2).div_const 3
    have h2 := (hasDerivAt_const h (π ^ 2 / 12)).sub h1
    convert h2 using 1 <;> ring
  have h3 := (hpoly.add hsum_u).sub hsum_v
  refine h3.congr_deriv ?_
  rw [cl_B']

lemma cl_R_hasDerivAt {j : ℕ} {h : ℝ} (hh : h ≠ 0)
    (hq : cos (cl_q j * h) ≠ 0)
    (hu : ∀ r ∈ Finset.range j, sin ((j + 1 + r : ℕ) * h) ≠ 0)
    (hv : ∀ r ∈ Finset.range j, cos ((r + 1 : ℕ) * h) ≠ 0) :
    HasDerivAt (cl_R j)
      ((∑ r ∈ Finset.range j, cl_u' (j + 1 + r) h)
        + (∑ r ∈ Finset.range j, cl_v' (r + 1) h)
        + (cl_A' j h * cl_B j h + cl_A j h * cl_B' j h)) h := by
  have hsum_u : HasDerivAt (fun t => ∑ r ∈ Finset.range j, cl_u (j + 1 + r) t)
      (∑ r ∈ Finset.range j, cl_u' (j + 1 + r) h) h :=
    HasDerivAt.fun_sum fun r hr => cl_u_hasDerivAt (hu r hr)
  have hsum_v : HasDerivAt (fun t => ∑ r ∈ Finset.range j, cl_v (r + 1) t)
      (∑ r ∈ Finset.range j, cl_v' (r + 1) h) h :=
    HasDerivAt.fun_sum fun r hr => cl_v_hasDerivAt (hv r hr)
  have hmul := (cl_A_hasDerivAt hh hq).mul (cl_B_hasDerivAt hu hv)
  exact (hsum_u.add hsum_v).add hmul

/-- 原文 §2：`0 ≤ u_m ≤ 1/m`、`u_m' ≥ -m h`、`u_m u_m' ≥ -h`
（`m h ∈ (0, π/2)`，都由 `tan t ≥ t` 推出）。 -/
lemma cl_u_bounds {m : ℕ} {h : ℝ} (hm : 1 ≤ m) (hh : 0 < h)
    (h1 : (m : ℝ) * h < π / 2) :
    0 ≤ cl_u m h ∧ cl_u m h ≤ 1 / m ∧ -((m : ℝ) * h) ≤ cl_u' m h
      ∧ -h ≤ cl_u m h * cl_u' m h := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have ht0 : (0:ℝ) < m * h := by positivity
  have hsin : 0 < sin (m * h) :=
    sin_pos_of_pos_of_lt_pi ht0 (by linarith [pi_pos])
  have hcos : 0 < cos (m * h) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], h1⟩
  have htan : (m : ℝ) * h ≤ tan (m * h) := Real.le_tan (le_of_lt ht0) h1
  rw [Real.tan_eq_sin_div_cos, le_div_iff₀ hcos] at htan
  -- htan : m * h * cos (m*h) ≤ sin (m*h)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [cl_u]; positivity
  · rw [cl_u, div_le_div_iff₀ hsin hm']
    nlinarith [htan]
  · rw [cl_u', le_div_iff₀ (by positivity : (0:ℝ) < sin (m * h) ^ 2)]
    have hsc := Real.sin_sq_add_cos_sq ((m : ℝ) * h)
    nlinarith [htan, hcos.le, mul_le_mul_of_nonneg_right htan hcos.le, hsc]
  · have hu0 : 0 ≤ cl_u m h := by rw [cl_u]; positivity
    have hu1 : cl_u m h ≤ 1 / m := by
      rw [cl_u, div_le_div_iff₀ hsin hm']; nlinarith [htan]
    have hu' : -((m : ℝ) * h) ≤ cl_u' m h := by
      rw [cl_u', le_div_iff₀ (by positivity : (0:ℝ) < sin (m * h) ^ 2)]
      have hsc := Real.sin_sq_add_cos_sq ((m : ℝ) * h)
      nlinarith [htan, hcos.le, mul_le_mul_of_nonneg_right htan hcos.le, hsc]
    have h2 : cl_u m h * (-((m : ℝ) * h)) ≤ cl_u m h * cl_u' m h :=
      mul_le_mul_of_nonneg_left hu' hu0
    have h3 : cl_u m h * ((m : ℝ) * h) ≤ h := by
      have := mul_le_mul_of_nonneg_right hu1 (le_of_lt (by positivity : (0:ℝ) < m * h))
      rwa [one_div, inv_mul_cancel_left₀ (ne_of_gt hm')] at this
    linarith

/-- 原文 §2：`l h ≤ π/4` 时 `v_l`、`v_l'` 的界与 `2 v_l v_l' ≤ 9 l² h³`。 -/
lemma cl_v_bounds {l : ℕ} {h : ℝ} (hl : 1 ≤ l) (hh : 0 < h)
    (h1 : (l : ℝ) * h ≤ π / 4) :
    0 ≤ cl_v l h ∧ cl_v l h ≤ (4 / π) * l * h ^ 2 ∧ 0 ≤ cl_v' l h
      ∧ cl_v' l h ≤ (4 / π + 2) * l * h
      ∧ 2 * cl_v l h * cl_v' l h ≤ 9 * (l : ℝ) ^ 2 * h ^ 3 := by
  have hl' : (0:ℝ) < l := by exact_mod_cast hl
  have hx0 : (0:ℝ) < l * h := by positivity
  have hx1 : (l : ℝ) * h < π / 2 := by linarith [pi_pos]
  have htan0 : 0 < tan (l * h) := tan_pos_of_pos_of_lt_pi_div_two hx0 hx1
  have htan : tan (l * h) ≤ (4 / π) * (l * h) := cl_tan_le hx0 h1
  have hcos : 0 < cos (l * h) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hx1⟩
  have hcos2 : (1:ℝ) / 2 ≤ cos (l * h) ^ 2 := by
    have hle : cos (π / 4) ≤ cos (l * h) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (le_of_lt hx0) (by linarith [pi_pos]) h1
    rw [Real.cos_pi_div_four] at hle
    have h2 := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ √2 / 2) hle 2
    rw [div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)] at h2
    norm_num at h2
    linarith
  have hsec : (l : ℝ) * h / cos (l * h) ^ 2 ≤ 2 * (l * h) := by
    rw [div_le_iff₀ (by positivity : (0:ℝ) < cos (l * h) ^ 2)]
    nlinarith [hcos2, hx0]
  have hv : cl_v l h ≤ (4 / π) * l * h ^ 2 := by
    rw [cl_v]
    have := mul_le_mul_of_nonneg_left htan hh.le
    calc h * tan (l * h) ≤ h * ((4 / π) * (l * h)) := this
      _ = (4 / π) * l * h ^ 2 := by ring
  have hv' : cl_v' l h ≤ (4 / π + 2) * l * h := by
    rw [cl_v']
    calc tan (l * h) + l * h / cos (l * h) ^ 2
        ≤ (4 / π) * (l * h) + 2 * (l * h) := add_le_add htan hsec
      _ = (4 / π + 2) * l * h := by ring
  refine ⟨by rw [cl_v]; positivity, hv, ?_, hv', ?_⟩
  · rw [cl_v']; positivity
  · have hv0 : 0 ≤ cl_v l h := by rw [cl_v]; positivity
    have hv'0 : 0 ≤ cl_v' l h := by rw [cl_v']; positivity
    have hc : (4:ℝ) / π < 4 / 3 := by
      rw [div_lt_iff₀ pi_pos]
      have := Real.pi_gt_three
      linarith
    have hc0 : (0:ℝ) < 4 / π := by positivity
    have hprod : cl_v l h * cl_v' l h
        ≤ ((4 / π) * l * h ^ 2) * ((4 / π + 2) * l * h) :=
      mul_le_mul hv hv' hv'0 (by positivity)
    have hcoeff : 2 * ((4 / π) * (4 / π + 2)) ≤ 9 := by nlinarith [hc, hc0]
    have hnonneg : (0:ℝ) ≤ (l : ℝ) ^ 2 * h ^ 3 := by positivity
    nlinarith [hprod, mul_le_mul_of_nonneg_right hcoeff hnonneg]

/-- `v_1' ≥ 2h`（原文 §3，`j = 1` 情形）。 -/
lemma cl_v'_one_ge {h : ℝ} (hh : 0 < h) (h1 : h < π / 2) :
    2 * h ≤ cl_v' 1 h := by
  have htan : h ≤ tan h := Real.le_tan hh.le h1
  have hcos : 0 < cos h := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], h1⟩
  have hcos2 : cos h ^ 2 ≤ 1 := by
    have hsc := Real.sin_sq_add_cos_sq h
    nlinarith [sq_nonneg (sin h)]
  rw [cl_v']
  simp only [Nat.cast_one, one_mul]
  have hsec : h ≤ h / cos h ^ 2 := by
    rw [le_div_iff₀ (by positivity : (0:ℝ) < cos h ^ 2)]
    nlinarith [hcos2, hh]
  linarith

/-- 原文 §2：`A ≥ q` 且 `A' ≥ A · (2/3) q² h`（由 `y/sin y ≥ 1 + y²/6`）。 -/
lemma cl_A_bounds {j : ℕ} {h : ℝ} (hh : 0 < h)
    (hq : cl_q j * h < π / 2) :
    cl_q j ≤ cl_A j h ∧ 0 < cl_A j h
      ∧ cl_A j h * ((2 / 3) * cl_q j ^ 2 * h) ≤ cl_A' j h := by
  have hq0 : (0:ℝ) < cl_q j := cl_q_pos j
  have hx0 : (0:ℝ) < cl_q j * h := by positivity
  have hsin : 0 < sin (cl_q j * h) :=
    sin_pos_of_pos_of_lt_pi hx0 (by linarith [pi_pos])
  have hcos : 0 < cos (cl_q j * h) :=
    cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hq⟩
  have htan : cl_q j * h ≤ tan (cl_q j * h) := Real.le_tan hx0.le hq
  have hA : cl_q j ≤ cl_A j h := by
    rw [cl_A, le_div_iff₀ hh]
    exact htan
  refine ⟨hA, lt_of_lt_of_le hq0 hA, ?_⟩
  -- 关键不等式：(1 + (2/3) q² h²) * sin(qh) * cos(qh) ≤ q h
  have hkey : (1 + (2 / 3) * cl_q j ^ 2 * h ^ 2)
      * (sin (cl_q j * h) * cos (cl_q j * h)) ≤ cl_q j * h := by
    have hy := cl_sin_bound (y := 2 * (cl_q j * h)) (by positivity)
      (by linarith [pi_pos])
    rw [Real.sin_two_mul] at hy
    rw [le_div_iff₀ (by positivity : (0:ℝ) < 2 * sin (cl_q j * h) * cos (cl_q j * h))] at hy
    nlinarith [hy]
  rw [cl_A, cl_A', Real.tan_eq_sin_div_cos]
  rw [le_div_iff₀ (by positivity : (0:ℝ) < h ^ 2)]
  have hL : (sin (cl_q j * h) / cos (cl_q j * h) / h)
        * ((2 / 3) * cl_q j ^ 2 * h) * h ^ 2
      = (sin (cl_q j * h) * ((2 / 3) * cl_q j ^ 2 * h ^ 2)) / cos (cl_q j * h) := by
    field_simp
  have hR : cl_q j * h / cos (cl_q j * h) ^ 2 - sin (cl_q j * h) / cos (cl_q j * h)
      = (cl_q j * h - sin (cl_q j * h) * cos (cl_q j * h)) / cos (cl_q j * h) ^ 2 := by
    field_simp
  rw [hL, hR, div_le_div_iff₀ hcos (by positivity : (0:ℝ) < cos (cl_q j * h) ^ 2)]
  have hmul := mul_le_mul_of_nonneg_left hkey hcos.le
  nlinarith [hmul, hsin, hcos]

end ChebyshevLebesgue
