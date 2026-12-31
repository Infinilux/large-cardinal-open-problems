import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Topology.Order.IntermediateValue

/-!
# 对称正定加反对称的行列式下界

形式化范围：`adjacent-math/eulerian-arborescences` 原文 §2 不等式 (2) 的线代核心
——实对称正定 `S`、实反对称 `A` 蕴含 `det (S + A) ≥ det S`。
未做部分：有向/无向矩阵树定理、Eulerian 定向的 Laplacian 分解、不等式 (2)(3)
本身及 §1 构造与 §2 的 Fourier 计算。

证明按原文路线：以 `R = S^{1/2}` 归一化，`B = R⁻¹AR⁻¹` 仍反对称，
`det (S + A) = det S · det (1 + B)`。原文说 `B` 的虚特征值共轭配对、
每对贡献 `1 + λ² ≥ 1`；其实形式即
`det (1 + B) = det (1 - B)`（转置）且
`det (1 + B)² = det (1 + BᵀB)`，而 `BᵀB` 半正定、特征值非负，
故 `det (1 + BᵀB) = ∏ (1 + λᵢ) ≥ 1`。符号由 `t ↦ det (1 + tB)`
连续、平方恒 `≥ 1`、在 `t = 0` 处取 `1` 定为正。
-/

open Matrix Finset
open scoped MatrixOrder

namespace EA

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- 半正定矩阵 `C` 使 `det (1 + C) = ∏ (1 + λᵢ) ≥ 1`，`λᵢ` 为特征值。 -/
lemma ea_det_one_add_psd {C : Matrix n n ℝ} (hC : C.PosSemidef) :
    1 ≤ (1 + C).det := by
  -- 特征多项式在 `-1` 处求值：两边同为 `(-1)^card · ∏ (1 + λᵢ)` 与
  -- `(-1)^card · det (1 + C)`。
  have h := congrArg (Polynomial.eval (-1 : ℝ)) hC.isHermitian.charpoly_eq
  simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at h
  rw [eval_charpoly] at h
  have hdet : (1 + C).det = ∏ i, (1 + hC.isHermitian.eigenvalues i) := by
    have e : (scalar n (-1 : ℝ) - C) = -(1 + C) := by
      ext i j
      by_cases hij : i = j <;> simp [hij, scalar_apply] <;> ring
    rw [e, det_neg] at h
    have hprod : (∏ i, (-1 - (hC.isHermitian.eigenvalues i : ℝ)))
        = (-1) ^ Fintype.card n * ∏ i, (1 + hC.isHermitian.eigenvalues i) := by
      rw [Finset.prod_congr rfl (g := fun i => (-1) * (1 + hC.isHermitian.eigenvalues i))
        (fun i _ => by ring), Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ]
    simp only [RCLike.ofReal_real_eq_id, id_eq] at h
    rw [hprod] at h
    exact mul_left_cancel₀ (pow_ne_zero _ (by norm_num : (-1 : ℝ) ≠ 0)) h
  rw [hdet]
  -- 每因子 `≥ 1`，乘积 `≥ 1`（对指标集归纳）。
  have key : ∀ s : Finset n, 1 ≤ ∏ i ∈ s, (1 + hC.isHermitian.eigenvalues i) := by
    intro s
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      nlinarith [ih, hC.eigenvalues_nonneg a,
        mul_nonneg (hC.eigenvalues_nonneg a) (sub_nonneg.mpr ih)]
  exact key Finset.univ

/-- 反对称 `B` 使 `det (1 + B) ≥ 1`：虚特征值共轭配对的实形式。 -/
lemma ea_det_one_add_skew {B : Matrix n n ℝ} (hB : Bᵀ = -B) :
    1 ≤ (1 + B).det := by
  -- 每条 `t` 上 `det (1 + tB)² = det (1 + (tB)ᵀ(tB)) ≥ 1`。
  have hsq : ∀ t : ℝ, 1 ≤ ((1 + t • B).det) ^ 2 := by
    intro t
    have htr : (1 + t • B).det = (1 - t • B).det := by
      conv_lhs => rw [← det_transpose]
      simp [transpose_add, transpose_smul, hB, sub_eq_add_neg]
    have hprod : (1 + t • B) * (1 - t • B) = 1 + (t • B)ᵀ * (t • B) := by
      have hX : (t • B)ᵀ = -(t • B) := by simp [transpose_smul, hB]
      rw [hX]
      generalize t • B = X
      noncomm_ring
    calc (1 : ℝ) ≤ (1 + (t • B)ᵀ * (t • B)).det := by
          apply ea_det_one_add_psd
          have hpsd := posSemidef_conjTranspose_mul_self (t • B)
          rwa [conjTranspose_eq_transpose_of_trivial] at hpsd
      _ = ((1 + t • B).det) ^ 2 := by
          rw [← hprod, det_mul, ← htr, sq]
  -- `t ↦ det (1 + tB)` 连续、平方恒 `≥ 1`、在 `0` 处为 `1`，故在 `1` 处 `≥ 1`。
  have hcont : Continuous fun t : ℝ => (1 + t • B).det := by
    simp only [det_apply]
    fun_prop
  by_contra hlt
  push Not at hlt
  have h1 : (1 + (1 : ℝ) • B).det < 1 := by simpa using hlt
  rcases lt_or_ge ((1 + (1 : ℝ) • B).det) 0 with hneg | hnonneg
  · -- 由介值定理在 `(0, 1)` 内有零点，与平方 `≥ 1` 矛盾。
    have h0 : (1 + (0 : ℝ) • B).det = 1 := by simp
    obtain ⟨t, -, ht⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1)
      hcont.continuousOn (by rw [h0]; exact ⟨by linarith, by linarith⟩ :
        (0 : ℝ) ∈ Set.Icc ((1 + (1 : ℝ) • B).det) ((1 + (0 : ℝ) • B).det))
    have h2 := hsq t
    have ht' : (1 + t • B).det = 0 := ht
    rw [ht'] at h2
    norm_num at h2
  · have h2 := hsq 1
    simp only [one_smul] at h2 hnonneg
    nlinarith [mul_pos (sub_pos.mpr hlt) (show (0 : ℝ) < 1 + (1 + B).det by linarith)]

/-- 主定理：实对称正定 `S`、实反对称 `A` 蕴含 `det (S + A) ≥ det S`。 -/
theorem ea_det_add_skew_ge {S A : Matrix n n ℝ} (hS : S.PosDef) (hA : Aᵀ = -A) :
    S.det ≤ (S + A).det := by
  -- 原文归一化：`R = S^{1/2}` 对称正定，`B = R⁻¹AR⁻¹` 反对称，
  -- `S + A = R (1 + B) R`。
  set R := CFC.sqrt S with hR
  have hRpsd : R.PosSemidef := (CFC.sqrt_nonneg S).posSemidef
  have hRsymm : Rᵀ = R := by
    have h := hRpsd.isHermitian
    rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at h
  have hRR : R * R = S := by
    rw [hR, ← sq, CFC.sq_sqrt S hS.posSemidef.nonneg]
  have hRdet : 0 < R.det := by
    have h := hS.det_pos
    rw [← hRR, det_mul] at h
    exact lt_of_le_of_ne hRpsd.det_nonneg (by
      rintro h0
      rw [← h0, mul_zero] at h
      exact lt_irrefl 0 h)
  have hRinv : IsUnit R.det := isUnit_iff_ne_zero.mpr hRdet.ne'
  set B := R⁻¹ * A * R⁻¹ with hBdef
  have hB : Bᵀ = -B := by
    simp only [hBdef, transpose_mul, transpose_nonsing_inv, hRsymm, hA]
    noncomm_ring
  have hfact : S + A = R * (1 + B) * R := by
    have hRi : R * R⁻¹ = 1 := mul_nonsing_inv R hRinv
    have hiR : R⁻¹ * R = 1 := nonsing_inv_mul R hRinv
    have hmid : R * (R⁻¹ * A * R⁻¹) * R = A := by
      rw [show R * (R⁻¹ * A * R⁻¹) * R = (R * R⁻¹) * A * (R⁻¹ * R) by noncomm_ring,
        hRi, hiR, one_mul, mul_one]
    calc S + A = R * R + R * (R⁻¹ * A * R⁻¹) * R := by rw [hRR, hmid]
      _ = R * (1 + B) * R := by rw [hBdef]; noncomm_ring
  have hdetS : S.det = R.det ^ 2 := by rw [← hRR, det_mul, sq]
  rw [hfact, det_mul, det_mul, hdetS]
  have h1 := ea_det_one_add_skew hB
  nlinarith [sq_pos_of_pos hRdet, h1]

end EA
