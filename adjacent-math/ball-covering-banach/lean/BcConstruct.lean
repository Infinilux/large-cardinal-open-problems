/-
原文 §2–§4 构造（adjacent-math/ball-covering-banach 整题形式化之二）：
任意 `n` 维实赋范空间 `Y` 等距嵌入某 `n+1` 维空间 `X` 为范一互补
超平面且 `b(X) = n + 2`。`n ≥ 2` 按原文范数
`‖(y,t)‖ = max(‖y‖, max_j |t + q_j(y)|)`；`n = 1` 用欧氏平面
（原文 §2），`n = 0` 平凡。无 sorry、无自定义公理。
-/
import MathlibEnv.BcBasic
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace Bc

open Metric

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [FiniteDimensional ℝ Y]

/-- 一维空间的球覆盖数是 `2`。 -/
lemma bc_b_eq_two_of_finrank_one (h : Module.finrank ℝ Y = 1) : bc_b Y = 2 := by
  classical
  -- 单位向量 `s`，球面为 `{s, -s}`。
  obtain ⟨x, hx⟩ : ∃ x : Y, x ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have : Subsingleton Y := ⟨fun a b => by rw [hcon a, hcon b]⟩
    rw [Module.finrank_zero_of_subsingleton] at h
    omega
  set s : Y := ‖x‖⁻¹ • x with hs
  have hs1 : ‖s‖ = 1 := by
    rw [hs, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  have hsne : s ≠ 0 := norm_ne_zero_iff.mp (by rw [hs1]; norm_num)
  have hrep : ∀ y : Y, ∃ a : ℝ, y = a • s := by
    intro y
    have h1 := (finrank_eq_one_iff_of_ne_zero' (K := ℝ) s hsne).mp h y
    obtain ⟨a, ha⟩ := h1
    exact ⟨a, ha.symm⟩
  have hcover : bc_cover_strict Y 2 := by
    refine ⟨Fin 2, inferInstance, fun j => if j = 0 then (2 : ℝ) • s else -((2 : ℝ) • s),
      fun _ => 3 / 2, by simp, fun j => ?_, fun y hy => ?_⟩
    · show (3 / 2 : ℝ) < ‖if j = 0 then (2 : ℝ) • s else -((2 : ℝ) • s)‖
      by_cases hj : j = 0
      · rw [if_pos hj, norm_smul, hs1, mul_one]
        norm_num [Real.norm_of_nonneg]
      · rw [if_neg hj, norm_neg, norm_smul, hs1, mul_one]
        norm_num [Real.norm_of_nonneg]
    · obtain ⟨a, rfl⟩ := hrep y
      rw [norm_smul, hs1, mul_one, Real.norm_eq_abs] at hy
      rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hy with rfl | rfl
      · refine ⟨0, ?_⟩
        rw [Metric.mem_ball, dist_eq_norm]
        show ‖(1 : ℝ) • s - (if (0 : Fin 2) = 0 then (2 : ℝ) • s else -((2 : ℝ) • s))‖ < 3 / 2
        rw [if_pos rfl]
        have h1 : (1 : ℝ) • s - (2 : ℝ) • s = -s := by module
        rw [h1, norm_neg, hs1]; norm_num
      · refine ⟨1, ?_⟩
        rw [Metric.mem_ball, dist_eq_norm]
        show ‖(-1 : ℝ) • s - (if (1 : Fin 2) = 0 then (2 : ℝ) • s else -((2 : ℝ) • s))‖ < 3 / 2
        rw [if_neg (by decide : (1 : Fin 2) ≠ 0)]
        have h1 : (-1 : ℝ) • s - -((2 : ℝ) • s) = s := by module
        rw [h1, hs1]; norm_num
  apply le_antisymm (bc_b_le_of_cover (bc_cover_of_strict hcover))
  have := bc_succ_le_b (X := Y) (by rw [h])
  rw [h] at this
  exact this

/-- 欧氏平面的球覆盖数是 `3`（原文 §2 的 `n = 1` 情形）。 -/
lemma bc_b_euclidean_plane : bc_b (EuclideanSpace ℝ (Fin 2)) = 3 := by
  classical
  -- 三个 120° 方向的中心 `2u_k`，半径 `19/10`。
  set u : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun k =>
    (WithLp.equiv 2 (Fin 2 → ℝ)).symm
      (![![1, 0], ![-(1/2), Real.sqrt 3 / 2],
        ![-(1/2), -(Real.sqrt 3 / 2)]] k) with hu
  have hnorm_sq : ∀ z : EuclideanSpace ℝ (Fin 2),
      ‖z‖ ^ 2 = (z 0) ^ 2 + (z 1) ^ 2 := by
    intro z
    rw [EuclideanSpace.norm_eq]
    rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
    rw [Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  have hu_norm : ∀ k, ‖u k‖ = 1 := by
    intro k
    have hsq : ‖u k‖ ^ 2 = 1 := by
      rw [hnorm_sq]
      fin_cases k <;> simp [hu, div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)] <;> norm_num
    nlinarith [norm_nonneg (u k)]
  have hcover : bc_cover_strict (EuclideanSpace ℝ (Fin 2)) 3 := by
    refine ⟨Fin 3, inferInstance, fun k => (2 : ℝ) • u k, fun _ => 19 / 10, by simp,
      fun k => by rw [norm_smul, hu_norm k, mul_one]; norm_num, fun x hx => ?_⟩
    -- 坐标 `a = x 0, b = x 1`，`a² + b² = 1`。
    have hab : (x 0) ^ 2 + (x 1) ^ 2 = 1 := by
      have := hnorm_sq x
      rw [hx] at this
      simpa using this.symm
    -- 三个内积中最大者 `≥ 1/2`。
    set d : Fin 3 → ℝ := fun k => x 0 * u k 0 + x 1 * u k 1 with hd
    obtain ⟨k, hk⟩ : ∃ k, 1 / 2 ≤ d k := by
      by_contra hcon
      push Not at hcon
      have h0 := hcon 0
      have h1 := hcon 1
      have h2 := hcon 2
      simp [hd, hu] at h0 h1 h2
      -- 由 `h1, h2` 得 `√3 |b| < 1 + a`，平方与 `a²+b²=1`、`a<1/2` 矛盾。
      have hsqrt : Real.sqrt 3 * |x 1| < 1 + x 0 := by
        by_cases hb : 0 ≤ x 1
        · rw [abs_of_nonneg hb]; linarith
        · rw [abs_of_neg (lt_of_not_ge hb)]; linarith
      have hsq : 3 * (x 1) ^ 2 < (1 + x 0) ^ 2 := by
        have h1' : (Real.sqrt 3 * |x 1|) ^ 2 < (1 + x 0) ^ 2 := by
          apply sq_lt_sq' _ hsqrt
          have : (0:ℝ) ≤ Real.sqrt 3 * |x 1| :=
            mul_nonneg (Real.sqrt_nonneg 3) (abs_nonneg _)
          linarith
        rwa [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3), sq_abs] at h1'
      nlinarith [sq_nonneg (x 0 - 1), hab, h0]
    refine ⟨k, ?_⟩
    rw [Metric.mem_ball, dist_eq_norm]
    -- `‖x - 2u_k‖² = 5 - 4 d_k ≤ 3 < (19/10)²`。
    have hdist_sq : ‖x - (2 : ℝ) • u k‖ ^ 2 = 5 - 4 * d k := by
      rw [hnorm_sq]
      have hu1 : (u k 0) ^ 2 + (u k 1) ^ 2 = 1 := by
        have := hnorm_sq (u k)
        rw [hu_norm k] at this
        simpa using this.symm
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hd]
      linear_combination hab + 4 * hu1
    have hle : ‖x - (2 : ℝ) • u k‖ ^ 2 ≤ 3 := by rw [hdist_sq]; linarith
    nlinarith [norm_nonneg (x - 2 • u k)]
  apply le_antisymm (bc_b_le_of_cover (bc_cover_of_strict hcover))
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 :=
    finrank_euclideanSpace_fin
  have := bc_succ_le_b (X := EuclideanSpace ℝ (Fin 2)) (by rw [hfin]; norm_num)
  rw [hfin] at this
  exact this


/-- 原文定理 1 的陈述：`Y` 等距嵌入 `n+1` 维空间为范一互补超平面，
且该空间球覆盖数为 `n + 2`。 -/
def bc_hyperplane_statement.{u} (Y : Type u) [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (n : ℕ) : Prop :=
  ∃ (X : Type u) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X)
    (_ : FiniteDimensional ℝ X),
    Module.finrank ℝ X = n + 1 ∧
    ∃ (e : Y →ₗᵢ[ℝ] X) (p : X →L[ℝ] Y),
      (∀ y, p (e y) = y) ∧ ‖p‖ ≤ 1 ∧ bc_b X = n + 2

set_option maxHeartbeats 1600000 in
/-- 原文 §§2–4：`n ≥ 2` 的构造。 -/
lemma bc_construct_ge_two {n : ℕ} (hn2 : 2 ≤ n)
    (hn : Module.finrank ℝ Y = n) : bc_hyperplane_statement Y n := by
  classical
  set m := n - 1 with hm
  have hm1 : 1 ≤ m := by omega
  have hnm : n = m + 1 := by omega
  set b := Module.finBasisOfFinrankEq ℝ Y hn with hb
  -- 指标：前 `m` 个基方向与三个特殊方向。
  set ιm : Fin m → Fin n := fun i => ⟨i.1, by have := i.2; omega⟩ with hιm
  set last : Fin n := ⟨m, by omega⟩ with hlast
  set f : Fin n → StrongDual ℝ Y :=
    fun i => (b.coord i).toContinuousLinearMap with hf
  have hcoord : ∀ p q : Fin n, f p (b q) = if q = p then 1 else 0 := by
    intro p q
    by_cases h : q = p
    · subst h
      simp [hf, Module.Basis.coord_apply]
    · simp [hf, Module.Basis.coord_apply, h, Ne.symm h]
  have hιm_ne_last : ∀ i : Fin m, ιm i ≠ last := by
    intro i h
    have := congrArg Fin.val h
    simp [hιm, hlast] at this
    omega
  have hlast_ne_ιm : ∀ i : Fin m, last ≠ ιm i :=
    fun i h => hιm_ne_last i h.symm
  -- 和式求值。
  have hsumf_b : ∀ i : Fin m, (∑ i', f (ιm i')) (b (ιm i)) = 1 := by
    intro i
    show (ContinuousLinearMap.apply ℝ ℝ (b (ιm i))) (∑ i', f (ιm i')) = 1
    rw [map_sum]
    rw [Finset.sum_eq_single i]
    · simp [hcoord]
    · intro i' _ hi'
      show f (ιm i') (b (ιm i)) = 0
      rw [hcoord, if_neg]
      intro h
      apply hi'
      exact Fin.ext (by simpa [hιm] using (congrArg Fin.val h).symm)
    · simp
  have hsumf_last : (∑ i, f (ιm i)) (b last) = 0 := by
    show (ContinuousLinearMap.apply ℝ ℝ (b last)) (∑ i, f (ιm i)) = 0
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro i _
    show f (ιm i) (b last) = 0
    rw [hcoord, if_neg (hlast_ne_ιm i)]
  have hf_sum : ∀ i : Fin m, f (ιm i) (∑ i', b (ιm i')) = 1 := by
    intro i
    rw [map_sum]
    rw [Finset.sum_eq_single i]
    · simp [hcoord]
    · intro i' _ hi'
      rw [hcoord, if_neg]
      intro h
      apply hi'
      exact Fin.ext (by simpa [hιm] using congrArg Fin.val h)
    · simp
  have hlast_sum : f last (∑ i, b (ιm i)) = 0 := by
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [hcoord, if_neg (hιm_ne_last i)]
  have hsumf_sum : (∑ i, f (ιm i)) (∑ i', b (ιm i')) = m := by
    show (ContinuousLinearMap.apply ℝ ℝ (∑ i', b (ιm i'))) (∑ i, f (ιm i)) = m
    rw [map_sum]
    simp only [ContinuousLinearMap.apply_apply]
    simp [hf_sum]
  -- 原文的 `q_j`（先未缩放，再乘小 `ε` 使范数 ≤ 1）。
  set J := Fin m ⊕ Fin 3 with hJ
  set q0 : J → StrongDual ℝ Y := Sum.elim (fun i => f (ιm i))
    (fun j => if j = 0 then -(∑ i, f (ιm i))
      else if j = 1 then f last else -(f last)) with hq0
  set A : ℝ := (∑ j, ‖q0 j‖) + 1 with hA
  have hA1 : 1 ≤ A := by
    rw [hA]
    have : 0 ≤ ∑ j, ‖q0 j‖ :=
      Finset.sum_nonneg fun j _ => norm_nonneg _
    linarith
  set ε : ℝ := A⁻¹ with hε
  have hεpos : 0 < ε := inv_pos.mpr (by linarith)
  have hεle1 : ε ≤ 1 := inv_le_one_of_one_le₀ hA1
  set q : J → StrongDual ℝ Y := fun j => ε • q0 j with hq
  have hqnorm : ∀ j, ‖q j‖ ≤ 1 := by
    intro j
    rw [hq, norm_smul, Real.norm_of_nonneg hεpos.le]
    have h1 : ‖q0 j‖ ≤ A := by
      rw [hA]
      have h2 : ‖q0 j‖ ≤ ∑ j', ‖q0 j'‖ :=
        Finset.single_le_sum (fun j' _ => norm_nonneg _) (Finset.mem_univ j)
      linarith
    calc ε * ‖q0 j‖ ≤ ε * A :=
          mul_le_mul_of_nonneg_left h1 hεpos.le
      _ = 1 := by rw [hε, inv_mul_cancel₀ (by linarith : A ≠ 0)]
  -- 符号、暴露方向的 `Y` 分量、间隙量 `α_j`。
  set σ : J → ℝ := Sum.elim (fun _ => 1) (fun j => if j = 0 then 1 else -1) with hσ
  set a : J → Y := Sum.elim (fun i => b (ιm i))
    (fun j => if j = 0 then -(∑ i, b (ιm i))
      else if j = 1 then -(b last) else b last) with ha
  set α : J → ℝ := Sum.elim (fun _ => ε) (fun j => if j = 0 then ε * m else ε) with hα
  have hσsq : ∀ j, σ j ^ 2 = 1 := by
    rintro (i | j)
    · simp [hσ]
    · fin_cases j <;> simp [hσ]
  have hσabs : ∀ j, |σ j| = 1 := by
    intro j
    have := hσsq j
    rw [← sq_abs] at this
    nlinarith [abs_nonneg (σ j)]
  have hαge : ∀ j, ε ≤ α j := by
    rintro (i | j)
    · simp [hα]
    · fin_cases j <;> simp [hα]
      · have : (1:ℝ) ≤ m := by exact_mod_cast hm1
        nlinarith [hεpos]
  have hq_a : ∀ j, σ j * q j (a j) = α j := by
    rintro (i | j)
    · simp [hσ, hq, hq0, ha, hα, hcoord]
    · fin_cases j
      · simp only [hσ, hq, hq0, ha, hα, Sum.elim_inr, Fin.mk_zero,
          ContinuousLinearMap.smul_apply, smul_eq_mul, if_true]
        rw [ContinuousLinearMap.neg_apply, map_neg, neg_neg, hsumf_sum]
        ring
      · simp only [hσ, hq, hq0, ha, hα, Sum.elim_inr, ContinuousLinearMap.smul_apply, smul_eq_mul,
          map_neg, hcoord, if_pos rfl]
        norm_num [hcoord]
      · simp only [hσ, hq, hq0, ha, hα, Sum.elim_inr, Matrix.cons_val_zero, ContinuousLinearMap.smul_apply,
          smul_eq_mul, map_neg, hcoord, if_pos rfl]
        norm_num [hcoord]
  -- 大参数 `T` 与方向向量 `d_j = (a_j, σ_j T)`。
  set T : ℝ := (∑ j, ‖a j‖) + 1 with hT
  have hT1 : 1 ≤ T := by
    rw [hT]
    have : 0 ≤ ∑ j, ‖a j‖ := Finset.sum_nonneg fun j _ => norm_nonneg _
    linarith
  have haT : ∀ j, ‖a j‖ < T := by
    intro j
    rw [hT]
    have h2 : ‖a j‖ ≤ ∑ j', ‖a j'‖ :=
      Finset.single_le_sum (fun j' _ => norm_nonneg _) (Finset.mem_univ j)
    linarith
  have hcard0 : ({x : Fin m | last = ιm x} : Finset (Fin m)).card = 0 := by
    simp [hlast_ne_ιm]
  have hcoord_gap : ∀ j k : J, k ≠ j → |σ j * T + q k (a j)| ≤ T := by
    intro j k hjk
    rcases j with i | j <;> rcases k with i' | k
    · -- `j = inl i, k = inl i'`，`i' ≠ i`。
      have hii : i' ≠ i := by
        intro h; apply hjk; rw [h]
      simp only [hσ, Sum.elim_inl, hq, hq0, ha, Sum.elim_inl]
      rw [ContinuousLinearMap.smul_apply, smul_eq_mul, hcoord,
        if_neg (fun h => hii (Fin.ext (by simpa [hιm] using (congrArg Fin.val h).symm)))]
      simp [abs_of_nonneg (by linarith : (0:ℝ) ≤ T)]
    · fin_cases k <;>
        simp [hσ, hq, hq0, ha, hcoord, hsumf_b, hlast_ne_ιm, hιm_ne_last] <;>
        rw [abs_le] <;> constructor <;> linarith [hεpos, hεle1, hT1]
    · fin_cases j <;>
        simp [hσ, hq, hq0, ha, hcoord, hf_sum, hlast_sum, hιm_ne_last, hlast_ne_ιm] <;>
        rw [abs_le] <;> constructor <;> linarith [hεpos, hεle1, hT1]
    · fin_cases j <;> fin_cases k <;>
        first
          | exact (hjk rfl).elim
          | (simp [hσ, hq, hq0, ha, hcoord, hsumf_last, hlast_sum, hf_sum, hsumf_b, Fin.mk_zero, Fin.mk_one, hcard0]
             rw [abs_le]; constructor <;> linarith [hεpos, hεle1, hT1])
  -- 环境空间 `X = Y × ℝ`，范数由 `Φ` 诱导（目标为 max 范数乘积）。
  set Φ : (Y × ℝ) →ₗ[ℝ] Y × (J → ℝ) :=
    { toFun := fun z => (z.1, fun j => z.2 + q j z.1)
      map_add' := by
        intro z w
        ext <;> simp [map_add] <;> ring
      map_smul' := by
        intro c z
        ext <;> simp [map_smul, smul_eq_mul] <;> ring } with hΦ
  have hΦinj : Function.Injective Φ := by
    intro z w h
    have h1 : z.1 = w.1 := congrArg (fun u : Y × (J → ℝ) => u.1) h
    have h2 : ∀ j, z.2 + q j z.1 = w.2 + q j w.1 := by
      intro j
      have := congrArg (fun u : Y × (J → ℝ) => u.2 j) h
      exact this
    obtain ⟨j0⟩ : Nonempty J := ⟨Sum.inl ⟨0, hm1⟩⟩
    have h3 := h2 j0
    rw [h1] at h3
    exact Prod.ext h1 (by linarith)
  letI inst1 : NormedAddCommGroup (Y × ℝ) :=
    NormedAddCommGroup.induced (Y × ℝ) _ Φ hΦinj
  letI inst1' : SeminormedAddCommGroup (Y × ℝ) :=
    inst1.toSeminormedAddCommGroup
  letI instNorm : Norm (Y × ℝ) := ⟨fun z => ‖Φ z‖⟩
  letI instMetric : MetricSpace (Y × ℝ) := inst1.toMetricSpace
  letI instTop : TopologicalSpace (Y × ℝ) := inst1.toMetricSpace.toUniformSpace.toTopologicalSpace
  letI instAdd : AddCommGroup (Y × ℝ) := inst1.toAddCommGroup
  letI instAddMonoid : AddCommMonoid (Y × ℝ) := inst1.toAddCommMonoid
  letI instUniform : UniformSpace (Y × ℝ) := inst1.toMetricSpace.toUniformSpace
  letI inst2 : NormedSpace ℝ (Y × ℝ) :=
    NormedSpace.induced ℝ (Y × ℝ) _ Φ
  have hnorm_Φ : ∀ z : Y × ℝ, ‖z‖ = ‖Φ z‖ := fun z => rfl
  have hnorm_le : ∀ (z : Y × ℝ) (C : ℝ), ‖z.1‖ ≤ C →
      (∀ j, |z.2 + q j z.1| ≤ C) → ‖z‖ ≤ C := by
    intro z C h1 h2
    rw [hnorm_Φ, Prod.norm_def]
    apply max_le h1
    rw [pi_norm_le_iff_of_nonneg (le_trans (norm_nonneg _) h1)]
    intro j
    rw [Real.norm_eq_abs]
    exact h2 j
  have hnorm_fst_le : ∀ z : Y × ℝ, ‖z.1‖ ≤ ‖z‖ := by
    intro z
    rw [hnorm_Φ]
    exact norm_fst_le _
  have hnorm_coord_le : ∀ (z : Y × ℝ) (j : J), |z.2 + q j z.1| ≤ ‖z‖ := by
    intro z j
    rw [hnorm_Φ, ← Real.norm_eq_abs]
    exact le_trans (norm_le_pi_norm _ j) (norm_snd_le _)
  -- 方向向量范数与归一化。
  set d : J → Y × ℝ := fun j => (a j, σ j * T) with hd
  have hd_norm : ∀ j, ‖d j‖ = T + α j := by
    intro j
    apply le_antisymm
    · apply hnorm_le
      · have h1 := haT j
        have h2 := hαge j
        simp only [hd]
        linarith [hεpos]
      · intro k
        simp only [hd]
        by_cases hk : k = j
        · rw [hk]
          have h1 : σ j * T + q j (a j) = σ j * (T + α j) := by
            have h2 := hq_a j
            have h3 := hσsq j
            linear_combination σ j * h2 - q j (a j) * h3
          rw [h1, abs_mul, hσabs, one_mul, abs_of_nonneg]
          have := hαge j
          linarith [hεpos, hT1]
        · exact le_trans (hcoord_gap j k hk) (by
            have := hαge j; linarith [hεpos])
    · have h1 := hnorm_coord_le (d j) j
      simp only [hd] at h1
      have h2 : σ j * T + q j (a j) = σ j * (T + α j) := by
        have h3 := hq_a j
        have h4 := hσsq j
        linear_combination σ j * h3 - q j (a j) * h4
      rw [h2, abs_mul, hσabs, one_mul,
        abs_of_nonneg (by have := hαge j; linarith [hεpos, hT1])] at h1
      exact h1
  set s : J → Y × ℝ := fun j => ‖d j‖⁻¹ • d j with hs
  have hs_norm : ∀ j, ‖s j‖ = 1 := by
    intro j
    have hdpos : (0:ℝ) < ‖d j‖ := by
      rw [hd_norm]
      have h1 := hαge j
      linarith [hεpos, hT1]
    calc ‖s j‖ = ‖‖d j‖⁻¹‖ * ‖d j‖ := by rw [hs, norm_smul]
      _ = ‖d j‖⁻¹ * ‖d j‖ := by
          rw [Real.norm_of_nonneg (inv_nonneg.mpr hdpos.le)]
      _ = 1 := inv_mul_cancel₀ hdpos.ne'
  -- 签名泛函 `v_j(z) = σ_j (z.2 + q_j z.1)`。
  set v : J → (Y × ℝ) →L[ℝ] ℝ := fun j =>
    ({ toFun := fun z : Y × ℝ => σ j * (z.2 + q j z.1)
       map_add' := by intro z w; simp [map_add]; ring
       map_smul' := by intro c z; simp [map_smul]; ring } :
      (Y × ℝ) →ₗ[ℝ] ℝ).mkContinuous 1 (fun z => by
        show ‖σ j * (z.2 + q j z.1)‖ ≤ 1 * ‖z‖
        simp only [Real.norm_eq_abs, abs_mul, hσabs j, one_mul]
        exact hnorm_coord_le z j) with hv
  have hv_apply : ∀ j z, v j z = σ j * (z.2 + q j z.1) := by
    intro j z
    simp [hv]
  have hv_s : ∀ j, v j (s j) = 1 := by
    intro j
    rw [hv_apply]
    have h1 : (s j).2 + q j (s j).1 = ‖d j‖⁻¹ * (σ j * T + q j (a j)) := by
      simp [hs, hd, map_smul]
      ring
    have h2 : σ j * T + q j (a j) = σ j * (T + α j) := by
      have h3 := hq_a j
      have h4 := hσsq j
      linear_combination σ j * h3 - q j (a j) * h4
    rw [h1, h2]
    have hpos : (0 : ℝ) < T + α j := by
      have h3 := hαge j
      linarith [hεpos, hT1]
    have hσ' : σ j * σ j = 1 := by
      have h3 := hσsq j
      nlinarith [h3]
    have hinv : ‖d j‖⁻¹ * (T + α j) = 1 := by
      rw [hd_norm]
      exact inv_mul_cancel₀ hpos.ne'
    linear_combination (σ j * σ j) * hinv + hσ'
  -- §3：权重、正性关系给出 `η = min_{‖z‖=1} max_j v_j z > 0`。
  have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  set wgt : J → ℝ := Sum.elim (fun _ => 1 / n)
    (fun j => if j = 0 then 1 / n else 1 / 2) with hwgt
  have hwgtpos : ∀ j, 0 < wgt j := by
    rintro (i | j)
    · simp only [hwgt, Sum.elim_inl]
      positivity
    · simp only [hwgt, Sum.elim_inr]
      split <;> positivity
  obtain ⟨j0⟩ : Nonempty J := ⟨Sum.inl ⟨0, hm1⟩⟩
  set g : (Y × ℝ) → ℝ := fun z =>
    Finset.univ.sup' ⟨j0, Finset.mem_univ j0⟩ (fun j => v j z) with hg
  have hg_cont : Continuous g := by
    apply Continuous.finset_sup'_apply
    intro j _
    exact (v j).continuous
  haveI : @ProperSpace (Y × ℝ) inst1.toMetricSpace.toPseudoMetricSpace :=
    FiniteDimensional.proper ℝ (Y × ℝ)
  have hsphere : IsCompact {z : Y × ℝ | ‖z‖ = 1} := by
    have h := @isCompact_sphere (Y × ℝ) inst1.toMetricSpace.toPseudoMetricSpace _ 0 1
    have heq : {z : Y × ℝ | ‖z‖ = 1} =
        @Metric.sphere (Y × ℝ) inst1.toMetricSpace.toPseudoMetricSpace 0 1 := by
      ext z
      simp [Metric.mem_sphere, dist_eq_norm, sub_zero]
    rw [heq]
    exact h
  obtain ⟨z0, hz0, hzmin⟩ := hsphere.exists_isMinOn
    ⟨s j0, hs_norm j0⟩ hg_cont.continuousOn
  set η : ℝ := g z0 with hη
  have hv_le_g : ∀ j z, v j z ≤ g z := fun j z =>
    Finset.le_sup' (fun j => v j z) (Finset.mem_univ j)
  have hηpos : 0 < η := by
    by_contra hcon
    push Not at hcon
    have hvz : ∀ j, v j z0 ≤ 0 := fun j => le_trans (hv_le_g j z0) hcon
    have hsum0 : ∑ j, wgt j * v j z0 = 0 := by
      rw [Fintype.sum_sum_type, Fin.sum_univ_three]
      simp only [hwgt, hv_apply, hσ, hq, hq0, Sum.elim_inl, Sum.elim_inr,
        ContinuousLinearMap.smul_apply, smul_eq_mul, ContinuousLinearMap.neg_apply,
        map_neg, Fin.mk_zero, Fin.mk_one, if_true]
      simp (config := { decide := true }) only [if_true, if_false,
        ContinuousLinearMap.neg_apply]
      simp only [one_mul, mul_add, Finset.sum_add_distrib, ← Finset.mul_sum,
        ContinuousLinearMap.sum_apply, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      have hnmR : (n : ℝ) = m + 1 := by exact_mod_cast hnm
      rw [hnmR]
      field_simp
      ring
    have hvz0 : ∀ j, v j z0 = 0 := by
      intro j
      have h := (Finset.sum_eq_zero_iff_of_nonpos
        (s := Finset.univ) (f := fun j => wgt j * v j z0)
        (fun j _ => mul_nonpos_of_nonneg_of_nonpos (hwgtpos j).le (hvz j))).mp
        hsum0 j (Finset.mem_univ j)
      exact (mul_eq_zero.mp h).resolve_left (hwgtpos j).ne'
    have h1 := hvz0 (Sum.inr 1)
    have h2 := hvz0 (Sum.inr 2)
    simp only [hv_apply, hσ, hq, hq0, Sum.elim_inr,
      ContinuousLinearMap.smul_apply, smul_eq_mul,
      ContinuousLinearMap.neg_apply] at h1 h2
    simp (config := { decide := true }) only [if_true, if_false,
        ContinuousLinearMap.neg_apply] at h1 h2
    have hz2 : z0.2 = 0 := by linarith
    have hflast : f last z0.1 = 0 := by
      have h3 : ε * f last z0.1 = 0 := by linarith
      exact (mul_eq_zero.mp h3).resolve_left hεpos.ne'
    have hcoord0 : ∀ p : Fin n, f p z0.1 = 0 := by
      intro p
      by_cases hp : p.1 < m
      · have h := hvz0 (Sum.inl ⟨p.1, hp⟩)
        simp only [hv_apply, hσ, hq, hq0, Sum.elim_inl,
          ContinuousLinearMap.smul_apply, smul_eq_mul, hz2, zero_add] at h
        have h3 : ε * f (ιm ⟨p.1, hp⟩) z0.1 = 0 := by linarith
        have h4 := (mul_eq_zero.mp h3).resolve_left hεpos.ne'
        have h5 : ιm ⟨p.1, hp⟩ = p := Fin.ext rfl
        rw [h5] at h4
        exact h4
      · have h5 : p = last := Fin.ext (by
          simp only [hlast]
          have := p.2
          omega)
        rw [h5]
        exact hflast
    have hz1 : z0.1 = 0 := by
      rw [← b.forall_coord_eq_zero_iff]
      intro p
      exact hcoord0 p
    have hz00 : z0 = 0 := Prod.ext hz1 hz2
    rw [hz00] at hz0
    have hnorm0 : ‖(0 : Y × ℝ)‖ = 1 := hz0
    rw [@norm_zero (Y × ℝ)
      inst1.toSeminormedAddCommGroup.toSeminormedAddGroup] at hnorm0
    exact one_ne_zero hnorm0.symm
  -- §4：一致间隙 `γ` 与大参数 `R` 的球覆盖。
  have hdpos : ∀ j, 0 < ‖d j‖ := by
    intro j
    rw [hd_norm]
    have h1 := hαge j
    linarith [hεpos, hT1]
  set γ0 : J → ℝ := fun j => min (1 - ‖a j‖ / ‖d j‖) (ε / ‖d j‖) with hγ0
  set γ : ℝ := Finset.univ.inf' ⟨j0, Finset.mem_univ j0⟩ γ0 with hγ
  have hγpos : 0 < γ := by
    rw [hγ]
    apply (Finset.lt_inf'_iff _).2
    intro j _
    rw [hγ0]
    apply lt_min
    · rw [sub_pos, div_lt_one (hdpos j), hd_norm]
      have h1 := haT j
      have h2 := hαge j
      linarith [hεpos]
    · exact div_pos hεpos (hdpos j)
  have hγle : ∀ j, γ ≤ γ0 j := fun j =>
    Finset.inf'_le γ0 (Finset.mem_univ j)
  obtain ⟨N, hN⟩ := exists_nat_gt (max (max η 1) ((1 + η) / γ))
  set R : ℝ := (N : ℝ) with hR
  have hRη : η < R := lt_of_le_of_lt (le_max_of_le_left (le_max_left _ _)) hN
  have hR1 : (1 : ℝ) < R :=
    lt_of_le_of_lt (le_max_of_le_left (le_max_right _ _)) hN
  have hRγ : 1 + η < R * γ := by
    have h := lt_of_le_of_lt (le_max_right _ _) hN
    rwa [div_lt_iff₀ hγpos] at h
  have hcover : bc_cover_strict (Y × ℝ) (n + 2) := by
    refine ⟨J, inferInstance, fun j => R • s j, fun _ => R - η / 2, ?_, ?_, ?_⟩
    · rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
      omega
    · intro j
      rw [norm_smul, hs_norm, mul_one, Real.norm_of_nonneg (by linarith [hR1])]
      linarith [hηpos]
    · intro z hz
      obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' (s := Finset.univ)
        (H := ⟨j0, Finset.mem_univ j0⟩) (fun j => v j z)
      refine ⟨j, ?_⟩
      have hvjz : η ≤ v j z := by
        have h1 : η ≤ g z := hzmin hz
        rw [hg] at h1
        simp only [] at h1
        rwa [hj] at h1
      have hvj1 : v j z ≤ 1 := by
        have h1 := hnorm_coord_le z j
        rw [hz] at h1
        calc v j z ≤ |v j z| := le_abs_self _
          _ = |z.2 + q j z.1| := by
              rw [hv_apply, abs_mul, hσabs, one_mul]
          _ ≤ 1 := h1
      have hdist : ‖R • s j - z‖ ≤ R - η := by
        apply hnorm_le
        · have hγj := hγle j
          rw [hγ0] at hγj
          have hγ1 : γ ≤ 1 - ‖a j‖ / ‖d j‖ := le_trans hγj (min_le_left _ _)
          have h1 : (R • s j - z).1 = R • (‖d j‖⁻¹ • a j) - z.1 := by
            simp [hs, hd]
          rw [h1]
          calc ‖R • (‖d j‖⁻¹ • a j) - z.1‖
              ≤ ‖R • (‖d j‖⁻¹ • a j)‖ + ‖z.1‖ := norm_sub_le _ _
            _ = R * (‖a j‖ / ‖d j‖) + ‖z.1‖ := by
                rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [hR1]),
                  Real.norm_of_nonneg (inv_nonneg.mpr (hdpos j).le)]
                ring
            _ ≤ R * (1 - γ) + 1 := by
                have hz1 : ‖z.1‖ ≤ 1 := by
                  have h := hnorm_fst_le z
                  rwa [hz] at h
                have h2 : ‖a j‖ / ‖d j‖ ≤ 1 - γ := by linarith
                have h3 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ R by linarith [hR1])
                linarith
            _ ≤ R - η := by
                have h4 : R * (1 - γ) = R - R * γ := by ring
                rw [h4]
                linarith [hRγ]
        · intro k
          have hγj := hγle j
          rw [hγ0] at hγj
          have hγ2 : γ ≤ ε / ‖d j‖ := le_trans hγj (min_le_right _ _)
          have hexp : (R • s j - z).2 + q k (R • s j - z).1
              = R * (σ j * T + q k (a j)) / ‖d j‖ - (z.2 + q k z.1) := by
            simp only [hs, hd, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
              Prod.snd_sub, smul_eq_mul, map_sub, map_smul]
            field_simp
            ring
          rw [hexp]
          by_cases hk : k = j
          · rw [hk]
            have h1 : σ j * T + q j (a j) = σ j * (T + α j) := by
              have h3 := hq_a j
              have h4 := hσsq j
              linear_combination σ j * h3 - q j (a j) * h4
            rw [h1, hd_norm]
            have h2 : R * (σ j * (T + α j)) / (T + α j) - (z.2 + q j z.1)
                = σ j * (R - v j z) := by
              rw [hv_apply]
              have h3 : (T + α j) ≠ 0 := by
                have h4 := hαge j
                exact ne_of_gt (by linarith [hεpos, hT1])
              have h5 : R * (σ j * (T + α j)) / (T + α j) = R * σ j := by
                field_simp
              rw [h5]
              linear_combination (z.2 + q j z.1) * hσsq j
            rw [h2, abs_mul, hσabs, one_mul,
              abs_of_nonneg (by linarith [hvj1, hR1])]
            linarith [hvjz]
          · have h1 : |R * (σ j * T + q k (a j)) / ‖d j‖|
                ≤ R * (T / ‖d j‖) := by
              rw [abs_div, abs_mul, abs_of_nonneg (by linarith [hR1]),
                abs_of_nonneg (hdpos j).le, ← mul_div_assoc]
              exact div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left (hcoord_gap j k hk)
                  (show (0 : ℝ) ≤ R by linarith [hR1])) (hdpos j).le
            have h2 : T / ‖d j‖ ≤ 1 - γ := by
              rw [hd_norm]
              have h3 : ε ≤ α j := hαge j
              have h4 : (0 : ℝ) < T + α j := by
                have := hdpos j
                rwa [hd_norm] at this
              rw [div_le_iff₀ h4]
              have h5 : γ * (T + α j) ≤ ε := by
                have h6 := mul_le_mul_of_nonneg_right hγ2 (hdpos j).le
                rw [hd_norm, div_mul_cancel₀ _ (ne_of_gt h4)] at h6
                exact h6
              nlinarith [h3, h5, hγpos]
            have h3 : |z.2 + q k z.1| ≤ 1 := by
              have h := hnorm_coord_le z k
              rwa [hz] at h
            calc |R * (σ j * T + q k (a j)) / ‖d j‖ - (z.2 + q k z.1)|
                ≤ |R * (σ j * T + q k (a j)) / ‖d j‖|
                  + |z.2 + q k z.1| := abs_sub _ _
              _ ≤ R * (1 - γ) + 1 := by
                  have h4 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ R by linarith [hR1])
                  linarith [h1, h3, h4]
              _ ≤ R - η := by
                have h4 : R * (1 - γ) = R - R * γ := by ring
                rw [h4]
                linarith [hRγ]
      show z ∈ @Metric.ball (Y × ℝ) inst1.toMetricSpace.toPseudoMetricSpace
        (R • s j) (R - η / 2)
      rw [@Metric.mem_ball (Y × ℝ) inst1.toMetricSpace.toPseudoMetricSpace,
        @dist_eq_norm (Y × ℝ) inst1.toSeminormedAddCommGroup]
      have h1 : z - R • s j = -(R • s j - z) := by abel
      rw [h1, @norm_neg (Y × ℝ) inst1.toSeminormedAddCommGroup.toSeminormedAddGroup]
      linarith [hdist, hηpos]
  -- 嵌入与投影。
  set e : Y →ₗᵢ[ℝ] (Y × ℝ) :=
    { toLinearMap :=
        { toFun := fun y => (y, 0)
          map_add' := fun y y' => Prod.ext rfl (by simp)
          map_smul' := fun c y => Prod.ext rfl (smul_zero c).symm }
      norm_map' := by
        intro y
        apply le_antisymm
        · apply hnorm_le
          · exact le_refl _
          · intro j
            show |(0 : ℝ) + q j y| ≤ ‖y‖
            rw [zero_add]
            calc |q j y| ≤ ‖q j‖ * ‖y‖ := by
                  rw [← Real.norm_eq_abs]
                  exact ContinuousLinearMap.le_opNorm _ _
              _ ≤ 1 * ‖y‖ :=
                  mul_le_mul_of_nonneg_right (hqnorm j) (norm_nonneg _)
              _ = ‖y‖ := one_mul _
        · have h := hnorm_fst_le (y, (0 : ℝ))
          simpa using h } with he
  set p : (Y × ℝ) →L[ℝ] Y :=
    ({ toFun := fun z => z.1
       map_add' := fun z w => rfl
       map_smul' := fun c z => rfl } : (Y × ℝ) →ₗ[ℝ] Y).mkContinuous 1
      (fun z => by
        simp only [one_mul]
        exact hnorm_fst_le z) with hp
  have hfin : Module.finrank ℝ (Y × ℝ) = n + 1 := by
    rw [Module.finrank_prod, hn, Module.finrank_self]
  have hb : bc_b (Y × ℝ) = n + 2 := by
    apply le_antisymm
    · exact bc_b_le_of_cover (bc_cover_of_strict hcover)
    · have h := bc_succ_le_b (X := Y × ℝ) (by rw [hfin]; omega)
      rw [hfin] at h
      exact h
  exact ⟨Y × ℝ, inst1, inst2, inferInstance, hfin, e, p,
    fun y => rfl, by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro z
      simp only [hp, LinearMap.mkContinuous_apply, one_mul]
      exact hnorm_fst_le z, hb⟩

/-- 原文定理 1 的 `n = 0` 情形。 -/
lemma bc_construct_zero (hn : Module.finrank ℝ Y = 0) :
    bc_hyperplane_statement Y 0 := by
  classical
  set e : Y →ₗᵢ[ℝ] (Y × ℝ) :=
    { toLinearMap :=
        { toFun := fun y => (y, 0)
          map_add' := fun y y' => Prod.ext rfl (by simp)
          map_smul' := fun c y => Prod.ext rfl (smul_zero c).symm }
      norm_map' := by
        intro y
        simp [Prod.norm_mk] } with he
  set p : (Y × ℝ) →L[ℝ] Y := ContinuousLinearMap.fst ℝ Y ℝ with hp
  have hfin : Module.finrank ℝ (Y × ℝ) = 0 + 1 := by
    rw [Module.finrank_prod, hn, Module.finrank_self]
  refine ⟨Y × ℝ, inferInstance, inferInstance, inferInstance, hfin, e, p,
    fun y => rfl, ?_, ?_⟩
  · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro z
    simp only [hp, one_mul]
    show ‖z.1‖ ≤ ‖z‖
    exact norm_fst_le z
  · have h := bc_b_eq_two_of_finrank_one (Y := Y × ℝ) (by rw [hfin])
    rw [h]

set_option maxHeartbeats 800000 in
/-- 原文定理 1 的 `n = 1` 情形：欧氏平面范数。 -/
lemma bc_construct_one (hn : Module.finrank ℝ Y = 1) :
    bc_hyperplane_statement Y 1 := by
  classical
  obtain ⟨x, hx⟩ : ∃ x : Y, x ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have : Subsingleton Y := ⟨fun a b => by rw [hcon a, hcon b]⟩
    rw [Module.finrank_zero_of_subsingleton] at hn
    omega
  set s : Y := ‖x‖⁻¹ • x with hs
  have hs1 : ‖s‖ = 1 := by
    rw [hs, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  have hsne : s ≠ 0 := norm_ne_zero_iff.mp (by rw [hs1]; norm_num)
  obtain ⟨f, hf1, hfs⟩ := exists_dual_vector ℝ s
    (norm_ne_zero_iff.mpr hsne)
  rw [hs1] at hfs
  have hrep : ∀ y : Y, y = f y • s := by
    intro y
    obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_ne_zero' (K := ℝ) s hsne).mp hn y
    have hfa : f y = a := by
      rw [← ha]
      simp [map_smul, hfs]
    rw [hfa]
    exact ha.symm
  have hnorm_y : ∀ y : Y, ‖y‖ = |f y| := by
    intro y
    conv_lhs => rw [hrep y]
    rw [norm_smul, hs1, mul_one, Real.norm_eq_abs]
  set Φ : (Y × ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun z => (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![f z.1, z.2]
      map_add' := by
        intro z w
        ext i
        fin_cases i <;> simp [map_add]
      map_smul' := by
        intro c z
        ext i
        fin_cases i <;> simp [map_smul, smul_eq_mul] } with hΦ
  have hΦinj : Function.Injective Φ := by
    intro z w h
    have h1 : f z.1 = f w.1 := by
      have := congrFun (congrArg (WithLp.equiv 2 (Fin 2 → ℝ)) h) 0
      simpa [hΦ] using this
    have h2 : z.2 = w.2 := by
      have := congrFun (congrArg (WithLp.equiv 2 (Fin 2 → ℝ)) h) 1
      simpa [hΦ] using this
    apply Prod.ext _ h2
    rw [hrep z.1, hrep w.1, h1]
  letI inst1 : NormedAddCommGroup (Y × ℝ) :=
    NormedAddCommGroup.induced (Y × ℝ) _ Φ hΦinj
  letI inst1' : SeminormedAddCommGroup (Y × ℝ) :=
    inst1.toSeminormedAddCommGroup
  letI instNorm : Norm (Y × ℝ) := ⟨fun z => ‖Φ z‖⟩
  letI instMetric : MetricSpace (Y × ℝ) := inst1.toMetricSpace
  letI instTop : TopologicalSpace (Y × ℝ) :=
    inst1.toMetricSpace.toUniformSpace.toTopologicalSpace
  letI instAdd : AddCommGroup (Y × ℝ) := inst1.toAddCommGroup
  letI instAddMonoid : AddCommMonoid (Y × ℝ) := inst1.toAddCommMonoid
  letI instUniform : UniformSpace (Y × ℝ) :=
    inst1.toMetricSpace.toUniformSpace
  letI inst2 : NormedSpace ℝ (Y × ℝ) :=
    NormedSpace.induced ℝ (Y × ℝ) _ Φ
  have hnorm_Φ : ∀ z : Y × ℝ, ‖z‖ = ‖Φ z‖ := fun z => rfl
  have hnorm_sq : ∀ z : Y × ℝ, ‖z‖ ^ 2 = (f z.1) ^ 2 + z.2 ^ 2 := by
    intro z
    rw [hnorm_Φ, EuclideanSpace.norm_eq,
      Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _),
      Fin.sum_univ_two]
    simp [hΦ, Real.norm_eq_abs, sq_abs]
  have hfst_le : ∀ z : Y × ℝ, ‖z.1‖ ≤ ‖z‖ := by
    intro z
    rw [hnorm_y]
    calc |f z.1| = Real.sqrt ((f z.1) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt (‖z‖ ^ 2) := Real.sqrt_le_sqrt (by
          rw [hnorm_sq]
          have := sq_nonneg z.2
          linarith)
      _ = ‖z‖ := Real.sqrt_sq (@norm_nonneg (Y × ℝ)
          inst1.toSeminormedAddCommGroup.toSeminormedAddGroup z)
  set e : Y →ₗᵢ[ℝ] (Y × ℝ) :=
    { toLinearMap :=
        { toFun := fun y => (y, 0)
          map_add' := fun y y' => Prod.ext rfl (by simp)
          map_smul' := fun c y => Prod.ext rfl (smul_zero c).symm }
      norm_map' := by
        intro y
        have h1 : ‖(y, (0 : ℝ))‖ ^ 2 = ‖y‖ ^ 2 := by
          rw [hnorm_sq, hnorm_y]
          simp [sq_abs]
        calc ‖(y, (0 : ℝ))‖ = Real.sqrt (‖(y, (0 : ℝ))‖ ^ 2) :=
              (Real.sqrt_sq (@norm_nonneg (Y × ℝ)
                inst1.toSeminormedAddCommGroup.toSeminormedAddGroup _)).symm
          _ = Real.sqrt (‖y‖ ^ 2) := by rw [h1]
          _ = ‖y‖ := Real.sqrt_sq (norm_nonneg _) } with he
  set p : (Y × ℝ) →L[ℝ] Y :=
    ({ toFun := fun z => z.1
       map_add' := fun z w => rfl
       map_smul' := fun c z => rfl } : (Y × ℝ) →ₗ[ℝ] Y).mkContinuous 1
      (fun z => by
        simp only [one_mul]
        exact hfst_le z) with hp
  have hfin : Module.finrank ℝ (Y × ℝ) = 1 + 1 := by
    rw [Module.finrank_prod, hn, Module.finrank_self]
  have hb : bc_b (Y × ℝ) = 1 + 2 := by
    set E : (Y × ℝ) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      { Φ with
        invFun := fun w => ((w 0) • s, w 1)
        left_inv := by
          rintro ⟨y, t⟩
          show ((Φ (y, t)) 0 • s, (Φ (y, t)) 1) = (y, t)
          refine Prod.ext ?_ ?_
          · show (f y) • s = y
            rw [← hrep y]
          · rfl
        right_inv := by
          intro w
          ext i
          fin_cases i <;> simp [hΦ, map_smul, hfs]
        norm_map' := fun z => rfl } with hE
    rw [bc_b_congr E, bc_b_euclidean_plane]
  exact ⟨Y × ℝ, inst1, inst2, inferInstance, hfin, e, p,
    fun y => rfl, by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro z
      simp only [hp, LinearMap.mkContinuous_apply, one_mul]
      exact hfst_le z, hb⟩

/-- 原文定理 1：任意有限维实赋范空间都是某空间的范一互补超平面，
且该空间球覆盖数取最小可能值。 -/
lemma bc_theorem1 (n : ℕ) (hn : Module.finrank ℝ Y = n) :
    bc_hyperplane_statement Y n := by
  rcases n with _ | _ | n
  · exact bc_construct_zero hn
  · exact bc_construct_one hn
  · exact bc_construct_ge_two (by omega) hn

end Bc
