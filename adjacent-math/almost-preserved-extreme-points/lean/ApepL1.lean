module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
import Mathlib.Tactic.Linarith

/-!
# 问题 8.1：ℓ¹-和中的零可以是 APEP

纸面证明见 `../paper/L1SumOriginCounterexample.md`。使用 Mathlib 的弱拓扑、
有限维欧氏空间和可数 ℓ¹-和，不假设任何暴露点定理。
-/

public section

open Set Filter
open scoped Topology ENNReal

namespace Apep

/-- 以连续线性泛函的严格上水平集作为切片；弱邻域与单位球相交即相对弱邻域。 -/
@[expose] def apep_ball {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (x : X) : Prop :=
  ‖x‖ ≤ 1 ∧ ∀ W ∈ 𝓝 (toWeakSpace ℝ X x),
    ∃ g : X →L[ℝ] ℝ, g ≠ 0 ∧ ∃ r : ℝ,
      (∃ z : X, ‖z‖ ≤ 1 ∧ r < g z) ∧
      ∀ z : X, ‖z‖ ≤ 1 → r < g z → toWeakSpace ℝ X z ∈ W

abbrev apep_H (n : ℕ) := EuclideanSpace ℝ (Fin (n + 1))
abbrev apep_X : Type := ↥(lp apep_H 1)

local instance : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩

/-- 单坐标上的单位向量在和空间中仍可用范数任意小的切片逼近。 -/
private theorem apep_small_slice (i : ℕ) (e : apep_H i) (he : ‖e‖ = 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : apep_X →L[ℝ] ℝ, g ≠ 0 ∧ ∃ r : ℝ,
      r < g (lp.single 1 i e) ∧
      ∀ z : apep_X, ‖z‖ ≤ 1 → r < g z → dist z (lp.single 1 i e) < ε := by
  let g : apep_X →L[ℝ] ℝ := (innerSL ℝ e).comp (lp.evalCLM ℝ apep_H 1 i)
  have hg (z : apep_X) : g z = inner ℝ e (z i) := rfl
  have hge : g (lp.single 1 i e) = 1 := by
    rw [hg, lp.single_apply_self, real_inner_self_eq_norm_sq, he, one_pow]
  let s := min ε 1
  let δ := s ^ 2 / 8
  have hs : 0 < s := lt_min hε zero_lt_one
  have h₁ : s ≤ 1 := min_le_right _ _
  have hd : 0 < δ := div_pos (pow_pos hs _) (by norm_num)
  have hds : δ < s / 2 := by
    dsimp [δ]
    nlinarith [mul_nonneg hs.le (sub_nonneg.mpr h₁)]
  refine ⟨g, ?_, 1 - δ, by rw [hge]; linarith, ?_⟩
  · intro h
    rw [h, zero_apply] at hge
    exact zero_ne_one hge
  intro z hz hr
  have hzi : ‖z i‖ ≤ 1 := (lp.norm_apply_le_norm one_ne_zero z i).trans hz
  have hinner : inner ℝ e (z i) ≤ ‖z i‖ := by
    simpa only [he, one_mul] using
      (le_abs_self (inner ℝ e (z i))).trans (abs_real_inner_le_norm e (z i))
  -- ℓ¹ 范数精确分解为第 i 坐标和其余坐标的范数之和。
  have ht : ‖z - lp.single 1 i (z i)‖ = ‖z‖ - ‖z i‖ := by
    simpa only [ENNReal.toReal_one, Real.rpow_one, Finset.sum_singleton] using
      lp.norm_compl_sum_single (p := 1) (by norm_num) z {i}
  rw [hg] at hr
  have hb : ‖z i - e‖ < s / 2 := by
    apply (sq_lt_sq₀ (norm_nonneg _) (by positivity)).1
    rw [norm_sub_sq_real, real_inner_comm e (z i), he]
    dsimp [δ] at hr
    have hsquare := (sq_le_sq₀ (norm_nonneg (z i)) zero_le_one).2 hzi
    nlinarith only [hr, hsquare]
  have hc : ‖z - lp.single 1 i (z i)‖ < s / 2 := by
    rw [ht]
    linarith only [hz, hinner, hds, hr]
  calc
    dist z (lp.single 1 i e) =
        ‖(z - lp.single 1 i (z i)) + lp.single 1 i (z i - e)‖ := by
      rw [dist_eq_norm, lp.single_sub, sub_add_sub_cancel]
    _ ≤ ‖z - lp.single 1 i (z i)‖ + ‖z i - e‖ := by
      simpa only [lp.norm_single (p := 1) zero_lt_one] using
        norm_add_le (z - lp.single 1 i (z i)) (lp.single 1 i (z i - e))
    _ < s := by linarith
    _ ≤ ε := min_le_left _ _

/-- 任意有限组弱检验都在某个单坐标单位向量上同时为零。 -/
private theorem apep_origin : apep_ball (0 : apep_X) := by
  classical
  refine ⟨by simp, ?_⟩
  intro W hW
  let F : WeakSpace ℝ apep_X → ((apep_X →L[ℝ] ℝ) → ℝ) := fun z f => f z
  change W ∈ @nhds _ (TopologicalSpace.induced F inferInstance) (toWeakSpace ℝ apep_X 0) at hW
  obtain ⟨U, hU, hUW⟩ := (mem_nhds_induced F _ W).1 hW
  rw [nhds_pi, Filter.mem_pi'] at hU
  obtain ⟨S, u, hu, hSU⟩ := hU
  -- 在比检验个数高一维的分量里取这些泛函共同核中的非零向量，再归一化。
  let i := S.card
  let J := lp.singleContinuousLinearMap ℝ apep_H 1 i
  let L : apep_H i →ₗ[ℝ] (↥S → ℝ) :=
    LinearMap.pi fun f => (f.1.comp J).toLinearMap
  have hdim : Module.finrank ℝ (↥S → ℝ) < Module.finrank ℝ (apep_H i) := by
    simpa only [Module.finrank_pi, Fintype.card_coe, finrank_euclideanSpace_fin, i]
      using Nat.lt_succ_self S.card
  obtain ⟨a, ha, hne⟩ := (LinearMap.ker L).ne_bot_iff.mp (LinearMap.ker_ne_bot_of_finrank_lt hdim)
  let e : apep_H i := ‖a‖⁻¹ • a
  have he : ‖e‖ = 1 := by
    change ‖(‖a‖⁻¹ : ℝ) • a‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg a)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]
  let v : apep_X := J e
  have hv (f : apep_X →L[ℝ] ℝ) (hf : f ∈ S) : f v = 0 := by
    have ha' : f (J a) = 0 := congrFun (LinearMap.mem_ker.mp ha) ⟨f, hf⟩
    simp [v, e, ha']
  have hN : (⋂ f ∈ S, f ⁻¹' u f) ∈ 𝓝 v := by
    refine (Filter.biInter_mem S.finite_toSet).2 fun f hf => ?_
    apply f.continuous.continuousAt.preimage_mem_nhds
    have h0 : F (toWeakSpace ℝ apep_X 0) f = 0 := f.map_zero
    rw [hv f hf, ← h0]
    exact hu f
  obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhds_iff.1 hN
  obtain ⟨g, hg, r, hvr, hsmall⟩ := apep_small_slice i e he hε
  have hveq : v = lp.single 1 i e := rfl
  refine ⟨g, hg, r, ⟨v, ?_, hveq ▸ hvr⟩, ?_⟩
  · rw [hveq, lp.norm_single zero_lt_one, he]
  intro z hz hr
  have hzv : z ∈ Metric.ball v ε := by
    rw [Metric.mem_ball, hveq]
    exact hsmall z hz hr
  apply hUW
  apply hSU
  intro f hf
  change f z ∈ u f
  exact mem_iInter₂.mp (hεsub hzv) f hf

/-- 在有限维欧氏分量里，半径为 1/2 的弱开球不含非空切片。 -/
private theorem apep_summand (n : ℕ) : ¬apep_ball (0 : apep_H n) := by
  intro h
  let T := toWeakSpace ℝ (apep_H n)
  have hc : Continuous (T.symm : WeakSpace ℝ (apep_H n) → apep_H n) := by
    change Continuous (WithLp.toLp 2 ∘ (fun z : WeakSpace ℝ (apep_H n) =>
      fun j : Fin (n + 1) => (T.symm z) j))
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
    exact WeakBilin.eval_continuous _ (PiLp.proj 2 (fun _ : Fin (n + 1) => ℝ) j)
  let W : Set (WeakSpace ℝ (apep_H n)) := {z | ‖T.symm z‖ < 1 / 2}
  have ho : IsOpen W := isOpen_lt hc.norm continuous_const
  obtain ⟨g, _, r, ⟨z, hz, hr⟩, hW⟩ :=
    h.2 W (ho.mem_nhds (by norm_num [W, T]))
  -- 每个非空切片都碰到单位球面。阈值非负时可沿半径放大，负时取一个符号。
  obtain ⟨u, hu, hru⟩ : ∃ u : apep_H n, ‖u‖ = 1 ∧ r < g u := by
    by_cases h₀ : 0 ≤ r
    · have hn : z ≠ 0 := by
        intro h
        rw [h, map_zero] at hr
        linarith
      have hp : 0 < ‖z‖ := norm_pos_iff.mpr hn
      refine ⟨‖z‖⁻¹ • z, ?_, ?_⟩
      · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hp.le),
          inv_mul_cancel₀ hp.ne']
      · rw [map_smul, smul_eq_mul, ← div_eq_inv_mul, lt_div_iff₀ hp]
        exact (mul_le_of_le_one_right h₀ hz).trans_lt hr
    · let e : apep_H n := EuclideanSpace.single 0 1
      have he : ‖e‖ = 1 := EuclideanSpace.orthonormal_single.norm_eq_one 0
      by_cases hn : 0 ≤ g e
      · exact ⟨e, he, lt_of_not_ge h₀ |>.trans_le hn⟩
      · exact ⟨-e, by simpa using he, by rw [map_neg]; linarith [lt_of_not_ge hn, lt_of_not_ge h₀]⟩
  have hu' : ‖u‖ < (1 : ℝ) / 2 := hW u hu.le hru
  linarith

/-- 问题 8.1 的反例：ℓ¹-和中的零是 APEP，但每个有限维分量中的零都不是。 -/
theorem apep_l1_origin_counterexample :
    apep_ball (0 : apep_X) ∧ ∀ n, ¬apep_ball (0 : apep_H n) :=
  ⟨apep_origin, apep_summand⟩

end Apep
