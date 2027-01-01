module

public import ApepL1
public import Mathlib.Analysis.Normed.Lp.lpHolder
import Mathlib.Tactic.Linarith

/-!
# ℓ¹-和的原点 APEP 判据

实现纸稿 `L1SumOriginCounterexample.md` 附录中的精确充要条件（任意指标集的实赋范空间）。
-/

public section

open Set Filter BigOperators
open scoped Topology ENNReal

namespace Apep

/-- 给定有限个泛函，单位球的某个非空切片完全落在原点的检验条带中。 -/
@[expose] def apep_slice_tests {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} (f : Fin m → E →L[ℝ] ℝ) (ε : ℝ) : Prop :=
  ∃ g : E →L[ℝ] ℝ, g ≠ 0 ∧ ∃ r : ℝ,
    (∃ z : E, ‖z‖ ≤ 1 ∧ r < g z) ∧
    ∀ z : E, ‖z‖ ≤ 1 → r < g z → ∀ j, |f j z| < ε

/-- 纸稿中的局部性质 P_i(m,ε)：对所有单位球内的 m 元泛函组都成立。 -/
@[expose] def apep_local (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ℕ) (ε : ℝ) : Prop :=
  ∀ f : Fin m → E →L[ℝ] ℝ, (∀ j, ‖f j‖ ≤ 1) → apep_slice_tests f ε

/-- 弱邻域可由有限组归一化泛函及一个共同容差控制。 -/
theorem apep_zero_iff_tests (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    apep_ball (0 : E) ↔ ∀ m ε, 0 < ε → apep_local E m ε := by
  rw [apep_ball]
  classical
  constructor
  · intro h m ε hε f _
    let T := toWeakSpace ℝ E
    let W : Set (WeakSpace ℝ E) :=
      ⋂ j, {z | |f j (T.symm z)| < ε}
    have hW : W ∈ 𝓝 (T 0) := by
      refine Filter.iInter_mem.2 fun j => ?_
      have hc : Continuous (fun z : WeakSpace ℝ E => |f j (T.symm z)|) :=
        (WeakBilin.eval_continuous (topDualPairing ℝ E).flip (f j)).abs
      apply (isOpen_lt hc continuous_const).mem_nhds
      change |f j 0| < ε
      simpa using hε
    obtain ⟨g, hg, r, he, h⟩ := h.2 W hW
    refine ⟨g, hg, r, he, fun z hz hr j => ?_⟩
    exact mem_iInter.mp (h z hz hr) j
  · intro h
    refine ⟨by simp, ?_⟩
    intro W hW
    let F : WeakSpace ℝ E → ((E →L[ℝ] ℝ) → ℝ) := fun z f => f z
    change W ∈ @nhds _ (TopologicalSpace.induced F inferInstance) (toWeakSpace ℝ E 0) at hW
    obtain ⟨U, hU, hUW⟩ := (mem_nhds_induced F _ W).1 hW
    rw [nhds_pi, Filter.mem_pi'] at hU
    obtain ⟨S, u, hu, hSU⟩ := hU
    have hV : (⋂ f ∈ S, u f) ∈ 𝓝 (0 : ℝ) := by
      refine (Filter.biInter_mem S.finite_toSet).2 fun f _ => ?_
      have h0 : F (toWeakSpace ℝ E 0) f = 0 := f.map_zero
      rw [← h0]
      exact hu f
    obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.1 hV
    let K := 1 + ∑ f ∈ S, ‖f‖
    have hK : 0 < K := by
      exact add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun f _ => norm_nonneg f)
    let e := Fintype.equivFin (↥S)
    let f (j : Fin (Fintype.card (↥S))) : E →L[ℝ] ℝ := K⁻¹ • (e.symm j).val
    have hf (j : Fin (Fintype.card (↥S))) : ‖f j‖ ≤ 1 := by
      have hj : ‖(e.symm j).val‖ ≤ ∑ l ∈ S, ‖l‖ :=
        Finset.single_le_sum (fun l _ => norm_nonneg l) (e.symm j).property
      change ‖(K⁻¹ : ℝ) • (e.symm j).val‖ ≤ 1
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hK.le),
        ← div_eq_inv_mul, div_le_iff₀ hK]
      dsimp [K]
      linarith
    obtain ⟨g, hg, r, he, h'⟩ := h _ (δ / K) (div_pos hδ hK) f hf
    refine ⟨g, hg, r, he, fun z hz hr => ?_⟩
    apply hUW
    apply hSU
    intro l hl
    change l z ∈ u l
    have h'j := h' z hz hr (e ⟨l, hl⟩)
    have hb : |((K⁻¹ : ℝ) • l) z| < δ / K := by simpa [f] using h'j
    rw [smul_apply, smul_eq_mul, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr hK.le), ← div_eq_inv_mul, div_lt_div_iff_of_pos_right hK] at hb
    have hz' : l z ∈ Metric.ball (0 : ℝ) δ := by
      simpa [Metric.mem_ball, Real.dist_eq] using hb
    exact mem_iInter₂.mp (hδsub hz') l hl

variable {ι : Type*} (E : ι → Type*) [∀ i, NormedAddCommGroup (E i)]
  [∀ i, NormedSpace ℝ (E i)]

local instance : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩

local notation "L₁" => lp E 1
local notation "J" => lp.singleContinuousLinearMap ℝ E 1

/-- 实泛函的范数上确界可用单位球内的正值任意逼近。 -/
private theorem apep_real_near_norm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (g : V →L[ℝ] ℝ) {r : ℝ} (hr : r < ‖g‖) :
    ∃ x, ‖x‖ ≤ 1 ∧ r < g x := by
  obtain ⟨x, hx, h⟩ := g.exists_lt_apply_of_lt_opNorm hr
  rw [Real.norm_eq_abs] at h
  by_cases h₀ : 0 ≤ g x
  · exact ⟨x, hx.le, abs_of_nonneg h₀ ▸ h⟩
  · exact ⟨-x, by simpa using hx.le, by rwa [map_neg, ← abs_of_nonpos (le_of_not_ge h₀)]⟩

/-- ℓ¹ 对偶的范数由单坐标的限制决定。 -/
private theorem apep_opNorm_of_restrictions [DecidableEq ι] (g : L₁ →L[ℝ] ℝ)
    {r : ℝ} (hr : 0 ≤ r) (h : ∀ i, ‖g.comp (J i)‖ ≤ r) : ‖g‖ ≤ r := by
  apply ContinuousLinearMap.opNorm_le_bound _ hr
  intro z
  have hs : HasSum (fun i => ‖z i‖) ‖z‖ := by
    simpa only [ENNReal.toReal_one, Real.rpow_one] using lp.hasSum_norm (p := 1) (by norm_num) z
  apply (g.hasSum (lp.hasSum_single ENNReal.one_ne_top z)).norm_le_of_bounded (hs.mul_left r)
  intro i
  exact (g.comp (J i)).le_of_opNorm_le (h i) (z i)

/-- 任意一致有界的局部泛函组可在整个 ℓ¹ 空间上求和。 -/
private theorem apep_assemble [DecidableEq ι] (f : (i : ι) → E i →L[ℝ] ℝ)
    (hf : ∀ i, ‖f i‖ ≤ 1) :
    ∃ G : L₁ →L[ℝ] ℝ, ‖G‖ ≤ 1 ∧ ∀ i x, G (J i x) = f i x := by
  classical
  let T := lp.mapCLM 1 f zero_le_one hf
  let G := (lp.tsumCLM ℝ ι ℝ).comp T
  refine ⟨G, ?_, fun i x => ?_⟩
  · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    exact (mul_le_mul_of_nonneg_right lp.norm_tsumCLM_le (norm_nonneg T)).trans
      (by simpa only [one_mul] using lp.norm_mapCLM_le 1 f _ hf)
  · change (∑' k, f k (lp.single 1 i x k)) = f i x
    rw [tsum_eq_single i]
    · rw [lp.single_apply_self]
    · intro k hk
      rw [lp.single_apply_ne _ _ _ hk, map_zero]

/-- 允许零个检验时的完整局部判据；分量可以依赖检验个数和容差。 -/
private theorem apep_l1_local_all_iff :
    apep_ball (0 : L₁) ↔ ∀ m ε, 0 < ε → ∃ i, apep_local (E i) m ε := by
  classical
  rw [apep_zero_iff_tests]
  constructor
  · intro h m ε hε
    by_contra hn
    have hf : ∀ i, ∃ f : Fin m → E i →L[ℝ] ℝ,
        (∀ j, ‖f j‖ ≤ 1) ∧ ¬ apep_slice_tests f ε := by
      intro i
      have hi : ¬ apep_local (E i) m ε := fun hi => hn ⟨i, hi⟩
      simpa only [apep_local, not_forall, not_imp, exists_prop] using hi
    choose f hf hfail using hf
    choose G hG hGJ using fun j : Fin m => apep_assemble E (fun i => f i j) fun i => hf i j
    obtain ⟨g, hg, r, ⟨z, hz, hr⟩, h'⟩ := h m ε hε G hG
    have hrg : r < ‖g‖ := hr.trans_le ((le_abs_self _).trans (g.unit_le_opNorm z hz))
    have hpos : 0 < ‖g‖ := norm_pos_iff.mpr hg
    -- 截取范数大于阈值的单坐标限制，得到一个违背 hfail 的局部切片。
    have hex : ∃ i, max r 0 < ‖g.comp (J i)‖ := by
      by_contra! hle
      exact (not_le.mpr (max_lt hrg hpos)) (apep_opNorm_of_restrictions E g (le_max_right _ _) hle)
    obtain ⟨i, hi⟩ := hex
    let q := g.comp (J i)
    have hq : q ≠ 0 := norm_pos_iff.mp ((le_max_right r 0).trans_lt hi)
    obtain ⟨x, hx, hxq⟩ := apep_real_near_norm q ((le_max_left r 0).trans_lt hi)
    apply hfail i
    refine ⟨q, hq, r, ⟨x, hx, hxq⟩, fun y hy hry j => ?_⟩
    have hJy : ‖J i y‖ ≤ 1 := by simpa only [lp.singleContinuousLinearMap_apply, lp.norm_single zero_lt_one] using hy
    rw [← hGJ j i y]
    exact h' (J i y) hJy hry j
  · intro h m ε hε f hf
    obtain ⟨i, hi⟩ := h m (ε / 2) (by positivity)
    let q (j : Fin m) := (f j).comp (J i)
    have hq (j : Fin m) : ‖q j‖ ≤ 1 := by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro x
      apply ((f j).le_of_opNorm_le (hf j) (J i x)).trans_eq
      simp only [lp.singleContinuousLinearMap_apply, lp.norm_single zero_lt_one, one_mul]
    obtain ⟨g, hg, r, ⟨z, hz, hr⟩, h'⟩ := hi q hq
    let t := max r (‖g‖ * (1 - ε / 2))
    have hpos : 0 < ‖g‖ := norm_pos_iff.mpr hg
    have ht : t < ‖g‖ := by
      apply max_lt (hr.trans_le ((le_abs_self _).trans (g.unit_le_opNorm z hz)))
      exact mul_lt_of_lt_one_right hpos (by linarith)
    obtain ⟨x, hx, hxt⟩ := apep_real_near_norm g ht
    let P := g.comp (lp.evalCLM ℝ E 1 i)
    have hPJ (y : E i) : P (J i y) = g y := congrArg g (lp.single_apply_self 1 i y)
    have hPn : P ≠ 0 := by
      intro hP
      apply hg
      ext y
      rw [← hPJ, hP, zero_apply, zero_apply]
    refine ⟨P, hPn, t, ⟨J i x, ?_, by rwa [hPJ]⟩, fun y hy hty j => ?_⟩
    · simpa only [lp.singleContinuousLinearMap_apply, lp.norm_single zero_lt_one] using hx
    -- 收缩切片至范数上确界的 ε/2 邻域，使其余所有坐标的范数和足够小。
    have hyi : ‖y i‖ ≤ 1 := (lp.norm_apply_le_norm one_ne_zero y i).trans hy
    have hgy : t < g (y i) := hty
    have hyi' : 1 - ε / 2 < ‖y i‖ := by
      apply (mul_lt_mul_iff_right₀ hpos).mp
      exact (le_max_right r _).trans_lt (hgy.trans_le ((le_abs_self _).trans (g.le_opNorm (y i))))
    have hyoff : ‖y - J i (y i)‖ < ε / 2 := by
      have hzoff : ‖y - J i (y i)‖ = ‖y‖ - ‖y i‖ := by
        simpa only [ENNReal.toReal_one, Real.rpow_one, Finset.sum_singleton,
          lp.singleContinuousLinearMap_apply] using lp.norm_compl_sum_single (p := 1) (by norm_num) y {i}
      rw [hzoff]
      linarith
    have hlocal : |f j (J i (y i))| < ε / 2 := h' (y i) hyi ((le_max_left r _).trans_lt hgy) j
    calc
      |f j y| = |f j (J i (y i)) + f j (y - J i (y i))| := by
        rw [← map_add, add_comm (J i (y i)) (y - J i (y i)), sub_add_cancel]
      _ ≤ |f j (J i (y i))| + |f j (y - J i (y i))| := abs_add_le _ _
      _ < ε := by
        have htail := (f j).le_of_opNorm_le (hf j) (y - J i (y i))
        rw [one_mul, Real.norm_eq_abs] at htail
        linarith

/-- 纸稿附录的判据：检验个数 m 为正整数，无需某个固定分量本身具有 APEP。 -/
theorem apep_l1_local_iff :
    apep_ball (0 : L₁) ↔ ∀ m, 0 < m → ∀ ε, 0 < ε → ∃ i, apep_local (E i) m ε := by
  rw [apep_l1_local_all_iff]
  constructor
  · exact fun h m _ ε hε => h m ε hε
  · intro h m ε hε
    by_cases hm : m = 0
    · subst m
      obtain ⟨i, hi⟩ := h 1 Nat.zero_lt_one ε hε
      refine ⟨i, fun f _ => ?_⟩
      obtain ⟨g, hg, r, he, _⟩ := hi (fun _ => 0) (by simp)
      exact ⟨g, hg, r, he, fun _ _ _ j => Fin.elim0 j⟩
    · exact h m (Nat.pos_of_ne_zero hm) ε hε

end Apep
