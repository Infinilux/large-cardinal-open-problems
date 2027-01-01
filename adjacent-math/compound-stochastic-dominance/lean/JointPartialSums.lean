module

public import Mathlib.Probability.Distributions.Pareto
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic.Linarith

/-!
# 排序部分和的联合随机占优反例

纸面证明见 `../paper/JointPartialSumCounterexample.md`。
用等权 Pareto(1,1)、Pareto(256,1) 混合及其乘积概率测度。
-/

public section

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace CompoundStochasticDominance

local notation "P[" a "]" => paretoMeasure a 1

private theorem csd_pareto_prob {a : ℝ} (ha : 0 < a) :
    IsProbabilityMeasure (P[a]) := isProbabilityMeasure_paretoMeasure ha zero_lt_one

local instance : IsProbabilityMeasure (P[1]) := csd_pareto_prob zero_lt_one
local instance : IsProbabilityMeasure (P[256]) := csd_pareto_prob (by norm_num)

/-- Pareto 分布在尺度以上的支撑具有全概率。 -/
private theorem csd_support {a : ℝ} (ha : 0 < a) : (P[a]).real (Ici a) = 1 := by
  have := csd_pareto_prob ha
  have h : (P[a]).real (Iio a) = 0 := by
    rw [measureReal_def, paretoMeasure, withDensity_apply _ measurableSet_Iio,
      lintegral_paretoPDF_of_le le_rfl, ENNReal.toReal_zero]
  simpa only [compl_Iio, h, sub_zero] using
    (probReal_compl_eq_one_sub (μ := P[a]) (s := Iio a) measurableSet_Iio)

/-- 形状参数为 1 的 Pareto 尾概率由 Mathlib 的密度积分直接算出。 -/
private theorem csd_tail {a x : ℝ} (ha : 0 < a) (hx : a ≤ x) :
    (P[a]).real (Ioi x) = a / x := by
  have hp : 0 < x := ha.trans_le hx
  rw [measureReal_def, paretoMeasure, withDensity_apply _ measurableSet_Ioi]
  have h : ∫⁻ y in Ioi x, paretoPDF a 1 y =
      ∫⁻ y in Ioi x, ENNReal.ofReal (a * y ^ (-2 : ℝ)) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
    rw [paretoPDF_of_le (hx.trans (le_of_lt hy))]
    norm_num
  rw [h, ← integral_eq_lintegral_of_nonneg_ae]
  · rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hp]
    norm_num [Real.rpow_neg_one, div_eq_mul_inv]
  · rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioi]
    exact ae_of_all _ fun y hy => by
      change 0 ≤ a * y ^ (-2 : ℝ)
      positivity [hp.trans (show x < y from hy)]
  · fun_prop

private theorem csd_tail_inv {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    (P[a]).real (Ioi (1 / t)) = min (a * t) 1 := by
  have := csd_pareto_prob ha
  by_cases h : a ≤ 1 / t
  · rw [csd_tail ha h, min_eq_left ((le_div_iff₀ ht).1 h)]
    simp [div_eq_mul_inv]
  · have hl : 1 < a * t := (div_lt_iff₀ ht).1 (lt_of_not_ge h)
    rw [min_eq_right hl.le]
    refine le_antisymm measureReal_le_one ?_
    calc
      1 = (P[a]).real (Ici a) := (csd_support ha).symm
      _ ≤ _ := measureReal_mono (μ := P[a]) (s₂ := Ioi (1 / t))
        fun y hy => (lt_of_not_ge h).trans_le hy

/-- 等权混合的实际概率测度；乘积测度即两个独立同分布风险的联合律。 -/
@[expose] noncomputable def csd_mix : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • (P[1] + P[256])

theorem csd_mix_prob : IsProbabilityMeasure csd_mix := by
  constructor
  simp [csd_mix, smul_apply, add_apply, measure_univ]
  rw [← two_mul, ENNReal.mul_inv_cancel] <;> norm_num

attribute [local instance] csd_mix_prob

theorem csd_mix_positive : csd_mix.real (Ioi 0) = 1 := by
  have h₁ : (P[1]).real (Ioi 0) = 1 := by
    refine le_antisymm measureReal_le_one ?_
    calc
      1 = (P[1]).real (Ici 1) := (csd_support zero_lt_one).symm
      _ ≤ _ := measureReal_mono (μ := P[1]) (s₂ := Ioi 0) fun x hx => zero_lt_one.trans_le hx
  have h₂ : (P[256]).real (Ioi 0) = 1 := by
    refine le_antisymm measureReal_le_one ?_
    calc
      1 = (P[256]).real (Ici 256) := (csd_support (by norm_num)).symm
      _ ≤ _ := measureReal_mono (μ := P[256]) (s₂ := Ioi 0) fun x hx => (by norm_num : (0 : ℝ) < 256).trans_le hx
  rw [csd_mix, measureReal_ennreal_smul_apply, measureReal_add_apply, h₁, h₂]
  norm_num

/-- 密度的第一矩在 (1,∞) 上成为不可积的 x ↦ x⁻¹。 -/
theorem csd_mix_mean : (∫⁻ x, ENNReal.ofReal x ∂csd_mix) = ∞ := by
  have h : (∫⁻ x in Ioi (1 : ℝ), ENNReal.ofReal (x⁻¹)) = ∞ := by
    by_contra hn
    have hnn : 0 ≤ᵐ[volume.restrict (Ioi (1 : ℝ))] fun x => x⁻¹ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact inv_nonneg.mpr (zero_le_one.trans (le_of_lt hx))
    exact not_integrableOn_Ioi_inv
      ((lintegral_ofReal_ne_top_iff_integrable (by fun_prop) hnn).mp hn)
  have h₁ : (∫⁻ x, ENNReal.ofReal x ∂P[1]) = ∞ := by
    have hpdf : Measurable (paretoPDF 1 1) := (measurable_paretoPDFReal 1 1).ennreal_ofReal
    rw [paretoMeasure, lintegral_withDensity_eq_lintegral_mul volume hpdf
      (g := fun x : ℝ => ENNReal.ofReal x) (by fun_prop)]
    apply top_unique
    rw [← h]
    refine le_trans ?_ (setLIntegral_le_lintegral (Ioi (1 : ℝ)) _)
    apply le_of_eq
    refine setLIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
    have hp : 0 < y := zero_lt_one.trans hy
    rw [Pi.mul_apply, paretoPDF_of_le (le_of_lt hy)]
    norm_num only [Real.one_rpow, one_mul]
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hp.le _)]
    congr 1
    calc
      y⁻¹ = y ^ (-1 : ℝ) := (Real.rpow_neg_one y).symm
      _ = y ^ (-2 : ℝ) * y ^ (1 : ℝ) := by rw [← Real.rpow_add hp]; norm_num
      _ = _ := by rw [Real.rpow_one]
  rw [csd_mix, lintegral_smul_measure, lintegral_add_measure, h₁]
  simp [smul_eq_mul, ENNReal.mul_top]

/-- H 类的倒数变换生存函数是两个分段线性凹函数的等权和。 -/
theorem csd_mix_H : ConcaveOn ℝ (Ioi (0 : ℝ)) (fun t => csd_mix.real (Ioi (1 / t))) := by
  have hm (a : ℝ) :
      ConcaveOn ℝ (Ioi (0 : ℝ)) (fun t => min (a * t) 1) := by
    refine ⟨convex_Ioi _, fun x hx y hy r s hr hs hrs => ?_⟩
    change r * min (a * x) 1 + s * min (a * y) 1 ≤ min (a*(r * x + s * y)) 1
    apply le_min
    · nlinarith only [mul_le_mul_of_nonneg_left (min_le_left (a * x) 1) hr,
        mul_le_mul_of_nonneg_left (min_le_left (a * y) 1) hs]
    · linarith only [mul_le_mul_of_nonneg_left (min_le_right (a * x) 1) hr,
        mul_le_mul_of_nonneg_left (min_le_right (a * y) 1) hs, hrs]
  refine (ConcaveOn.smul (c := (1 / 2 : ℝ)) (by norm_num) ((hm 1).add (hm 256))).congr ?_
  intro t ht
  change (1 / 2 : ℝ) * (min (1 * t) 1 + min (256 * t) 1) = csd_mix.real (Ioi (1 / t))
  rw [csd_mix, measureReal_ennreal_smul_apply, measureReal_add_apply, csd_tail_inv zero_lt_one ht,
    csd_tail_inv (by norm_num : (0 : ℝ) < 256) ht]
  norm_num

/-- 权重 l<1 / 2 时，由较小权重开始的两个排序部分和。 -/
@[expose] noncomputable def csd_partial (l : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (l * p.1, l * p.1 + (1 - l) * p.2)

/-- 联合通常随机序：对所有可测上集比较两个联合律的概率。 -/
@[expose] def csd_jointLE (μ : Measure ℝ) (η θ : ℝ) : Prop :=
  ∀ U : Set (ℝ × ℝ), MeasurableSet U → IsUpperSet U →
    (μ.prod μ).real (csd_partial η ⁻¹' U) ≤ (μ.prod μ).real (csd_partial θ ⁻¹' U)

private def csd_U : Set (ℝ × ℝ) := {p | 32 < p.1 ∨ 192 < p.2}
private noncomputable def csd_event (l : ℝ) : Set (ℝ × ℝ) := csd_partial l ⁻¹' csd_U

private theorem csd_U_upper : IsUpperSet csd_U := by
  intro p q hp h
  exact h.elim (fun h₁ => Or.inl (h₁.trans_le hp.1)) (fun h₂ => Or.inr (h₂.trans_le hp.2))

private theorem csd_U_meas : MeasurableSet csd_U :=
  (measurableSet_lt measurable_const measurable_fst).union
    (measurableSet_lt measurable_const measurable_snd)

private theorem csd_event_meas (l : ℝ) : MeasurableSet (csd_event l) :=
  (show Measurable (csd_partial l) by unfold csd_partial; fun_prop) csd_U_meas

/-- 混合乘积按四种独立的标签组合展开，每种权重为 1 / 4。 -/
private theorem csd_four (s : Set (ℝ × ℝ)) :
    (csd_mix.prod csd_mix).real s =
    ((P[1]).prod (P[1])).real s / 4 + ((P[1]).prod (P[256])).real s / 4 +
      ((P[256]).prod (P[1])).real s / 4 + ((P[256]).prod (P[256])).real s / 4 := by
  rw [csd_mix, Measure.prod_smul_left, Measure.prod_smul_right,
    Measure.add_prod, Measure.prod_add, Measure.prod_add]
  simp only [measureReal_ennreal_smul_apply]
  rw [measureReal_add_apply, measureReal_add_apply, measureReal_add_apply]
  norm_num
  ring

-- η=1 / 4：有任一高尺度标签就进入上集。
private theorem csd_low_weight_full {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : (a = 256 ∧ 1 ≤ b) ∨ (b = 256 ∧ 1 ≤ a)) :
    ((P[a]).prod (P[b])).real (csd_event (1 / 4)) = 1 := by
  have := csd_pareto_prob ha
  have := csd_pareto_prob hb
  have hr : ((P[a]).prod (P[b])).real (Ici a ×ˢ Ici b) = 1 := by
    rw [measureReal_prod_prod, csd_support ha, csd_support hb, one_mul]
  refine le_antisymm measureReal_le_one ?_
  calc
    1 = ((P[a]).prod (P[b])).real (Ici a ×ˢ Ici b) := hr.symm
    _ ≤ _ := by
      refine measureReal_mono ?_ (measure_ne_top _ _)
      rintro ⟨x, y⟩ ⟨hx, hy⟩
      change a ≤ x at hx
      change b ≤ y at hy
      change 32 < (1 / 4 : ℝ)*x ∨ 192 < (1 / 4 : ℝ)*x + (1-1 / 4)*y
      rcases h with ⟨rfl, hb⟩ | ⟨rfl, ha⟩
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)

private theorem csd_eta_bound :
    (3 / 4 : ℝ) ≤ (csd_mix.prod csd_mix).real (csd_event (1 / 4)) := by
  rw [csd_four,
    csd_low_weight_full (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 256) (Or.inr (by norm_num)),
    csd_low_weight_full (by norm_num : (0 : ℝ) < 256) (by norm_num : (0 : ℝ) < 1) (Or.inl (by norm_num)),
    csd_low_weight_full (by norm_num : (0 : ℝ) < 256) (by norm_num : (0 : ℝ) < 256) (Or.inl (by norm_num))]
  linarith [measureReal_nonneg (μ := (P[1]).prod (P[1])) (s := csd_event (1 / 4))]

-- θ=1 / 3、低-高标签：矩形 x≤16,y≤272 全部落在事件的补集中。
private theorem csd_theta_LH :
    ((P[1]).prod (P[256])).real (csd_event (1 / 3)) ≤ 1 - (1-(1 : ℝ)/16)/17 := by
  have h₁ : (P[1]).real (Iic 16) = 1-1 / 16 := by
    simpa only [compl_Ioi, csd_tail (by norm_num : (0 : ℝ)<1) (by norm_num : (1 : ℝ)≤16)] using
      probReal_compl_eq_one_sub (μ := P[1]) (s := Ioi 16) measurableSet_Ioi
  have h₂ : (P[256]).real (Iic 272) = 1 / 17 := by
    have h := probReal_compl_eq_one_sub (μ := P[256]) (s := Ioi 272) measurableSet_Ioi
    rw [compl_Ioi, csd_tail (by norm_num : (0 : ℝ)<256) (by norm_num : (256 : ℝ)≤272)] at h
    linarith
  have h : Iic (16 : ℝ) ×ˢ Iic (272 : ℝ) ⊆ (csd_event (1 / 3))ᶜ := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    change ¬ (32 < (1 / 3:ℝ)*x ∨ 192 < (1 / 3:ℝ)*x + (1-1 / 3)*y)
    change x ≤ 16 at hx
    change y ≤ 272 at hy
    push Not
    constructor <;> linarith
  have hle := measureReal_mono (μ := (P[1]).prod (P[256])) h
  rw [measureReal_prod_prod, h₁, h₂, probReal_compl_eq_one_sub (csd_event_meas _)] at hle
  linarith

-- θ=1 / 3、低-低标签：把联合事件包含在三个单坐标尾事件之并中。
private theorem csd_theta_LL :
    ((P[1]).prod (P[1])).real (csd_event (1 / 3)) ≤ (1 : ℝ)/48 := by
  let ν := (P[1]).prod (P[1])
  let A : Set (ℝ×ℝ) := Ioi 96 ×ˢ univ
  let B : Set (ℝ×ℝ) := Ioi 192 ×ˢ univ
  let C : Set (ℝ×ℝ) := univ ×ˢ Ioi 192
  have h : csd_event (1 / 3) ⊆ A ∪ B ∪ C := by
    rintro ⟨x, y⟩ h
    change 32 < (1 / 3:ℝ)*x ∨ 192 < (1 / 3:ℝ)*x + (1-1 / 3)*y at h
    simp only [A,B,C,Set.mem_union,Set.mem_prod,Set.mem_Ioi,Set.mem_univ,and_true,true_and]
    rcases h with h | h
    · exact Or.inl (Or.inl (by linarith))
    · by_cases hb : 192 < x
      · exact Or.inl (Or.inr hb)
      · exact Or.inr (by linarith [le_of_not_gt hb])
  have hA : ν.real A = 1 / 96 := by
    simp [ν, A, csd_tail (by norm_num : (0 : ℝ)<1) (by norm_num : (1 : ℝ)≤96)]
  have hB : ν.real B = 1 / 192 := by
    simp [ν, B, csd_tail (by norm_num : (0 : ℝ)<1) (by norm_num : (1 : ℝ)≤192)]
  have hC : ν.real C = 1 / 192 := by
    simp [ν, C, csd_tail (by norm_num : (0 : ℝ)<1) (by norm_num : (1 : ℝ)≤192)]
  calc
    ν.real (csd_event (1 / 3)) ≤ ν.real (A ∪ B ∪ C) := measureReal_mono h
    _ ≤ ν.real (A ∪ B) + ν.real C := measureReal_union_le _ _
    _ ≤ (ν.real A + ν.real B) + ν.real C := by linarith [measureReal_union_le (μ := ν) A B]
    _ = 1 / 48 := by rw [hA, hB, hC]; norm_num

private theorem csd_theta_bound :
    (csd_mix.prod csd_mix).real (csd_event (1 / 3)) < (3 / 4 : ℝ) := by
  rw [csd_four]
  have h₁ := csd_theta_LL
  have h₂ := csd_theta_LH
  have h₃ : ((P[256]).prod (P[1])).real (csd_event (1 / 3)) ≤ 1 := measureReal_le_one
  have h₄ : ((P[256]).prod (P[256])).real (csd_event (1 / 3)) ≤ 1 := measureReal_le_one
  linarith

/-- §6 Eq. (6.2) 的反例：两个正的独立同分布 H 类风险，
更均匀的权重却使某个联合上集的概率严格下降。 -/
theorem csd_joint_counterexample :
    IsProbabilityMeasure csd_mix ∧ csd_mix.real (Ioi 0) = 1 ∧
    ConcaveOn ℝ (Ioi (0 : ℝ)) (fun t => csd_mix.real (Ioi (1 / t))) ∧
    (∫⁻ x, ENNReal.ofReal x ∂csd_mix) = ∞ ∧
    ¬ csd_jointLE csd_mix (1 / 4) (1 / 3) := by
  refine ⟨csd_mix_prob, csd_mix_positive, csd_mix_H, csd_mix_mean, ?_⟩
  intro h
  exact (not_le.mpr (csd_theta_bound.trans_le csd_eta_bound)) (h csd_U csd_U_meas csd_U_upper)

end CompoundStochasticDominance
