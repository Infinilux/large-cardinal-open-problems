import CauchyChar
import TverbergComposition
import TverbergBlockProbability
import TverbergTolerance
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# 交替 Tverberg：常数 24（原文改进版）

原文结论：c₀(d,r) ≤ 24dr，容忍版 c_t(d,r) ≤ rt + 24dr；且对任意有序
rainbow 块（块内颜色顺序任意、块间可有额外点）成立。本文件按原文路线
形式化：独立标准 Cauchy 变量、L = 6/π、只对负坐标加个体阈值的事件
E_j、Cauchy 稳定性给出块内变号概率 > 1/24。128 版被 24 版蕴含，
不再单独陈述。已有 32 版（有限网格法）在 Tverberg32.lean，本文件是
其加强。分离、几何计数、容忍化复用已有模块。
-/

namespace AlternatingTverberg

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

/-- 阈值 L = 6/π，使 2/(πL) = 1/3。 -/
noncomputable def atv_L : ℝ := 6 / Real.pi

theorem atv_L_pos : 0 < atv_L := by
  unfold atv_L
  positivity

theorem atv_two_div_pi_L : 2 / (Real.pi * atv_L) = 1 / 3 := by
  unfold atv_L
  field_simp
  ring

/-- Fin n 上独立标准 Cauchy 的乘积测度。 -/
noncomputable def cauchyPi (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ => cauchyStd

instance (n : ℕ) : IsProbabilityMeasure (cauchyPi n) := by
  unfold cauchyPi
  infer_instance

/-- 线性组合的分布是尺度为系数绝对值和的 Cauchy（稳定性）。 -/
theorem map_sum_cauchyPi {n : ℕ} (a : Fin n → ℝ) :
    (cauchyPi n).map (fun Y => ∑ k, Y k * a k) =
      cauchyMeasure 0 ⟨∑ k, |a k|, Finset.sum_nonneg fun k _ => abs_nonneg _⟩ := by
  haveI : IsProbabilityMeasure ((cauchyPi n).map (fun Y => ∑ k, Y k * a k)) := by
    constructor
    rw [Measure.map_apply (by measurability) MeasurableSet.univ]
    simp
  haveI := ProbabilityTheory.instIsProbabilityMeasure_cauchyMeasure 0
    ⟨∑ k, |a k|, Finset.sum_nonneg fun k _ => abs_nonneg _⟩
  apply Measure.ext_of_charFun
  funext t
  have hsum : (fun Y : Fin n → ℝ => ∑ k, Y k * a k) = ∑ k, fun Y => Y k * a k := by
    funext Y
    simp [Finset.sum_apply]
  rw [hsum]
  have hindep : iIndepFun (fun k (Y : Fin n → ℝ) => Y k * a k) (cauchyPi n) :=
    iIndepFun_pi (μ := fun _ : Fin n => cauchyStd)
      (X := fun k x => x * a k) (fun k => (measurable_id.mul_const _).aemeasurable)
  rw [hindep.charFun_map_sum_eq_prod
    (fun k => ((measurable_pi_apply k).mul_const _).aemeasurable),
    Finset.prod_apply,
    charFun_cauchyMeasure_zero
      ⟨∑ k, |a k|, Finset.sum_nonneg fun k _ => abs_nonneg _⟩ t]
  have hRHS : Complex.exp (-(((⟨∑ k, |a k|,
        Finset.sum_nonneg fun k _ => abs_nonneg _⟩ : ℝ≥0) : ℝ) : ℂ) * ((|t| : ℝ) : ℂ)) =
      ∏ k, ((Real.exp (-|t * a k|) : ℝ) : ℂ) := by
    have h1 : (-(((⟨∑ k, |a k|,
        Finset.sum_nonneg fun k _ => abs_nonneg _⟩ : ℝ≥0) : ℝ) : ℂ) * ((|t| : ℝ) : ℂ)) =
        (((-(∑ k, |a k|)) * |t| : ℝ) : ℂ) := by
      push_cast
      ring
    rw [h1, ← Complex.ofReal_exp, ← Complex.ofReal_prod, ← Real.exp_sum]
    congr 2
    show (-(∑ k, |a k|)) * |t| = ∑ k, -|t * a k|
    rw [neg_mul, Finset.sum_mul, Finset.sum_neg_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    rw [abs_mul, mul_comm]
  refine Eq.trans ?_ hRHS.symm
  apply Finset.prod_congr rfl
  intro k _
  have hcoord : (cauchyPi n).map (fun Y : Fin n → ℝ => Y k * a k) =
      cauchyStd.map (· * a k) := by
    have h := (measurePreserving_eval (fun _ : Fin n => cauchyStd) k).map_eq
    calc (cauchyPi n).map (fun Y : Fin n → ℝ => Y k * a k)
        = ((cauchyPi n).map (fun Y : Fin n → ℝ => Y k)).map (· * a k) :=
          (Measure.map_map (measurable_id.mul_const _)
            (measurable_pi_apply k)).symm
      _ = cauchyStd.map (· * a k) := congrArg (Measure.map (· * a k)) h
  have hmul : (· * a k) = (a k * ·) := funext fun x => mul_comm x _
  rw [hcoord, hmul, charFun_map_mul]
  unfold cauchyStd
  rw [charFun_cauchyMeasure_zero, Complex.ofReal_exp]
  congr 1
  push_cast
  simp [abs_mul, mul_comm]

/-- 线性组合的尾界：P(|Σ a_k Y_k| ≥ L) ≤ (Σ|a_k|)/3。 -/
theorem cauchyPi_sum_tail_le {n : ℕ} (a : Fin n → ℝ) :
    ((cauchyPi n) {Y | atv_L ≤ |∑ k, Y k * a k|}).toReal ≤ (∑ k, |a k|) / 3 := by
  have hmeas : MeasurableSet {x : ℝ | atv_L ≤ |x|} := by measurability
  have hpre : {Y : Fin n → ℝ | atv_L ≤ |∑ k, Y k * a k|} =
      (fun Y => ∑ k, Y k * a k) ⁻¹' {x : ℝ | atv_L ≤ |x|} := rfl
  rw [hpre, ← Measure.map_apply (by measurability) hmeas, map_sum_cauchyPi]
  refine (cauchyMeasure_tail_abs_le _ atv_L_pos).trans_eq ?_
  show (2 : ℝ) * (∑ k, |a k|) / (Real.pi * atv_L) = (∑ k, |a k|) / 3
  rw [show (2 : ℝ) * (∑ k, |a k|) / (Real.pi * atv_L) =
      (2 / (Real.pi * atv_L)) * (∑ k, |a k|) by ring, atv_two_div_pi_L]
  ring

/-- 单坐标尾界：P(|a·Y_k| > L) ≤ |a|/3。 -/
theorem cauchyPi_coord_tail_le {n : ℕ} (a : Fin n → ℝ) (k : Fin n) :
    ((cauchyPi n) {Y | atv_L < |a k * Y k|}).toReal ≤ |a k| / 3 := by
  have hsub : {Y : Fin n → ℝ | atv_L < |a k * Y k|} ⊆
      {Y | atv_L ≤ |∑ i, Y i * (Pi.single k (a k) : Fin n → ℝ) i|} := by
    intro Y hY
    simp only [Set.mem_setOf_eq] at hY ⊢
    rw [Finset.sum_eq_single k]
    · simpa [Pi.single_eq_same, mul_comm] using hY.le
    · intro i _ hik
      simp [Pi.single_eq_of_ne hik]
    · simp
  refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)).trans ?_
  refine (cauchyPi_sum_tail_le (Pi.single k (a k) : Fin n → ℝ)).trans_eq ?_
  congr 1
  rw [Finset.sum_eq_single k]
  · simp
  · intro i _ hik
    simp [Pi.single_eq_of_ne hik]
  · intro h
    exact absurd (Finset.mem_univ k) h


/-- 原文事件 E_j：其余负坐标不超阈值，且其余坐标线性组合绝对值 < L。 -/
def atv_E {n : ℕ} (u : Fin (n + 1) → ℝ) (j : Fin (n + 1)) : Set (Fin n → ℝ) :=
  {Y | (∀ k, u (j.succAbove k) < 0 → |u (j.succAbove k) * Y k| ≤ atv_L) ∧
    |∑ k, Y k * u (j.succAbove k)| < atv_L}

theorem measurableSet_atv_E {n : ℕ} (u : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    MeasurableSet (atv_E u j) := by
  unfold atv_E
  rw [Set.setOf_and]
  apply MeasurableSet.inter
  · have he : {Y : Fin n → ℝ | ∀ k, u (j.succAbove k) < 0 →
        |u (j.succAbove k) * Y k| ≤ atv_L} =
        ⋂ k, {Y | u (j.succAbove k) < 0 → |u (j.succAbove k) * Y k| ≤ atv_L} := by
      ext Y
      simp [Set.mem_iInter]
    rw [he]
    apply MeasurableSet.iInter
    intro k
    by_cases hk : u (j.succAbove k) < 0
    · have : {Y : Fin n → ℝ | u (j.succAbove k) < 0 →
          |u (j.succAbove k) * Y k| ≤ atv_L} =
          {Y | |u (j.succAbove k) * Y k| ≤ atv_L} := by
        ext Y
        simp [hk]
      rw [this]
      measurability
    · have : {Y : Fin n → ℝ | u (j.succAbove k) < 0 →
          |u (j.succAbove k) * Y k| ≤ atv_L} = Set.univ := by
        ext Y
        simp [hk]
      rw [this]
      exact MeasurableSet.univ
  · measurability

/-- 有限并的概率次可加（toReal 版）。 -/
theorem prob_biUnion_le {α ι : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    (s : Finset ι) (t : ι → Set α) :
    (μ (⋃ i ∈ s, t i)).toReal ≤ ∑ i ∈ s, (μ (t i)).toReal := by
  refine (ENNReal.toReal_mono ?_ (measure_biUnion_finset_le s t)).trans_eq ?_
  · exact ENNReal.sum_ne_top.mpr fun i _ => measure_ne_top μ _
  · exact ENNReal.toReal_sum (fun i _ => measure_ne_top μ _)

/-- E_j 的概率下界：≥ 1/2 + 2w/3，w = |u j|。 -/
theorem atv_E_prob {n : ℕ} (u : Fin (n + 1) → ℝ) (j : Fin (n + 1))
    (hz : ∑ i, u i = 0) (hu : ∑ i, |u i| = 1) (hj : u j < 0) :
    1 / 2 + 2 * |u j| / 3 ≤ ((cauchyPi n) (atv_E u j)).toReal := by
  classical
  set w := |u j| with hw
  have hneg : (∑ k, if u (j.succAbove k) < 0 then |u (j.succAbove k)| else 0) =
      1 / 2 - w := by
    have h := neg_abs_mass u hz hu
    rw [Fin.sum_univ_succAbove _ j] at h
    rw [ite_eq_left hj] at h
    linarith
  have hsumabs : (∑ k, |u (j.succAbove k)|) = 1 - w := by
    rw [Fin.sum_univ_succAbove _ j] at hu
    linarith
  -- 补集被负坐标超阈值与线性组合超阈值覆盖
  set negset : Finset (Fin n) := Finset.univ.filter (fun k => u (j.succAbove k) < 0)
  have hcover : (atv_E u j)ᶜ ⊆
      (⋃ k ∈ negset, {Y : Fin n → ℝ | atv_L < |u (j.succAbove k) * Y k|}) ∪
        {Y | atv_L ≤ |∑ k, Y k * u (j.succAbove k)|} := by
    intro Y hY
    simp only [Set.mem_compl_iff, atv_E, Set.mem_setOf_eq, not_and_or, not_forall,
      not_lt] at hY
    rcases hY with ⟨k, hk⟩ | hsum
    · push_neg at hk
      exact Or.inl (Set.mem_biUnion
        (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk.1⟩)) hk.2)
    · exact Or.inr hsum
  have hcompl : ((cauchyPi n) (atv_E u j)ᶜ).toReal ≤
      (1 / 2 - w) / 3 + (1 - w) / 3 := by
    refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hcover)).trans ?_
    refine (ENNReal.toReal_mono ?_ (measure_union_le _ _)).trans ?_
    · exact ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩
    · rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
      gcongr
      · refine (prob_biUnion_le negset _).trans ?_
        refine (Finset.sum_le_sum fun k _ =>
          cauchyPi_coord_tail_le (u ∘ j.succAbove) k).trans_eq ?_
        rw [← Finset.sum_div]
        congr 1
        rw [← hneg, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro k _
        by_cases hk : u (j.succAbove k) < 0 <;> simp [hk, Function.comp_apply]
      · refine (cauchyPi_sum_tail_le (u ∘ j.succAbove)).trans_eq ?_
        simp only [Function.comp_apply]
        rw [hsumabs]
  have htotal : ((cauchyPi n) (atv_E u j)).toReal +
      ((cauchyPi n) (atv_E u j)ᶜ).toReal = 1 := by
    rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      measure_add_measure_compl (measurableSet_atv_E u j)]
    simp
  linarith

/-- 整体变号保持 cauchyPi。 -/
theorem map_neg_cauchyPi (n : ℕ) :
    (cauchyPi n).map (fun Y : Fin n → ℝ => fun k => -Y k) = cauchyPi n := by
  unfold cauchyPi
  rw [Measure.pi_map_pi (fun _ => measurable_neg.aemeasurable)]
  congr 1
  funext k
  exact map_neg_cauchyStd

/-- 对称性：E_j 内符号条件至少占一半。 -/
theorem atv_E_sign_half {n : ℕ} (u : Fin (n + 1) → ℝ) (j : Fin (n + 1))
    (vrow : Fin n → ℝ) (t : ℝ) :
    ((cauchyPi n) (atv_E u j)).toReal / 2 ≤
      ((cauchyPi n) {Y | Y ∈ atv_E u j ∧ 0 ≤ t * ∑ k, Y k * vrow k}).toReal := by
  classical
  set A : Set (Fin n → ℝ) := {Y | Y ∈ atv_E u j ∧ 0 ≤ t * ∑ k, Y k * vrow k}
  set A' : Set (Fin n → ℝ) := {Y | Y ∈ atv_E u j ∧ 0 ≤ -(t * ∑ k, Y k * vrow k)}
  have hmeasA : MeasurableSet A := by
    show MeasurableSet {Y | Y ∈ atv_E u j ∧ 0 ≤ t * ∑ k, Y k * vrow k}
    rw [Set.setOf_and]
    exact MeasurableSet.inter (measurableSet_atv_E u j) (by measurability)
  have hmeasA' : MeasurableSet A' := by
    show MeasurableSet {Y | Y ∈ atv_E u j ∧ 0 ≤ -(t * ∑ k, Y k * vrow k)}
    rw [Set.setOf_and]
    exact MeasurableSet.inter (measurableSet_atv_E u j) (by measurability)
  have hflipE : ∀ Y : Fin n → ℝ, (fun k => -Y k) ∈ atv_E u j ↔ Y ∈ atv_E u j := by
    intro Y
    have hsum : (∑ k, (-Y k) * u (j.succAbove k)) =
        -∑ k, Y k * u (j.succAbove k) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    unfold atv_E
    simp only [Set.mem_setOf_eq, mul_neg, abs_neg, hsum]
  have hpre : (fun Y : Fin n → ℝ => fun k => -Y k) ⁻¹' A' = A := by
    ext Y
    have hV : (∑ k, (-Y k) * vrow k) = -∑ k, Y k * vrow k := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    simp only [Set.mem_preimage, A, A', Set.mem_setOf_eq, hflipE Y, hV, mul_neg,
      neg_neg]
  have heq : (cauchyPi n) A' = (cauchyPi n) A := by
    have h := congrArg (fun μ : Measure (Fin n → ℝ) => μ A') (map_neg_cauchyPi n)
    rw [Measure.map_apply (by measurability : Measurable
      (fun Y : Fin n → ℝ => fun k => -Y k)) hmeasA', hpre] at h
    exact h.symm
  have hcover : atv_E u j ⊆ A ∪ A' := by
    intro Y hY
    rcases le_total 0 (t * ∑ k, Y k * vrow k) with h | h
    · exact Or.inl ⟨hY, h⟩
    · exact Or.inr ⟨hY, by linarith⟩
  have hle : (cauchyPi n) (atv_E u j) ≤ (cauchyPi n) A + (cauchyPi n) A := by
    calc (cauchyPi n) (atv_E u j) ≤ (cauchyPi n) (A ∪ A') := measure_mono hcover
      _ ≤ (cauchyPi n) A + (cauchyPi n) A' := measure_union_le A A'
      _ = (cauchyPi n) A + (cauchyPi n) A := by rw [heq]
  have hle' := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩) hle
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at hle'
  linarith


/-- arctan 的三次下界（z ≥ 0）。 -/
theorem arctan_ge_cube {z : ℝ} (hz : 0 ≤ z) : z - z ^ 3 / 3 ≤ Real.arctan z := by
  have hderiv : ∀ t ∈ Set.uIcc 0 z, HasDerivAt Real.arctan (1 + t ^ 2)⁻¹ t :=
    fun t _ => by simpa [one_div] using Real.hasDerivAt_arctan t
  have hcont : ContinuousOn (fun t : ℝ => (1 + t ^ 2)⁻¹) (Set.uIcc 0 z) :=
    ((continuous_const.add (continuous_pow 2)).inv₀
      (fun t => ne_of_gt (by positivity : (0:ℝ) < 1 + t ^ 2))).continuousOn
  have hInt : (∫ t in (0)..z, (1 + t ^ 2)⁻¹) = Real.arctan z := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      hcont.intervalIntegrable]
    simp
  have hpoint : ∀ t ∈ Set.Icc 0 z, 1 - t ^ 2 ≤ (1 + t ^ 2)⁻¹ := by
    intro t _
    rw [← mul_one ((1 + t ^ 2)⁻¹),
      le_inv_mul_iff₀ (by positivity : (0:ℝ) < 1 + t ^ 2)]
    nlinarith [sq_nonneg (t ^ 2)]
  have hmono : (∫ t in (0)..z, (1 - t ^ 2)) ≤ ∫ t in (0)..z, (1 + t ^ 2)⁻¹ :=
    intervalIntegral.integral_mono_on hz
      ((continuous_const.sub (continuous_pow 2)).intervalIntegrable 0 z)
      ((hcont.mono (by rw [Set.uIcc_of_le hz])).intervalIntegrable_of_Icc hz)
      hpoint
  rw [hInt] at hmono
  refine hmono.trans_eq' ?_
  rw [intervalIntegral.integral_sub (intervalIntegrable_const)
    ((continuous_pow 2).intervalIntegrable 0 z)]
  simp [integral_pow]
  ring

/-- 见证事件 W_j：坐标 j 主导、其余满足 E_j、符号条件成立。 -/
def atv_W {n : ℕ} (u : Fin (n + 1) → ℝ) (v : Fin (n + 1) → Fin (n + 1) → ℝ)
    (j : Fin (n + 1)) : Set (Fin (n + 1) → ℝ) :=
  {X | atv_L < |u j * X j| ∧ j.removeNth X ∈ atv_E u j ∧
    0 ≤ X j * ∑ k, (j.removeNth X) k * v j (j.succAbove k)}

/-- W_j 在坐标分解下的像集。 -/
def atv_Ws {n : ℕ} (u : Fin (n + 1) → ℝ) (v : Fin (n + 1) → Fin (n + 1) → ℝ)
    (j : Fin (n + 1)) : Set (ℝ × (Fin n → ℝ)) :=
  {p | atv_L < |u j * p.1| ∧ p.2 ∈ atv_E u j ∧
    0 ≤ p.1 * ∑ k, p.2 k * v j (j.succAbove k)}

theorem measurableSet_atv_Ws {n : ℕ} (u : Fin (n + 1) → ℝ)
    (v : Fin (n + 1) → Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    MeasurableSet (atv_Ws u v j) := by
  unfold atv_Ws
  rw [Set.setOf_and, Set.setOf_and]
  refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_)
  · measurability
  · exact (measurableSet_atv_E u j).preimage measurable_snd
  · measurability

theorem atv_W_eq_preimage {n : ℕ} (u : Fin (n + 1) → ℝ)
    (v : Fin (n + 1) → Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    atv_W u v j =
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) j) ⁻¹' atv_Ws u v j := by
  ext X
  simp [atv_W, atv_Ws, Fin.removeNth]

theorem measurableSet_atv_W {n : ℕ} (u : Fin (n + 1) → ℝ)
    (v : Fin (n + 1) → Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    MeasurableSet (atv_W u v j) := by
  rw [atv_W_eq_preimage]
  exact (measurableSet_atv_Ws u v j).preimage
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) j).measurable

/-- 见证事件概率 > |u j|/12（u j < 0）。 -/
theorem atv_W_prob {n : ℕ} (u : Fin (n + 1) → ℝ)
    (v : Fin (n + 1) → Fin (n + 1) → ℝ) (j : Fin (n + 1))
    (hz : ∑ i, u i = 0) (hu : ∑ i, |u i| = 1) (hj : u j < 0) :
    |u j| / 12 < ((cauchyPi (n + 1)) (atv_W u v j)).toReal := by
  classical
  set w := |u j| with hw
  have hwpos : 0 < w := abs_pos.mpr (ne_of_lt hj)
  have hwle : w ≤ 1 := by
    rw [← hu]
    exact Finset.single_le_sum (f := fun i => |u i|)
      (fun i _ => abs_nonneg _) (Finset.mem_univ j)
  set c : ℝ := (1 / 2 + 2 * w / 3) / 2 with hc
  have hcpos : 0 < c := by dsimp [c]; linarith [hwpos]
  -- 切片：μ(W_j) = ∫⁻ t, ν(截面 t) ∂cauchyStd
  have hslice : (cauchyPi (n + 1)) (atv_W u v j) =
      ∫⁻ t, (cauchyPi n) (Prod.mk t ⁻¹' atv_Ws u v j) ∂cauchyStd := by
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => cauchyStd) j
    rw [atv_W_eq_preimage]
    show (Measure.pi fun _ : Fin (n + 1) => cauchyStd)
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) j) ⁻¹'
          atv_Ws u v j) = _
    rw [hmp.measure_preimage (measurableSet_atv_Ws u v j).nullMeasurableSet]
    exact Measure.prod_apply (measurableSet_atv_Ws u v j)
  -- 截面下界
  set A : Set ℝ := {t | atv_L < |u j * t|} with hA
  have hAmeas : MeasurableSet A := by measurability
  have hsec : ∀ t ∈ A, ENNReal.ofReal c ≤
      (cauchyPi n) (Prod.mk t ⁻¹' atv_Ws u v j) := by
    intro t ht
    have hset : Prod.mk t ⁻¹' atv_Ws u v j =
        {Y | Y ∈ atv_E u j ∧ 0 ≤ t * ∑ k, Y k * v j (j.succAbove k)} := by
      ext Y
      have ht' : atv_L < |u j * t| := ht
      constructor
      · intro h
        exact ⟨h.2.1, h.2.2⟩
      · intro h
        exact ⟨ht', h.1, h.2⟩
    rw [hset, ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)]
    have h1 := atv_E_prob u j hz hu hj
    have h2 := atv_E_sign_half u j (fun k => v j (j.succAbove k)) t
    dsimp [c]
    linarith
  have hlower : ENNReal.ofReal c * cauchyStd A ≤ (cauchyPi (n + 1)) (atv_W u v j) := by
    rw [hslice, ← lintegral_indicator_const hAmeas]
    apply lintegral_mono
    intro t
    by_cases ht : t ∈ A
    · rw [Set.indicator_of_mem ht]
      exact hsec t ht
    · simp [Set.indicator, ht]
  -- A 的概率：(2/π)·arctan(w/L)
  have hAprob : (cauchyStd A).toReal = 2 / Real.pi * Real.arctan (w / atv_L) := by
    have hset : A = {t : ℝ | atv_L / w < |t|} := by
      ext t
      show (atv_L < |u j * t|) ↔ atv_L / w < |t|
      rw [show |u j * t| = w * |t| by rw [abs_mul], div_lt_iff₀ hwpos,
        mul_comm]
    rw [hset, cauchyStd_tail_abs _ (div_nonneg atv_L_pos.le hwpos.le)]
    have hinv : Real.arctan (w / atv_L) = Real.pi / 2 - Real.arctan (atv_L / w) := by
      have h := Real.arctan_inv_of_pos (div_pos atv_L_pos hwpos)
      rwa [inv_div] at h
    rw [hinv]
    field_simp
  have htoReal : (cauchyStd A).toReal * c ≤ ((cauchyPi (n + 1)) (atv_W u v j)).toReal := by
    have h := ENNReal.toReal_mono (measure_ne_top _ _) hlower
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hcpos.le, mul_comm] at h
  refine htoReal.trans_lt' ?_
  rw [hAprob]
  -- 数值估计
  have hzpos : 0 < w / atv_L := div_pos hwpos atv_L_pos
  have harctan := arctan_ge_cube hzpos.le
  have hpi : Real.pi ^ 2 < 10 := by
    nlinarith [Real.pi_pos, Real.pi_lt_d2]
  have hL : atv_L = 6 / Real.pi := rfl
  have hmain : (2 / Real.pi) * (w / atv_L - (w / atv_L) ^ 3 / 3) =
      w / 3 - w ^ 3 * Real.pi ^ 2 / 324 := by
    rw [hL]
    field_simp
    ring
  have hfactor : w / 3 - w ^ 3 * Real.pi ^ 2 / 324 ≥ (w / 3) * (1 - 5 * w / 54) := by
    have h1 : w ^ 3 * Real.pi ^ 2 ≤ 10 * w ^ 2 := by
      have hpi2 : Real.pi ^ 2 * w ^ 2 ≤ 10 * w ^ 2 :=
        mul_le_mul_of_nonneg_right hpi.le (sq_nonneg w)
      have hw3 : w ^ 3 ≤ w ^ 2 := by
        have h : w * w ^ 2 ≤ 1 * w ^ 2 :=
          mul_le_mul_of_nonneg_right hwle (sq_nonneg w)
        nlinarith [h]
      have h2 : w ^ 3 * Real.pi ^ 2 ≤ w ^ 2 * Real.pi ^ 2 :=
        mul_le_mul_of_nonneg_right hw3 (sq_nonneg Real.pi)
      linarith [hpi2, h2]
    have h2 : (w / 3) * (1 - 5 * w / 54) = w / 3 - 5 * w ^ 2 / 162 := by ring
    rw [h2]
    linarith [h1]
  calc w / 12 < ((w / 3) * (1 - 5 * w / 54)) * c := by
        rw [hc]
        nlinarith [hwpos, hwle, sq_pos_of_pos hwpos,
          pow_le_pow_of_le_one hwpos.le hwle (show 2 ≤ 3 by norm_num)]
    _ ≤ (2 / Real.pi * Real.arctan (w / atv_L)) * c := by
        apply mul_le_mul_of_nonneg_right _ hcpos.le
        calc (w / 3) * (1 - 5 * w / 54)
            ≤ w / 3 - w ^ 3 * Real.pi ^ 2 / 324 := hfactor
          _ = (2 / Real.pi) * (w / atv_L - (w / atv_L) ^ 3 / 3) := hmain.symm
          _ ≤ 2 / Real.pi * Real.arctan (w / atv_L) :=
              mul_le_mul_of_nonneg_left harctan (by positivity)


/-- 块概率：首行 u 与各颜色行 v 之间出现异号的概率 > 1/24。 -/
theorem cauchyBlock_prob {n : ℕ} (u : Fin (n + 1) → ℝ)
    (v : Fin (n + 1) → Fin (n + 1) → ℝ)
    (hz : ∑ i, u i = 0) (hu : ∑ i, |u i| = 1) (hV : ∀ j, 0 < v j j) :
    1 / 24 < ((cauchyPi (n + 1)) {X | ∃ j, oppositeSigns
      (∑ k, X k * u k) (∑ k, X k * v j k)}).toReal := by
  classical
  set negset : Finset (Fin (n + 1)) := Finset.univ.filter (fun j => u j < 0)
  have hmass : (∑ j ∈ negset, |u j|) = 1 / 2 := by
    rw [Finset.sum_filter]
    exact neg_abs_mass u hz hu
  have hne : negset.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h] at hmass
    simp at hmass
  -- 见证事件两两不交
  have hdisj : (negset : Set (Fin (n + 1))).PairwiseDisjoint (atv_W u v) := by
    intro i hi j hj hij
    rw [Finset.mem_coe] at hi hj
    have hi' : u i < 0 := (Finset.mem_filter.mp hi).2
    have hj' : u j < 0 := (Finset.mem_filter.mp hj).2
    rw [Function.onFun, Set.disjoint_left]
    rintro X ⟨hXi, hEi, -⟩ ⟨hXj, -, -⟩
    obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq (Ne.symm hij)
    have hsmall := hEi.1 k (by rw [hk]; exact hj')
    change |u (i.succAbove k) * X (i.succAbove k)| ≤ atv_L at hsmall
    rw [hk] at hsmall
    exact absurd hsmall (not_le_of_gt hXj)
  have hunion : ((cauchyPi (n + 1)) (⋃ j ∈ negset, atv_W u v j)).toReal =
      ∑ j ∈ negset, ((cauchyPi (n + 1)) (atv_W u v j)).toReal := by
    rw [measure_biUnion_finset hdisj (fun j _ => measurableSet_atv_W u v j),
      ENNReal.toReal_sum (fun j _ => measure_ne_top _ _)]
  have hsub : (⋃ j ∈ negset, atv_W u v j) ⊆
      {X | ∃ j, oppositeSigns (∑ k, X k * u k) (∑ k, X k * v j k)} := by
    intro X hX
    simp only [Set.mem_iUnion, Set.mem_setOf_eq] at hX ⊢
    obtain ⟨j, hjmem, hXj⟩ := hX
    have hj : u j < 0 := (Finset.mem_filter.mp hjmem).2
    obtain ⟨hdom, hE, hsign⟩ := hXj
    refine ⟨j, ?_⟩
    have hsplitu : (∑ k, X k * u k) =
        X j * u j + ∑ k, (j.removeNth X) k * u (j.succAbove k) :=
      Fin.sum_univ_succAbove _ j
    have hsplitv : (∑ k, X k * v j k) =
        X j * v j j + ∑ k, (j.removeNth X) k * v j (j.succAbove k) :=
      Fin.sum_univ_succAbove _ j
    rw [hsplitu, hsplitv]
    exact dot_opposite_from_dominance hj (hV j) hdom.le hE.2 hsign
  refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)).trans_lt' ?_
  rw [hunion]
  have hsum : (∑ j ∈ negset, |u j| / 12) <
      ∑ j ∈ negset, ((cauchyPi (n + 1)) (atv_W u v j)).toReal := by
    apply Finset.sum_lt_sum_of_nonempty hne
    intro j hj
    exact atv_W_prob u v j hz hu (Finset.mem_filter.mp hj).2
  refine hsum.trans_eq' ?_
  rw [← Finset.sum_div, hmass]
  norm_num

/-- 成功块事件可测。 -/
theorem measurableSet_successful {r N : ℕ} (u : Fin N → Fin r → ℝ)
    (B : Fin r → Fin N) :
    MeasurableSet {X : Fin r → ℝ | successful (dotRows u X) B} := by
  unfold successful dotRows
  rw [Set.setOf_and]
  apply MeasurableSet.inter <;>
    · have he : ∀ P : Fin r → (Fin r → ℝ) → Prop,
          {X : Fin r → ℝ | ∃ a, P a X} = ⋃ a, {X | P a X} := by
        intro P
        ext X
        simp
      rw [he]
      exact MeasurableSet.iUnion fun a => by measurability

/-- 24d 个有序 rainbow 块即保证各颜色凸包有公共点。 -/
theorem ordered_rainbow_common_point_24
    {r d m N : ℕ} (hr : 0 < r) (hd : 0 < d)
    (x : Fin N → Point d) (σ : ℝ) (hx : sameOrientation (homogeneous x) σ)
    (c : Fin N → Fin r) (B : Fin m → Fin r → Fin N)
    (ho : orderedBlocks B) (hc : rainbowBlocks c B) (hm : 24 * d ≤ m) :
    CommonPoint x c := by
  classical
  by_contra hno
  obtain ⟨a, ha, hp⟩ := (finite_separation_iff hr x c).mp hno
  let v : Fin N → Fin r → ℝ := fun i j => eval (homogeneous x) (a j) i
  have hpv (i : Fin N) : 0 < v i (c i) := hp i
  have hsv (i : Fin N) : ∑ j, v i j = 0 := by
    change (∑ j, ∑ k, a j k * (homogeneous x) k i) = 0
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, ha, zero_mul]
    exact Finset.sum_const_zero
  have hn i := normalizedRows_properties v c hpv hsv i
  set u := normalizedRows v with hu_def
  -- 每块成功概率 > 1/24
  have hblock : ∀ b : Fin m, 1 / 24 <
      ((cauchyPi r) {X | successful (dotRows u X) (B b)}).toReal := by
    intro b
    cases r with
    | zero => omega
    | succ n =>
      have hV : ∀ j : Fin (n + 1), 0 < u (B b j) j := by
        intro j
        have h := (hn (B b j)).2.2
        rwa [hc b j] at h
      have hprob := cauchyBlock_prob (u (B b 0)) (fun j => u (B b j))
        (hn _).1 (hn _).2.1 hV
      refine hprob.trans_le ?_
      apply ENNReal.toReal_mono (measure_ne_top _ _)
      apply measure_mono
      intro X hX
      simp only [Set.mem_setOf_eq] at hX ⊢
      obtain ⟨j, hopp⟩ := hX
      unfold successful dotRows oppositeSigns at *
      rcases hopp with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨⟨j, h2⟩, ⟨0, h1⟩⟩
      · exact ⟨⟨0, h1⟩, ⟨j, h2⟩⟩
  -- 成功块数期望 ≤ d
  have hcard : ∀ X : Fin r → ℝ,
      (Finset.univ.filter (fun b => successful (dotRows u X) (B b))).card ≤ d := by
    intro X
    apply successful_blocks_card_le (homogeneous x) σ hx (blend a X) B ho
    intro b hb
    have ht := (normalized_success_iff v c hpv X (B b)).mp
      (Finset.mem_filter.mp hb).2
    have he : eval (homogeneous x) (blend a X) = dotRows v X := by
      funext i
      exact eval_blend _ _ _ _
    rw [he]
    exact ht
  have hexpect : (∑ b, ((cauchyPi r) {X | successful (dotRows u X) (B b)}).toReal)
      ≤ d := by
    have hsum : (∑ b, (cauchyPi r) {X | successful (dotRows u X) (B b)}) ≤ d := by
      have heq : (∑ b, (cauchyPi r) {X | successful (dotRows u X) (B b)}) =
          ∫⁻ X, ∑ b, {X | successful (dotRows u X) (B b)}.indicator 1 X
            ∂(cauchyPi r) := by
        rw [lintegral_finsetSum]
        · apply Finset.sum_congr rfl
          intro b _
          rw [lintegral_indicator_one (measurableSet_successful u (B b))]
        · intro b _
          exact measurable_one.indicator (measurableSet_successful u (B b))
      rw [heq]
      calc (∫⁻ X, ∑ b, {X | successful (dotRows u X) (B b)}.indicator 1 X
              ∂(cauchyPi r))
          ≤ ∫⁻ _X, (d : ℝ≥0∞) ∂(cauchyPi r) := by
            apply lintegral_mono
            intro X
            show (∑ b, {X | successful (dotRows u X) (B b)}.indicator 1 X) ≤
              (d : ℝ≥0∞)
            have hpoint : (∑ b, {X | successful (dotRows u X) (B b)}.indicator 1 X) =
                ((Finset.univ.filter
                  (fun b => successful (dotRows u X) (B b))).card : ℝ≥0∞) := by
              rw [Finset.card_filter]
              push_cast
              apply Finset.sum_congr rfl
              intro b _
              by_cases hb : successful (dotRows u X) (B b) <;>
                simp [Set.indicator, hb]
            rw [hpoint]
            exact_mod_cast hcard X
        _ = d := by simp
    have h := ENNReal.toReal_mono (by simp) hsum
    rw [ENNReal.toReal_sum (fun b _ => measure_ne_top _ _)] at h
    simpa using h
  have hmpos : 0 < m := by omega
  have hgt : (m : ℝ) * (1 / 24) <
      ∑ b, ((cauchyPi r) {X | successful (dotRows u X) (B b)}).toReal := by
    simpa using Finset.sum_lt_sum_of_nonempty
      (s := (Finset.univ : Finset (Fin m)))
      (show (Finset.univ : Finset (Fin m)).Nonempty from
        ⟨⟨0, hmpos⟩, Finset.mem_univ _⟩)
      (fun b _ => hblock b)
  have hmd : (24 : ℝ) * d ≤ m := by exact_mod_cast hm
  linarith

/-- 交替着色版：N ≥ 24dr 即各颜色凸包有公共点，即 c₀(d,r) ≤ 24dr。 -/
theorem alternating_common_point_24
    {r d N : ℕ} (hr : 0 < r) (hd : 0 < d)
    (x : Fin N → Point d) (σ : ℝ) (hx : sameOrientation (homogeneous x) σ)
    (hN : (24 * d) * r ≤ N) : CommonPoint x (cyclicColor hr) :=
  ordered_rainbow_common_point_24 hr hd x σ hx (cyclicColor hr) (cyclicBlocks hN)
    (cyclicBlocks_ordered hN) (cyclicBlocks_rainbow hr hN) (Nat.le_refl _)

/-- 容忍版（有序 rainbow 块）：24d+t 块，删任意 t 点后仍有公共点。 -/
theorem ordered_rainbow_tolerant_24 {r d m N t : ℕ} (hr : 0 < r) (hd : 0 < d)
    (x : Fin N → Point d) (σ : ℝ) (hx : sameOrientation (homogeneous x) σ)
    (c : Fin N → Fin r) (B : Fin m → Fin r → Fin N)
    (ho : orderedBlocks B) (hc : rainbowBlocks c B) (hm : 24 * d + t ≤ m) :
    TolerantCommonPoint x c t :=
  ordered_rainbow_tolerant_of hr hd
    (fun m' N' hr hd => ordered_rainbow_common_point_24 hr hd) x σ hx c B ho hc hm

/-- 容忍版（交替着色）：N ≥ (24d+t)r，即 c_t(d,r) ≤ rt + 24dr。 -/
theorem alternating_tolerant_24 {r d N t : ℕ} (hr : 0 < r) (hd : 0 < d)
    (x : Fin N → Point d) (σ : ℝ) (hx : sameOrientation (homogeneous x) σ)
    (hN : (24 * d + t) * r ≤ N) :
    TolerantCommonPoint x (cyclicColor hr) t :=
  ordered_rainbow_tolerant_24 hr hd x σ hx (cyclicColor hr) (cyclicBlocks hN)
    (cyclicBlocks_ordered hN) (cyclicBlocks_rainbow hr hN) le_rfl

end AlternatingTverberg

#print axioms AlternatingTverberg.alternating_tolerant_24
