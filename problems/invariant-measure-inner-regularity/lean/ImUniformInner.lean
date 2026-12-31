/-
整题形式化：InvariantMeasuresUniformInnerRegularity.md 全文。
X 紧度量空间（原文紧可度量化，取定相容度量），T 为一族同胚
（原文同胚群，证明只用逐个不变性），ℳ 为不变 Borel 概率测度集。
覆盖原文全部结论：
(1) 一致内逼近 ⟺ 极端不变概率测度只有有限个（空集情形含在内）；
(2) 极端点无限时 sup_U inf_K sup_μ (μU − μK) = 1；
不同极端不变测度互相奇异（原文一节，公共部分 μ ⊓ ν 路线）；
任意非空弱-* 紧概率测度族上 (1) ⟺ 每开集求值映射连续
（Portmanteau + Dini 路线）；
合并结论：ℳ 非空时开集求值全连续 ⟺ 极端点有限，此时 ℳ 经
集合求值嵌入是有限维单形（极端点仿射无关、ℳ 为其凸包）。
有限方向走原文 Krein–Milman 路线（积分泛函嵌入局部凸空间）；
无限方向走原文弱-* 收敛子列 + 两两不交全测集 + Portmanteau 路线，
原文对子列再抽稀使 μ(E_n) 快速衰减处改取尾段（可和尾和任意小，
论证相同）。
-/
import Mathlib.MeasureTheory.Measure.CompleteLattice
import Mathlib.MeasureTheory.Measure.Decomposition.Hahn
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Measure.MutuallySingular
import Mathlib.MeasureTheory.Measure.Sub
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Combination
import Mathlib.Topology.UniformSpace.Dini
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic

open MeasureTheory Set Filter
open scoped MeasureTheory ENNReal Topology BoundedContinuousFunction

namespace Im

/-! ## 不同极端不变测度互相奇异（原文一节，任意可测空间版本） -/

variable {Y κ : Type*} [MeasurableSpace Y] {S : κ → Y ≃ᵐ Y} {μ ν ξ : Measure Y}

/-- 不变概率测度：概率测度，且在每个变换下不变。 -/
structure Im_Inv (S : κ → Y ≃ᵐ Y) (μ : Measure Y) : Prop where
  prob : IsProbabilityMeasure μ
  inv : ∀ i, μ.map (S i) = μ

/-- 极端不变概率测度：不变概率测度凸集的极端点。 -/
structure Im_Extreme (S : κ → Y ≃ᵐ Y) (μ : Measure Y) : Prop where
  inv : Im_Inv S μ
  extreme : ∀ ν₁ ν₂ : Measure Y, Im_Inv S ν₁ → Im_Inv S ν₂ →
    ∀ a b : ℝ≥0∞, a + b = 1 → a ≠ 0 → b ≠ 0 → μ = a • ν₁ + b • ν₂ → ν₁ = μ

/-- 推前单调：ξ ≤ η ⟹ ξ.map f ≤ η.map f。 -/
theorem im_map_le {f : Y → Y} (hf : Measurable f) {ξ η : Measure Y} (h : ξ ≤ η) :
    ξ.map f ≤ η.map f :=
  Measure.le_iff.2 fun s hs => by
    rw [Measure.map_apply hf hs, Measure.map_apply hf hs]
    exact h _

/-- 可测同构的推前与测度格的交交换：公共部分在变换下不变的来源。 -/
theorem im_map_inf (e : Y ≃ᵐ Y) : (μ ⊓ ν).map e = μ.map e ⊓ ν.map e := by
  apply le_antisymm
  · exact le_inf (im_map_le e.measurable inf_le_left) (im_map_le e.measurable inf_le_right)
  · have h : (μ.map e ⊓ ν.map e).map e.symm ≤ μ ⊓ ν := by
      refine le_inf ?_ ?_
      · calc (μ.map e ⊓ ν.map e).map e.symm ≤ (μ.map e).map e.symm :=
              im_map_le e.symm.measurable inf_le_left
          _ = μ := by simp
      · calc (μ.map e ⊓ ν.map e).map e.symm ≤ (ν.map e).map e.symm :=
              im_map_le e.symm.measurable inf_le_right
          _ = ν := by simp
    calc μ.map e ⊓ ν.map e = ((μ.map e ⊓ ν.map e).map e.symm).map e := by simp
      _ ≤ (μ ⊓ ν).map e := im_map_le e.measurable h
/-- 公共部分为零 ⟹ 奇异：Hahn 集 s 上 ν ≤ μ、sᶜ 上 μ ≤ ν，
而 (μ ⊓ ν) univ ≥ μ sᶜ + ν s。 -/
theorem im_singular_of_inf_eq_zero [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : μ ⊓ ν = 0) : μ ⟂ₘ ν := by
  obtain ⟨s, hs, h₁, h₂⟩ := hahn_decomposition μ ν
  have key : μ sᶜ + ν s ≤ (μ ⊓ ν) univ := by
    rw [Measure.inf_apply MeasurableSet.univ]
    refine le_sInf fun m hm => ?_
    obtain ⟨t, rfl⟩ := hm
    simp only [inter_univ]
    -- t 换成可测的 toMeasurable μ t：μ 值不变、补集变小故 ν 值不增
    set t' := toMeasurable μ t with ht'
    have ht'm : MeasurableSet t' := measurableSet_toMeasurable μ t
    have hμt : μ t' = μ t := measure_toMeasurable t
    have hνt : ν t'ᶜ ≤ ν tᶜ :=
      measure_mono (compl_subset_compl.2 (subset_toMeasurable μ t))
    -- 四块分解
    have eμ : μ t' = μ (t' ∩ s) + μ (t' ∩ sᶜ) := by
      rw [← measure_inter_add_sdiff t' hs, Set.sdiff_eq]
    have eν : ν t'ᶜ = ν (t'ᶜ ∩ s) + ν (t'ᶜ ∩ sᶜ) := by
      rw [← measure_inter_add_sdiff t'ᶜ hs, Set.sdiff_eq]
    have eμc : μ sᶜ = μ (t' ∩ sᶜ) + μ (t'ᶜ ∩ sᶜ) := by
      rw [← measure_inter_add_sdiff sᶜ ht'm, Set.sdiff_eq, inter_comm sᶜ t', inter_comm sᶜ t'ᶜ]
    have eνs : ν s = ν (t' ∩ s) + ν (t'ᶜ ∩ s) := by
      rw [← measure_inter_add_sdiff s ht'm, Set.sdiff_eq, inter_comm s t', inter_comm s t'ᶜ]
    have b₁ : ν (t' ∩ s) ≤ μ (t' ∩ s) := h₁ _ (ht'm.inter hs) inter_subset_right
    have b₃ : μ (t'ᶜ ∩ sᶜ) ≤ ν (t'ᶜ ∩ sᶜ) := h₂ _ (ht'm.compl.inter hs.compl) inter_subset_right
    calc μ sᶜ + ν s = (μ (t' ∩ sᶜ) + μ (t'ᶜ ∩ sᶜ)) + (ν (t' ∩ s) + ν (t'ᶜ ∩ s)) := by
            rw [eμc, eνs]
      _ ≤ (μ (t' ∩ sᶜ) + ν (t'ᶜ ∩ sᶜ)) + (μ (t' ∩ s) + ν (t'ᶜ ∩ s)) :=
            add_le_add (add_le_add le_rfl b₃) (add_le_add b₁ le_rfl)
      _ = μ t' + ν t'ᶜ := by rw [eμ, eν]; ac_rfl
      _ ≤ μ t + ν tᶜ := by rw [hμt]; exact add_le_add le_rfl hνt
  rw [h] at key
  have hz : μ sᶜ + ν s = 0 := le_antisymm (by simpa using key) bot_le
  rw [add_eq_zero] at hz
  exact ⟨sᶜ, hs.compl, hz.1, by rw [compl_compl]; exact hz.2⟩

/-- 原文凸组合分解：ξ ≤ μ、不变、总质量 s ∈ (0,1) 时，
μ = s·(ξ/s) + (1−s)·((μ−ξ)/(1−s))，两项都是不变概率测度。 -/
theorem im_decomp (hμ : Im_Inv S μ) (hξle : ξ ≤ μ) (hξinv : ∀ i, ξ.map (S i) = ξ)
    (hs₀ : ξ univ ≠ 0) (hs₁ : ξ univ ≠ 1) :
    Im_Inv S ((ξ univ)⁻¹ • ξ) ∧ Im_Inv S ((1 - ξ univ)⁻¹ • (μ - ξ)) ∧
      μ = ξ univ • ((ξ univ)⁻¹ • ξ) + (1 - ξ univ) • ((1 - ξ univ)⁻¹ • (μ - ξ)) := by
  haveI := hμ.prob
  have hsle : ξ univ ≤ 1 := by
    have := hξle univ
    rwa [measure_univ (μ := μ)] at this
  have hsfin : ξ univ ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hsle
  haveI : IsFiniteMeasure ξ := ⟨lt_top_iff_ne_top.2 hsfin⟩
  have hlt : ξ univ < 1 := lt_of_le_of_ne hsle hs₁
  have h1s : (1 : ℝ≥0∞) - ξ univ ≠ 0 := by
    rw [Ne, tsub_eq_zero_iff_le]
    exact not_le.2 hlt
  have hres_univ : (μ - ξ) univ = 1 - ξ univ := by
    rw [Measure.sub_apply MeasurableSet.univ hξle, measure_univ]
  -- 余项不变：推前加 ξ 等于 μ，与余项加 ξ 等于 μ 比较后消去有限的 ξ
  have hres_inv : ∀ i, (μ - ξ).map (S i) = μ - ξ := by
    intro i
    have hadd : (μ - ξ).map (S i) + ξ = μ := by
      calc (μ - ξ).map (S i) + ξ = (μ - ξ).map (S i) + ξ.map (S i) := by rw [hξinv i]
        _ = ((μ - ξ) + ξ).map (S i) := (Measure.map_add _ _ (S i).measurable).symm
        _ = μ.map (S i) := by rw [Measure.sub_add_cancel_of_le hξle]
        _ = μ := hμ.inv i
    ext s hs
    have e₁ : ((μ - ξ).map (S i)) s + ξ s = μ s := by
      have := congrFun (congrArg DFunLike.coe hadd) s
      simpa [add_apply] using this
    have e₂ : (μ - ξ) s + ξ s = μ s := by
      have := congrFun (congrArg DFunLike.coe (Measure.sub_add_cancel_of_le hξle)) s
      simpa [add_apply] using this
    exact le_antisymm
      (ENNReal.le_of_add_le_add_right (measure_ne_top ξ s) (e₁.trans_le e₂.ge))
      (ENNReal.le_of_add_le_add_right (measure_ne_top ξ s) (e₂.trans_le e₁.ge))
  refine ⟨⟨⟨?_⟩, fun i => ?_⟩, ⟨⟨?_⟩, fun i => ?_⟩, ?_⟩
  · simp [smul_eq_mul, ENNReal.inv_mul_cancel hs₀ hsfin]
  · simp [Measure.map_smul _ (S i).measurable.aemeasurable, hξinv i]
  · simp [smul_eq_mul, hres_univ,
      ENNReal.inv_mul_cancel h1s (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)]
  · simp [Measure.map_smul _ (S i).measurable.aemeasurable, hres_inv i]
  · rw [smul_smul, smul_smul, ENNReal.mul_inv_cancel hs₀ hsfin,
      ENNReal.mul_inv_cancel h1s (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self),
      one_smul, one_smul, add_comm, Measure.sub_add_cancel_of_le hξle]

/-- 主定理（原文）：不同极端不变概率测度互相奇异。 -/
theorem im_singular_of_extreme (hμ : Im_Extreme S μ) (hν : Im_Extreme S ν)
    (hne : μ ≠ ν) : μ ⟂ₘ ν := by
  haveI := hμ.inv.prob
  haveI := hν.inv.prob
  -- 公共部分 ξ = μ ⊓ ν，不变且被两者支配
  set ξ := μ ⊓ ν with hξ
  have hξμ : ξ ≤ μ := inf_le_left
  have hξν : ξ ≤ ν := inf_le_right
  have hξinv : ∀ i, ξ.map (S i) = ξ := fun i => by
    rw [hξ, im_map_inf, hμ.inv.inv i, hν.inv.inv i]
  by_cases hs₀ : ξ univ = 0
  · exact im_singular_of_inf_eq_zero (Measure.measure_univ_eq_zero.1 hs₀)
  · -- s > 0 时极端性迫使 μ = ν，与假设矛盾
    exfalso
    apply hne
    by_cases hs₁ : ξ univ = 1
    · -- s = 1：支配加等总质量给出 μ = ξ = ν
      have eμ : ξ = μ := by
        ext s hs
        apply le_antisymm (hξμ s)
        have h1 : μ s + μ sᶜ = 1 := by
          rw [measure_add_measure_compl hs, measure_univ]
        have h2 : ξ s + ξ sᶜ = 1 := by
          rw [measure_add_measure_compl hs, hs₁]
        have h3 : ξ sᶜ ≤ μ sᶜ := hξμ sᶜ
        exact ENNReal.le_of_add_le_add_left (measure_ne_top μ sᶜ)
          (by rw [add_comm (μ sᶜ) (μ s), h1, ← h2, add_comm (ξ s) (ξ sᶜ)]
              exact add_le_add h3 le_rfl)
      have eν : ξ = ν := by
        ext s hs
        apply le_antisymm (hξν s)
        have h1 : ν s + ν sᶜ = 1 := by
          rw [measure_add_measure_compl hs, measure_univ]
        have h2 : ξ s + ξ sᶜ = 1 := by
          rw [measure_add_measure_compl hs, hs₁]
        have h3 : ξ sᶜ ≤ ν sᶜ := hξν sᶜ
        exact ENNReal.le_of_add_le_add_left (measure_ne_top ν sᶜ)
          (by rw [add_comm (ν sᶜ) (ν s), h1, ← h2, add_comm (ξ s) (ξ sᶜ)]
              exact add_le_add h3 le_rfl)
      rw [← eμ, eν]
    · -- 0 < s < 1：μ、ν 的凸组合分解，极端性给出 μ = ξ/s = ν
      obtain ⟨hξ', hresμ, hdecompμ⟩ := im_decomp hμ.inv hξμ hξinv hs₀ hs₁
      obtain ⟨-, hresν, hdecompν⟩ := im_decomp hν.inv hξν hξinv hs₀ hs₁
      have hsle : ξ univ ≤ 1 := by
        have := hξμ univ
        rwa [measure_univ (μ := μ)] at this
      have h1s : (1 : ℝ≥0∞) - ξ univ ≠ 0 := by
        rw [Ne, tsub_eq_zero_iff_le]
        exact not_le.2 (lt_of_le_of_ne hsle hs₁)
      have hab : ξ univ + (1 - ξ univ) = 1 :=
        add_tsub_cancel_of_le hsle
      have eμ : (ξ univ)⁻¹ • ξ = μ :=
        hμ.extreme _ _ hξ' hresμ _ _ hab hs₀ h1s hdecompμ
      have eν : (ξ univ)⁻¹ • ξ = ν :=
        hν.extreme _ _ hξ' hresν _ _ hab hs₀ h1s hdecompν
      rw [← eμ, eν]


/-! ## 设定：紧度量空间、同胚族、不变概率测度 -/

variable {X ι : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {T : ι → X ≃ₜ X}

/-- 同胚族看作可测同构族。 -/
def im_Tm (T : ι → X ≃ₜ X) : ι → X ≃ᵐ X := fun i => (T i).toMeasurableEquiv

/-- 不变概率测度集 ℳ_G(X)，弱-* 拓扑的子集。 -/
def im_M (T : ι → X ≃ₜ X) : Set (ProbabilityMeasure X) :=
  {μ | ∀ i, μ.map (T i) = μ}

/-- 极端不变概率测度集（测度层面）。 -/
def im_ext (T : ι → X ≃ₜ X) : Set (Measure X) := {μ | Im_Extreme (im_Tm T) μ}

/-- 一致内逼近性质 (1)：对族 𝒦 中一切测度一致。 -/
def im_prop1 (𝒦 : Set (ProbabilityMeasure X)) : Prop :=
  ∀ U : Set X, IsOpen U → ∀ ε : ℝ, 0 < ε →
    ∃ K : Set X, IsCompact K ∧ K ⊆ U ∧
      ∀ μ ∈ 𝒦, ((μ : Measure X) U).toReal - ((μ : Measure X) K).toReal ≤ ε

/-- 开集求值映射。 -/
def im_eval (U : Set X) (μ : ProbabilityMeasure X) : ℝ := ((μ : Measure X) U).toReal

theorem im_mem_M_iff {μ : ProbabilityMeasure X} :
    μ ∈ im_M T ↔ Im_Inv (im_Tm T) (μ : Measure X) := by
  constructor
  · intro h
    refine ⟨inferInstance, fun i => ?_⟩
    have := congrArg (fun ρ : ProbabilityMeasure X => (ρ : Measure X)) (h i)
    simpa [im_Tm, ProbabilityMeasure.toMeasure_map] using this
  · intro h i
    apply ProbabilityMeasure.toMeasure_injective
    simpa [im_Tm, ProbabilityMeasure.toMeasure_map] using h.inv i

/-- ℳ 弱-* 闭：每个同胚的不变条件是闭条件之交。 -/
theorem im_M_isClosed : IsClosed (im_M T) := by
  have : im_M T = ⋂ i, {μ : ProbabilityMeasure X | μ.map (T i) = μ} := by
    ext μ; simp [im_M]
  rw [this]
  exact isClosed_iInter fun i =>
    isClosed_eq (ProbabilityMeasure.continuous_map (T i).continuous) continuous_id

theorem im_M_isCompact : IsCompact (im_M T) := im_M_isClosed.isCompact

/-- 单测度正则性：开集内紧集逼近（原文有限方向与无限方向共用）。 -/
theorem im_exists_compact {μ : Measure X} [IsProbabilityMeasure μ] {U : Set X}
    (hU : IsOpen U) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : Set X, IsCompact K ∧ K ⊆ U ∧ (μ U).toReal - (μ K).toReal ≤ ε := by
  obtain ⟨K, hKU, hK, hlt⟩ := hU.measurableSet.exists_isCompact_lt_add
    (measure_ne_top μ U) (ENNReal.ofReal_pos.2 hε).ne'
  refine ⟨K, hK, hKU, ?_⟩
  have h1 : (μ U).toReal < (μ K).toReal + ε := by
    have := ENNReal.toReal_lt_toReal (measure_ne_top μ U)
      (by finiteness) |>.2 hlt
    simpa [ENNReal.toReal_add (measure_ne_top μ K) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hε.le] using this
  linarith

/-- Portmanteau 实数版：闭集上 limsup 不超过极限测度。 -/
theorem im_limsup_le {μs : ℕ → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (hlim : Tendsto μs atTop (𝓝 μ)) {F : Set X} (hF : IsClosed F) :
    limsup (fun n => ((μs n : Measure X) F).toReal) atTop ≤ ((μ : Measure X) F).toReal := by
  have h := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hlim hF
  by_contra hcon
  push Not at hcon
  obtain ⟨a, ha1, ha2⟩ := exists_between hcon
  have hfreq : ∃ᶠ n in atTop, a < ((μs n : Measure X) F).toReal := by
    by_contra hf
    rw [not_frequently] at hf
    have hle := limsup_le_of_le (u := fun n => ((μs n : Measure X) F).toReal)
      (IsCoboundedUnder.of_frequently_ge (a := 0)
        (Frequently.of_forall fun n => ENNReal.toReal_nonneg))
      (hf.mono fun n hn => le_of_not_gt hn)
    linarith
  have hle : ENNReal.ofReal a ≤ limsup (fun n => (μs n : Measure X) F) atTop :=
    le_limsup_of_frequently_le' (hfreq.mono fun n hn => by
      rw [ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)]; exact hn.le)
  have h2 : ENNReal.ofReal a ≤ (μ : Measure X) F := hle.trans h
  rw [ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)] at h2
  linarith

/-- Portmanteau 实数版：开集上 liminf 不低于极限测度。 -/
theorem im_le_liminf {μs : ℕ → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (hlim : Tendsto μs atTop (𝓝 μ)) {U : Set X} (hU : IsOpen U) :
    ((μ : Measure X) U).toReal ≤ liminf (fun n => ((μs n : Measure X) U).toReal) atTop := by
  have h := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim hU
  by_contra hcon
  push Not at hcon
  obtain ⟨a, ha1, ha2⟩ := exists_between hcon
  have hfreq : ∃ᶠ n in atTop, ((μs n : Measure X) U).toReal < a := by
    by_contra hf
    rw [not_frequently] at hf
    have hge := le_liminf_of_le (u := fun n => ((μs n : Measure X) U).toReal)
      (IsCoboundedUnder.of_frequently_le (a := 1)
        (Frequently.of_forall fun n => by
          have := prob_le_one (μ := (μs n : Measure X)) (s := U)
          exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using this)))
      (hf.mono fun n hn => le_of_not_gt hn)
    linarith
  have hge : liminf (fun n => (μs n : Measure X) U) atTop ≤ ENNReal.ofReal a :=
    liminf_le_of_frequently_le' (hfreq.mono fun n hn => by
      rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
      exact ENNReal.ofReal_le_ofReal hn.le)
  have h2 : (μ : Measure X) U ≤ ENNReal.ofReal a := h.trans hge
  have h3 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h2
  have ha0 : (0:ℝ) ≤ a := le_trans (le_liminf_of_le
      (IsCoboundedUnder.of_frequently_le (a := 1)
        (Frequently.of_forall fun n => by
          have := prob_le_one (μ := (μs n : Measure X)) (s := U)
          exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using this)))
      (Eventually.of_forall fun n => ENNReal.toReal_nonneg)) ha1.le
  rw [ENNReal.toReal_ofReal ha0] at h3
  linarith


/-! ## 有限方向：积分泛函嵌入与 Krein–Milman（原文路线） -/

/-- 积分泛函嵌入：测度 ↦ (f ↦ ∫ f dμ)，值域为 Pi 型局部凸空间。 -/
noncomputable def im_phi (μ : Measure X) : (X →ᵇ ℝ) → ℝ := fun f => ∫ x, f x ∂μ

theorem im_phi_inj {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : im_phi μ = im_phi ν) : μ = ν :=
  ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => congrFun h f

theorem im_integral_add_smul {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {a b : ℝ≥0∞} (ha : a ≠ ∞) (hb : b ≠ ∞) (f : X →ᵇ ℝ) :
    ∫ x, f x ∂(a • μ + b • ν) = a.toReal * ∫ x, f x ∂μ + b.toReal * ∫ x, f x ∂ν := by
  haveI : IsFiniteMeasure (a • μ) := ⟨by rw [smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top (lt_top_iff_ne_top.2 ha) (measure_lt_top μ _)⟩
  haveI : IsFiniteMeasure (b • ν) := ⟨by rw [smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top (lt_top_iff_ne_top.2 hb) (measure_lt_top ν _)⟩
  rw [integral_add_measure (f.integrable _) (f.integrable _),
    integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul]

theorem im_phi_add_smul {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {a b : ℝ≥0∞} (ha : a ≠ ∞) (hb : b ≠ ∞) :
    im_phi (a • μ + b • ν) = a.toReal • im_phi μ + b.toReal • im_phi ν := by
  funext f
  simp [im_phi, im_integral_add_smul ha hb f, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

/-- ℳ 在积分泛函嵌入下的像。 -/
noncomputable def im_M' (T : ι → X ≃ₜ X) : Set ((X →ᵇ ℝ) → ℝ) :=
  im_phi '' {μ : Measure X | Im_Inv (im_Tm T) μ}

theorem im_M'_eq_image : im_M' T = (fun μ : ProbabilityMeasure X => im_phi μ) '' im_M T := by
  ext y
  constructor
  · rintro ⟨μ, hμ, rfl⟩
    haveI := hμ.prob
    exact ⟨Measure.toProbabilityMeasure μ, im_mem_M_iff.2 (by simpa using hμ), by simp [im_phi]⟩
  · rintro ⟨μ, hμ, rfl⟩
    exact ⟨(μ : Measure X), im_mem_M_iff.1 hμ, rfl⟩

theorem im_M'_isCompact : IsCompact (im_M' T) := by
  rw [im_M'_eq_image]
  apply im_M_isCompact.image
  apply continuous_pi fun f => ?_
  exact ProbabilityMeasure.continuous_integral_boundedContinuousFunction f

/-- 实系数凸组合的不变概率测度。 -/
theorem im_inv_combo {μ ν : Measure X} (hμ : Im_Inv (im_Tm T) μ) (hν : Im_Inv (im_Tm T) ν)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    Im_Inv (im_Tm T) (ENNReal.ofReal a • μ + ENNReal.ofReal b • ν) := by
  haveI := hμ.prob; haveI := hν.prob
  constructor
  · constructor
    simp [add_apply, smul_apply, smul_eq_mul, measure_univ,
      ← ENNReal.ofReal_add ha hb, hab]
  · intro i
    rw [Measure.map_add _ _ ((im_Tm T i).measurable),
      Measure.map_smul _ ((im_Tm T i).measurable.aemeasurable),
      Measure.map_smul _ ((im_Tm T i).measurable.aemeasurable), hμ.inv i, hν.inv i]

theorem im_M'_convex : Convex ℝ (im_M' T) := by
  rintro _ ⟨μ, hμ, rfl⟩ _ ⟨ν, hν, rfl⟩ a b ha hb hab
  haveI := hμ.prob; haveI := hν.prob
  refine ⟨ENNReal.ofReal a • μ + ENNReal.ofReal b • ν, im_inv_combo hμ hν ha hb hab, ?_⟩
  rw [im_phi_add_smul ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb]

/-- 极端点对应：Φμ 是像集的极端点 ⟺ μ 是极端不变测度。 -/
theorem im_phi_mem_extremePoints {μ : Measure X} (hμ : Im_Inv (im_Tm T) μ) :
    im_phi μ ∈ (im_M' T).extremePoints ℝ ↔ Im_Extreme (im_Tm T) μ := by
  haveI := hμ.prob
  constructor
  · intro h
    refine ⟨hμ, fun ν₁ ν₂ h₁ h₂ a b hab ha hb hdecomp => ?_⟩
    haveI := h₁.prob; haveI := h₂.prob
    have ha' : a ≠ ∞ := by
      rintro rfl; simp at hab
    have hb' : b ≠ ∞ := by
      rintro rfl; simp at hab
    have hseg : im_phi μ ∈ openSegment ℝ (im_phi ν₁) (im_phi ν₂) := by
      refine ⟨a.toReal, b.toReal, ENNReal.toReal_pos ha ha', ENNReal.toReal_pos hb hb', ?_, ?_⟩
      · have := congrArg ENNReal.toReal hab
        rwa [ENNReal.toReal_add ha' hb', ENNReal.toReal_one] at this
      · rw [hdecomp, im_phi_add_smul ha' hb']
    have := (mem_extremePoints_iff_left.1 h).2 _ ⟨ν₁, h₁, rfl⟩ _ ⟨ν₂, h₂, rfl⟩ hseg
    exact im_phi_inj this
  · intro h
    refine ⟨⟨μ, hμ, rfl⟩, ?_⟩
    rintro _ ⟨ν₁, h₁, rfl⟩ _ ⟨ν₂, h₂, rfl⟩ ⟨a, b, ha, hb, hab, hseg⟩
    haveI := h₁.prob; haveI := h₂.prob
    have hdecomp : μ = ENNReal.ofReal a • ν₁ + ENNReal.ofReal b • ν₂ := by
      haveI := (im_inv_combo h₁ h₂ ha.le hb.le hab).prob
      apply im_phi_inj
      rw [im_phi_add_smul ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal ha.le, ENNReal.toReal_ofReal hb.le, ← hseg]
    have := h.extreme ν₁ ν₂ h₁ h₂ _ _
      (by rw [← ENNReal.ofReal_add ha.le hb.le, hab, ENNReal.ofReal_one])
      (ENNReal.ofReal_pos.2 ha).ne' (ENNReal.ofReal_pos.2 hb).ne' hdecomp
    rw [this]

/-- 有限和测度下有界连续函数可积。 -/
theorem im_integrable_finset_sum_measure {ι' : Type*} (t : Finset ι')
    (ρ : ι' → Measure X) (f : X →ᵇ ℝ)
    (hf : ∀ i ∈ t, Integrable f (ρ i)) :
    Integrable f (∑ i ∈ t, ρ i) := by
  classical
  induction t using Finset.induction with
  | empty => simpa using (integrable_zero_measure (f := f))
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add_measure
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

/-- 有限和测度的积分逐项拆开。 -/
theorem im_integral_finset_sum_measure {ι' : Type*} (t : Finset ι')
    (ρ : ι' → Measure X) (f : X →ᵇ ℝ)
    (hf : ∀ i ∈ t, Integrable f (ρ i)) :
    ∫ x, f x ∂(∑ i ∈ t, ρ i) = ∑ i ∈ t, ∫ x, f x ∂(ρ i) := by
  classical
  induction t using Finset.induction with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      integral_add_measure (hf a (Finset.mem_insert_self a t))
        (im_integrable_finset_sum_measure t ρ f (fun i hi => hf i (Finset.mem_insert_of_mem hi))),
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

/-- 有限个极端点时每个不变测度都是极端测度的凸组合（Krein–Milman）。 -/
theorem im_exists_combo (hfin : (im_ext T).Finite) {μ : Measure X}
    (hμ : Im_Inv (im_Tm T) μ) :
    ∃ (ι' : Type) (_ : Fintype ι') (w : ι' → ℝ) (ν : ι' → Measure X),
      (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ (∀ i, ν i ∈ im_ext T) ∧
      μ = ∑ i, ENNReal.ofReal (w i) • ν i := by
  haveI := hμ.prob
  have hfin' : ((im_M' T).extremePoints ℝ).Finite := by
    apply Set.Finite.subset (hfin.image im_phi)
    intro y hy
    obtain ⟨ν, hν, rfl⟩ := extremePoints_subset hy
    exact ⟨ν, (im_phi_mem_extremePoints hν).1 hy, rfl⟩
  have hKM := closure_convexHull_extremePoints (s := im_M' T) im_M'_isCompact im_M'_convex
  rw [(hfin'.isCompact_convexHull ℝ).isClosed.closure_eq] at hKM
  have hmem : im_phi μ ∈ convexHull ℝ ((im_M' T).extremePoints ℝ) := by
    rw [hKM]; exact ⟨μ, hμ, rfl⟩
  rw [mem_convexHull_iff_exists_fintype] at hmem
  obtain ⟨ι', _, w, z, hw₀, hw₁, hz, hsum⟩ := hmem
  have hchoice : ∀ i, ∃ ν : Measure X, Im_Inv (im_Tm T) ν ∧ im_phi ν = z i := by
    intro i
    obtain ⟨ν, hν, hνz⟩ := extremePoints_subset (hz i)
    exact ⟨ν, hν, hνz⟩
  choose ν hνinv hνz using hchoice
  refine ⟨ι', inferInstance, w, ν, hw₀, hw₁, fun i => ?_, ?_⟩
  · exact (im_phi_mem_extremePoints (hνinv i)).1 (by rw [hνz i]; exact hz i)
  · haveI : IsProbabilityMeasure (∑ i, ENNReal.ofReal (w i) • ν i) := ⟨by
      simp [Finset.sum_apply, smul_apply, smul_eq_mul,
        (fun i => (hνinv i).prob.measure_univ),
        ← ENNReal.ofReal_sum_of_nonneg (fun i _ => hw₀ i), hw₁]⟩
    apply im_phi_inj
    funext f
    have h1 : im_phi μ f = ∑ i, w i * im_phi (ν i) f := by
      have h := congrFun hsum.symm f
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hνz] using h
    have h2 : im_phi (∑ i, ENNReal.ofReal (w i) • ν i) f
        = ∑ i, w i * im_phi (ν i) f := by
      simp only [im_phi]
      rw [im_integral_finset_sum_measure]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal (hw₀ i)]
      · intro i _
        haveI := (hνinv i).prob
        haveI : IsFiniteMeasure (ENNReal.ofReal (w i) • ν i) :=
          ⟨by rw [smul_apply, smul_eq_mul]
              exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
        exact f.integrable _
    rw [h1, h2]

/-- 有限方向：极端点有限 ⟹ 一致内逼近 (1)。
K 取全部极端测度各自逼近紧集的有限并，凸组合线性给出一致估计。 -/
theorem im_prop1_of_finite (hfin : (im_ext T).Finite) : im_prop1 (im_M T) := by
  intro U hU ε hε
  have hK : ∀ ν ∈ hfin.toFinset, ∃ K : Set X, IsCompact K ∧ K ⊆ U ∧
      (ν U).toReal - (ν K).toReal ≤ ε := by
    intro ν hν
    haveI := (hfin.mem_toFinset.1 hν).inv.prob
    exact im_exists_compact hU hε
  choose! K hKcomp hKU hKε using hK
  refine ⟨⋃ ν ∈ hfin.toFinset, K ν,
    Finset.isCompact_biUnion _ (fun ν hν => hKcomp ν hν),
    (fun x hx => by obtain ⟨ν, hν, hx⟩ := Set.mem_iUnion₂.1 hx; exact hKU ν hν hx), fun μ hμ => ?_⟩
  obtain ⟨ι', _, w, ν, hw₀, hw₁, hνext, hμeq⟩ :=
    im_exists_combo hfin (im_mem_M_iff.1 hμ)
  have hval : ∀ s : Set X, ((μ : Measure X) s).toReal
      = ∑ i, w i * (ν i s).toReal := by
    intro s
    have h1 : (μ : Measure X) s = ∑ i, ENNReal.ofReal (w i) * ν i s := by
      rw [hμeq]
      simp [Finset.sum_apply, smul_apply, smul_eq_mul]
    rw [h1, ENNReal.toReal_sum (fun i _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (by haveI := (hνext i).inv.prob; exact measure_ne_top _ _))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hw₀ i)]
  rw [hval U, hval, ← Finset.sum_sub_distrib]
  calc ∑ i, (w i * (ν i U).toReal - w i * (ν i (⋃ ν ∈ hfin.toFinset, K ν)).toReal)
      = ∑ i, w i * ((ν i U).toReal - (ν i (⋃ ν ∈ hfin.toFinset, K ν)).toReal) := by
        exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ ∑ i, w i * ε := by
        refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hw₀ i)
        have hνi : ν i ∈ hfin.toFinset := hfin.mem_toFinset.2 (hνext i)
        haveI := (hνext i).inv.prob
        have hmono : (ν i (K (ν i))).toReal
            ≤ (ν i (⋃ ν ∈ hfin.toFinset, K ν)).toReal :=
          ENNReal.toReal_mono (measure_ne_top _ _)
            (measure_mono (subset_biUnion_of_mem hνi))
        have := hKε (ν i) hνi
        linarith
    _ = ε := by rw [← Finset.sum_mul, hw₁, one_mul]


/-! ## 无限方向：弱-* 收敛子列与定量障碍（原文路线） -/

/-- 无限个极端点时的障碍开集：任一紧子集 K⊆U 都有不变测度使
μU − μK 任意接近至少 1 − 2δ。 -/
theorem im_obstruction (hinf : (im_ext T).Infinite) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ < 1 / 2) :
    ∃ U : Set X, IsOpen U ∧ ∀ K : Set X, IsCompact K → K ⊆ U → ∀ η : ℝ, 0 < η →
      ∃ μ ∈ im_M T, 1 - 2 * δ - η ≤ im_eval U μ - im_eval K μ := by
  -- 不同极端测度序列
  obtain ⟨ν₀, hν₀inj, hν₀ext⟩ :
      ∃ ν : ℕ → Measure X, Function.Injective ν ∧ ∀ n, ν n ∈ im_ext T :=
    ⟨fun n => ((hinf.natEmbedding (im_ext T)) n : Measure X),
     Subtype.coe_injective.comp (hinf.natEmbedding (im_ext T)).injective,
     fun n => ((hinf.natEmbedding (im_ext T)) n).2⟩
  -- 看作概率测度，取弱-* 收敛子列
  set μs₀ : ℕ → ProbabilityMeasure X := fun n =>
    @Measure.toProbabilityMeasure X _ (ν₀ n) (hν₀ext n).inv.prob with hμs₀
  have hcoe : ∀ n, (μs₀ n : Measure X) = ν₀ n := fun n =>
    @Measure.coe_toProbabilityMeasure X _ (ν₀ n) (hν₀ext n).inv.prob
  have hμs₀M : ∀ n, μs₀ n ∈ im_M T := fun n =>
    im_mem_M_iff.2 (by rw [hcoe n]; exact (hν₀ext n).inv)
  obtain ⟨μ, φ, hφ, hlim⟩ := CompactSpace.tendsto_subseq μs₀
  have hμM : μ ∈ im_M T :=
    im_M_isClosed.mem_of_tendsto hlim (Eventually.of_forall fun n => hμs₀M (φ n))
  -- 重标记子列
  set ν : ℕ → Measure X := fun n => ν₀ (φ n) with hνdef
  set μs : ℕ → ProbabilityMeasure X := fun n => μs₀ (φ n) with hμsdef
  have hνext : ∀ n, ν n ∈ im_ext T := fun n => hν₀ext (φ n)
  have hνinj : Function.Injective ν := hν₀inj.comp hφ.injective
  have hμscoe : ∀ n, (μs n : Measure X) = ν n := fun n => hcoe (φ n)
  have hμsM : ∀ n, μs n ∈ im_M T := fun n => hμs₀M (φ n)
  -- 两两奇异给出 B n m：ν n 全测、ν m 零测
  have hB : ∀ n m : ℕ, n ≠ m → ∃ B : Set X, MeasurableSet B ∧ ν n B = 1 ∧ ν m B = 0 := by
    intro n m hnm
    haveI := (hνext n).inv.prob; haveI := (hνext m).inv.prob
    obtain ⟨s, hs, h1, h2⟩ := im_singular_of_extreme (hνext n) (hνext m)
      (fun h => hnm (hνinj h))
    refine ⟨sᶜ, hs.compl, ?_, h2⟩
    rw [measure_compl hs (measure_ne_top _ _), h1]
    simp
  choose! B hBmeas hB1 hB0 using hB
  -- F n = ⋂_{m≠n} B n m
  set F : ℕ → Set X := fun n => ⋂ m, ⋂ _ : m ≠ n, B n m with hFdef
  have hFmeas : ∀ n, MeasurableSet (F n) := fun n =>
    MeasurableSet.iInter fun m => MeasurableSet.iInter fun hmn => hBmeas n m (Ne.symm hmn)
  have hF1 : ∀ n, ν n (F n) = 1 := by
    intro n
    haveI := (hνext n).inv.prob
    have hcompl : ν n (F n)ᶜ = 0 := by
      rw [hFdef]
      simp only [compl_iInter]
      apply measure_iUnion_null fun m => measure_iUnion_null fun hmn => ?_
      rw [measure_compl (hBmeas n m (Ne.symm hmn)) (measure_ne_top _ _), hB1 n m (Ne.symm hmn)]
      simp
    have h := measure_add_measure_compl (μ := ν n) (hFmeas n)
    rw [hcompl, measure_univ, add_zero] at h
    exact h
  have hF0 : ∀ n m : ℕ, m ≠ n → ν m (F n) = 0 := by
    intro n m hmn
    apply measure_mono_null _ (hB0 n m (Ne.symm hmn))
    exact iInter_subset_of_subset m (iInter_subset _ hmn)
  -- E n = F n ∖ ⋃_{j<n} F j，两两不交且 ν n 全测
  set E : ℕ → Set X := fun n => F n \ ⋃ j, ⋃ _ : j < n, F j with hEdef
  have hEmeas : ∀ n, MeasurableSet (E n) := fun n =>
    (hFmeas n).diff (MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => hFmeas j)
  have hEdisj : Pairwise fun n m => Disjoint (E n) (E m) := by
    intro n m hnm
    wlog hlt : n < m generalizing n m
    · exact (this (Ne.symm hnm) (lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hnm))).symm
    rw [Set.disjoint_left]
    rintro x ⟨hxF, -⟩ ⟨-, hxE⟩
    exact hxE (mem_iUnion₂.2 ⟨n, hlt, hxF⟩)
  have hE1 : ∀ n, ν n (E n) = 1 := by
    intro n
    haveI := (hνext n).inv.prob
    have hnull : ν n (⋃ j, ⋃ _ : j < n, F j) = 0 :=
      measure_iUnion_null fun j => measure_iUnion_null fun hjn => hF0 j n (ne_of_lt hjn).symm
    have hle : ν n (F n) ≤ ν n (E n) + ν n (⋃ j, ⋃ _ : j < n, F j) := by
      refine (measure_mono (s := F n) (t := E n ∪ ⋃ j, ⋃ _ : j < n, F j) ?_).trans
        (measure_union_le _ _)
      intro x hx
      by_cases hx' : x ∈ ⋃ j, ⋃ _ : j < n, F j
      · exact Or.inr hx'
      · exact Or.inl ⟨hx, hx'⟩
    rw [hF1 n, hnull, add_zero] at hle
    exact le_antisymm prob_le_one hle
  -- a n = μ(E n) 可和，取尾段
  set a : ℕ → ℝ := fun n => ((μ : Measure X) (E n)).toReal with hadef
  have ha0 : ∀ n, 0 ≤ a n := fun n => ENNReal.toReal_nonneg
  have hsum_le : ∀ N : ℕ, ∑ n ∈ Finset.range N, a n ≤ 1 := by
    intro N
    have h1 : ∑ n ∈ Finset.range N, (μ : Measure X) (E n) ≤ 1 := by
      rw [← measure_biUnion_finset (fun n _ m _ hnm => hEdisj hnm) (fun n _ => hEmeas n)]
      exact prob_le_one
    have h2 := ENNReal.toReal_mono ENNReal.one_ne_top h1
    rw [ENNReal.toReal_sum (fun n _ => measure_ne_top _ _), ENNReal.toReal_one] at h2
    exact h2
  have hasum : Summable a := summable_of_sum_range_le ha0 hsum_le
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∑' m, a (N + m) < δ / 2 := by
    have htend : Tendsto (fun N => ∑ n ∈ Finset.range N, a n) atTop (𝓝 (∑' n, a n)) :=
      hasum.hasSum.tendsto_sum_nat
    obtain ⟨N, hN⟩ := (htend.eventually (eventually_gt_nhds
      (show ∑' n, a n - δ / 2 < ∑' n, a n by linarith))).exists
    refine ⟨N, ?_⟩
    have htail : ∑ n ∈ Finset.range N, a n + ∑' m, a (m + N) = ∑' n, a n :=
      hasum.sum_add_tsum_nat_add N
    have heq : (fun m => a (N + m)) = (fun m => a (m + N)) := by
      funext m; rw [add_comm]
    rw [heq]
    linarith
  -- C m ⊆ E (N+m) 紧、ν 全测近似；U m 开邻域 μ 测度小
  have hC : ∀ m, ∃ C : Set X, IsCompact C ∧ C ⊆ E (N + m) ∧
      1 - δ < (ν (N + m) C).toReal := by
    intro m
    haveI := (hνext (N + m)).inv.prob
    obtain ⟨C, hCE, hCcomp, hlt⟩ := (hEmeas (N + m)).exists_isCompact_lt_add
      (μ := ν (N + m)) (measure_ne_top _ _) (ENNReal.ofReal_pos.2 hδ0).ne'
    refine ⟨C, hCcomp, hCE, ?_⟩
    rw [hE1] at hlt
    have h2 := ENNReal.toReal_lt_toReal ENNReal.one_ne_top (by finiteness) |>.2 hlt
    simp only [ENNReal.toReal_one, ENNReal.toReal_add (measure_ne_top _ _)
      ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hδ0.le] at h2
    linarith
  choose C hCcomp hCE hCgt using hC
  have hU : ∀ m, ∃ U : Set X, IsOpen U ∧ C m ⊆ U ∧
      ((μ : Measure X) U).toReal < a (N + m) + (δ / 2) * (1 / 2) ^ (m + 1) := by
    intro m
    obtain ⟨U, hCU, hUopen, hlt⟩ := (C m).exists_isOpen_lt_of_lt
      ((μ : Measure X) (E (N + m)) + ENNReal.ofReal ((δ / 2) * (1 / 2) ^ (m + 1))) (by
        refine lt_of_le_of_lt (measure_mono (μ := (μ : Measure X)) (hCE m)) ?_
        exact ENNReal.lt_add_right (measure_ne_top _ _)
          (ENNReal.ofReal_pos.2 (by positivity)).ne')
    refine ⟨U, hUopen, hCU, ?_⟩
    have h2 := ENNReal.toReal_lt_toReal (measure_ne_top _ _) (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, ENNReal.ofReal_ne_top⟩) |>.2 hlt
    simp only [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (by positivity : (0:ℝ) ≤ (δ / 2) * (1 / 2) ^ (m + 1))] at h2
    exact h2
  choose U hUopen hCU hUlt using hU
  refine ⟨⋃ m, U m, isOpen_iUnion hUopen, fun K hKcomp hKU η hη => ?_⟩
  -- μ(U) ≤ δ
  have hbound_sum : Summable (fun m => a (N + m) + (δ / 2) * (1 / 2) ^ (m + 1)) := by
    apply Summable.add
    · have h := (summable_nat_add_iff N).2 hasum
      simpa [add_comm] using h
    · have h : Summable (fun m => (1 / 2 : ℝ) ^ m) :=
        summable_geometric_of_lt_one (by norm_num) (by norm_num)
      refine Summable.congr (h.mul_left ((δ / 2) * (1 / 2))) fun m => ?_
      rw [pow_succ]; ring
  have hμU : ((μ : Measure X) (⋃ m, U m)).toReal ≤ δ := by
    have h1 : (μ : Measure X) (⋃ m, U m)
        ≤ ENNReal.ofReal (∑' m, (a (N + m) + (δ / 2) * (1 / 2) ^ (m + 1))) := by
      rw [ENNReal.ofReal_tsum_of_nonneg
        (fun m => add_nonneg (ha0 _) (by positivity)) hbound_sum]
      refine (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun m => ?_)
      rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
      exact ENNReal.ofReal_le_ofReal (hUlt m).le
    have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
    rw [ENNReal.toReal_ofReal (tsum_nonneg fun m => add_nonneg (ha0 _) (by positivity))] at h2
    refine h2.trans ?_
    rw [Summable.tsum_add
      ((summable_nat_add_iff N).2 hasum |>.congr (fun m => by rw [add_comm]))
      (by refine Summable.congr
            ((summable_geometric_of_lt_one (show (0:ℝ) ≤ 1 / 2 by norm_num)
              (by norm_num)).mul_left ((δ / 2) * (1 / 2))) fun m => ?_
          rw [pow_succ]; ring)]
    have hgeo : ∑' m : ℕ, (δ / 2) * (1 / 2 : ℝ) ^ (m + 1) = δ / 2 := by
      rw [tsum_mul_left]
      have : ∑' m : ℕ, (1 / 2 : ℝ) ^ (m + 1) = 1 := by
        have h := (summable_geometric_of_lt_one (show (0:ℝ) ≤ 1 / 2 by norm_num)
          (by norm_num)).sum_add_tsum_nat_add 1
        rw [tsum_geometric_of_lt_one (show (0:ℝ) ≤ 1 / 2 by norm_num) (by norm_num)] at h
        simp only [Finset.range_one, Finset.sum_singleton, pow_zero] at h
        norm_num at h
        linarith
      rw [this, mul_one]
    rw [hgeo]
    linarith [hN]
  -- Portmanteau：ν (N+m) 在 K 上最终 ≤ δ + η
  have hlim' : Tendsto (fun m => μs (N + m)) atTop (𝓝 μ) :=
    hlim.comp (tendsto_atTop_mono (fun m => Nat.le_add_left m N) tendsto_id)
  have hlimsup := im_limsup_le hlim' hKcomp.isClosed
  have hμK : ((μ : Measure X) K).toReal ≤ δ :=
    le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hKU)) hμU
  have hev : ∀ᶠ m in atTop, ((μs (N + m) : Measure X) K).toReal < δ + η :=
    eventually_lt_of_limsup_lt (lt_of_le_of_lt (hlimsup.trans hμK) (by linarith))
      ⟨1, by
        rw [eventually_map]
        exact Eventually.of_forall fun m => show ((μs (N + m) : Measure X) K).toReal ≤ 1 from
          ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)⟩
  obtain ⟨m, hm⟩ := hev.exists
  refine ⟨μs (N + m), hμsM (N + m), ?_⟩
  have hνU : 1 - δ < im_eval (⋃ m, U m) (μs (N + m)) := by
    haveI := (hνext (N + m)).inv.prob
    rw [im_eval, hμscoe]
    refine lt_of_lt_of_le (hCgt m) (ENNReal.toReal_mono (measure_ne_top _ _) ?_)
    exact measure_mono ((hCU m).trans (subset_iUnion U m))
  have hνK : im_eval K (μs (N + m)) < δ + η := hm
  linarith

/-- 无限方向：极端点无限 ⟹ (1) 失败。 -/
theorem im_not_prop1_of_infinite (hinf : (im_ext T).Infinite) :
    ¬ im_prop1 (im_M T) := by
  obtain ⟨U, hU, hobs⟩ := im_obstruction hinf (show (0:ℝ) < 1 / 4 by norm_num)
    (by norm_num)
  intro hprop
  obtain ⟨K, hKcomp, hKU, hK⟩ := hprop U hU (1 / 4) (by norm_num)
  obtain ⟨μ, hμM, hμ⟩ := hobs K hKcomp hKU (1 / 8) (by norm_num)
  have := hK μ hμM
  simp only [im_eval] at hμ this
  linarith

/-- 主定理 (1)：一致内逼近 ⟺ 极端不变概率测度有限个。 -/
theorem im_prop1_iff_finite : im_prop1 (im_M T) ↔ (im_ext T).Finite := by
  constructor
  · intro h
    by_contra hfin
    exact im_not_prop1_of_infinite hfin h
  · exact im_prop1_of_finite


/-! ## 定量式 (2) -/

/-- sup_U inf_K sup_μ (μU − μK)。 -/
noncomputable def im_gap (T : ι → X ≃ₜ X) : ℝ :=
  ⨆ U : {U : Set X // IsOpen U},
    ⨅ K : {K : Set X // IsCompact K ∧ K ⊆ U.1},
      ⨆ μ : im_M T, im_eval U.1 μ.1 - im_eval K.1 μ.1

theorem im_eval_le_one (U : Set X) (μ : ProbabilityMeasure X) : im_eval U μ ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)

theorem im_eval_nonneg (U : Set X) (μ : ProbabilityMeasure X) : 0 ≤ im_eval U μ :=
  ENNReal.toReal_nonneg

theorem im_diff_le_one {U K : Set X} (μ : ProbabilityMeasure X) :
    im_eval U μ - im_eval K μ ≤ 1 := by
  have := im_eval_le_one U μ
  have := im_eval_nonneg K μ
  linarith

theorem im_diff_nonneg {U K : Set X} (hKU : K ⊆ U) (μ : ProbabilityMeasure X) :
    0 ≤ im_eval U μ - im_eval K μ := by
  have h : ((μ : Measure X) K).toReal ≤ ((μ : Measure X) U).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hKU)
  simp only [im_eval]
  linarith

theorem im_bddAbove_diff (U K : Set X) :
    BddAbove (Set.range fun μ : im_M T => im_eval U μ.1 - im_eval K μ.1) :=
  ⟨1, by rintro _ ⟨μ, rfl⟩; exact im_diff_le_one μ.1⟩

theorem im_sup_diff_le_one (U K : Set X) :
    (⨆ μ : im_M T, im_eval U μ.1 - im_eval K μ.1) ≤ 1 := by
  rcases isEmpty_or_nonempty (im_M T) with h | h
  · simp
  · exact ciSup_le fun μ => im_diff_le_one μ.1

theorem im_sup_diff_nonneg {U K : Set X} (hKU : K ⊆ U) :
    0 ≤ ⨆ μ : im_M T, im_eval U μ.1 - im_eval K μ.1 := by
  by_cases hne : Nonempty (im_M T)
  · obtain ⟨μ⟩ := hne
    exact le_trans (im_diff_nonneg hKU μ.1)
      (le_ciSup (im_bddAbove_diff U K) μ)
  · haveI := not_nonempty_iff.1 hne
    simp

theorem im_inf_sup_le_one (U : {U : Set X // IsOpen U}) :
    (⨅ K : {K : Set X // IsCompact K ∧ K ⊆ U.1},
      ⨆ μ : im_M T, im_eval U.1 μ.1 - im_eval K.1 μ.1) ≤ 1 :=
  le_trans (ciInf_le ⟨0, by
    rintro _ ⟨K, rfl⟩
    exact im_sup_diff_nonneg K.2.2⟩ ⟨∅, isCompact_empty, empty_subset _⟩)
    (im_sup_diff_le_one _ _)

/-- 定量式 (2)：极端点无限时 gap = 1。 -/
theorem im_gap_eq_one_of_infinite (hinf : (im_ext T).Infinite) : im_gap T = 1 := by
  haveI : Nonempty {U : Set X // IsOpen U} := ⟨⟨∅, isOpen_empty⟩⟩
  apply le_antisymm
  · exact ciSup_le fun U => im_inf_sup_le_one U
  · -- 任给 ε>0，取 δ 小，障碍开集给出 gap ≥ 1 − ε
    refine le_of_forall_pos_le_add fun ε hε => ?_
    set δ := min (ε / 4) (1 / 4) with hδdef
    have hδ0 : 0 < δ := lt_min (by linarith) (by norm_num)
    have hδ : δ < 1 / 2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    obtain ⟨U, hU, hobs⟩ := im_obstruction hinf hδ0 hδ
    have hbdd : BddAbove (Set.range fun U' : {U : Set X // IsOpen U} =>
        ⨅ K : {K : Set X // IsCompact K ∧ K ⊆ U'.1},
          ⨆ μ : im_M T, im_eval U'.1 μ.1 - im_eval K.1 μ.1) :=
      ⟨1, by rintro _ ⟨U', rfl⟩; exact im_inf_sup_le_one U'⟩
    have hUle : (⨅ K : {K : Set X // IsCompact K ∧ K ⊆ U},
        ⨆ μ : im_M T, im_eval U μ.1 - im_eval K.1 μ.1) ≤ im_gap T :=
      le_ciSup hbdd ⟨U, hU⟩
    have hge : 1 - 2 * δ ≤ ⨅ K : {K : Set X // IsCompact K ∧ K ⊆ U},
        ⨆ μ : im_M T, im_eval U μ.1 - im_eval K.1 μ.1 := by
      haveI : Nonempty {K : Set X // IsCompact K ∧ K ⊆ U} :=
        ⟨⟨∅, isCompact_empty, empty_subset U⟩⟩
      refine le_ciInf fun K => ?_
      refine le_of_forall_pos_le_add fun η hη => ?_
      obtain ⟨μ, hμM, hμ⟩ := hobs K.1 K.2.1 K.2.2 η hη
      have hle : im_eval U μ - im_eval K.1 μ
          ≤ ⨆ μ' : im_M T, im_eval U μ'.1 - im_eval K.1 μ'.1 :=
        le_ciSup (im_bddAbove_diff U K.1) ⟨μ, hμM⟩
      linarith
    have hδε : δ ≤ ε / 4 := min_le_left _ _
    linarith

/-! ## 连续性等价形式（原文：任意非空弱-* 紧族） -/

/-- (1) 对族 𝒦 成立 ⟺ 每开集求值映射在 𝒦 上连续。 -/
theorem im_prop1_iff_continuous {𝒦 : Set (ProbabilityMeasure X)}
    (h𝒦comp : IsCompact 𝒦) (h𝒦ne : 𝒦.Nonempty) :
    im_prop1 𝒦 ↔ ∀ U : Set X, IsOpen U →
      Continuous fun μ : 𝒦 => im_eval U μ.1 := by
  constructor
  · intro hprop U hU
    apply SeqContinuous.continuous
    intro μs μ hlim
    have hlim' : Tendsto (fun n => (μs n).1) atTop (𝓝 μ.1) :=
      (continuous_subtype_val.tendsto μ).comp hlim
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hKcomp, hKU, hK⟩ := hprop U hU (ε / 3) (by linarith)
    have hlimsup := im_limsup_le hlim' hKcomp.isClosed
    have hev1 : ∀ᶠ n in atTop, (((μs n).1 : Measure X) K).toReal
        < ((μ.1 : Measure X) K).toReal + ε / 3 :=
      eventually_lt_of_limsup_lt (lt_of_le_of_lt hlimsup (by linarith))
        ⟨1, by
          rw [eventually_map]
          exact Eventually.of_forall fun n =>
            ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)⟩
    have hliminf := im_le_liminf hlim' hU
    have hev2 : ∀ᶠ n in atTop, ((μ.1 : Measure X) U).toReal - ε / 3
        < (((μs n).1 : Measure X) U).toReal :=
      eventually_lt_of_lt_liminf (lt_of_lt_of_le (by linarith) hliminf)
        ⟨0, by
          rw [eventually_map]
          exact Eventually.of_forall fun n => ENNReal.toReal_nonneg⟩
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hev1.and hev2)
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨hn1, hn2⟩ := hN n hn
    have hdiff := hK (μs n).1 (μs n).2
    have hKle : ((μ.1 : Measure X) K).toReal ≤ ((μ.1 : Measure X) U).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hKU)
    simp only [Function.comp_apply, im_eval, Real.dist_eq]
    rw [abs_lt]
    constructor <;> linarith
  · intro hcont U hU ε hε
    by_cases hUuniv : U = Set.univ
    · refine ⟨Set.univ, isCompact_univ, hUuniv.ge, fun μ _ => ?_⟩
      rw [hUuniv]
      simp [hε.le]
    -- h_n(x) = min 1 (n · dist(x, Uᶜ))，Dini 定理
    set h : ℕ → X → ℝ := fun n x => min 1 (n * Metric.infDist x Uᶜ) with hhdef
    have hcont_h : ∀ n, Continuous (h n) := fun n =>
      continuous_const.min (continuous_const.mul (Metric.continuous_infDist_pt Uᶜ))
    have h01 : ∀ n x, 0 ≤ h n x ∧ h n x ≤ 1 := fun n x =>
      ⟨le_min zero_le_one (mul_nonneg (Nat.cast_nonneg n) Metric.infDist_nonneg),
       min_le_left _ _⟩
    have hUcompl_ne : Uᶜ.Nonempty := by
      rcases Uᶜ.eq_empty_or_nonempty with hc | hc
      · exfalso
        apply hUuniv
        ext x
        constructor
        · intro _; trivial
        · intro _
          by_contra hx
          have hxc : x ∈ Uᶜ := hx
          rw [hc] at hxc
          exact hxc
      · exact hc
    have hdist : ∀ x, x ∉ U → Metric.infDist x Uᶜ = 0 := fun x hx =>
      Metric.infDist_zero_of_mem_closure (subset_closure hx)
    have hlim_h : ∀ x, Tendsto (fun n => h n x) atTop (𝓝 (U.indicator (fun _ => (1:ℝ)) x)) := by
      intro x
      by_cases hx : x ∈ U
      · have hd : 0 < Metric.infDist x Uᶜ :=
          (Metric.infDist_pos_iff_notMem_closure hUcompl_ne).1 (by
            simp [hU.isClosed_compl.closure_eq, hx])
        obtain ⟨N, hN⟩ := exists_nat_gt (Metric.infDist x Uᶜ)⁻¹
        have hev : ∀ᶠ n in atTop, h n x = 1 := by
          filter_upwards [eventually_ge_atTop N] with n hn
          rw [hhdef]
          simp only
          rw [min_eq_left]
          have hNd : (1:ℝ) < N * Metric.infDist x Uᶜ :=
            (inv_lt_iff_one_lt_mul₀ hd).1 hN
          have h1 : (1:ℝ) ≤ n * Metric.infDist x Uᶜ :=
            le_trans hNd.le (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hd.le)
          exact h1
        rw [Set.indicator_of_mem hx]
        exact tendsto_atTop_of_eventually_const (i₀ := N) (fun n hn => by
          have hNd : (1:ℝ) < N * Metric.infDist x Uᶜ :=
            (inv_lt_iff_one_lt_mul₀ hd).1 hN
          rw [hhdef]
          simp only
          rw [min_eq_left]
          exact le_trans hNd.le (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hd.le))
      · have : ∀ n, h n x = 0 := fun n => by
          rw [hhdef]; simp [hdist x hx]
        rw [Set.indicator_of_notMem hx]
        exact tendsto_const_nhds.congr' (Eventually.of_forall fun n => (this n).symm)
    -- F_n(ρ) = ∫ h_n dρ，逐点收敛到求值，Dini 给一致收敛
    set F : ℕ → ProbabilityMeasure X → ℝ :=
      fun n ρ => ∫ x, h n x ∂(ρ : Measure X) with hFdef
    have hFcont : ∀ n, ContinuousOn (F n) 𝒦 := by
      intro n
      set hbdd : BoundedContinuousFunction X ℝ :=
        BoundedContinuousFunction.mkOfBound ⟨h n, hcont_h n⟩ 1 (fun x y => by
          simp only [ContinuousMap.coe_mk]
          rw [Real.dist_eq, abs_sub_le_iff]
          have hx := h01 n x; have hy := h01 n y
          constructor <;> linarith) with hbdddef
      have hcontF : Continuous (F n) := by
        have hc := ProbabilityMeasure.continuous_integral_boundedContinuousFunction hbdd
        exact hc.congr fun ρ => by
          have hbb : ∀ x, hbdd x = h n x := fun x => by simp [hbdddef]
          simp [hFdef, hbb]
      exact hcontF.continuousOn
    have hFmono : ∀ ρ ∈ 𝒦, Monotone fun n => F n ρ := by
      intro ρ _ n₁ n₂ hn
      apply integral_mono_ae
      · exact ((BoundedContinuousFunction.mkOfBound ⟨h n₁, hcont_h n₁⟩ 1
          (fun x y => by
            simp only [ContinuousMap.coe_mk]
            rw [Real.dist_eq, abs_sub_le_iff]
            have hx := h01 n₁ x; have hy := h01 n₁ y
            constructor <;> linarith)).integrable _)
      · exact ((BoundedContinuousFunction.mkOfBound ⟨h n₂, hcont_h n₂⟩ 1
          (fun x y => by
            simp only [ContinuousMap.coe_mk]
            rw [Real.dist_eq, abs_sub_le_iff]
            have hx := h01 n₂ x; have hy := h01 n₂ y
            constructor <;> linarith)).integrable _)
      · exact Eventually.of_forall fun x =>
          min_le_min le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast hn)
            Metric.infDist_nonneg)
    have hFlim : ∀ ρ ∈ 𝒦, Tendsto (fun n => F n ρ) atTop (𝓝 (im_eval U ρ)) := by
      intro ρ _
      have hdom := tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
        (fun n => (hcont_h n).aestronglyMeasurable)
        (integrable_const (μ := (ρ : Measure X)) (1:ℝ))
        (fun n => Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (h01 n x).1]; exact (h01 n x).2)
        (Eventually.of_forall fun x => hlim_h x)
      have hint : ∫ x, U.indicator (fun _ => (1:ℝ)) x ∂(ρ : Measure X) = im_eval U ρ := by
        rw [integral_indicator_const _ hU.measurableSet]
        simp [im_eval, smul_eq_mul, ← ProbabilityMeasure.measureReal_eq_coe_coeFn,
          measureReal_def]
      rwa [hint] at hdom
    have hevalcont : ContinuousOn (fun ρ => im_eval U ρ) 𝒦 := by
      rw [continuousOn_iff_continuous_restrict]
      exact hcont U hU
    have hDini := Monotone.tendstoUniformlyOn_of_forall_tendsto h𝒦comp hFcont
      hFmono hevalcont hFlim
    obtain ⟨n, hn⟩ := (Metric.tendstoUniformlyOn_iff.1 hDini (ε / 2) (by linarith)).exists
    -- K = {h_n ≥ ε/2}
    refine ⟨{x | ε / 2 ≤ h n x}, ?_, ?_, fun ρ hρ => ?_⟩
    · exact (isClosed_le continuous_const (hcont_h n)).isCompact
    · intro x hx
      by_contra hxU
      have : h n x = 0 := by rw [hhdef]; simp [hdist x hxU]
      simp only [Set.mem_setOf_eq] at hx
      linarith
    · have hdistρ : dist (F n ρ) (im_eval U ρ) < ε / 2 := by rw [dist_comm]; exact hn ρ hρ
      have hFle : F n ρ ≤ im_eval {x | ε / 2 ≤ h n x} ρ + ε / 2 := by
        have hpoint : ∀ x, h n x ≤ {x | ε / 2 ≤ h n x}.indicator (fun _ => (1:ℝ)) x + ε / 2 := by
          intro x
          by_cases hx : x ∈ {x | ε / 2 ≤ h n x}
          · rw [Set.indicator_of_mem hx]
            linarith [(h01 n x).2, hε]
          · rw [Set.indicator_of_notMem hx, zero_add]
            simp only [Set.mem_setOf_eq, not_le] at hx
            linarith [hx.le]
        have hint1 : Integrable (h n) (ρ : Measure X) :=
          (BoundedContinuousFunction.mkOfBound ⟨h n, hcont_h n⟩ 1
            (fun x y => by
              simp only [ContinuousMap.coe_mk]
              rw [Real.dist_eq, abs_sub_le_iff]
              have hx := h01 n x; have hy := h01 n y
              constructor <;> linarith)).integrable _
        have hint2 : Integrable (fun x => {x | ε / 2 ≤ h n x}.indicator (fun _ => (1:ℝ)) x + ε / 2)
            (ρ : Measure X) :=
          ((integrable_const (1:ℝ)).indicator
            ((isClosed_le continuous_const (hcont_h n)).measurableSet)).add
            (integrable_const _)
        calc F n ρ ≤ ∫ x, ({x | ε / 2 ≤ h n x}.indicator (fun _ => (1:ℝ)) x + ε / 2)
                ∂(ρ : Measure X) :=
              integral_mono_ae hint1 hint2 (Eventually.of_forall hpoint)
          _ = im_eval {x | ε / 2 ≤ h n x} ρ + ε / 2 := by
              rw [integral_add ((integrable_const (1:ℝ)).indicator
                  ((isClosed_le continuous_const (hcont_h n)).measurableSet))
                (integrable_const _),
                integral_indicator_const _
                  ((isClosed_le continuous_const (hcont_h n)).measurableSet)]
              rw [integral_const]; simp [im_eval, smul_eq_mul, ← ProbabilityMeasure.measureReal_eq_coe_coeFn, measureReal_def]
      rw [Real.dist_eq] at hdistρ
      have h1 : im_eval U ρ ≤ F n ρ + ε / 2 := by
        have := abs_lt.1 hdistρ
        linarith [this.1]
      simp only [im_eval] at h1 hFle ⊢
      linarith


/-! ## 合并结论：有限维单形 -/

/-- 集合求值嵌入：μ ↦ (s ↦ μ(s))。 -/
noncomputable def im_psi (μ : Measure X) : Set X → ℝ := fun s => (μ s).toReal

/-- ℳ 非空时开集求值全连续 ⟺ 极端点有限。 -/
theorem im_continuous_iff_finite (hne : (im_M T).Nonempty) :
    (∀ U : Set X, IsOpen U → Continuous fun μ : im_M T => im_eval U μ.1)
      ↔ (im_ext T).Finite :=
  (im_prop1_iff_continuous im_M_isCompact hne).symm.trans im_prop1_iff_finite

/-- 极端点有限时 ℳ 是有限维单形：极端点仿射无关（两两奇异），
ℳ 的集合求值像等于极端点像的凸包。 -/
theorem im_simplex_of_finite (hfin : (im_ext T).Finite) :
    ∃ (m : ℕ) (ν : Fin m → Measure X), Function.Injective ν ∧
      (∀ i, ν i ∈ im_ext T) ∧ AffineIndependent ℝ (fun i => im_psi (ν i)) ∧
      im_psi '' {μ : Measure X | Im_Inv (im_Tm T) μ}
        = convexHull ℝ (Set.range fun i => im_psi (ν i)) := by
  classical
  set s := hfin.toFinset with hsdef
  set ν : Fin s.card → Measure X := fun i => ((s.equivFin.symm i : s) : Measure X) with hνdef
  have hνext : ∀ i, ν i ∈ im_ext T := fun i =>
    hfin.mem_toFinset.1 (s.equivFin.symm i).2
  have hνinj : Function.Injective ν :=
    Subtype.coe_injective.comp s.equivFin.symm.injective
  have hνrange : ∀ μ ∈ im_ext T, ∃ i, ν i = μ := by
    intro μ hμ
    exact ⟨s.equivFin ⟨μ, hfin.mem_toFinset.2 hμ⟩, by simp [hνdef]⟩
  refine ⟨s.card, ν, hνinj, hνext, ?_, ?_⟩
  · -- 仿射无关：两两奇异给出不交全测集 E i
    have hB : ∀ i j : Fin s.card, i ≠ j →
        ∃ B : Set X, MeasurableSet B ∧ ν i B = 1 ∧ ν j B = 0 := by
      intro i j hij
      haveI := (hνext i).inv.prob; haveI := (hνext j).inv.prob
      obtain ⟨t, ht, h1, h2⟩ := im_singular_of_extreme (hνext i) (hνext j)
        (fun h => hij (hνinj h))
      refine ⟨tᶜ, ht.compl, ?_, h2⟩
      have h := measure_add_measure_compl (μ := ν i) ht
      rw [h1, measure_univ, zero_add] at h
      exact h
    choose! B hBmeas hB1 hB0 using hB
    set F : Fin s.card → Set X := fun i => ⋂ j, ⋂ _ : j ≠ i, B i j with hFdef
    set E : Fin s.card → Set X := fun i => F i \ ⋃ j, ⋃ _ : j ≠ i, F j with hEdef
    have hFmeas : ∀ i, MeasurableSet (F i) := fun i =>
      MeasurableSet.iInter fun j => MeasurableSet.iInter fun hji =>
        hBmeas i j (Ne.symm hji)
    have hF1 : ∀ i, ν i (F i) = 1 := by
      intro i
      haveI := (hνext i).inv.prob
      have hcompl : ν i (F i)ᶜ = 0 := by
        rw [hFdef]
        simp only [compl_iInter]
        apply measure_iUnion_null fun j => measure_iUnion_null fun hji => ?_
        rw [measure_compl (hBmeas i j (Ne.symm hji)) (measure_ne_top _ _),
          hB1 i j (Ne.symm hji)]
        simp
      have h := measure_add_measure_compl (μ := ν i) (hFmeas i)
      rw [hcompl, measure_univ, add_zero] at h
      exact h
    have hF0 : ∀ i j : Fin s.card, j ≠ i → ν j (F i) = 0 := fun i j hji =>
      measure_mono_null (iInter_subset_of_subset j (iInter_subset _ hji))
        (hB0 i j (Ne.symm hji))
    have hE1 : ∀ i, ν i (E i) = 1 := by
      intro i
      haveI := (hνext i).inv.prob
      have hnull : ν i (⋃ j, ⋃ _ : j ≠ i, F j) = 0 :=
        measure_iUnion_null fun j => measure_iUnion_null fun hji => hF0 j i (Ne.symm hji)
      have hle : ν i (F i) ≤ ν i (E i) + ν i (⋃ j, ⋃ _ : j ≠ i, F j) := by
        refine (measure_mono (s := F i) (t := E i ∪ ⋃ j, ⋃ _ : j ≠ i, F j) ?_).trans
          (measure_union_le _ _)
        intro x hx
        by_cases hx' : x ∈ ⋃ j, ⋃ _ : j ≠ i, F j
        · exact Or.inr hx'
        · exact Or.inl ⟨hx, hx'⟩
      rw [hF1 i, hnull, add_zero] at hle
      exact le_antisymm prob_le_one hle
    have hE0 : ∀ i j : Fin s.card, j ≠ i → ν j (E i) = 0 := fun i j hji =>
      measure_mono_null Set.diff_subset (hF0 i j hji)
    rw [affineIndependent_iff_of_fintype]
    intro w hw0 hweighted i
    rw [Finset.weightedVSub_eq_linear_combination _ hw0] at hweighted
    have happly := congrFun hweighted (E i)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, im_psi] at happly
    rw [Finset.sum_eq_single i] at happly
    · simpa [hE1 i] using happly
    · intro j _ hji
      rw [hE0 i j hji]
      simp
    · simp
  · -- 凸包等式
    apply Set.Subset.antisymm
    · rintro _ ⟨μ, hμ, rfl⟩
      obtain ⟨ι', _, w, ν', hw₀, hw₁, hν'ext, hμeq⟩ := im_exists_combo hfin hμ
      have hpsi : im_psi μ = ∑ j, w j • im_psi (ν' j) := by
        funext t
        have h1 : μ t = ∑ j, ENNReal.ofReal (w j) * ν' j t := by
          rw [hμeq]
          simp [Finset.sum_apply, smul_apply, smul_eq_mul]
        simp only [im_psi, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [h1, ENNReal.toReal_sum (fun j _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (by haveI := (hν'ext j).inv.prob; exact measure_ne_top _ _))]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hw₀ j)]
      rw [hpsi]
      refine mem_convexHull_of_exists_fintype w (fun j => im_psi (ν' j)) hw₀ hw₁
        (fun j => ?_) rfl
      obtain ⟨i, hi⟩ := hνrange (ν' j) (hν'ext j)
      exact ⟨i, by show im_psi (ν i) = im_psi (ν' j); rw [hi]⟩
    · refine convexHull_min ?_ ?_
      · rintro _ ⟨i, rfl⟩
        exact ⟨ν i, (hνext i).inv, rfl⟩
      · rintro _ ⟨μ, hμ, rfl⟩ _ ⟨ρ, hρ, rfl⟩ a b ha hb hab
        refine ⟨ENNReal.ofReal a • μ + ENNReal.ofReal b • ρ,
          im_inv_combo hμ hρ ha hb hab, ?_⟩
        funext t
        simp only [im_psi, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_apply,
          smul_apply]
        haveI := hμ.prob; haveI := hρ.prob
        rw [ENNReal.toReal_add
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
          ENNReal.toReal_mul, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb]

end Im
