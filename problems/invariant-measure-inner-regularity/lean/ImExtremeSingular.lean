/-
形式化范围：原文「不同极端不变测度互相奇异」一节。
原文公共部分 ξ = ½(μ+ν−|μ−ν|) 即测度格中的 μ ⊓ ν：被 μ、ν 支配，
在每个变换下不变（推前与格运算交换），且 ξ = 0 当且仅当 μ、ν 奇异
（此处用 Hahn 分解证 ξ = 0 ⟹ 奇异）。若 s = ξ(X) > 0：s = 1 时支配加
等总质量给出 μ = ξ = ν；0 < s < 1 时 μ、ν 都是不变概率测度的真凸组合，
极端性给出 μ = ξ/s = ν。故不同极端不变概率测度互相奇异。
设定取最弱强度：任意可测空间、任意一族可测自同构（原文为紧度量空间上
同胚群，此处不需要拓扑与群结构）；极端点以不变概率测度凸集的极端点
定义直接编码（系数取 ℝ≥0∞）。
未做：有限方向（Krein–Milman）、无限方向的弱-* 紧性/Portmanteau 论证、
连续性等价形式。
-/
import Mathlib.MeasureTheory.Measure.CompleteLattice
import Mathlib.MeasureTheory.Measure.Decomposition.Hahn
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Measure.MutuallySingular
import Mathlib.MeasureTheory.Measure.Sub
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Tactic

open MeasureTheory Set
open scoped MeasureTheory ENNReal

namespace Im

variable {X ι : Type*} [MeasurableSpace X] {T : ι → X ≃ᵐ X} {μ ν ξ : Measure X}

/-- 不变概率测度：概率测度，且在每个变换下不变。 -/
structure Im_Inv (T : ι → X ≃ᵐ X) (μ : Measure X) : Prop where
  prob : IsProbabilityMeasure μ
  inv : ∀ i, μ.map (T i) = μ

/-- 极端不变概率测度：不变概率测度凸集的极端点，
即不能写成两个不变概率测度的真凸组合（除非第一个就是自身）。 -/
structure Im_Extreme (T : ι → X ≃ᵐ X) (μ : Measure X) : Prop where
  inv : Im_Inv T μ
  extreme : ∀ ν₁ ν₂ : Measure X, Im_Inv T ν₁ → Im_Inv T ν₂ →
    ∀ a b : ℝ≥0∞, a + b = 1 → a ≠ 0 → b ≠ 0 → μ = a • ν₁ + b • ν₂ → ν₁ = μ

/-- 推前单调：ξ ≤ η ⟹ ξ.map f ≤ η.map f。 -/
theorem im_map_le {f : X → X} (hf : Measurable f) {ξ η : Measure X} (h : ξ ≤ η) :
    ξ.map f ≤ η.map f :=
  Measure.le_iff.2 fun s hs => by
    rw [Measure.map_apply hf hs, Measure.map_apply hf hs]
    exact h _

/-- 可测同构的推前与测度格的交交换：公共部分在变换下不变的来源。 -/
theorem im_map_inf (e : X ≃ᵐ X) : (μ ⊓ ν).map e = μ.map e ⊓ ν.map e := by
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
theorem im_decomp (hμ : Im_Inv T μ) (hξle : ξ ≤ μ) (hξinv : ∀ i, ξ.map (T i) = ξ)
    (hs₀ : ξ univ ≠ 0) (hs₁ : ξ univ ≠ 1) :
    Im_Inv T ((ξ univ)⁻¹ • ξ) ∧ Im_Inv T ((1 - ξ univ)⁻¹ • (μ - ξ)) ∧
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
  have hres_inv : ∀ i, (μ - ξ).map (T i) = μ - ξ := by
    intro i
    have hadd : (μ - ξ).map (T i) + ξ = μ := by
      calc (μ - ξ).map (T i) + ξ = (μ - ξ).map (T i) + ξ.map (T i) := by rw [hξinv i]
        _ = ((μ - ξ) + ξ).map (T i) := (Measure.map_add _ _ (T i).measurable).symm
        _ = μ.map (T i) := by rw [Measure.sub_add_cancel_of_le hξle]
        _ = μ := hμ.inv i
    ext s hs
    have e₁ : ((μ - ξ).map (T i)) s + ξ s = μ s := by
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
  · simp [Measure.map_smul _ (T i).measurable.aemeasurable, hξinv i]
  · simp [smul_eq_mul, hres_univ,
      ENNReal.inv_mul_cancel h1s (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)]
  · simp [Measure.map_smul _ (T i).measurable.aemeasurable, hres_inv i]
  · rw [smul_smul, smul_smul, ENNReal.mul_inv_cancel hs₀ hsfin,
      ENNReal.mul_inv_cancel h1s (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self),
      one_smul, one_smul, add_comm, Measure.sub_add_cancel_of_le hξle]

/-- 主定理（原文）：不同极端不变概率测度互相奇异。 -/
theorem im_singular_of_extreme (hμ : Im_Extreme T μ) (hν : Im_Extreme T ν)
    (hne : μ ≠ ν) : μ ⟂ₘ ν := by
  haveI := hμ.inv.prob
  haveI := hν.inv.prob
  -- 公共部分 ξ = μ ⊓ ν，不变且被两者支配
  set ξ := μ ⊓ ν with hξ
  have hξμ : ξ ≤ μ := inf_le_left
  have hξν : ξ ≤ ν := inf_le_right
  have hξinv : ∀ i, ξ.map (T i) = ξ := fun i => by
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

end Im
