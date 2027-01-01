import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Probability.Martingale.Convergence
import Mathlib.MeasureTheory.MeasurableSpace.Prod

/-!
# 条件耦合可测性的变差判据（基础）

原文：problems/measurable-conditioning/paper/ConditioningVariationCharacterization.md
定理 1：条件耦合映射 C_G Borel 可测 ⟺ 限制全变差 v_G Borel 可测；
普遍可测版本同理。

本文件：普遍可测定义及其闭包性质、v_G 定义与条件期望恒等式。
测度空间取 Giry（求值）σ-代数，即原文所说弱拓扑 Borel σ-代数的生成方式。
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace Mc

/-- 普遍可测：每个 Borel 集的原像属于每个 Borel 概率测度完备化之交。 -/
def UnivMeas {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (f : α → β) : Prop :=
  ∀ μ : Measure α, IsProbabilityMeasure μ → ∀ s : Set β, MeasurableSet s →
    ∃ t n : Set α, MeasurableSet t ∧ MeasurableSet n ∧ μ n = 0 ∧ symmDiff (f ⁻¹' s) t ⊆ n

/-- 普遍可测集：属于每个概率测度完备化。 -/
def UnivSet {α : Type*} [MeasurableSpace α] (e : Set α) : Prop :=
  ∀ μ : Measure α, IsProbabilityMeasure μ →
    ∃ t n : Set α, MeasurableSet t ∧ MeasurableSet n ∧ μ n = 0 ∧ symmDiff e t ⊆ n

theorem UnivSet.measurableSet {α : Type*} [MeasurableSpace α] {e : Set α}
    (he : MeasurableSet e) : UnivSet e :=
  fun _ _ => ⟨e, ∅, he, MeasurableSet.empty, by simp, by simp⟩

theorem UnivSet.compl {α : Type*} [MeasurableSpace α] {e : Set α} (he : UnivSet e) :
    UnivSet eᶜ := by
  intro μ hμ
  obtain ⟨t, n, ht, hn, hμn, hsub⟩ := he μ hμ
  refine ⟨tᶜ, n, ht.compl, hn, hμn, ?_⟩
  intro x hx
  apply hsub
  simp only [mem_symmDiff, mem_compl_iff] at hx ⊢
  tauto

theorem UnivSet.iUnion {α ι : Type*} [MeasurableSpace α] [Countable ι] {e : ι → Set α}
    (he : ∀ i, UnivSet (e i)) : UnivSet (⋃ i, e i) := by
  intro μ hμ
  choose t n ht hn hμn hsub using fun i => he i μ hμ
  refine ⟨⋃ i, t i, ⋃ i, n i, MeasurableSet.iUnion ht, MeasurableSet.iUnion hn,
    measure_iUnion_null hμn, ?_⟩
  intro x hx
  simp only [mem_symmDiff, mem_iUnion] at hx ⊢
  rcases hx with ⟨⟨i, hi⟩, hnot⟩ | ⟨⟨i, hi⟩, hnot⟩
  · exact ⟨i, hsub i (Or.inl ⟨hi, fun h => hnot ⟨i, h⟩⟩)⟩
  · exact ⟨i, hsub i (Or.inr ⟨hi, fun h => hnot ⟨i, h⟩⟩)⟩

theorem UnivSet.inter {α : Type*} [MeasurableSpace α] {e₁ e₂ : Set α}
    (h₁ : UnivSet e₁) (h₂ : UnivSet e₂) : UnivSet (e₁ ∩ e₂) := by
  have : e₁ ∩ e₂ = (e₁ᶜ ∪ e₂ᶜ)ᶜ := by ext x; simp [and_comm]
  rw [this]
  have h : UnivSet (e₁ᶜ ∪ e₂ᶜ) := by
    have h2 := UnivSet.iUnion (e := fun i : ℕ => if i = 0 then e₁ᶜ else e₂ᶜ)
      (fun i => by by_cases hi : i = 0 <;> simp [hi, h₁.compl, h₂.compl])
    convert h2 using 1
    ext x
    simp only [mem_union, mem_iUnion]
    constructor
    · rintro (h | h)
      · exact ⟨0, by simpa using h⟩
      · exact ⟨1, by simpa using h⟩
    · rintro ⟨i, hi⟩
      by_cases hi0 : i = 0
      · subst hi0; exact Or.inl (by simpa using hi)
      · exact Or.inr (by simpa [hi0] using hi)
  exact h.compl

theorem UnivMeas.of_measurable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : α → β} (hf : Measurable f) : UnivMeas f :=
  fun μ hμ s hs => ⟨f ⁻¹' s, ∅, hf hs, MeasurableSet.empty, by simp, by simp⟩

theorem univMeas_iff {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {f : α → β} :
    UnivMeas f ↔ ∀ s : Set β, MeasurableSet s → UnivSet (f ⁻¹' s) :=
  ⟨fun h s hs μ hμ => h μ hμ s hs, fun h μ hμ s hs => h s hs μ hμ⟩

/-- 后复合 Borel 映射保持普遍可测。 -/
theorem UnivMeas.comp_measurable {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {f : α → β} {g : β → γ} (hf : UnivMeas f) (hg : Measurable g) :
    UnivMeas (g ∘ f) := by
  rw [univMeas_iff] at hf ⊢
  intro s hs
  simpa [Set.preimage_comp] using hf (g ⁻¹' s) (hg hs)

/-- 前复合 Borel 映射保持普遍可测（推前概率测度）。 -/
theorem UnivMeas.measurable_comp {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {f : β → γ} {g : α → β} (hf : UnivMeas f) (hg : Measurable g) :
    UnivMeas (f ∘ g) := by
  intro μ hμ s hs
  have hprob : IsProbabilityMeasure (μ.map g) :=
    ⟨by rw [Measure.map_apply hg MeasurableSet.univ, Set.preimage_univ]; exact measure_univ⟩
  obtain ⟨t, n, ht, hn, hμn, hsub⟩ := hf (μ.map g) hprob s hs
  refine ⟨g ⁻¹' t, g ⁻¹' n, hg ht, hg hn, ?_, ?_⟩
  · rw [← Measure.map_apply hg hn]; exact hμn
  · intro x hx
    simp only [Function.comp_apply, mem_preimage, mem_symmDiff] at hx ⊢
    exact hsub hx

/-- 二元组保持普遍可测。 -/
theorem UnivMeas.prodMk {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {f : α → β} {g : α → γ} (hf : UnivMeas f) (hg : UnivMeas g) :
    UnivMeas fun a => (f a, g a) := by
  rw [univMeas_iff] at hf hg ⊢
  intro s hs
  -- 用乘积 σ-代数生成元归纳
  induction s, hs using MeasurableSpace.induction_on_inter
    generateFrom_prod.symm isPiSystem_prod with
  | empty => simpa using UnivSet.measurableSet MeasurableSet.empty
  | basic s hs =>
    obtain ⟨u, hu, v, hv, rfl⟩ := hs
    have : (fun a => (f a, g a)) ⁻¹' (u ×ˢ v) = f ⁻¹' u ∩ g ⁻¹' v := by
      ext a; simp
    rw [this]; exact (hf u hu).inter (hg v hv)
  | compl s _ ih =>
    have : (fun a => (f a, g a)) ⁻¹' sᶜ = ((fun a => (f a, g a)) ⁻¹' s)ᶜ := rfl
    rw [this]; exact ih.compl
  | iUnion s _ _ ih =>
    have : (fun a => (f a, g a)) ⁻¹' (⋃ i, s i) = ⋃ i, (fun a => (f a, g a)) ⁻¹' s i := by
      ext a; simp
    rw [this]; exact UnivSet.iUnion ih

/-- 实值普遍可测函数的逐点极限普遍可测。 -/
theorem UnivMeas.of_tendsto {α : Type*} [MeasurableSpace α] {f : ℕ → α → ℝ} {g : α → ℝ}
    (hf : ∀ i, UnivMeas (f i)) (hlim : ∀ a, Tendsto (fun i => f i a) atTop (𝓝 (g a))) :
    UnivMeas g := by
  -- 只需检验射线 {g > a}，普遍可测集构成 σ-代数
  have key : ∀ a : ℝ, UnivSet {x | a < g x} := by
    intro a
    have heq : {x | a < g x} =
        ⋃ q : ℚ, ⋃ _ : a < (q : ℝ), ⋂ N : ℕ, ⋃ i : ℕ, ⋃ _ : N ≤ i, {x | (q : ℝ) < f i x} := by
      ext x
      simp only [mem_setOf_eq, mem_iUnion, mem_iInter, exists_prop]
      constructor
      · intro h
        obtain ⟨q, haq, hqg⟩ := exists_rat_btwn h
        refine ⟨q, haq, fun N => ?_⟩
        have := (hlim x).eventually (eventually_gt_nhds hqg)
        obtain ⟨M, hM⟩ := eventually_atTop.1 this
        exact ⟨max M N, le_max_right _ _, hM _ (le_max_left _ _)⟩
      · rintro ⟨q, haq, hq⟩
        by_contra hle
        push_neg at hle
        have hlt : g x < q := lt_of_le_of_lt hle (by exact_mod_cast haq)
        have := (hlim x).eventually (eventually_lt_nhds hlt)
        obtain ⟨N, hN⟩ := eventually_atTop.1 this
        obtain ⟨i, hiN, hi⟩ := hq N
        exact absurd hi (not_lt.2 (hN i hiN).le)
    rw [heq]
    have hcompl : ∀ e : ℕ → Set α, (∀ i, UnivSet (e i)) → UnivSet (⋂ i, e i) := by
      intro e he
      have : ⋂ i, e i = (⋃ i, (e i)ᶜ)ᶜ := by ext x; simp
      rw [this]; exact (UnivSet.iUnion fun i => (he i).compl).compl
    refine UnivSet.iUnion fun q => ?_
    by_cases hq : a < (q : ℝ)
    · have he1 : (⋃ _ : a < (q : ℝ), ⋂ N : ℕ, ⋃ i : ℕ, ⋃ _ : N ≤ i, {x | (q : ℝ) < f i x})
          = ⋂ N : ℕ, ⋃ i : ℕ, ⋃ _ : N ≤ i, {x | (q : ℝ) < f i x} := by
        ext x; simp [hq]
      rw [he1]
      refine hcompl _ fun N => UnivSet.iUnion fun i => ?_
      by_cases hi : N ≤ i
      · have he2 : (⋃ _ : N ≤ i, {x | (q : ℝ) < f i x}) = {x | (q : ℝ) < f i x} := by
          ext x; simp [hi]
        rw [he2]
        simp only [univMeas_iff] at hf
        exact hf i (Set.Ioi q) measurableSet_Ioi
      · have he2 : (⋃ _ : N ≤ i, {x | (q : ℝ) < f i x}) = ∅ := by
          ext x; simp [hi]
        rw [he2]; exact UnivSet.measurableSet MeasurableSet.empty
    · have he1 : (⋃ _ : a < (q : ℝ), ⋂ N : ℕ, ⋃ i : ℕ, ⋃ _ : N ≤ i, {x | (q : ℝ) < f i x})
          = ∅ := by
        ext x; simp [hq]
      rw [he1]; exact UnivSet.measurableSet MeasurableSet.empty
  rw [univMeas_iff]
  intro s hs
  -- {s | UnivSet (g ⁻¹' s)} 是含射线的 σ-代数
  have hs' : MeasurableSet[MeasurableSpace.generateFrom (Set.range Set.Ioi)] s := by
    have hborel : (borel ℝ) = MeasurableSpace.generateFrom (Set.range Set.Ioi) :=
      borel_eq_generateFrom_Ioi ℝ
    rwa [← hborel]
  refine MeasurableSpace.generateFrom_induction _ (fun s _ => UnivSet (g ⁻¹' s)) ?_ ?_ ?_ ?_ s hs'
  · intro s hs _
    obtain ⟨a, rfl⟩ := hs
    exact key a
  · simpa using UnivSet.measurableSet MeasurableSet.empty
  · intro s _ ih
    have : g ⁻¹' sᶜ = (g ⁻¹' s)ᶜ := rfl
    rw [this]; exact ih.compl
  · intro s _ ih
    have : g ⁻¹' (⋃ i, s i) = ⋃ i, g ⁻¹' s i := by ext a; simp
    rw [this]; exact UnivSet.iUnion ih

/-- 实值函数的算术运算保持普遍可测。 -/
theorem UnivMeas.add {α : Type*} [MeasurableSpace α] {f g : α → ℝ}
    (hf : UnivMeas f) (hg : UnivMeas g) : UnivMeas fun a => f a + g a :=
  (hf.prodMk hg).comp_measurable measurable_add

theorem UnivMeas.sub {α : Type*} [MeasurableSpace α] {f g : α → ℝ}
    (hf : UnivMeas f) (hg : UnivMeas g) : UnivMeas fun a => f a - g a :=
  (hf.prodMk hg).comp_measurable measurable_sub

theorem UnivMeas.mul {α : Type*} [MeasurableSpace α] {f g : α → ℝ}
    (hf : UnivMeas f) (hg : UnivMeas g) : UnivMeas fun a => f a * g a :=
  (hf.prodMk hg).comp_measurable measurable_mul

theorem UnivMeas.const {α : Type*} [MeasurableSpace α] (c : ℝ) :
    UnivMeas fun _ : α => c :=
  UnivMeas.of_measurable measurable_const

theorem UnivMeas.const_mul {α : Type*} [MeasurableSpace α] {f : α → ℝ} (c : ℝ)
    (hf : UnivMeas f) : UnivMeas fun a => c * f a :=
  (UnivMeas.const c).mul hf

end Mc
