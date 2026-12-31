/-
小题狂做 problems/projective-narrow-coverings 去 PD 版（原文
paper/ProjectiveNarrowCoverings.md 主定理的测度估计部分）。

形式化范围：原文证明的有限坐标概率估计。取 m n = 2 ^ (n + 2 + k n)，
K = ∏ n, ZMod (m n) 以 val 嵌入 ^ωω，μ 为各坐标均匀的乘积概率测度
（原文经二进制分块同胚把 fair-coin 测度送到 μ，此处直接以均匀乘积测度
为 μ）。假设以最弱可用形式进入：
- narrowness：每条坐标线与 A n 的交至多 k n 个值（以有限集基数表述）；
- 可测性：对每个正的 m 与每个 n，A n ∩ K 在 K 中可测（原文由 PD ⟹
  projective 集普遍可测得到，此处作为假设，不证 PD 部分）。
结论：⋃ n, A n ≠ ^ωω，即不存在这样的 projective narrow cover。
测度界 μ (A n ∩ K) ≤ 2 ^ (-(n+2)) 按原文路线：固定其余坐标、沿第 n
坐标的 m n 个值平均，narrowness 迫使平均 ≤ k n / m n；平均用坐标平移
不变性实现（等价于原文对 K₋ₙ 的 Fubini 积分）。
未做：PD ⟹ projective 集可测（Kechris 38.17，原文引用）、二进制分块
同胚、完成测度中的代表元论证、Dougherty 第一问（U-可测性）。
-/
import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.ZMod.Basic

open MeasureTheory Set
open scoped ENNReal

namespace Pnc

/-- 坐标 i 上的均匀概率测度（m i > 0 时）。 -/
noncomputable def pnc_μ (m : ℕ → ℕ) (i : ℕ) : Measure (ZMod (m i)) :=
  (m i : ℝ≥0∞)⁻¹ • Measure.count

/-- m i > 0 时均匀测度是概率测度。 -/
lemma pnc_prob (m : ℕ → ℕ) (hm : ∀ i, 0 < m i) (i : ℕ) :
    IsProbabilityMeasure (pnc_μ m i) := by
  haveI : NeZero (m i) := ⟨(hm i).ne'⟩
  refine ⟨?_⟩
  simp only [pnc_μ, Measure.smul_apply, smul_eq_mul, Measure.count_apply MeasurableSet.univ,
    Set.encard_univ, ENat.card_eq_coe_fintype_card, ZMod.card]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast (hm i).ne') (ENNReal.natCast_ne_top _)

/-- 第 n 坐标平移 t 保乘积测度（坐标wise 映射，原文 Fubini 的平均步）。 -/
lemma pnc_shift_preserving (m : ℕ → ℕ) (hm : ∀ i, 0 < m i) (n : ℕ) (t : ZMod (m n)) :
    MeasurePreserving (fun x : ∀ i, ZMod (m i) => Function.update x n (x n + t))
      (Measure.infinitePi (pnc_μ m)) (Measure.infinitePi (pnc_μ m)) := by
  haveI : ∀ i, IsProbabilityMeasure (pnc_μ m i) := pnc_prob m hm
  -- 坐标wise 形式：第 n 坐标加 t，其余恒等
  set f : ∀ i, ZMod (m i) → ZMod (m i) :=
    fun i => if h : i = n then fun a => a + h.symm ▸ t else id with hf
  have hmap : ∀ i, (pnc_μ m i).map (f i) = pnc_μ m i := by
    intro i
    by_cases h : i = n
    · subst h
      have : f i = (· + t) := by simp [hf]
      rw [this, pnc_μ, Measure.map_smul _ Measurable.of_discrete.aemeasurable]
      congr 1
      -- count 在加法平移下不变
      ext s hs
      rw [Measure.map_apply Measurable.of_discrete hs, Measure.count_apply hs,
        Measure.count_apply (hs.preimage Measurable.of_discrete)]
      congr 1
      exact Set.encard_preimage_of_bijective (Equiv.addRight t).bijective s
    · have : f i = id := by simp [hf, h]
      rw [this, Measure.map_id]
  have heq : (fun x : ∀ i, ZMod (m i) => Function.update x n (x n + t))
      = fun x i => f i (x i) := by
    funext x i
    by_cases h : i = n
    · subst h; simp [hf, Function.update_self]
    · simp [hf, h]
  have hmeas_f : ∀ i, Measurable (f i) := fun i => Measurable.of_discrete
  have hmeas_shift : Measurable (fun x : ∀ i, ZMod (m i) => fun i => f i (x i)) :=
    Measurable.of_eval fun i => (hmeas_f i).comp (measurable_pi_apply i)
  refine ⟨?_, ?_⟩
  · rw [heq]; exact hmeas_shift
  · rw [heq]
    apply Measure.eq_infinitePi
    intro s t ht
    rw [Measure.map_apply hmeas_shift
      (MeasurableSet.pi s.countable_toSet fun i _ => ht i)]
    have hpre : (fun x : ∀ i, ZMod (m i) => fun i => f i (x i)) ⁻¹' Set.pi ↑s t
        = Set.pi ↑s (fun i => f i ⁻¹' t i) := by
      ext x; simp [Set.pi]
    rw [hpre, Measure.infinitePi_pi (pnc_μ m) (fun i _ => (ht i).preimage (hmeas_f i))]
    refine Finset.prod_congr rfl fun i _ => ?_
    calc pnc_μ m i (f i ⁻¹' t i) = (pnc_μ m i).map (f i) (t i) :=
          (Measure.map_apply (hmeas_f i) (ht i)).symm
      _ = pnc_μ m i (t i) := by rw [hmap i]

/-- 测度界核心：m n · μ (A n ∩ K) ≤ k n（固定其余坐标沿第 n 坐标平均）。 -/
lemma pnc_measure_le (A : ℕ → Set (ℕ → ℕ)) (k m : ℕ → ℕ) (hm : ∀ i, 0 < m i) (n : ℕ)
    (hnar : ∀ y : ℕ → ℕ, ∀ s : Finset ℕ,
      (∀ j ∈ s, Function.update y n j ∈ A n) → s.card ≤ k n)
    (hmeas : MeasurableSet {x : ∀ i, ZMod (m i) | (fun i => (x i).val) ∈ A n}) :
    (m n : ℝ≥0∞) * Measure.infinitePi (pnc_μ m)
        {x : ∀ i, ZMod (m i) | (fun i => (x i).val) ∈ A n} ≤ k n := by
  classical
  haveI : ∀ i, IsProbabilityMeasure (pnc_μ m i) := pnc_prob m hm
  haveI : NeZero (m n) := ⟨(hm n).ne'⟩
  set E : Set (∀ i, ZMod (m i)) := {x | (fun i => (x i).val) ∈ A n} with hE
  set μ : Measure (∀ i, ZMod (m i)) := Measure.infinitePi (pnc_μ m) with hμ
  -- 每条平移的像测度都等于 μ E
  have hshift : ∀ t : ZMod (m n),
      μ ((fun x : ∀ i, ZMod (m i) => Function.update x n (x n + t)) ⁻¹' E) = μ E :=
    fun t => (pnc_shift_preserving m hm n t).measure_preimage hmeas.nullMeasurableSet
  -- m n · μ E 写成沿平移的积分平均
  have havg : (m n : ℝ≥0∞) * μ E
      = ∫⁻ x, ∑' t : ZMod (m n), E.indicator (1 : (∀ i, ZMod (m i)) → ℝ≥0∞) (Function.update x n (x n + t)) ∂μ := by
    have hint : ∀ t : ZMod (m n),
        (∫⁻ x, E.indicator (1 : (∀ i, ZMod (m i)) → ℝ≥0∞) (Function.update x n (x n + t)) ∂μ) = μ E := by
      intro t
      have hfun : (fun x => E.indicator (1 : (∀ i, ZMod (m i)) → ℝ≥0∞) (Function.update x n (x n + t)))
          = ((fun x : ∀ i, ZMod (m i) => Function.update x n (x n + t)) ⁻¹' E).indicator 1 := by
        funext x
        by_cases hx : Function.update x n (x n + t) ∈ E <;> simp [Set.indicator, hx]
      rw [hfun, lintegral_indicator_one
        (hmeas.preimage (pnc_shift_preserving m hm n t).measurable), hshift t]
    calc (m n : ℝ≥0∞) * μ E = ∑ _t : ZMod (m n), μ E := by
          rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      _ = ∑ t : ZMod (m n), ∫⁻ x, E.indicator (1 : (∀ i, ZMod (m i)) → ℝ≥0∞) (Function.update x n (x n + t)) ∂μ :=
          Finset.sum_congr rfl fun t _ => (hint t).symm
      _ = ∑' t : ZMod (m n), ∫⁻ x, E.indicator (1 : (∀ i, ZMod (m i)) → ℝ≥0∞)
            (Function.update x n (x n + t)) ∂μ := (tsum_fintype _).symm
      _ = ∫⁻ x, ∑' t : ZMod (m n), E.indicator (1 : (∀ i, ZMod (m i)) → ℝ≥0∞)
            (Function.update x n (x n + t)) ∂μ :=
          (lintegral_tsum (fun t => ((measurable_const.indicator hmeas).comp
            (pnc_shift_preserving m hm n t).measurable).aemeasurable)).symm
  rw [havg]
  -- 逐点：平移命中数 ≤ k n（narrowness）
  have hpoint : ∀ x : ∀ i, ZMod (m i),
      (∑' t : ZMod (m n), E.indicator (1 : (∀ i, ZMod (m i)) → ℝ≥0∞) (Function.update x n (x n + t))) ≤ (k n : ℝ≥0∞) := by
    intro x
    rw [tsum_fintype]
    have hsum : (∑ t : ZMod (m n), E.indicator (1 : (∀ i, ZMod (m i)) → ℝ≥0∞) (Function.update x n (x n + t)))
        = ((Finset.univ.filter fun t => Function.update x n (x n + t) ∈ E).card : ℝ≥0∞) := by
      calc (∑ t : ZMod (m n), E.indicator (1 : (∀ i, ZMod (m i)) → ℝ≥0∞) (Function.update x n (x n + t)))
          = ∑ t : ZMod (m n), (if Function.update x n (x n + t) ∈ E then 1 else 0) :=
            Finset.sum_congr rfl fun t _ => by
              rw [Set.indicator_apply]; split_ifs <;> simp
        _ = _ := Finset.sum_boole _ _
    rw [hsum]
    -- 命中平移经 val 单射映入坐标线上的命中值集
    set s : Finset ℕ := (Finset.univ.filter
      fun t => Function.update x n (x n + t) ∈ E).image (fun t => (x n + t).val) with hs
    have hcard : (Finset.univ.filter
        fun t => Function.update x n (x n + t) ∈ E).card = s.card := by
      rw [hs, Finset.card_image_of_injOn]
      intro a _ b _ hab
      have h1 : x n + a = x n + b := ZMod.val_injective (m n) hab
      exact add_left_cancel h1
    rw [hcard]
    exact_mod_cast hnar (fun i => (x i).val) s (by
      intro j hj
      simp only [hs, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      obtain ⟨t, ht, rfl⟩ := hj
      -- update (val ∘ x) n (x n + t).val = val ∘ update x n (x n + t)
      have hfun : Function.update (fun i => (x i).val) n (x n + t).val
          = fun i => ((Function.update x n (x n + t)) i).val := by
        funext i
        by_cases hi : i = n
        · subst hi; simp [Function.update_self]
        · simp [Function.update_of_ne hi]
      rw [hfun]
      exact ht)
  calc ∫⁻ x, ∑' t : ZMod (m n), E.indicator (1 : (∀ i, ZMod (m i)) → ℝ≥0∞) (Function.update x n (x n + t)) ∂μ
      ≤ ∫⁻ _, (k n : ℝ≥0∞) ∂μ := lintegral_mono_ae (Filter.Eventually.of_forall hpoint)
    _ = k n := by simp

/-- 主定理（去 PD 版）：narrow + 每块乘积上可测 ⟹ 不能覆盖 ^ωω。 -/
theorem pnc_not_cover (A : ℕ → Set (ℕ → ℕ)) (k : ℕ → ℕ)
    (hnar : ∀ n, ∀ y : ℕ → ℕ, ∀ s : Finset ℕ,
      (∀ j ∈ s, Function.update y n j ∈ A n) → s.card ≤ k n)
    (hmeas : ∀ m : ℕ → ℕ, (∀ n, 0 < m n) → ∀ n,
      MeasurableSet {x : ∀ i, ZMod (m i) | (fun i => (x i).val) ∈ A n}) :
    ¬ ∀ x : ℕ → ℕ, ∃ n, x ∈ A n := by
  intro hcover
  -- 原文取 m n = 2 ^ r n 使 k n / m n < 2 ^ (-n-2)；此处 r n = n + 2 + k n
  set m : ℕ → ℕ := fun n => 2 ^ (n + 2 + k n) with hm_def
  have hm : ∀ n, 0 < m n := fun n => pow_pos (by norm_num) _
  haveI : ∀ i, IsProbabilityMeasure (pnc_μ m i) := pnc_prob m hm
  set μ : Measure (∀ i, ZMod (m i)) := Measure.infinitePi (pnc_μ m) with hμ
  haveI : IsProbabilityMeasure μ := by rw [hμ]; infer_instance
  set E : ℕ → Set (∀ i, ZMod (m i)) :=
    fun n => {x | (fun i => (x i).val) ∈ A n} with hE
  -- 每块测度 ≤ 2 ^ (-(n+2))
  have hbound : ∀ n, μ (E n) ≤ (2 : ℝ≥0∞)⁻¹ ^ (n + 2) := by
    intro n
    have h1 := pnc_measure_le A k m hm n (hnar n) (hmeas m hm n)
    -- 2 ^ (n+2) · k n ≤ m n
    have h2 : (2 : ℝ≥0∞) ^ (n + 2) * k n ≤ m n := by
      have hnat : 2 ^ (n + 2) * k n ≤ 2 ^ (n + 2 + k n) := by
        calc 2 ^ (n + 2) * k n ≤ 2 ^ (n + 2) * 2 ^ k n := by
              gcongr; exact Nat.lt_two_pow_self.le
          _ = 2 ^ (n + 2 + k n) := (pow_add _ _ _).symm
      exact_mod_cast hnat
    -- 消去 m n：2 ^ (n+2) · μ (E n) ≤ 1
    have h3 : (2 : ℝ≥0∞) ^ (n + 2) * μ (E n) ≤ 1 := by
      have h4 : (m n : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ (n + 2) * μ (E n)) ≤ m n := by
        calc (m n : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ (n + 2) * μ (E n))
            = (2 : ℝ≥0∞) ^ (n + 2) * ((m n : ℝ≥0∞) * μ (E n)) := by ring
          _ ≤ (2 : ℝ≥0∞) ^ (n + 2) * k n := by
              exact mul_le_mul' le_rfl h1
          _ ≤ m n := h2
      have hm0 : (m n : ℝ≥0∞) ≠ 0 := by exact_mod_cast (hm n).ne'
      have hmI : (m n : ℝ≥0∞) ≠ ∞ := by simp
      have := (ENNReal.mul_le_mul_iff_right hm0 hmI).mp (by
        calc (m n : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ (n + 2) * μ (E n)) ≤ m n := h4
          _ = (m n : ℝ≥0∞) * 1 := by ring)
      exact this
    calc μ (E n) = (2 : ℝ≥0∞)⁻¹ ^ (n + 2) * ((2 : ℝ≥0∞) ^ (n + 2) * μ (E n)) := by
          have hinv : (2 : ℝ≥0∞)⁻¹ ^ (n + 2) * (2 : ℝ≥0∞) ^ (n + 2) = 1 := by
            rw [← mul_pow, ENNReal.inv_mul_cancel (by norm_num) (by simp), one_pow]
          rw [← mul_assoc, hinv, one_mul]
      _ ≤ (2 : ℝ≥0∞)⁻¹ ^ (n + 2) * 1 := mul_le_mul' le_rfl h3
      _ = (2 : ℝ≥0∞)⁻¹ ^ (n + 2) := mul_one _
  -- 覆盖 ⟹ ⋃ E n = 全空间，测度 1；但次可加给出 ≤ 1/2，矛盾
  have hunion : ⋃ n, E n = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨n, hn⟩ := hcover (fun i => (x i).val)
    exact ⟨n, hn⟩
  have hle : (1 : ℝ≥0∞) ≤ 2⁻¹ := by
    calc (1 : ℝ≥0∞) = μ (⋃ n, E n) := by rw [hunion]; exact (measure_univ).symm
      _ ≤ ∑' n, μ (E n) := measure_iUnion_le _
      _ ≤ ∑' n, (2 : ℝ≥0∞)⁻¹ ^ (n + 2) := tsum_le_tsum (fun n => hbound n)
      _ = 2⁻¹ := by
          have : (∑' n, (2 : ℝ≥0∞)⁻¹ ^ (n + 2))
              = (2 : ℝ≥0∞)⁻¹ ^ 2 * ∑' n, (2 : ℝ≥0∞)⁻¹ ^ n := by
            rw [← ENNReal.tsum_mul_left]
            refine tsum_congr fun n => ?_
            rw [← pow_add]
            ring_nf
          rw [this, ENNReal.tsum_geometric]
          norm_num [pow_two, mul_assoc, ENNReal.inv_mul_cancel]
  norm_num at hle

end Pnc
