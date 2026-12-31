/-
形式化范围：小题狂做 problems/laver-ultrafilters-random-model 的 §1 概率引理。
原文：概率空间上 (R_i) 独立同分布公平硬币随机元（取值于 2^ω），A 为随机子集
（每事件 i∈A 可测，产生规则可依赖全部样本），若闭包 cl{R_i : i∈A} 的公平硬币
乘积测度几乎必然为零，则 P(i∈A) → 0。
完全按原文路线：反设子列 H 上 p_i ≥ ε；对每个 clopen 集 C 用强大数律
（clopen 集可数，同时成立）；闭零集含于测度任意小的 clopen 集，得 A 在 H 上
的密度几乎必然趋于零；有界收敛与 p_i ≥ ε 矛盾。
未做：§2 支撑论证、§3 新随机样本与薄交、§4 文献核对，以及 Laver 超滤子
推出 rapid + 测度零选择性质的引言部分。
编码：2^ω = ℕ → Bool，公平硬币测度为乘积测度；A 以事件族 E i = {ω | i ∈ A ω}
给出；R 的同分布以「R 0 的分布即公平硬币乘积测度 + 两两同分布」给出，
独立性以 iIndepFun 给出。clopen 集取有限前缀决定者（原文的 clopen 覆盖
由基本柱集有限并给出，此族足够）。
-/
import Mathlib.Probability.StrongLaw
import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Constructions

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace Lvr

/-- 单枚公平硬币测度。 -/
noncomputable def fair : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.count

instance : IsProbabilityMeasure fair :=
  ⟨by
    have h : Measure.count (Set.univ : Set Bool) = 2 := by
      rw [Measure.count_univ, ENat.card_eq_coe_natCard]; norm_num
    simp only [fair, smul_apply, smul_eq_mul, h, one_div]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩

/-- 2^ω 上的公平硬币乘积测度。 -/
noncomputable def μc : Measure (ℕ → Bool) := Measure.infinitePi fun _ => fair

instance : IsProbabilityMeasure μc := by unfold μc; infer_instance

/-- 长度 n 的前缀。 -/
def pref (n : ℕ) (x : ℕ → Bool) : Fin n → Bool := fun j => x j

/-- 由长度 n 前缀集决定的 clopen 集。 -/
def clop (n : ℕ) (S : Finset (Fin n → Bool)) : Set (ℕ → Bool) := pref n ⁻¹' ↑S

lemma measurable_pref (n : ℕ) : Measurable (pref n) :=
  Measurable.of_eval fun j => measurable_pi_apply (j : ℕ)

lemma measurable_clop (n : ℕ) (S : Finset (Fin n → Bool)) :
    MeasurableSet (clop n S) :=
  measurable_pref n (S.finite_toSet.measurableSet)

/-- K 的 n-增厚：与 K 中某点前 n 位一致的点集。 -/
def thick (K : Set (ℕ → Bool)) (n : ℕ) : Set (ℕ → Bool) :=
  {x | ∃ y ∈ K, ∀ j < n, x j = y j}

open Classical in
lemma thick_eq_clop (K : Set (ℕ → Bool)) (n : ℕ) :
    thick K n = clop n (Finset.univ.filter fun s => ∃ y ∈ K, pref n y = s) := by
  ext x
  simp only [thick, clop, Set.mem_ofPred_eq, Set.mem_preimage, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨y, hy, h⟩
    exact ⟨y, hy, funext fun j => (h j j.2).symm⟩
  · rintro ⟨y, hy, h⟩
    exact ⟨y, hy, fun j hj => by
      have := congrFun h ⟨j, hj⟩; simpa [pref] using this.symm⟩

lemma antitone_thick (K : Set (ℕ → Bool)) : Antitone (thick K) := by
  intro a b hab x hx
  obtain ⟨y, hy, h⟩ := hx
  exact ⟨y, hy, fun j hj => h j (lt_of_lt_of_le hj hab)⟩

lemma subset_thick (K : Set (ℕ → Bool)) (n : ℕ) : K ⊆ thick K n :=
  fun x hx => ⟨x, hx, fun _ _ => rfl⟩

/-- 闭集等于其各增厚之交：x ∉ K 时某个有限坐标柱集与 K 不交。 -/
lemma iInter_thick {K : Set (ℕ → Bool)} (hK : IsClosed K) :
    ⋂ n, thick K n = K := by
  apply Subset.antisymm _ (subset_iInter fun n => subset_thick K n)
  intro x hx
  by_contra hxK
  rw [Set.mem_iInter] at hx
  obtain ⟨I, u, hu, hsub⟩ := isOpen_pi_iff.mp hK.isOpen_compl x hxK
  obtain ⟨n, hn⟩ := exists_nat_gt (I.sup id)
  have hn' : ∀ j ∈ I, j < n := fun j hj => lt_of_le_of_lt (Finset.le_sup (f := id) hj) hn
  obtain ⟨y, hyK, hy⟩ := hx n
  exact hsub (fun j hj => by
    rw [← hy j (hn' j hj)]; exact (hu j hj).2) hyK

open Classical in
/-- 闭零集含于测度任意小的 clopen 集（原文：开覆盖加基本柱集有限子覆盖；
此处用增厚列测度趋于零实现同一覆盖）。 -/
lemma exists_clop_superset {K : Set (ℕ → Bool)} (hK : IsClosed K)
    (hμ : μc K = 0) {η : ℝ} (hη : 0 < η) :
    ∃ n S, K ⊆ clop n S ∧ μc.real (clop n S) < η := by
  have hlim : Tendsto (fun n => μc (thick K n)) atTop (𝓝 (μc K)) := by
    have h := tendsto_measure_iInter_atTop (μ := μc)
      (fun n => by rw [thick_eq_clop]; exact (measurable_clop _ _).nullMeasurableSet)
      (antitone_thick K) ⟨0, measure_ne_top _ _⟩
    rwa [iInter_thick hK] at h
  rw [hμ] at hlim
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds
    (ENNReal.ofReal_pos.mpr hη))).exists
  refine ⟨n, Finset.univ.filter fun s => ∃ y ∈ K, pref n y = s, ?_, ?_⟩
  · rw [← thick_eq_clop]; exact subset_thick K n
  · rw [← thick_eq_clop, measureReal_def]
    have := (ENNReal.toReal_lt_toReal (measure_ne_top _ _)
      ENNReal.ofReal_ne_top).mpr hn
    rwa [ENNReal.toReal_ofReal hη.le] at this


section Main

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {R : ℕ → Ω → (ℕ → Bool)} {E : ℕ → Set Ω}

/-- 指示函数取值于 [0,1]。 -/
lemma ind_nonneg {α : Type*} (C : Set α) (x : α) : 0 ≤ C.indicator (fun _ => (1 : ℝ)) x := by
  by_cases h : x ∈ C <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, h]

lemma ind_le_one {α : Type*} (C : Set α) (x : α) : C.indicator (fun _ => (1 : ℝ)) x ≤ 1 := by
  by_cases h : x ∈ C <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, h]

lemma integrable_ind {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {C : Set α} (hC : MeasurableSet C) :
    Integrable (C.indicator (fun _ => (1 : ℝ))) μ :=
  Integrable.of_bound ((measurable_const.indicator hC).aestronglyMeasurable) 1
    (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (ind_nonneg C x)]; exact ind_le_one C x)

lemma integral_ind {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {C : Set α} (hC : MeasurableSet C) :
    ∫ x, C.indicator (fun _ => (1 : ℝ)) x ∂μ = μ.real C := by
  simpa using integral_indicator_const (μ := μ) (1 : ℝ) hC

/-- 原文 (4)：沿子列 H，落入 clopen 集 C 的频率几乎必然趋于 μ(C)。 -/
lemma slln_clop (hR : ∀ i, Measurable (R i)) (hindep : iIndepFun R P)
    (hident : ∀ i, IdentDistrib (R i) (R 0) P P) (hlaw : P.map (R 0) = μc)
    {i : ℕ → ℕ} (hi : StrictMono i) (n : ℕ) (S : Finset (Fin n → Bool)) :
    ∀ᵐ ω ∂P, Tendsto
      (fun m => (∑ k ∈ Finset.range m, (clop n S).indicator (fun _ => (1 : ℝ)) (R (i k) ω)) / (m : ℝ))
      atTop (𝓝 (μc.real (clop n S))) := by
  set C := clop n S with hCdef
  have hCm : MeasurableSet C := measurable_clop n S
  have hind : Measurable (C.indicator (fun _ => (1 : ℝ))) := measurable_const.indicator hCm
  -- 期望：E[1_C(R_{i 0})] = μ(C)
  have hexp : ∫ ω, C.indicator (fun _ => (1 : ℝ)) (R (i 0) ω) ∂P = μc.real C := by
    have h1 : ∫ ω, C.indicator (fun _ => (1 : ℝ)) (R (i 0) ω) ∂P
        = ∫ ω, C.indicator (fun _ => (1 : ℝ)) (R 0 ω) ∂P :=
      ((hident (i 0)).comp hind).integral_eq
    have h2 : ∫ ω, C.indicator (fun _ => (1 : ℝ)) (R 0 ω) ∂P = ∫ x, C.indicator (fun _ => (1 : ℝ)) x ∂μc := by
      rw [← hlaw, integral_map (hR 0).aemeasurable hind.aestronglyMeasurable]
    rw [h1, h2, integral_ind hCm]
  have h := strong_law_ae_real (fun k ω => C.indicator (fun _ => (1 : ℝ)) (R (i k) ω))
    (by
      have : Integrable (C.indicator (fun _ => (1 : ℝ)) ∘ R (i 0)) P :=
        Integrable.of_bound
          ((hind.comp (hR (i 0))).aestronglyMeasurable) 1
          (ae_of_all _ fun ω => by
            simp only [Function.comp_apply]
            rw [Real.norm_eq_abs, abs_of_nonneg (ind_nonneg C _)]
            exact ind_le_one C _)
      exact this)
    (fun a b hab => by
      have hne : i a ≠ i b := fun hh => hab (hi.injective hh)
      exact (hindep.indepFun hne).comp hind hind)
    (fun k => ((hident (i k)).comp hind).trans ((hident (i 0)).comp hind).symm)
  filter_upwards [h] with ω hω
  rwa [hexp] at hω

/-- §1 概率引理主定理：闭包测度几乎必然为零 ⟹ P(i∈A) → 0。 -/
theorem prob_tendsto_zero (hR : ∀ i, Measurable (R i)) (hindep : iIndepFun R P)
    (hident : ∀ i, IdentDistrib (R i) (R 0) P P) (hlaw : P.map (R 0) = μc)
    (hE : ∀ i, MeasurableSet (E i))
    (hnull : ∀ᵐ ω ∂P, μc (closure ((fun j => R j ω) '' {j | ω ∈ E j})) = 0) :
    Tendsto (fun j => P.real (E j)) atTop (𝓝 0) := by
  by_contra hcon
  -- 反设：存在 ε>0 与子列 i 使 p_{i k} ≥ ε
  rw [Metric.tendsto_atTop] at hcon
  push Not at hcon
  obtain ⟨ε, hε, hε'⟩ := hcon
  have hsub : ∀ N, ∃ j > N, ε ≤ P.real (E j) := by
    intro N
    obtain ⟨j, hjN, hj⟩ := hε' (N + 1)
    refine ⟨j, hjN, ?_⟩
    rwa [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg] at hj
  obtain ⟨i, hi, hiε⟩ := Nat.exists_strictMono_subsequence hsub
  -- 密度 D m ω = (1/m)|{k<m : i k ∈ A}|
  set D : ℕ → Ω → ℝ := fun m ω =>
    (m : ℝ)⁻¹ * ∑ k ∈ Finset.range m, (E (i k)).indicator (fun _ => (1 : ℝ)) ω with hD
  -- 几乎必然 D m → 0：强大数律对所有 clopen 同时成立 + 闭零集小覆盖
  have hDlim : ∀ᵐ ω ∂P, Tendsto (fun m => D m ω) atTop (𝓝 0) := by
    have hslln : ∀ᵐ ω ∂P, ∀ x : Σ n, Finset (Fin n → Bool),
        Tendsto (fun m => (∑ k ∈ Finset.range m,
          (clop x.1 x.2).indicator (fun _ => (1 : ℝ)) (R (i k) ω)) / (m : ℝ))
          atTop (𝓝 (μc.real (clop x.1 x.2))) :=
      ae_all_iff.mpr fun ⟨n, S⟩ => slln_clop hR hindep hident hlaw hi n S
    filter_upwards [hslln, hnull] with ω hω hωnull
    rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨n, S, hKsub, hμS⟩ := exists_clop_superset isClosed_closure hωnull
      (half_pos hη)
    have hev := (hω ⟨n, S⟩).eventually
      (Iio_mem_nhds (lt_trans hμS (half_lt_self hη)))
    refine eventually_atTop.mp (hev.mono fun m hm => ?_)
    have hle : D m ω ≤
        (∑ k ∈ Finset.range m, (clop n S).indicator (fun _ => (1 : ℝ)) (R (i k) ω)) / m := by
      rw [hD, div_eq_inv_mul]
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg m))
      apply Finset.sum_le_sum
      intro k _
      by_cases hk : ω ∈ E (i k)
      · have hmem : R (i k) ω ∈ clop n S :=
          hKsub (subset_closure ⟨i k, hk, rfl⟩)
        simp [Set.indicator_of_mem hk, Set.indicator_of_mem hmem]
      · simp [Set.indicator_of_notMem hk, ind_nonneg]
    have hDnn : 0 ≤ D m ω := by
      rw [hD]
      exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m))
        (Finset.sum_nonneg fun k _ => ind_nonneg _ _)
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hDnn]
    exact lt_of_le_of_lt hle hm
  -- 有界收敛：∫ D m → 0
  have hInt : Tendsto (fun m => ∫ ω, D m ω ∂P) atTop (𝓝 0) := by
    have h : Tendsto (fun m => ∫ ω, D m ω ∂P) atTop (𝓝 (∫ _ω, (0 : ℝ) ∂P)) :=
      tendsto_integral_of_dominated_convergence (fun _ : Ω => (1 : ℝ))
      (fun m => by
        rw [hD]
        show AEStronglyMeasurable
          (fun ω => (m : ℝ)⁻¹ * ∑ k ∈ Finset.range m,
            (E (i k)).indicator (fun _ => (1 : ℝ)) ω) P
        exact ((measurable_const (a := (m : ℝ)⁻¹)).mul
          (Finset.measurable_sum _ fun k _ =>
            (measurable_const (a := (1 : ℝ))).indicator (hE (i k)))).aestronglyMeasurable)
      (integrable_const (1 : ℝ))
      (fun m => ae_of_all _ fun ω => by
        have hDnn : 0 ≤ D m ω :=
          mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m))
            (Finset.sum_nonneg fun k _ => ind_nonneg _ _)
        rw [Real.norm_eq_abs, abs_of_nonneg hDnn, hD]
        rcases Nat.eq_zero_or_pos m with rfl | hm
        · simp only [Nat.cast_zero, inv_zero, Finset.range_zero,
            Finset.sum_empty, mul_zero]
          exact zero_le_one
        · calc (m : ℝ)⁻¹ * ∑ k ∈ Finset.range m, (E (i k)).indicator (fun _ => (1 : ℝ)) ω
              ≤ (m : ℝ)⁻¹ * ∑ _k ∈ Finset.range m, (1 : ℝ) :=
                mul_le_mul_of_nonneg_left
                  (Finset.sum_le_sum fun k _ => ind_le_one _ _)
                  (inv_nonneg.mpr (Nat.cast_nonneg m))
            _ = 1 := by
                simp [Finset.sum_const, Finset.card_range,
                  inv_mul_cancel₀ (show (m : ℝ) ≠ 0 by exact_mod_cast hm.ne')])
      hDlim
    simpa using h
  -- 但 ∫ D m ≥ ε（m ≥ 1），矛盾
  have hge : ∀ᶠ m in atTop, ε ≤ ∫ ω, D m ω ∂P := by
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hcalc : ∫ ω, D m ω ∂P
        = (m : ℝ)⁻¹ * ∑ k ∈ Finset.range m, P.real (E (i k)) := by
      rw [hD, integral_const_mul, integral_finsetSum _ (fun k _ => integrable_ind (hE (i k)))]
      congr 1
      exact Finset.sum_congr rfl fun k _ => integral_ind (hE (i k))
    rw [hcalc]
    calc ε = (m : ℝ)⁻¹ * (m * ε) := by
          rw [← mul_assoc, inv_mul_cancel₀
            (show (m : ℝ) ≠ 0 by exact_mod_cast (by omega : m ≠ 0)), one_mul]
      _ ≤ (m : ℝ)⁻¹ * ∑ k ∈ Finset.range m, P.real (E (i k)) :=
          mul_le_mul_of_nonneg_left
            (by
              calc (m : ℝ) * ε = ∑ _k ∈ Finset.range m, ε := by
                    simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
                _ ≤ ∑ k ∈ Finset.range m, P.real (E (i k)) :=
                    Finset.sum_le_sum fun k _ => hiε k)
            (inv_nonneg.mpr (Nat.cast_nonneg m))
  exact absurd (ge_of_tendsto hInt hge) (not_le.mpr hε)

end Main

end Lvr
