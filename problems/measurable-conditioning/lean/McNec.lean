import McSuff

/-!
# 定理 1 必要性：C 可测 ⇒ v_G 可测

原文 ConditioningVariationCharacterization.md 定理 1 反向，公式 (1)(2)。
设 mX 由可数族 B 生成，π_n 为 B_0,…,B_{n-1} 的胞腔分割，ℱ n 为其生成的
σ-代数。v_G(η,ν) 写成 ∫|P[h|G]|（P 为 η+ν 的归一化，h 为 η-ν 关于 P
的密度），再用双重极限逼近：先以 π_n 简单函数 h_n 逼近 h（鞅 L¹ 收敛），
再以 π_k 胞腔上的积分绝对值和逼近 ∫|P[h_n|G]|；后者经耦合矩形公式
由 C 的求值表示，故可测性由 C 传递到 v_G。Borel 与普遍可测两版同证。
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace Mc

variable {X : Type*} (G : MeasurableSpace X) [mX : MeasurableSpace X]

/-! ## 胞腔与滤过 -/

/-- π_n 胞腔：B_0,…,B_{n-1} 的符号组合。 -/
def mcCell (B : ℕ → Set X) (n : ℕ) (ε : Fin n → Bool) : Set X :=
  ⋂ i : Fin n, if ε i then B i.val else (B i.val)ᶜ

/-- ℱ n：π_n 胞腔生成的 σ-代数。 -/
def mcFilt (B : ℕ → Set X) (n : ℕ) : MeasurableSpace X :=
  MeasurableSpace.generateFrom (Set.range (mcCell B n))

theorem mcCell_measurable {B : ℕ → Set X} (hB : ∀ i, MeasurableSet[mX] (B i))
    {n : ℕ} (ε : Fin n → Bool) : MeasurableSet[mX] (mcCell B n ε) := by
  refine MeasurableSet.iInter fun i => ?_
  cases hε : ε i <;> simp [hε, hB i.val, (hB i.val).compl]

theorem mcCell_measurable_filt {B : ℕ → Set X} {n : ℕ} (ε : Fin n → Bool) :
    MeasurableSet[mcFilt B n] (mcCell B n ε) :=
  MeasurableSpace.measurableSet_generateFrom ⟨ε, rfl⟩

/-- 每点属于某个胞腔。 -/
theorem exists_mem_mcCell (B : ℕ → Set X) (n : ℕ) (x : X) :
    ∃ ε : Fin n → Bool, x ∈ mcCell B n ε := by
  classical
  refine ⟨fun i => decide (x ∈ B i.val), Set.mem_iInter.2 fun i => ?_⟩
  by_cases hx : x ∈ B i.val <;> simp [hx]

/-- 不同胞腔不交。 -/
theorem mcCell_disjoint {B : ℕ → Set X} {n : ℕ} {ε δ : Fin n → Bool} (h : ε ≠ δ) :
    Disjoint (mcCell B n ε) (mcCell B n δ) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  rw [Set.disjoint_left]
  intro x hx hx'
  have h1 := Set.mem_iInter.1 hx i
  have h2 := Set.mem_iInter.1 hx' i
  by_cases hε : ε i = true
  · have hδ : δ i = false := by
      cases hδ : δ i with
      | false => rfl
      | true => exact absurd (hε.trans hδ.symm) hi
    have h1' : x ∈ B i.val := by simpa [hε] using h1
    have h2' : x ∉ B i.val := by simpa [hδ] using h2
    exact h2' h1'
  · have hε' : ε i = false := by
      cases h : ε i with
      | false => rfl
      | true => exact absurd h hε
    have hδ : δ i = true := by
      cases h : δ i with
      | true => rfl
      | false => exact absurd (hε'.trans h.symm) hi
    have h1' : x ∉ B i.val := by simpa [hε'] using h1
    have h2' : x ∈ B i.val := by simpa [hδ] using h2
    exact h1' h2'

/-- 胞腔唯一性。 -/
theorem mcCell_eq_of_mem {B : ℕ → Set X} {n : ℕ} {ε δ : Fin n → Bool} {x : X}
    (hx : x ∈ mcCell B n ε) (hx' : x ∈ mcCell B n δ) : ε = δ := by
  by_contra h
  exact (Set.disjoint_left.1 (mcCell_disjoint h) hx) hx'

theorem mcFilt_le {B : ℕ → Set X} (hB : ∀ i, MeasurableSet[mX] (B i)) (n : ℕ) :
    mcFilt B n ≤ mX := by
  refine MeasurableSpace.generateFrom_le ?_
  rintro _ ⟨ε, rfl⟩
  exact mcCell_measurable hB ε

/-- ℱ 单调：粗胞腔是细胞腔的并。 -/
theorem mcFilt_mono {B : ℕ → Set X} {n k : ℕ} (hnk : n ≤ k) :
    mcFilt B n ≤ mcFilt B k := by
  refine MeasurableSpace.generateFrom_le ?_
  rintro _ ⟨ε, rfl⟩
  have heq : mcCell B n ε = ⋃ δ : Fin k → Bool,
      ⋃ _ : ∀ i : Fin n, δ ⟨i.val, lt_of_lt_of_le i.2 hnk⟩ = ε i, mcCell B k δ := by
    ext x
    simp only [Set.mem_iUnion, exists_prop]
    constructor
    · intro hx
      classical
      refine ⟨fun j => decide (x ∈ B j.val), fun i => ?_,
        Set.mem_iInter.2 fun j => ?_⟩
      · have hxi := Set.mem_iInter.1 hx i
        cases hε : ε i <;> simp [hε] at hxi ⊢
        · exact hxi
        · exact hxi
      · by_cases hxj : x ∈ B j.val <;> simp [hxj]
    · rintro ⟨δ, hδ, hx⟩
      refine Set.mem_iInter.2 fun i => ?_
      have h1 := Set.mem_iInter.1 hx ⟨i.val, lt_of_lt_of_le i.2 hnk⟩
      rwa [hδ i] at h1
  rw [heq]
  exact MeasurableSet.iUnion fun δ => MeasurableSet.iUnion fun _ =>
    mcCell_measurable_filt δ

/-- ⨆ n, ℱ n = mX：B i 是 π_{i+1} 胞腔的并。 -/
theorem iSup_mcFilt_eq {B : ℕ → Set X} (hB : ∀ i, MeasurableSet[mX] (B i))
    (hmX : mX = MeasurableSpace.generateFrom (Set.range B)) :
    ⨆ n, mcFilt B n = mX := by
  apply le_antisymm (iSup_le fun n => mcFilt_le hB n)
  rw [hmX]
  refine MeasurableSpace.generateFrom_le ?_
  rintro _ ⟨i, rfl⟩
  have heq : B i = ⋃ ε : Fin (i + 1) → Bool,
      ⋃ _ : ε ⟨i, Nat.lt_succ_self i⟩ = true, mcCell B (i + 1) ε := by
    ext x
    simp only [Set.mem_iUnion, exists_prop]
    constructor
    · intro hx
      classical
      refine ⟨fun j => decide (x ∈ B j.val), by simp [hx],
        Set.mem_iInter.2 fun j => ?_⟩
      by_cases hxj : x ∈ B j.val <;> simp [hxj]
    · rintro ⟨ε, hε, hx⟩
      have h1 := Set.mem_iInter.1 hx ⟨i, Nat.lt_succ_self i⟩
      rw [hε] at h1
      simpa using h1
  rw [heq]
  refine MeasurableSet.iUnion fun ε => MeasurableSet.iUnion fun _ => ?_
  exact (le_iSup (mcFilt B) (i + 1)) _ (mcCell_measurable_filt ε)

/-- 胞腔滤过。 -/
def mcFiltration {B : ℕ → Set X} (hB : ∀ i, MeasurableSet[mX] (B i)) :
    Filtration ℕ mX where
  seq := mcFilt B
  mono' := fun _ _ hnk => mcFilt_mono hnk
  le' := fun n => mcFilt_le hB n

/-- ℱ n 可测集是胞腔的有限并。 -/
theorem exists_finset_biUnion_mcCell {B : ℕ → Set X} {n : ℕ} {s : Set X}
    (hs : MeasurableSet[mcFilt B n] s) :
    ∃ t : Finset (Fin n → Bool), s = ⋃ ε ∈ t, mcCell B n ε := by
  refine MeasurableSpace.generateFrom_induction (Set.range (mcCell B n))
    (fun s _ => ∃ t : Finset (Fin n → Bool), s = ⋃ ε ∈ t, mcCell B n ε)
    ?_ ?_ ?_ ?_ s hs
  · rintro _ ⟨ε, rfl⟩ _
    exact ⟨{ε}, by ext x; simp⟩
  · exact ⟨∅, by simp⟩
  · intro s _ ih
    obtain ⟨t, rfl⟩ := ih
    refine ⟨tᶜ, ?_⟩
    ext x
    obtain ⟨δ, hδ⟩ := exists_mem_mcCell B n x
    simp only [Set.mem_compl_iff, Set.mem_iUnion, exists_prop, Finset.mem_coe,
      Finset.mem_compl]
    constructor
    · intro hx
      exact ⟨δ, fun hδt => hx ⟨δ, hδt, hδ⟩, hδ⟩
    · rintro ⟨ε, hε, hxε⟩ ⟨ε', hε', hx'⟩
      have : ε = ε' := mcCell_eq_of_mem hxε hx'
      subst this
      exact hε hε'
  · intro s _ ih
    choose t ht using ih
    classical
    refine ⟨Finset.univ.filter (fun ε => ∃ i, ε ∈ t i), ?_⟩
    ext x
    simp only [Set.mem_iUnion, exists_prop, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hx⟩
      rw [ht i] at hx
      simp only [Set.mem_iUnion, exists_prop, Finset.mem_coe] at hx
      obtain ⟨ε, hε, hxε⟩ := hx
      exact ⟨ε, ⟨i, hε⟩, hxε⟩
    · rintro ⟨ε, ⟨i, hε⟩, hxε⟩
      refine ⟨i, ?_⟩
      rw [ht i]
      exact Set.mem_biUnion hε hxε

/-! ## 胞腔简单函数 -/

/-- 胞腔上的简单函数 ∑_ε c ε · 1_{cell ε}。 -/
noncomputable def mcCellFun (B : ℕ → Set X) (n : ℕ) (c : (Fin n → Bool) → ℝ) :
    X → ℝ :=
  ∑ ε, (mcCell B n ε).indicator (fun _ => c ε)

theorem measurable_mcCellFun_filt {B : ℕ → Set X} {n : ℕ} (c : (Fin n → Bool) → ℝ) :
    Measurable[mcFilt B n] (mcCellFun B n c) := by
  have heq : mcCellFun B n c
      = fun x => ∑ ε, (mcCell B n ε).indicator (fun _ => c ε) x := by
    funext x
    simp [mcCellFun, Finset.sum_apply]
  rw [heq]
  exact Finset.measurable_sum _ fun ε _ =>
    measurable_const.indicator (mcCell_measurable_filt ε)

theorem measurable_mcCellFun {B : ℕ → Set X} (hB : ∀ i, MeasurableSet[mX] (B i))
    {n : ℕ} (c : (Fin n → Bool) → ℝ) : Measurable[mX] (mcCellFun B n c) := by
  have heq : mcCellFun B n c
      = fun x => ∑ ε, (mcCell B n ε).indicator (fun _ => c ε) x := by
    funext x
    simp [mcCellFun, Finset.sum_apply]
  rw [heq]
  exact Finset.measurable_sum _ fun ε _ =>
    measurable_const.indicator (mcCell_measurable hB ε)

theorem integrable_mcCellFun {B : ℕ → Set X} (hB : ∀ i, MeasurableSet[mX] (B i))
    {P : Measure X} [IsFiniteMeasure P] {n : ℕ} (c : (Fin n → Bool) → ℝ) :
    Integrable (mcCellFun B n c) P := by
  have heq : mcCellFun B n c
      = fun x => ∑ ε, (mcCell B n ε).indicator (fun _ => c ε) x := by
    funext x
    simp [mcCellFun, Finset.sum_apply]
  rw [heq]
  exact integrable_finsetSum _ fun ε _ =>
    (integrable_const (c ε)).indicator (mcCell_measurable hB ε)

/-- 简单函数在胞腔上的值。 -/
theorem mcCellFun_apply_of_mem {B : ℕ → Set X} {n : ℕ} (c : (Fin n → Bool) → ℝ)
    {ε : Fin n → Bool} {x : X} (hx : x ∈ mcCell B n ε) :
    mcCellFun B n c x = c ε := by
  rw [mcCellFun, Finset.sum_apply,
    Finset.sum_eq_single ε (fun δ _ hδε =>
      Set.indicator_of_notMem
        (fun hxδ => hδε (mcCell_eq_of_mem hxδ hx)) _)
      (fun h => absurd (Finset.mem_univ ε) h)]
  exact Set.indicator_of_mem hx _

/-- 简单函数在胞腔上的积分。 -/
theorem setIntegral_mcCellFun_cell {B : ℕ → Set X} (hB : ∀ i, MeasurableSet[mX] (B i))
    {P : Measure X} {n : ℕ} (c : (Fin n → Bool) → ℝ) (ε : Fin n → Bool) :
    ∫ x in mcCell B n ε, mcCellFun B n c x ∂P = c ε * (P (mcCell B n ε)).toReal := by
  rw [setIntegral_congr_fun (mcCell_measurable hB ε)
    (fun x hx => mcCellFun_apply_of_mem c hx), setIntegral_const, Measure.real,
    smul_eq_mul, mul_comm]

/-- 简单函数在胞腔有限并上的积分。 -/
theorem setIntegral_mcCellFun_biUnion {B : ℕ → Set X}
    (hB : ∀ i, MeasurableSet[mX] (B i)) {P : Measure X} [IsFiniteMeasure P]
    {n : ℕ} (c : (Fin n → Bool) → ℝ) (t : Finset (Fin n → Bool)) :
    ∫ x in ⋃ ε ∈ t, mcCell B n ε, mcCellFun B n c x ∂P
      = ∑ ε ∈ t, c ε * (P (mcCell B n ε)).toReal := by
  rw [integral_biUnion_finset t (fun ε _ => mcCell_measurable hB ε)
    (fun ε _ δ _ hεδ => mcCell_disjoint hεδ)
    (fun ε _ => (integrable_mcCellFun hB c).integrableOn)]
  exact Finset.sum_congr rfl fun ε _ => setIntegral_mcCellFun_cell hB c ε

/-- 简单函数的积分绝对值。 -/
theorem integral_abs_mcCellFun {B : ℕ → Set X} (hB : ∀ i, MeasurableSet[mX] (B i))
    {P : Measure X} [IsFiniteMeasure P] {n : ℕ} (c : (Fin n → Bool) → ℝ) :
    ∫ x, |mcCellFun B n c x| ∂P = ∑ ε, |c ε| * (P (mcCell B n ε)).toReal := by
  have habs : (fun x => |mcCellFun B n c x|) = mcCellFun B n (fun ε => |c ε|) := by
    funext x
    obtain ⟨ε, hε⟩ := exists_mem_mcCell B n x
    rw [mcCellFun_apply_of_mem c hε, mcCellFun_apply_of_mem _ hε]
  rw [habs, ← setIntegral_univ]
  have huniv : (Set.univ : Set X) = ⋃ ε ∈ Finset.univ, mcCell B n ε := by
    ext x
    simp only [Set.mem_iUnion, exists_prop, Finset.mem_coe,
      Finset.mem_univ, true_and]
    exact ⟨fun _ => exists_mem_mcCell B n x, fun _ => Set.mem_univ x⟩
  rw [huniv, setIntegral_mcCellFun_biUnion hB]

/-! ## 条件期望的胞腔公式与鞅 L¹ 收敛 -/

/-- P[φ|ℱ n] 的胞腔平均公式。 -/
theorem condExp_mcFilt_eq {B : ℕ → Set X} (hB : ∀ i, MeasurableSet[mX] (B i))
    {P : Measure X} [IsProbabilityMeasure P] {φ : X → ℝ} (hφ : Integrable φ P)
    (n : ℕ) :
    P[φ | mcFilt B n] =ᵐ[P] mcCellFun B n
      (fun ε => (∫ x in mcCell B n ε, φ x ∂P) / (P (mcCell B n ε)).toReal) := by
  refine (ae_eq_condExp_of_forall_setIntegral_eq (mcFilt_le hB n) hφ
    (fun s _ _ => (integrable_mcCellFun hB _).integrableOn) ?_
    (measurable_mcCellFun_filt _).aestronglyMeasurable).symm
  intro s hs _
  obtain ⟨t, rfl⟩ := exists_finset_biUnion_mcCell hs
  rw [setIntegral_mcCellFun_biUnion hB,
    integral_biUnion_finset t (fun ε _ => mcCell_measurable hB ε)
      (fun ε _ δ _ hεδ => mcCell_disjoint hεδ) (fun ε _ => hφ.integrableOn)]
  refine Finset.sum_congr rfl fun ε _ => ?_
  by_cases hε : (P (mcCell B n ε)).toReal = 0
  · have hPε : P (mcCell B n ε) = 0 := by
      rcases (ENNReal.toReal_eq_zero_iff _).1 hε with h | h
      · exact h
      · exact absurd h (measure_ne_top P _)
    rw [hε, mul_zero, setIntegral_measure_zero _ hPε]
  · rw [div_mul_cancel₀ _ hε]

/-- ∫|P[φ|ℱ k]| = ∑_ε |∫_{cell ε} φ|。 -/
theorem integral_abs_condExp_mcFilt {B : ℕ → Set X}
    (hB : ∀ i, MeasurableSet[mX] (B i)) {P : Measure X} [IsProbabilityMeasure P]
    {φ : X → ℝ} (hφ : Integrable φ P) (k : ℕ) :
    ∫ x, |P[φ | mcFilt B k] x| ∂P
      = ∑ ε, |∫ x in mcCell B k ε, φ x ∂P| := by
  have hae : (fun x => |P[φ | mcFilt B k] x|)
      =ᵐ[P] fun x => |mcCellFun B k
        (fun ε => (∫ x in mcCell B k ε, φ x ∂P)
          / (P (mcCell B k ε)).toReal) x| :=
    (condExp_mcFilt_eq hB hφ k).mono fun x hx =>
      congrArg (fun y : ℝ => |y|) hx
  rw [integral_congr_ae hae, integral_abs_mcCellFun hB]
  refine Finset.sum_congr rfl fun ε _ => ?_
  by_cases hε : (P (mcCell B k ε)).toReal = 0
  · have hPε : P (mcCell B k ε) = 0 := by
      rcases (ENNReal.toReal_eq_zero_iff _).1 hε with h | h
      · exact h
      · exact absurd h (measure_ne_top P _)
    rw [hε, mul_zero, setIntegral_measure_zero _ hPε, abs_zero]
  · rw [abs_div, abs_of_nonneg ENNReal.toReal_nonneg, div_mul_cancel₀ _ hε]

/-- ∫|f| 与 eLpNorm 的换算。 -/
theorem integral_abs_eq_toReal_eLpNorm {P : Measure X} {f : X → ℝ}
    (hf : Integrable f P) : ∫ x, |f x| ∂P = (eLpNorm f 1 P).toReal := by
  rw [eLpNorm_one_eq_lintegral_eNorm hf.1,
    ← ofReal_integral_norm_eq_lintegral_eNorm hf,
    ENNReal.toReal_ofReal (integral_nonneg fun x => norm_nonneg _)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x =>
    (Real.norm_eq_abs (f x)).symm)

/-- 鞅 L¹ 收敛：∫|P[φ|ℱ n] - φ| → 0。 -/
theorem tendsto_integral_abs_sub_condExp_mcFilt {B : ℕ → Set X}
    (hB : ∀ i, MeasurableSet[mX] (B i))
    (hmX : mX = MeasurableSpace.generateFrom (Set.range B))
    {P : Measure X} [IsProbabilityMeasure P] {φ : X → ℝ} (hφ : Integrable φ P) :
    Tendsto (fun n => ∫ x, |P[φ | mcFilt B n] x - φ x| ∂P) atTop (𝓝 0) := by
  set ℱ := mcFiltration hB with hℱ
  have hsup : ⨆ n, ℱ n = mX := iSup_mcFilt_eq hB hmX
  have hlim := MeasureTheory.tendsto_eLpNorm_condExp (ℱ := ℱ) (μ := P) φ
  have hae : P[φ | ⨆ n, ℱ n] =ᵐ[P] φ := by
    refine condExp_of_aestronglyMeasurable' (le_of_eq hsup) ?_ hφ
    rw [hsup]
    exact hφ.1
  have hlim2 : Tendsto (fun n => eLpNorm (P[φ | mcFilt B n] - φ) 1 P)
      atTop (𝓝 0) := by
    refine hlim.congr fun n => ?_
    exact eLpNorm_congr_ae (Filter.EventuallyEq.sub Filter.EventuallyEq.rfl hae)
  have htoReal : Tendsto (fun n => (eLpNorm (P[φ | mcFilt B n] - φ) 1 P).toReal)
      atTop (𝓝 0) := by
    have hcont : ContinuousAt ENNReal.toReal 0 :=
      ENNReal.continuousAt_toReal (by simp)
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      hcont.tendsto.comp hlim2
  refine htoReal.congr fun n => ?_
  rw [← integral_abs_eq_toReal_eLpNorm
    (integrable_condExp.sub hφ : Integrable (P[φ | mcFilt B n] - φ) P)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => by
    simp [Pi.sub_apply])

/-- |∫|f| - ∫|ψ|| ≤ ∫|f - ψ|。 -/
theorem abs_integral_abs_sub_le {P : Measure X} {f ψ : X → ℝ}
    (hf : Integrable f P) (hψ : Integrable ψ P) :
    |(∫ x, |f x| ∂P) - ∫ x, |ψ x| ∂P| ≤ ∫ x, |f x - ψ x| ∂P := by
  calc |(∫ x, |f x| ∂P) - ∫ x, |ψ x| ∂P|
      = |∫ x, (|f x| - |ψ x|) ∂P| := by
        rw [integral_sub hf.abs hψ.abs]
    _ ≤ ∫ x, |(|f x| - |ψ x|)| ∂P := abs_integral_le_integral_abs
    _ ≤ ∫ x, |f x - ψ x| ∂P :=
        integral_mono_ae ((hf.abs.sub hψ.abs).abs) (hf.sub hψ).abs
          (Filter.Eventually.of_forall fun x => abs_abs_sub_abs_le_abs_sub _ _)

/-- 由 L¹ 逼近推出积分绝对值的收敛。 -/
theorem tendsto_integral_abs_of_tendsto {P : Measure X} {ψ : X → ℝ}
    (hψ : Integrable ψ P) {u : ℕ → ℝ} {f : ℕ → X → ℝ}
    (hu : ∀ n, u n = ∫ x, |f n x| ∂P) (hf : ∀ n, Integrable (f n) P)
    (hlim : Tendsto (fun n => ∫ x, |f n x - ψ x| ∂P) atTop (𝓝 0)) :
    Tendsto u atTop (𝓝 (∫ x, |ψ x| ∂P)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hbound : ∀ n, dist (u n) (∫ x, |ψ x| ∂P)
      ≤ ∫ x, |f n x - ψ x| ∂P := by
    intro n
    rw [Real.dist_eq, hu n]
    exact abs_integral_abs_sub_le (hf n) hψ
  exact squeeze_zero (fun _ => dist_nonneg) hbound hlim

/-! ## 归一化概率测度 P 与系数 a_D -/

/-- 总质量 m = η(X) + ν(X)。 -/
noncomputable def mcMass (p : McM X × McM X) : ℝ :=
  (p.1.1 univ).toReal + (p.2.1 univ).toReal

theorem mcMass_nonneg (p : McM X × McM X) : 0 ≤ mcMass p :=
  add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

theorem mcM_measure_ne_top (η : McM X) (s : Set X) : η.1 s ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top
    (le_trans (measure_mono (subset_univ s)) η.2)

theorem measurable_mcM_eval {s : Set X} (hs : MeasurableSet[mX] s) :
    Measurable fun η : McM X => (η.1 s).toReal :=
  ENNReal.measurable_toReal.comp
    ((Measure.measurable_coe hs).comp measurable_subtype_coe)

theorem measurable_mcMass : Measurable (mcMass (X := X)) :=
  ((measurable_mcM_eval MeasurableSet.univ).comp measurable_fst).add
    ((measurable_mcM_eval MeasurableSet.univ).comp measurable_snd)

/-- m = 0 ⟺ η = ν = 0。 -/
theorem mcMass_eq_zero_iff {p : McM X × McM X} :
    mcMass p = 0 ↔ p.1.1 = 0 ∧ p.2.1 = 0 := by
  constructor
  · intro hm
    have h1 : (p.1.1 univ).toReal = 0 :=
      le_antisymm (by
        have hle : (p.1.1 univ).toReal ≤ mcMass p :=
          le_add_of_nonneg_right ENNReal.toReal_nonneg
        rw [hm] at hle
        exact hle) ENNReal.toReal_nonneg
    have h2 : (p.2.1 univ).toReal = 0 :=
      le_antisymm (by
        have hle : (p.2.1 univ).toReal ≤ mcMass p :=
          le_add_of_nonneg_left ENNReal.toReal_nonneg
        rw [hm] at hle
        exact hle) ENNReal.toReal_nonneg
    have hzero : ∀ η : McM X, (η.1 univ).toReal = 0 → η.1 = 0 := by
      intro η hη
      have huniv : η.1 univ = 0 := by
        rcases (ENNReal.toReal_eq_zero_iff _).1 hη with h | h
        · exact h
        · exact absurd h (mcM_measure_ne_top η univ)
      ext s _
      exact le_antisymm (by
        calc η.1 s ≤ η.1 univ := measure_mono (subset_univ s)
          _ = 0 := huniv) bot_le
    exact ⟨hzero p.1 h1, hzero p.2 h2⟩
  · rintro ⟨hη, hν⟩
    simp [mcMass, hη, hν]

/-- 归一化测度 (η+ν)/m；m = 0 时取 dirac x0（此时 η = ν = 0）。 -/
noncomputable def mcPMeasure (x0 : X) (p : McM X × McM X) : Measure X :=
  (ENNReal.ofReal (mcMass p))⁻¹ • (p.1.1 + p.2.1)
    + (if mcMass p = 0 then Measure.dirac x0 else 0)

theorem isProbabilityMeasure_mcPMeasure (x0 : X) (p : McM X × McM X) :
    IsProbabilityMeasure (mcPMeasure x0 p) := by
  refine ⟨?_⟩
  by_cases hm : mcMass p = 0
  · obtain ⟨hη, hν⟩ := mcMass_eq_zero_iff.1 hm
    simp [mcPMeasure, hm, hη, hν, Measure.dirac_apply_of_mem (Set.mem_univ x0)]
  · have hmpos : 0 < mcMass p := lt_of_le_of_ne (mcMass_nonneg p) (Ne.symm hm)
    have hof : ENNReal.ofReal (mcMass p) = p.1.1 univ + p.2.1 univ := by
      rw [mcMass, ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (mcM_measure_ne_top p.1 univ),
        ENNReal.ofReal_toReal (mcM_measure_ne_top p.2 univ)]
    simp only [mcPMeasure, hm, if_false, add_zero]
    rw [smul_apply, smul_eq_mul, Measure.add_apply, ← hof]
    exact ENNReal.inv_mul_cancel (ENNReal.ofReal_ne_zero_iff.2 hmpos)
      ENNReal.ofReal_ne_top

/-- P 映射：(η,ν) ↦ 归一化概率测度。 -/
noncomputable def mcPmap (x0 : X) (p : McM X × McM X) : ProbabilityMeasure X :=
  ⟨mcPMeasure x0 p, isProbabilityMeasure_mcPMeasure x0 p⟩

theorem mcPmap_toMeasure_of_ne {x0 : X} {p : McM X × McM X} (hm : mcMass p ≠ 0) :
    (mcPmap x0 p).toMeasure
      = (ENNReal.ofReal (mcMass p))⁻¹ • (p.1.1 + p.2.1) := by
  simp [mcPmap, mcPMeasure, hm]

/-- P(D) 的实数值：((η D).toReal + (ν D).toReal) / m。 -/
theorem mcPmap_apply_toReal {x0 : X} {p : McM X × McM X} (hm : mcMass p ≠ 0)
    (s : Set X) :
    ((mcPmap x0 p).toMeasure s).toReal
      = ((p.1.1 s).toReal + (p.2.1 s).toReal) / mcMass p := by
  rw [mcPmap_toMeasure_of_ne hm, smul_apply, smul_eq_mul, Measure.add_apply,
    ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (mcMass_nonneg p),
    ENNReal.toReal_add (mcM_measure_ne_top p.1 s) (mcM_measure_ne_top p.2 s),
    div_eq_inv_mul]

theorem measurable_mcPMeasure (x0 : X) : Measurable (mcPMeasure x0) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  have heq : (fun p : McM X × McM X => mcPMeasure x0 p s)
      = fun p => (ENNReal.ofReal (mcMass p))⁻¹ * (p.1.1 s + p.2.1 s)
        + (if mcMass p = 0 then Measure.dirac x0 s else 0) := by
    funext p
    by_cases hm : mcMass p = 0 <;>
      simp [mcPMeasure, hm, Measure.add_apply, smul_apply, smul_eq_mul,
        mul_add]
  rw [heq]
  refine Measurable.add (Measurable.mul ?_ ?_) ?_
  · exact measurable_inv.comp (ENNReal.measurable_ofReal.comp measurable_mcMass)
  · exact ((Measure.measurable_coe hs).comp
      (measurable_subtype_coe.comp measurable_fst)).add
      ((Measure.measurable_coe hs).comp
        (measurable_subtype_coe.comp measurable_snd))
  · have hpiece : (fun p : McM X × McM X =>
          if mcMass p = 0 then Measure.dirac x0 s else 0)
        = {p | mcMass p = 0}.piecewise (fun _ => Measure.dirac x0 s)
          (fun _ => 0) := by
      funext p
      by_cases h : mcMass p = 0 <;> simp [h, Set.piecewise]
    rw [hpiece]
    exact Measurable.piecewise (measurable_mcMass (measurableSet_singleton 0))
      measurable_const measurable_const

theorem measurable_mcPmap (x0 : X) : Measurable (mcPmap x0) :=
  Measurable.subtype_mk (measurable_mcPMeasure x0)

/-- 系数 a_D = m(η D - ν D)/(η D + ν D)（实数值，除零为零）。 -/
noncomputable def mcA (B : ℕ → Set X) (n : ℕ) (ε : Fin n → Bool)
    (p : McM X × McM X) : ℝ :=
  mcMass p * ((p.1.1 (mcCell B n ε)).toReal - (p.2.1 (mcCell B n ε)).toReal)
    / ((p.1.1 (mcCell B n ε)).toReal + (p.2.1 (mcCell B n ε)).toReal)

theorem measurable_mcA {B : ℕ → Set X} (hB : ∀ i, MeasurableSet[mX] (B i))
    {n : ℕ} (ε : Fin n → Bool) : Measurable (mcA B n ε) := by
  have h1 : Measurable fun p : McM X × McM X => (p.1.1 (mcCell B n ε)).toReal :=
    (measurable_mcM_eval (mcCell_measurable hB ε)).comp measurable_fst
  have h2 : Measurable fun p : McM X × McM X => (p.2.1 (mcCell B n ε)).toReal :=
    (measurable_mcM_eval (mcCell_measurable hB ε)).comp measurable_snd
  exact (measurable_mcMass.mul (h1.sub h2)).div (h1.add h2)

/-- S(n,k,η,ν) = ∑_{C∈π_k} |∑_{D∈π_n} a_D · C(P)(C×D)|。 -/
noncomputable def mcS (B : ℕ → Set X) (x0 : X)
    (C : ProbabilityMeasure X → ProbabilityMeasure (X × X)) (n k : ℕ)
    (p : McM X × McM X) : ℝ :=
  ∑ ε : Fin k → Bool, |∑ δ : Fin n → Bool, mcA B n δ p
    * ((C (mcPmap x0 p)).toMeasure (mcCell B k ε ×ˢ mcCell B n δ)).toReal|

/-- 中间逼近量 ∫|P[h_n|G]|，h_n = ∑_D a_D 1_D。 -/
noncomputable def mcApprox (B : ℕ → Set X) (x0 : X)
    (n : ℕ) (p : McM X × McM X) : ℝ :=
  ∫ x, |(mcPmap x0 p).toMeasure[mcCellFun B n (mcA B n · p) | G] x|
    ∂(mcPmap x0 p).toMeasure

/-- 普遍可测的绝对值。 -/
theorem UnivMeas.abs {α : Type*} [MeasurableSpace α] {f : α → ℝ}
    (hf : UnivMeas f) : UnivMeas fun a => |f a| :=
  (hf.comp_measurable continuous_abs.measurable).congr fun _ => rfl

theorem measurable_coup_eval {C : ProbabilityMeasure X → ProbabilityMeasure (X × X)}
    (hC : Measurable C) (x0 : X) {E : Set (X × X)} (hE : MeasurableSet E) :
    Measurable fun p : McM X × McM X => ((C (mcPmap x0 p)).toMeasure E).toReal :=
  ENNReal.measurable_toReal.comp ((Measure.measurable_coe hE).comp
    (measurable_subtype_coe.comp (hC.comp (measurable_mcPmap x0))))

theorem univMeas_coup_eval {C : ProbabilityMeasure X → ProbabilityMeasure (X × X)}
    (hC : UnivMeas C) (x0 : X) {E : Set (X × X)} (hE : MeasurableSet E) :
    UnivMeas fun p : McM X × McM X => ((C (mcPmap x0 p)).toMeasure E).toReal := by
  have h := (hC.measurable_comp (measurable_mcPmap x0)).comp_measurable
    (g := fun Q : ProbabilityMeasure (X × X) => (Q.toMeasure E).toReal)
    (ENNReal.measurable_toReal.comp
      ((Measure.measurable_coe hE).comp measurable_subtype_coe))
  exact h.congr fun _ => rfl

/-- S 可测（Borel 版）。 -/
theorem measurable_mcS {B : ℕ → Set X} (hB : ∀ i, MeasurableSet[mX] (B i))
    {C : ProbabilityMeasure X → ProbabilityMeasure (X × X)} (hC : Measurable C)
    (x0 : X) (n k : ℕ) : Measurable (mcS B x0 C n k) := by
  refine Finset.measurable_sum _ fun ε _ =>
    continuous_abs.measurable.comp ?_
  refine Finset.measurable_sum _ fun δ _ => ?_
  exact (measurable_mcA hB δ).mul (measurable_coup_eval hC x0
    ((mcCell_measurable hB ε).prod (mcCell_measurable hB δ)))

/-- S 普遍可测。 -/
theorem univMeas_mcS {B : ℕ → Set X} (hB : ∀ i, MeasurableSet[mX] (B i))
    {C : ProbabilityMeasure X → ProbabilityMeasure (X × X)} (hC : UnivMeas C)
    (x0 : X) (n k : ℕ) : UnivMeas (mcS B x0 C n k) := by
  refine UnivMeas.finset_sum fun ε _ => UnivMeas.abs ?_
  refine UnivMeas.finset_sum fun δ _ => ?_
  exact (UnivMeas.of_measurable (measurable_mcA hB δ)).mul
    (univMeas_coup_eval hC x0
      ((mcCell_measurable hB ε).prod (mcCell_measurable hB δ)))

/-! ## Tower 恒等式与 k 极限 -/

/-- ∫_s P[1_t|G] = mcCoup G P s t。 -/
theorem setIntegral_condExp_indicator_eq_mcCoup (hG : G ≤ mX)
    {P : Measure X} [IsProbabilityMeasure P] {s t : Set X}
    (hs : MeasurableSet[mX] s) (ht : MeasurableSet[mX] t) :
    ∫ x in s, P[t.indicator (1 : X → ℝ) | G] x ∂P = mcCoup G P s t := by
  have hgt : Integrable
      (s.indicator (1 : X → ℝ) * P[t.indicator (1 : X → ℝ) | G]) P := by
    refine (integrable_const (1 : ℝ)).mono' ?_ ?_
    · exact ((measurable_one.indicator hs).mul
        (stronglyMeasurable_condExp.measurable.mono hG le_rfl)).aestronglyMeasurable
    · have hb : ∀ᵐ x ∂P, |P[t.indicator (1 : X → ℝ) | G] x| ≤ 1 :=
        ae_bdd_abs_condExp_of_ae_bdd_abs (Filter.Eventually.of_forall fun x => by
          by_cases hx : x ∈ t <;>
            simp [Set.indicator_of_mem, Set.indicator_of_notMem, hx])
      filter_upwards [hb] with x hx
      simp only [Real.norm_eq_abs, Pi.mul_apply]
      by_cases hxs : x ∈ s <;>
        simp [Set.indicator_of_mem, Set.indicator_of_notMem, hxs, hx]
  calc ∫ x in s, P[t.indicator (1 : X → ℝ) | G] x ∂P
      = ∫ x, s.indicator (1 : X → ℝ) x
          * P[t.indicator (1 : X → ℝ) | G] x ∂P := by
        rw [← integral_indicator hs]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        by_cases hx : x ∈ s <;>
          simp [Set.indicator_of_mem, Set.indicator_of_notMem, hx]
    _ = ∫ x, P[s.indicator (1 : X → ℝ)
          * P[t.indicator (1 : X → ℝ) | G] | G] x ∂P :=
        (integral_condExp hG).symm
    _ = ∫ x, P[s.indicator (1 : X → ℝ) | G] x
          * P[t.indicator (1 : X → ℝ) | G] x ∂P :=
        integral_congr_ae
          ((condExp_mul_of_stronglyMeasurable_right stronglyMeasurable_condExp
            hgt (integrable_indicator_one hs)).mono fun x hx => by
            simpa using hx)
    _ = mcCoup G P s t := rfl

/-- ∫_s P[h_n|G] = ∑_D c_D · mcCoup G P s D。 -/
theorem setIntegral_condExp_mcCellFun (hG : G ≤ mX)
    {B : ℕ → Set X} (hB : ∀ i, MeasurableSet[mX] (B i))
    {P : Measure X} [IsProbabilityMeasure P] {n : ℕ}
    (c : (Fin n → Bool) → ℝ) {s : Set X} (hs : MeasurableSet[mX] s) :
    ∫ x in s, P[mcCellFun B n c | G] x ∂P
      = ∑ δ, c δ * mcCoup G P s (mcCell B n δ) := by
  have hfun : mcCellFun B n c
      = ∑ δ, c δ • (mcCell B n δ).indicator (1 : X → ℝ) := by
    refine Finset.sum_congr rfl fun δ _ => ?_
    funext x
    by_cases hx : x ∈ mcCell B n δ <;>
      simp [Set.indicator_of_mem, Set.indicator_of_notMem, hx]
  have hae : P[mcCellFun B n c | G]
      =ᵐ[P] ∑ δ, c δ • P[(mcCell B n δ).indicator (1 : X → ℝ) | G] := by
    rw [hfun]
    refine (condExp_finsetSum (fun δ _ =>
      (integrable_indicator_one (mcCell_measurable hB δ)).smul (c δ)) G).trans ?_
    filter_upwards [ae_all_iff.2 fun δ =>
      condExp_smul (c δ) ((mcCell B n δ).indicator (1 : X → ℝ)) G] with x hx
    simp only [Finset.sum_apply]
    exact Finset.sum_congr rfl fun δ _ => hx δ
  calc ∫ x in s, P[mcCellFun B n c | G] x ∂P
      = ∫ x in s, (∑ δ, c δ
          • P[(mcCell B n δ).indicator (1 : X → ℝ) | G]) x ∂P :=
        setIntegral_congr_ae hs (by
          filter_upwards [hae] with x hx _
          exact hx)
    _ = ∫ x in s, ∑ δ, (c δ
          • P[(mcCell B n δ).indicator (1 : X → ℝ) | G]) x ∂P :=
        integral_congr_ae (Filter.Eventually.of_forall fun x =>
          Finset.sum_apply x _ _)
    _ = ∑ δ, ∫ x in s, (c δ
          • P[(mcCell B n δ).indicator (1 : X → ℝ) | G]) x ∂P :=
        integral_finsetSum _ fun δ _ =>
          (integrable_condExp.smul (c δ)).integrableOn
    _ = ∑ δ, c δ * mcCoup G P s (mcCell B n δ) := by
        refine Finset.sum_congr rfl fun δ _ => ?_
        simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul,
          setIntegral_condExp_indicator_eq_mcCoup G hG hs
            (mcCell_measurable hB δ)]

/-- k 极限：S(n,k,p) → ∫|P[h_n|G]|。 -/
theorem tendsto_mcS (hG : G ≤ mX) {B : ℕ → Set X}
    (hB : ∀ i, MeasurableSet[mX] (B i))
    (hmX : mX = MeasurableSpace.generateFrom (Set.range B))
    {C : ProbabilityMeasure X → ProbabilityMeasure (X × X)}
    (hC : ∀ (P : ProbabilityMeasure X) (A B' : Set X),
      MeasurableSet[mX] A → MeasurableSet[mX] B' →
      ((C P).toMeasure (A ×ˢ B')).toReal = mcCoup G P.toMeasure A B')
    (x0 : X) (n : ℕ) (p : McM X × McM X) :
    Tendsto (fun k => mcS B x0 C n k p) atTop (𝓝 (mcApprox G B x0 n p)) := by
  haveI : IsProbabilityMeasure (mcPmap x0 p).toMeasure := (mcPmap x0 p).2
  refine tendsto_integral_abs_of_tendsto
    (ψ := (mcPmap x0 p).toMeasure[mcCellFun B n (mcA B n · p) | G])
    integrable_condExp
    (f := fun k => (mcPmap x0 p).toMeasure[
      (mcPmap x0 p).toMeasure[mcCellFun B n (mcA B n · p) | G]
      | mcFilt B k]) ?_ (fun _ => integrable_condExp) ?_
  · intro k
    rw [integral_abs_condExp_mcFilt
      (φ := (mcPmap x0 p).toMeasure[mcCellFun B n (mcA B n · p) | G])
      hB integrable_condExp k]
    refine Finset.sum_congr rfl fun ε _ => ?_
    congr 1
    rw [setIntegral_condExp_mcCellFun G hG hB _ (mcCell_measurable hB ε)]
    refine Finset.sum_congr rfl fun δ _ => ?_
    rw [hC (mcPmap x0 p) _ _ (mcCell_measurable hB ε)
      (mcCell_measurable hB δ)]
  · exact tendsto_integral_abs_sub_condExp_mcFilt hB hmX integrable_condExp

/-- rnDeriv 实部可积（有限测度）。 -/
theorem integrable_toReal_rnDeriv_mc {μ ν : Measure X} [IsFiniteMeasure μ] :
    Integrable (fun x => (μ.rnDeriv ν x).toReal) ν :=
  integrable_toReal_of_lintegral_ne_top
    (Measure.measurable_rnDeriv μ ν).aemeasurable
    (Measure.lintegral_rnDeriv_lt_top μ ν).ne

/-! ## n 极限与结论 -/

/-- n 极限：∫|P[h_n|G]| → v_G(η,ν)。 -/
theorem tendsto_mcApprox (hG : G ≤ mX) {B : ℕ → Set X}
    (hB : ∀ i, MeasurableSet[mX] (B i))
    (hmX : mX = MeasurableSpace.generateFrom (Set.range B))
    (x0 : X) (p : McM X × McM X) :
    Tendsto (fun n => mcApprox G B x0 n p) atTop (𝓝 (mcV G p.1.1 p.2.1)) := by
  by_cases hm : mcMass p = 0
  · obtain ⟨hη, hν⟩ := mcMass_eq_zero_iff.1 hm
    have hzero : (fun n => mcApprox G B x0 n p) = fun _ => 0 := by
      funext n
      have hc : (fun δ => mcA B n δ p) = fun _ => 0 :=
        funext fun δ => by simp [mcA, hm]
      have hfun : mcCellFun B n (fun _ => (0 : ℝ)) = 0 := by
        funext x
        simp [mcCellFun, Finset.sum_apply, Set.indicator_apply]
      simp [mcApprox, hc, hfun]
    have hv : mcV G p.1.1 p.2.1 = 0 := by
      rw [hη, hν]
      haveI : Nonempty {H : Set X // MeasurableSet[G] H} :=
        ⟨⟨univ, MeasurableSet.univ⟩⟩
      simp [mcV]
    rw [hzero, hv]
    exact tendsto_const_nhds
  · haveI : IsProbabilityMeasure (mcPmap x0 p).toMeasure := (mcPmap x0 p).2
    haveI : IsFiniteMeasure p.1.1 :=
      ⟨lt_of_le_of_lt p.1.2 ENNReal.one_lt_top⟩
    haveI : IsFiniteMeasure p.2.1 :=
      ⟨lt_of_le_of_lt p.2.2 ENNReal.one_lt_top⟩
    set h : X → ℝ := fun x => (p.1.1.rnDeriv (mcPmap x0 p).toMeasure x).toReal
      - (p.2.1.rnDeriv (mcPmap x0 p).toMeasure x).toReal with hh_def
    have hηP : p.1.1 ≪ (mcPmap x0 p).toMeasure := by
      rw [mcPmap_toMeasure_of_ne hm]
      exact (Measure.AbsolutelyContinuous.rfl.add_right p.2.1).smul_right
        (by simp)
    have hνP : p.2.1 ≪ (mcPmap x0 p).toMeasure := by
      rw [mcPmap_toMeasure_of_ne hm]
      exact (Measure.AbsolutelyContinuous.rfl.add_right' p.1.1).smul_right
        (by simp)
    have hh : Integrable h (mcPmap x0 p).toMeasure :=
      integrable_toReal_rnDeriv_mc.sub integrable_toReal_rnDeriv_mc
    have hrep : ∀ H : Set X, MeasurableSet[mX] H →
        ∫ x in H, h x ∂(mcPmap x0 p).toMeasure
          = (p.1.1 H).toReal - (p.2.1 H).toReal := by
      intro H _
      rw [hh_def, integral_sub integrable_toReal_rnDeriv_mc.integrableOn
        integrable_toReal_rnDeriv_mc.integrableOn,
        Measure.setIntegral_toReal_rnDeriv hηP H,
        Measure.setIntegral_toReal_rnDeriv hνP H]
      simp [Measure.real]
    have hv : mcV G p.1.1 p.2.1
        = ∫ x, |(mcPmap x0 p).toMeasure[h | G] x| ∂(mcPmap x0 p).toMeasure :=
      mcV_eq_integral_abs_condExp G hG hh hrep
    rw [hv]
    refine tendsto_integral_abs_of_tendsto integrable_condExp
      (f := fun n => (mcPmap x0 p).toMeasure[mcCellFun B n (mcA B n · p) | G])
      (fun _ => rfl) (fun _ => integrable_condExp) ?_
    refine squeeze_zero (fun n => integral_nonneg fun _ => abs_nonneg _) (fun n => ?_)
      (tendsto_integral_abs_sub_condExp_mcFilt hB hmX hh)
    have hhn : mcCellFun B n (mcA B n · p)
        =ᵐ[(mcPmap x0 p).toMeasure]
          (mcPmap x0 p).toMeasure[h | mcFilt B n] := by
      have hcoeff : (fun δ => mcA B n δ p)
          = fun δ => (∫ x in mcCell B n δ, h x ∂(mcPmap x0 p).toMeasure)
            / ((mcPmap x0 p).toMeasure (mcCell B n δ)).toReal := by
        funext δ
        rw [hrep _ (mcCell_measurable hB δ), mcPmap_apply_toReal hm]
        by_cases hsum : (p.1.1 (mcCell B n δ)).toReal
            + (p.2.1 (mcCell B n δ)).toReal = 0
        · have h1 : (p.1.1 (mcCell B n δ)).toReal = 0 :=
            le_antisymm (by
              have hle := le_add_of_nonneg_right
                (a := (p.1.1 (mcCell B n δ)).toReal)
                (b := (p.2.1 (mcCell B n δ)).toReal) ENNReal.toReal_nonneg
              rw [hsum] at hle
              exact hle) ENNReal.toReal_nonneg
          have h2 : (p.2.1 (mcCell B n δ)).toReal = 0 :=
            le_antisymm (by
              have hle : (p.2.1 (mcCell B n δ)).toReal
                  ≤ (p.1.1 (mcCell B n δ)).toReal
                    + (p.2.1 (mcCell B n δ)).toReal :=
                le_add_of_nonneg_left ENNReal.toReal_nonneg
              rw [hsum] at hle
              exact hle) ENNReal.toReal_nonneg
          simp [mcA, h1, h2]
        · rw [mcA, div_div_eq_mul_div]
          ring
      rw [hcoeff]
      exact (condExp_mcFilt_eq hB hh n).symm
    calc ∫ x, |(mcPmap x0 p).toMeasure[mcCellFun B n (mcA B n · p) | G] x
            - (mcPmap x0 p).toMeasure[h | G] x| ∂(mcPmap x0 p).toMeasure
        = ∫ x, |(mcPmap x0 p).toMeasure[
            mcCellFun B n (mcA B n · p) - h | G] x|
            ∂(mcPmap x0 p).toMeasure := by
          refine integral_congr_ae
            ((condExp_sub (integrable_mcCellFun hB (mcA B n · p)) hh G).mono
              fun x hx => ?_)
          simp only [Pi.sub_apply] at hx
          exact congrArg (fun y : ℝ => |y|) hx.symm
      _ ≤ ∫ x, |mcCellFun B n (mcA B n · p) x - h x|
            ∂(mcPmap x0 p).toMeasure :=
          integral_abs_condExp_le _
      _ = ∫ x, |(mcPmap x0 p).toMeasure[h | mcFilt B n] x - h x|
            ∂(mcPmap x0 p).toMeasure :=
          integral_congr_ae (hhn.mono fun x hx =>
            congrArg (fun y : ℝ => |y - h x|) hx)

/-- 必要性（Borel）：C Borel 可测 ⇒ v_G Borel 可测。 -/
theorem measurable_mcV_of_measurable_coup (hG : G ≤ mX)
    {B : ℕ → Set X} (hB : ∀ i, MeasurableSet[mX] (B i))
    (hmX : mX = MeasurableSpace.generateFrom (Set.range B)) [Nonempty X]
    {C : ProbabilityMeasure X → ProbabilityMeasure (X × X)} (hCmeas : Measurable C)
    (hC : ∀ (P : ProbabilityMeasure X) (A B' : Set X),
      MeasurableSet[mX] A → MeasurableSet[mX] B' →
      ((C P).toMeasure (A ×ˢ B')).toReal = mcCoup G P.toMeasure A B') :
    Measurable fun p : McM X × McM X => mcV G p.1.1 p.2.1 := by
  obtain ⟨x0⟩ := ‹Nonempty X›
  have happrox : ∀ n, Measurable (mcApprox G B x0 n) := by
    intro n
    refine measurable_of_tendsto_metrizable
      (f := fun k => mcS B x0 C n k) (fun k => measurable_mcS hB hCmeas x0 n k) ?_
    exact tendsto_pi_nhds.2 fun p => tendsto_mcS G hG hB hmX hC x0 n p
  refine measurable_of_tendsto_metrizable
    (f := fun n => mcApprox G B x0 n) happrox ?_
  exact tendsto_pi_nhds.2 fun p => tendsto_mcApprox G hG hB hmX x0 p

/-- 必要性（普遍可测）：C 普遍可测 ⇒ v_G 普遍可测。 -/
theorem univMeas_mcV_of_univMeas_coup (hG : G ≤ mX)
    {B : ℕ → Set X} (hB : ∀ i, MeasurableSet[mX] (B i))
    (hmX : mX = MeasurableSpace.generateFrom (Set.range B)) [Nonempty X]
    {C : ProbabilityMeasure X → ProbabilityMeasure (X × X)} (hCmeas : UnivMeas C)
    (hC : ∀ (P : ProbabilityMeasure X) (A B' : Set X),
      MeasurableSet[mX] A → MeasurableSet[mX] B' →
      ((C P).toMeasure (A ×ˢ B')).toReal = mcCoup G P.toMeasure A B') :
    UnivMeas fun p : McM X × McM X => mcV G p.1.1 p.2.1 := by
  obtain ⟨x0⟩ := ‹Nonempty X›
  have happrox : ∀ n, UnivMeas (mcApprox G B x0 n) := by
    intro n
    refine UnivMeas.of_tendsto
      (f := fun k => mcS B x0 C n k) (fun k => univMeas_mcS hB hCmeas x0 n k) ?_
    intro p
    exact tendsto_mcS G hG hB hmX hC x0 n p
  refine UnivMeas.of_tendsto (f := fun n => mcApprox G B x0 n) happrox ?_
  intro p
  exact tendsto_mcApprox G hG hB hmX x0 p

end Mc
