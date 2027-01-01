import KiharaNgMass
import KiharaNgPIdeal

/-! 可和理想是 P-理想（原文 §5 首段）：尾部质量可任意小，
取伪并即得。定理 B 两方向左端均为可和理想，配合 P-理想坍缩
`pIdeal_collapse` 把游戏化比较化为经典 Katětov 比较。 -/
namespace KiharaNg
open Set Filter Topology
open scoped ENNReal BigOperators

/-- 可数并的质量不超过各部分质量之和。 -/
theorem mass_iUnion_le (w : ℕ → ℝ≥0∞) (B : ℕ → Set ℕ) :
    Mass w (⋃ n, B n) ≤ ∑' n, Mass w (B n) := by
  have h1 : Mass w (⋃ n, B n) = ∑' i, (⋃ n, B n).indicator w i := by
    rw [Mass, tsum_subtype]
  have h2 : ∀ n, Mass w (B n) = ∑' i, (B n).indicator w i := fun n => by
    rw [Mass, tsum_subtype]
  rw [h1]
  simp_rw [h2]
  rw [tsum_comm]
  apply tsum_le_tsum
  intro i
  by_cases hi : i ∈ ⋃ n, B n
  · obtain ⟨n, hn⟩ := mem_iUnion.mp hi
    rw [indicator_of_mem hi]
    calc w i = (B n).indicator w i := (indicator_of_mem hn w).symm
      _ ≤ ∑' m, (B m).indicator w i := ENNReal.le_tsum (f := fun m => (B m).indicator w i) n
  · rw [indicator_of_notMem hi]
    exact bot_le

/-- 尾部质量：有限集外截断的质量随截断增大趋于零。 -/
theorem mass_tail_tendsto {w : ℕ → ℝ≥0∞} {A : Set ℕ} (hA : Mass w A < ⊤) :
    Tendsto (fun s : Finset ℕ => Mass w (A \ s)) atTop (𝓝 0) := by
  have hf : ∑' i, A.indicator w i ≠ ⊤ := by
    rw [← tsum_subtype]; exact hA.ne
  have h := ENNReal.tendsto_tsum_compl_atTop_zero hf
  refine h.congr (fun s => ?_)
  show (∑' b : {x // x ∉ s}, A.indicator w b) = Mass w (A \ s)
  show (∑' b : ↥((s : Set ℕ))ᶜ, A.indicator w b) = Mass w (A \ s)
  rw [Mass, tsum_subtype, tsum_subtype]
  apply tsum_congr
  intro i
  by_cases hi : i ∈ A \ s
  · rw [indicator_of_mem hi, indicator_of_mem (fun h => hi.2 (by simpa using h)),
      indicator_of_mem hi.1]
  · rw [indicator_of_notMem hi]
    by_cases his : i ∈ s
    · rw [indicator_of_notMem (by simpa using his)]
    · rw [indicator_of_mem (by simpa using his)]
      exact indicator_of_notMem (f := w) (fun hA' => hi ⟨hA', his⟩)

/-- 任意可和理想是 P-理想。 -/
theorem summable_pIdeal (w : ℕ → ℝ≥0∞) (hw : ∀ n, w n < ⊤)
    (hdiv : ∑' n, w n = ⊤) : IsPIdeal (summableIdeal w hw hdiv) := by
  intro H hH
  have hchoice : ∀ n, ∃ s : Finset ℕ, Mass w (H n \ s) < (1 / 2 : ℝ≥0∞) ^ n := by
    intro n
    have h := mass_tail_tendsto (w := w) (A := H n) (hH n)
    have hev := h.eventually (Iio_mem_nhds (show (0 : ℝ≥0∞) < (1 / 2) ^ n from ENNReal.pow_pos (by norm_num) n))
    obtain ⟨s, hs⟩ := eventually_atTop.mp hev
    exact ⟨s, hs s le_rfl⟩
  choose s hs using hchoice
  refine ⟨⋃ n, H n \ s n, ?_, fun n => ?_⟩
  · refine (mass_iUnion_le w _).trans_lt ?_
    refine (tsum_le_tsum (fun n => (hs n).le)).trans_lt ?_
    rw [ENNReal.tsum_geometric]
    simp
  · exact (s n).finite_toSet.subset (fun x hx => by
      by_contra hxs
      exact hx.2 (mem_iUnion.mpr ⟨n, hx.1, hxs⟩))

end KiharaNg
