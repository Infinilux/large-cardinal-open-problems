import KiharaNgExcess
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! 贪心顺序填充：源权重 `s` 依次填入目标容量 `c` 的前缀，
纤维质量 ≤ 容量 + 纤维内单点权重上界。定理 B 两个充分性方向共用。
另含调和部分和的对数上下界。 -/
namespace KiharaNg
open Set Filter
open scoped ENNReal BigOperators

/-- 前缀和。 -/
def prefSum (a : ℕ → ℝ) (n : ℕ) : ℝ := ∑ i ∈ Finset.range n, a i

theorem prefSum_succ (a : ℕ → ℝ) (n : ℕ) : prefSum a (n + 1) = prefSum a n + a n := by
  simp [prefSum, Finset.sum_range_succ]

theorem prefSum_mono {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i) : Monotone (prefSum a) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [prefSum_succ]
  linarith [ha n]

/-- 贪心映射：`g k` 为使容量前缀首次超过源前缀 `prefSum s k` 的位置。 -/
noncomputable def greedy (s c : ℕ → ℝ) (hc : ∀ i, 0 ≤ c i)
    (hdiv : Tendsto (prefSum c) atTop atTop) (k : ℕ) : ℕ :=
  @Nat.find (fun l => prefSum s k < prefSum c (l + 1)) (Classical.decPred _) (by
    obtain ⟨m, hm⟩ := (hdiv.eventually_gt_atTop (prefSum s k)).exists
    exact ⟨m, lt_of_lt_of_le hm (by
      rw [prefSum_succ]; linarith [hc m])⟩)

theorem greedy_spec {s c : ℕ → ℝ} (hc : ∀ i, 0 ≤ c i)
    (hdiv : Tendsto (prefSum c) atTop atTop) (k : ℕ) :
    prefSum s k < prefSum c (greedy s c hc hdiv k + 1) := by
  unfold greedy
  exact Nat.find_spec (p := fun l => prefSum s k < prefSum c (l + 1)) _

theorem greedy_le {s c : ℕ → ℝ} (hs : ∀ i, 0 ≤ s i) (hc : ∀ i, 0 ≤ c i)
    (hdiv : Tendsto (prefSum c) atTop atTop) (k : ℕ) :
    prefSum c (greedy s c hc hdiv k) ≤ prefSum s k := by
  rcases Nat.eq_zero_or_pos (greedy s c hc hdiv k) with h | h
  · rw [h]
    simp only [prefSum, Finset.range_zero, Finset.sum_empty]
    exact Finset.sum_nonneg (fun i _ => hs i)
  · have hmin : ¬ prefSum s k < prefSum c (greedy s c hc hdiv k) := by
      have h' : greedy s c hc hdiv k - 1 + 1 = greedy s c hc hdiv k := by omega
      rw [← h']
      unfold greedy
      apply Nat.find_min (p := fun l => prefSum s k < prefSum c (l + 1))
      show Nat.find _ - 1 < Nat.find _
      have hpos : 0 < @Nat.find (fun l => prefSum s k < prefSum c (l + 1)) (Classical.decPred _) (by
          obtain ⟨m, hm⟩ := (hdiv.eventually_gt_atTop (prefSum s k)).exists
          exact ⟨m, lt_of_lt_of_le hm (by rw [prefSum_succ]; linarith [hc m])⟩) := h
      omega
    exact le_of_not_gt hmin

/-- 纤维质量界：纤维内单点源权重 ≤ K 时，纤维总质量 ≤ c l + K。 -/
theorem greedy_fiber_mass {s c : ℕ → ℝ} (hs : ∀ i, 0 ≤ s i) (hc : ∀ i, 0 ≤ c i)
    (hdiv : Tendsto (prefSum c) atTop atTop) {l : ℕ} {K : ℝ}
    (hK : ∀ k, greedy s c hc hdiv k = l → s k ≤ K) :
    Mass (fun k => ENNReal.ofReal (s k)) (greedy s c hc hdiv ⁻¹' {l})
      ≤ ENNReal.ofReal (c l + K) := by
  classical
  rw [Mass, tsum_eq_iSup_sum]
  apply iSup_le
  intro F
  by_cases hF : F = ∅
  · simp [hF]
  · -- F 非空，取最小/最大元
    set F' : Finset ℕ := F.image Subtype.val with hF'
    have hsum : ∑ x ∈ F, ENNReal.ofReal (s x.val) = ENNReal.ofReal (∑ i ∈ F', s i) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => hs i)]
      rw [Finset.sum_image (fun x _ y _ h => Subtype.ext h)]
    rw [hsum]
    apply ENNReal.ofReal_le_ofReal
    obtain ⟨a, haF, ha_min⟩ := F'.exists_min_image id (Finset.nonempty_iff_ne_empty.mpr (by
      simp [hF', hF]))
    obtain ⟨b, hbF, hb_max⟩ := F'.exists_max_image id (Finset.nonempty_iff_ne_empty.mpr (by
      simp [hF', hF]))
    have hmem : ∀ i ∈ F', greedy s c hc hdiv i = l := by
      intro i hi
      obtain ⟨x, hxF, rfl⟩ := Finset.mem_image.mp hi
      exact x.property
    have hsub : F' ⊆ Finset.Ico a (b + 1) := by
      intro i hi
      simp only [Finset.mem_Ico]
      exact ⟨ha_min i hi, Nat.lt_succ_of_le (hb_max i hi)⟩
    have hle1 : ∑ i ∈ F', s i ≤ ∑ i ∈ Finset.Ico a (b + 1), s i :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hs i)
    have hIco : ∑ i ∈ Finset.Ico a (b + 1), s i = prefSum s (b + 1) - prefSum s a := by
      have hab : a ≤ b + 1 := by
        have h := ha_min b hbF
        simp only [id] at h
        omega
      rw [prefSum, prefSum, ← Finset.sum_range_add_sum_Ico s hab]
      ring
    have hga : prefSum c l ≤ prefSum s a := by
      have h := greedy_le hs hc hdiv a
      rwa [hmem a haF] at h
    have hgb : prefSum s b < prefSum c (l + 1) := by
      have h := greedy_spec (s := s) hc hdiv b
      rwa [hmem b hbF] at h
    have hsb : s b ≤ K := hK b (hmem b hbF)
    calc ∑ i ∈ F', s i ≤ prefSum s (b + 1) - prefSum s a := hle1.trans_eq hIco
      _ = prefSum s b + s b - prefSum s a := by rw [prefSum_succ]
      _ ≤ c l + K := by
          have hcl : prefSum c (l + 1) = prefSum c l + c l := prefSum_succ c l
          linarith

/-- 纤维界推出经典 Katětov 归约（质量形式）。 -/
theorem katetov_of_fiber_le {s c : ℕ → ℝ≥0∞} {g : ℕ → ℕ} {K : ℝ≥0∞} (hK : K < ⊤)
    (hfib : ∀ l, Mass s (g ⁻¹' {l}) ≤ K * c l) :
    ∀ A : Set ℕ, Mass c A < ⊤ → Mass s (g ⁻¹' A) < ⊤ := by
  intro A hA
  rw [← mass_pushforward]
  refine (by
    rw [Mass, Mass]
    refine (tsum_le_tsum (fun l : A => hfib l)).trans_eq ?_
    rw [ENNReal.tsum_mul_left] : Mass (fun l => Mass s (g ⁻¹' {l})) A ≤ K * Mass c A).trans_lt ?_
  exact ENNReal.mul_lt_top hK hA

/-- 调和部分和下界：log(n+1) ≤ Σ_{i<n} 1/(i+1)。 -/
theorem log_le_pref_harm (n : ℕ) :
    Real.log (n + 1) ≤ prefSum (fun i => 1 / (i + 1 : ℝ)) n := by
  induction n with
  | zero => simp [prefSum]
  | succ n ih =>
    rw [prefSum_succ]
    have h1 : Real.log (n + 2) - Real.log (n + 1) ≤ 1 / (n + 1 : ℝ) := by
      have hpos : (0 : ℝ) < n + 1 := by positivity
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (n + 2) / (n + 1) by positivity)
      rw [Real.log_div (by positivity) (by positivity)] at h
      have hfrac : (n + 2 : ℝ) / (n + 1) - 1 = 1 / (n + 1) := by
        field_simp; ring
      rw [hfrac] at h
      push_cast
      linarith [h]
    push_cast
    push_cast at ih
    have hlog : Real.log ((n : ℝ) + 1 + 1) = Real.log (n + 2) := by ring_nf
    rw [hlog]
    linarith [ih, h1]

/-- 调和部分和上界：Σ_{i<n} 1/(i+1) ≤ 1 + log n（n≥1）。 -/
theorem prefSum_harm_le {n : ℕ} (hn : 1 ≤ n) :
    prefSum (fun i => 1 / (i + 1 : ℝ)) n ≤ 1 + Real.log n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hn0 : n = 0
    · simp [hn0, prefSum]
    · have ih' := ih (by omega)
      rw [prefSum_succ]
      have h1 : 1 / (n + 1 : ℝ) ≤ Real.log (n + 1) - Real.log n := by
        have hpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
        have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (n : ℝ) / (n + 1) by positivity)
        rw [Real.log_div (by positivity) (by positivity)] at h
        have hfrac : (n : ℝ) / (n + 1) - 1 = -(1 / (n + 1)) := by
          field_simp; ring
        rw [hfrac] at h
        push_cast
        linarith [h]
      push_cast
      push_cast at ih'
      linarith [ih', h1]

end KiharaNg
