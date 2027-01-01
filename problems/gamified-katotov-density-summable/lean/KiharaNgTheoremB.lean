import KiharaNgGreedy
import Mathlib.Analysis.Asymptotics.Defs

/-! 定理 B（原文 §5）：调和可和理想与任意单调权重可和理想的精确数值比较。
原文借 He–Li–Zhang 判据 (*)；这里直接证明：必要性用超出量引理，
充分性用贪心顺序填充。左端可和理想是 P-理想，故游戏化比较 = 经典比较。 -/
namespace KiharaNg
open Set Filter Asymptotics
open scoped Topology ENNReal BigOperators

/-- 调和权重 h(k)=1/(k+1)。 -/
noncomputable def harmW (k : ℕ) : ℝ := 1 / (k + 1)

theorem harmW_pos (k : ℕ) : 0 < harmW k := by unfold harmW; positivity

theorem harmW_nonneg (k : ℕ) : 0 ≤ harmW k := (harmW_pos k).le

theorem harmW_not_summable : ¬ Summable harmW := by
  intro h
  apply Real.not_summable_one_div_natCast
  rw [← summable_nat_add_iff 1]
  refine h.congr (fun k => ?_)
  unfold harmW
  push_cast
  ring_nf

/-- 实权重可和理想。 -/
noncomputable def sumIdeal (a : ℕ → ℝ) (ha : ∀ k, 0 ≤ a k) (hdiv : ¬ Summable a) :
    IdealOn ℕ :=
  summableIdeal (fun k => ENNReal.ofReal (a k)) (fun _ => ENNReal.ofReal_lt_top) (by
    by_contra hlt
    apply hdiv
    have h := ENNReal.summable_toReal (f := fun k => ENNReal.ofReal (a k))
      (by simpa using hlt)
    refine h.congr (fun k => ?_)
    rw [ENNReal.toReal_ofReal (ha k)])

/-- W(k)=Σ_{i≤k} w(i)。 -/
noncomputable def Wsum (w : ℕ → ℝ) (k : ℕ) : ℝ := prefSum w (k + 1)

/-- L(k)=1+log(1/w(k))。 -/
noncomputable def Lw (w : ℕ → ℝ) (k : ℕ) : ℝ := 1 + Real.log (1 / w k)

/-- O 界化为逐点界（g 有正下界、f≥0 时）。 -/
theorem forall_le_of_isBigO {f g : ℕ → ℝ} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hf : ∀ k, 0 ≤ f k) (hg : ∀ k, c₀ ≤ g k)
    (h : f =O[atTop] g) : ∃ K, 1 ≤ K ∧ ∀ k, f k ≤ K * g k := by
  obtain ⟨c, hc⟩ := isBigO_iff.mp h
  obtain ⟨N, hN⟩ := eventually_atTop.mp hc
  refine ⟨max (max c 1) ((∑ i ∈ Finset.range N, |f i|) / c₀), le_trans (le_max_right c 1)
    (le_max_left _ _), fun k => ?_⟩
  by_cases hk : N ≤ k
  · have h1 := hN k hk
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hf k),
      abs_of_nonneg (le_trans hc₀.le (hg k))] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (le_trans hc₀.le (hg k)))
    exact le_trans (le_max_left c 1) (le_max_left _ _)
  · have hkN : k < N := Nat.lt_of_not_ge hk
    have h1 : f k ≤ ∑ i ∈ Finset.range N, |f i| :=
      le_trans (le_abs_self _)
        (Finset.single_le_sum (f := fun i => |f i|) (fun i _ => abs_nonneg _) (Finset.mem_range.mpr hkN))
    refine h1.trans ?_
    calc ∑ i ∈ Finset.range N, |f i|
        = ((∑ i ∈ Finset.range N, |f i|) / c₀) * c₀ := by field_simp
      _ ≤ max (max c 1) ((∑ i ∈ Finset.range N, |f i|) / c₀) * g k := by
          apply mul_le_mul (le_max_right _ _) (hg k) hc₀.le
          exact le_trans (div_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg _) hc₀.le)
            (le_max_right _ _)

/-- 逐点界推出 O 界。 -/
theorem isBigO_of_forall_le {f g : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k) (hg : ∀ k, 0 ≤ g k)
    (h : ∃ K, ∀ k, f k ≤ K * g k) : f =O[atTop] g := by
  obtain ⟨K, hK⟩ := h
  refine Asymptotics.IsBigO.of_bound (max K 0) (Filter.Eventually.of_forall fun k => ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hf k), abs_of_nonneg (hg k)]
  exact (hK k).trans (mul_le_mul_of_nonneg_right (le_max_left K 0) (hg k))

/-- 超出量引理的实数形式：纤维质量 ≤ C·c + 可和超出 e。 -/
theorem fiber_bound_real {s c : ℕ → ℝ} (hs : ∀ k, 0 ≤ s k) (hc : ∀ l, 0 < c l)
    (hc0 : Tendsto c atTop (𝓝 0)) {g : ℕ → ℕ}
    (hkat : ∀ A : Set ℕ, Mass (fun k => ENNReal.ofReal (c k)) A < ⊤ →
      Mass (fun k => ENNReal.ofReal (s k)) (g ⁻¹' A) < ⊤) :
    ∃ (C : ℕ) (e : ℕ → ℝ), (∀ l, 0 ≤ e l) ∧ Summable e ∧
      ∀ l, (Mass (fun k => ENNReal.ofReal (s k)) (g ⁻¹' {l})).toReal ≤ C * c l + e l := by
  obtain ⟨C, hC⟩ := exists_excess (s := fun k => ENNReal.ofReal (s k))
    (c := fun k => ENNReal.ofReal (c k))
    (fun l => ENNReal.ofReal_pos.mpr (hc l)) (fun _ => ENNReal.ofReal_lt_top)
    (by
      have h := (ENNReal.continuous_ofReal.tendsto 0).comp hc0
      exact h) hkat
  refine ⟨C, fun l => (Mass (fun k => ENNReal.ofReal (s k)) (g ⁻¹' {l})
      - C * ENNReal.ofReal (c l)).toReal, fun _ => ENNReal.toReal_nonneg,
    ENNReal.summable_toReal hC.ne, fun l => ?_⟩
  have hμfin : Mass (fun k => ENNReal.ofReal (s k)) (g ⁻¹' {l}) < ⊤ :=
    hkat {l} (by rw [show ({l} : Set ℕ) = ↑({l} : Finset ℕ) by simp, mass_finset]; simp)
  have hle : Mass (fun k => ENNReal.ofReal (s k)) (g ⁻¹' {l})
      ≤ C * ENNReal.ofReal (c l)
        + (Mass (fun k => ENNReal.ofReal (s k)) (g ⁻¹' {l}) - C * ENNReal.ofReal (c l)) := by
    exact le_add_tsub
  refine (ENNReal.toReal_mono (ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top ENNReal.natCast_lt_top ENNReal.ofReal_lt_top,
     tsub_le_self.trans_lt hμfin⟩) hle).trans_eq ?_
  rw [ENNReal.toReal_add (ENNReal.mul_lt_top ENNReal.natCast_lt_top ENNReal.ofReal_lt_top).ne
    (tsub_le_self.trans_lt hμfin).ne, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (hc l).le]

/-- 源前缀质量不超过像集上纤维质量之和（实数形式）。 -/
theorem prefSum_le_fiber_sum {s : ℕ → ℝ} (hs : ∀ k, 0 ≤ s k) (g : ℕ → ℕ) (m : ℕ) :
    prefSum s m ≤ ∑ l ∈ Finset.image g (Finset.range m),
      (Mass (fun k => ENNReal.ofReal (s k)) (g ⁻¹' {l})).toReal := by
  have h1 : ENNReal.ofReal (prefSum s m)
      ≤ ∑ l ∈ Finset.image g (Finset.range m), Mass (fun k => ENNReal.ofReal (s k)) (g ⁻¹' {l}) := by
    have h2 : Mass (fun k => ENNReal.ofReal (s k)) ↑(Finset.range m)
        = ENNReal.ofReal (prefSum s m) := by
      rw [mass_finset, prefSum, ENNReal.ofReal_sum_of_nonneg (fun i _ => hs i)]
    rw [← h2]
    calc Mass (fun k => ENNReal.ofReal (s k)) ↑(Finset.range m)
        ≤ Mass (fun k => ENNReal.ofReal (s k))
            (g ⁻¹' ↑(Finset.image g (Finset.range m))) :=
          mass_mono _ (fun x hx => Finset.mem_image.mpr ⟨x, hx, rfl⟩)
      _ = ∑ l ∈ Finset.image g (Finset.range m),
            Mass (fun k => ENNReal.ofReal (s k)) (g ⁻¹' {l}) := by
          rw [← mass_pushforward]
          exact mass_finset _ _
  have hfin : ∀ l ∈ Finset.image g (Finset.range m),
      Mass (fun k => ENNReal.ofReal (s k)) (g ⁻¹' {l}) ≠ ⊤ := by
    intro l _
    by_contra htop
    rw [htop] at h1
    simp at h1
  have h3 := ENNReal.toReal_mono (ENNReal.sum_lt_top.mpr (fun l hl =>
    lt_top_iff_ne_top.mpr (hfin l hl))).ne h1
  rwa [ENNReal.toReal_ofReal (show 0 ≤ prefSum s m from
      Finset.sum_nonneg fun i _ => hs i),
    ENNReal.toReal_sum hfin] at h3

/-- 纤维质量下界：纤维中一点的权重。 -/
theorem fiber_mass_ge {s : ℕ → ℝ} (hs : ∀ k, 0 ≤ s k) {g : ℕ → ℕ} {i : ℕ}
    (hfin : Mass (fun k => ENNReal.ofReal (s k)) (g ⁻¹' {g i}) < ⊤) :
    s i ≤ (Mass (fun k => ENNReal.ofReal (s k)) (g ⁻¹' {g i})).toReal := by
  have h : ENNReal.ofReal (s i)
      ≤ Mass (fun k => ENNReal.ofReal (s k)) (g ⁻¹' {g i}) := by
    rw [Mass]
    exact ENNReal.le_tsum (f := fun x : g ⁻¹' {g i} => ENNReal.ofReal (s x.val)) ⟨i, rfl⟩
  have := ENNReal.toReal_mono hfin.ne h
  rwa [ENNReal.toReal_ofReal (hs i)] at this


section TheoremB
variable {w : ℕ → ℝ} (hwpos : ∀ k, 0 < w k) (hwanti : Antitone w)
  (hwle : ∀ k, w k ≤ 1) (hw0 : Tendsto w atTop (𝓝 0)) (hwdiv : ¬ Summable w)

theorem Lw_ge_one (k : ℕ) : 1 ≤ Lw w k := by
  unfold Lw
  have h : 0 ≤ Real.log (1 / w k) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ (hwpos k)]
    simpa using hwle k
  linarith

theorem Wsum_nonneg (k : ℕ) : 0 ≤ Wsum w k :=
  Finset.sum_nonneg fun i _ => (hwpos i).le

theorem Wsum_ge (k : ℕ) : w 0 ≤ Wsum w k := by
  unfold Wsum prefSum
  exact Finset.single_le_sum (fun i _ => (hwpos i).le)
    (Finset.mem_range.mpr (Nat.succ_pos k))

/-- 必要性一：Sum_h ≤K Sum_w ⇒ W = O(L)。 -/
theorem W_le_of_katetov_harm {g : ℕ → ℕ}
    (hkat : ∀ A : Set ℕ, Mass (fun k => ENNReal.ofReal (harmW k)) A < ⊤ →
      Mass (fun k => ENNReal.ofReal (w k)) (g ⁻¹' A) < ⊤) :
    ∃ K, ∀ k, Wsum w k ≤ K * Lw w k := by
  obtain ⟨C, e, he0, hesum, hfib⟩ := fiber_bound_real (fun k => (hwpos k).le)
    harmW_pos (by
      have h : Tendsto (fun k : ℕ => (1 : ℝ) / (k + 1)) atTop (𝓝 0) := by
        apply tendsto_one_div_add_atTop_nhds_zero_nat
      exact h) hkat
  set C' : ℝ := C + 1 with hC'
  have hC'1 : 1 ≤ C' := by positivity
  have hfib' : ∀ l, (Mass (fun k => ENNReal.ofReal (w k)) (g ⁻¹' {l})).toReal
      ≤ C' * harmW l + e l := by
    intro l
    refine (hfib l).trans ?_
    have : (C : ℝ) * harmW l ≤ C' * harmW l :=
      mul_le_mul_of_nonneg_right (by simp [hC']) (harmW_pos l).le
    linarith
  set E : ℝ := ∑' l, e l with hE
  have heE : ∀ l, e l ≤ E := fun l =>
    hesum.le_tsum l (fun j _ => he0 j)
  have hE0 : 0 ≤ E := tsum_nonneg he0
  refine ⟨2 * C' * (1 + |Real.log (4 * C')|) + 2 * E + 2 * C', fun k => ?_⟩
  set F : Finset ℕ := Finset.image g (Finset.range (k + 1)) with hF
  set F1 : Finset ℕ := F.filter (fun l => e l ≤ C' * harmW l) with hF1
  have hW : Wsum w k ≤ ∑ l ∈ F,
      (Mass (fun k => ENNReal.ofReal (w k)) (g ⁻¹' {l})).toReal :=
    prefSum_le_fiber_sum (fun i => (hwpos i).le) g (k + 1)
  have hsplit : ∑ l ∈ F, (Mass (fun k => ENNReal.ofReal (w k)) (g ⁻¹' {l})).toReal
      ≤ 2 * C' * (∑ l ∈ F1, harmW l) + 2 * E := by
    have h1 : ∑ l ∈ F, (Mass (fun k => ENNReal.ofReal (w k)) (g ⁻¹' {l})).toReal
        ≤ ∑ l ∈ F, (C' * harmW l + e l) :=
      Finset.sum_le_sum fun l _ => hfib' l
    have h2 : ∑ l ∈ F, (C' * harmW l + e l)
        = C' * (∑ l ∈ F1, harmW l) + (∑ l ∈ F \ F1, C' * harmW l) + ∑ l ∈ F, e l := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      have h3 : ∑ l ∈ F, harmW l = ∑ l ∈ F1, harmW l + ∑ l ∈ F \ F1, harmW l := by
        rw [← Finset.sum_sdiff (Finset.filter_subset _ _)]
        exact add_comm _ _
      rw [h3, mul_add, ← Finset.mul_sum]
      ring
    have h4 : ∑ l ∈ F \ F1, C' * harmW l ≤ E := by
      refine le_trans (Finset.sum_le_sum fun l hl => ?_) ?_
      · have hlF : l ∈ F := (Finset.mem_sdiff.mp hl).1
        have hnot : ¬ e l ≤ C' * harmW l := by
          intro hle
          exact (Finset.mem_sdiff.mp hl).2 (Finset.mem_filter.mpr ⟨hlF, hle⟩)
        exact le_of_not_ge hnot
      · exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.sdiff_subset) (fun i _ _ => he0 i))
          (hesum.sum_le_tsum F (fun j _ => he0 j))
    have h5 : ∑ l ∈ F, e l ≤ E := hesum.sum_le_tsum F (fun j _ => he0 j)
    have h6 : C' * (∑ l ∈ F1, harmW l) ≤ 2 * C' * (∑ l ∈ F1, harmW l) := by
      have hnn : 0 ≤ ∑ l ∈ F1, harmW l :=
        Finset.sum_nonneg fun l _ => (harmW_pos l).le
      nlinarith [hC'1, hnn]
    linarith [h1, h2.le, h4, h5, h6]
  -- F1 中 l 的范围
  set N : ℕ := Nat.ceil (2 * C' / w k) with hN
  have hF1sub : F1 ⊆ Finset.range N := by
    intro l hl
    have hlF : l ∈ F := (Finset.mem_filter.mp hl).1
    have hle : e l ≤ C' * harmW l := (Finset.mem_filter.mp hl).2
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hlF
    have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hμ : w k ≤ (Mass (fun k => ENNReal.ofReal (w k)) (g ⁻¹' {g i})).toReal :=
      le_trans (hwanti hi_le) (fiber_mass_ge (fun j => (hwpos j).le)
        (hkat {g i} (by
          rw [show ({g i} : Set ℕ) = ↑({g i} : Finset ℕ) by simp, mass_finset]
          simp)))
    have hbound : w k ≤ 2 * C' * harmW (g i) := by
      have h := hfib' (g i)
      simp only [harmW] at h hle ⊢
      linarith [h, hle, hμ]
    rw [Finset.mem_range]
    have hlt : (g i : ℝ) < 2 * C' / w k := by
      have hpos : (0 : ℝ) < g i + 1 := by positivity
      have h2 : w k * (g i + 1) ≤ 2 * C' := by
        have h3 : w k ≤ 2 * C' * (1 / (g i + 1 : ℝ)) := by
          simpa [harmW] using hbound
        rw [le_div_iff₀ hpos] at h3
        linarith [h3]
      rw [lt_div_iff₀ (hwpos k)]
      have : (g i : ℝ) * w k ≤ 2 * C' := by
        have h4 : (g i : ℝ) * w k ≤ (g i + 1) * w k := by
          apply mul_le_mul_of_nonneg_right _ (hwpos k).le
          push_cast; linarith
        linarith [h4, h2]
      linarith [this]
    exact Nat.lt_ceil.mpr (by exact_mod_cast hlt)
  have hN1 : 1 ≤ N := by
    rw [hN, Nat.one_le_ceil_iff]
    positivity
  have hharm : ∑ l ∈ F1, harmW l ≤ 1 + Real.log (4 * C' / w k) := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hF1sub
      (fun i _ _ => (harmW_pos i).le)) ?_
    have h1 : ∑ l ∈ Finset.range N, harmW l = prefSum (fun i => 1 / (i + 1 : ℝ)) N := rfl
    rw [h1]
    refine (prefSum_harm_le hN1).trans ?_
    have hNle : (N : ℝ) ≤ 4 * C' / w k := by
      have h2 : (N : ℝ) ≤ 2 * C' / w k + 1 := Nat.ceil_lt_add_one (by positivity) |>.le
      have h3 : (1 : ℝ) ≤ 2 * C' / w k := by
        rw [le_div_iff₀ (hwpos k)]
        have : w k ≤ 1 := hwle k
        nlinarith [hC'1, this, hwpos k]
      linarith
    have hlog : Real.log N ≤ Real.log (4 * C' / w k) :=
      Real.log_le_log (by exact_mod_cast hN1) hNle
    linarith
  have hlogsplit : Real.log (4 * C' / w k) = Real.log (4 * C') + (Lw w k - 1) := by
    rw [Real.log_div (by positivity) (hwpos k).ne']
    unfold Lw
    rw [Real.log_div one_ne_zero (hwpos k).ne']
    simp
    ring
  have hL1 := Lw_ge_one hwpos hwle k
  calc Wsum w k ≤ 2 * C' * (∑ l ∈ F1, harmW l) + 2 * E := hW.trans hsplit
    _ ≤ 2 * C' * (1 + (Real.log (4 * C') + (Lw w k - 1))) + 2 * E := by
        apply add_le_add_right
        apply mul_le_mul_of_nonneg_left _ (by linarith [hC'1])
        rw [← hlogsplit]
        exact hharm
    _ ≤ (2 * C' * (1 + |Real.log (4 * C')|) + 2 * E + 2 * C') * Lw w k := by
        have habs : Real.log (4 * C') ≤ |Real.log (4 * C')| := le_abs_self _
        have hE' : 2 * E ≤ 2 * E * Lw w k := by
          nth_rewrite 1 [← mul_one (2 * E)]
          exact mul_le_mul_of_nonneg_left hL1 (by linarith [hE0])
        have hC'' : 2 * C' * (1 + |Real.log (4 * C')|) * 1
            ≤ 2 * C' * (1 + |Real.log (4 * C')|) * Lw w k :=
          mul_le_mul_of_nonneg_left hL1 (by positivity)
        nlinarith [habs, hE', hC'', hL1, hC'1, hE0]


section TheoremB2
variable {w : ℕ → ℝ} (hwpos : ∀ k, 0 < w k) (hwanti : Antitone w)
  (hwle : ∀ k, w k ≤ 1) (hw0 : Tendsto w atTop (𝓝 0)) (hwdiv : ¬ Summable w)

/-- 必要性二：Sum_w ≤K Sum_h ⇒ L = O(W)。 -/
theorem L_le_of_katetov_w {g : ℕ → ℕ}
    (hkat : ∀ A : Set ℕ, Mass (fun k => ENNReal.ofReal (w k)) A < ⊤ →
      Mass (fun k => ENNReal.ofReal (harmW k)) (g ⁻¹' A) < ⊤) :
    ∃ K, ∀ k, Lw w k ≤ K * Wsum w k := by
  obtain ⟨C, e, he0, hesum, hfib⟩ := fiber_bound_real harmW_nonneg hwpos hw0 hkat
  set C' : ℝ := C + 1 with hC'
  have hC'1 : 1 ≤ C' := by positivity
  have hfib' : ∀ l, (Mass (fun k => ENNReal.ofReal (harmW k)) (g ⁻¹' {l})).toReal
      ≤ C' * w l + e l := by
    intro l
    refine (hfib l).trans ?_
    have : (C : ℝ) * w l ≤ C' * w l :=
      mul_le_mul_of_nonneg_right (by simp [hC']) (hwpos l).le
    linarith
  set E : ℝ := ∑' l, e l with hE
  have hE0 : 0 ≤ E := tsum_nonneg he0
  -- 常数吸收：Wsum ≥ w 0 > 0
  refine ⟨(2 * C' + (2 * E + 2 + |Real.log (8 * C')|) / w 0), fun k => ?_⟩
  by_cases hsmall : 1 / (4 * C' * w k) < 2
  · -- w k 不太小，L 有界
    have hwk : 1 / (8 * C') < w k := by
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 4 * C' * w k)] at hsmall
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 8 * C')]
      nlinarith [hsmall, hwpos k, hC'1]
    have hL : Lw w k ≤ 1 + |Real.log (8 * C')| := by
      unfold Lw
      have h1 : Real.log (1 / w k) ≤ Real.log (8 * C') := by
        apply Real.log_le_log (by positivity)
        rw [div_le_iff₀ (hwpos k)]
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 8 * C')] at hwk
        nlinarith [hwk]
      linarith [h1, le_abs_self (Real.log (8 * C'))]
    have hW := Wsum_ge hwpos k
    have hcoef : (0:ℝ) ≤ 2 * E + 2 + |Real.log (8 * C')| := by positivity
    calc Lw w k ≤ 1 + |Real.log (8 * C')| := hL
      _ ≤ (2 * E + 2 + |Real.log (8 * C')|) / w 0 * Wsum w k := by
          rw [div_mul_eq_mul_div, le_div_iff₀ (hwpos 0)]
          nlinarith [hW, hcoef, hwpos 0, abs_nonneg (Real.log (8 * C')), hE0]
      _ ≤ (2 * C' + (2 * E + 2 + |Real.log (8 * C')|) / w 0) * Wsum w k := by
          apply mul_le_mul_of_nonneg_right _ (Wsum_nonneg hwpos k)
          have : 0 ≤ 2 * C' := by linarith
          linarith
  · -- 取 m = ⌊1/(4C' w k)⌋
    set x : ℝ := 1 / (4 * C' * w k) with hx
    have hx2 : 2 ≤ x := le_of_not_gt hsmall
    set m : ℕ := Nat.floor x with hm
    have hm_le : (m : ℝ) ≤ x := Nat.floor_le (by positivity)
    have hm_gt : x - 1 < m := by
      have h := Nat.lt_floor_add_one x
      rw [hm] at h
      push_cast at h
      linarith
    have hm_half : x / 2 ≤ m := by linarith [hm_gt, hx2]
    have hm1 : 1 / (m + 1 : ℝ) > 2 * C' * w k := by
      have h1 : (m : ℝ) + 1 ≤ x + 1 := by linarith [hm_le]
      have h2 : x + 1 ≤ 2 * x := by linarith [hx2]
      have h3 : (m : ℝ) + 1 ≤ 1 / (2 * C' * w k) := by
        have hx_eq : 2 * x = 1 / (2 * C' * w k) := by
          rw [hx]; field_simp; ring
        linarith [h1, h2, hx_eq.le]
      rw [gt_iff_lt, lt_div_iff₀ (by positivity : (0:ℝ) < m + 1)]
      have h4 : (2 * C' * w k) * (m + 1) ≤ 1 := by
        have h5 := mul_le_mul_of_nonneg_left h3 (by positivity : (0:ℝ) ≤ 2 * C' * w k)
        rwa [mul_one_div_cancel (by positivity : (2 * C' * w k) ≠ 0)] at h5
      linarith [h4]
    set F : Finset ℕ := Finset.image g (Finset.range (m + 1)) with hF
    set F1 : Finset ℕ := F.filter (fun l => e l ≤ C' * w l) with hF1
    have hharm : prefSum harmW (m + 1) ≤ ∑ l ∈ F,
        (Mass (fun k => ENNReal.ofReal (harmW k)) (g ⁻¹' {l})).toReal :=
      prefSum_le_fiber_sum harmW_nonneg g (m + 1)
    have hsplit : ∑ l ∈ F, (Mass (fun k => ENNReal.ofReal (harmW k)) (g ⁻¹' {l})).toReal
        ≤ 2 * C' * Wsum w k + 2 * E := by
      have h1 : ∑ l ∈ F, (Mass (fun k => ENNReal.ofReal (harmW k)) (g ⁻¹' {l})).toReal
          ≤ ∑ l ∈ F, (C' * w l + e l) :=
        Finset.sum_le_sum fun l _ => hfib' l
      have h2 : ∑ l ∈ F, (C' * w l + e l)
          = C' * (∑ l ∈ F1, w l) + (∑ l ∈ F \ F1, C' * w l) + ∑ l ∈ F, e l := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        have h3 : ∑ l ∈ F, w l = ∑ l ∈ F1, w l + ∑ l ∈ F \ F1, w l := by
          rw [← Finset.sum_sdiff (Finset.filter_subset _ _)]
          exact add_comm _ _
        rw [h3, mul_add, ← Finset.mul_sum]
        ring
      have h4 : ∑ l ∈ F \ F1, C' * w l ≤ E := by
        refine le_trans (Finset.sum_le_sum fun l hl => ?_) ?_
        · have hlF : l ∈ F := (Finset.mem_sdiff.mp hl).1
          have hnot : ¬ e l ≤ C' * w l := by
            intro hle
            exact (Finset.mem_sdiff.mp hl).2 (Finset.mem_filter.mpr ⟨hlF, hle⟩)
          exact le_of_not_ge hnot
        · exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg
            Finset.sdiff_subset (fun i _ _ => he0 i))
            (hesum.sum_le_tsum F (fun j _ => he0 j))
      have h5 : ∑ l ∈ F, e l ≤ E := hesum.sum_le_tsum F (fun j _ => he0 j)
      have h6 : ∑ l ∈ F1, w l ≤ Wsum w k := by
        have hsub : F1 ⊆ Finset.range (k + 1) := by
          intro l hl
          have hlF : l ∈ F := (Finset.mem_filter.mp hl).1
          have hle : e l ≤ C' * w l := (Finset.mem_filter.mp hl).2
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hlF
          have hi_le : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          by_contra hnot
          have hgt : k < g i := by
            have : ¬ g i < k + 1 := fun h => hnot (Finset.mem_range.mpr h)
            omega
          have hμ : harmW i ≤ (Mass (fun k => ENNReal.ofReal (harmW k))
              (g ⁻¹' {g i})).toReal := fiber_mass_ge harmW_nonneg
              (hkat {g i} (by
                rw [show ({g i} : Set ℕ) = ↑({g i} : Finset ℕ) by simp, mass_finset]
                simp))
          have hharmi : 1 / (m + 1 : ℝ) ≤ harmW i := by
            unfold harmW
            apply one_div_le_one_div_of_le (by positivity)
            push_cast
            have : (i : ℝ) ≤ m := by exact_mod_cast hi_le
            linarith
          have hwgi : w (g i) ≤ w k := hwanti hgt.le
          have hbound : (Mass (fun k => ENNReal.ofReal (harmW k))
              (g ⁻¹' {g i})).toReal ≤ 2 * C' * w k := by
            have h := hfib' (g i)
            nlinarith [h, hle, hwgi, hC'1, hwpos (g i), hwpos k]
          linarith [hm1, hharmi, hμ, hbound]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => (hwpos i).le)
      have h7 : C' * (∑ l ∈ F1, w l) ≤ 2 * C' * Wsum w k := by
        have hnn : 0 ≤ Wsum w k := Wsum_nonneg hwpos k
        nlinarith [h6, hC'1, hnn, Finset.sum_nonneg (s := F1) (f := w)
          (fun i _ => (hwpos i).le)]
      linarith [h1, h2.le, h4, h5, h7]
    have hlogm : Real.log (m + 2) ≤ prefSum harmW (m + 1) := by
      have h := log_le_pref_harm (m + 1)
      have heq : prefSum (fun i => 1 / (i + 1 : ℝ)) (m + 1) = prefSum harmW (m + 1) := rfl
      rw [heq] at h
      push_cast at h ⊢
      linarith [h]
    have hlogL : Lw w k - 1 - |Real.log (8 * C')| ≤ Real.log (m + 2) := by
      have h1 : (m : ℝ) + 2 ≥ x / 2 := by linarith [hm_half]
      have h2 : Real.log (x / 2) ≤ Real.log (m + 2) :=
        Real.log_le_log (by positivity) h1
      have h3 : x / 2 = (1 / w k) / (8 * C') := by
        rw [hx]; field_simp; ring
      rw [h3, Real.log_div (by positivity) (by positivity)] at h2
      unfold Lw
      have habs : -|Real.log (8 * C')| ≤ -Real.log (8 * C') := by
        linarith [le_abs_self (Real.log (8 * C'))]
      linarith [h2, habs]
    have hW := Wsum_ge hwpos k
    have hcoef : (0:ℝ) ≤ 2 * E + 2 + |Real.log (8 * C')| := by positivity
    calc Lw w k ≤ 2 * C' * Wsum w k + 2 * E + 1 + |Real.log (8 * C')| := by
          linarith [hlogL, hlogm, hharm, hsplit]
      _ ≤ (2 * C' + (2 * E + 2 + |Real.log (8 * C')|) / w 0) * Wsum w k := by
          rw [add_mul]
          have h8 : 2 * E + 1 + |Real.log (8 * C')|
              ≤ (2 * E + 2 + |Real.log (8 * C')|) / w 0 * Wsum w k := by
            rw [div_mul_eq_mul_div, le_div_iff₀ (hwpos 0)]
            nlinarith [hW, hcoef, hwpos 0, abs_nonneg (Real.log (8 * C')), hE0]
          linarith [h8]

/-- 前缀趋于无穷（非负不可和）。 -/
theorem prefSum_tendsto_atTop {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) (hdiv : ¬ Summable a) :
    Tendsto (prefSum a) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  by_contra h
  push_neg at h
  apply hdiv
  refine summable_of_sum_range_le ha (fun n => ?_)
  have h' := h n
  unfold prefSum at h'
  exact h'.le

/-- 充分性一：W ≤ K·L ⇒ Sum_h ≤K Sum_w。 -/
theorem katetov_harm_of_W_le {K : ℝ} (hK : 1 ≤ K)
    (hW : ∀ k, Wsum w k ≤ K * Lw w k) :
    Katetov (sumIdeal harmW harmW_nonneg harmW_not_summable)
      (sumIdeal w (fun k => (hwpos k).le) hwdiv) := by
  set A : ℝ := K + 1 with hA
  have hA1 : 1 ≤ A := by linarith
  set cap : ℕ → ℝ := fun l => A / (l + 1) with hcap
  have hcap_pref : ∀ n, prefSum cap n = A * prefSum harmW n := by
    intro n
    unfold prefSum cap harmW
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [div_eq_mul_one_div]
  have hdivcap : Tendsto (prefSum cap) atTop atTop := by
    have h1 : Tendsto (prefSum harmW) atTop atTop :=
      prefSum_tendsto_atTop harmW_nonneg harmW_not_summable
    have h2 : Tendsto (fun n => A * prefSum harmW n) atTop atTop :=
      Tendsto.atTop_mul_const (by linarith : 0 < A) h1
    exact h2.congr (fun n => (hcap_pref n).symm)
  have hcapnn : ∀ i, 0 ≤ cap i := fun i => by
    unfold cap; positivity
  set g : ℕ → ℕ := greedy w cap hcapnn hdivcap with hg
  refine ⟨g, fun Aset hAset => ?_⟩
  refine katetov_of_fiber_le (K := ENNReal.ofReal (A + Real.exp 1))
    ENNReal.ofReal_lt_top (fun l => ?_) Aset hAset
  refine (greedy_fiber_mass (fun k => (hwpos k).le) hcapnn hdivcap
    (K := Real.exp 1 / (l + 1)) (fun k hk => ?_)).trans ?_
  · -- w k ≤ exp 1 / (l+1)
    have hle1 : prefSum cap l ≤ prefSum w k := by
      have h := greedy_le (fun i => (hwpos i).le) hcapnn hdivcap k
      rwa [hk] at h
    have hle2 : A * Real.log (l + 1) ≤ K * Lw w k := by
      refine le_trans ?_ (le_trans hle1 ?_)
      · rw [hcap_pref]
        have h := log_le_pref_harm l
        have heq : prefSum (fun i => 1 / (i + 1 : ℝ)) l = prefSum harmW l := rfl
        rw [heq] at h
        push_cast at h
        exact mul_le_mul_of_nonneg_left h (by linarith)
      · refine le_trans ?_ (hW k)
        unfold Wsum
        have hmono := prefSum_mono (fun i => (hwpos i).le) (Nat.le_succ k)
        linarith [hmono]
    have hlog : Real.log (w k * (l + 1)) ≤ 1 := by
      have hL : Lw w k = 1 - Real.log (w k) := by
        unfold Lw
        rw [Real.log_div one_ne_zero (hwpos k).ne']
        simp
      rw [Real.log_mul (hwpos k).ne' (by positivity)]
      have hlogwk : Real.log (w k) ≤ 0 := Real.log_nonpos (hwpos k).le (hwle k)
      have hlogl : 0 ≤ Real.log (l + 1 : ℝ) := by
        apply Real.log_nonneg
        push_cast; linarith [Nat.zero_le l]
      rw [hL] at hle2
      nlinarith [hle2, hlogwk, hlogl, hK, hA1]
    have hle3 : w k * (l + 1) ≤ Real.exp 1 :=
      (Real.log_le_iff_le_exp (by positivity)).mp hlog
    rw [le_div_iff₀ (by positivity : (0:ℝ) < l + 1)]
    linarith [hle3]
  · rw [show cap l + Real.exp 1 / (l + 1) = (A + Real.exp 1) / (l + 1) by
      rw [hcap]; ring]
    rw [ENNReal.ofReal_div_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    apply mul_le_mul_left'
    simp [harmW, ENNReal.ofReal_div_of_pos]

/-- 充分性二：L ≤ K·W ⇒ Sum_w ≤K Sum_h。 -/
theorem katetov_w_of_L_le {K : ℝ} (hK : 1 ≤ K)
    (hL : ∀ k, Lw w k ≤ K * Wsum w k) :
    Katetov (sumIdeal w (fun k => (hwpos k).le) hwdiv)
      (sumIdeal harmW harmW_nonneg harmW_not_summable) := by
  set A : ℝ := K + 1 with hA
  have hA1 : 1 ≤ A := by linarith
  set cap : ℕ → ℝ := fun l => A * w l with hcap
  have hcap_pref : ∀ n, prefSum cap n = A * prefSum w n := by
    intro n
    unfold prefSum cap
    rw [Finset.mul_sum]
  have hdivcap : Tendsto (prefSum cap) atTop atTop := by
    have h1 : Tendsto (prefSum w) atTop atTop :=
      prefSum_tendsto_atTop (fun k => (hwpos k).le) hwdiv
    have h2 : Tendsto (fun n => A * prefSum w n) atTop atTop :=
      Tendsto.atTop_mul_const (by linarith : 0 < A) h1
    exact h2.congr (fun n => (hcap_pref n).symm)
  have hcapnn : ∀ i, 0 ≤ cap i := fun i => by
    unfold cap
    exact mul_nonneg (by linarith) (hwpos i).le
  set g : ℕ → ℕ := greedy harmW cap hcapnn hdivcap with hg
  set δ : ℝ := Real.exp (-(K / A + K)) with hδ
  have hδpos : 0 < δ := Real.exp_pos _
  refine ⟨g, fun Aset hAset => ?_⟩
  refine katetov_of_fiber_le (K := ENNReal.ofReal (A + 1 / δ))
    ENNReal.ofReal_lt_top (fun l => ?_) Aset hAset
  refine (greedy_fiber_mass harmW_nonneg hcapnn hdivcap
    (K := w l / δ) (fun k hk => ?_)).trans ?_
  · -- harmW k ≤ w l / δ
    have hle1 : prefSum cap l ≤ prefSum harmW k := by
      have h := greedy_le harmW_nonneg hcapnn hdivcap k
      rwa [hk] at h
    have hle2 : A * prefSum w l ≤ 1 + Real.log (k + 1) := by
      refine le_trans ?_ (le_trans hle1 ?_)
      · rw [hcap_pref]
      · by_cases hk0 : k = 0
        · simp [hk0, prefSum]
          positivity
        · have h := prefSum_harm_le (n := k) (Nat.pos_of_ne_zero hk0)
          have heq : prefSum (fun i => 1 / (i + 1 : ℝ)) k = prefSum harmW k := rfl
          rw [heq] at h
          have hlog : Real.log k ≤ Real.log (k + 1) :=
            Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hk0) (by push_cast; linarith)
          linarith [h, hlog]
    have hWsum : Wsum w l ≤ prefSum w l + 1 := by
      unfold Wsum
      rw [prefSum_succ]
      have := hwle l
      linarith
    have hlog : -(K / A + K) ≤ Real.log ((k + 1) * w l) := by
      have hLl : Lw w l = 1 - Real.log (w l) := by
        unfold Lw
        rw [Real.log_div one_ne_zero (hwpos l).ne']
        simp
      rw [Real.log_mul (by positivity) (hwpos l).ne']
      have hlogk : 0 ≤ Real.log (k + 1 : ℝ) := by
        apply Real.log_nonneg
        push_cast; linarith [Nat.zero_le k]
      have h3 : K * Wsum w l ≤ K * (prefSum w l + 1) :=
        mul_le_mul_of_nonneg_left hWsum (by linarith)
      have h4 := hL l
      rw [hLl] at h4
      have hApos : (0:ℝ) < A := by linarith
      have h5 : prefSum w l ≤ (1 + Real.log (k + 1)) / A := by
        rw [le_div_iff₀ hApos]
        linarith [hle2]
      nlinarith [h4, h3, h5, hlogk, hK, hA1,
        div_pos (show (0:ℝ) < K by linarith) hApos,
        mul_pos (show (0:ℝ) < K by linarith) hlogk]
    have hle3 : δ ≤ (k + 1) * w l := by
      rw [hδ, ← Real.exp_log (by positivity : (0:ℝ) < (k + 1) * w l)]
      exact Real.exp_le_exp.mpr hlog
    unfold harmW
    rw [div_le_div_iff (by positivity : (0:ℝ) < k + 1) hδpos]
    have h6 : w l * (k + 1) ≥ δ := by linarith [hle3]
    nlinarith [h6, hwpos l, hδpos]
  · rw [show cap l + w l / δ = (A + 1 / δ) * w l by rw [hcap]; field_simp; ring]
    rw [ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ A + 1 / δ)]

/-- 定理 B 一：Sum_h ≤° Sum_w ⟺ W = O(L)。 -/
theorem theoremB_harm_le :
    GameReduce (sumIdeal harmW harmW_nonneg harmW_not_summable)
        (sumIdeal w (fun k => (hwpos k).le) hwdiv)
      ↔ Wsum w =O[atTop] Lw w := by
  have hP : IsPIdeal (sumIdeal harmW harmW_nonneg harmW_not_summable) :=
    summable_pIdeal _ _ _
  rw [pIdeal_collapse hP]
  constructor
  · rintro ⟨g, hg⟩
    refine isBigO_of_forall_le (Wsum_nonneg hwpos)
      (fun k => le_trans zero_le_one (Lw_ge_one hwpos hwle k)) ?_
    exact W_le_of_katetov_harm hwpos hwanti hwle hw0 hwdiv (fun A hA => hg A hA)
  · intro hO
    obtain ⟨K, hK1, hK⟩ := forall_le_of_isBigO one_pos (Wsum_nonneg hwpos)
      (Lw_ge_one hwpos hwle) hO
    exact katetov_harm_of_W_le hwpos hwanti hwle hw0 hwdiv hK1 hK

/-- 定理 B 二：Sum_w ≤° Sum_h ⟺ L = O(W)。 -/
theorem theoremB_w_le :
    GameReduce (sumIdeal w (fun k => (hwpos k).le) hwdiv)
        (sumIdeal harmW harmW_nonneg harmW_not_summable)
      ↔ Lw w =O[atTop] Wsum w := by
  have hP : IsPIdeal (sumIdeal w (fun k => (hwpos k).le) hwdiv) :=
    summable_pIdeal _ _ _
  rw [pIdeal_collapse hP]
  constructor
  · rintro ⟨g, hg⟩
    refine isBigO_of_forall_le (fun k => le_trans zero_le_one (Lw_ge_one hwpos hwle k))
      (Wsum_nonneg hwpos) ?_
    exact L_le_of_katetov_w hwpos hwanti hwle hw0 hwdiv (fun A hA => hg A hA)
  · intro hO
    obtain ⟨K, hK1, hK⟩ := forall_le_of_isBigO (hwpos 0)
      (fun k => le_trans zero_le_one (Lw_ge_one hwpos hwle k))
      (fun k => Wsum_ge hwpos k) hO
    exact katetov_w_of_L_le hwpos hwanti hwle hw0 hwdiv hK1 hK

end TheoremB2
end KiharaNg
