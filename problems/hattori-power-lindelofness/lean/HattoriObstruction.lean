import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Data.Set.Countable
import Mathlib.Tactic.Linarith

/-!
# Hattori 幂的 Cantor 障碍（原文 §1）

原文：`problems/hattori-power-lindelofness/paper/MonotoneCantorCoverInvariant.md` §1。

形式化范围：设 `A ⊆ ℝ`，`H(A)` 为 Hattori 空间（`A` 中点取通常区间邻域，
`B = ℝ \ A` 中点取右半开区间邻域）。若紧不可数集 `C ⊆ ℝ` 上有一族严格递增
连续映射 `g i : C → ℝ` 构成 B-cover（每点 `t` 有某 `g i t ∈ B`），且 `C` 有
严格递减连续自映射 `τ`，则迹 `t ↦ (g i t, g i (τ t))_i` 在乘积 `H(A)^(ι⊕ι)`
中的像是不可数闭离散集，故该乘积不是 Lindelöf 空间。指标集 `ι` 任意，
同时覆盖原文有限情形 `ι = Fin k`（`2k` 个坐标）与可数情形 `ι = ℕ`。

未做：`τ` 的存在性（原文引 Cantor 集与标准 Cantor 集序同胚这一标准事实，
此处 `τ` 与 `C` 的紧性、不可数性作为假设进入）；更大有限幂由投影失败；
§2–§5（逆方向、阈值实现）。
-/

namespace Ht

/-- Hattori 空间 `H(A)` 的底层类型：实数集，拓扑见下。 -/
def HtSpace (A : Set ℝ) := ℝ

/-- 恒等映射 `H(A) → ℝ`。 -/
def ht_coe {A : Set ℝ} : HtSpace A → ℝ := fun x => x

/-- Hattori 拓扑：`x ∈ A` 处邻域含通常开区间，`x ∈ B = ℝ \ A` 处邻域含右半开区间。 -/
instance (A : Set ℝ) : TopologicalSpace (HtSpace A) where
  IsOpen s := ∀ x ∈ s, ∃ ε : ℝ, ε > 0 ∧
    (x ∈ A → Set.Ioo (ht_coe x - ε) (ht_coe x + ε) ⊆ s) ∧
    (x ∉ A → Set.Ico (ht_coe x) (ht_coe x + ε) ⊆ s)
  isOpen_univ x _ := ⟨1, one_pos, fun _ => Set.subset_univ _, fun _ => Set.subset_univ _⟩
  isOpen_inter s t hs ht x hx := by
    obtain ⟨ε, hε, hεA, hεB⟩ := hs x hx.1
    obtain ⟨δ, hδ, hδA, hδB⟩ := ht x hx.2
    refine ⟨min ε δ, lt_min hε hδ, fun hxA => ?_, fun hxA => ?_⟩
    · exact Set.subset_inter
        ((Set.Ioo_subset_Ioo (by linarith [min_le_left ε δ])
          (by linarith [min_le_left ε δ])).trans (hεA hxA))
        ((Set.Ioo_subset_Ioo (by linarith [min_le_right ε δ])
          (by linarith [min_le_right ε δ])).trans (hδA hxA))
    · exact Set.subset_inter
        ((Set.Ico_subset_Ico le_rfl (by linarith [min_le_left ε δ])).trans (hεB hxA))
        ((Set.Ico_subset_Ico le_rfl (by linarith [min_le_right ε δ])).trans (hδB hxA))
  isOpen_sUnion S hS x hx := by
    obtain ⟨s, hsS, hxs⟩ := hx
    obtain ⟨ε, hε, hεA, hεB⟩ := hS s hsS x hxs
    exact ⟨ε, hε, fun hxA => (hεA hxA).trans (Set.subset_sUnion_of_mem hsS),
      fun hxA => (hεB hxA).trans (Set.subset_sUnion_of_mem hsS)⟩

/-- `B` 中点的右半开区间是 Hattori 开集。 -/
theorem ht_isOpen_Ico {A : Set ℝ} {x ε : ℝ} (hx : x ∉ A) (hε : 0 < ε) :
    @IsOpen (HtSpace A) _ (@Set.Ico ℝ _ x (x + ε)) := by
  intro y hy
  by_cases hyA : ht_coe y ∈ A
  · -- 此时 `y ≠ x`，故 `x < y`，小区间仍落在半开区间内
    have hxy : x < ht_coe y :=
      lt_of_le_of_ne hy.1 (fun h => hx (h.symm.subst hyA))
    refine ⟨min (ht_coe y - x) (x + ε - ht_coe y),
      lt_min (sub_pos.mpr hxy) (sub_pos.mpr hy.2),
      fun _ z hz => ⟨by linarith [hz.1, min_le_left (ht_coe y - x) (x + ε - ht_coe y)],
        by linarith [hz.2, min_le_right (ht_coe y - x) (x + ε - ht_coe y)]⟩,
      fun h => absurd hyA h⟩
  · exact ⟨x + ε - ht_coe y, sub_pos.mpr hy.2, fun h => absurd h hyA,
      fun _ => Set.Ico_subset_Ico hy.1 (by linarith)⟩

/-- 通常开集也是 Hattori 开集：Hattori 拓扑细于通常拓扑。 -/
theorem ht_isOpen_of_isOpen {A : Set ℝ} {s : Set ℝ} (hs : IsOpen s) :
    @IsOpen (HtSpace A) _ s := by
  intro x hx
  obtain ⟨ε, hε, hεs⟩ := Metric.isOpen_iff.mp hs (ht_coe x) hx
  rw [Real.ball_eq_Ioo] at hεs
  exact ⟨ε, hε, fun _ => hεs, fun _ z hz => hεs ⟨by linarith [hz.1], hz.2⟩⟩

/-- 恒等映射 `H(A) → ℝ` 连续。 -/
theorem ht_continuous_coe {A : Set ℝ} : Continuous (ht_coe (A := A)) := by
  rw [continuous_def]
  exact fun s hs => ht_isOpen_of_isOpen hs

/-- 原文的迹：正向坐标 `g i t` 与反向坐标 `g i (τ t)`。 -/
def ht_trace {C : Set ℝ} {ι : Type*} (A : Set ℝ) (g : ι → C → ℝ) (τ : C → C) :
    C → (ι ⊕ ι → HtSpace A) :=
  fun t c => Sum.elim (fun i => g i t) (fun i => g i (τ t)) c

/-- 迹的每点被 Hattori 开集孤立：正向 `B` 坐标排除 `t' < t`，
反向 `B` 坐标排除 `t' > t`。 -/
theorem ht_trace_isolated {A C : Set ℝ} {ι : Type*} {g : ι → C → ℝ} {τ : C → C}
    (hg_mono : ∀ i, StrictMono (g i)) (hτ_anti : StrictAnti τ)
    (hcover : ∀ t, ∃ i, g i t ∉ A) (t : C) :
    ∃ U : Set (ι ⊕ ι → HtSpace A), IsOpen U ∧ ht_trace A g τ t ∈ U ∧
      ∀ t', ht_trace A g τ t' ∈ U → t' = t := by
  obtain ⟨i, hi⟩ := hcover t
  obtain ⟨j, hj⟩ := hcover (τ t)
  refine ⟨(fun y => y (Sum.inl i)) ⁻¹' @Set.Ico ℝ _ (g i t) (g i t + 1) ∩
      (fun y => y (Sum.inr j)) ⁻¹' @Set.Ico ℝ _ (g j (τ t)) (g j (τ t) + 1),
    ((ht_isOpen_Ico hi one_pos).preimage (continuous_apply _)).inter
      ((ht_isOpen_Ico hj one_pos).preimage (continuous_apply _)),
    ⟨⟨le_rfl, by show g i t < g i t + 1; linarith⟩,
      ⟨le_rfl, by show g j (τ t) < g j (τ t) + 1; linarith⟩⟩, fun t' ht' => ?_⟩
  obtain ⟨⟨h₁, -⟩, ⟨h₂, -⟩⟩ := ht'
  -- `g i t ≤ g i t'` 迫使 `t ≤ t'`
  have hle : t ≤ t' := by
    by_contra h
    exact absurd (hg_mono i (not_le.mp h)) (not_lt.mpr h₁)
  -- `g j (τ t) ≤ g j (τ t')` 迫使 `τ t ≤ τ t'`，再由 `τ` 严格递减得 `t' ≤ t`
  have hge : t' ≤ t := by
    by_contra h
    exact absurd (hg_mono j (hτ_anti (not_le.mp h))) (not_lt.mpr h₂)
  exact le_antisymm hge hle

/-- 乘积上的恒等映射：Hattori 乘积到通常乘积。 -/
def ht_id_prod {A : Set ℝ} {ι : Type*} :
    (ι ⊕ ι → HtSpace A) → (ι ⊕ ι → ℝ) :=
  fun y c => y c

/-- 迹的像在 Hattori 乘积中闭：通常乘积中紧故闭，Hattori 拓扑更细。 -/
theorem ht_trace_isClosed {A C : Set ℝ} {ι : Type*} {g : ι → C → ℝ} {τ : C → C}
    (hC : IsCompact C) (hg : ∀ i, Continuous (g i)) (hτ : Continuous τ) :
    IsClosed (Set.range (ht_trace A g τ)) := by
  -- 通常乘积中的同一条迹
  set F : C → (ι ⊕ ι → ℝ) :=
    fun t c => Sum.elim (fun i => g i t) (fun i => g i (τ t)) c with hF
  have hFcont : Continuous F := by
    apply continuous_pi
    intro c
    cases c with
    | inl i => exact hg i
    | inr i => exact (hg i).comp hτ
  have hclosed : IsClosed (Set.range F) := by
    rw [← Set.image_univ]
    exact ((@isCompact_univ C _ (isCompact_iff_compactSpace.mp hC)).image hFcont).isClosed
  -- 恒等映射 Hattori 乘积 → 通常乘积连续，闭集原像闭
  have hid : Continuous (ht_id_prod (A := A) (ι := ι)) :=
    continuous_pi fun c => ht_continuous_coe.comp (continuous_apply c)
  have hpre : IsClosed (ht_id_prod (A := A) (ι := ι) ⁻¹' Set.range F) :=
    hclosed.preimage hid
  convert hpre using 1
  ext y
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t, rfl⟩
  · rintro ⟨t, ht⟩
    exact ⟨t, funext fun c => congrFun ht c⟩

/-- 主定理（原文 §1）：B-cover 存在则 `H(A)^(ι⊕ι)` 不是 Lindelöf 空间。
迹的像是不可数闭离散集，孤立开覆盖无可数子覆盖。 -/
theorem ht_not_isLindelof {A C : Set ℝ} {ι : Type*} {g : ι → C → ℝ} {τ : C → C}
    (hC : IsCompact C) (hCunc : ¬ Countable C)
    (hg : ∀ i, Continuous (g i)) (hg_mono : ∀ i, StrictMono (g i))
    (hτ : Continuous τ) (hτ_anti : StrictAnti τ)
    (hcover : ∀ t, ∃ i, g i t ∉ A) :
    ¬ IsLindelof (Set.univ : Set (ι ⊕ ι → HtSpace A)) := by
  intro hL
  have hrange : IsLindelof (Set.range (ht_trace A g τ)) :=
    hL.of_isClosed_subset (ht_trace_isClosed hC hg hτ) (Set.subset_univ _)
  choose U hUopen hUmem hUiso using
    fun t => ht_trace_isolated hg_mono hτ_anti hcover t
  obtain ⟨r, hr_count, hr_cov⟩ := hrange.elim_countable_subcover U hUopen
    (fun y hy => by
      obtain ⟨t, rfl⟩ := hy
      exact Set.mem_iUnion.mpr ⟨t, hUmem t⟩)
  -- 每块至多含一个迹点，可数子覆盖的指标集只能是全集
  apply hCunc
  have hr_univ : r = Set.univ := by
    apply Set.eq_univ_of_forall
    intro t
    obtain ⟨s, hs, hmem⟩ := Set.mem_iUnion₂.mp (hr_cov ⟨t, rfl⟩)
    have hts : t = s := hUiso s t hmem
    subst hts
    exact hs
  rw [hr_univ] at hr_count
  exact Set.countable_univ_iff.mp hr_count

end Ht
