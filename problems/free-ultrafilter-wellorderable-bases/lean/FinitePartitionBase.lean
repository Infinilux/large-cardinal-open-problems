/-
形式化范围：`BasicCohenSmallFilterBases.md` §1 有限划分引理（ZF 中成立）。
真滤子 `F` 被有限个子族 `G i` 覆盖时，至少一片向下共尾，因而是 `F` 的滤子基。
证明完全按原文：若每片都失败，各取见证 `a i ∈ F`（有限多个，一次取齐），
有限交 `⋂ i, a i ∈ F` 落入某片 `G j` 且含于 `a j`，矛盾。
未做：§2 Monro 连续统分解、§3 Basic Cohen 模型中的基数结论与 BPI 推论。
说明：原文设 `F` 为真滤子、指标 `i < k`（`k` 正整数）；证明只用有限交封闭与覆盖，
故陈述取最弱强度——任意滤子、任意有限指标类型，真性与指标非空均不需要
（指标为空时覆盖假设本身与 `univ ∈ F` 矛盾，结论仍成立）。
-/
import Mathlib.Order.Filter.Bases.Basic
import Mathlib.Order.Filter.Finite

namespace Fu

variable {α ι : Type*} [Finite ι] {F : Filter α} {G : ι → Set (Set α)}

/-- 向下共尾：`F` 的每个成员都包含 `G i` 的一个成员，即原文所说「是滤子基」。 -/
def fu_cofinal (i : ι) : Prop :=
  ∀ a ∈ F, ∃ b ∈ G i, b ⊆ a

/-- §1 引理核心：有限覆盖的某片向下共尾。覆盖只用「`F` 的每个成员属于某片」，
    不要求各片含于 `F`。 -/
theorem fu_exists_cofinal (h : ∀ a ∈ F, ∃ i, a ∈ G i) : ∃ i, fu_cofinal (F := F) (G := G) i := by
  by_contra hc
  -- 每片失败给出见证 `a i ∈ F`，其内不含 `G i` 的任何成员
  simp only [not_exists, fu_cofinal, not_forall, not_and] at hc
  choose a haF ha using hc
  -- 有限交仍在 `F` 中，并落入某片 `G j`
  have hI : ⋂ i, a i ∈ F := Filter.iInter_mem.mpr haF
  obtain ⟨j, hj⟩ := h _ hI
  exact ha j _ hj (Set.iInter_subset a j)

/-- §1 引理原文形式：`F = ⋃ i, G i` 且每片含于 `F` 时，某片是 `F` 的滤子基
    （以恒等映射为基映射的 Mathlib `HasBasis`）。 -/
theorem fu_exists_hasBasis (hsub : ∀ i, G i ⊆ F.sets)
    (h : ∀ a ∈ F, ∃ i, a ∈ G i) : ∃ i, F.HasBasis (· ∈ G i) id := by
  obtain ⟨i, hi⟩ := fu_exists_cofinal h
  refine ⟨i, ⟨fun a => ⟨fun ha => ?_, fun ⟨b, hb, hba⟩ => ?_⟩⟩⟩
  · obtain ⟨b, hb, hba⟩ := hi a ha
    exact ⟨b, hb, hba⟩
  · exact F.sets_of_superset (hsub i hb) hba

end Fu
