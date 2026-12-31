import Mathlib.Topology.MetricSpace.Polish
import Mathlib.Topology.Constructions

/-!
# 强 nowhere Polish：定理 1 必要性方向

原文：`problems/strongly-nowhere-polish/paper/StronglyNowherePolishPSP.md` 定理 1。

形式化范围：只做必要性。固定 Polish 完成 `Y` 与稠密子集 `X`；强性质按原文
等价说法编码为「对每个 Polish 空间 `Z` 与稠密嵌入 `i : X → Z`，每个非空开集
都含与 `X` 的像不交的 Cantor 集」。结论：任一与 `X` 不交的 `Fσ` 集 `F` 与
非空开集 `U`，`(U \ X) \ F` 含 Cantor 集。证法完全按原文：`G = Y \ F` 是
`Gδ` 故 Polish，`X` 在 `G` 中稠密，对完成 `G` 用强性质。

未做：充分性（需 Lavrentiev 延拓定理）、定理 2、定理 3 及例子部分。
Cantor 集编码为 Cantor 空间 `ℕ → Bool` 的拓扑嵌入的像。
-/

open Set Topology

universe u

/-- `Fσ` 集：可数个闭集之并。 -/
def snp_IsFσ {Y : Type u} [TopologicalSpace Y] (F : Set Y) : Prop :=
  ∃ s : ℕ → Set Y, (∀ n, IsClosed (s n)) ∧ F = ⋃ n, s n

/-- `A` 含 Cantor 集：存在 Cantor 空间到环境空间的嵌入，像落在 `A` 内。 -/
def snp_HasCantor {Z : Type u} [TopologicalSpace Z] (A : Set Z) : Prop :=
  ∃ e : (ℕ → Bool) → Z, IsEmbedding e ∧ range e ⊆ A

/-- 强 nowhere Polish：量化一切 Polish 完成（稠密嵌入的像即 `X` 的拷贝）。 -/
def snp_Strong {Y : Type u} [TopologicalSpace Y] (X : Set Y) : Prop :=
  ∀ (Z : Type u) [TopologicalSpace Z] [PolishSpace Z] (i : X → Z),
    IsEmbedding i → DenseRange i →
    ∀ V : Set Z, IsOpen V → V.Nonempty → snp_HasCantor (V \ range i)

/-- `Fσ` 集的补是 `Gδ` 集。 -/
theorem snp_IsFσ.isGδ_compl {Y : Type u} [TopologicalSpace Y] {F : Set Y}
    (hF : snp_IsFσ F) : IsGδ Fᶜ := by
  obtain ⟨s, hs, rfl⟩ := hF
  rw [compl_iUnion]
  exact IsGδ.iInter_of_isOpen fun n => (hs n).isOpen_compl

/-- 定理 1 必要性：强性质推出单完成 `Fσ` 检验条件。 -/
theorem snp_necessity {Y : Type u} [TopologicalSpace Y] [PolishSpace Y]
    {X : Set Y} (hX : Dense X) (hstrong : snp_Strong X)
    {F U : Set Y} (hF : snp_IsFσ F) (hFX : Disjoint F X)
    (hU : IsOpen U) (hUne : U.Nonempty) :
    snp_HasCantor ((U \ X) \ F) := by
  -- `G = Y \ F` 是 `Gδ`，故 Polish；`X ⊆ G`。
  have hXG : X ⊆ Fᶜ := subset_compl_iff_disjoint_right.mpr hFX.symm
  haveI : PolishSpace ↥(Fᶜ) := hF.isGδ_compl.polishSpace
  -- 包含映射 `i : X → G` 是嵌入。
  set i : X → ↥(Fᶜ) := inclusion hXG with hi
  -- `X` 在 `G` 中稠密：`G` 的非空相对开集形如 `G ∩ V`，`V` 非空开，
  -- 由 `X` 在 `Y` 中稠密而与 `X` 相交（原文论证）。
  have hdense : DenseRange i := by
    rw [DenseRange, dense_iff_inter_open]
    intro W hW hWne
    obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hW
    obtain ⟨g, hg⟩ := hWne
    obtain ⟨x, hxV, hxX⟩ := hX.inter_open_nonempty V hV ⟨g.1, hg⟩
    exact ⟨i ⟨x, hxX⟩, hxV, ⟨⟨x, hxX⟩, rfl⟩⟩
  -- `U ∩ G` 在 `G` 中非空开：`U` 与稠密的 `X ⊆ G` 相交。
  obtain ⟨x, hxU, hxX⟩ := hX.inter_open_nonempty U hU hUne
  obtain ⟨e, he, hsub⟩ := hstrong ↥(Fᶜ) i (IsEmbedding.inclusion hXG) hdense
    (Subtype.val ⁻¹' U) (hU.preimage continuous_subtype_val)
    ⟨⟨x, hXG hxX⟩, hxU⟩
  -- 把 Cantor 集经包含 `G ↪ Y` 推回 `Y`，落在 `(U \ X) \ F` 内。
  refine ⟨Subtype.val ∘ e, IsEmbedding.subtypeVal.comp he, ?_⟩
  rintro _ ⟨t, rfl⟩
  obtain ⟨htU, htX⟩ := hsub ⟨t, rfl⟩
  refine ⟨⟨htU, ?_⟩, (e t).2⟩
  intro hyX
  exact htX ⟨⟨(e t).1, hyX⟩, Subtype.ext rfl⟩
