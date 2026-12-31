import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic

/-!
# 零代数直和项的消去（整题）

形式化 `adjacent-math/multiplicative-bases/paper/ZeroSummandCancellation.md`
的全部结论：Kaygorodov–Khudoyberdiyev–Yusupov 问题 8 / 命题 48 的
零和项情形完整版。原文定理：域上有限维代数 `A` 与有限维零代数 `D`，
若分量代数 `A ⊕ D` 有乘法基，则 `A` 也有；且对任意固定有限个多线性
运算成立（`D` 上对应运算全为零），乘法基指每个运算作用于基向量时
结果为零或某个基向量的非零标量倍。

本文件形式化任意运算族版本：运算指标集 `ι` 任意、元数 `n i` 任意，
运算为多线性映射。原文的有限性（运算个数有限、维数有限）证明中
实际不用，按最弱强度去掉，故结论强于原文；二元代数情形是其特例。
非零幂等和项与一般直和项原文明确仍开放，不在结论之列。

证明按原文：`A × D` 中运算结果的 `D` 分量为零，故非零目标基向量
必落在 `A × {0}`；收集全体非零目标得线性无关集 `T`，其投影在 `A`
中仍线性无关，在全体基向量投影张成的 `A` 内扩充为基；新基的运算值
是原运算值的投影，为零或 `T` 中元的非零标量倍。
-/

namespace Mb

universe u v w

variable {K : Type v} [Field K]
variable {V : Type u} [AddCommGroup V] [Module K V]
variable {ι : Type w} {n : ι → ℕ}

/-- 运算族 `ops` 的乘法基：基使每个运算作用于基向量组时，
结果为零或某个基向量的非零标量倍。 -/
def mb_has (ops : ∀ i, ((Fin (n i) → V) →ₘₗ[K] V)) : Prop :=
  ∃ (κ : Type u) (b : Module.Basis κ K V), ∀ i (f : Fin (n i) → κ),
    ops i (fun j => b (f j)) = 0 ∨
      ∃ k, ∃ c : K, c ≠ 0 ∧ ops i (fun j => b (f j)) = c • b k

variable {A D : Type u} [AddCommGroup A] [Module K A]
  [AddCommGroup D] [Module K D]

/-- 分量运算：`A × D` 上逐分量作用。 -/
def mb_prod (opsA : ∀ i, ((Fin (n i) → A) →ₘₗ[K] A))
    (opsD : ∀ i, ((Fin (n i) → D) →ₘₗ[K] D)) :
    ∀ i, ((Fin (n i) → A × D) →ₘₗ[K] A × D) :=
  fun i => ((opsA i).compLinearMap fun _ => LinearMap.fst K A D).prod
    ((opsD i).compLinearMap fun _ => LinearMap.snd K A D)

@[simp]
theorem mb_prod_apply (opsA : ∀ i, ((Fin (n i) → A) →ₘₗ[K] A))
    (opsD : ∀ i, ((Fin (n i) → D) →ₘₗ[K] D))
    (i : ι) (x : Fin (n i) → A × D) :
    mb_prod opsA opsD i x =
      (opsA i (fun j => (x j).1), opsD i (fun j => (x j).2)) := rfl

/-- **主定理（整题）**：`D` 上运算全为零时，`A × D` 有乘法基
蕴含 `A` 有乘法基。 -/
theorem mb_cancel (opsA : ∀ i, ((Fin (n i) → A) →ₘₗ[K] A))
    (opsD : ∀ i, ((Fin (n i) → D) →ₘₗ[K] D))
    (hD : ∀ i x, opsD i x = 0)
    (h : mb_has (mb_prod opsA opsD)) : mb_has opsA := by
  obtain ⟨κ, u, hu⟩ := h
  -- `T`：作为非零目标出现的基指标集。
  set T : Set κ := {k | ∃ i, ∃ f : Fin (n i) → κ, ∃ c : K, c ≠ 0 ∧
    mb_prod opsA opsD i (fun j => u (f j)) = c • u k} with hT
  -- 运算结果的 `D` 分量为零，故目标落在 `A × {0}`。
  have hT_snd : ∀ k ∈ T, (u k).2 = 0 := by
    rintro k ⟨i, f, c, hc, hprod⟩
    have h2 := congrArg Prod.snd hprod
    simp only [mb_prod_apply, hD, Prod.smul_snd] at h2
    rcases smul_eq_zero.mp h2.symm with hc' | hsnd
    · exact absurd hc' hc
    · exact hsnd
  -- 目标的投影集 `s` 在 `A` 中线性无关：投影在目标张成上单射。
  set s : Set A := (fun i => (u i).1) '' T with hs_def
  have hspan_le : Submodule.span K (u '' T) ≤
      LinearMap.ker (LinearMap.snd K A D) := by
    rw [Submodule.span_le]
    rintro _ ⟨k, hk, rfl⟩
    simp [LinearMap.mem_ker, hT_snd k hk]
  have hinj : Set.InjOn (LinearMap.fst K A D)
      (Submodule.span K (u '' T)) := by
    intro x hx y hy hxy
    have hx2 : x.2 = 0 := by
      have := hspan_le hx
      simpa [LinearMap.mem_ker] using this
    have hy2 : y.2 = 0 := by
      have := hspan_le hy
      simpa [LinearMap.mem_ker] using this
    exact Prod.ext hxy (by rw [hx2, hy2])
  have hs : LinearIndepOn K id s :=
    ((u.linearIndependent.linearIndepOn T).map_injOn
      (LinearMap.fst K A D) hinj).id_image
  -- 全体基向量的投影张成 `A`。
  set t : Set A := Set.range (fun i => (u i).1) with ht_def
  have hst : s ⊆ t := Set.image_subset_range _ _
  have hspan : ⊤ ≤ Submodule.span K t := by
    have ht : t = LinearMap.fst K A D '' Set.range u := by
      ext a
      simp [ht_def]
    rw [ht, ← Submodule.map_span, u.span_eq, Submodule.map_top]
    simp
  -- 在投影集内把 `s` 扩充为 `A` 的基 `b`。
  set b := Module.Basis.extendLe hs hst hspan with hb_def
  have hs_range : s ⊆ Set.range b :=
    Module.Basis.subset_extendLe hs hst hspan
  have hrange_t : Set.range b ⊆ t :=
    Module.Basis.extendLe_subset hs hst hspan
  -- 每个新基向量是某个原基向量的投影。
  have hrep : ∀ x, ∃ i, (u i).1 = b x :=
    fun x => hrange_t (Set.mem_range_self x)
  choose r hr using hrep
  refine ⟨_, b, fun i f => ?_⟩
  -- 新基的运算值是原运算值的投影（投影为代数同态）。
  have hfst : opsA i (fun j => b (f j)) =
      (mb_prod opsA opsD i (fun j => u (r (f j)))).1 := by
    simp [← hr]
  rcases hu i (fun j => r (f j)) with hzero | ⟨k, c, hc, hprod⟩
  · left
    rw [hfst, hzero]
    rfl
  · right
    -- 目标 `u k ∈ T`，其投影在 `s` 中，故是新基向量。
    have hkT : k ∈ T := ⟨i, fun j => r (f j), c, hc, hprod⟩
    have hmem : (u k).1 ∈ s := ⟨k, hkT, rfl⟩
    obtain ⟨z, hz⟩ := hs_range hmem
    refine ⟨z, c, hc, ?_⟩
    rw [hfst, hprod]
    simp [← hz]

end Mb
