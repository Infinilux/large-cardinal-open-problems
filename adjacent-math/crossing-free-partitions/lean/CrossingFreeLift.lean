/-
形式化范围：crossing-free-partitions 单元 DisconnectedWithoutIsolated.md 的超平面提升步。
原文把点集 S 放在 R⁴ 的超平面 H 中、添加 a∉H，断言「新凸包与 H 的交恰为旧凸包，
故不能碰 H 内的其他部分」。此处形式化这一引理及其直接推论：
  1. cfp_hull_insert_inter：A ⊆ H、a ∉ H 时 conv({a}∪A) ∩ H = conv(A)；
  2. cfp_disjoint_hull_insert：再加 B ⊆ H、conv(A) ∩ conv(B) = ∅，
     则 conv({a}∪A) ∩ conv(B) = ∅。
H 只需是仿射子空间（超平面是特例），环境为任意实向量空间，这是最弱强度。
未做：源定理 4.6 的孤立划分构造、划分图连通性论证本身。
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Convex.Join
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic

open Set

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
  {H : AffineSubspace ℝ E} {a : E} {A B : Set E}

/-- 超平面提升引理：A 在仿射子空间 H 内、a 在 H 外时，
    conv({a}∪A) 与 H 的交恰为 conv(A)。 -/
theorem cfp_hull_insert_inter (hA : A ⊆ H) (ha : a ∉ H) :
    convexHull ℝ (insert a A) ∩ H = convexHull ℝ A := by
  -- conv(A) ⊆ H：H 本身凸
  have hAH : convexHull ℝ A ⊆ H := convexHull_min hA H.convex
  apply Subset.antisymm
  · -- ⊆：conv({a}∪A) 是 a 到 conv(A) 各点的线段之并
    rcases A.eq_empty_or_nonempty with rfl | hne
    · simp [ha]
    · rw [convexHull_insert hne, convexJoin_singleton_left]
      rintro x ⟨hx, hxH⟩
      obtain ⟨y, hy, hseg⟩ := mem_iUnion₂.mp hx
      obtain ⟨p, q, hp, -, hpq, rfl⟩ := hseg
      -- x = p•a + q•y ∈ H，y ∈ H；p > 0 将迫使 a ∈ H，矛盾，故 p = 0、x = y
      by_cases hp0 : p = 0
      · have hq : q = 1 := by linarith
        simpa [hp0, hq] using hy
      · exfalso
        apply ha
        -- a - y = p⁻¹ • (x - y)，而 x - y ∈ H 的方向子空间
        have e : a - y = p⁻¹ • ((p • a + q • y) - y) := by
          have key : p • (a - y) = (p • a + q • y) - y := by
            have h1 : (1 - p) • y = q • y := by rw [show (1 : ℝ) - p = q by linarith]
            rw [sub_smul, one_smul] at h1
            rw [smul_sub, ← h1]; abel
          rw [← key, smul_smul, inv_mul_cancel₀ hp0, one_smul]
        have hd : a -ᵥ y ∈ H.direction := by
          rw [vsub_eq_sub, e]
          exact H.direction.smul_mem _ (AffineSubspace.vsub_mem_direction hxH (hAH hy))
        exact (AffineSubspace.vsub_right_mem_direction_iff_mem (hAH hy) a).mp hd
  · -- ⊇：conv(A) 同时含于 conv({a}∪A) 与 H
    exact subset_inter (convexHull_mono (subset_insert a A)) hAH

/-- 推论：A、B 均在 H 内且凸包不交时，把 H 外的 a 并入 A 仍不碰 conv(B)。 -/
theorem cfp_disjoint_hull_insert (hA : A ⊆ H) (hB : B ⊆ H) (ha : a ∉ H)
    (h : Disjoint (convexHull ℝ A) (convexHull ℝ B)) :
    Disjoint (convexHull ℝ (insert a A)) (convexHull ℝ B) := by
  rw [Set.disjoint_left] at h ⊢
  intro x hx hxB
  -- x ∈ conv(B) ⊆ H，故 x ∈ conv({a}∪A) ∩ H = conv(A)，与不交矛盾
  have hxH : x ∈ H := convexHull_min hB H.convex hxB
  have : x ∈ convexHull ℝ A := by
    rw [← cfp_hull_insert_inter hA ha]; exact ⟨hx, hxH⟩
  exact h this hxB
