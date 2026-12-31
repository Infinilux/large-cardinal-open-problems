/-
  单位平方球面奇偶性（SphericalParity.md §2 四元数论证）的代数核心。

  形式化范围：
  * 纯单位四元数（有向单位边方向）垂直时反对易，平方为 -1，
    故绕单位平方四边 u, v, -u, -v 的乘积
    q_u q_v q_u⁻¹ q_v⁻¹ = -1（原文 §2 第一段）。
  * 规范化后的组合奇偶记账：边关联标签取 ±1、每面边界乘积为 -1、
    无向边两次出现且标签互逆（±1 时即相等），则面数 F 为偶数
    （原文 §2 最后一段）。
  未做：§1 中线/Jordan 曲线路线；§2 中 SO(3) 双覆盖投影、平坦离散
  联络与单连通推出顶点规范存在的拓扑部分——规范化标签的存在性在此
  作为组合假设进入，文件头明示，不冒充已证；§3 有理法向情形。
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Quaternion
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

namespace Uss

open Quaternion Finset

/-- 纯单位四元数：实部为零、范数平方为一，即有向单位边方向。 -/
def IsPureUnit (p : ℍ[ℝ]) : Prop := p.re = 0 ∧ normSq p = 1

/-- 两纯四元数方向垂直：虚部点积为零。 -/
def Perp (p q : ℍ[ℝ]) : Prop :=
  p.imI * q.imI + p.imJ * q.imJ + p.imK * q.imK = 0

/-- 纯单位四元数平方为 -1；特别地其逆为自身负数，
    即反向边方向对应 q⁻¹ = -q。 -/
theorem uss_sq (p : ℍ[ℝ]) (h : IsPureUnit p) : p * p = -1 := by
  obtain ⟨hr, hn⟩ := h
  rw [normSq_def'] at hn
  simp only [Quaternion.ext_iff] at *
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [hr] <;> nlinarith [hn]

/-- 垂直的纯四元数反对易（原文：perpendicular directions anticommute）。
    只需纯性与垂直，不需单位性——取最弱强度。 -/
theorem uss_anticomm (p q : ℍ[ℝ]) (hp : p.re = 0) (hq : q.re = 0)
    (h : Perp p q) : p * q = -(q * p) := by
  simp only [Quaternion.ext_iff, Perp] at *
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [hp, hq] <;> linarith [h]

/-- 绕单位平方四边的乘积为 -1：四边方向依次 u, v, -u, -v，
    q_u q_v q_u⁻¹ q_v⁻¹ = -1（原文 §2 核心恒等式）。
    逆以 -q 代入，由 `uss_sq` 知 q * (-q) = 1。 -/
theorem uss_face_prod (u v : ℍ[ℝ]) (hu : IsPureUnit u) (hv : IsPureUnit v)
    (h : Perp u v) : u * v * (-u) * (-v) = -1 := by
  have hac : v * u = -(u * v) := uss_anticomm v u hv.1 hu.1 (by
    simp only [Perp] at h ⊢; linarith [h])
  calc u * v * (-u) * (-v) = u * (v * u) * v := by
        simp only [mul_neg, neg_mul, neg_neg, mul_assoc]
    _ = -(u * u * (v * v)) := by rw [hac]; simp [mul_neg, neg_mul, mul_assoc]
    _ = -1 := by rw [uss_sq u hu, uss_sq v hv]; norm_num

/-- 组合奇偶记账（原文 §2 最后一段）：
    `S` 为边关联集，`τ` 把每条关联配到同一无向边的另一侧关联
    （无不动点对合），标签 `l` 取 ±1 且两侧互逆（±1 时即相等）；
    `f : S → ι` 给出关联所属面，每面边界标签乘积为 -1。
    则面数 `Fintype.card ι` 为偶数：总乘积一方面按边配对为 1，
    另一方面按面分组为 (-1)^F。 -/
theorem uss_even_faces {S ι : Type*} [Fintype S] [Fintype ι] [DecidableEq ι]
    (τ : S → S) (hτ : Function.Involutive τ) (hτ' : ∀ s, τ s ≠ s)
    (l : S → ℤ) (hl : ∀ s, l s = 1 ∨ l s = -1) (hlτ : ∀ s, l (τ s) = l s)
    (f : S → ι) (hf : ∀ i, ∏ s ∈ univ.filter (f · = i), l s = -1) :
    Even (Fintype.card ι) := by
  -- 按边配对：每对乘积 l s * l (τ s) = (l s)² = 1，总乘积为 1
  have hpair : ∏ s, l s = 1 := by
    apply Finset.prod_ninvolution τ
    · intro s
      rw [hlτ s]
      rcases hl s with h | h <;> rw [h] <;> norm_num
    · intro s _; exact hτ' s
    · intro s; exact mem_univ _
    · intro s; exact hτ s
  -- 按面分组：总乘积为 (-1) ^ 面数
  have hface : ∏ s, l s = (-1) ^ Fintype.card ι := by
    rw [← Finset.prod_fiberwise_of_maps_to (g := f)
      (fun s _ => mem_univ (f s)) l]
    simp [hf]
  rw [hpair] at hface
  -- (-1)^F = 1（在 ℤ 中）迫使 F 为偶数
  rcases Nat.even_or_odd (Fintype.card ι) with he | ho
  · exact he
  · rw [ho.neg_one_pow] at hface; norm_num at hface

end Uss
