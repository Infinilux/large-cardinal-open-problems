import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# 退化边界零点的局部芽（boundary-degree §1）

原文 `DegenerateBoundaryIndices.md` §1：在 b=(1,0) 近旁取坐标 z=(1−s,t)
（内部 s>0），J(z₁,z₂)=(−z₂,z₁)，q=s(s²−t²)，T₁=t，T₂=t+2s，
f_i(z)=q·z+T_i·Jz。本文件形式化该局部芽的全部代数内容：

* s=0（边界）上 f₁=f₂，边界值相同；
* 径向标量 ⟨z,f_i(z)⟩=q‖z‖²，两者相同；
* z≠0 时 f_i(z)−εz=0 ⟺ q=ε ∧ T_i=0（(z,Jz) 为基）；
* ε∈(0,1) 时 f₁−εz=0 在近旁 0≤s<1 上恰一解 (s,t)=(ε^(1/3),0)；
* ε>0 时 f₂−εz=0 在近旁 0≤s<1 上无解（t=−2s 迫使 q=−3s³≤0<ε）。
  （s=1,t=0 处 z=0 为远离 b 的伪解，故解的计数限于近旁。）

未做：凸体 C 的构造与光滑性、局部度数 i(f,b) 的计算（−1 与 0）、
cutoff 拼接与 Sard 有限化等全局实现、§2 的两种正规化。
-/

namespace Bd

/-- 径向系数 q=s(s²−t²)。 -/
def q (s t : ℝ) : ℝ := s * (s ^ 2 - t ^ 2)

/-- 切向系数：T₁=t，T₂=t+2s。用布尔指标区分两个芽。 -/
def T (i : Bool) (s t : ℝ) : ℝ := if i then t + 2 * s else t

/-- 芽 f_i=q·z+T_i·Jz，其中 z=(1−s,t)，Jz=(−t,1−s)。 -/
def f (i : Bool) (s t : ℝ) : ℝ × ℝ :=
  (q s t * (1 - s) - T i s t * t, q s t * t + T i s t * (1 - s))

/-- 边界 s=0 上两芽取值相同：均为 t·Jz=(−t²,t)。 -/
theorem bd_f_boundary (t : ℝ) : f false 0 t = f true 0 t := by
  simp [f, q, T]

/-- 径向标量相同：⟨z,f_i(z)⟩=q‖z‖²，与 i 无关。 -/
theorem bd_radial (i : Bool) (s t : ℝ) :
    (1 - s) * (f i s t).1 + t * (f i s t).2
      = q s t * ((1 - s) ^ 2 + t ^ 2) := by
  simp only [f]; ring

/-- z≠0 时 (z,Jz) 线性无关，故 f_i(z)=εz ⟺ q=ε ∧ T_i=0。
这是原文「Zeros of f_i−εz near b are precisely q=ε, T_i=0」一步；
假设取最弱形式 ‖z‖²≠0。 -/
theorem bd_eq_iff {s t ε : ℝ} (hz : (1 - s) ^ 2 + t ^ 2 ≠ 0) (i : Bool) :
    f i s t = (ε * (1 - s), ε * t) ↔ q s t = ε ∧ T i s t = 0 := by
  constructor
  · intro h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [f] at h1 h2
    -- 两式分别乘 (1−s)、t 后相加消去 T，乘 −t、(1−s) 后相加消去 q−ε。
    have key : ∀ a : ℝ, a * ((1 - s) ^ 2 + t ^ 2) = 0 → a = 0 :=
      fun a ha => (mul_eq_zero.mp ha).resolve_right hz
    constructor
    · apply sub_eq_zero.mp ∘ key (q s t - ε)
      linear_combination (1 - s) * h1 + t * h2
    · apply key (T i s t)
      linear_combination (-t) * h1 + (1 - s) * h2
  · rintro ⟨hq, ht⟩
    simp [f, hq, ht]

/-- ε∈(0,1) 时 f₁−εz=0 在近旁 0≤s<1 上恰一解：t=0，s=ε^(1/3)。
（s=1,t=0 处 z=0 是远离 b 的伪解，故须限近旁，与原文一致。） -/
theorem bd_f1_unique {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∃! p : ℝ × ℝ, 0 ≤ p.1 ∧ p.1 < 1 ∧
      f false p.1 p.2 = (ε * (1 - p.1), ε * p.2) := by
  set u := ε ^ (1 / 3 : ℝ) with hu
  have hu0 : 0 < u := Real.rpow_pos_of_pos hε _
  have hu3 : u ^ 3 = ε := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hε.le]
    norm_num
  have hu1 : u < 1 := by
    by_contra h
    push Not at h
    nlinarith [hu3, hε1, sq_nonneg (u - 1), mul_nonneg (sub_nonneg.mpr h)
      (show (0:ℝ) ≤ u ^ 2 + u + 1 by positivity)]
  refine ⟨(u, 0), ⟨hu0.le, hu1, ?_⟩, ?_⟩
  · -- 直接验算：q(u,0)=u³=ε，T₁=0。
    have hq : q u 0 = ε := by simp only [q]; linarith [hu3]
    simp [f, T, hq]
  · rintro ⟨s, t⟩ ⟨hs, hs1, h⟩
    have hz' : (1 - s) ^ 2 + t ^ 2 ≠ 0 := by
      have : 0 < (1 - s) ^ 2 := sq_pos_of_ne_zero (by linarith)
      exact ne_of_gt (by linarith [sq_nonneg t])
    rw [bd_eq_iff hz'] at h
    obtain ⟨hq, ht⟩ := h
    simp only [T, Bool.false_eq_true, ite_false] at ht
    subst ht
    simp only [q] at hq
    -- s³=u³ 且 s,u≥0 ⟹ s=u（立方在非负半轴严格单调）。
    have hsu : s = u := by
      have h3 : s ^ 3 = u ^ 3 := by rw [hu3]; linarith [hq]
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hpos : 0 < u ^ 2 + u * s + s ^ 2 := by nlinarith [hu0, hs, sq_nonneg s]
        nlinarith [mul_pos (sub_pos.mpr hlt) hpos, h3]
      · have hpos : 0 < s ^ 2 + s * u + u ^ 2 := by nlinarith [hu0, hs, sq_nonneg s]
        nlinarith [mul_pos (sub_pos.mpr hgt) hpos, h3]
    simp [hsu]

/-- ε>0 时 f₂−εz=0 在近旁 0≤s<1 上无解：t=−2s 迫使 q=−3s³≤0<ε。 -/
theorem bd_f2_none {ε : ℝ} (hε : 0 < ε) {s t : ℝ} (hs : 0 ≤ s) (hs1 : s < 1) :
    f true s t ≠ (ε * (1 - s), ε * t) := by
  intro h
  have hz' : (1 - s) ^ 2 + t ^ 2 ≠ 0 := by
    have hpos : 0 < (1 - s) ^ 2 := sq_pos_of_ne_zero (by linarith)
    exact ne_of_gt (by linarith [sq_nonneg t])
  rw [bd_eq_iff hz'] at h
  obtain ⟨hq, ht⟩ := h
  simp only [T, ite_true] at ht
  have ht' : t = -2 * s := by linarith
  subst ht'
  simp only [q] at hq
  nlinarith [mul_nonneg hs (sq_nonneg s)]

end Bd
