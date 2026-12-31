/-
整题完整形式化：adjacent-math/caratheodory-sets
原文 paper/DistanceWithoutExtension.md《A Carathéodory set without
norm-preserving extension》。

仓库原有 lean/FourVectorInterpolation.lean 只做了开头的四向量插值泛函
（子结果）；本文件补全整题全部结论：
  * B 为紧平衡凸体、Ω = int B 凸有界，V = Ω ∩ 四条复直线之并；
    每条分支 Ω ∩ ℂv_i = {t v_i : ‖t‖ < 1}；
  * 插值观察：不同 i,j 与闭圆盘内 a,b，有线性泛函 ℓ 使 ℓ(v_i)=a、
    ℓ(v_j)=b 且 ℓ 把 Ω 映入开单位圆盘；
  * Carathéodory 伪双曲距离在 V 与 Ω 上相等（上确界形式，
    `cs_dist_eq`）：同分支由 Schwarz–Pick、异分支由归一化 Schwarz
    加双曲三角不等式，线性泛函达到上界；
  * P(z)=L(z)+z₁z₂ 在 V 上 sup 范数为 1，但无保范全纯延拓到 Ω
    （`cs_no_extension`，甚至不存在 sup 范数 ≤1 的全纯延拓）：
    Schwarz 等号迫使 F 在实单形上等于 L，再逐坐标切片用一元恒等
    定理延拓到 (1/4)v₄ 处与 P=1/16 矛盾。

编码说明：Mathlib 无拟凸域/解析子集/Cartan 对的现成概念，原文的
"Ω 拟凸、V 为解析子集"只作背景，不单独形式化；V 上全纯按分支
编码（每条分支参数圆盘上全纯且值在开圆盘内），这正是原文证明
实际用到的性质。Ω 上全纯为 DifferentiableOn。
-/
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin

open Finset Metric Filter
open scoped Topology

namespace Cs

/-- 四个向量 v₁=e₁, v₂=e₂, v₃=e₃, v₄=-(1,1,1)（指标 Fin 4，坐标 Fin 3）。 -/
def cs_vecs : Fin 4 → Fin 3 → ℂ :=
  ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![-1, -1, -1]]

/-- 平衡凸体 B = {∑ c_i v_i : ∑ ‖c_i‖ ≤ 1}。 -/
noncomputable def cs_body : Set (Fin 3 → ℂ) :=
  {z | ∃ c : Fin 4 → ℂ, (∑ i, ‖c i‖) ≤ 1 ∧ z = ∑ i, c i • cs_vecs i}

/-- Ω = int B。 -/
noncomputable def cs_omega : Set (Fin 3 → ℂ) := interior cs_body

/-- V = Ω ∩ ⋃ᵢ ℂv_i。 -/
noncomputable def cs_variety : Set (Fin 3 → ℂ) :=
  cs_omega ∩ ⋃ i, Set.range (fun t : ℂ => t • cs_vecs i)

/-- 坐标权重为 w₀,w₁,w₂ 的线性泛函。 -/
def cs_functional (w : Fin 4 → ℂ) : (Fin 3 → ℂ) →ₗ[ℂ] ℂ where
  toFun z := w 0 * z 0 + w 1 * z 1 + w 2 * z 2
  map_add' x y := by
    simp only [Pi.add_apply]
    ring
  map_smul' c x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

theorem cs_functional_apply (w : Fin 4 → ℂ) (z : Fin 3 → ℂ) :
    cs_functional w z = w 0 * z 0 + w 1 * z 1 + w 2 * z 2 := rfl

/-- 预定值和为零（唯一线性关系 ∑v_i=0 被尊重）时泛函在 v_i 处取 w_i。 -/
theorem cs_functional_vecs (w : Fin 4 → ℂ) (hw : ∑ i, w i = 0) (i : Fin 4) :
    cs_functional w (cs_vecs i) = w i := by
  rw [Fin.sum_univ_four] at hw
  fin_cases i <;> simp [cs_functional_apply, cs_vecs]
  linear_combination -hw

/-- 唯一性：泛函由在前三个向量（标准基）上的值决定。 -/
theorem cs_eq_functional (w : Fin 4 → ℂ) (ℓ : (Fin 3 → ℂ) →ₗ[ℂ] ℂ)
    (hℓ : ∀ i, ℓ (cs_vecs i) = w i) : ℓ = cs_functional w := by
  refine LinearMap.ext fun z => ?_
  have hz : z = z 0 • cs_vecs 0 + z 1 • cs_vecs 1 + z 2 • cs_vecs 2 := by
    funext k
    fin_cases k <;> simp [cs_vecs]
  calc ℓ z = ℓ (z 0 • cs_vecs 0 + z 1 • cs_vecs 1 + z 2 • cs_vecs 2) :=
        congrArg ℓ hz
    _ = z 0 * w 0 + z 1 * w 1 + z 2 * w 2 := by
        simp [map_add, map_smul, hℓ, smul_eq_mul]
    _ = cs_functional w z := by
        rw [cs_functional_apply]
        ring

/-- B 上的界：预定值范数 ≤ M 则 ℓ 在 B 上范数 ≤ M（三角不等式）。 -/
theorem cs_norm_functional_le (w : Fin 4 → ℂ) (hw : ∑ i, w i = 0)
    {M : ℝ} (hM : ∀ i, ‖w i‖ ≤ M) {z : Fin 3 → ℂ} (hz : z ∈ cs_body) :
    ‖cs_functional w z‖ ≤ M := by
  obtain ⟨c, hc, rfl⟩ := hz
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0)
  have hℓ : cs_functional w (∑ i, c i • cs_vecs i) = ∑ i, c i * w i := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul, cs_functional_vecs w hw i, smul_eq_mul]
  rw [hℓ]
  calc ‖∑ i, c i * w i‖ ≤ ∑ i, ‖c i * w i‖ := norm_sum_le _ _
    _ = ∑ i, ‖c i‖ * ‖w i‖ := by
        apply Finset.sum_congr rfl
        intro i _
        rw [norm_mul]
    _ ≤ ∑ i, ‖c i‖ * M := by
        apply Finset.sum_le_sum
        intro i _
        exact mul_le_mul_of_nonneg_left (hM i) (norm_nonneg _)
    _ = (∑ i, ‖c i‖) * M := by rw [Finset.sum_mul]
    _ ≤ 1 * M := mul_le_mul_of_nonneg_right hc hM0
    _ = M := one_mul M

/-- 两点插值（原文关键观察的代数部分）：i≠j 时任意 a,b 有线性泛函
在 v_i,v_j 处取 a,b（其余两处取 -a,-b），在 B 上界为 max ‖a‖ ‖b‖。 -/
theorem cs_exists_functional {i j : Fin 4} (hij : i ≠ j) (a b : ℂ) :
    ∃ ℓ : (Fin 3 → ℂ) →ₗ[ℂ] ℂ, ℓ (cs_vecs i) = a ∧ ℓ (cs_vecs j) = b ∧
      ∀ z ∈ cs_body, ‖ℓ z‖ ≤ max ‖a‖ ‖b‖ := by
  have hcard : (Finset.univ \ {i, j}).card = 2 := by
    rw [Finset.card_sdiff]
    simp [hij]
  obtain ⟨k, l, hkl, hcompl⟩ := Finset.card_eq_two.mp hcard
  have hk : k ∉ ({i, j} : Finset (Fin 4)) := by
    have h : k ∈ Finset.univ \ {i, j} := by rw [hcompl]; simp
    exact (Finset.mem_sdiff.mp h).2
  have hl : l ∉ ({i, j} : Finset (Fin 4)) := by
    have h : l ∈ Finset.univ \ {i, j} := by rw [hcompl]; simp
    exact (Finset.mem_sdiff.mp h).2
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk hl
  obtain ⟨hki, hkj⟩ := hk
  obtain ⟨hli, hlj⟩ := hl
  have hcover : ∀ x : Fin 4, x = i ∨ x = j ∨ x = k ∨ x = l := by
    intro x
    by_cases hxi : x = i
    · exact Or.inl hxi
    by_cases hxj : x = j
    · exact Or.inr (Or.inl hxj)
    have hx : x ∈ Finset.univ \ {i, j} := by simp [hxi, hxj]
    rw [hcompl] at hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  set w : Fin 4 → ℂ :=
    Function.update (Function.update (Function.update
      (Function.update 0 i a) j b) k (-a)) l (-b) with hw_def
  have hwi : w i = a := by
    simp [hw_def, Function.update, hij, Ne.symm hki, Ne.symm hli]
  have hwj : w j = b := by
    simp [hw_def, Function.update, Ne.symm hkj, Ne.symm hlj]
  have hwk : w k = -a := by simp [hw_def, Function.update, hkl]
  have hwl : w l = -b := by simp [hw_def]
  have hwsum : ∑ x, w x = 0 := by
    have huniv : (Finset.univ : Finset (Fin 4)) = {i, j, k, l} := by
      ext x
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
        true_iff]
      exact hcover x
    rw [huniv, Finset.sum_insert (by simp [hij, Ne.symm hki, Ne.symm hli]),
      Finset.sum_insert (by simp [Ne.symm hkj, Ne.symm hlj]),
      Finset.sum_insert (by simp [hkl]), Finset.sum_singleton,
      hwi, hwj, hwk, hwl]
    ring
  refine ⟨cs_functional w, ?_, ?_, ?_⟩
  · rw [cs_functional_vecs w hwsum i, hwi]
  · rw [cs_functional_vecs w hwsum j, hwj]
  · intro z hz
    apply cs_norm_functional_le w hwsum _ hz
    intro x
    rcases hcover x with rfl | rfl | rfl | rfl
    · rw [hwi]; exact le_max_left _ _
    · rw [hwj]; exact le_max_right _ _
    · rw [hwk, norm_neg]; exact le_max_left _ _
    · rw [hwl, norm_neg]; exact le_max_right _ _

/-- 表示系数范数和 <1 的点在 Ω 内：扰动 h 用前三个坐标表示，
系数和至多增加 3‖h‖。 -/
theorem cs_mem_omega_of_repr {c : Fin 4 → ℂ} (hc : (∑ i, ‖c i‖) < 1) :
    (∑ i, c i • cs_vecs i) ∈ cs_omega := by
  set z := ∑ i, c i • cs_vecs i with hz
  set s := ∑ i, ‖c i‖ with hs
  have hball : Metric.ball z ((1 - s) / 3) ⊆ cs_body := by
    intro y hy
    rw [Metric.mem_ball, dist_eq_norm] at hy
    set h := y - z with hh
    refine ⟨![c 0 + h 0, c 1 + h 1, c 2 + h 2, c 3], ?_, ?_⟩
    · rw [Fin.sum_univ_four]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_two, Matrix.tail_cons]
      have hcoord : ∀ k : Fin 3, ‖h k‖ ≤ ‖h‖ := fun k => norm_le_pi_norm h k
      have h0 := hcoord 0
      have h1 := hcoord 1
      have h2 := hcoord 2
      have hs' : s = ‖c 0‖ + ‖c 1‖ + ‖c 2‖ + ‖c 3‖ := by
        rw [hs, Fin.sum_univ_four]
      have htri : ∀ x y : ℂ, ‖x + y‖ ≤ ‖x‖ + ‖y‖ := fun x y => norm_add_le x y
      have e0 := htri (c 0) (h 0)
      have e1 := htri (c 1) (h 1)
      have e2 := htri (c 2) (h 2)
      have h3 : ‖![c 0 + h 0, c 1 + h 1, c 2 + h 2, c 3] 3‖ = ‖c 3‖ := by
        simp
      rw [h3]
      linarith
    · rw [Fin.sum_univ_four]
      have hz' : z = ![c 0 - c 3, c 1 - c 3, c 2 - c 3] := by
        rw [hz, Fin.sum_univ_four]
        funext k
        fin_cases k <;> simp [cs_vecs] <;> ring
      funext k
      fin_cases k <;>
        simp [cs_vecs, hz', hh, Pi.add_apply, Matrix.vecHead, Matrix.vecTail] <;>
        ring
  exact mem_interior_iff_mem_nhds.mpr
    (mem_of_superset (Metric.ball_mem_nhds z (by linarith)) hball)

/-- 0 ∈ Ω。 -/
theorem cs_zero_mem_omega : (0 : Fin 3 → ℂ) ∈ cs_omega := by
  have h := cs_mem_omega_of_repr (c := 0) (by simp)
  simpa using h

/-- 0 ∈ V。 -/
theorem cs_zero_mem_variety : (0 : Fin 3 → ℂ) ∈ cs_variety := by
  refine ⟨cs_zero_mem_omega, ?_⟩
  simp only [Set.mem_iUnion, Set.mem_range]
  exact ⟨0, 0, by simp⟩

/-- B 凸。 -/
theorem cs_convex_body : Convex ℝ cs_body := by
  intro x hx y hy a b ha hb hab
  obtain ⟨c, hc, rfl⟩ := hx
  obtain ⟨d, hd, rfl⟩ := hy
  refine ⟨fun i => (a : ℂ) * c i + (b : ℂ) * d i, ?_, ?_⟩
  · calc (∑ i, ‖(a : ℂ) * c i + (b : ℂ) * d i‖)
        ≤ ∑ i, (a * ‖c i‖ + b * ‖d i‖) := by
          apply Finset.sum_le_sum
          intro i _
          refine le_trans (norm_add_le _ _) ?_
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ha,
            abs_of_nonneg hb]
      _ = a * (∑ i, ‖c i‖) + b * (∑ i, ‖d i‖) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ a * 1 + b * 1 := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left hc ha
          · exact mul_le_mul_of_nonneg_left hd hb
      _ = 1 := by linarith
  · rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [add_smul]
    congr 1 <;> rw [← smul_assoc] <;> congr 1 <;>
      simp [Complex.real_smul, mul_comm]

/-- Ω 凸。 -/
theorem cs_convex_omega : Convex ℝ cs_omega :=
  cs_convex_body.interior

/-- B 有界（包含于单位球）：每坐标是两系数之差。 -/
theorem cs_body_subset_ball : cs_body ⊆ Metric.closedBall 0 1 := by
  intro z hz
  obtain ⟨c, hc, rfl⟩ := hz
  rw [Metric.mem_closedBall, dist_zero_right]
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro k
  have hz : (∑ i, c i • cs_vecs i) = ![c 0 - c 3, c 1 - c 3, c 2 - c 3] := by
    rw [Fin.sum_univ_four]
    funext m
    fin_cases m <;> simp [cs_vecs] <;> ring
  rw [hz]
  have hsum : ‖c 0‖ + ‖c 1‖ + ‖c 2‖ + ‖c 3‖ ≤ 1 := by
    have := hc
    rwa [Fin.sum_univ_four] at this
  fin_cases k <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons] <;>
    refine le_trans (norm_sub_le _ _) ?_ <;>
    have h0 := norm_nonneg (c 0) <;> have h1 := norm_nonneg (c 1) <;>
    have h2 := norm_nonneg (c 2) <;> have h3 := norm_nonneg (c 3) <;> linarith

/-- 插值泛函在 Ω 上严格小于 1：内点可放大 (1+δ) 倍仍在 B 内。
原文用极大模原理，此处用内点定义同效。 -/
theorem cs_norm_functional_lt {ℓ : (Fin 3 → ℂ) →ₗ[ℂ] ℂ}
    (hℓ : ∀ z ∈ cs_body, ‖ℓ z‖ ≤ 1) {z : Fin 3 → ℂ} (hz : z ∈ cs_omega) :
    ‖ℓ z‖ < 1 := by
  obtain ⟨ε, hε, hεB⟩ := Metric.mem_nhds_iff.mp
    (mem_interior_iff_mem_nhds.mp hz)
  set δ := ε / (2 * (‖z‖ + 1)) with hδ
  have hδpos : 0 < δ := by positivity
  have hmem : ((1 + δ : ℝ) : ℂ) • z ∈ cs_body := by
    apply hεB
    rw [Metric.mem_ball, dist_eq_norm]
    have : ((1 + δ : ℝ) : ℂ) • z - z = (δ : ℂ) • z := by
      rw [show ((1 + δ : ℝ) : ℂ) = 1 + (δ : ℂ) by push_cast; ring,
        add_smul, one_smul]
      abel
    rw [this, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδpos]
    have hzn : ‖z‖ < ‖z‖ + 1 := by linarith
    rw [hδ]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : (0:ℝ) < 2 * (‖z‖ + 1))]
    nlinarith [norm_nonneg z]
  have hle := hℓ _ hmem
  rw [map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by linarith : (0:ℝ) < 1 + δ)] at hle
  by_cases hz0 : ‖ℓ z‖ = 0
  · rw [hz0]; exact one_pos
  · have hpos : 0 < ‖ℓ z‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz0)
    nlinarith

/-- 分支刻画：t v_i ∈ Ω ⟺ ‖t‖ < 1。 -/
theorem cs_smul_vecs_mem_omega {t : ℂ} {i : Fin 4} :
    t • cs_vecs i ∈ cs_omega ↔ ‖t‖ < 1 := by
  constructor
  · intro hz
    obtain ⟨j, hji⟩ : ∃ j : Fin 4, j ≠ i := by
      fin_cases i
      · exact ⟨1, by decide⟩
      · exact ⟨0, by decide⟩
      · exact ⟨0, by decide⟩
      · exact ⟨0, by decide⟩
    obtain ⟨ℓ, hℓi, -, hℓB⟩ := cs_exists_functional (Ne.symm hji) 1 0
    have hlt := cs_norm_functional_lt (ℓ := ℓ) (fun z hzB =>
      le_trans (hℓB z hzB) (by simp)) hz
    rw [map_smul, hℓi, norm_smul, norm_one, mul_one] at hlt
    exact hlt
  · intro ht
    have h := cs_mem_omega_of_repr (c := Function.update 0 i t) (by
      rw [Finset.sum_eq_single i]
      · simp [ht]
      · intro k _ hki
        simp [Function.update_of_ne hki]
      · simp)
    have hsum : (∑ k, Function.update (0 : Fin 4 → ℂ) i t k • cs_vecs k)
        = t • cs_vecs i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki
        simp [Function.update_of_ne hki]
      · simp
    rwa [hsum] at h

/-- V 中点的分支表示。 -/
theorem cs_mem_variety_iff {p : Fin 3 → ℂ} :
    p ∈ cs_variety ↔ ∃ i, ∃ t : ℂ, ‖t‖ < 1 ∧ p = t • cs_vecs i := by
  constructor
  · intro hp
    obtain ⟨hpΩ, hpU⟩ := hp
    simp only [Set.mem_iUnion, Set.mem_range] at hpU
    obtain ⟨i, t, ht⟩ := hpU
    refine ⟨i, t, ?_, ht.symm⟩
    have : t • cs_vecs i ∈ cs_omega := ht ▸ hpΩ
    exact cs_smul_vecs_mem_omega.mp this
  · rintro ⟨i, t, ht, rfl⟩
    refine ⟨cs_smul_vecs_mem_omega.mpr ht, ?_⟩
    simp only [Set.mem_iUnion, Set.mem_range]
    exact ⟨i, t, rfl⟩

/-- 圆盘自同构 φ_a(z) = (z-a)/(1-āz)。 -/
noncomputable def cs_mob (a z : ℂ) : ℂ := (z - a) / (1 - star a * z)

/-- 伪双曲距离 ρ(u,v) = ‖u-v‖/‖1-v̄u‖。 -/
noncomputable def cs_rho (u v : ℂ) : ℝ := ‖u - v‖ / ‖1 - star v * u‖

theorem cs_one_sub_star_mul_ne {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    (1 : ℂ) - star a * z ≠ 0 := by
  intro h
  have h' : star a * z = 1 := (sub_eq_zero.mp h).symm
  have hn : ‖star a * z‖ = 1 := by rw [h']; simp
  rw [norm_mul, norm_star] at hn
  nlinarith [norm_nonneg a, norm_nonneg z]

theorem cs_star_mul_self (a : ℂ) : star a * a = (‖a‖^2 : ℂ) := by
  simp only [RCLike.star_def]
  exact RCLike.conj_mul a

theorem cs_mul_star_self (a : ℂ) : a * star a = (‖a‖^2 : ℂ) := by
  simp only [RCLike.star_def]
  exact RCLike.mul_conj a

/-- 关键恒等式 ‖1-āz‖²-‖z-a‖² = (1-‖a‖²)(1-‖z‖²)。 -/
theorem cs_norm_sq_sub (a z : ℂ) :
    ‖1 - star a * z‖^2 - ‖z - a‖^2 = (1 - ‖a‖^2) * (1 - ‖z‖^2) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.one_re,
    Complex.one_im, Complex.star_def]
  ring

theorem cs_mob_self (a : ℂ) : cs_mob a a = 0 := by
  simp [cs_mob]

theorem cs_norm_mob_lt {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    ‖cs_mob a z‖ < 1 := by
  rw [cs_mob, norm_div, div_lt_one (by
    rw [norm_pos_iff]
    exact cs_one_sub_star_mul_ne ha hz)]
  have h := cs_norm_sq_sub a z
  have hpos : 0 < (1 - ‖a‖^2) * (1 - ‖z‖^2) := by
    apply mul_pos <;> nlinarith [norm_nonneg a, norm_nonneg z]
  nlinarith [norm_nonneg (z - a), norm_nonneg (1 - star a * z)]

theorem cs_rho_nonneg (u v : ℂ) : 0 ≤ cs_rho u v :=
  div_nonneg (norm_nonneg _) (norm_nonneg _)

theorem cs_rho_lt_one {u v : ℂ} (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) :
    cs_rho u v < 1 := by
  have h : cs_rho u v = ‖cs_mob v u‖ := by
    rw [cs_mob, norm_div]
    rfl
  rw [h]
  exact cs_norm_mob_lt hv hu

theorem cs_rho_le_one {u v : ℂ} (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) :
    cs_rho u v ≤ 1 := le_of_lt (cs_rho_lt_one hu hv)

/-- φ_a 在开圆盘上全纯。 -/
theorem cs_mob_differentiableOn {a : ℂ} (ha : ‖a‖ < 1) :
    DifferentiableOn ℂ (cs_mob a) (Metric.ball 0 1) := by
  have h1 : DifferentiableOn ℂ (fun z : ℂ => z - a) (Metric.ball 0 1) :=
    differentiableOn_id.sub_const a
  have h2 : DifferentiableOn ℂ (fun z : ℂ => 1 - star a * z)
      (Metric.ball 0 1) :=
    (differentiableOn_const (c := (1 : ℂ))).sub
      ((differentiableOn_const (c := star a)).mul differentiableOn_id)
  exact h1.div h2 (fun z hz => cs_one_sub_star_mul_ne ha
    (by rwa [Metric.mem_ball, dist_zero_right] at hz))

/-- φ_{-s}∘φ_s = id（圆盘内）。 -/
theorem cs_mob_neg_mob {s t : ℂ} (hs : ‖s‖ < 1) (ht : ‖t‖ < 1) :
    cs_mob (-s) (cs_mob s t) = t := by
  have h1 := cs_one_sub_star_mul_ne hs ht
  have h1' : (1 : ℂ) - t * star s ≠ 0 := by simpa [mul_comm] using h1
  have h2 : (1 : ℂ) - star (-s) * cs_mob s t ≠ 0 :=
    cs_one_sub_star_mul_ne (by simpa using hs) (cs_norm_mob_lt hs ht)
  have hAa := cs_star_mul_self s
  have h3 : (1 : ℂ) - s * star s ≠ 0 := by
    rw [cs_mul_star_self]
    intro hcon
    have : (1:ℝ) - ‖s‖^2 = 0 := by
      have hcon2 := congrArg Complex.re hcon
      simpa [pow_two] using hcon2
    nlinarith [norm_nonneg s]
  have h2' : (1 : ℂ) - star (-s) * ((t - s) / (1 - star s * t)) ≠ 0 := h2
  rw [cs_mob, cs_mob, div_eq_iff h2']
  simp only [star_neg]
  field_simp [h1']
  ring

/-- φ_a(u)-φ_a(v) 的公式。 -/
theorem cs_mob_sub {a u v : ℂ} (ha : ‖a‖ < 1) (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) :
    cs_mob a u - cs_mob a v
      = (u - v) * (1 - ‖a‖^2 : ℂ) / ((1 - star a * u) * (1 - star a * v)) := by
  have h1 := cs_one_sub_star_mul_ne ha hu
  have h2 := cs_one_sub_star_mul_ne ha hv
  have h1' : (1 : ℂ) - u * star a ≠ 0 := by simpa [mul_comm] using h1
  have h2' : (1 : ℂ) - v * star a ≠ 0 := by simpa [mul_comm] using h2
  have haA := cs_mul_star_self a
  rw [cs_mob, cs_mob]
  field_simp
  linear_combination (-(u - v)) * haA

/-- 1-φ_a(v)̄φ_a(u) 的公式。 -/
theorem cs_one_sub_star_mob_mul {a u v : ℂ} (ha : ‖a‖ < 1) (hu : ‖u‖ < 1)
    (hv : ‖v‖ < 1) :
    1 - star (cs_mob a v) * cs_mob a u
      = (1 - ‖a‖^2 : ℂ) * (1 - star v * u)
        / ((1 - a * star v) * (1 - star a * u)) := by
  have h1 := cs_one_sub_star_mul_ne ha hu
  have h2 : (1 : ℂ) - a * star v ≠ 0 := by
    intro h
    have h' : a * star v = 1 := (sub_eq_zero.mp h).symm
    have hn : ‖a * star v‖ = 1 := by rw [h']; simp
    rw [norm_mul, norm_star] at hn
    nlinarith [norm_nonneg a, norm_nonneg v]
  have h1' : (1 : ℂ) - u * star a ≠ 0 := by simpa [mul_comm] using h1
  have h2' : (1 : ℂ) - star v * a ≠ 0 := by simpa [mul_comm] using h2
  have haA := cs_mul_star_self a
  rw [cs_mob, cs_mob]
  simp only [star_div₀, star_sub, star_one, star_star, star_mul]
  field_simp
  linear_combination (star v * u - 1) * haA

/-- ρ 在圆盘自同构下不变。 -/
theorem cs_rho_mob {a u v : ℂ} (ha : ‖a‖ < 1) (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) :
    cs_rho (cs_mob a u) (cs_mob a v) = cs_rho u v := by
  have hpos : (0:ℝ) < 1 - ‖a‖^2 := by nlinarith [norm_nonneg a]
  have e1 : ‖cs_mob a u - cs_mob a v‖
      = ‖u - v‖ * (1 - ‖a‖^2) / (‖1 - star a * u‖ * ‖1 - star a * v‖) := by
    have hn : ‖(1 - ‖a‖^2 : ℂ)‖ = 1 - ‖a‖^2 := by
      rw [show ((1 - ‖a‖^2 : ℂ)) = ((1 - ‖a‖^2 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
    rw [cs_mob_sub ha hu hv, norm_div, norm_mul, norm_mul, hn]
  have e2 : ‖1 - star (cs_mob a v) * cs_mob a u‖
      = (1 - ‖a‖^2) * ‖1 - star v * u‖
        / (‖1 - star a * v‖ * ‖1 - star a * u‖) := by
    have hn : ‖(1 - ‖a‖^2 : ℂ)‖ = 1 - ‖a‖^2 := by
      rw [show ((1 - ‖a‖^2 : ℂ)) = ((1 - ‖a‖^2 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
    have hconj : ‖(1 : ℂ) - a * star v‖ = ‖1 - star a * v‖ := by
      have : star ((1 : ℂ) - a * star v) = 1 - star a * v := by
        simp [star_sub, star_mul, mul_comm]
      rw [← this, norm_star]
    rw [cs_one_sub_star_mob_mul ha hu hv, norm_div, norm_mul, norm_mul,
      hn, hconj]
  rw [cs_rho, cs_rho, e1, e2]
  have d1 : ‖(1 : ℂ) - star a * u‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (cs_one_sub_star_mul_ne ha hu)
  have d2 : ‖(1 : ℂ) - star a * v‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (cs_one_sub_star_mul_ne ha hv)
  have d3 : (1:ℝ) - ‖a‖^2 ≠ 0 := ne_of_gt hpos
  have d1' : ‖(1 : ℂ) - u * star a‖ ≠ 0 := by simpa [mul_comm] using d1
  have d2' : ‖(1 : ℂ) - v * star a‖ ≠ 0 := by simpa [mul_comm] using d2
  have d4 : ‖(1 : ℂ) - u * star v‖ ≠ 0 := by
    have h : (1 : ℂ) - u * star v ≠ 0 := by
      intro hcon
      have h' : u * star v = 1 := (sub_eq_zero.mp hcon).symm
      have hn : ‖u * star v‖ = 1 := by rw [h']; simp
      rw [norm_mul, norm_star] at hn
      nlinarith [norm_nonneg u, norm_nonneg v]
    exact norm_ne_zero_iff.mpr h
  field_simp

/-- Schwarz 引理（圆盘到圆盘、固定 0）。 -/
theorem cs_schwarz {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    (hmaps : ∀ t ∈ Metric.ball (0:ℂ) 1, ‖g t‖ ≤ 1) (hg0 : g 0 = 0)
    {t : ℂ} (ht : ‖t‖ < 1) : ‖g t‖ ≤ ‖t‖ := by
  apply Complex.norm_le_norm_of_mapsTo_ball hg _ hg0 ht
  intro z hz
  rw [Metric.mem_closedBall, dist_zero_right]
  exact hmaps z hz

/-- Schwarz–Pick：ρ(g t, g s) ≤ ρ(t,s)。 -/
theorem cs_schwarz_pick {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    (hmaps : ∀ t ∈ Metric.ball (0:ℂ) 1, ‖g t‖ < 1)
    {t s : ℂ} (ht : ‖t‖ < 1) (hs : ‖s‖ < 1) :
    cs_rho (g t) (g s) ≤ cs_rho t s := by
  have hgs : ‖g s‖ < 1 := hmaps s (by rwa [Metric.mem_ball, dist_zero_right])
  set h : ℂ → ℂ := fun w => cs_mob (g s) (g (cs_mob (-s) w)) with hh
  have hdiff : DifferentiableOn ℂ h (Metric.ball 0 1) := by
    apply DifferentiableOn.comp (cs_mob_differentiableOn hgs)
    · apply DifferentiableOn.comp hg
        (cs_mob_differentiableOn (by simpa using hs))
      intro w hw
      rw [Metric.mem_ball, dist_zero_right] at hw ⊢
      exact cs_norm_mob_lt (by simpa using hs) hw
    · intro w hw
      rw [Metric.mem_ball, dist_zero_right] at hw ⊢
      have hw' : ‖cs_mob (-s) w‖ < 1 :=
        cs_norm_mob_lt (by simpa using hs) hw
      exact hmaps _ (by rwa [Metric.mem_ball, dist_zero_right])
  have h0 : h 0 = 0 := by
    have e : cs_mob (-s) 0 = s := by simp [cs_mob]
    simp only [hh, e, cs_mob_self]
  have hle := cs_schwarz hdiff (fun w hw => by
    rw [Metric.mem_ball, dist_zero_right] at hw
    have hw' : ‖cs_mob (-s) w‖ < 1 := cs_norm_mob_lt (by simpa using hs) hw
    exact le_of_lt (cs_norm_mob_lt hgs
      (hmaps _ (by rwa [Metric.mem_ball, dist_zero_right])))) h0
    (cs_norm_mob_lt hs ht)
  have e1 : h (cs_mob s t) = cs_mob (g s) (g t) := by
    simp only [hh, cs_mob_neg_mob hs ht]
  rw [e1] at hle
  have e2 : cs_rho (g t) (g s) = ‖cs_mob (g s) (g t)‖ := by
    rw [cs_mob, norm_div]; rfl
  have e3 : cs_rho t s = ‖cs_mob s t‖ := by
    rw [cs_mob, norm_div]; rfl
  rwa [e2, e3]

/-- 双曲三角不等式形式：ρ(x,y) ≤ (‖x‖+‖y‖)/(1+‖x‖‖y‖)。 -/
theorem cs_rho_le {x y : ℂ} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    cs_rho x y ≤ (‖x‖ + ‖y‖) / (1 + ‖x‖ * ‖y‖) := by
  set a := ‖x‖ with ha
  set b := ‖y‖ with hb
  have ha0 : 0 ≤ a := norm_nonneg x
  have hb0 : 0 ≤ b := norm_nonneg y
  -- ‖x-y‖² = a²+b²-2Re(ȳx)，‖1-ȳx‖² = 1+a²b²-2Re(ȳx)
  set r := (star y * x).re with hr
  have hx2 : ‖x‖^2 = x.re^2 + x.im^2 := by
    rw [← Complex.normSq_eq_norm_sq]
    simp [Complex.normSq_apply, pow_two]
  have hy2 : ‖y‖^2 = y.re^2 + y.im^2 := by
    rw [← Complex.normSq_eq_norm_sq]
    simp [Complex.normSq_apply, pow_two]
  have e1 : ‖x - y‖^2 = a^2 + b^2 - 2 * r := by
    rw [← Complex.normSq_eq_norm_sq, ha, hb, hx2, hy2]
    simp [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, hr,
      Complex.mul_re, Complex.conj_re, Complex.conj_im, pow_two]
    ring
  have e2 : ‖1 - star y * x‖^2 = 1 + a^2 * b^2 - 2 * r := by
    rw [← Complex.normSq_eq_norm_sq, ha, hb, hx2, hy2]
    simp [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, hr,
      Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      pow_two]
    ring
  have hr_le : r ≤ a * b := by
    have h1 : r ≤ ‖star y * x‖ := Complex.re_le_norm _
    rw [norm_mul, norm_star] at h1
    rw [ha, hb, mul_comm]
    exact h1
  have hr_ge : -(a * b) ≤ r := by
    have h1 : |r| ≤ ‖star y * x‖ := Complex.abs_re_le_norm _
    rw [norm_mul, norm_star] at h1
    have h2 := (abs_le.mp h1).1
    rw [ha, hb, mul_comm]
    exact h2
  have hden : (0:ℝ) < ‖1 - star y * x‖ :=
    norm_pos_iff.mpr (cs_one_sub_star_mul_ne hy hx)
  have hsq : (cs_rho x y)^2 ≤ ((a + b) / (1 + a * b))^2 := by
    rw [cs_rho, div_pow, div_pow, e1, e2]
    rw [div_le_iff₀ (show (0:ℝ) < 1 + a^2 * b^2 - 2 * r by
        rw [← e2]; exact pow_pos hden 2),
      div_mul_eq_mul_div,
      le_div_iff₀ (show (0:ℝ) < (1 + a * b)^2 by
        nlinarith [mul_nonneg ha0 hb0])]
    nlinarith [mul_nonneg (sub_nonneg.mpr (le_of_lt hx)) (sub_nonneg.mpr (le_of_lt hy)),
      mul_nonneg (show (0:ℝ) ≤ 1 - a^2 by nlinarith) (show (0:ℝ) ≤ 1 - b^2 by nlinarith),
      mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 1 - a^2 by nlinarith)
        (show (0:ℝ) ≤ 1 - b^2 by nlinarith))
        (show (0:ℝ) ≤ r + a * b by linarith),
      sq_nonneg (a - b), sq_nonneg (a + b), ha0, hb0, hx, hy]
  have hnn1 : 0 ≤ cs_rho x y := cs_rho_nonneg x y
  have hnn2 : 0 ≤ (a + b) / (1 + a * b) := by positivity
  have h := abs_le_of_sq_le_sq hsq hnn2
  rwa [abs_of_nonneg hnn1] at h

/-- V 上全纯（分支编码）：每分支参数圆盘上全纯，值在开圆盘内。 -/
def cs_hol_variety (f : (Fin 3 → ℂ) → ℂ) : Prop :=
  (∀ i, DifferentiableOn ℂ (fun t : ℂ => f (t • cs_vecs i)) (Metric.ball 0 1)) ∧
  ∀ z ∈ cs_variety, ‖f z‖ < 1

/-- Ω 上全纯且值在开圆盘内。 -/
def cs_hol_omega (F : (Fin 3 → ℂ) → ℂ) : Prop :=
  DifferentiableOn ℂ F cs_omega ∧ ∀ z ∈ cs_omega, ‖F z‖ < 1

/-- V 的 Carathéodory 伪距离（上确界形式）。 -/
noncomputable def cs_dist_variety (p q : Fin 3 → ℂ) : ℝ :=
  ⨆ f : {f // cs_hol_variety f}, cs_rho (f.1 p) (f.1 q)

/-- Ω 的 Carathéodory 伪距离（上确界形式）。 -/
noncomputable def cs_dist_omega (p q : Fin 3 → ℂ) : ℝ :=
  ⨆ F : {F // cs_hol_omega F}, cs_rho (F.1 p) (F.1 q)

theorem cs_hol_variety_zero : cs_hol_variety 0 := by
  refine ⟨fun i => by simpa using
    (differentiableOn_const (c := (0 : ℂ))), fun z _ => by simp⟩

theorem cs_hol_omega_zero : cs_hol_omega 0 := by
  refine ⟨by simpa using (differentiableOn_const (c := (0 : ℂ))),
    fun z _ => by simp⟩

/-- Ω 上全纯限制到 V 仍全纯（分支）。 -/
theorem cs_hol_variety_of_omega {F : (Fin 3 → ℂ) → ℂ}
    (hF : cs_hol_omega F) : cs_hol_variety F := by
  refine ⟨fun i => ?_, fun z hz => hF.2 z hz.1⟩
  exact hF.1.comp (differentiable_id.smul_const (cs_vecs i)).differentiableOn
    (fun t ht => cs_smul_vecs_mem_omega.mpr
      (by rwa [Metric.mem_ball, dist_zero_right] at ht))

/-- 线性泛函作为 Ω 上全纯函数（值在开圆盘内时）。 -/
theorem cs_hol_omega_functional {ℓ : (Fin 3 → ℂ) →ₗ[ℂ] ℂ}
    (hℓ : ∀ z ∈ cs_body, ‖ℓ z‖ ≤ 1) : cs_hol_omega ℓ := by
  have hcont : Continuous ℓ := LinearMap.continuous_of_finiteDimensional ℓ
  exact ⟨(⟨ℓ, hcont⟩ : (Fin 3 → ℂ) →L[ℂ] ℂ).differentiable.differentiableOn,
    fun z hz => cs_norm_functional_lt hℓ hz⟩

theorem cs_bddAbove_variety (p q : Fin 3 → ℂ) (hp : p ∈ cs_variety)
    (hq : q ∈ cs_variety) :
    BddAbove (Set.range fun f : {f // cs_hol_variety f} =>
      cs_rho (f.1 p) (f.1 q)) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨f, rfl⟩
  exact cs_rho_le_one (f.2.2 p hp) (f.2.2 q hq)

theorem cs_bddAbove_omega (p q : Fin 3 → ℂ) (hp : p ∈ cs_omega)
    (hq : q ∈ cs_omega) :
    BddAbove (Set.range fun F : {F // cs_hol_omega F} =>
      cs_rho (F.1 p) (F.1 q)) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨F, rfl⟩
  exact cs_rho_le_one (F.2.2 p hp) (F.2.2 q hq)

/-- 距离相等（原文主结论一）：p,q∈V 时两上确界相等。 -/
theorem cs_dist_eq {p q : Fin 3 → ℂ} (hp : p ∈ cs_variety)
    (hq : q ∈ cs_variety) : cs_dist_variety p q = cs_dist_omega p q := by
  obtain ⟨i, t, ht, rfl⟩ := cs_mem_variety_iff.mp hp
  obtain ⟨j, s, hs, rfl⟩ := cs_mem_variety_iff.mp hq
  have hpΩ : t • cs_vecs i ∈ cs_omega := cs_smul_vecs_mem_omega.mpr ht
  have hqΩ : s • cs_vecs j ∈ cs_omega := cs_smul_vecs_mem_omega.mpr hs
  have hpV : t • cs_vecs i ∈ cs_variety :=
    cs_mem_variety_iff.mpr ⟨i, t, ht, rfl⟩
  have hqV : s • cs_vecs j ∈ cs_variety :=
    cs_mem_variety_iff.mpr ⟨j, s, hs, rfl⟩
  apply le_antisymm
  · -- V 距离 ≤ Ω 距离：分同分支/异分支给上界，线性泛函在 Ω 上达到
    by_cases hcase : i = j ∨ t = 0 ∨ s = 0
    · -- 同分支（零点可归到任一分支）
      obtain ⟨k, u, v, hu, hv, hpu, hqv⟩ :
          ∃ k u v, ‖u‖ < 1 ∧ ‖v‖ < 1 ∧ t • cs_vecs i = u • cs_vecs k ∧
            s • cs_vecs j = v • cs_vecs k := by
        rcases hcase with rfl | rfl | rfl
        · exact ⟨_, t, s, ht, hs, rfl, rfl⟩
        · exact ⟨j, 0, s, by simp, hs, by simp, rfl⟩
        · exact ⟨i, t, 0, ht, by simp, rfl, by simp⟩
      have hbound : cs_dist_variety (t • cs_vecs i) (s • cs_vecs j)
          ≤ cs_rho u v := by
        have : Nonempty {f // cs_hol_variety f} :=
          ⟨⟨0, cs_hol_variety_zero⟩⟩
        apply ciSup_le
        intro f
        rw [hpu, hqv]
        exact cs_schwarz_pick (f.2.1 k) (fun w hw => by
          rw [Metric.mem_ball, dist_zero_right] at hw
          exact f.2.2 _ (cs_mem_variety_iff.mpr ⟨k, w, hw, rfl⟩)) hu hv
      refine le_trans hbound ?_
      obtain ⟨m, hmk⟩ : ∃ m : Fin 4, m ≠ k := by
        fin_cases k
        · exact ⟨1, by decide⟩
        · exact ⟨0, by decide⟩
        · exact ⟨0, by decide⟩
        · exact ⟨0, by decide⟩
      obtain ⟨ℓ, hℓk, -, hℓB⟩ := cs_exists_functional (Ne.symm hmk) 1 0
      have hℓB' : ∀ z ∈ cs_body, ‖ℓ z‖ ≤ 1 :=
        fun z hz => le_trans (hℓB z hz) (by simp)
      have hle : cs_rho (ℓ (t • cs_vecs i)) (ℓ (s • cs_vecs j))
          ≤ cs_dist_omega (t • cs_vecs i) (s • cs_vecs j) :=
        le_ciSup (cs_bddAbove_omega _ _ hpΩ hqΩ)
          ⟨ℓ, cs_hol_omega_functional hℓB'⟩
      have e : cs_rho (ℓ (t • cs_vecs i)) (ℓ (s • cs_vecs j))
          = cs_rho u v := by
        rw [hpu, hqv, map_smul, map_smul, hℓk]
        simp
      rwa [e] at hle
    · -- 异分支且 t,s ≠ 0
      push_neg at hcase
      obtain ⟨hij, ht0, hs0⟩ := hcase
      set B := (‖t‖ + ‖s‖) / (1 + ‖t‖ * ‖s‖) with hB
      have hbound : cs_dist_variety (t • cs_vecs i) (s • cs_vecs j) ≤ B := by
        have : Nonempty {f // cs_hol_variety f} :=
          ⟨⟨0, cs_hol_variety_zero⟩⟩
        apply ciSup_le
        intro f
        -- 归一化 f(0)=0 后用 Schwarz 与双曲三角不等式
        have hf0 : ‖f.1 0‖ < 1 := f.2.2 0 cs_zero_mem_variety
        have hbranch : ∀ (k : Fin 4) (w : ℂ), ‖w‖ < 1 →
            ‖cs_mob (f.1 0) (f.1 (w • cs_vecs k))‖ ≤ ‖w‖ := by
          intro k w hw
          apply cs_schwarz (g := fun w => cs_mob (f.1 0) (f.1 (w • cs_vecs k)))
          · apply DifferentiableOn.comp (cs_mob_differentiableOn hf0) (f.2.1 k)
            intro w hw
            rw [Metric.mem_ball, dist_zero_right] at hw ⊢
            exact f.2.2 _ (cs_mem_variety_iff.mpr ⟨k, w, hw, rfl⟩)
          · intro w hw
            rw [Metric.mem_ball, dist_zero_right] at hw
            exact le_of_lt (cs_norm_mob_lt hf0
              (f.2.2 _ (cs_mem_variety_iff.mpr ⟨k, w, hw, rfl⟩)))
          · simp [cs_mob_self]
          · exact hw
        have hfp : ‖f.1 (t • cs_vecs i)‖ < 1 := f.2.2 _ hpV
        have hfq : ‖f.1 (s • cs_vecs j)‖ < 1 := f.2.2 _ hqV
        have e : cs_rho (f.1 (t • cs_vecs i)) (f.1 (s • cs_vecs j))
            = cs_rho (cs_mob (f.1 0) (f.1 (t • cs_vecs i)))
                (cs_mob (f.1 0) (f.1 (s • cs_vecs j))) :=
          (cs_rho_mob hf0 hfp hfq).symm
        rw [e]
        refine le_trans (cs_rho_le (cs_norm_mob_lt hf0 hfp)
          (cs_norm_mob_lt hf0 hfq)) ?_
        have h1 := hbranch i t ht
        have h2 := hbranch j s hs
        have hmono : ∀ {a b c d : ℝ}, 0 ≤ a → a ≤ c → 0 ≤ b → b ≤ d →
            c < 1 → d < 1 → (a + b) / (1 + a * b) ≤ (c + d) / (1 + c * d) := by
          intro a b c d ha hac hb hbd hc hd
          rw [div_le_iff₀ (show (0:ℝ) < 1 + a * b by
              nlinarith [mul_nonneg ha hb]), div_mul_eq_mul_div,
            le_div_iff₀ (show (0:ℝ) < 1 + c * d by
              nlinarith [mul_nonneg (le_trans ha hac) (le_trans hb hbd)])]
          nlinarith [mul_nonneg (sub_nonneg.mpr hac)
              (show (0:ℝ) ≤ 1 - b * d by
                nlinarith [mul_le_mul (le_of_lt hd) hbd hb zero_le_one,
                  hb, hd]),
            mul_nonneg (sub_nonneg.mpr hbd)
              (show (0:ℝ) ≤ 1 - a * c by
                nlinarith [mul_le_mul (le_of_lt hc) hac ha zero_le_one,
                  ha, hc])]
        exact hmono (norm_nonneg _) h1 (norm_nonneg _) h2 ht hs
      refine le_trans hbound ?_
      -- 线性泛函达到 B：ℓ(p)=‖t‖，ℓ(q)=-‖s‖
      obtain ⟨ℓ, hℓi, hℓj, hℓB⟩ := cs_exists_functional hij
        ((‖t‖ : ℂ) / t) (-(‖s‖ : ℂ) / s)
      have hnorma : ‖(‖t‖ : ℂ) / t‖ = 1 := by
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (norm_nonneg t)]
        exact div_self (norm_ne_zero_iff.mpr ht0)
      have hnormb : ‖-(‖s‖ : ℂ) / s‖ = 1 := by
        rw [norm_div, norm_neg, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (norm_nonneg s)]
        exact div_self (norm_ne_zero_iff.mpr hs0)
      have hℓB' : ∀ z ∈ cs_body, ‖ℓ z‖ ≤ 1 := fun z hz =>
        le_trans (hℓB z hz) (by rw [hnorma, hnormb]; simp)
      have hle : cs_rho (ℓ (t • cs_vecs i)) (ℓ (s • cs_vecs j))
          ≤ cs_dist_omega (t • cs_vecs i) (s • cs_vecs j) :=
        le_ciSup (cs_bddAbove_omega _ _ hpΩ hqΩ)
          ⟨ℓ, cs_hol_omega_functional hℓB'⟩
      have ep : ℓ (t • cs_vecs i) = (‖t‖ : ℂ) := by
        rw [map_smul, hℓi, smul_eq_mul]
        field_simp
      have eq : ℓ (s • cs_vecs j) = -(‖s‖ : ℂ) := by
        rw [map_smul, hℓj, smul_eq_mul]
        field_simp
      have e : cs_rho (ℓ (t • cs_vecs i)) (ℓ (s • cs_vecs j)) = B := by
        rw [ep, eq, cs_rho, hB]
        have e1 : ‖(‖t‖ : ℂ) - -(‖s‖ : ℂ)‖ = ‖t‖ + ‖s‖ := by
          rw [show ((‖t‖ : ℂ) - -(‖s‖ : ℂ)) = ((‖t‖ + ‖s‖ : ℝ) : ℂ) by
            push_cast; ring, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (by positivity)]
        have e2 : ‖(1 : ℂ) - star (-(‖s‖ : ℂ)) * (‖t‖ : ℂ)‖
            = 1 + ‖t‖ * ‖s‖ := by
          rw [show star (-(‖s‖ : ℂ)) = -(‖s‖ : ℂ) by
            simp [Complex.star_def],
            show ((1 : ℂ) - -(‖s‖ : ℂ) * (‖t‖ : ℂ))
              = ((1 + ‖t‖ * ‖s‖ : ℝ) : ℂ) by push_cast; ring,
            Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (by positivity)]
        rw [e1, e2]
      rwa [e] at hle
  · -- Ω 距离 ≤ V 距离：限制
    have : Nonempty {F // cs_hol_omega F} := ⟨⟨0, cs_hol_omega_zero⟩⟩
    apply ciSup_le
    intro F
    exact le_ciSup (cs_bddAbove_variety _ _ hpV hqV)
      ⟨F.1, cs_hol_variety_of_omega F.2⟩

/-- ω = e^{2πi/3} = -1/2 + (√3/2)i。 -/
noncomputable def cs_w : ℂ := ⟨-1/2, Real.sqrt 3 / 2⟩

theorem cs_w_norm : ‖cs_w‖ = 1 := by
  have h : ‖cs_w‖^2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq]
    simp only [cs_w, Complex.normSq_apply]
    have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 :=
      Real.mul_self_sqrt (by norm_num)
    nlinarith [h3]
  nlinarith [norm_nonneg cs_w]

theorem cs_w_sum : 1 + cs_w + cs_w^2 = 0 := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 :=
    Real.mul_self_sqrt (by norm_num)
  apply Complex.ext <;>
    simp [cs_w, pow_two, Complex.mul_re, Complex.mul_im] <;>
    nlinarith [h3]

theorem cs_w_cube : cs_w^3 = 1 := by
  have h := cs_w_sum
  have : cs_w^3 - 1 = (cs_w - 1) * (1 + cs_w + cs_w^2) := by ring
  rw [h, mul_zero] at this
  exact sub_eq_zero.mp this

/-- L(z) = z₁ + ωz₂ + ω²z₃。 -/
noncomputable def cs_L (z : Fin 3 → ℂ) : ℂ := z 0 + cs_w * z 1 + cs_w^2 * z 2

/-- P(z) = L(z) + z₁z₂。 -/
noncomputable def cs_P (z : Fin 3 → ℂ) : ℂ := cs_L z + z 0 * z 1

theorem cs_P_branch (t : ℂ) :
    cs_P (t • cs_vecs 0) = t ∧ cs_P (t • cs_vecs 1) = cs_w * t ∧
    cs_P (t • cs_vecs 2) = cs_w^2 * t ∧ cs_P (t • cs_vecs 3) = t^2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [cs_P, cs_L, cs_vecs] <;> ring_nf
  · linear_combination (-t) * cs_w_sum

/-- P 在 V 上 sup 范数为 1：处处 <1 且可任意接近 1。 -/
theorem cs_P_sup :
    (∀ z ∈ cs_variety, ‖cs_P z‖ < 1) ∧
    ∀ ε > 0, ∃ z ∈ cs_variety, 1 - ε < ‖cs_P z‖ := by
  constructor
  · intro z hz
    obtain ⟨i, t, ht, rfl⟩ := cs_mem_variety_iff.mp hz
    fin_cases i
    · show ‖cs_P (t • cs_vecs 0)‖ < 1
      rw [(cs_P_branch t).1]; exact ht
    · show ‖cs_P (t • cs_vecs 1)‖ < 1
      rw [(cs_P_branch t).2.1, norm_mul, cs_w_norm, one_mul]; exact ht
    · show ‖cs_P (t • cs_vecs 2)‖ < 1
      rw [(cs_P_branch t).2.2.1, norm_mul, norm_pow, cs_w_norm]
      simpa using ht
    · show ‖cs_P (t • cs_vecs 3)‖ < 1
      rw [(cs_P_branch t).2.2.2, norm_pow]
      nlinarith [norm_nonneg t]
  · intro ε hε
    set t : ℝ := max 0 (1 - ε/2) with ht
    have ht1 : t < 1 := by
      rw [ht]
      apply max_lt (by norm_num)
      linarith
    have ht0 : 0 ≤ t := le_max_left _ _
    refine ⟨(t : ℂ) • cs_vecs 0,
      cs_mem_variety_iff.mpr ⟨0, t, by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht0]
        exact ht1, rfl⟩, ?_⟩
    rw [(cs_P_branch (t : ℂ)).1, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ht0]
    have : 1 - ε/2 ≤ t := le_max_right _ _
    linarith

/-- u_i = ω^{-(i-1)}v_i（i=1,2,3），L(u_i)=1。 -/
noncomputable def cs_u : Fin 3 → (Fin 3 → ℂ) :=
  ![cs_vecs 0, cs_w^2 • cs_vecs 1, cs_w • cs_vecs 2]

/-- Φ(a,b,c) = a u₁ + b u₂ + c u₃。 -/
noncomputable def cs_Phi (a b c : ℂ) : Fin 3 → ℂ :=
  a • cs_u 0 + b • cs_u 1 + c • cs_u 2

theorem cs_Phi_coord (a b c : ℂ) :
    cs_Phi a b c = ![a, cs_w^2 * b, cs_w * c] := by
  funext k
  fin_cases k <;> simp [cs_Phi, cs_u, cs_vecs] <;> ring

theorem cs_L_Phi (a b c : ℂ) : cs_L (cs_Phi a b c) = a + b + c := by
  rw [cs_Phi_coord, cs_L]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons]
  linear_combination (b + c) * cs_w_cube

theorem cs_Phi_mem_omega {a b c : ℂ} (h : ‖a‖ + ‖b‖ + ‖c‖ < 1) :
    cs_Phi a b c ∈ cs_omega := by
  have hrepr := cs_mem_omega_of_repr (c := ![a, cs_w^2 * b, cs_w * c, 0]) (by
    rw [Fin.sum_univ_four]
    simp [norm_mul, norm_pow, cs_w_norm]
    linarith)
  have e : (∑ i, ![a, cs_w^2 * b, cs_w * c, 0] i • cs_vecs i)
      = cs_Phi a b c := by
    rw [Fin.sum_univ_four, cs_Phi_coord]
    funext k
    fin_cases k <;> simp [cs_vecs] <;> ring
  rwa [e] at hrepr

theorem cs_Phi_smul (ζ a b c : ℂ) :
    ζ • cs_Phi a b c = cs_Phi (ζ * a) (ζ * b) (ζ * c) := by
  simp [cs_Phi, smul_add, smul_smul, mul_comm]

/-- 实区间上为零的全纯函数在 1/6 处频繁为零（恒等定理用）。 -/
theorem cs_frequently_of_Ioo {g : ℂ → ℂ}
    (hg : ∀ t : ℝ, t ∈ Set.Ioo (0:ℝ) (1/3) → g t = 0) :
    ∃ᶠ z in 𝓝[≠] ((1/6 : ℝ) : ℂ), g z = 0 := by
  intro hcon
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hcon
  obtain ⟨ε, hε, hεU⟩ := hcon
  set δ := min (ε/2) (1/12) with hδ
  have hδpos : 0 < δ := lt_min (by linarith) (by norm_num)
  have key := hεU (show dist (((1/6 + δ : ℝ)) : ℂ) ((1/6 : ℝ) : ℂ) < ε from ?_)
    (show (((1/6 + δ : ℝ)) : ℂ) ∈ ({((1/6 : ℝ) : ℂ)}ᶜ) from ?_)
  · exact key (hg _ ⟨by linarith, by
      have h1 : δ ≤ 1/12 := min_le_right _ _
      linarith⟩)
  · rw [dist_eq_norm]
    simp only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [show (1/6 + δ - 1/6 : ℝ) = δ by ring, abs_of_pos hδpos]
    have h1 : δ ≤ ε/2 := min_le_left _ _
    linarith
  · simp only [Set.mem_compl_iff, Set.mem_singleton_iff, ne_eq,
      Complex.ofReal_inj]
    intro h
    linarith

/-- 无保范延拓（原文主结论二）：不存在 Ω 上全纯、sup 范数 ≤1、
在 V 上等于 P 的 F。 -/
theorem cs_no_extension :
    ¬ ∃ F : (Fin 3 → ℂ) → ℂ, DifferentiableOn ℂ F cs_omega ∧
      (∀ z ∈ cs_omega, ‖F z‖ ≤ 1) ∧ ∀ z ∈ cs_variety, F z = cs_P z := by
  rintro ⟨F, hFdiff, hFnorm, hFP⟩
  have hF0 : F 0 = 0 := by
    rw [hFP 0 cs_zero_mem_variety]
    simp [cs_P, cs_L]
  have hFdiffAt : DifferentiableAt ℂ F 0 :=
    hFdiff.differentiableAt (isOpen_interior.mem_nhds cs_zero_mem_omega)
  -- 沿分支求导：fderiv F 0 (v_i) = ω^{i-1}（i=1,2,3）
  have hderiv : ∀ (i : Fin 4) (c : ℂ),
      (∀ t : ℂ, ‖t‖ < 1 → F (t • cs_vecs i) = c * t) →
      fderiv ℂ F 0 (cs_vecs i) = c := by
    intro i c hc
    have h1 : HasDerivAt (fun t : ℂ => F (t • cs_vecs i))
        (fderiv ℂ F 0 (cs_vecs i)) 0 := by
      have hg : HasDerivAt
          (⇑(ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (cs_vecs i)))
          (cs_vecs i) 0 := by
        have h := (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
          (cs_vecs i)).hasDerivAt (x := (0 : ℂ))
        simpa using h
      have hF' : HasFDerivAt F (fderiv ℂ F 0)
          ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (cs_vecs i)) 0) := by
        simpa using hFdiffAt.hasFDerivAt
      have hcomp := hF'.comp_hasDerivAt 0 hg
      convert hcomp using 1
      funext t
      simp
    have h2 : deriv (fun t : ℂ => F (t • cs_vecs i)) 0 = c := by
      have hev : (fun t => F (t • cs_vecs i)) =ᶠ[𝓝 0] (fun t => c * t) := by
        filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with t ht
        rw [Metric.mem_ball, dist_zero_right] at ht
        exact hc t ht
      rw [hev.deriv_eq]
      simp [deriv_const_mul_field]
    rw [h1.deriv] at h2
    exact h2
  have hd0 : fderiv ℂ F 0 (cs_vecs 0) = 1 := by
    apply hderiv
    intro t ht
    rw [hFP _ (cs_mem_variety_iff.mpr ⟨0, t, ht, rfl⟩), (cs_P_branch t).1]
    ring
  have hd1 : fderiv ℂ F 0 (cs_vecs 1) = cs_w := by
    apply hderiv
    intro t ht
    rw [hFP _ (cs_mem_variety_iff.mpr ⟨1, t, ht, rfl⟩), (cs_P_branch t).2.1]
  have hd2 : fderiv ℂ F 0 (cs_vecs 2) = cs_w^2 := by
    apply hderiv
    intro t ht
    rw [hFP _ (cs_mem_variety_iff.mpr ⟨2, t, ht, rfl⟩), (cs_P_branch t).2.2.1]
  have hfderiv : ∀ z : Fin 3 → ℂ, fderiv ℂ F 0 z = cs_L z := by
    intro z
    have hz : z = z 0 • cs_vecs 0 + z 1 • cs_vecs 1 + z 2 • cs_vecs 2 := by
      funext k
      fin_cases k <;> simp [cs_vecs]
    rw [hz]
    simp only [map_add, map_smul, hd0, hd1, hd2, smul_eq_mul]
    rw [cs_L]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    simp [cs_vecs]
    ring
  -- Schwarz 等号：实单形方向上 F(ζw)=ζ
  have hsimplex : ∀ α : Fin 3 → ℝ, (∀ i, 0 < α i) → (∑ i, α i) = 1 →
      ∀ ζ : ℂ, ‖ζ‖ < 1 →
      F (ζ • cs_Phi (α 0) (α 1) (α 2)) = ζ := by
    intro α hαpos hαsum ζ hζ
    set wvec := cs_Phi (α 0) (α 1) (α 2) with hwvec
    set g : ℂ → ℂ := fun ζ => F (ζ • wvec) with hg
    have hmem : ∀ ζ : ℂ, ‖ζ‖ < 1 → ζ • wvec ∈ cs_omega := by
      intro ζ hζ
      rw [hwvec, cs_Phi_smul]
      apply cs_Phi_mem_omega
      rw [Fin.sum_univ_three] at hαsum
      have e : ‖ζ * (α 0 : ℂ)‖ + ‖ζ * (α 1 : ℂ)‖ + ‖ζ * (α 2 : ℂ)‖
          = ‖ζ‖ := by
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_real,
          Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos (hαpos 0), abs_of_pos (hαpos 1), abs_of_pos (hαpos 2)]
        have : ‖ζ‖ * α 0 + ‖ζ‖ * α 1 + ‖ζ‖ * α 2
            = ‖ζ‖ * (α 0 + α 1 + α 2) := by ring
        rw [this, hαsum, mul_one]
      rwa [e]
    have hgdiff : DifferentiableOn ℂ g (Metric.ball 0 1) := by
      apply DifferentiableOn.comp hFdiff
      · exact (differentiable_id.smul_const wvec).differentiableOn
      · intro ζ hζ
        rw [Metric.mem_ball, dist_zero_right] at hζ
        exact hmem ζ hζ
    have hg0 : g 0 = 0 := by simp [hg, hF0]
    have hderivg : deriv g 0 = 1 := by
      have hg' : HasDerivAt
          (⇑(ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) wvec)) wvec 0 := by
        have h := (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
          wvec).hasDerivAt (x := (0 : ℂ))
        simpa using h
      have hF' : HasFDerivAt F (fderiv ℂ F 0)
          ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) wvec) 0) := by
        simpa using hFdiffAt.hasFDerivAt
      have h1 := hF'.comp_hasDerivAt 0 hg'
      have hderiv_eq : deriv g 0 = fderiv ℂ F 0 wvec := by
        rw [hg]
        have h2 : deriv (F ∘ ⇑(ContinuousLinearMap.smulRight
            (1 : ℂ →L[ℂ] ℂ) wvec)) 0 = fderiv ℂ F 0 wvec := h1.deriv
        convert h2 using 2
        funext ζ
        simp
      rw [hderiv_eq, hfderiv, hwvec, cs_L_Phi]
      rw [Fin.sum_univ_three] at hαsum
      have : ((α 0 : ℂ) + α 1 + α 2) = 1 := by
        rw [← Complex.ofReal_add, ← Complex.ofReal_add, hαsum]
        simp
      exact this
    have hmaps : Set.MapsTo g (Metric.ball 0 1) (Metric.closedBall (g 0) 1) := by
      intro ζ hζ
      rw [Metric.mem_ball, dist_zero_right] at hζ
      rw [hg0, Metric.mem_closedBall, dist_zero_right]
      exact hFnorm _ (hmem ζ hζ)
    have heq := Complex.affine_of_mapsTo_ball_of_norm_dslope_eq_div
      hgdiff hmaps (Metric.mem_ball_self one_pos)
      (z₀ := 0) (by simp only [dslope_same, hderivg, norm_one, div_one])
    have hthis := heq (show ζ ∈ Metric.ball (0 : ℂ) 1 by
      rwa [Metric.mem_ball, dist_zero_right])
    rw [hg0, dslope_same, hderivg] at hthis
    simpa [hg] using hthis
  -- H(a,b,c) = F(Φ(a,b,c)) - (a+b+c)，实盒上为零
  set H : ℂ → ℂ → ℂ → ℂ := fun a b c => F (cs_Phi a b c) - (a + b + c) with hH
  have hHbox : ∀ t0 t1 t2 : ℝ, t0 ∈ Set.Ioo 0 (1/3) → t1 ∈ Set.Ioo 0 (1/3) →
      t2 ∈ Set.Ioo 0 (1/3) → H t0 t1 t2 = 0 := by
    intro t0 t1 t2 h0 h1 h2
    set s := t0 + t1 + t2 with hs
    have hspos : 0 < s := by linarith [h0.1, h1.1, h2.1]
    have hs1 : s < 1 := by linarith [h0.2, h1.2, h2.2]
    have hα : ∀ i, 0 < ![t0/s, t1/s, t2/s] i := by
      intro i
      fin_cases i
      · simp only [Matrix.cons_val_zero]
        exact div_pos h0.1 hspos
      · simp only [Matrix.cons_val_one, Matrix.head_cons]
        exact div_pos h1.1 hspos
      · simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
        exact div_pos h2.1 hspos
    have hαsum : (∑ i, ![t0/s, t1/s, t2/s] i) = 1 := by
      rw [Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_two, Matrix.tail_cons]
      field_simp
      ring
    have hF := hsimplex ![t0/s, t1/s, t2/s] hα hαsum (s : ℂ) (by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hspos]
      exact hs1)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons] at hF
    have e : (s : ℂ) • cs_Phi ((t0/s : ℝ) : ℂ) ((t1/s : ℝ) : ℂ)
        ((t2/s : ℝ) : ℂ) = cs_Phi (t0 : ℂ) (t1 : ℂ) (t2 : ℂ) := by
      rw [cs_Phi_smul]
      congr 1 <;> push_cast <;>
        field_simp [Complex.ofReal_ne_zero.mpr hspos.ne']
    rw [e] at hF
    simp only [hH]
    rw [hF]
    have hseq : (s : ℂ) = (t0 : ℂ) + t1 + t2 := by
      rw [hs]; push_cast; ring
    rw [hseq]
    ring
  -- 切片恒等定理：逐坐标从实盒延拓到 (-1/4, -ω/4, -ω²/4)
  have hslice : ∀ (g : ℂ → ℂ) (r : ℝ), (1/6 : ℝ) < r →
      DifferentiableOn ℂ g (Metric.ball 0 r) →
      (∀ t : ℝ, t ∈ Set.Ioo 0 (1/3) → g t = 0) →
      ∀ z ∈ Metric.ball (0 : ℂ) r, g z = 0 := by
    intro g r hr hgdiff hgzero z hz
    have h := AnalyticOnNhd.eqOn_zero_of_preconnected_of_frequently_eq_zero
      (hgdiff.analyticOnNhd isOpen_ball) (convex_ball 0 r).isPreconnected
      (z₀ := ((1/6 : ℝ) : ℂ))
      (by
        rw [Metric.mem_ball, dist_zero_right]
        have hnorm : ‖((1/6 : ℝ) : ℂ)‖ = 1/6 := by
          rw [Complex.norm_real, Real.norm_eq_abs]
          norm_num
        rw [hnorm]
        exact hr)
      (cs_frequently_of_Ioo hgzero)
    exact h hz
  have hPhi_diff : ∀ (b c : ℂ) (r : ℝ),
      (∀ a ∈ Metric.ball (0 : ℂ) r, ‖a‖ + ‖b‖ + ‖c‖ < 1) →
      DifferentiableOn ℂ (fun a => H a b c) (Metric.ball 0 r) := by
    intro b c r hr
    apply DifferentiableOn.sub
    · apply DifferentiableOn.comp hFdiff _ (fun a ha =>
        cs_Phi_mem_omega (hr a ha))
      have : Differentiable ℂ (fun a : ℂ => cs_Phi a b c) := by
        show Differentiable ℂ (fun a : ℂ =>
          a • cs_u 0 + b • cs_u 1 + c • cs_u 2)
        fun_prop
      exact this.differentiableOn
    · fun_prop
  have hPhi_diff' : ∀ (a c : ℂ) (r : ℝ),
      (∀ b ∈ Metric.ball (0 : ℂ) r, ‖a‖ + ‖b‖ + ‖c‖ < 1) →
      DifferentiableOn ℂ (fun b => H a b c) (Metric.ball 0 r) := by
    intro a c r hr
    apply DifferentiableOn.sub
    · apply DifferentiableOn.comp hFdiff _ (fun b hb =>
        cs_Phi_mem_omega (hr b hb))
      have : Differentiable ℂ (fun b : ℂ => cs_Phi a b c) := by
        show Differentiable ℂ (fun b : ℂ =>
          a • cs_u 0 + b • cs_u 1 + c • cs_u 2)
        fun_prop
      exact this.differentiableOn
    · fun_prop
  have hPhi_diff'' : ∀ (a b : ℂ) (r : ℝ),
      (∀ c ∈ Metric.ball (0 : ℂ) r, ‖a‖ + ‖b‖ + ‖c‖ < 1) →
      DifferentiableOn ℂ (fun c => H a b c) (Metric.ball 0 r) := by
    intro a b r hr
    apply DifferentiableOn.sub
    · apply DifferentiableOn.comp hFdiff _ (fun c hc =>
        cs_Phi_mem_omega (hr c hc))
      have : Differentiable ℂ (fun c : ℂ => cs_Phi a b c) := by
        show Differentiable ℂ (fun c : ℂ =>
          a • cs_u 0 + b • cs_u 1 + c • cs_u 2)
        fun_prop
      exact this.differentiableOn
    · fun_prop
  -- 第一步：b,c 实
  have step1 : ∀ (b c : ℝ), b ∈ Set.Ioo 0 (1/3) → c ∈ Set.Ioo 0 (1/3) →
      ∀ a : ℂ, ‖a‖ < 1 - b - c → H a b c = 0 := by
    intro b c hb hc a ha
    apply hslice (fun a => H a b c) (1 - b - c) (by linarith [hb.2, hc.2])
    · apply hPhi_diff
      intro x hx
      rw [Metric.mem_ball, dist_zero_right] at hx
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb.1,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc.1]
      linarith
    · intro t ht
      exact hHbox t b c ht hb hc
    · rwa [Metric.mem_ball, dist_zero_right]
  -- 第二步：c 实，‖a‖ ≤ 1/4
  have step2 : ∀ (c : ℝ), c ∈ Set.Ioo 0 (1/3) → ∀ a b : ℂ, ‖a‖ ≤ 1/4 →
      ‖b‖ < 1 - ‖a‖ - c → H a b c = 0 := by
    intro c hc a b ha hb
    apply hslice (fun b => H a b c) (1 - ‖a‖ - c) (by linarith [hc.2])
    · apply hPhi_diff'
      intro x hx
      rw [Metric.mem_ball, dist_zero_right] at hx
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc.1]
      linarith
    · intro t ht
      apply step1 t c ht hc
      linarith [ht.2, hc.2]
    · rwa [Metric.mem_ball, dist_zero_right]
  -- 第三步：目标点
  have htarget : H (-1/4) (-cs_w/4) (-cs_w^2/4) = 0 := by
    apply hslice (fun c => H (-1/4) (-cs_w/4) c) (1/2) (by norm_num)
    · apply hPhi_diff''
      intro x hx
      rw [Metric.mem_ball, dist_zero_right] at hx
      have e1 : ‖(-1/4 : ℂ)‖ = 1/4 := by norm_num
      have e2 : ‖(-cs_w/4 : ℂ)‖ = 1/4 := by
        rw [norm_div, norm_neg, cs_w_norm]
        norm_num
      rw [e1, e2]
      linarith
    · intro t ht
      apply step2 t ht
      · norm_num
      · have e1 : ‖(-1/4 : ℂ)‖ = 1/4 := by norm_num
        have e2 : ‖(-cs_w/4 : ℂ)‖ = 1/4 := by
          rw [norm_div, norm_neg, cs_w_norm]
          norm_num
        rw [e1, e2]
        linarith [ht.2]
    · rw [Metric.mem_ball, dist_zero_right, norm_div, norm_neg, norm_pow,
        cs_w_norm]
      norm_num
  -- 但该点 Φ 值是 (1/4)v₄，H = 1/16 ≠ 0
  have hPhi_target : cs_Phi (-1/4) (-cs_w/4) (-cs_w^2/4)
      = (1/4 : ℂ) • cs_vecs 3 := by
    rw [cs_Phi_coord]
    funext k
    fin_cases k
    · simp [cs_vecs]
      norm_num
    · simp [cs_vecs]
      linear_combination (-(1/4 : ℂ)) * cs_w_cube
    · simp [cs_vecs]
      linear_combination (-(1/4 : ℂ)) * cs_w_cube
  have hHval : H (-1/4) (-cs_w/4) (-cs_w^2/4) = 1/16 := by
    simp only [hH]
    rw [hPhi_target,
      hFP _ (cs_mem_variety_iff.mpr ⟨3, 1/4, by norm_num, rfl⟩),
      (cs_P_branch (1/4 : ℂ)).2.2.2]
    have : (-1/4 : ℂ) + (-cs_w/4) + (-cs_w^2/4) = 0 := by
      linear_combination (-(1/4 : ℂ)) * cs_w_sum
    rw [this]
    norm_num
  rw [htarget] at hHval
  norm_num at hHval

/-- 整题主定理打包：距离相等 + P 的 sup 范数 1 + 无保范延拓。 -/
theorem cs_main :
    (∀ p ∈ cs_variety, ∀ q ∈ cs_variety,
      cs_dist_variety p q = cs_dist_omega p q) ∧
    (∀ z ∈ cs_variety, ‖cs_P z‖ < 1) ∧
    (∀ ε > 0, ∃ z ∈ cs_variety, 1 - ε < ‖cs_P z‖) ∧
    ¬ ∃ F : (Fin 3 → ℂ) → ℂ, DifferentiableOn ℂ F cs_omega ∧
      (∀ z ∈ cs_omega, ‖F z‖ ≤ 1) ∧ ∀ z ∈ cs_variety, F z = cs_P z :=
  ⟨fun p hp q hq => cs_dist_eq hp hq, cs_P_sup.1, cs_P_sup.2,
    cs_no_extension⟩

end Cs
