/-
形式化范围：convex-cap-cover 单元 UnboundedSmoothCaps.md 的三个完整子结果。
原文在 R³ 中构造光滑凸体，使每个凸帽至多含 N 个标记中的 3 个，从而帽数无一致上界。
此处形式化其中可独立陈述、纸面证明完整的部分：
  1. §2 支撑方向唯一性估计：方向 n_i(s)=(lam s_i, s) 在 p_i=(s_i, ε f_i) 处严格大于
     在任一其他 p_j 与任一 q_j^±=((1-η)s_j, ±ε) 处的值，故该方向唯一支撑于 p_i。
     环境弱化为任意实内积空间 E（原文 R²）与 E×ℝ（原文 R³），参数只保留证明真正用到的
     两条不等式 ε/2<lamΔ、5ε/4<lamη（原文 lam=1/5、ε=η/10、η<Δ/100 蕴含之，见推论）。
  2. §3 情形 I 的计数步：若任意四个不同标记中必有一个的值 ≤ 最大值-g（原文由四点不共面
     及紧性得的间隙），则值 ≥ 最大值-g/4 的标记至多 3 个。
  3. 结论计数：每帽至多 3 个标记的覆盖，帽数 m 满足 N≤3m。
未做：§1 投影障碍（silhouette 论证）、§2 光滑化 K_δ 的构造与 Hausdorff 收敛、
§3 情形 II 的圆弧计数、generic 高度 f_i 的存在性。
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

open Finset
open scoped InnerProductSpace

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- E×ℝ 上的点积：原文 R³ 点积按水平/竖直分量拆开。 -/
def ccc_dot (a : E) (t : ℝ) (x : E × ℝ) : ℝ := ⟪a, x.1⟫_ℝ + t * x.2

/-- 竖直项估计：|t|≤1、|u|≤1/4 时 |t·(εu)|≤ε/4（ε≥0）。 -/
theorem ccc_vert_abs_le {ε t u : ℝ} (hε : 0 ≤ ε) (ht : |t| ≤ 1) (hu : |u| ≤ 1 / 4) :
    |t * (ε * u)| ≤ ε / 4 := by
  rw [abs_mul, abs_mul, abs_of_nonneg hε]
  exact (mul_le_mul ht (mul_le_mul_of_nonneg_left hu hε)
    (by positivity) (by norm_num)).trans_eq (by ring)

section Support

variable {s : ι → E} {f : ι → ℝ} {ε η lam Δ t : ℝ} {i j : ι}

/-- §2 估计一：方向 (lam s_i, t) 在 p_i 处严格大于在 p_j 处（j 与 i 的分离由
    s_i·s_j≤1-Δ 编码）。水平优势 lam(1-s_i·s_j)≥lamΔ，竖直劣势至多 ε/2。 -/
theorem ccc_dot_p_lt (hi : ‖s i‖ = 1) (hij : ⟪s i, s j⟫_ℝ ≤ 1 - Δ)
    (hf : ∀ k, |f k| ≤ 1 / 4) (ht : |t| ≤ 1) (hε : 0 ≤ ε) (hlam : 0 < lam)
    (hΔ : ε / 2 < lam * Δ) :
    ccc_dot (lam • s i) t (s j, ε * f j) < ccc_dot (lam • s i) t (s i, ε * f i) := by
  have h1 : ⟪lam • s i, s i⟫_ℝ = lam := by
    rw [inner_smul_left, real_inner_self_eq_norm_sq, hi]; simp
  have h2 : ⟪lam • s i, s j⟫_ℝ ≤ lam * (1 - Δ) := by
    rw [inner_smul_left]; exact mul_le_mul_of_nonneg_left hij hlam.le
  have h3 : t * (ε * f j) ≤ ε / 4 := (abs_le.mp (ccc_vert_abs_le hε ht (hf j))).2
  have h5 : -(ε / 4) ≤ t * (ε * f i) := (abs_le.mp (ccc_vert_abs_le hε ht (hf i))).1
  unfold ccc_dot
  linarith

/-- §2 估计二：方向 (lam s_i, t) 在 p_i 处严格大于在 q_j^±=((1-η)s_j, ±ε) 处。
    水平优势至少 lamη，竖直劣势至多 5ε/4。 -/
theorem ccc_dot_q_lt (hi : ‖s i‖ = 1) (hj : ‖s j‖ = 1) (hη : η ≤ 1)
    (hf : ∀ k, |f k| ≤ 1 / 4) (ht : |t| ≤ 1) (hε : 0 ≤ ε) (hlam : 0 < lam)
    (hΔ : 5 * ε / 4 < lam * η) (σ : ℝ) (hσ : |σ| ≤ ε) :
    ccc_dot (lam • s i) t ((1 - η) • s j, σ) < ccc_dot (lam • s i) t (s i, ε * f i) := by
  have h1 : ⟪lam • s i, s i⟫_ℝ = lam := by
    rw [inner_smul_left, real_inner_self_eq_norm_sq, hi]; simp
  have h2 : ⟪lam • s i, (1 - η) • s j⟫_ℝ ≤ lam * (1 - η) := by
    rw [inner_smul_left, inner_smul_right]
    have hcs : ⟪s i, s j⟫_ℝ ≤ 1 := by
      have := real_inner_le_norm (s i) (s j)
      rwa [hi, hj, mul_one] at this
    have h3 : (1 - η) * ⟪s i, s j⟫_ℝ ≤ 1 - η :=
      mul_le_of_le_one_right (by linarith) hcs
    exact mul_le_mul_of_nonneg_left h3 hlam.le
  have h3 : t * σ ≤ ε := by
    have h4 : |t * σ| ≤ ε := by
      rw [abs_mul]
      calc |t| * |σ| ≤ 1 * ε :=
            mul_le_mul ht hσ (abs_nonneg σ) (by norm_num)
        _ = ε := one_mul ε
    exact (abs_le.mp h4).2
  have h5 : -(ε / 4) ≤ t * (ε * f i) := (abs_le.mp (ccc_vert_abs_le hε ht (hf i))).1
  unfold ccc_dot
  linarith

/-- 原文参数 lam=1/5、ε=η/10、0<η<Δ/100 蕴含两条估计所需的不等式。 -/
theorem ccc_paper_params {η Δ : ℝ} (hη : 0 < η) (hΔ : η < Δ / 100) :
    (η / 10) / 2 < (1 / 5 : ℝ) * Δ ∧ 5 * (η / 10) / 4 < (1 / 5 : ℝ) * η := by
  constructor <;> linarith

end Support

/-- §3 情形 I 计数：任意四不同标记中必有一值 ≤M-g（g>0），
    则值 ≥M-g/4 的标记至多 3 个。 -/
theorem ccc_card_le_three [DecidableEq ι] {a : ι → ℝ} {M g : ℝ} (hg : 0 < g)
    (hgap : ∀ i j k l : ι, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      a i ≤ M - g ∨ a j ≤ M - g ∨ a k ≤ M - g ∨ a l ≤ M - g)
    (T : Finset ι) (hT : ∀ i ∈ T, M - g / 4 ≤ a i) : T.card ≤ 3 := by
  by_contra h
  push Not at h
  obtain ⟨S, hST, hS⟩ := Finset.exists_subset_card_eq (show 4 ≤ T.card by omega)
  rw [Finset.card_eq_four] at hS
  obtain ⟨i, j, k, l, hij, hik, hil, hjk, hjl, hkl, hSeq⟩ := hS
  have hi := hT i (hST (hSeq.symm ▸ by simp))
  have hj := hT j (hST (hSeq.symm ▸ by simp))
  have hk := hT k (hST (hSeq.symm ▸ by simp))
  have hl := hT l (hST (hSeq.symm ▸ by simp))
  rcases hgap i j k l hij hik hil hjk hjl hkl with h' | h' | h' | h' <;> linarith

/-- 结论计数：有限标记集被一族集合覆盖、每集至多 3 个标记，
    则标记数 ≤ 3 × 集合数（原文帽数 ≥⌈N/3⌉）。 -/
theorem ccc_cover_bound [Fintype ι] [DecidableEq ι] (𝒞 : Finset (Finset ι))
    (hcov : ∀ i : ι, ∃ C ∈ 𝒞, i ∈ C) (hcard : ∀ C ∈ 𝒞, C.card ≤ 3) :
    Fintype.card ι ≤ 3 * 𝒞.card := by
  have h1 : (univ : Finset ι) ⊆ 𝒞.biUnion id := by
    intro i _
    obtain ⟨C, hC, hi⟩ := hcov i
    exact Finset.mem_biUnion.mpr ⟨C, hC, by simpa using hi⟩
  calc Fintype.card ι = univ.card := (Finset.card_univ).symm
    _ ≤ (𝒞.biUnion id).card := Finset.card_le_card h1
    _ ≤ ∑ C ∈ 𝒞, C.card := Finset.card_biUnion_le
    _ ≤ 𝒞.card • 3 := Finset.sum_le_card_nsmul 𝒞 (fun C => C.card) 3 hcard
    _ = 3 * 𝒞.card := by rw [smul_eq_mul, mul_comm]
