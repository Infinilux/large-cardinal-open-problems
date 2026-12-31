import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.BigOperators.Field

/-!
# 圈图 Lie 代数总 Betti 数的转移矩阵贡献

原文：`adjacent-math/granular-graph-lie-homology/paper/CycleTotalBettiFormula.md`
（Hanlon–Moon–Park, arXiv:2612.37901 的补充公式）。

形式化范围：原文中只含符号 `A₁, A₂` 的词（即 `{1,2}` 词）的转移矩阵贡献。
转移矩阵 `A = A₁ = [[-1,-1],[1,0]]`，`A₂ = A²`；证明 `A³ = I`，于是
`tr A^k` 在 `3 ∣ k` 时为 `2`、否则为 `-1`。长度 `n` 的 `{1,2}` 词按指数和
`Σεᵢ` 模 `3` 分类：指数和被 `3` 整除的词数 `N₀` 由三次单位根滤子给出
`N₀ = (2^n + 2(-1)^n)/3`，其余词贡献 `|tr| = 1`，故
`∑_ε |tr A^{Σεᵢ}| = 2^n + N₀ = (4·2^n + 2(-1)^n)/3`。
证明完全按原文路线：`A³ = I` 加单位根滤子，无旁路计数。

未做：含投影符号 `A₀, A₃` 的词的贡献（`B(t)` 生成函数与特征值部分）、
圈的 granular 性、Euler 特征与同调维数的等同，即总公式
`dim H_*(L_{C_n}) = 2^n L_n + (2^n - 4(-1)^n)/3` 本身未形式化。
-/

namespace Gtm

/-- 转移矩阵 `A = A₁`（行、列指标为相邻边比特 `0, 1`）。 -/
def gtm_A : Matrix (Fin 2) (Fin 2) ℤ := !![-1, -1; 1, 0]

/-- `A₂ = A² = [[0,1],[-1,-1]]`。 -/
theorem gtm_A_sq : gtm_A ^ 2 = !![0, 1; -1, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gtm_A, pow_two, Matrix.mul_apply, Fin.sum_univ_two]

/-- 原文关键恒等式：`A³ = I`（故 `A₂ = A² = A⁻¹`）。 -/
theorem gtm_A_cube : gtm_A ^ 3 = 1 := by
  rw [pow_succ, gtm_A_sq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gtm_A, Matrix.mul_apply, Fin.sum_univ_two]

/-- 迹只依赖指数模 `3`：`3 ∣ k` 时 `tr A^k = 2`，否则 `tr A^k = -1`。
这是原文「`{1,2}` 词的迹在指数和模 `3` 为零时为 `2`、否则为 `-1`」的来源。 -/
theorem gtm_tr_pow (k : ℕ) : (gtm_A ^ k).trace = if 3 ∣ k then 2 else -1 := by
  obtain ⟨q, r, hr, hk⟩ : ∃ q r, r < 3 ∧ k = 3 * q + r :=
    ⟨k / 3, k % 3, Nat.mod_lt k (by norm_num), by omega⟩
  have hA : gtm_A ^ k = gtm_A ^ r := by
    rw [hk, pow_add, pow_mul, gtm_A_cube, one_pow, one_mul]
  have h3 : (3 ∣ k) ↔ r = 0 := by omega
  rw [hA]
  interval_cases r
  · simp [h3, Matrix.trace, Matrix.diag]
  · simp [h3, gtm_A, Matrix.trace, Matrix.diag]
  · rw [gtm_A_sq]
    simp [h3, Matrix.trace, Fin.sum_univ_two, Matrix.diag]

/-- 特征和：对任意 `z`，长度 `n` 的 `{1,2}` 词（`ε i = false` 记指数 `1`，
`ε i = true` 记指数 `2`）满足 `∑_ε z^{Σεᵢ} = (z + z²)^n`。
这是单位根滤子中内层和的分解：每位独立贡献因子 `z + z²`。 -/
theorem gtm_char_sum (z : ℂ) : ∀ n : ℕ,
    ∑ ε : Fin n → Bool, z ^ (∑ i, if ε i then 2 else 1) = (z + z ^ 2) ^ n := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Fintype.sum_equiv (Fin.consEquiv (fun _ => Bool))
      (fun p : Bool × (Fin n → Bool) =>
        z ^ (∑ i, if (Fin.cons (α := fun _ : Fin (n + 1) => Bool) p.1 p.2 i : Bool)
          then 2 else 1))
      (fun ε : Fin (n + 1) → Bool => z ^ (∑ i, if ε i then 2 else 1))
      (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    have hS : ∀ (b : Bool) (ε : Fin n → Bool),
        (∑ i, if (Fin.cons (α := fun _ : Fin (n + 1) => Bool) b ε i : Bool) then 2 else 1)
          = (if b then 2 else 1) + ∑ i, if ε i then 2 else 1 := by
      intro b ε
      rw [Fin.sum_univ_succ]
      simp
    simp_rw [hS, pow_add, ← Finset.mul_sum, ih]
    rw [Fintype.sum_bool]
    simp [pow_succ]
    ring

/-- 单位根滤子计数：指数和被 `3` 整除的长度 `n` 的 `{1,2}` 词数
`N₀ = (2^n + 2(-1)^n)/3`。按原文用三次单位根滤子：
`N₀ = (1/3)∑_ε (1 + ω^{Σεᵢ} + ω^{2Σεᵢ})`，内层和由 `gtm_char_sum`
及 `ω + ω² = -1` 给出 `2^n + 2(-1)^n`。 -/
theorem gtm_count_zero (n : ℕ) :
    3 * ((Finset.univ.filter
      (fun ε : Fin n → Bool => 3 ∣ ∑ i, if ε i then 2 else 1)).card : ℤ)
      = 2 ^ n + 2 * (-1) ^ n := by
  -- 取本原三次单位根 `ω`，只用 `ω³ = 1`、`ω ≠ 1` 两条最弱性质。
  obtain ⟨ω, hω⟩ : ∃ ω : ℂ, IsPrimitiveRoot ω 3 :=
    ⟨_, Complex.isPrimitiveRoot_exp_of_coprime 1 3 (by norm_num) (by norm_num)⟩
  have hω3 : ω ^ 3 = 1 := hω.pow_eq_one
  have hω1 : ω ≠ 1 := hω.ne_one (by norm_num)
  have hωsum : ω + ω ^ 2 = -1 := by
    have h : (ω - 1) * (ω ^ 2 + ω + 1) = 0 := by
      have : (ω - 1) * (ω ^ 2 + ω + 1) = ω ^ 3 - 1 := by ring
      rw [this, hω3, sub_self]
    rcases mul_eq_zero.mp h with h' | h'
    · exact absurd (sub_eq_zero.mp h') hω1
    · linear_combination h'
  -- 滤子指示函数：`(1 + ω^k + ω^{2k})/3` 恰为 `3 ∣ k` 的指示函数。
  have hind : ∀ k : ℕ, (if 3 ∣ k then (1 : ℂ) else 0)
      = (1 + ω ^ k + ω ^ (2 * k)) / 3 := by
    intro k
    by_cases hk : 3 ∣ k
    · obtain ⟨q, rfl⟩ := hk
      have e1 : ω ^ (3 * q) = 1 := by rw [pow_mul, hω3, one_pow]
      have e2 : ω ^ (2 * (3 * q)) = 1 := by
        rw [show 2 * (3 * q) = 3 * (2 * q) by ring, pow_mul, hω3, one_pow]
      rw [ite_eq_left (dvd_mul_right 3 q), e1, e2]
      norm_num
    · have hζ : ω ^ k ≠ 1 := by
        rwa [Ne, hω.pow_eq_one_iff_dvd]
      have hζ3 : (ω ^ k) ^ 3 = 1 := by rw [← pow_mul, mul_comm, pow_mul, hω3, one_pow]
      have hsum : 1 + ω ^ k + (ω ^ k) ^ 2 = 0 := by
        have h : (ω ^ k - 1) * (1 + ω ^ k + (ω ^ k) ^ 2) = 0 := by
          have : (ω ^ k - 1) * (1 + ω ^ k + (ω ^ k) ^ 2) = (ω ^ k) ^ 3 - 1 := by ring
          rw [this, hζ3, sub_self]
        rcases mul_eq_zero.mp h with h' | h'
        · exact absurd (sub_eq_zero.mp h') hζ
        · exact h'
      have e2 : ω ^ (2 * k) = (ω ^ k) ^ 2 := by rw [pow_mul']
      simp [hk, e2, hsum]
  -- 对全部词求和，逐项用特征和。
  have hsum : ((Finset.univ.filter
        (fun ε : Fin n → Bool => 3 ∣ ∑ i, if ε i then 2 else 1)).card : ℂ)
      = (2 ^ n + 2 * (-1) ^ n) / 3 := by
    have hcard : ((Finset.univ.filter
          (fun ε : Fin n → Bool => 3 ∣ ∑ i, if ε i then 2 else 1)).card : ℂ)
        = ∑ ε : Fin n → Bool, (if 3 ∣ ∑ i, if ε i then 2 else 1 then (1 : ℂ) else 0) := by
      rw [Finset.sum_boole]
    rw [hcard]
    simp_rw [hind]
    rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_add_distrib]
    have h1 : ∑ _ε : Fin n → Bool, (1 : ℂ) = 2 ^ n := by
      simp [Finset.sum_const]
    have h2 : ∑ ε : Fin n → Bool, ω ^ (∑ i, if ε i then 2 else 1) = (-1) ^ n := by
      rw [gtm_char_sum, hωsum]
    have h3 : ∑ ε : Fin n → Bool, ω ^ (2 * ∑ i, if ε i then 2 else 1) = (-1) ^ n := by
      have e : ∀ ε : Fin n → Bool,
          ω ^ (2 * ∑ i, if ε i then 2 else 1) = (ω ^ 2) ^ (∑ i, if ε i then 2 else 1) :=
        fun ε => pow_mul ω 2 _
      simp_rw [e, gtm_char_sum]
      have e2 : ω ^ 2 + (ω ^ 2) ^ 2 = -1 := by
        have : (ω ^ 2) ^ 2 = ω := by
          rw [← pow_mul, show 2 * 2 = 3 + 1 by norm_num, pow_add, hω3, one_mul, pow_one]
        rw [this]
        linear_combination hωsum
      rw [e2]
    rw [h1, h2, h3]
    ring
  -- 回到整数等式。
  have h := congrArg (fun x : ℂ => 3 * x) hsum
  rw [mul_div_cancel₀ _ (by norm_num : (3 : ℂ) ≠ 0)] at h
  have h' : ((3 * ((Finset.univ.filter
        (fun ε : Fin n → Bool => 3 ∣ ∑ i, if ε i then 2 else 1)).card : ℤ) : ℤ) : ℂ)
      = ((2 ^ n + 2 * (-1) ^ n : ℤ) : ℂ) := by
    exact_mod_cast h
  exact_mod_cast h'

/-- 主定理（原文 `{1,2}` 词贡献）：长度 `n` 的全部 `{1,2}` 词满足
`∑_ε |tr A^{Σεᵢ}| = (4·2^n + 2(-1)^n)/3`。
逐词 `|tr| = 1 + [3 ∣ Σεᵢ]`，求和得 `2^n + N₀`，再代入滤子计数。 -/
theorem gtm_sum_abs_tr (n : ℕ) :
    (∑ ε : Fin n → Bool, |(gtm_A ^ (∑ i, if ε i then 2 else 1)).trace| : ℚ)
      = (4 * 2 ^ n + 2 * (-1) ^ n) / 3 := by
  have hpt : ∀ ε : Fin n → Bool,
      |(gtm_A ^ (∑ i, if ε i then 2 else 1)).trace|
        = 1 + (if 3 ∣ ∑ i, if ε i then 2 else 1 then 1 else 0) := by
    intro ε
    rw [gtm_tr_pow]
    split <;> norm_num
  have hsum : (∑ ε : Fin n → Bool, |(gtm_A ^ (∑ i, if ε i then 2 else 1)).trace| : ℤ)
      = 2 ^ n + ((Finset.univ.filter
          (fun ε : Fin n → Bool => 3 ∣ ∑ i, if ε i then 2 else 1)).card : ℤ) := by
    simp_rw [hpt, Finset.sum_add_distrib]
    congr 1
    · simp [Finset.sum_const]
    · rw [Finset.sum_boole]
  have hcount := gtm_count_zero n
  have hq : (∑ ε : Fin n → Bool, |(gtm_A ^ (∑ i, if ε i then 2 else 1)).trace| : ℚ)
      = 2 ^ n + ((Finset.univ.filter
          (fun ε : Fin n → Bool => 3 ∣ ∑ i, if ε i then 2 else 1)).card : ℚ) := by
    exact_mod_cast hsum
  have hcountq : 3 * ((Finset.univ.filter
        (fun ε : Fin n → Bool => 3 ∣ ∑ i, if ε i then 2 else 1)).card : ℚ)
      = 2 ^ n + 2 * (-1) ^ n := by
    exact_mod_cast hcount
  rw [hq]
  linarith [hcountq]

end Gtm
