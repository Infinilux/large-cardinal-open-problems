import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Ring.Basic

/-!
# 对合障碍的抽象环核心（abelian-group-automorphisms §1）

原文 §1：`H = Aut(A, c̄)` 有限非交换单群、含对合 `g`，`R ⊆ End(A)` 为 `H` 张成的环。
对任意 `h ∈ H` 置 `a = (1-g)h(1+g)`、`b = (1+g)h(1-g)`，则 `a² = b² = 0`，
`1+a, 1+b` 可逆（逆为 `1-a, 1-b`）且固定常元，故在有限群 `H` 中；
由 `(1+a)^r = 1 + ra` 得 `a, b` 加法有限阶；而 `a - b = 2(hg - gh)`，
于是交换子 `hg - gh` 亦为加法挠元，`g` 在 `R/T`（`T` 为加法挠理想）中与一切 `h` 交换。

本文件形式化这一论证的抽象环核心：任意环（不必交换）中对合 `g`（`g² = 1`）
与任意元 `h` 的上述恒等式，以及有限阶推出挠性的推论。`a` 是左负固定、右固定元
（`g*a = -a`、`a*g = a`），`b` 相反，这正是固定/负固定分解的两块。
未做：`R` 的构造与有限生成性、挠理想 `T` 有限、`H` 单性与完美性推出 `h-1 ∈ T`、
§2 分类与 §3 双解释障碍。
-/

namespace Aga

variable {R : Type*} [Ring R] {g h : R}

/-- 负固定块 `a = (1-g)h(1+g)`。 -/
def aga_a (g h : R) : R := (1 - g) * h * (1 + g)

/-- 固定块 `b = (1+g)h(1-g)`。 -/
def aga_b (g h : R) : R := (1 + g) * h * (1 - g)

/-- 对合的两个因子互为零化子：`(1+g)(1-g) = 0`。 -/
theorem aga_mul_self_eq_zero (hg : g ^ 2 = 1) : (1 + g) * (1 - g) = 0 := by
  have hgg : g * g = 1 := by rw [← sq]; exact hg
  rw [add_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, hgg]; abel

/-- 对偶地 `(1-g)(1+g) = 0`。 -/
theorem aga_mul_self_eq_zero' (hg : g ^ 2 = 1) : (1 - g) * (1 + g) = 0 := by
  have hgg : g * g = 1 := by rw [← sq]; exact hg
  rw [sub_mul, mul_add, mul_add, one_mul, one_mul, mul_one, hgg]; abel

/-- `a` 左负固定：`g * a = -a`。 -/
theorem aga_g_mul_a (hg : g ^ 2 = 1) : g * aga_a g h = -aga_a g h := by
  have hgg : g * g = 1 := by rw [← sq]; exact hg
  have key : g * (1 - g) = -(1 - g) := by simp [mul_sub, hgg]
  simp only [aga_a, mul_assoc]
  rw [← mul_assoc g (1 - g), key, neg_mul]

/-- `a` 右固定：`a * g = a`。 -/
theorem aga_a_mul_g (hg : g ^ 2 = 1) : aga_a g h * g = aga_a g h := by
  have hgg : g * g = 1 := by rw [← sq]; exact hg
  have key : (1 + g) * g = 1 + g := by rw [add_mul, one_mul, hgg]; exact add_comm _ _
  calc aga_a g h * g = (1 - g) * h * ((1 + g) * g) := by simp [aga_a, mul_assoc]
    _ = aga_a g h := by rw [key]; rfl

/-- `b` 左固定：`g * b = b`。 -/
theorem aga_g_mul_b (hg : g ^ 2 = 1) : g * aga_b g h = aga_b g h := by
  have hgg : g * g = 1 := by rw [← sq]; exact hg
  have key : g * (1 + g) = 1 + g := by simp [mul_add, hgg]; exact add_comm _ _
  simp only [aga_b, mul_assoc]
  rw [← mul_assoc g (1 + g), key]

/-- `b` 右负固定：`b * g = -b`。 -/
theorem aga_b_mul_g (hg : g ^ 2 = 1) : aga_b g h * g = -aga_b g h := by
  have hgg : g * g = 1 := by rw [← sq]; exact hg
  have key : (1 - g) * g = -(1 - g) := by simp [sub_mul, hgg]
  calc aga_b g h * g = (1 + g) * h * ((1 - g) * g) := by simp [aga_b, mul_assoc]
    _ = -aga_b g h := by rw [key, mul_neg]; rfl

/-- 核心：`a² = 0`，中间因子 `(1+g)(1-g)` 消失。 -/
theorem aga_a_sq (hg : g ^ 2 = 1) : aga_a g h ^ 2 = 0 := by
  have h0 := aga_mul_self_eq_zero hg (g := g)
  calc aga_a g h ^ 2
      = (1 - g) * h * ((1 + g) * (1 - g)) * h * (1 + g) := by
        simp [aga_a, sq, mul_assoc]
    _ = 0 := by rw [h0]; simp

/-- 核心：`b² = 0`，中间因子 `(1-g)(1+g)` 消失。 -/
theorem aga_b_sq (hg : g ^ 2 = 1) : aga_b g h ^ 2 = 0 := by
  have h0 := aga_mul_self_eq_zero' hg (g := g)
  calc aga_b g h ^ 2
      = (1 + g) * h * ((1 - g) * (1 + g)) * h * (1 - g) := by
        simp [aga_b, sq, mul_assoc]
    _ = 0 := by rw [h0]; simp

/-- `1 + a` 可逆，逆为 `1 - a`（原文：故 `1+a ∈ H`）。 -/
theorem aga_one_add_a_mul (hg : g ^ 2 = 1) :
    (1 + aga_a g h) * (1 - aga_a g h) = 1 ∧ (1 - aga_a g h) * (1 + aga_a g h) = 1 := by
  have h2 : aga_a g h * aga_a g h = 0 := by
    rw [← sq]; exact aga_a_sq hg
  constructor <;> simp [add_mul, mul_add, mul_sub, sub_mul, h2]

/-- `1 + b` 可逆，逆为 `1 - b`。 -/
theorem aga_one_add_b_mul (hg : g ^ 2 = 1) :
    (1 + aga_b g h) * (1 - aga_b g h) = 1 ∧ (1 - aga_b g h) * (1 + aga_b g h) = 1 := by
  have h2 : aga_b g h * aga_b g h = 0 := by
    rw [← sq]; exact aga_b_sq hg
  constructor <;> simp [add_mul, mul_add, mul_sub, sub_mul, h2]

/-- 平方零元的幂公式：`(1 + x)^r = 1 + r • x`（原文 `(1+a)^r = 1 + ra`）。 -/
theorem aga_one_add_pow {x : R} (hx : x ^ 2 = 0) (r : ℕ) :
    (1 + x) ^ r = 1 + r • x := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hxx : x * x = 0 := by rw [← sq]; exact hx
    rw [pow_succ, ih]
    simp [add_mul, mul_add, hxx, mul_assoc]
    abel

/-- 交换子恒等式：`a - b = 2(hg - gh)`（原文关键一步）。 -/
theorem aga_a_sub_b : aga_a g h - aga_b g h = 2 • (h * g - g * h) := by
  simp only [aga_a, aga_b, mul_add, add_mul, mul_sub, sub_mul, one_mul, mul_one]
  rw [two_nsmul]
  abel

/-- 若 `1 + a` 有有限乘法阶（原文：它落在有限群 `H` 中），则 `a` 加法挠。 -/
theorem aga_a_torsion_of_pow_eq_one (hg : g ^ 2 = 1) {r : ℕ}
    (hr : (1 + aga_a g h) ^ r = 1) : r • aga_a g h = 0 := by
  rw [aga_one_add_pow (aga_a_sq hg)] at hr
  have h1 : (1 : R) + r • aga_a g h = 1 + 0 := by rw [hr, add_zero]
  exact add_left_cancel h1

/-- 若 `1 + b` 有有限乘法阶，则 `b` 加法挠。 -/
theorem aga_b_torsion_of_pow_eq_one (hg : g ^ 2 = 1) {r : ℕ}
    (hr : (1 + aga_b g h) ^ r = 1) : r • aga_b g h = 0 := by
  rw [aga_one_add_pow (aga_b_sq hg)] at hr
  have h1 : (1 : R) + r • aga_b g h = 1 + 0 := by rw [hr, add_zero]
  exact add_left_cancel h1

/-- 主推论：`a, b` 分别被 `r, s` 零化 ⟹ 交换子 `hg - gh` 被 `2rs` 零化，
即 `g` 与 `h` 在模加法挠的商环中交换（原文 `R/T` 中像交换）。 -/
theorem aga_commutator_torsion {r s : ℕ}
    (ha : r • aga_a g h = 0) (hb : s • aga_b g h = 0) :
    (2 * r * s) • (h * g - g * h) = 0 := by
  have h1 : (r * s) • aga_a g h = 0 := by
    calc (r * s) • aga_a g h = s • (r • aga_a g h) := by
          rw [mul_comm r s, mul_nsmul, smul_comm]
      _ = 0 := by rw [ha, smul_zero]
  have h2 : (r * s) • aga_b g h = 0 := by
    calc (r * s) • aga_b g h = r • (s • aga_b g h) := by rw [mul_nsmul, smul_comm]
      _ = 0 := by rw [hb, smul_zero]
  have key : (r * s) • (aga_a g h - aga_b g h) = 0 := by
    rw [smul_sub, h1, h2, sub_zero]
  rw [aga_a_sub_b] at key
  calc (2 * r * s) • (h * g - g * h)
      = ((r * s) * 2) • (h * g - g * h) := by ring_nf
    _ = (r * s) • (2 • (h * g - g * h)) := by rw [mul_nsmul, smul_comm]
    _ = 0 := key

end Aga
