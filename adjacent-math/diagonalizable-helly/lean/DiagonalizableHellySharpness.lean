import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# 对角化群 Helly 型界的 sharpness：§4 组合核心

原文 `SparseRelationLattices.md` §4：特征群 `X = ℤ^r ⊕ C_{n₁} ⊕ ⋯ ⊕ C_{n_t}`
（不变因子形，`n₁ ∣ ⋯ ∣ n_t`，`n_j > 1`），`t > 0` 时取素数 `ℓ ∣ n₁`，
否则任取素数 `ℓ`。用 `2r + t + 1` 个权重：`e_i`、`-ℓe_i`（`i ≤ r`）、
中心权重 `c = Σᵢ e_i + Σⱼ γ_j`、纯挠权重 `γ_j`。非负关系坐标记
`x_i, y_i, z, w_j`，满足 `x_i + z = ℓy_i` 与 `z + w_j ≡ 0 (mod n_j)`。

本文件形式化 §4 的组合核心，完全按原文路线：
真支撑（某坐标为零）的非负关系必有 `ℓ ∣ z`；而 `z = 1` 的全支撑关系
存在，故不在真支撑关系的整数张成内。

抽象化（最弱强度）：原文只用到 `ℓ ≥ 2`（素数性仅用于此与 `ℓ ∤ 1`）
及 `ℓ ∣ n_j`（由 `ℓ ∣ n₁ ∣ n_j`），故参数只取 `2 ≤ ℓ`、`∀ j, ℓ ∣ n j`；
全支撑关系存在另需 `∀ j, 1 < n j`。

未做：§1 稀疏带符号关系引理、§2/§3 两个猜想的上界、τ(B) 的定义与
`τ(B) = 2r + t + 1` 的组装、正特征情形。
-/

namespace DiagonalizableHelly

/-- §4 权重系的非负关系：坐标 `x, y : Fin r → ℕ`、`z : ℕ`、`w : Fin t → ℕ`，
满足自由部分方程 `x_i + z = ℓy_i` 与挠部分同余 `n_j ∣ z + w_j`。 -/
structure dh_Rel (r t ℓ : ℕ) (n : Fin t → ℕ) where
  x : Fin r → ℕ
  y : Fin r → ℕ
  z : ℕ
  w : Fin t → ℕ
  hx : ∀ i, x i + z = ℓ * y i
  hw : ∀ j, n j ∣ z + w j

/-- 真支撑：至少一个坐标为零。 -/
def dh_Proper {r t ℓ : ℕ} {n : Fin t → ℕ} (R : dh_Rel r t ℓ n) : Prop :=
  (∃ i, R.x i = 0) ∨ (∃ i, R.y i = 0) ∨ R.z = 0 ∨ ∃ j, R.w j = 0

/-- 全支撑：每个坐标为正。 -/
def dh_Full {r t ℓ : ℕ} {n : Fin t → ℕ} (R : dh_Rel r t ℓ n) : Prop :=
  (∀ i, 0 < R.x i) ∧ (∀ i, 0 < R.y i) ∧ 0 < R.z ∧ ∀ j, 0 < R.w j

/-- §4 关键步：真支撑非负关系必有 `ℓ ∣ z`。
原文路线：若 `ℓ ∤ z`，则 `z > 0`，且每个 `x_i, y_i, w_j` 都为正，
即全支撑，与真支撑矛盾。 -/
theorem dh_ell_dvd_z_of_proper {r t ℓ : ℕ} {n : Fin t → ℕ} (hn : ∀ j, ℓ ∣ n j)
    {R : dh_Rel r t ℓ n} (hR : dh_Proper R) : ℓ ∣ R.z := by
  by_contra h
  -- `ℓ ∤ z` 迫使每个坐标为正
  have hz : 0 < R.z := Nat.pos_of_ne_zero fun e => h (e ▸ dvd_zero ℓ)
  have hx : ∀ i, 0 < R.x i := fun i => Nat.pos_of_ne_zero fun e =>
    h ⟨R.y i, by rw [← R.hx i, e, zero_add]⟩
  have hy : ∀ i, 0 < R.y i := fun i => Nat.pos_of_ne_zero fun e => by
    have := R.hx i; rw [e, mul_zero] at this; omega
  have hw : ∀ j, 0 < R.w j := fun j => Nat.pos_of_ne_zero fun e =>
    h (dvd_trans (hn j) (by simpa [e] using R.hw j))
  -- 与真支撑矛盾
  rcases hR with ⟨i, e⟩ | ⟨i, e⟩ | e | ⟨j, e⟩
  · exact absurd e (Nat.pos_iff_ne_zero.mp (hx i))
  · exact absurd e (Nat.pos_iff_ne_zero.mp (hy i))
  · exact absurd e (Nat.pos_iff_ne_zero.mp hz)
  · exact absurd e (Nat.pos_iff_ne_zero.mp (hw j))

/-- §4 的全支撑关系：`z = 1`，`x_i = ℓ - 1`，`y_i = 1`，`w_j = n_j - 1`。 -/
def dh_fullRel (r : ℕ) {t ℓ : ℕ} {n : Fin t → ℕ} (hℓ : 2 ≤ ℓ) (hn : ∀ j, 1 < n j) :
    dh_Rel r t ℓ n where
  x := fun _ => ℓ - 1
  y := fun _ => 1
  z := 1
  w := fun j => n j - 1
  hx := fun _ => by omega
  hw := fun j => ⟨1, by have := hn j; omega⟩

theorem dh_fullRel_z {r t ℓ : ℕ} {n : Fin t → ℕ} (hℓ : 2 ≤ ℓ) (hn : ∀ j, 1 < n j) :
    (dh_fullRel r hℓ hn).z = 1 := rfl

theorem dh_fullRel_full {r t ℓ : ℕ} {n : Fin t → ℕ} (hℓ : 2 ≤ ℓ) (hn : ∀ j, 1 < n j) :
    dh_Full (dh_fullRel r hℓ hn) :=
  ⟨fun _ => by show 0 < ℓ - 1; omega, fun _ => one_pos, one_pos,
   fun j => by show 0 < n j - 1; have := hn j; omega⟩

/-- §4 结论的组合核心：真支撑关系的任意整数线性组合的 `z` 坐标被 `ℓ` 整除，
故不等于 `1`；即 `z = 1` 的全支撑关系不在真支撑关系的整数张成内。 -/
theorem dh_span_z_ne_one {r t ℓ : ℕ} {n : Fin t → ℕ} (hℓ : 2 ≤ ℓ) (hn : ∀ j, ℓ ∣ n j)
    {ι : Type*} [Fintype ι] (c : ι → ℤ) (R : ι → dh_Rel r t ℓ n)
    (hR : ∀ i, dh_Proper (R i)) :
    (∑ i, c i * (R i).z) ≠ 1 := by
  intro e
  have hd : (ℓ : ℤ) ∣ ∑ i, c i * (R i).z :=
    Finset.dvd_sum fun i _ => Dvd.dvd.mul_left
      (Int.natCast_dvd_natCast.mpr (dh_ell_dvd_z_of_proper hn (hR i))) (c i)
  rw [e] at hd
  have : ℓ ∣ 1 := Int.natCast_dvd_natCast.mp (by exact_mod_cast hd)
  exact absurd (Nat.le_of_dvd one_pos this) (by omega)

end DiagonalizableHelly
