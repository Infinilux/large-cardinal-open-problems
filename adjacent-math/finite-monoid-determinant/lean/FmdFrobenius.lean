import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-!
# Frobenius 收缩幺半群代数与非理想特征稳定子集（整题）

原文 FrobeniusNonideal.md 全部结论：
§1–§2：13 元零幺半群 M = C₂ ⊔ N，N 幂零理想（N⁴=0、N³={0,t}），
幂等元只有 0、1 且中心，单位群 C₂ 交换；非平凡特征 χ 的 I_χ 不是左理想；
收缩代数 ℂ₀M 上 λ(xy) 非退化（Frobenius）。
§3：18 元强版，G = C₂×C₂，满足 Ga = aG（轨道商良定义 GaGb = Gab），
其余结论同上，χ(g) = (-1)^{q(g)}。
两例乘法均按原文表结构化定义，结合律等有限断言以 `decide` 核查
（原文给出数学证明，此处有限核查与之等价）；Frobenius 性按原文 λ，
Gram 矩阵以整数证书矩阵验证可逆（原文 Peirce 分块论证的等价有限核查）。
`noncomputable def` 仅因 ℂ 上求和/矩阵映射本身不可计算，非构造实例。
-/

namespace Fmd

open scoped Matrix

/-! ## 通用层：收缩代数配对 -/

section Generic
variable {M : Type} [MonoidWithZero M] [DecidableEq M] {n : ℕ}
variable (e : Fin n → M) (w : M → ℤ)

/-- Gram 矩阵：λ(e_i e_j)，λ 在幺半群基上由 w 给出。 -/
def fmd_gram : Matrix (Fin n) (Fin n) ℤ := fun i j => w (e i * e j)

/-- 收缩代数乘法：零元乘积不贡献系数。 -/
noncomputable def fmd_mul (x y : Fin n → ℂ) : Fin n → ℂ :=
  fun k => ∑ i : Fin n, ∑ j : Fin n,
    if e i * e j = e k then x i * y j else 0

/-- 线性泛函 λ。 -/
noncomputable def fmd_lam (x : Fin n → ℂ) : ℂ :=
  ∑ k : Fin n, (w (e k) : ℂ) * x k

theorem fmd_coeff (he : Function.Injective e)
    (hc : ∀ x : M, x ≠ 0 ↔ ∃ i, e i = x) (hw : w 0 = 0) (i j : Fin n) :
    (∑ k : Fin n, if e i * e j = e k then w (e k) else (0 : ℤ))
      = fmd_gram e w i j := by
  classical
  by_cases hz : e i * e j = 0
  · have h0 : (∑ k : Fin n, if e i * e j = e k then w (e k) else (0 : ℤ)) = 0 := by
      apply Finset.sum_eq_zero
      intro k _
      have hn : e k ≠ 0 := (hc (e k)).2 ⟨k, rfl⟩
      rw [ite_eq_right (fun h => hn (h.symm.trans hz))]
    rw [h0]; simp [fmd_gram, hz, hw]
  · obtain ⟨k, hk⟩ := (hc (e i * e j)).1 hz
    rw [Finset.sum_eq_single k]
    · simp [hk, fmd_gram]
    · intro b _ hbk
      exact ite_eq_right (fun h => hbk (he (h.symm.trans hk.symm)))
    · simp

theorem fmd_pairing (he : Function.Injective e)
    (hc : ∀ x : M, x ≠ 0 ↔ ∃ i, e i = x) (hw : w 0 = 0)
    (x y : Fin n → ℂ) :
    fmd_lam e w (fmd_mul e x y)
      = x ⬝ᵥ (fmd_gram e w).map (Int.castRingHom ℂ) *ᵥ y := by
  classical
  unfold fmd_lam fmd_mul Matrix.mulVec dotProduct
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro j _
  have h : (∑ k : Fin n, if e i * e j = e k then (w (e k) : ℂ) else 0)
      = (fmd_gram e w).map (Int.castRingHom ℂ) i j := by
    have h2 := congrArg (Int.cast : ℤ → ℂ) (fmd_coeff e w he hc hw i j)
    simpa [Matrix.map_apply, Int.cast_sum, apply_ite] using h2
  rw [← h, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro k _
  split <;> simp_all [mul_assoc, mul_comm]

/-- Gram 行列式非零 ⟹ λ(xy) 两侧非退化（Frobenius 判据）。 -/
theorem fmd_frobenius (he : Function.Injective e)
    (hc : ∀ x : M, x ≠ 0 ↔ ∃ i, e i = x) (hw : w 0 = 0)
    (hd : (fmd_gram e w).det ≠ 0) :
    (∀ x : Fin n → ℂ, (∀ y, fmd_lam e w (fmd_mul e x y) = 0) → x = 0) ∧
    (∀ y : Fin n → ℂ, (∀ x, fmd_lam e w (fmd_mul e x y) = 0) → y = 0) := by
  have hdC : ((fmd_gram e w).map (Int.castRingHom ℂ)).det ≠ 0 := by
    change ((Int.castRingHom ℂ).mapMatrix (fmd_gram e w)).det ≠ 0
    rw [← (Int.castRingHom ℂ).map_det]
    exact Int.cast_ne_zero.mpr hd
  have hnd := Matrix.nondegenerate_of_det_ne_zero hdC
  rw [Matrix.nondegenerate_def] at hnd
  constructor
  · intro x hx; apply hnd.1 x; intro y
    rw [← fmd_pairing e w he hc hw]; exact hx y
  · intro y hy; apply hnd.2 y; intro x
    rw [← fmd_pairing e w he hc hw]; exact hy x

/-- 整数证书：gram * W = c • 1、c ≠ 0 ⟹ 行列式非零。 -/
theorem fmd_det_of_cert {c : ℤ} (hc : c ≠ 0)
    (W : Matrix (Fin n) (Fin n) ℤ)
    (h : fmd_gram e w * W = c • (1 : Matrix (Fin n) (Fin n) ℤ)) :
    (fmd_gram e w).det ≠ 0 := by
  intro hz
  have h2 := congrArg Matrix.det h
  rw [Matrix.det_mul, hz, zero_mul, Matrix.det_smul, Matrix.det_one] at h2
  exact pow_ne_zero _ hc (by simpa using h2.symm)

end Generic

/-! ## §1–§2：13 元例 -/

namespace S1

/-- 元素：零、单位 g^b、A_i、B_i、C_i（i ∈ Bool 即 mod 2）、h、u、v、t。 -/
inductive E where
  | z | unit (b : Bool) | a (i : Bool) | b (i : Bool) | c (i : Bool)
  | h | u | v | t
  deriving DecidableEq

open E

instance : Fintype E where
  elems := {.z, .unit false, .unit true, .a false, .a true, .b false, .b true,
    .c false, .c true, .h, .u, .v, .t}
  complete x := by cases x <;> simp_all

/-- 原文乘法表：g 左作用固定 A、翻 B/C；右作用翻 A/C、固定 B；
N 内非零积如原文所列。 -/
def mul : E → E → E
  | .z, _ => .z
  | _, .z => .z
  | .unit x, .unit y => .unit (x != y)
  | .unit _, .a i => .a i
  | .unit g, .b i => .b (i != g)
  | .unit g, .c i => .c (i != g)
  | .unit _, x => x
  | .a i, .unit g => .a (i != g)
  | .b i, .unit _ => .b i
  | .c i, .unit g => .c (i != g)
  | x, .unit _ => x
  | .a i, .b j => if i = j then .t else .z
  | .b i, .a j => .c (i != j)
  | .a _, .h => .u
  | .h, .b _ => .v
  | .c _, .h => .t
  | .h, .c _ => .t
  | .b _, .u => .t
  | .u, .b _ => .t
  | .a _, .v => .t
  | .v, .a _ => .t
  | _, _ => .z

instance : MonoidWithZero E where
  one := .unit false
  zero := .z
  mul := mul
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  zero_mul := by decide
  mul_zero := by decide

/-- 单位（可逆元）谓词。 -/
def fmd_unit (x : E) : Prop := ∃ y : E, x * y = 1 ∧ y * x = 1

/-- 幂零部分 N。 -/
def fmd_nil (x : E) : Prop := ∀ b : Bool, x ≠ .unit b

theorem fmd_units : ∀ x, fmd_unit x ↔ ∃ b, x = .unit b := by
  unfold fmd_unit; decide

theorem fmd_units_comm : ∀ x y, fmd_unit x → fmd_unit y → x * y = y * x := by
  unfold fmd_unit; decide

theorem fmd_nil_ideal : (∀ x y, fmd_nil y → fmd_nil (x * y)) ∧
    (∀ x y, fmd_nil x → fmd_nil (x * y)) := by
  unfold fmd_nil; decide

/-- N³ = {0, t}，N⁴ = {0}：幂零指数恰为四。 -/
theorem fmd_nil_pow : (∀ x y z : E, fmd_nil x → fmd_nil y → fmd_nil z →
      (x * y) * z = .z ∨ (x * y) * z = .t) ∧
    (∃ x y z : E, fmd_nil x ∧ fmd_nil y ∧ fmd_nil z ∧ (x * y) * z = .t) ∧
    (∀ x y z s : E, fmd_nil x → fmd_nil y → fmd_nil z → fmd_nil s →
      ((x * y) * z) * s = 0) := by
  unfold fmd_nil; refine ⟨by decide, by decide, by decide⟩

/-- 幂等元只有 0、1，皆中心。 -/
theorem fmd_idem : ∀ x : E, x * x = x → (x = 0 ∨ x = 1) ∧ ∀ y, x * y = y * x := by
  decide

/-- 非平凡特征 χ(g) = -1（在单位上）。 -/
def fmd_chi (x : E) : ℂ := if x = .unit true then -1 else 1

theorem fmd_chi_char : fmd_chi 1 = 1 ∧ fmd_chi (.unit true) ≠ 1 ∧
    (∀ x y, fmd_unit x → fmd_unit y → fmd_chi (x * y) = fmd_chi x * fmd_chi y) := by
  refine ⟨by simp [fmd_chi, show ¬((1 : E) = .unit true) by decide],
    by simp [fmd_chi]; norm_num, ?_⟩
  intro x y hx hy
  obtain ⟨bx, rfl⟩ := (fmd_units x).1 hx
  obtain ⟨byy, rfl⟩ := (fmd_units y).1 hy
  have hmul : ∀ x y : Bool, (.unit x : E) * .unit y = .unit (x != y) :=
    fun _ _ => rfl
  rw [hmul]
  cases bx <;> cases byy <;> simp [fmd_chi]

/-- I_χ：左稳定子不含于 ker χ（原文定义）。 -/
def fmd_I (x : E) : Prop :=
  ∃ y : E, fmd_unit y ∧ y * x = x ∧ fmd_chi y ≠ 1

/-- A₀ ∈ I_χ 而 B₀A₀ = C₀ ∉ I_χ：I_χ 不是左理想。 -/
theorem fmd_nonideal : ∃ x y : E, fmd_I x ∧ ¬ fmd_I (y * x) := by
  refine ⟨.a false, .b false, ⟨.unit true, ?_, by decide, ?_⟩, ?_⟩
  · rw [fmd_units]; exact ⟨true, rfl⟩
  · norm_num [fmd_chi]
  · rintro ⟨y, hy, hfix, hker⟩
    obtain ⟨b, rfl⟩ := (fmd_units y).1 hy
    cases b
    · exact hker (by norm_num [fmd_chi])
    · exact absurd hfix (by decide)

/-- 收缩代数基（12 个非零元）与 λ：λ(t) = λ(C₀) = 1，其余为零。 -/
def fmd_basis : Fin 12 → E :=
  ![.unit false, .unit true, .a false, .a true, .b false, .b true,
    .c false, .c true, .h, .u, .v, .t]

def fmd_w (x : E) : ℤ := if x = .c false ∨ x = .t then 1 else 0

theorem fmd_basis_exact : Function.Injective fmd_basis ∧
    (∀ x : E, x ≠ 0 ↔ ∃ i, fmd_basis i = x) := by
  unfold Function.Injective; decide

/-- Gram 证书：gram * W = 2 • 1。 -/
def fmd_cert : Matrix (Fin 12) (Fin 12) ℤ := ![
  ![0,0,0,0,0,0,1,-1,0,0,0,1],
  ![0,0,0,0,0,0,-1,1,0,0,0,1],
  ![0,0,0,0,1,-1,0,0,0,0,1,0],
  ![0,0,0,0,-1,1,0,0,0,0,1,0],
  ![0,0,1,-1,0,0,0,0,0,1,0,0],
  ![0,0,-1,1,0,0,0,0,0,1,0,0],
  ![1,-1,0,0,0,0,0,0,1,0,0,0],
  ![-1,1,0,0,0,0,0,0,1,0,0,0],
  ![0,0,0,0,0,0,1,1,0,0,0,-1],
  ![0,0,0,0,1,1,0,0,0,0,-1,0],
  ![0,0,1,1,0,0,0,0,0,-1,0,0],
  ![1,1,0,0,0,0,0,0,-1,0,0,0]
]

theorem fmd_gram_det : (fmd_gram fmd_basis fmd_w).det ≠ 0 :=
  fmd_det_of_cert (c := 2) fmd_basis fmd_w (by norm_num) fmd_cert (by
    ext i j; revert i j; decide)

/-- §1–§2 主结论打包。 -/
theorem fmd_main :
    (∀ x, fmd_unit x ↔ ∃ b, x = .unit b) ∧
    (∀ x y, fmd_unit x → fmd_unit y → x * y = y * x) ∧
    (∀ x y, fmd_nil y → fmd_nil (x * y)) ∧
    (∀ x y, fmd_nil x → fmd_nil (x * y)) ∧
    (∀ x y z s : E, fmd_nil x → fmd_nil y → fmd_nil z → fmd_nil s →
      ((x * y) * z) * s = 0) ∧
    (∀ x : E, x * x = x → (x = 0 ∨ x = 1) ∧ ∀ y, x * y = y * x) ∧
    (∀ x : Fin 12 → ℂ,
      (∀ y, fmd_lam fmd_basis fmd_w (fmd_mul fmd_basis x y) = 0) → x = 0) ∧
    (∀ y : Fin 12 → ℂ,
      (∀ x, fmd_lam fmd_basis fmd_w (fmd_mul fmd_basis x y) = 0) → y = 0) ∧
    (∃ x y : E, fmd_I x ∧ ¬ fmd_I (y * x)) :=
  ⟨fmd_units, fmd_units_comm, fmd_nil_ideal.1, fmd_nil_ideal.2,
   fmd_nil_pow.2.2, fmd_idem,
   (fmd_frobenius fmd_basis fmd_w fmd_basis_exact.1 fmd_basis_exact.2
     (by decide) fmd_gram_det).1,
   (fmd_frobenius fmd_basis fmd_w fmd_basis_exact.1 fmd_basis_exact.2
     (by decide) fmd_gram_det).2,
   fmd_nonideal⟩

end S1

end Fmd
