import Mathlib.GroupTheory.Solvable
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# power-equation-gaps 整题接口

原文 `adjacent-math/power-equation-gaps/paper/DerivedLengthThree.md`：
n 非 square-free 时 d_min(n)=3。§1 metabelian 均匀 gap；
§2 metabelian base B（q=p^(k-1)，g^q=z^{∏ L_i(g)}）；
§3 central product + E 作用得 dl≤3 族，失败概率 (p-1)^2/p^(r+2)。

本文件只定三路共用接口：导出长度、失败计数、§2 base 数据结构。
-/

namespace Peg

attribute [local instance] Classical.propDecidable

/-- 导出长度 ≤ d：Mathlib derivedSeries 第 d 项平凡。 -/
def peg_dl_le (d : ℕ) (G : Type*) [Group G] : Prop :=
  Subgroup.derivedSeries G d = ⊥

/-- 失败计数 #{g | g^n ≠ 1}。 -/
noncomputable def peg_fail (n : ℕ) (G : Type*) [Group G] [Fintype G] : ℕ :=
  (Finset.univ.filter (fun g : G => g ^ n ≠ 1)).card

/-- 循环坐标移位 S u i = u (i+1)，i : ZMod p。 -/
def peg_shift {p : ℕ} (u : ZMod p → ZMod p) : ZMod p → ZMod p :=
  fun i => u (i + 1)

/-- §2 base B 的全部输出数据（§3 只用这些）。
z 中心、阶 p；L 剩余映射满射、L z = 0；
b^q = z^(∏ i, L b i)（指数取 ZMod p 的 val）；
σ 旋转剩余坐标、固定 z；B metabelian。 -/
structure PegBase (p k : ℕ) [NeZero p] (B : Type) [Group B] [Fintype B] where
  z : B
  L : B → (ZMod p → ZMod p)
  hL_mul : ∀ a b : B, L (a * b) = L a + L b
  hL_one : L 1 = 0
  σ : B ≃* B
  hz_ne : z ≠ 1
  hz_pow : z ^ p = 1
  hz_central : ∀ b : B, z * b = b * z
  hL_surj : Function.Surjective L
  hL_z : L z = 0
  hpow : ∀ b : B, b ^ (p ^ (k - 1)) = z ^ (∏ i, L b i).val
  hσ_z : σ z = z
  hσ_L : ∀ b : B, L (σ b) = peg_shift (L b)
  hσ_pow : ∀ b : B, σ^[p] b = b
  hdl : peg_dl_le 2 B

end Peg
