import Mathlib.GroupTheory.Perm.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# 结晶化显式模块 L_b 的两色复合阶

原文 `CrystallizationStabilizersUnbounded.md` §2–§4 的组合核心。

§2 的模块 `L_b(I,J)` 在顶点 `0,…,2b-1` 上：`I` 中颜色用匹配
`P = {{2t, 2t+1}}`，`J` 中颜色用匹配 `Q = {{2t+1, 2t+2 mod 2b}}`。
本文件把顶点编码为 `ZMod b × Bool`，其中 `(t, false)` 对应 `2t`、
`(t, true)` 对应 `2t+1`（奇偶类即第二坐标），形式化：

* `cs_p`、`cs_q` 是无不动点对合（即两个匹配）；
* 复合 `cs_p * cs_q` 在奇类上作 `t ↦ t+1`、偶类上作 `t ↦ t-1`，
  即原文 §4 所说「在一条奇偶类上前进两格、另一条上后退两格」；
* 该复合的阶恰为 `b`（半长）；
* 若某图的两色对合 `τᵢ, τⱼ` 有两个分量分别同构于半长 `m`、`m+1`
  的模块（以与 `cs_p, cs_q` 交织的单射嵌入给出），则
  `m * (m+1) ∣ orderOf (τᵢ * τⱼ)`，即原文 §4 的
  `lcm(m, m+1) = m(m+1)` 整除结论。两分量不交这一假设对阶的
  整除性并非必需，故按最弱强度不列入假设。

未做：§1 二维有界性、§2 的球面结晶化（悬置论证）、§3 彩色连通和
的拓扑与组合效应、§4 的稳定子无界主定理。
-/

namespace CrystallizationStabilizers

open Equiv

/-- 匹配 `P = {{2t, 2t+1}}`：交换每对相邻奇偶顶点。 -/
def cs_p (b : ℕ) : Perm (ZMod b × Bool) where
  toFun x := (x.1, !x.2)
  invFun x := (x.1, !x.2)
  left_inv x := by cases x with | mk t s => cases s <;> rfl
  right_inv x := by cases x with | mk t s => cases s <;> rfl

/-- 匹配 `Q = {{2t+1, 2t+2 mod 2b}}`：奇顶点 `2t+1` 与偶顶点 `2(t+1)` 配对。 -/
def cs_q (b : ℕ) : Perm (ZMod b × Bool) where
  toFun x := if x.2 then (x.1 + 1, false) else (x.1 - 1, true)
  invFun x := if x.2 then (x.1 + 1, false) else (x.1 - 1, true)
  left_inv x := by cases x with | mk t s => cases s <;> simp
  right_inv x := by cases x with | mk t s => cases s <;> simp

@[simp] theorem cs_p_apply (b : ℕ) (t : ZMod b) (s : Bool) :
    cs_p b (t, s) = (t, !s) := rfl

@[simp] theorem cs_q_true (b : ℕ) (t : ZMod b) :
    cs_q b (t, true) = (t + 1, false) := rfl

@[simp] theorem cs_q_false (b : ℕ) (t : ZMod b) :
    cs_q b (t, false) = (t - 1, true) := rfl

/-- `P` 是无不动点对合。 -/
theorem cs_p_involutive (b : ℕ) : Function.Involutive (cs_p b) :=
  fun x => by cases x with | mk t s => cases s <;> rfl

theorem cs_p_ne_self (b : ℕ) (x : ZMod b × Bool) : cs_p b x ≠ x := by
  cases x with | mk t s => cases s <;> simp

/-- `Q` 是无不动点对合。 -/
theorem cs_q_involutive (b : ℕ) : Function.Involutive (cs_q b) :=
  fun x => by cases x with | mk t s => cases s <;> simp

theorem cs_q_ne_self (b : ℕ) (x : ZMod b × Bool) : cs_q b x ≠ x := by
  cases x with | mk t s => cases s <;> simp

/-- 复合在奇类上前进两格：`(t, true) ↦ (t+1, true)`。 -/
@[simp] theorem cs_mul_true (b : ℕ) (t : ZMod b) :
    (cs_p b * cs_q b) (t, true) = (t + 1, true) := rfl

/-- 复合在偶类上后退两格：`(t, false) ↦ (t-1, false)`。 -/
@[simp] theorem cs_mul_false (b : ℕ) (t : ZMod b) :
    (cs_p b * cs_q b) (t, false) = (t - 1, false) := by
  show cs_p b (cs_q b (t, false)) = _
  simp

/-- 复合的 `k` 次幂在奇类上的作用。 -/
theorem cs_pow_true (b k : ℕ) (t : ZMod b) :
    ((cs_p b * cs_q b) ^ k) (t, true) = (t + k, true) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply, ih]
    simp [Nat.cast_succ]
    ring_nf

/-- 复合的 `k` 次幂在偶类上的作用。 -/
theorem cs_pow_false (b k : ℕ) (t : ZMod b) :
    ((cs_p b * cs_q b) ^ k) (t, false) = (t - k, false) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply, ih]
    simp [Nat.cast_succ]
    ring_nf

/-- 奇类基点 `(0, true)` 在复合下的周期恰为半长 `b`。 -/
theorem cs_period (b k : ℕ) :
    ((cs_p b * cs_q b) ^ k) (0, true) = (0, true) ↔ b ∣ k := by
  rw [cs_pow_true]
  constructor
  · intro h
    have h₁ : (k : ZMod b) = 0 := by
      have := congrArg Prod.fst h
      simpa using this
    exact (ZMod.natCast_eq_zero_iff k b).mp h₁
  · intro h
    have h₁ : (k : ZMod b) = 0 := (ZMod.natCast_eq_zero_iff k b).mpr h
    simp [h₁]

/-- 两匹配复合的阶恰为半长 `b`（原文 §4：两条长 `b` 的轮换）。 -/
theorem cs_orderOf (b : ℕ) : orderOf (cs_p b * cs_q b) = b := by
  apply Nat.dvd_antisymm
  · rw [orderOf_dvd_iff_pow_eq_one]
    apply Equiv.ext; intro x
    cases x with
    | mk t s =>
      cases s
      · rw [cs_pow_false]; simp
      · rw [cs_pow_true]; simp
  · have h : ((cs_p b * cs_q b) ^ orderOf (cs_p b * cs_q b)) (0, true)
        = (0, true) := by
      rw [pow_orderOf_eq_one]; rfl
    exact (cs_period b _).mp h

/-- 一般引理：置换在一点的周期整除其阶。 -/
theorem dvd_orderOf_of_period {α : Type*} (f : Perm α) (x : α) (m : ℕ)
    (h : ∀ k, (f ^ k) x = x ↔ m ∣ k) : m ∣ orderOf f := by
  apply (h _).mp
  rw [pow_orderOf_eq_one]; rfl

/-- 半长 `m` 的两色分量：与模块对合交织的单射嵌入。 -/
structure Cs_Component {α : Type*} (τᵢ τⱼ : Perm α) (m : ℕ) where
  /-- 分量顶点到全图顶点的嵌入。 -/
  e : ZMod m × Bool → α
  e_inj : Function.Injective e
  e_p : ∀ x, τᵢ (e x) = e (cs_p m x)
  e_q : ∀ x, τⱼ (e x) = e (cs_q m x)

namespace Cs_Component

variable {α : Type*} {τᵢ τⱼ : Perm α} {m : ℕ}

/-- 复合的幂与嵌入交织。 -/
theorem pow_e (c : Cs_Component τᵢ τⱼ m) (k : ℕ) (x : ZMod m × Bool) :
    ((τᵢ * τⱼ) ^ k) (c.e x) = c.e (((cs_p m * cs_q m) ^ k) x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, ih]
    show τᵢ (τⱼ (c.e _)) = c.e (cs_p m (cs_q m _))
    rw [c.e_q, c.e_p]

/-- 分量半长整除两色复合的阶。 -/
theorem dvd_orderOf (c : Cs_Component τᵢ τⱼ m) : m ∣ orderOf (τᵢ * τⱼ) := by
  apply dvd_orderOf_of_period _ (c.e (0, true))
  intro k
  rw [c.pow_e]
  constructor
  · intro h
    exact (cs_period m k).mp (c.e_inj h)
  · intro h
    rw [(cs_period m k).mpr h]

end Cs_Component

/-- 原文 §4 核心：两分量半长为 `m`、`m+1` 时，
`m * (m+1)` 整除 `τᵢτⱼ` 的阶。 -/
theorem cs_mul_dvd_orderOf {α : Type*} {τᵢ τⱼ : Perm α} {m : ℕ}
    (c₁ : Cs_Component τᵢ τⱼ m) (c₂ : Cs_Component τᵢ τⱼ (m + 1)) :
    m * (m + 1) ∣ orderOf (τᵢ * τⱼ) :=
  Nat.Coprime.mul_dvd_of_dvd_of_dvd
    (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right m)) c₁.dvd_orderOf c₂.dvd_orderOf

end CrystallizationStabilizers
