import MathlibEnv.PegDefs
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.FieldTheory.Finite.Basic

/-!
# power-equation-gaps §2：metabelian base B 的构造

原文 §2：q=p^(k-1)，标签 i∈ZMod p，H₀=(C_q)^p，
M_i=F_p[x_j:j≠i]/(x_j^(e_ij+1))，e_{i,i+1}=q-p+1、其余 e_ij=1（j≠i），
V=⊕M_i v_i，a_j 以乘 1+x_j 作用，B 由 g_i=(v_i,a_i) 生成。

编码披露（与原文的对应与偏离）：
* V 用单项式基函数空间实现：单项式 (i,e)，e_i=0、e_j≤e_ij，取值 ZMod p；
  x_j 作用为指数移位算子 peg_X j。这就是截断多项式模 M_i 的单项式基。
* B 不取生成子群，而取半直积 V⋊H₀ 中常数项条件 c_i(v)=ū_i 定义的子类型
  （任务允许的编码自由）。它包含每个 g_i（取 v=v_i、u=单点 1 即满足条件），
  且下文逐条证明所需结论不变：L 满射、幂公式 g^q=z^{∏L_i(g)}、z∈B、
  σ 保 B 且固定 z、σ^[p]=id、B metabelian（dl≤2）。
  原文生成子群含于此子类型；幂公式的次数论证只用常数项条件，
  故结论对这个稍大的 B 仍成立，§3 只用 PegBase 接口。
-/

namespace Peg

open Finset
open scoped Nat Polynomial

section PegBaseConstruct

variable {p k : ℕ} [Fact p.Prime] [Fact (2 ≤ k)]

/-- p 的素性（由 Fact 取出）。 -/
theorem peg_hp : p.Prime := Fact.out

/-- k≥2（由 Fact 取出）。 -/
theorem peg_hk : 2 ≤ k := Fact.out

instance peg_neZero_p : NeZero p := ⟨peg_hp.ne_zero⟩

instance peg_neZero_q : NeZero (p ^ (k - 1)) := ⟨pow_ne_zero _ peg_hp.ne_zero⟩

/-- q=p^(k-1) 的基本数值事实。 -/
theorem peg_q_ge_p : p ≤ p ^ (k - 1) := by
  have hk : 2 ≤ k := peg_hk
  have h1 : 1 ≤ k - 1 := by omega
  calc p = p ^ 1 := (pow_one p).symm
    _ ≤ p ^ (k - 1) := Nat.pow_le_pow_right peg_hp.pos h1

theorem peg_q_pos : 0 < p ^ (k - 1) := pow_pos peg_hp.pos _

theorem peg_p_dvd_q : p ∣ p ^ (k - 1) := by
  have hk : 2 ≤ k := peg_hk
  exact dvd_pow_self p (by omega : k - 1 ≠ 0)

/-- 截断指数 e_ij：j=i 时 0，j=i+1 时 q-p+1，其余 1。 -/
def peg_e (p k : ℕ) (i j : ZMod p) : ℕ :=
  if j = i then 0 else if j = i + 1 then p ^ (k - 1) - p + 1 else 1

theorem peg_e_self (i : ZMod p) : peg_e p k i i = 0 := by simp [peg_e]

theorem peg_e_succ (i : ZMod p) : peg_e p k i (i + 1) = p ^ (k - 1) - p + 1 := by
  have h : i + 1 ≠ i := by
    intro hcon
    have : (1 : ZMod p) = 0 := by
      have := congrArg (· - i) hcon
      simpa using this
    exact one_ne_zero this
  simp [peg_e, h]

theorem peg_e_of_ne {i j : ZMod p} (h1 : j ≠ i) (h2 : j ≠ i + 1) :
    peg_e p k i j = 1 := by simp [peg_e, h1, h2]

theorem peg_e_le (i j : ZMod p) : peg_e p k i j ≤ p ^ (k - 1) + 1 := by
  unfold peg_e
  split_ifs <;> omega

theorem peg_e_lt_q (i j : ZMod p) : peg_e p k i j < p ^ (k - 1) := by
  have hp2 : 2 ≤ p := (peg_hp (p := p)).two_le
  have hq := peg_q_ge_p (p := p) (k := k)
  unfold peg_e
  split_ifs <;> omega

/-- 单项式类型：(分量 i, 指数函数 e)，e_i=0 且 e_j≤e_ij。
指数存为 Fin (q+2) 以保证有限型可计算。 -/
abbrev PegMon (p k : ℕ) : Type :=
  { x : ZMod p × (ZMod p → Fin (p ^ (k - 1) + 2)) //
    (x.2 x.1).val = 0 ∧ ∀ j, (x.2 j).val ≤ peg_e p k x.1 j }


/-- 单项式的分量指标。 -/
def peg_idx (m : PegMon p k) : ZMod p := m.1.1

/-- 单项式的指数函数。 -/
def peg_exp (m : PegMon p k) : ZMod p → ℕ := fun j => (m.1.2 j).val

theorem peg_exp_idx (m : PegMon p k) : peg_exp m (peg_idx m) = 0 := m.2.1

theorem peg_exp_le (m : PegMon p k) (j : ZMod p) :
    peg_exp m j ≤ peg_e p k (peg_idx m) j := m.2.2 j

/-- 由分量与指数函数构造单项式。 -/
def peg_mon (i : ZMod p) (e : ZMod p → ℕ) (hi : e i = 0)
    (hb : ∀ j, e j ≤ peg_e p k i j) : PegMon p k :=
  ⟨(i, fun j => ⟨e j, by
    have h1 := hb j
    have h2 := peg_e_le (p := p) (k := k) i j
    omega⟩), by
    constructor
    · exact hi
    · intro j; exact hb j⟩

@[simp] theorem peg_idx_mon (i : ZMod p) (e : ZMod p → ℕ) (hi : e i = 0)
    (hb : ∀ j, e j ≤ peg_e p k i j) : peg_idx (peg_mon i e hi hb) = i := rfl

@[simp] theorem peg_exp_mon (i : ZMod p) (e : ZMod p → ℕ) (hi : e i = 0)
    (hb : ∀ j, e j ≤ peg_e p k i j) : peg_exp (peg_mon i e hi hb) = e := rfl

theorem peg_mon_eq_iff {i i' : ZMod p} {e e' : ZMod p → ℕ}
    {hi : e i = 0} {hb : ∀ j, e j ≤ peg_e p k i j}
    {hi' : e' i' = 0} {hb' : ∀ j, e' j ≤ peg_e p k i' j} :
    peg_mon i e hi hb = peg_mon i' e' hi' hb' ↔ i = i' ∧ e = e' := by
  constructor
  · intro h
    exact ⟨congrArg peg_idx h, congrArg peg_exp h⟩
  · rintro ⟨rfl, rfl⟩
    rfl

theorem peg_mon_self (m : PegMon p k) :
    m = peg_mon (peg_idx m) (peg_exp m) (peg_exp_idx m) (peg_exp_le m) := by
  apply Subtype.ext
  apply Prod.ext rfl
  funext j
  exact Fin.ext rfl

/-- 单项式总次数。 -/
def peg_deg (m : PegMon p k) : ℕ := ∑ j, peg_exp m j

/-- 顶单项式 m_i=∏_{j≠i} x_j^{e_ij}。 -/
def peg_topMon (i : ZMod p) : PegMon p k :=
  peg_mon i (peg_e p k i) (peg_e_self i) (fun j => le_refl _)

/-- 常数单项式（分量 i 的 1·v_i）。 -/
def peg_zeroMon (i : ZMod p) : PegMon p k :=
  peg_mon i 0 rfl (fun j => Nat.zero_le _)

/-- V：单项式基函数空间，⊕_i M_i v_i 的编码。 -/
abbrev PegV (p k : ℕ) : Type := PegMon p k → ZMod p


/-- 常数项 c_i(v)=v 在零指数单项式处的值。 -/
def peg_const (v : PegV p k) (i : ZMod p) : ZMod p := v (peg_zeroMon i)

/-- 指数减去 (Pi.single j n : ZMod p → ℕ) 后的单项式（要求结果仍合界，由调用方保证）。 -/
def peg_subMon (m : PegMon p k) (f : ZMod p → ℕ) (hf : ∀ j, f j ≤ peg_exp m j) :
    PegMon p k :=
  peg_mon (peg_idx m) (peg_exp m - f)
    (by
      simp only [Pi.sub_apply]
      rw [peg_exp_idx]
      exact Nat.zero_sub _)
    (fun j => le_trans (Nat.sub_le _ _) (peg_exp_le m j))

@[simp] theorem peg_idx_subMon (m : PegMon p k) (f : ZMod p → ℕ)
    (hf : ∀ j, f j ≤ peg_exp m j) : peg_idx (peg_subMon m f hf) = peg_idx m := rfl

@[simp] theorem peg_exp_subMon (m : PegMon p k) (f : ZMod p → ℕ)
    (hf : ∀ j, f j ≤ peg_exp m j) : peg_exp (peg_subMon m f hf) = peg_exp m - f := rfl

/-- x_j 乘法算子：指数移位。 -/
def peg_X (j : ZMod p) : Module.End (ZMod p) (PegV p k) where
  toFun v m :=
    if h : peg_exp m j = 0 then 0
    else v (peg_subMon m ((Pi.single j (1 : ℕ) : ZMod p → ℕ)) (fun t => by
      by_cases ht : t = j
      · subst ht
        simp [Pi.single_eq_same]
        omega
      · simp [Pi.single_eq_of_ne ht]))
  map_add' v w := by
    funext m
    by_cases h : peg_exp m j = 0 <;> simp [h, Pi.add_apply]
  map_smul' c v := by
    funext m
    by_cases h : peg_exp m j = 0 <;> simp [h, Pi.smul_apply, smul_eq_mul]

theorem peg_X_apply (j : ZMod p) (v : PegV p k) (m : PegMon p k) :
    peg_X j v m =
      if h : peg_exp m j = 0 then 0
      else v (peg_subMon m ((Pi.single j (1 : ℕ) : ZMod p → ℕ)) (fun t => by
        by_cases ht : t = j
        · subst ht
          simp [Pi.single_eq_same]
          omega
        · simp [Pi.single_eq_of_ne ht])) := rfl

/-- 单项式由分量与指数决定。 -/
theorem peg_mon_ext {m m' : PegMon p k} (h1 : peg_idx m = peg_idx m')
    (h2 : peg_exp m = peg_exp m') : m = m' := by
  rw [peg_mon_self m, peg_mon_self m', peg_mon_eq_iff]
  exact ⟨h1, h2⟩

/-- ∑_j e_ij = q-1：重指数 q-p+1，其余非零指数共 p-2 个 1。 -/
theorem peg_sum_e (i : ZMod p) : ∑ j, peg_e p k i j = p ^ (k - 1) - 1 := by
  have hp2 : 2 ≤ p := (peg_hp (p := p)).two_le
  have hq : p ≤ p ^ (k - 1) := peg_q_ge_p
  have hne : i + 1 ≠ i := by
    intro hcon
    have h1 : (1 : ZMod p) = 0 := by
      have := congrArg (· - i) hcon
      simpa using this
    exact one_ne_zero h1
  have hdecomp : ∀ j : ZMod p, peg_e p k i j =
      (if j = i then 0 else 1) + (if j = i + 1 then p ^ (k - 1) - p else 0) := by
    intro j
    unfold peg_e
    split_ifs with h1 h2 h2
    · exact absurd (h1 ▸ h2) (Ne.symm hne)
    · simp
    · omega
    · simp
  rw [Finset.sum_congr rfl (fun j _ => hdecomp j), Finset.sum_add_distrib]
  have hsum1 : ∑ j : ZMod p, (if j = i then 0 else 1) = p - 1 := by
    have h := Finset.add_sum_erase Finset.univ (fun j : ZMod p => if j = i then 0 else 1)
      (Finset.mem_univ i)
    simp only [if_pos rfl, zero_add] at h
    rw [← h]
    rw [Finset.sum_congr rfl (g := fun _ => 1) (fun j hj => by
      simp [Finset.mem_erase.mp hj |>.1])]
    simp [Finset.card_erase_of_mem (Finset.mem_univ i), ZMod.card p]
  have hsum2 : ∑ j : ZMod p, (if j = i + 1 then p ^ (k - 1) - p else 0)
      = p ^ (k - 1) - p := by
    simp [Finset.sum_ite_eq, Finset.mem_univ]
  rw [hsum1, hsum2]
  omega

/-- ∏_j (e_ij)! = (q-p+1)!：只有重指数处阶乘非 1。 -/
theorem peg_prod_factorial_e (i : ZMod p) :
    ∏ j, (peg_e p k i j)! = (p ^ (k - 1) - p + 1)! := by
  rw [Finset.prod_eq_single (i + 1)]
  · rw [peg_e_succ]
  · intro j _ hj
    by_cases hji : j = i
    · subst hji; simp [peg_e_self]
    · rw [peg_e_of_ne hji hj]; simp
  · simp

/-- 顶系数 C 的自然数版本 (q-1)!/(q-p+1)!。 -/
def peg_Cnat (p k : ℕ) : ℕ := (p ^ (k - 1) - 1)! / (p ^ (k - 1) - p + 1)!

/-- 顶系数 C∈F_p。 -/
def peg_C (p k : ℕ) : ZMod p := (peg_Cnat p k : ZMod p)

theorem peg_multinomial_e (i : ZMod p) :
    Nat.multinomial Finset.univ (peg_e p k i) = peg_Cnat p k := by
  unfold Nat.multinomial peg_Cnat
  rw [peg_sum_e, peg_prod_factorial_e]

/-- Legendre 公式两边逐项相等：1≤t≤k-1 时
(q-1)/p^t = (q-p+1)/p^t = p^(k-1-t)-1。 -/
theorem peg_div_eq {t : ℕ} (ht1 : 1 ≤ t) (htk : t < k) :
    (p ^ (k - 1) - 1) / p ^ t = (p ^ (k - 1) - p + 1) / p ^ t := by
  have hp2 : 2 ≤ p := (peg_hp (p := p)).two_le
  have hk : 2 ≤ k := peg_hk
  have hq : p ≤ p ^ (k - 1) := peg_q_ge_p
  have htm : t ≤ k - 1 := by omega
  have hprod : p ^ t * p ^ (k - 1 - t) = p ^ (k - 1) := by
    rw [← pow_add]
    congr 1
    omega
  have ha : 1 ≤ p ^ (k - 1 - t) := Nat.one_le_pow _ _ (by omega)
  have hpt1 : 1 ≤ p ^ t := Nat.one_le_pow _ _ (by omega)
  have hptp : p ≤ p ^ t := by
    calc p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ t := Nat.pow_le_pow_right (by omega) ht1
  have hptq : p ^ t ≤ p ^ (k - 1) :=
    Nat.pow_le_pow_right (by omega) htm
  have key : ∀ N : ℕ, p ^ (k - 1) - p ^ t ≤ N → N < p ^ (k - 1) →
      N / p ^ t = p ^ (k - 1 - t) - 1 := by
    intro N hN1 hN2
    apply Nat.div_eq_of_lt_le
    · have hmul : (p ^ (k - 1 - t) - 1) * p ^ t = p ^ (k - 1) - p ^ t := by
        rw [Nat.sub_mul, one_mul, mul_comm (p ^ (k - 1 - t)) (p ^ t), hprod]
      omega
    · have hsucc : p ^ (k - 1 - t) - 1 + 1 = p ^ (k - 1 - t) := by omega
      rw [hsucc, mul_comm, hprod]
      exact hN2
  rw [key _ (by omega) (by omega), key _ (by omega) (by omega)]

/-- C≠0 于 F_p：Lucas/Legendre 论证，p∤(q-1)!/(q-p+1)!。 -/
theorem peg_C_ne : peg_C p k ≠ 0 := by
  have hp : p.Prime := peg_hp
  have hp2 : 2 ≤ p := hp.two_le
  have hk : 2 ≤ k := peg_hk
  have hq : p ≤ p ^ (k - 1) := peg_q_ge_p
  have hdvd : (p ^ (k - 1) - p + 1)! ∣ (p ^ (k - 1) - 1)! :=
    Nat.factorial_dvd_factorial (by omega)
  have hCpos : 0 < peg_Cnat p k := by
    unfold peg_Cnat
    exact Nat.div_pos (Nat.le_of_dvd (Nat.factorial_pos _) hdvd) (Nat.factorial_pos _)
  have hlog1 : Nat.log p (p ^ (k - 1) - 1) < k := by
    apply Nat.log_lt_of_lt_pow (by omega)
    calc p ^ (k - 1) - 1 < p ^ (k - 1) := by
          have : 0 < p ^ (k - 1) := peg_q_pos
          omega
      _ < p ^ k := Nat.pow_lt_pow_right hp.one_lt (by omega)
  have hlog2 : Nat.log p (p ^ (k - 1) - p + 1) < k := by
    apply Nat.log_lt_of_lt_pow (by omega)
    calc p ^ (k - 1) - p + 1 ≤ p ^ (k - 1) := by omega
      _ < p ^ k := Nat.pow_lt_pow_right hp.one_lt (by omega)
  have hmult : multiplicity p (peg_Cnat p k) = 0 := by
    unfold peg_Cnat
    rw [Nat.multiplicity_div_of_dvd hdvd,
      multiplicity_factorial hlog1, multiplicity_factorial hlog2]
    rw [Finset.sum_congr rfl (g := fun t => (p ^ (k - 1) - p + 1) / p ^ t)
      (fun t ht => by
        have ht' := Finset.mem_Ico.mp ht
        exact peg_div_eq ht'.1 ht'.2)]
    exact Nat.sub_self _
  intro hC
  have hdvdC : p ∣ peg_Cnat p k := by
    have h := (ZMod.natCast_eq_zero_iff (peg_Cnat p k) p).mp hC
    exact h
  have hne : multiplicity p (peg_Cnat p k) ≠ 0 :=
    (dvd_iff_multiplicity_ne_zero (Nat.pos_iff_ne_zero.mp hCpos)).mp hdvdC
  exact hne hmult

/-- 顶单项式次数 q-1，一般单项式次数 ≤q-1。 -/
theorem peg_deg_le (m : PegMon p k) : peg_deg m ≤ p ^ (k - 1) - 1 := by
  unfold peg_deg
  calc ∑ j, peg_exp m j ≤ ∑ j, peg_e p k (peg_idx m) j :=
        Finset.sum_le_sum (fun j _ => peg_exp_le m j)
    _ = p ^ (k - 1) - 1 := peg_sum_e _

theorem peg_X_apply_of_eq {j : ZMod p} {v : PegV p k} {m : PegMon p k}
    (h : peg_exp m j = 0) : peg_X j v m = 0 := by
  rw [peg_X_apply]; simp [h]

theorem peg_X_apply_of_ne {j : ZMod p} {v : PegV p k} {m : PegMon p k}
    (h : peg_exp m j ≠ 0) (hf : ∀ t, (Pi.single j (1 : ℕ) : ZMod p → ℕ) t ≤ peg_exp m t) :
    peg_X j v m = v (peg_subMon m ((Pi.single j (1 : ℕ) : ZMod p → ℕ)) hf) := by
  rw [peg_X_apply]; simp [h]

/-- x_a 与 x_b 交换。 -/
theorem peg_X_commute (a b : ZMod p) :
    Commute (peg_X a : Module.End (ZMod p) (PegV p k)) (peg_X b) := by
  by_cases hab : a = b
  · subst hab; exact Commute.refl _
  · rw [Commute, SemiconjBy]
    apply LinearMap.ext; intro v; funext m
    simp only [Module.End.mul_apply]
    by_cases ha : peg_exp m a = 0
    · rw [peg_X_apply_of_eq ha]
      by_cases hb : peg_exp m b = 0
      · rw [peg_X_apply_of_eq hb]
      · rw [peg_X_apply_of_ne hb (fun t => by
          by_cases ht : t = b
          · subst ht; simp [Pi.single_eq_same]; omega
          · simp [Pi.single_eq_of_ne ht])]
        symm
        apply peg_X_apply_of_eq
        simp [peg_exp_subMon, Pi.sub_apply, Pi.single_eq_of_ne hab, ha]
    · by_cases hb : peg_exp m b = 0
      · rw [peg_X_apply_of_eq hb]
        rw [peg_X_apply_of_ne ha (fun t => by
          by_cases ht : t = a
          · subst ht; simp [Pi.single_eq_same]; omega
          · simp [Pi.single_eq_of_ne ht])]
        apply peg_X_apply_of_eq
        simp [peg_exp_subMon, Pi.sub_apply,
          Pi.single_eq_of_ne (Ne.symm hab), hb]
      · have hfa : ∀ t, (Pi.single a (1 : ℕ) : ZMod p → ℕ) t ≤ peg_exp m t := fun t => by
          by_cases ht : t = a
          · subst ht; simp [Pi.single_eq_same]; omega
          · simp [Pi.single_eq_of_ne ht]
        have hfb : ∀ t, (Pi.single b (1 : ℕ) : ZMod p → ℕ) t ≤ peg_exp m t := fun t => by
          by_cases ht : t = b
          · subst ht; simp [Pi.single_eq_same]; omega
          · simp [Pi.single_eq_of_ne ht]
        rw [peg_X_apply_of_ne ha hfa, peg_X_apply_of_ne hb hfb]
        have ha' : peg_exp (peg_subMon m ((Pi.single a (1 : ℕ) : ZMod p → ℕ)) hfa) b ≠ 0 := by
          simp [peg_exp_subMon, Pi.sub_apply, Pi.single_eq_of_ne (Ne.symm hab), hb]
        have hb' : peg_exp (peg_subMon m ((Pi.single b (1 : ℕ) : ZMod p → ℕ)) hfb) a ≠ 0 := by
          simp [peg_exp_subMon, Pi.sub_apply, Pi.single_eq_of_ne hab, ha]
        rw [peg_X_apply_of_ne ha' (fun t => by
              by_cases ht : t = b
              · subst ht
                simp [peg_exp_subMon, Pi.sub_apply, Pi.single_eq_same,
                  Pi.single_eq_of_ne (Ne.symm hab)]
                omega
              · simp [Pi.single_eq_of_ne ht]),
          peg_X_apply_of_ne hb' (fun t => by
              by_cases ht : t = a
              · subst ht
                simp [peg_exp_subMon, Pi.sub_apply, Pi.single_eq_same,
                  Pi.single_eq_of_ne hab]
                omega
              · simp [Pi.single_eq_of_ne ht])]
        congr 1
        refine peg_mon_ext rfl ?_
        funext t
        simp only [peg_exp_subMon, Pi.sub_apply, Pi.single_apply]
        split_ifs <;> omega

theorem peg_subMon_zero (m : PegMon p k) (hf : ∀ t, (0 : ZMod p → ℕ) t ≤ peg_exp m t) :
    peg_subMon m 0 hf = m := by
  refine peg_mon_ext rfl ?_
  funext t
  simp [peg_exp_subMon]

/-- (x_j)^n 的作用：指数足够时移位 n，不足时为零。 -/
theorem peg_X_pow_apply_of_le {j : ZMod p} {n : ℕ} {v : PegV p k} {m : PegMon p k}
    (h : n ≤ peg_exp m j) (hf : ∀ t, (Pi.single j n : ZMod p → ℕ) t ≤ peg_exp m t) :
    (((peg_X j) ^ n) v) m = v (peg_subMon m ((Pi.single j n : ZMod p → ℕ)) hf) := by
  induction n generalizing v m with
  | zero =>
    simp only [pow_zero, Module.End.one_apply]
    congr 1
    refine peg_mon_ext rfl ?_
    funext t
    simp [peg_exp_subMon, Pi.single_apply]
  | succ n ih =>
    have hexp : peg_exp m j ≠ 0 := by omega
    have hf1 : ∀ t, (Pi.single j (1 : ℕ) : ZMod p → ℕ) t ≤ peg_exp m t := fun t => by
      by_cases ht : t = j
      · subst ht; simp [Pi.single_eq_same]; omega
      · simp [Pi.single_eq_of_ne ht]
    rw [pow_succ', Module.End.mul_apply, peg_X_apply_of_ne hexp hf1]
    have h' : n ≤ peg_exp (peg_subMon m ((Pi.single j (1 : ℕ) : ZMod p → ℕ)) hf1) j := by
      simp [peg_exp_subMon, Pi.sub_apply, Pi.single_eq_same]
      omega
    rw [ih h' (fun t => by
      by_cases ht : t = j
      · subst ht
        simp [peg_exp_subMon, Pi.sub_apply, Pi.single_eq_same]
        omega
      · simp [Pi.single_eq_of_ne ht])]
    congr 1
    refine peg_mon_ext rfl ?_
    funext t
    simp only [peg_exp_subMon, Pi.sub_apply, Pi.single_apply]
    split_ifs <;> omega

theorem peg_X_pow_apply_of_gt {j : ZMod p} {n : ℕ} {v : PegV p k} {m : PegMon p k}
    (h : peg_exp m j < n) : (((peg_X j) ^ n) v) m = 0 := by
  induction n generalizing v m with
  | zero => omega
  | succ n ih =>
    by_cases hexp : peg_exp m j = 0
    · rw [pow_succ', Module.End.mul_apply, peg_X_apply_of_eq hexp]
    · have hf1 : ∀ t, (Pi.single j (1 : ℕ) : ZMod p → ℕ) t ≤ peg_exp m t := fun t => by
        by_cases ht : t = j
        · subst ht; simp [Pi.single_eq_same]; omega
        · simp [Pi.single_eq_of_ne ht]
      rw [pow_succ', Module.End.mul_apply, peg_X_apply_of_ne hexp hf1]
      apply ih
      simp [peg_exp_subMon, Pi.sub_apply, Pi.single_eq_same]
      omega

theorem peg_pairwise_Xpow (f : ZMod p → ℕ) :
    ((Finset.univ : Finset (ZMod p)) : Set (ZMod p)).Pairwise (Function.onFun Commute
      (fun j => (peg_X j : Module.End (ZMod p) (PegV p k)) ^ (f j))) := by
  intro a _ b _ _
  exact (peg_X_commute a b).pow_pow _ _

/-- ∏_j x_j^{f_j}（非交换积，各因子交换）。 -/
def peg_Xpow (f : ZMod p → ℕ) : Module.End (ZMod p) (PegV p k) :=
  Finset.univ.noncommProd (fun j => (peg_X j) ^ (f j)) (peg_pairwise_Xpow f)

theorem peg_prod_Xpow_apply_of_le (s : Finset (ZMod p)) (f : ZMod p → ℕ)
    (hc : (s : Set (ZMod p)).Pairwise (Function.onFun Commute
      (fun j => (peg_X j : Module.End (ZMod p) (PegV p k)) ^ (f j))))
    {v : PegV p k} {m : PegMon p k} (h : ∀ j ∈ s, f j ≤ peg_exp m j) :
    (s.noncommProd (fun j => (peg_X j) ^ (f j)) hc v) m =
      v (peg_subMon m (∑ j ∈ s, Pi.single j (f j)) (fun t => by
        rw [Finset.sum_apply, Finset.sum_pi_single]
        split_ifs with ht
        · exact h t ht
        · exact Nat.zero_le _)) := by
  revert hc h
  induction s using Finset.cons_induction generalizing v m with
  | empty =>
    intro hc h
    simp [peg_subMon_zero]
  | cons a0 s0 ha ih =>
    intro hc h
    rw [Finset.noncommProd_cons, Module.End.mul_apply]
    have hfa : ∀ t, (Pi.single a0 (f a0) : ZMod p → ℕ) t ≤ peg_exp m t := fun t => by
      by_cases ht : t = a0
      · rw [ht]
        simp [Pi.single_eq_same]
        exact h a0 (Finset.mem_cons_self a0 s0)
      · simp [Pi.single_eq_of_ne ht]
    rw [peg_X_pow_apply_of_le (h a0 (Finset.mem_cons_self a0 s0)) hfa]
    have h' : ∀ j ∈ s0, f j ≤ peg_exp (peg_subMon m ((Pi.single a0 (f a0) : ZMod p → ℕ)) hfa) j := by
      intro j hj
      have hja : j ≠ a0 := fun hcon => ha (hcon ▸ hj)
      simp [peg_exp_subMon, Pi.sub_apply, Pi.single_eq_of_ne hja]
      exact h j (Finset.mem_cons_of_mem hj)
    rw [ih _ h']
    congr 1
    refine peg_mon_ext rfl ?_
    funext t
    simp only [peg_exp_subMon, Pi.sub_apply, Finset.sum_cons, Pi.add_apply,
      Finset.sum_apply, Finset.sum_pi_single]
    by_cases hta : t = a0
    · subst hta
      simp [ha, Pi.single_eq_same]
    · have hSt : (if t ∈ s0 then f t else 0) ≤ peg_exp m t := by
        split_ifs with ht
        · exact h t (Finset.mem_cons_of_mem ht)
        · exact Nat.zero_le _
      simp only [Pi.single_eq_of_ne hta, Nat.sub_zero, zero_add]

theorem peg_prod_Xpow_apply_of_gt (s : Finset (ZMod p)) (f : ZMod p → ℕ)
    (hc : (s : Set (ZMod p)).Pairwise (Function.onFun Commute
      (fun j => (peg_X j : Module.End (ZMod p) (PegV p k)) ^ (f j))))
    {v : PegV p k} {m : PegMon p k} {j : ZMod p} (hj : j ∈ s)
    (h : peg_exp m j < f j) :
    (s.noncommProd (fun j => (peg_X j) ^ (f j)) hc v) m = 0 := by
  revert hc hj h
  induction s using Finset.cons_induction generalizing v m with
  | empty =>
    intro hc hj h
    simp at hj
  | cons a s ha ih =>
    intro hc hj h
    rw [Finset.noncommProd_cons, Module.End.mul_apply]
    by_cases hfa : f a ≤ peg_exp m a
    · have hf : ∀ t, (Pi.single a (f a) : ZMod p → ℕ) t ≤ peg_exp m t := fun t => by
        by_cases ht : t = a
        · subst ht; simp [Pi.single_eq_same]; exact hfa
        · simp [Pi.single_eq_of_ne ht]
      rw [peg_X_pow_apply_of_le hfa hf]
      have hjs : j ∈ s := by
        rcases Finset.mem_cons.mp hj with rfl | hjs
        · omega
        · exact hjs
      have hja : j ≠ a := fun hcon => ha (hcon ▸ hjs)
      apply ih _ hjs
      simp [peg_exp_subMon, Pi.sub_apply, Pi.single_eq_of_ne hja]
      exact h
    · exact peg_X_pow_apply_of_gt (by omega)

theorem peg_Xpow_apply_of_le {f : ZMod p → ℕ} {v : PegV p k} {m : PegMon p k}
    (h : ∀ j, f j ≤ peg_exp m j) :
    (peg_Xpow f v) m = v (peg_subMon m f h) := by
  unfold peg_Xpow
  rw [peg_prod_Xpow_apply_of_le Finset.univ f _ (fun j _ => h j)]
  congr 1
  refine peg_mon_ext rfl ?_
  funext t
  simp [peg_exp_subMon, Fintype.sum_pi_single]

theorem peg_Xpow_apply_of_gt {f : ZMod p → ℕ} {v : PegV p k} {m : PegMon p k}
    {j : ZMod p} (h : peg_exp m j < f j) :
    (peg_Xpow f v) m = 0 := by
  unfold peg_Xpow
  exact peg_prod_Xpow_apply_of_gt Finset.univ f _ (Finset.mem_univ j) h

/-- 算子提升次数至少 d：(Wv)(m) 只依赖 v 在次数 ≤deg m - d 处的值。 -/
def peg_raises (d : ℕ) (W : Module.End (ZMod p) (PegV p k)) : Prop :=
  ∀ (v : PegV p k) (m : PegMon p k),
    (∀ m', peg_idx m' = peg_idx m → peg_deg m' + d ≤ peg_deg m → v m' = 0) →
    (W v) m = 0

theorem peg_raises_mono {d d' : ℕ} (h : d' ≤ d)
    {W : Module.End (ZMod p) (PegV p k)} (hW : peg_raises d W) :
    peg_raises d' W := by
  intro v m hv
  apply hW v m
  intro m' hidx hdeg
  apply hv m' hidx
  omega

theorem peg_raises_zero (d : ℕ) :
    peg_raises d (0 : Module.End (ZMod p) (PegV p k)) := by
  intro v m _
  simp

theorem peg_raises_add {d : ℕ} {W₁ W₂ : Module.End (ZMod p) (PegV p k)}
    (h₁ : peg_raises d W₁) (h₂ : peg_raises d W₂) : peg_raises d (W₁ + W₂) := by
  intro v m hv
  simp [LinearMap.add_apply, Pi.add_apply, h₁ v m hv, h₂ v m hv]

theorem peg_raises_smul {d : ℕ} (c : ZMod p) {W : Module.End (ZMod p) (PegV p k)}
    (hW : peg_raises d W) : peg_raises d (c • W) := by
  intro v m hv
  simp [LinearMap.smul_apply, Pi.smul_apply, hW v m hv]

theorem peg_raises_mul {d₁ d₂ : ℕ} {W₁ W₂ : Module.End (ZMod p) (PegV p k)}
    (h₁ : peg_raises d₁ W₁) (h₂ : peg_raises d₂ W₂) :
    peg_raises (d₁ + d₂) (W₁ * W₂) := by
  intro v m hv
  rw [Module.End.mul_apply]
  apply h₁ _ m
  intro m' hidx hdeg
  apply h₂ v m'
  intro m'' hidx2 hdeg2
  apply hv m'' (hidx2.trans hidx)
  omega

theorem peg_raises_sum {d : ℕ} (s : Finset (ZMod p))
    (f : ZMod p → Module.End (ZMod p) (PegV p k))
    (hf : ∀ j ∈ s, peg_raises d (f j)) : peg_raises d (∑ j ∈ s, f j) := by
  revert hf
  induction s using Finset.induction with
  | empty =>
    intro hf
    simpa using peg_raises_zero d
  | insert a s ha ih =>
    intro hf
    rw [Finset.sum_insert ha]
    exact peg_raises_add (hf a (Finset.mem_insert_self a s))
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

theorem peg_raises_pow {d : ℕ} {W : Module.End (ZMod p) (PegV p k)}
    (hW : peg_raises d W) (n : ℕ) : peg_raises (n * d) (W ^ n) := by
  induction n with
  | zero =>
    intro v m hv
    simp only [pow_zero, Module.End.one_apply, Nat.zero_mul, Nat.add_zero]
    exact hv m rfl (by simp)
  | succ n ih =>
    have h := peg_raises_mul hW ih
    rw [pow_succ']
    convert h using 2
    ring

theorem peg_raises_X (j : ZMod p) : peg_raises 1 (peg_X (p := p) (k := k) j) := by
  intro v m hv
  by_cases hexp : peg_exp m j = 0
  · exact peg_X_apply_of_eq hexp
  · have hf : ∀ t, (Pi.single j (1 : ℕ) : ZMod p → ℕ) t ≤ peg_exp m t := fun t => by
      by_cases ht : t = j
      · subst ht; simp [Pi.single_eq_same]; omega
      · simp [Pi.single_eq_of_ne ht]
    rw [peg_X_apply_of_ne hexp hf]
    apply hv (peg_subMon m _ hf) rfl
    have hdeg : peg_deg (peg_subMon m ((Pi.single j (1 : ℕ) : ZMod p → ℕ)) hf) = peg_deg m - 1 := by
      unfold peg_deg
      rw [peg_exp_subMon]
      simp only [Pi.sub_apply]
      rw [Finset.sum_tsub_distrib Finset.univ (fun t _ => hf t)]
      simp [Finset.sum_pi_single']
    have hge : 1 ≤ peg_deg m := by
      unfold peg_deg
      calc 1 ≤ peg_exp m j := by omega
        _ ≤ ∑ t, peg_exp m t := by
            apply Finset.single_le_sum (fun t _ => Nat.zero_le (peg_exp m t))
            exact Finset.mem_univ j
    omega

/-- 提升次数 ≥q 的算子为零（单项式次数 ≤q-1）。 -/
theorem peg_raises_eq_zero {W : Module.End (ZMod p) (PegV p k)}
    (hW : peg_raises (p ^ (k - 1)) W) : W = 0 := by
  apply LinearMap.ext; intro v; funext m
  have h := hW v m (fun m' _ hdeg => by
    exfalso
    have h1 := peg_deg_le (p := p) (k := k) m
    have h2 : 2 ≤ p ^ (k - 1) := le_trans (peg_hp (p := p)).two_le peg_q_ge_p
    omega)
  simpa using h

/-- 剩余映射坐标：ZMod q → ZMod p，取 val 后模 p。 -/
def peg_red (x : ZMod (p ^ (k - 1))) : ZMod p := ((x.val : ℕ) : ZMod p)

/-- 线性部分 L=∑ ū_j x_j。 -/
def peg_L (u : ZMod p → ZMod (p ^ (k - 1))) : Module.End (ZMod p) (PegV p k) :=
  ∑ j, peg_red (u j) • peg_X j

theorem peg_raises_L (u : ZMod p → ZMod (p ^ (k - 1))) : peg_raises 1 (peg_L u) := by
  unfold peg_L
  exact peg_raises_sum Finset.univ _ (fun j _ =>
    peg_raises_smul _ (peg_raises_X (p := p) (k := k) j))

/-- 单因子展开：(1+x_j)^a = 1 + a·x_j + （提升≥2）。 -/
theorem peg_factor_expand (j : ZMod p) (a : ℕ) :
    ∃ Z : Module.End (ZMod p) (PegV p k), peg_raises 2 Z ∧
      (1 + peg_X (p := p) (k := k) j) ^ a = 1 + (a : ZMod p) • peg_X (p := p) (k := k) j + Z := by
  induction a with
  | zero => exact ⟨0, peg_raises_zero 2, by simp⟩
  | succ a ih =>
    obtain ⟨Z, hZ, h⟩ := ih
    refine ⟨Z + (a : ZMod p) • (peg_X (p := p) (k := k) j) ^ 2 + peg_X (p := p) (k := k) j * Z, ?_, ?_⟩
    · refine peg_raises_add (peg_raises_add hZ ?_) ?_
      · have h2 := peg_raises_pow (peg_raises_X (p := p) (k := k) j) 2
        exact peg_raises_smul _ (by simpa using h2)
      · exact peg_raises_mono (by omega) (peg_raises_mul (peg_raises_X (p := p) (k := k) j) hZ)
    · have hXa : peg_X (p := p) (k := k) j * ((a : ZMod p) • peg_X (p := p) (k := k) j) =
          (a : ZMod p) • (peg_X (p := p) (k := k) j) ^ 2 := by
        rw [mul_smul_comm, pow_two]
      rw [pow_succ', h]
      push_cast
      simp only [mul_add, add_mul, mul_one, one_mul, hXa, add_smul, one_smul]
      abel

theorem peg_commute_factor (a b : ℕ) (x y : ZMod p) :
    Commute ((1 + peg_X x) ^ a : Module.End (ZMod p) (PegV p k))
      ((1 + peg_X y) ^ b) := by
  apply Commute.pow_pow
  apply Commute.add_right (Commute.one_right _)
  apply Commute.add_left (Commute.one_left _)
  exact peg_X_commute x y

theorem peg_pairwise_factor (u : ZMod p → ZMod (p ^ (k - 1))) :
    ((Finset.univ : Finset (ZMod p)) : Set (ZMod p)).Pairwise (Function.onFun Commute
      (fun j => (1 + peg_X j : Module.End (ZMod p) (PegV p k)) ^ (u j).val)) := by
  intro a _ b _ _
  exact peg_commute_factor _ _ a b

/-- H₀ 作用算子 A_u=∏_j (1+x_j)^{u_j}（指数取 val）。 -/
def peg_A (u : ZMod p → ZMod (p ^ (k - 1))) : Module.End (ZMod p) (PegV p k) :=
  Finset.univ.noncommProd (fun j => (1 + peg_X j) ^ (u j).val)
    (peg_pairwise_factor u)

/-- A_u 展开：A_u = 1 + L_u + （提升≥2）。 -/
theorem peg_A_expand (u : ZMod p → ZMod (p ^ (k - 1))) :
    ∃ Z : Module.End (ZMod p) (PegV p k), peg_raises 2 Z ∧
      peg_A u = 1 + peg_L u + Z := by
  have key : ∀ (s : Finset (ZMod p))
      (hc : (s : Set (ZMod p)).Pairwise (Function.onFun Commute
        (fun j => (1 + peg_X j : Module.End (ZMod p) (PegV p k)) ^ (u j).val))),
      ∃ Z : Module.End (ZMod p) (PegV p k), peg_raises 2 Z ∧
        s.noncommProd (fun j => (1 + peg_X j) ^ (u j).val) hc =
          1 + (∑ j ∈ s, peg_red (u j) • peg_X j) + Z := by
    intro s
    induction s using Finset.cons_induction with
    | empty =>
      intro hc
      exact ⟨0, peg_raises_zero 2, by simp⟩
    | cons a s ha ih =>
      intro hc
      obtain ⟨Zs, hZs, hs⟩ := ih _
      obtain ⟨Za, hZa, hfa⟩ := peg_factor_expand (p := p) (k := k) a (u a).val
      have hℓ : peg_raises 1 (peg_red (u a) • peg_X a) :=
        peg_raises_smul _ (peg_raises_X (p := p) (k := k) a)
      have hL : peg_raises 1 (∑ j ∈ s, peg_red (u j) • peg_X j) :=
        peg_raises_sum s _ (fun j _ => peg_raises_smul _ (peg_raises_X (p := p) (k := k) j))
      refine ⟨Za + Zs + (peg_red (u a) • peg_X a) * (∑ j ∈ s, peg_red (u j) • peg_X j)
        + (peg_red (u a) • peg_X a) * Zs + Za * (∑ j ∈ s, peg_red (u j) • peg_X j)
        + Za * Zs, ?_, ?_⟩
      · refine peg_raises_add (peg_raises_add (peg_raises_add (peg_raises_add
          (peg_raises_add hZa hZs) ?_) ?_) ?_) ?_
        · simpa using peg_raises_mul hℓ hL
        · exact peg_raises_mono (by omega) (peg_raises_mul hℓ hZs)
        · exact peg_raises_mono (by omega) (peg_raises_mul hZa hL)
        · exact peg_raises_mono (by omega) (peg_raises_mul hZa hZs)
      · rw [Finset.noncommProd_cons, hs]
        have hfa' : (1 + peg_X a) ^ (u a).val =
            1 + peg_red (u a) • peg_X a + Za := hfa
        rw [hfa', Finset.sum_cons]
        simp only [mul_add, add_mul, mul_one, one_mul]
        abel
  obtain ⟨Z, hZ, h⟩ := key Finset.univ _
  exact ⟨Z, hZ, h⟩

/-- z 的 V 分量：C·∑_i m_i v_i。 -/
def peg_zv : PegV p k :=
  fun m => if m = peg_topMon (peg_idx m) then peg_C p k else 0

theorem peg_deg_topMon (i : ZMod p) : peg_deg (peg_topMon (p := p) (k := k) i) = p ^ (k - 1) - 1 := by
  unfold peg_deg peg_topMon
  simp only [peg_exp_mon]
  exact peg_sum_e i

theorem peg_deg_subMon_single {j : ZMod p} {m : PegMon p k}
    (hf : ∀ t, (Pi.single j (1 : ℕ) : ZMod p → ℕ) t ≤ peg_exp m t) :
    peg_deg (peg_subMon m (Pi.single j (1 : ℕ) : ZMod p → ℕ) hf) = peg_deg m - 1 := by
  unfold peg_deg
  rw [peg_exp_subMon]
  simp only [Pi.sub_apply]
  rw [Finset.sum_tsub_distrib Finset.univ (fun t _ => hf t)]
  simp [Finset.sum_pi_single']

theorem peg_X_zv (j : ZMod p) : peg_X (p := p) (k := k) j peg_zv = 0 := by
  funext m
  by_cases hexp : peg_exp m j = 0
  · rw [peg_X_apply_of_eq hexp]; rfl
  · have hf : ∀ t, (Pi.single j (1 : ℕ) : ZMod p → ℕ) t ≤ peg_exp m t := fun t => by
      by_cases ht : t = j
      · rw [ht]; simp [Pi.single_eq_same]; omega
      · simp [Pi.single_eq_of_ne ht]
    rw [peg_X_apply_of_ne hexp hf]
    unfold peg_zv
    rw [if_neg]
    · rfl
    · intro hcon
      have hdeg := congrArg peg_deg hcon
      rw [peg_deg_subMon_single hf, peg_deg_topMon] at hdeg
      have h1 := peg_deg_le (p := p) (k := k) m
      have h2 : 2 ≤ p ^ (k - 1) := le_trans (peg_hp (p := p)).two_le peg_q_ge_p
      have h3 : 1 ≤ peg_deg m := by
        unfold peg_deg
        calc 1 ≤ peg_exp m j := by omega
          _ ≤ ∑ t, peg_exp m t := by
              apply Finset.single_le_sum (fun t _ => Nat.zero_le (peg_exp m t))
              exact Finset.mem_univ j
      omega

theorem peg_const_zv (i : ZMod p) : peg_const (peg_zv (p := p) (k := k)) i = 0 := by
  unfold peg_const peg_zv
  rw [if_neg]
  intro hcon
  have h := congrArg (fun m => peg_exp m (i + 1)) hcon
  simp only [peg_zeroMon, peg_topMon, peg_idx_mon, peg_exp_mon, Pi.zero_apply,
    peg_e_succ] at h
  have hq : p ≤ p ^ (k - 1) := peg_q_ge_p
  omega

theorem peg_zv_topMon (i : ZMod p) : peg_zv (peg_topMon (p := p) (k := k) i) = peg_C p k := by
  unfold peg_zv
  simp [peg_topMon]

theorem peg_zv_apply (m : PegMon p k) :
    peg_zv m = if peg_exp m = peg_e p k (peg_idx m) then peg_C p k else 0 := by
  unfold peg_zv
  by_cases h : m = peg_topMon (peg_idx m)
  · rw [if_pos h, if_pos]
    rw [h]
    rfl
  · rw [if_neg h, if_neg]
    intro hexp
    apply h
    refine peg_mon_ext rfl ?_
    rw [hexp]
    rfl

/-- (1+x_j)^q=1：特征 p 下 (1+X)^q=1+X^q 且 x_j^q=0。 -/
theorem peg_one_add_X_pow_q (j : ZMod p) :
    (1 + peg_X (p := p) (k := k) j) ^ (p ^ (k - 1)) = 1 := by
  have hpoly : (1 + Polynomial.X : (ZMod p)[X]) ^ (p ^ (k - 1)) =
      1 + Polynomial.X ^ (p ^ (k - 1)) := by
    have h := add_pow_char_pow (1 : (ZMod p)[X]) Polynomial.X p (k - 1)
    simpa using h
  have hXq : (peg_X (p := p) (k := k) j) ^ (p ^ (k - 1)) = 0 := by
    apply LinearMap.ext; intro v; funext m
    have hlt : peg_exp m j < p ^ (k - 1) :=
      lt_of_le_of_lt (peg_exp_le m j) (peg_e_lt_q _ _)
    rw [peg_X_pow_apply_of_gt hlt]
    rfl
  have h := congrArg (Polynomial.aeval (peg_X (p := p) (k := k) j)) hpoly
  simp only [map_add, map_pow, map_one, Polynomial.aeval_X] at h
  rw [hXq, add_zero] at h
  exact h

theorem peg_factor_pow_add_val (j : ZMod p) (x y : ZMod (p ^ (k - 1))) :
    (1 + peg_X (p := p) (k := k) j) ^ (x + y).val =
      (1 + peg_X (p := p) (k := k) j) ^ x.val *
        (1 + peg_X (p := p) (k := k) j) ^ y.val := by
  have hdecomp : x.val + y.val =
      p ^ (k - 1) * ((x.val + y.val) / p ^ (k - 1)) + (x.val + y.val) % p ^ (k - 1) :=
    (Nat.div_add_mod _ _).symm
  calc (1 + peg_X (p := p) (k := k) j) ^ (x + y).val
      = (1 + peg_X (p := p) (k := k) j) ^ (x.val + y.val) := by
        rw [hdecomp, pow_add, pow_mul, peg_one_add_X_pow_q, one_pow, one_mul,
          ← ZMod.val_add]
    _ = _ := pow_add _ _ _

theorem peg_A_add (u t : ZMod p → ZMod (p ^ (k - 1))) :
    peg_A (u + t) = peg_A u * peg_A t := by
  unfold peg_A
  calc Finset.univ.noncommProd
        (fun j => (1 + peg_X (p := p) (k := k) j) ^ ((u + t) j).val)
        (peg_pairwise_factor (u + t))
      = Finset.univ.noncommProd
          ((fun j => (1 + peg_X (p := p) (k := k) j) ^ (u j).val) *
            (fun j => (1 + peg_X (p := p) (k := k) j) ^ (t j).val))
          (by
            intro a _ b _ _
            show Commute ((1 + peg_X (p := p) (k := k) a) ^ (u a).val *
              (1 + peg_X (p := p) (k := k) a) ^ (t a).val)
              ((1 + peg_X (p := p) (k := k) b) ^ (u b).val *
              (1 + peg_X (p := p) (k := k) b) ^ (t b).val)
            apply Commute.mul_left <;> apply Commute.mul_right <;>
              exact peg_commute_factor _ _ a b) := by
        apply Finset.noncommProd_congr rfl
        intro j _
        simp only [Pi.mul_apply, Pi.add_apply]
        exact peg_factor_pow_add_val j (u j) (t j)
    _ = Finset.univ.noncommProd
          (fun j => (1 + peg_X (p := p) (k := k) j) ^ (u j).val)
          (peg_pairwise_factor u) *
        Finset.univ.noncommProd
          (fun j => (1 + peg_X (p := p) (k := k) j) ^ (t j).val)
          (peg_pairwise_factor t) := by
        apply Finset.noncommProd_mul_distrib
        intro a _ b _ _
        exact peg_commute_factor _ _ a b

theorem peg_prod_eq_one (s : Finset (ZMod p))
    (f : ZMod p → Module.End (ZMod p) (PegV p k))
    (hc : (s : Set (ZMod p)).Pairwise (Function.onFun Commute f))
    (h : ∀ j ∈ s, f j = 1) : s.noncommProd f hc = 1 := by
  revert hc h
  induction s using Finset.cons_induction with
  | empty =>
    intro hc h
    simp
  | cons a s ha ih =>
    intro hc h
    rw [Finset.noncommProd_cons, h a (Finset.mem_cons_self a s), one_mul,
      ih _ (fun j hj => h j (Finset.mem_cons_of_mem hj))]

theorem peg_A_zero : peg_A (0 : ZMod p → ZMod (p ^ (k - 1))) = 1 := by
  unfold peg_A
  apply peg_prod_eq_one
  intro j _
  simp

theorem peg_A_nsmul (n : ℕ) (u : ZMod p → ZMod (p ^ (k - 1))) :
    peg_A (n • u) = (peg_A u) ^ n := by
  induction n with
  | zero => simp [peg_A_zero]
  | succ n ih =>
    rw [succ_nsmul, peg_A_add, ih, pow_succ]

theorem peg_prod_presConst (s : Finset (ZMod p))
    (f : ZMod p → Module.End (ZMod p) (PegV p k))
    (hc : (s : Set (ZMod p)).Pairwise (Function.onFun Commute f))
    (h : ∀ j ∈ s, ∀ (v : PegV p k) (i : ZMod p),
      peg_const (f j v) i = peg_const v i) :
    ∀ (v : PegV p k) (i : ZMod p),
      peg_const (s.noncommProd f hc v) i = peg_const v i := by
  revert hc h
  induction s using Finset.cons_induction with
  | empty =>
    intro hc h v i
    simp [peg_const]
  | cons a s ha ih =>
    intro hc h v i
    rw [Finset.noncommProd_cons, Module.End.mul_apply,
      h a (Finset.mem_cons_self a s),
      ih _ (fun j hj => h j (Finset.mem_cons_of_mem hj))]

theorem peg_factor_presConst (j : ZMod p) (a : ℕ) (v : PegV p k) (i : ZMod p) :
    peg_const (((1 + peg_X (p := p) (k := k) j) ^ a) v) i = peg_const v i := by
  induction a generalizing v with
  | zero => simp
  | succ a ih =>
    have step : ∀ w : PegV p k,
        peg_const ((1 + peg_X (p := p) (k := k) j) w) i = peg_const w i := by
      intro w
      unfold peg_const
      simp only [LinearMap.add_apply, Pi.add_apply, Module.End.one_apply]
      rw [peg_X_apply_of_eq (by simp [peg_zeroMon]), add_zero]
    rw [pow_succ', Module.End.mul_apply, step, ih]

theorem peg_const_A (u : ZMod p → ZMod (p ^ (k - 1))) (v : PegV p k) (i : ZMod p) :
    peg_const (peg_A u v) i = peg_const v i := by
  unfold peg_A
  exact peg_prod_presConst Finset.univ _ _ (fun j _ v i =>
    peg_factor_presConst j _ v i) v i

theorem peg_prod_fix (s : Finset (ZMod p))
    (f : ZMod p → Module.End (ZMod p) (PegV p k))
    (hc : (s : Set (ZMod p)).Pairwise (Function.onFun Commute f))
    {v : PegV p k} (h : ∀ j ∈ s, f j v = v) :
    s.noncommProd f hc v = v := by
  revert hc h
  induction s using Finset.cons_induction with
  | empty =>
    intro hc h
    simp
  | cons a s ha ih =>
    intro hc h
    rw [Finset.noncommProd_cons, Module.End.mul_apply,
      ih _ (fun j hj => h j (Finset.mem_cons_of_mem hj)),
      h a (Finset.mem_cons_self a s)]

theorem peg_factor_fix_zv (j : ZMod p) (a : ℕ) :
    ((1 + peg_X (p := p) (k := k) j) ^ a) peg_zv = peg_zv := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ', Module.End.mul_apply, ih]
    funext m
    simp only [LinearMap.add_apply, Pi.add_apply, Module.End.one_apply, peg_X_zv,
      Pi.zero_apply, add_zero]

theorem peg_A_zv (u : ZMod p → ZMod (p ^ (k - 1))) : peg_A u peg_zv = peg_zv := by
  unfold peg_A
  exact peg_prod_fix Finset.univ _ _ (fun j _ => peg_factor_fix_zv j _)

theorem peg_red_zero : peg_red (0 : ZMod (p ^ (k - 1))) = 0 := by
  simp [peg_red]

theorem peg_red_add (x y : ZMod (p ^ (k - 1))) :
    peg_red (x + y) = peg_red x + peg_red y := by
  unfold peg_red
  rw [ZMod.val_add]
  have hmodeq : (((x.val + y.val) % p ^ (k - 1) : ℕ) : ZMod p) =
      ((x.val + y.val : ℕ) : ZMod p) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr
      ((Nat.mod_modEq _ _).of_dvd peg_p_dvd_q)
  rw [hmodeq]
  push_cast
  ring

theorem peg_red_neg (x : ZMod (p ^ (k - 1))) : peg_red (-x) = -peg_red x := by
  have h : peg_red (-x) + peg_red x = 0 := by
    rw [← peg_red_add, neg_add_cancel, peg_red_zero]
  exact eq_neg_of_add_eq_zero_left h

theorem peg_red_natCast (n : ℕ) :
    peg_red (n : ZMod (p ^ (k - 1))) = (n : ZMod p) := by
  unfold peg_red
  rw [ZMod.val_natCast]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr
    ((Nat.mod_modEq _ _).of_dvd peg_p_dvd_q)

theorem peg_red_one : peg_red (1 : ZMod (p ^ (k - 1))) = 1 := by
  have h := peg_red_natCast (p := p) (k := k) 1
  simpa using h

/-- 几何级数恒等式：∑_{s<q} T^s = (T-1)^(q-1)（特征 p 多项式恒等式）。 -/
theorem peg_geom (T : Module.End (ZMod p) (PegV p k)) :
    ∑ s ∈ Finset.range (p ^ (k - 1)), T ^ s = (T - 1) ^ (p ^ (k - 1) - 1) := by
  have hq : 0 < p ^ (k - 1) := peg_q_pos
  have hpoly : ∑ s ∈ Finset.range (p ^ (k - 1)), (Polynomial.X : (ZMod p)[X]) ^ s =
      (Polynomial.X - 1) ^ (p ^ (k - 1) - 1) := by
    apply mul_right_cancel₀ (b := (Polynomial.X - 1 : (ZMod p)[X]))
    · have h := Polynomial.X_sub_C_ne_zero (1 : ZMod p)
      simpa using h
    · calc (∑ s ∈ Finset.range (p ^ (k - 1)), (Polynomial.X : (ZMod p)[X]) ^ s) *
            (Polynomial.X - 1)
          = Polynomial.X ^ (p ^ (k - 1)) - 1 := geom_sum_mul _ _
        _ = (Polynomial.X - 1) ^ (p ^ (k - 1) - 1) * (Polynomial.X - 1) := by
            rw [← pow_succ, Nat.sub_add_cancel hq]
            have h := sub_pow_char_pow (Polynomial.X : (ZMod p)[X]) 1 (k - 1)
            simpa using h.symm
  have h := congrArg (Polynomial.aeval T) hpoly
  simpa [map_sum, map_pow, map_sub] using h

theorem peg_commute_smul_of_commute {W₁ W₂ : Module.End (ZMod p) (PegV p k)}
    (h : Commute W₁ W₂) (c d : ZMod p) : Commute (c • W₁) (d • W₂) := by
  rw [Commute, SemiconjBy, smul_mul_assoc, mul_smul_comm, smul_smul,
    smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm c d, h.eq]

theorem peg_commute_smul_X (a b : ZMod p) (c d : ZMod p) :
    Commute (c • peg_X (p := p) (k := k) a) (d • peg_X (p := p) (k := k) b) :=
  peg_commute_smul_of_commute (peg_X_commute a b) c d

theorem peg_prod_smul (s : Finset (ZMod p)) (c : ZMod p → ZMod p)
    (f : ZMod p → Module.End (ZMod p) (PegV p k))
    (hc : (s : Set (ZMod p)).Pairwise (Function.onFun Commute (fun j => c j • f j)))
    (hc' : (s : Set (ZMod p)).Pairwise (Function.onFun Commute f)) :
    s.noncommProd (fun j => c j • f j) hc =
      (∏ j ∈ s, c j) • s.noncommProd f hc' := by
  revert hc hc'
  induction s using Finset.cons_induction with
  | empty =>
    intro hc hc'
    simp
  | cons a s ha ih =>
    intro hc hc'
    rw [Finset.noncommProd_cons, Finset.noncommProd_cons, ih _ _, Finset.prod_cons,
      smul_mul_assoc, mul_smul_comm, smul_smul]

theorem peg_natCast_End_apply (n : ℕ) (W : Module.End (ZMod p) (PegV p k))
    (v : PegV p k) (m : PegMon p k) :
    (((n : Module.End (ZMod p) (PegV p k)) * W) v) m = (n : ZMod p) * (W v m) := by
  have h1 : ((n : Module.End (ZMod p) (PegV p k)) * W) = n • W := by
    rw [← nsmul_eq_mul]
  rw [h1]
  simp [nsmul_eq_mul]

/-- 多项式展开中一项在单项式 m 处的取值：只有 k=e_i 且 m 为顶单项式时非零。 -/
theorem peg_multi_term (u : ZMod p → ZMod (p ^ (k - 1))) (v : PegV p k)
    (m : PegMon p k) (kk : ZMod p → ℕ)
    (hkk : kk ∈ Finset.univ.piAntidiag (p ^ (k - 1) - 1))
    (hc : ((Finset.univ : Finset (ZMod p)) : Set (ZMod p)).Pairwise
      (Function.onFun Commute
        (fun j => (peg_red (u j) • peg_X (p := p) (k := k) j) ^ (kk j)))) :
    (((Nat.multinomial Finset.univ kk : Module.End (ZMod p) (PegV p k)) *
      Finset.univ.noncommProd
        (fun j => (peg_red (u j) • peg_X (p := p) (k := k) j) ^ (kk j)) hc) v) m =
      if kk = peg_e p k (peg_idx m) ∧ peg_exp m = peg_e p k (peg_idx m) then
        peg_C p k * (∏ j, peg_red (u j) ^ (peg_e p k (peg_idx m) j)) *
          v (peg_zeroMon (peg_idx m))
      else 0 := by
  have hsumkk : ∑ j, kk j = p ^ (k - 1) - 1 := (Finset.mem_piAntidiag.mp hkk).1
  have hW : Finset.univ.noncommProd
        (fun j => (peg_red (u j) • peg_X (p := p) (k := k) j) ^ (kk j)) hc =
      (∏ j, peg_red (u j) ^ (kk j)) • peg_Xpow kk := by
    calc Finset.univ.noncommProd
          (fun j => (peg_red (u j) • peg_X (p := p) (k := k) j) ^ (kk j)) hc
        = Finset.univ.noncommProd
            (fun j => peg_red (u j) ^ (kk j) • (peg_X (p := p) (k := k) j) ^ (kk j))
            (by
              intro a _ b _ _
              exact peg_commute_smul_of_commute ((peg_X_commute a b).pow_pow _ _) _ _) := by
          apply Finset.noncommProd_congr rfl
          intro j _
          exact smul_pow _ _ _
      _ = (∏ j, peg_red (u j) ^ (kk j)) • peg_Xpow kk :=
          peg_prod_smul Finset.univ _ _ _ _
  rw [hW, peg_natCast_End_apply]
  by_cases hcase : kk = peg_e p k (peg_idx m) ∧ peg_exp m = peg_e p k (peg_idx m)
  · rw [if_pos hcase]
    obtain ⟨rfl, hexp⟩ := hcase
    have hle : ∀ j, peg_e p k (peg_idx m) j ≤ peg_exp m j := fun j => by
      rw [hexp]
    rw [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
      peg_Xpow_apply_of_le hle]
    have hsub : peg_subMon m (peg_e p k (peg_idx m)) hle =
        peg_zeroMon (peg_idx m) := by
      refine peg_mon_ext rfl ?_
      funext t
      simp [peg_exp_subMon, peg_zeroMon, hexp]
    rw [hsub, peg_multinomial_e]
    unfold peg_C
    ring
  · rw [if_neg hcase]
    have hnotle : ¬ ∀ j, kk j ≤ peg_exp m j := by
      intro hle
      apply hcase
      have hsumexp : ∑ j, peg_exp m j = p ^ (k - 1) - 1 := by
        have h1 : ∑ j, kk j ≤ ∑ j, peg_exp m j :=
          Finset.sum_le_sum (fun j _ => hle j)
        have h2 : ∑ j, peg_exp m j ≤ p ^ (k - 1) - 1 := peg_deg_le m
        omega
      have hexp : peg_exp m = peg_e p k (peg_idx m) := by
        funext j
        have h := (Finset.sum_eq_sum_iff_of_le
          (s := Finset.univ) (f := peg_exp m) (g := peg_e p k (peg_idx m))
          (fun j _ => peg_exp_le m j)).mp (by rw [hsumexp, peg_sum_e])
        exact h j (Finset.mem_univ j)
      have hkk_eq : kk = peg_exp m := by
        funext j
        have h := (Finset.sum_eq_sum_iff_of_le
          (s := Finset.univ) (f := kk) (g := peg_exp m)
          (fun j _ => hle j)).mp (by rw [hsumkk, hsumexp])
        exact h j (Finset.mem_univ j)
      exact ⟨by rw [hkk_eq, hexp], hexp⟩
    push_neg at hnotle
    obtain ⟨j, hj⟩ := hnotle
    rw [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
      peg_Xpow_apply_of_gt hj, mul_zero, mul_zero]

/-- 顶系数计算：(L_u)^(q-1) 在顶单项式处为 C·(∏_j ū_j^{e_ij})·c_i(v)，
其余单项式处为零。 -/
theorem peg_L_pow_apply (u : ZMod p → ZMod (p ^ (k - 1))) (v : PegV p k)
    (m : PegMon p k) :
    (((peg_L u) ^ (p ^ (k - 1) - 1)) v) m =
      if peg_exp m = peg_e p k (peg_idx m) then
        peg_C p k * (∏ j, peg_red (u j) ^ (peg_e p k (peg_idx m) j)) *
          v (peg_zeroMon (peg_idx m))
      else 0 := by
  have hc : ((Finset.univ : Finset (ZMod p)) : Set (ZMod p)).Pairwise
      (Function.onFun Commute
        (fun j => peg_red (u j) • peg_X (p := p) (k := k) j)) := by
    intro a _ b _ _
    exact peg_commute_smul_X a b _ _
  have hmulti := Finset.sum_pow_eq_sum_piAntidiag_of_commute Finset.univ
    (fun j => peg_red (u j) • peg_X (p := p) (k := k) j) hc (p ^ (k - 1) - 1)
  unfold peg_L
  rw [hmulti]
  simp only [LinearMap.sum_apply, Finset.sum_apply]
  by_cases hexp : peg_exp m = peg_e p k (peg_idx m)
  · rw [if_pos hexp]
    rw [Finset.sum_eq_single (peg_e p k (peg_idx m))]
    · rw [peg_multi_term u v m _ (by
          rw [Finset.mem_piAntidiag]
          exact ⟨peg_sum_e _, fun j _ => Finset.mem_univ j⟩) _,
        if_pos ⟨rfl, hexp⟩]
    · intro kk hkk hne
      rw [peg_multi_term u v m kk hkk _, if_neg]
      rintro ⟨h1, -⟩
      exact hne h1
    · intro hnotmem
      exfalso
      apply hnotmem
      rw [Finset.mem_piAntidiag]
      exact ⟨peg_sum_e _, fun j _ => Finset.mem_univ j⟩
  · rw [if_neg hexp]
    apply Finset.sum_eq_zero
    intro kk hkk
    rw [peg_multi_term u v m kk hkk _, if_neg]
    rintro ⟨-, h2⟩
    exact hexp h2

/-- (L+Z)^n = L^n + （提升≥n+1），L 提升1、Z 提升2。 -/
theorem peg_pow_add_raises {L Z : Module.End (ZMod p) (PegV p k)}
    (hL : peg_raises 1 L) (hZ : peg_raises 2 Z) (n : ℕ) :
    ∃ W : Module.End (ZMod p) (PegV p k), peg_raises (n + 1) W ∧
      (L + Z) ^ n = L ^ n + W := by
  induction n with
  | zero => exact ⟨0, peg_raises_zero 1, by simp⟩
  | succ n ih =>
    obtain ⟨W, hW, h⟩ := ih
    refine ⟨L * W + Z * L ^ n + Z * W, ?_, ?_⟩
    · refine peg_raises_add (peg_raises_add ?_ ?_) ?_
      · exact peg_raises_mono (by omega) (peg_raises_mul hL hW)
      · have hLn : peg_raises n (L ^ n) := by
          simpa using peg_raises_pow hL n
        have := peg_raises_mul hZ hLn
        exact peg_raises_mono (by omega) this
      · exact peg_raises_mono (by omega) (peg_raises_mul hZ hW)
    · rw [pow_succ', h, pow_succ']
      simp only [mul_add, add_mul]
      abel

/-- (A_u-1)^(q-1) 的顶系数计算。 -/
theorem peg_A_sub_one_pow_apply (u : ZMod p → ZMod (p ^ (k - 1)))
    (v : PegV p k) (m : PegMon p k) :
    (((peg_A u - 1) ^ (p ^ (k - 1) - 1)) v) m =
      if peg_exp m = peg_e p k (peg_idx m) then
        peg_C p k * (∏ j, peg_red (u j) ^ (peg_e p k (peg_idx m) j)) *
          v (peg_zeroMon (peg_idx m))
      else 0 := by
  obtain ⟨Z, hZ, hA⟩ := peg_A_expand u
  have hY : peg_A u - 1 = peg_L u + Z := by
    rw [hA]
    abel
  obtain ⟨W, hW, hpow⟩ := peg_pow_add_raises (peg_raises_L u) hZ (p ^ (k - 1) - 1)
  have hW0 : W = 0 := by
    apply peg_raises_eq_zero
    have hq : 0 < p ^ (k - 1) := peg_q_pos
    have : p ^ (k - 1) - 1 + 1 = p ^ (k - 1) := by omega
    rwa [this] at hW
  rw [hY, hpow, hW0, add_zero]
  exact peg_L_pow_apply u v m

theorem peg_pow_e_eq_self {a : ZMod p} {e : ℕ} (he1 : 1 ≤ e)
    (hdvd : (p - 1) ∣ e - 1) : a ^ e = a := by
  by_cases ha : a = 0
  · rw [ha, zero_pow (by omega : e ≠ 0)]
  · obtain ⟨t, ht⟩ := hdvd
    have he : e = 1 + (p - 1) * t := by omega
    have hfermat : a ^ (p - 1) = 1 := by
      have h := FiniteField.pow_card a
      rw [ZMod.card p] at h
      have hp2 : 2 ≤ p := (peg_hp (p := p)).two_le
      have h2 : a ^ (p - 1) * a = 1 * a := by
        rw [one_mul, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ p)]
        exact h
      exact mul_right_cancel₀ ha h2
    rw [he, pow_add, pow_mul, hfermat, one_pow, pow_one, mul_one]

theorem peg_e_sub_one_dvd {i j : ZMod p} (hj : j ≠ i) :
    (p - 1) ∣ peg_e p k i j - 1 := by
  by_cases hsucc : j = i + 1
  · subst hsucc
    rw [peg_e_succ]
    have hq : p ≤ p ^ (k - 1) := peg_q_ge_p
    have h1 : p ^ (k - 1) - p + 1 - 1 = p ^ (k - 1) - p := by omega
    rw [h1]
    have hmodp : p ≡ 1 [MOD p - 1] := by
      have hp2 : 2 ≤ p := (peg_hp (p := p)).two_le
      exact ((Nat.modEq_iff_dvd' (by omega : 1 ≤ p)).mpr (dvd_refl _)).symm
    have hmodq : p ^ (k - 1) ≡ 1 [MOD p - 1] := by
      calc p ^ (k - 1) ≡ 1 ^ (k - 1) [MOD p - 1] := hmodp.pow _
        _ = 1 := one_pow _
    have hmod : p ≡ p ^ (k - 1) [MOD p - 1] := hmodp.trans hmodq.symm
    exact (Nat.modEq_iff_dvd' hq).mp hmod
  · rw [peg_e_of_ne hj hsucc]
    simp

theorem peg_prod_red_e (u : ZMod p → ZMod (p ^ (k - 1))) (i : ZMod p) :
    (∏ j, peg_red (u j) ^ (peg_e p k i j)) =
      ∏ j ∈ Finset.univ.erase i, peg_red (u j) := by
  rw [← Finset.mul_prod_erase Finset.univ
    (fun j => peg_red (u j) ^ (peg_e p k i j)) (Finset.mem_univ i),
    peg_e_self, pow_zero, one_mul]
  apply Finset.prod_congr rfl
  intro j hj
  have hji : j ≠ i := (Finset.mem_erase.mp hj).1
  apply peg_pow_e_eq_self _ (peg_e_sub_one_dvd hji)
  unfold peg_e
  split_ifs with h1 h2
  · exact absurd h1 hji
  · have hq : p ≤ p ^ (k - 1) := peg_q_ge_p
    omega
  · exact le_refl 1

theorem peg_prod_red_e_mul (u : ZMod p → ZMod (p ^ (k - 1))) (i : ZMod p) :
    (∏ j, peg_red (u j) ^ (peg_e p k i j)) * peg_red (u i) =
      ∏ j, peg_red (u j) := by
  rw [peg_prod_red_e, mul_comm]
  exact Finset.mul_prod_erase Finset.univ (fun j => peg_red (u j)) (Finset.mem_univ i)

/-- 半直积 V⋊H₀。 -/
@[ext]
structure PegG (p k : ℕ) : Type where
  fst : PegV p k
  snd : ZMod p → ZMod (p ^ (k - 1))

def peg_mulG' (g h : PegG p k) : PegG p k := ⟨g.1 + peg_A g.2 h.1, g.2 + h.2⟩

def peg_oneG' : PegG p k := ⟨0, 0⟩

def peg_invG' (g : PegG p k) : PegG p k := ⟨-peg_A (-g.2) g.1, -g.2⟩

instance peg_groupG : Group (PegG p k) where
  mul := peg_mulG'
  one := peg_oneG'
  inv := peg_invG'
  npow n g := @npowRec _ ⟨peg_oneG'⟩ ⟨peg_mulG'⟩ n g
  npow_zero _ := rfl
  npow_succ _ _ := rfl
  zpow n g := match n with
    | .ofNat n => @npowRec _ ⟨peg_oneG'⟩ ⟨peg_mulG'⟩ n g
    | .negSucc n => peg_invG' (@npowRec _ ⟨peg_oneG'⟩ ⟨peg_mulG'⟩ (n + 1) g)
  zpow_zero' _ := rfl
  zpow_succ' _ _ := rfl
  zpow_neg' _ _ := rfl
  div g h := peg_mulG' g (peg_invG' h)
  div_eq_mul_inv _ _ := rfl
  mul_assoc a b c := by
    apply PegG.ext
    · show (a.1 + peg_A a.2 b.1) + peg_A (a.2 + b.2) c.1 =
        a.1 + peg_A a.2 (b.1 + peg_A b.2 c.1)
      rw [peg_A_add, Module.End.mul_apply, map_add, add_assoc]
    · show a.2 + b.2 + c.2 = a.2 + (b.2 + c.2)
      rw [add_assoc]
  one_mul a := by
    apply PegG.ext
    · show (0 : PegV p k) + peg_A 0 a.1 = a.1
      rw [peg_A_zero]
      simp
    · show (0 : ZMod p → ZMod (p ^ (k - 1))) + a.2 = a.2
      simp
  mul_one a := by
    apply PegG.ext
    · show a.1 + peg_A a.2 0 = a.1
      simp
    · show a.2 + (0 : ZMod p → ZMod (p ^ (k - 1))) = a.2
      simp
  inv_mul_cancel a := by
    apply PegG.ext
    · show -peg_A (-a.2) a.1 + peg_A (-a.2) a.1 = (0 : PegV p k)
      simp
    · show -a.2 + a.2 = (0 : ZMod p → ZMod (p ^ (k - 1)))
      simp

theorem peg_mulG_fst (g h : PegG p k) : (g * h).1 = g.1 + peg_A g.2 h.1 := rfl

theorem peg_mulG_snd (g h : PegG p k) : (g * h).2 = g.2 + h.2 := rfl

theorem peg_oneG_fst : (1 : PegG p k).1 = 0 := rfl

theorem peg_oneG_snd : (1 : PegG p k).2 = 0 := rfl

theorem peg_invG_fst (g : PegG p k) : (g⁻¹).1 = -peg_A (-g.2) g.1 := rfl

theorem peg_invG_snd (g : PegG p k) : (g⁻¹).2 = -g.2 := rfl

theorem peg_powG (n : ℕ) (g : PegG p k) :
    g ^ n = ⟨∑ s ∈ Finset.range n, peg_A (s • g.2) g.1, n • g.2⟩ := by
  induction n with
  | zero =>
    apply PegG.ext <;> simp [peg_oneG_fst, peg_oneG_snd]
  | succ n ih =>
    rw [pow_succ, ih]
    apply PegG.ext
    · rw [peg_mulG_fst, Finset.sum_range_succ]
    · rw [peg_mulG_snd, succ_nsmul', add_comm]

theorem peg_powG_q (g : PegG p k) :
    g ^ (p ^ (k - 1)) = ⟨((peg_A g.2 - 1) ^ (p ^ (k - 1) - 1)) g.1, 0⟩ := by
  rw [peg_powG]
  apply PegG.ext
  · show (∑ s ∈ Finset.range (p ^ (k - 1)), peg_A (s • g.2) g.1) =
      ((peg_A g.2 - 1) ^ (p ^ (k - 1) - 1)) g.1
    rw [← peg_geom (peg_A g.2), LinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro s _
    rw [peg_A_nsmul]
  · show p ^ (k - 1) • g.2 = 0
    funext i
    simp [nsmul_eq_mul]

/-- B：常数项条件 c_i(v)=ū_i 定义的子类型（见文件头披露）。 -/
def PegB (p k : ℕ) [Fact p.Prime] [Fact (2 ≤ k)] : Type :=
  { g : PegG p k // ∀ i, peg_const g.1 i = peg_red (g.2 i) }

def peg_mulB' (a b : PegB p k) : PegB p k :=
  ⟨a.1 * b.1, by
    intro i
    show peg_const (a.1.1 + peg_A a.1.2 b.1.1) i = peg_red ((a.1.2 + b.1.2) i)
    have hconst : peg_const (a.1.1 + peg_A a.1.2 b.1.1) i =
        peg_const a.1.1 i + peg_const b.1.1 i := by
      show peg_const a.1.1 i + peg_const (peg_A a.1.2 b.1.1) i =
        peg_const a.1.1 i + peg_const b.1.1 i
      rw [peg_const_A]
    rw [hconst, a.2 i, b.2 i, Pi.add_apply, peg_red_add]⟩

def peg_oneB' : PegB p k :=
  ⟨1, by
    intro i
    show peg_const (0 : PegV p k) i = peg_red ((0 : ZMod p → ZMod (p ^ (k - 1))) i)
    simp [peg_const, peg_red_zero]⟩

def peg_invB' (a : PegB p k) : PegB p k :=
  ⟨a.1⁻¹, by
    intro i
    show peg_const (-peg_A (-a.1.2) a.1.1) i = peg_red ((-a.1.2) i)
    have hconst : peg_const (-peg_A (-a.1.2) a.1.1) i = -peg_const a.1.1 i := by
      show -peg_const (peg_A (-a.1.2) a.1.1) i = -peg_const a.1.1 i
      rw [peg_const_A]
    rw [hconst, a.2 i, Pi.neg_apply, peg_red_neg]⟩

theorem peg_val_mulB (a b : PegB p k) : (peg_mulB' a b).1 = a.1 * b.1 := rfl

theorem peg_val_oneB : (peg_oneB' (p := p) (k := k)).1 = 1 := rfl

theorem peg_val_invB (a : PegB p k) : (peg_invB' a).1 = a.1⁻¹ := rfl

instance peg_groupB : Group (PegB p k) where
  mul := peg_mulB'
  one := peg_oneB'
  inv := peg_invB'
  npow n a := @npowRec _ ⟨peg_oneB'⟩ ⟨peg_mulB'⟩ n a
  npow_zero _ := rfl
  npow_succ _ _ := rfl
  zpow n a := match n with
    | .ofNat n => @npowRec _ ⟨peg_oneB'⟩ ⟨peg_mulB'⟩ n a
    | .negSucc n => peg_invB' (@npowRec _ ⟨peg_oneB'⟩ ⟨peg_mulB'⟩ (n + 1) a)
  zpow_zero' _ := rfl
  zpow_succ' _ _ := rfl
  zpow_neg' _ _ := rfl
  div a b := peg_mulB' a (peg_invB' b)
  div_eq_mul_inv _ _ := rfl
  mul_assoc a b c := by
    apply Subtype.ext
    show (peg_mulB' (peg_mulB' a b) c).1 = (peg_mulB' a (peg_mulB' b c)).1
    rw [peg_val_mulB, peg_val_mulB, peg_val_mulB, peg_val_mulB, mul_assoc]
  one_mul a := by
    apply Subtype.ext
    show (peg_mulB' peg_oneB' a).1 = a.1
    rw [peg_val_mulB, peg_val_oneB, one_mul]
  mul_one a := by
    apply Subtype.ext
    show (peg_mulB' a peg_oneB').1 = a.1
    rw [peg_val_mulB, peg_val_oneB, mul_one]
  inv_mul_cancel a := by
    apply Subtype.ext
    show (peg_mulB' (peg_invB' a) a).1 = (peg_oneB' (p := p) (k := k)).1
    rw [peg_val_mulB, peg_val_invB, peg_val_oneB, inv_mul_cancel]

theorem peg_mulB_val (a b : PegB p k) : (a * b).1 = a.1 * b.1 := rfl

theorem peg_oneB_val : (1 : PegB p k).1 = 1 := rfl

theorem peg_invB_val (a : PegB p k) : (a⁻¹).1 = a.1⁻¹ := rfl

theorem peg_val_powB (n : ℕ) (a : PegB p k) : (a ^ n).1 = a.1 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, pow_succ, peg_mulB_val, ih]

/-- z=(C∑m_i v_i, 1)∈B。 -/
def peg_zB : PegB p k :=
  ⟨⟨peg_zv, 0⟩, fun i => by
    show peg_const (peg_zv (p := p) (k := k)) i =
      peg_red ((0 : ZMod p → ZMod (p ^ (k - 1))) i)
    rw [peg_const_zv]
    simp [peg_red_zero]⟩

/-- 剩余映射 L_B。 -/
def peg_Lmap (b : PegB p k) : ZMod p → ZMod p :=
  fun i => peg_red (b.1.2 i)


end PegBaseConstruct

end Peg
