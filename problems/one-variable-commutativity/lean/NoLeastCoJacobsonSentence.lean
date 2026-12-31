import Mathlib.Tactic
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Prod
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.FieldTheory.Minpoly.Field

/-!
# 一元交换性句子集 B 无最小元（整题形式化）

原文：`problems/one-variable-commutativity/paper/NoLeastCoJacobsonSentence.md`
（Noah Schweber，MO 499500 第二问）。设 B 为在每个交换幺环中成立的
一元句子集；原文证明 B 在环公理之上的蕴含序下无最小元，即使反模型
限制为有限特征 2 环。本文件按原文路线形式化全部四节：

- §1 有限原子测试决定一元句子：项化为整系数多项式，原子公式化为
  有限测试表 `p_j(x)=0`，两环实现相同类型集则对句子一致。
  （此节仓库已有形式化 `TypeDeterminesSentence.lean`，本文件复用并入。）
- §2 取有限域 F_q（特征 2、测试多项式模 2 约化后全分裂、q 大于
  次数和）与交换环 `R = ∏_{e=1}^D (F_q[t]/(t^e))^D`；R 与矩阵环
  `M_n(F_q)`（n ≥ D）实现相同类型，故 φ ∈ B 蕴含 φ 在 `M_n(F_q)` 成立。
- §3 阶句子 ψ_{r,s}（r≠s 为素数）属于 B；取素数 d₁>d₂ 充分大、
  rᵢ 为 q 模 r 阶恰 dᵢ 的素数，则 `M_{d₁}(F_q)` 中有精确阶 r₁、r₂ 的元
  而无精确阶 r₁r₂ 的元（Frobenius 轨道次数论证），故 ψ_{r₁,r₂} 在其中失败。
- §4 结论：每个 φ ∈ B 都有 ψ ∈ B 不被 φ 蕴含（`ov_no_least`）；
  B 无最小元（`ov_no_least_element`）；φ∧ψ 严格强于 φ
  （`ov_strictly_stronger`）；一元交换环理论无有限一元公理化
  （`ov_no_finite_axiomatization`）。

编码说明：句子打包为测试表 `p : Fin n → ℤ[X]` 加公式；B 与蕴含对
`Type` 中的环量化；ψ 的原子是 `X^e-1`；矩阵实现用 AdjoinRoot 块加
标量块。`ov_psiP`/`ov_psi` 的 `noncomputable` 仅因 Mathlib 中 ℤ[X]
环运算不可计算，非构造实例。无 sorry、无自定义公理。
-/
namespace OneVariableCommutativity

open Polynomial

/-! ## §1 一元项即整系数多项式 -/

/-- 至多含单变量 x 的环语言项。 -/
inductive Term
  | var : Term
  | zero : Term
  | one : Term
  | add : Term → Term → Term
  | mul : Term → Term → Term
  | neg : Term → Term
deriving DecidableEq

namespace Term

/-- 一元项在（可非交换）幺环中按 x 的赋值求值。 -/
def eval {S : Type*} [Ring S] (s : S) : Term → S
  | .var => s
  | .zero => 0
  | .one => 1
  | .add t₁ t₂ => t₁.eval s + t₂.eval s
  | .mul t₁ t₂ => t₁.eval s * t₂.eval s
  | .neg t => -t.eval s

/-- 一元项对应的整系数多项式。 -/
noncomputable def poly : Term → ℤ[X]
  | .var => X
  | .zero => 0
  | .one => 1
  | .add t₁ t₂ => t₁.poly + t₂.poly
  | .mul t₁ t₂ => t₁.poly * t₂.poly
  | .neg t => -t.poly

/-- 一元项按其整系数多项式求值：同一元的幂彼此交换、整数倍 1 在中心。 -/
theorem eval_eq_aeval {S : Type*} [Ring S] (s : S) (t : Term) :
    t.eval s = aeval s t.poly := by
  induction t with
  | var => simp [eval, poly]
  | zero => simp [eval, poly]
  | one => simp [eval, poly]
  | add t₁ t₂ ih₁ ih₂ => simp [eval, poly, ih₁, ih₂]
  | mul t₁ t₂ ih₁ ih₂ => simp [eval, poly, ih₁, ih₂]
  | neg t ih => simp [eval, poly, ih]

/-- 原子公式 t₁=t₂ 即单个多项式方程 p(x)=0，p=t₁.poly-t₂.poly。 -/
theorem eq_iff_sub_aeval_eq_zero {S : Type*} [Ring S] (s : S) (t₁ t₂ : Term) :
    t₁.eval s = t₂.eval s ↔ aeval s (t₁.poly - t₂.poly) = 0 := by
  rw [eval_eq_aeval, eval_eq_aeval, map_sub, sub_eq_zero]

end Term

/-! ## §1 一元公式与实现类型 -/

/-- 原子测试以 Fin n 为指标的一元公式：第 j 个原子是 p_j(x)=0，量词绑定唯一变量 x。 -/
inductive Formula (n : ℕ)
  | atom : Fin n → Formula n
  | falsum : Formula n
  | not : Formula n → Formula n
  | and : Formula n → Formula n → Formula n
  | or : Formula n → Formula n → Formula n
  | imp : Formula n → Formula n → Formula n
  | ex : Formula n → Formula n
  | all : Formula n → Formula n

namespace Formula

variable {n : ℕ} {S T : Type*} [Ring S] [Ring T]

/-- 一元公式在环 S 中相对 x 赋值的求值。 -/
def eval (p : Fin n → ℤ[X]) (s : S) : Formula n → Prop
  | .atom j => aeval s (p j) = 0
  | .falsum => False
  | .not φ => ¬ φ.eval p s
  | .and φ ψ => φ.eval p s ∧ ψ.eval p s
  | .or φ ψ => φ.eval p s ∨ ψ.eval p s
  | .imp φ ψ => φ.eval p s → ψ.eval p s
  | .ex φ => ∃ s' : S, φ.eval p s'
  | .all φ => ∀ s' : S, φ.eval p s'

/-- 元 s 对测试表 p 的类型：各测试是否成立的元组。 -/
noncomputable def typeOf (p : Fin n → ℤ[X]) (s : S) : Fin n → Bool :=
  fun j => @ite Bool (aeval s (p j) = 0) (Classical.propDecidable _) true false

/-- S 中对测试表 p 实现的类型集。 -/
noncomputable def realizedTypes (p : Fin n → ℤ[X]) (S : Type*) [Ring S] :
    Set (Fin n → Bool) :=
  Set.range (typeOf p : S → Fin n → Bool)

/-- 公式在环中为真：对 x 的每个赋值都真（句子时与赋值无关）。 -/
def Holds (p : Fin n → ℤ[X]) (S : Type*) [Ring S] (φ : Formula n) : Prop :=
  ∀ s : S, φ.eval p s

/-- 原子一致：同类型的元通过相同测试。 -/
theorem atom_eval_iff_of_typeOf_eq {p : Fin n → ℤ[X]} {s : S} {t : T}
    (h : typeOf p s = typeOf p t) (j : Fin n) :
    aeval s (p j) = 0 ↔ aeval t (p j) = 0 := by
  by_cases hs : aeval s (p j) = 0 <;> by_cases ht : aeval t (p j) = 0
  · simp [hs, ht]
  · exfalso
    have hj := congrFun h j
    simp [typeOf, hs, ht] at hj
  · exfalso
    have hj := congrFun h j
    simp [typeOf, hs, ht] at hj
  · simp [hs, ht]

/-- §1 结构归纳：两非空环实现相同类型集，则同类型赋值下公式真值一致；量词步的见证用同类型元匹配。 -/
theorem eval_iff_of_typeOf_eq [Nonempty S] [Nonempty T]
    {p : Fin n → ℤ[X]}
    (hreal : realizedTypes p S = realizedTypes p T)
    (φ : Formula n) {s : S} {t : T} (h : typeOf p s = typeOf p t) :
    φ.eval p s ↔ φ.eval p t := by
  induction φ generalizing s t with
  | atom j => exact atom_eval_iff_of_typeOf_eq h j
  | falsum => exact Iff.rfl
  | not φ ih => exact not_congr (ih h)
  | and φ ψ ihφ ihψ => exact and_congr (ihφ h) (ihψ h)
  | or φ ψ ihφ ihψ => exact or_congr (ihφ h) (ihψ h)
  | imp φ ψ ihφ ihψ => exact imp_congr (ihφ h) (ihψ h)
  | ex φ ih =>
      constructor
      · rintro ⟨s', hs'⟩
        -- 用 T 中同类型元匹配见证 s'。
        have hmem : typeOf p s' ∈ realizedTypes p T := by
          rw [← hreal]
          exact ⟨s', rfl⟩
        obtain ⟨t', ht'⟩ := hmem
        exact ⟨t', (ih ht'.symm).mp hs'⟩
      · rintro ⟨t', ht'⟩
        have hmem : typeOf p t' ∈ realizedTypes p S := by
          rw [hreal]
          exact ⟨t', rfl⟩
        obtain ⟨s', hs'⟩ := hmem
        exact ⟨s', (ih hs').mpr ht'⟩
  | all φ ih =>
      constructor
      · intro hS t'
        have hmem : typeOf p t' ∈ realizedTypes p S := by
          rw [hreal]
          exact ⟨t', rfl⟩
        obtain ⟨s', hs'⟩ := hmem
        exact (ih hs').mp (hS s')
      · intro hT s'
        have hmem : typeOf p s' ∈ realizedTypes p T := by
          rw [← hreal]
          exact ⟨s', rfl⟩
        obtain ⟨t', ht'⟩ := hmem
        exact (ih ht'.symm).mpr (hT t')

/-- §1 主定理：两非空环实现相同类型集则对每个一元句子一致。 -/
theorem holds_iff_of_realizedTypes_eq [Nonempty S] [Nonempty T]
    {p : Fin n → ℤ[X]}
    (hreal : realizedTypes p S = realizedTypes p T) (φ : Formula n) :
    Holds p S φ ↔ Holds p T φ := by
  constructor
  · intro hS t
    have hmem : typeOf p t ∈ realizedTypes p S := by
      rw [hreal]
      exact ⟨t, rfl⟩
    obtain ⟨s, hs⟩ := hmem
    exact (eval_iff_of_typeOf_eq hreal φ hs).mp (hS s)
  · intro hT s
    have hmem : typeOf p s ∈ realizedTypes p T := by
      rw [← hreal]
      exact ⟨s, rfl⟩
    obtain ⟨t, ht⟩ := hmem
    exact (eval_iff_of_typeOf_eq hreal φ ht.symm).mpr (hT t)

/-- 句子：x 无自由出现，即每个原子都在量词之下。 -/
def IsSentence : Formula n → Prop
  | .atom _ => False
  | .falsum => True
  | .not φ => φ.IsSentence
  | .and φ ψ => φ.IsSentence ∧ ψ.IsSentence
  | .or φ ψ => φ.IsSentence ∧ ψ.IsSentence
  | .imp φ ψ => φ.IsSentence ∧ ψ.IsSentence
  | .ex _ => True
  | .all _ => True

/-- 句子的真值与赋值元无关。 -/
theorem eval_iff_eval_of_isSentence {p : Fin n → ℤ[X]} {φ : Formula n}
    (hφ : φ.IsSentence) (s t : S) :
    φ.eval p s ↔ φ.eval p t := by
  induction φ with
  | atom j => exact absurd hφ (by simp [IsSentence])
  | falsum => exact Iff.rfl
  | not φ ih => exact not_congr (ih hφ)
  | and φ ψ ihφ ihψ => exact and_congr (ihφ hφ.1) (ihψ hφ.2)
  | or φ ψ ihφ ihψ => exact or_congr (ihφ hφ.1) (ihψ hφ.2)
  | imp φ ψ ihφ ihψ => exact imp_congr (ihφ hφ.1) (ihψ hφ.2)
  | ex φ _ => exact Iff.rfl
  | all φ _ => exact Iff.rfl

/-- 句子时 Holds 即任一赋值下为真。 -/
theorem holds_iff_eval_of_isSentence [Nonempty S] {p : Fin n → ℤ[X]}
    {φ : Formula n} (hφ : φ.IsSentence) (s : S) :
    Holds p S φ ↔ φ.eval p s :=
  ⟨fun h => h s, fun h t => (eval_iff_eval_of_isSentence hφ s t).mp h⟩

/-- §1 原文陈述：同类型集的两非空环对句子一致。 -/
theorem sentence_eval_iff_of_realizedTypes_eq [Nonempty S] [Nonempty T]
    {p : Fin n → ℤ[X]}
    (hreal : realizedTypes p S = realizedTypes p T)
    {φ : Formula n} (hφ : φ.IsSentence) (s : S) (t : T) :
    φ.eval p s ↔ φ.eval p t := by
  rw [← holds_iff_eval_of_isSentence hφ s,
    ← holds_iff_eval_of_isSentence hφ t]
  exact holds_iff_of_realizedTypes_eq hreal φ

end Formula

/-! ## §3 的阶句子与 §4 的 B、蕴含（先备） -/

/-- 原子指标重命名：把测试表换成更大的表。 -/
def Formula.mapAtoms {n m : ℕ} (f : Fin n → Fin m) : Formula n → Formula m
  | .atom j => .atom (f j)
  | .falsum => .falsum
  | .not φ => .not (φ.mapAtoms f)
  | .and φ ψ => .and (φ.mapAtoms f) (ψ.mapAtoms f)
  | .or φ ψ => .or (φ.mapAtoms f) (ψ.mapAtoms f)
  | .imp φ ψ => .imp (φ.mapAtoms f) (ψ.mapAtoms f)
  | .ex φ => .ex (φ.mapAtoms f)
  | .all φ => .all (φ.mapAtoms f)

theorem Formula.eval_mapAtoms {n m : ℕ} {S : Type*} [Ring S]
    (f : Fin n → Fin m) (p : Fin m → ℤ[X]) (s : S) (φ : Formula n) :
    (φ.mapAtoms f).eval p s ↔ φ.eval (p ∘ f) s := by
  induction φ generalizing s with
  | atom j => exact Iff.rfl
  | falsum => exact Iff.rfl
  | not φ ih => exact not_congr (ih s)
  | and φ ψ ihφ ihψ => exact and_congr (ihφ s) (ihψ s)
  | or φ ψ ihφ ihψ => exact or_congr (ihφ s) (ihψ s)
  | imp φ ψ ihφ ihψ => exact imp_congr (ihφ s) (ihψ s)
  | ex φ ih => exact exists_congr fun s' => ih s'
  | all φ ih => exact forall_congr' fun s' => ih s'

theorem Formula.isSentence_mapAtoms {n m : ℕ} (f : Fin n → Fin m)
    {φ : Formula n} (h : φ.IsSentence) : (φ.mapAtoms f).IsSentence := by
  induction φ with
  | atom j => exact absurd h (by simp [Formula.IsSentence])
  | falsum => trivial
  | not φ ih => exact ih h
  | and φ ψ ihφ ihψ => exact ⟨ihφ h.1, ihψ h.2⟩
  | or φ ψ ihφ ihψ => exact ⟨ihφ h.1, ihψ h.2⟩
  | imp φ ψ ihφ ihψ => exact ⟨ihφ h.1, ihψ h.2⟩
  | ex φ _ => trivial
  | all φ _ => trivial

/-- 一元句子打包：测试表与公式。 -/
structure OvSentence where
  n : ℕ
  p : Fin n → ℤ[X]
  φ : Formula n

/-- B：每个交换幺环都满足的一元句子。 -/
def ov_B (s : OvSentence) : Prop :=
  s.φ.IsSentence ∧ ∀ (S : Type) [CommRing S], Formula.Holds s.p S s.φ

/-- 环公理之上的蕴含。 -/
def ov_implies (s t : OvSentence) : Prop :=
  ∀ (S : Type) [Ring S], Formula.Holds s.p S s.φ → Formula.Holds t.p S t.φ

/-- 两句子的合取（测试表拼接）。 -/
def ov_and (s t : OvSentence) : OvSentence where
  n := s.n + t.n
  p := Fin.addCases s.p t.p
  φ := .and (s.φ.mapAtoms (Fin.castAdd t.n)) (t.φ.mapAtoms (Fin.natAdd s.n))

theorem ov_holds_and {s t : OvSentence} {S : Type} [Ring S] :
    Formula.Holds (ov_and s t).p S (ov_and s t).φ ↔
      Formula.Holds s.p S s.φ ∧ Formula.Holds t.p S t.φ := by
  show Formula.Holds (Fin.addCases s.p t.p) S
      (.and (s.φ.mapAtoms (Fin.castAdd t.n)) (t.φ.mapAtoms (Fin.natAdd s.n))) ↔ _
  have h1 : Fin.addCases s.p t.p ∘ Fin.castAdd t.n = s.p := by
    funext j; simp [Fin.addCases_left]
  have h2 : Fin.addCases s.p t.p ∘ Fin.natAdd s.n = t.p := by
    funext j; simp [Fin.addCases_right]
  constructor
  · intro h
    constructor <;> intro x
    · have hx := (h x).1
      rw [Formula.eval_mapAtoms, h1] at hx
      exact hx
    · have hx := (h x).2
      rw [Formula.eval_mapAtoms, h2] at hx
      exact hx
  · rintro ⟨hs, ht⟩ x
    constructor
    · rw [Formula.eval_mapAtoms, h1]; exact hs x
    · rw [Formula.eval_mapAtoms, h2]; exact ht x

theorem ov_B_and {s t : OvSentence} (hs : ov_B s) (ht : ov_B t) :
    ov_B (ov_and s t) := by
  refine ⟨⟨Formula.isSentence_mapAtoms _ hs.1, Formula.isSentence_mapAtoms _ ht.1⟩, fun S _ => ?_⟩
  rw [ov_holds_and]
  exact ⟨hs.2 S, ht.2 S⟩

/-- 精确阶谓词 ord_k(x)：x^k=1 且更小的正幂都不为 1。 -/
def ov_ord {S : Type*} [Ring S] (k : ℕ) (x : S) : Prop :=
  x ^ k = 1 ∧ ∀ j : ℕ, 1 ≤ j → j < k → x ^ j ≠ 1

/-- 阶句子 ψ_{r,s} 的测试表：第 e 个原子是 X^e-1。 -/
noncomputable def ov_psiP (r s : ℕ) : Fin (r * s + 1) → ℤ[X] :=
  fun e => X ^ (e : ℕ) - 1

/-- ⋀_{1≤j<k} ¬(x^j=1)，原子指标即指数。 -/
def ov_noPow (N : ℕ) : (k : ℕ) → k ≤ N → Formula N
  | 0, _ => .not .falsum
  | 1, _ => .not .falsum
  | k + 2, h => .and (ov_noPow N (k + 1) (by omega))
      (.not (.atom ⟨k + 1, by omega⟩))

theorem ov_eval_noPow {S : Type*} [Ring S] {N k : ℕ} (h : k ≤ N) (x : S)
    (p : Fin N → ℤ[X]) (hp : ∀ e : Fin N, p e = X ^ (e : ℕ) - 1) :
    (ov_noPow N k h).eval p x ↔ ∀ j : ℕ, 1 ≤ j → j < k → x ^ j ≠ 1 := by
  induction k with
  | zero =>
    simp only [ov_noPow, Formula.eval, not_false_eq_true, true_iff]
    intro j hj1 hj2; omega
  | succ k ih =>
    match k with
    | 0 =>
      simp only [ov_noPow, Formula.eval, not_false_eq_true, true_iff]
      intro j hj1 hj2; omega
    | k + 1 =>
      have ih' := ih (by omega : k + 1 ≤ N)
      simp only [ov_noPow, Formula.eval, hp]
      rw [ih']
      constructor
      · rintro ⟨h1, h2⟩ j hj1 hj2
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj2 with hj | hj
        · exact h1 j hj1 (by omega)
        · subst hj
          intro hxj
          apply h2
          simp [hxj]
      · intro hall
        refine ⟨fun j hj1 hj2 => hall j hj1 (by omega), ?_⟩
        exact fun hh => hall (k + 1) (by omega) (by omega) (sub_eq_zero.mp (by simpa using hh))

/-- ord_k 的公式版（k < N）。 -/
def ov_ordFormula (N k : ℕ) (h : k < N) : Formula N :=
  .and (.atom ⟨k, h⟩) (ov_noPow N k (le_of_lt h))

theorem ov_eval_ordFormula {S : Type*} [Ring S] {N k : ℕ} (h : k < N) (x : S)
    (p : Fin N → ℤ[X]) (hp : ∀ e : Fin N, p e = X ^ (e : ℕ) - 1) :
    (ov_ordFormula N k h).eval p x ↔ ov_ord k x := by
  simp only [ov_ordFormula, Formula.eval, hp, ov_ord]
  rw [ov_eval_noPow (le_of_lt h) x p hp]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    have : aeval x (X ^ k - 1 : ℤ[X]) = x ^ k - 1 := by simp
    rw [this] at h1
    exact sub_eq_zero.mp h1
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    simp [h1]

/-- ψ_{r,s}：((∃x ord_r) ∧ (∃x ord_s)) ⇒ ∃x ord_{rs}。 -/
noncomputable def ov_psi (r s : ℕ) (hr : 1 < r) (hs : 1 < s) : OvSentence where
  n := r * s + 1
  p := ov_psiP r s
  φ := .imp
    (.and (.ex (ov_ordFormula _ r (by nlinarith)))
      (.ex (ov_ordFormula _ s (by nlinarith))))
    (.ex (ov_ordFormula _ (r * s) (by omega)))

theorem ov_eval_psi {r s : ℕ} (hr : 1 < r) (hs : 1 < s)
    {S : Type} [Ring S] (x : S) :
    (ov_psi r s hr hs).φ.eval (ov_psi r s hr hs).p x ↔
      ((∃ a : S, ov_ord r a) ∧ (∃ b : S, ov_ord s b)) →
        ∃ c : S, ov_ord (r * s) c := by
  have key : ∀ (k : ℕ) (h : k < r * s + 1) (y : S),
      (ov_ordFormula (r * s + 1) k h).eval (ov_psiP r s) y ↔ ov_ord k y :=
    fun k h y => ov_eval_ordFormula h y _ (fun e => rfl)
  simp only [ov_psi, Formula.eval, key]

/-- 由 x^k=1（k≥1）造单位。 -/
def ov_unitOfPow {S : Type*} [Ring S] {x : S} {k : ℕ} (hk : 1 ≤ k)
    (hx : x ^ k = 1) : Sˣ where
  val := x
  inv := x ^ (k - 1)
  val_inv := by rw [← pow_succ', Nat.sub_add_cancel hk]; exact hx
  inv_val := by rw [← pow_succ, Nat.sub_add_cancel hk]; exact hx

theorem ov_orderOf_unitOfPow {S : Type*} [Ring S] {r : ℕ} (hr : r.Prime)
    {x : S} (hx : ov_ord r x) :
    orderOf (ov_unitOfPow hr.one_le hx.1) = r := by
  haveI : Fact r.Prime := ⟨hr⟩
  apply orderOf_eq_prime
  · apply Units.ext
    simp [ov_unitOfPow, hx.1]
  · intro h1
    have : x = 1 := by
      have := congrArg Units.val h1
      simpa [ov_unitOfPow] using this
    exact hx.2 1 le_rfl hr.one_lt (by rw [this, pow_one])

/-- ψ_{r,s} ∈ B（r,s 为不同素数）：交换环中乘积阶为 rs。 -/
theorem ov_B_psi {r s : ℕ} (hr : r.Prime) (hs : s.Prime) (hne : r ≠ s) :
    ov_B (ov_psi r s hr.one_lt hs.one_lt) := by
  refine ⟨by trivial, fun S _ x => ?_⟩
  rw [ov_eval_psi hr.one_lt hs.one_lt]
  rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  refine ⟨a * b, ?_, fun j hj1 hj2 hjpow => ?_⟩
  · rw [mul_pow, pow_mul, ha.1, one_pow, mul_comm r s, pow_mul, hb.1, one_pow, mul_one]
  · -- (ab)^j=1 蕴含 rs ∣ j，与 1≤j<rs 矛盾
    set u := ov_unitOfPow hr.one_le ha.1 with hu
    set v := ov_unitOfPow hs.one_le hb.1 with hv
    have hord : orderOf (u * v) = r * s := by
      rw [(Commute.all u v).orderOf_mul_eq_mul_orderOf_of_coprime
        (by rw [ov_orderOf_unitOfPow hr ha, ov_orderOf_unitOfPow hs hb]
            exact (Nat.coprime_primes hr hs).mpr hne),
        ov_orderOf_unitOfPow hr ha, ov_orderOf_unitOfPow hs hb]
    have hpow : (u * v) ^ j = 1 := by
      apply Units.ext
      simpa [hu, hv, ov_unitOfPow] using hjpow
    have hdvd : r * s ∣ j := hord ▸ orderOf_dvd_of_pow_eq_one hpow
    have := Nat.le_of_dvd (by omega) hdvd
    omega

/-! ## §2 实现：矩阵环中实现给定最小多项式 -/

/-- prodMap 与多项式求值交换。 -/
theorem ov_aeval_prodMap {F M N : Type*} [Field F] [AddCommGroup M] [AddCommGroup N]
    [Module F M] [Module F N] (T₁ : Module.End F M) (T₂ : Module.End F N)
    (g : F[X]) :
    aeval (LinearMap.prodMap T₁ T₂) g =
      LinearMap.prodMap (aeval T₁ g) (aeval T₂ g) := by
  -- 两边都是 F[X] 的代数同态，在 X 处一致
  let Φ : F[X] →ₐ[F] Module.End F (M × N) :=
    { toRingHom := (@LinearMap.prodMapRingHom F M N _ _ _ _ _).comp
        (RingHom.prod (aeval T₁).toRingHom (aeval T₂).toRingHom)
      commutes' := fun a => by
        simp [LinearMap.prodMapRingHom_apply, Algebra.algebraMap_eq_smul_one,
          LinearMap.prodMap_smul, LinearMap.prodMap_one] }
  have hΦ : Φ = aeval (LinearMap.prodMap T₁ T₂) := by
    apply Polynomial.algHom_ext
    simp [Φ]
  rw [← hΦ]
  rfl

/-- 矩阵实现：monic m、deg m ≤ n、a 为 m 的根时，M_n(F) 中有元
其零化子恰为 (m)（原文 §2 的分块构造：F[X]/(m) 上乘 X ⊕ 标量 a）。 -/
theorem ov_exists_matrix_ann' {F : Type*} [Field F] {n : ℕ} {m : F[X]}
    (hm : m.Monic) (hd : m.natDegree ≤ n) {a : F} :
    ∃ A : Matrix (Fin n) (Fin n) F,
      (∀ g : F[X], m ∣ g → (X - C a) ∣ g → aeval A g = 0) ∧
      (∀ g : F[X], aeval A g = 0 → m ∣ g) := by
  -- V = F[X]/(m) × F^{n-deg m}，T = 乘 X ⊕ 标量 a
  set T₁ : Module.End F (AdjoinRoot m) :=
    Algebra.lmul F (AdjoinRoot m) (AdjoinRoot.root m) with hT₁
  set T₂ : Module.End F (Fin (n - m.natDegree) → F) :=
    algebraMap F _ a with hT₂
  set T : Module.End F (AdjoinRoot m × (Fin (n - m.natDegree) → F)) := LinearMap.prodMap T₁ T₂ with hT
  have hTann1 : ∀ g : F[X], aeval T g = 0 → m ∣ g := by
    intro g h
    rw [hT, ov_aeval_prodMap] at h
    have h1 : aeval T₁ g = 0 := by
      apply LinearMap.ext fun y => ?_
      have hy := congrFun (congrArg DFunLike.coe h) (y, 0)
      have := congrArg Prod.fst hy
      simpa [LinearMap.prodMap_apply] using this
    rw [hT₁, Polynomial.aeval_algHom_apply] at h1
    have h2 : aeval (AdjoinRoot.root m) g = 0 := by
      apply Algebra.lmul_injective (R := F) (A := AdjoinRoot m)
      rw [h1, map_zero]
    rwa [AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero] at h2
  have hTann2 : ∀ g : F[X], m ∣ g → (X - C a) ∣ g → aeval T g = 0 := by
    intro g hg hga
    rw [hT, ov_aeval_prodMap]
    have h1 : aeval T₁ g = 0 := by
      rw [hT₁, Polynomial.aeval_algHom_apply]
      have h2 : aeval (AdjoinRoot.root m) g = 0 := by
        rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero]; exact hg
      rw [h2, map_zero]
    have h2 : aeval T₂ g = 0 := by
      rw [hT₂, Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval]
      have heval : eval a g = 0 := Polynomial.dvd_iff_isRoot.mp hga
      simp [heval]
    rw [h1, h2, LinearMap.prodMap_zero]
  -- dim V = n，搬到矩阵
  haveI : Module.Finite F (AdjoinRoot m) := hm.finite_adjoinRoot
  have hfin : Module.finrank F (AdjoinRoot m × (Fin (n - m.natDegree) → F)) = n := by
    rw [Module.finrank_prod,
      Module.finrank_eq_card_basis (AdjoinRoot.powerBasisAux hm.ne_zero),
      Module.finrank_fintype_fun_eq_card]
    simp [Nat.add_sub_cancel' hd]
  set e : (AdjoinRoot m × (Fin (n - m.natDegree) → F)) ≃ₗ[F] (Fin n → F) :=
    (Module.finBasisOfFinrankEq F _ hfin).equivFun with he
  set E : Module.End F (AdjoinRoot m × (Fin (n - m.natDegree) → F)) ≃ₐ[F]
      Matrix (Fin n) (Fin n) F :=
    (e.conjAlgEquiv F).trans Matrix.toLinAlgEquiv'.symm with hE
  have hEaeval : ∀ g : F[X], aeval (E T) g = E (aeval T g) :=
    fun g => Polynomial.aeval_algHom_apply E T g
  refine ⟨E T, fun g hg hga => ?_, fun g h => ?_⟩
  · rw [hEaeval, hTann2 g hg hga, map_zero]
  · apply hTann1
    have h' : E (aeval T g) = 0 := by rw [← hEaeval]; exact h
    have := congrArg E.symm h'
    simpa using this

/-- 矩阵实现（a 为 m 的根时零化子恰为 (m)）。 -/
theorem ov_exists_matrix_ann {F : Type*} [Field F] {n : ℕ} {m : F[X]}
    (hm : m.Monic) (hd : m.natDegree ≤ n) {a : F} (ha : (X - C a) ∣ m) :
    ∃ A : Matrix (Fin n) (Fin n) F, ∀ g : F[X], aeval A g = 0 ↔ m ∣ g := by
  obtain ⟨A, hA1, hA2⟩ := ov_exists_matrix_ann' hm hd (a := a)
  exact ⟨A, fun g => ⟨hA2 g, fun hg => hA1 g hg (dvd_trans ha hg)⟩⟩

/-- 平移整除：X^e ∣ g(X+a) ⟺ (X-a)^e ∣ g。 -/
theorem ov_pow_dvd_comp_iff {F : Type*} [Field F] {e : ℕ} {a : F} {g : F[X]} :
    (X : F[X]) ^ e ∣ g.comp (X + C a) ↔ (X - C a) ^ e ∣ g := by
  constructor
  · rintro ⟨h, hh⟩
    refine ⟨h.comp (X - C a), ?_⟩
    have : g = (g.comp (X + C a)).comp (X - C a) := by
      rw [Polynomial.comp_assoc]
      simp [Polynomial.add_comp, Polynomial.sub_comp]
    rw [this, hh]
    simp [Polynomial.mul_comp, Polynomial.pow_comp]
  · rintro ⟨h, hh⟩
    refine ⟨h.comp (X + C a), ?_⟩
    rw [hh]
    simp [Polynomial.mul_comp, Polynomial.pow_comp]

/-- 截断商 F[t]/(t^e) 中 a+t 的零化子恰为 ((X-a)^e)。 -/
theorem ov_aeval_adjoinRoot_shift {F : Type*} [Field F] {e : ℕ} {a : F}
    (g : F[X]) :
    aeval (algebraMap F (AdjoinRoot ((X : F[X]) ^ e)) a +
      AdjoinRoot.root ((X : F[X]) ^ e)) g = 0 ↔ (X - C a) ^ e ∣ g := by
  have hmk : algebraMap F (AdjoinRoot ((X : F[X]) ^ e)) a +
        AdjoinRoot.root ((X : F[X]) ^ e) =
      AdjoinRoot.mk ((X : F[X]) ^ e) (X + C a) := by
    simp [map_add, AdjoinRoot.mk_X, AdjoinRoot.mk_C, add_comm]
  rw [hmk]
  have : aeval (AdjoinRoot.mk ((X : F[X]) ^ e) (X + C a)) g =
      AdjoinRoot.mk ((X : F[X]) ^ e) (g.comp (X + C a)) := by
    rw [← AdjoinRoot.aeval_eq, ← Polynomial.aeval_comp, AdjoinRoot.aeval_eq]
  rw [this, AdjoinRoot.mk_eq_zero, ov_pow_dvd_comp_iff]

/-- 原文 §2 的交换环 R = ∏_{e=1}^D (F[t]/(t^e))^D。 -/
abbrev ov_R (F : Type*) [Field F] (D : ℕ) : Type _ :=
  ∀ e : Fin D, ∀ _i : Fin D, AdjoinRoot ((X : F[X]) ^ (e.val + 1))

/-- R 实现：split monic m、1≤deg m≤D 时，R 中有元零化子恰为 (m)。
每个不同根 a 用一个截断因子放 a+t，其余因子放标量 a₀。 -/
theorem ov_exists_R_ann {F : Type*} [Field F] {D : ℕ} {m : F[X]}
    (hm : m.Monic) (hsplit : m.Splits) (hdeg1 : 1 ≤ m.natDegree)
    (hdegD : m.natDegree ≤ D) :
    ∃ x : ov_R F D, ∀ g : F[X], aeval x g = 0 ↔ m ∣ g := by
  classical
  -- 根集与重数
  set s : Finset F := m.roots.toFinset with hs
  have hcardroots : m.roots.card = m.natDegree := hsplit.natDegree_eq_card_roots.symm
  have hcards : s.card ≤ D :=
    le_trans (by
      calc s.card ≤ m.roots.card := Multiset.toFinset_card_le _
        _ = m.natDegree := hcardroots) hdegD
  -- 注入 ι : s → Fin D 给每个根分配一个副本
  obtain ⟨ι, hι⟩ : ∃ ι : s → Fin D, Function.Injective ι := by
    have hcards' : Fintype.card s ≤ D := by rwa [Fintype.card_coe]
    refine ⟨fun a => Fin.castLE hcards' ((Fintype.equivFin s) a), fun a b hab => ?_⟩
    apply (Fintype.equivFin s).injective
    exact Fin.castLE_injective hcards' hab
  -- m 的一个根 a₀
  obtain ⟨a₀, ha₀⟩ : ∃ a₀, a₀ ∈ s := by
    by_contra h
    push_neg at h
    have hroots : m.roots = 0 := by
      apply Multiset.eq_zero_of_forall_notMem
      intro a ha
      exact h a (by simpa [hs] using ha)
    simp [hroots] at hcardroots
    omega
  -- 重数范围
  have hμ : ∀ a ∈ s, 1 ≤ m.rootMultiplicity a ∧ m.rootMultiplicity a ≤ D := by
    intro a ha
    have hamem : a ∈ m.roots := by
      simpa [hs] using ha
    constructor
    · rw [← Polynomial.count_roots]
      exact Multiset.count_pos.mpr hamem
    · calc m.rootMultiplicity a = m.roots.count a := (Polynomial.count_roots m).symm
        _ ≤ m.roots.card := Multiset.count_le_card a _
        _ = m.natDegree := hcardroots
        _ ≤ D := hdegD
  -- 元素 x：选中分量放 a+t，其余放标量 a₀
  set sel : Fin D → Fin D → Prop := fun e i =>
    ∃ a : s, e.val + 1 = m.rootMultiplicity a.val ∧ i = ι a with hsel
  obtain ⟨aOf, haOf⟩ : ∃ aOf : ∀ e i, sel e i → s,
      ∀ e i (h : sel e i), e.val + 1 = m.rootMultiplicity (aOf e i h).val ∧
        i = ι (aOf e i h) :=
    ⟨fun e i h => Classical.choose h, fun e i h => Classical.choose_spec h⟩
  set x : ov_R F D := fun e i =>
    if h : sel e i then
      algebraMap F _ (aOf e i h).val + AdjoinRoot.root _
    else algebraMap F _ a₀ with hx
  refine ⟨x, fun g => ?_⟩
  -- 分量判据
  have hcomp_sel : ∀ e i (h : sel e i), aeval (x e i) g = 0 ↔
      (X - C (aOf e i h).val) ^ m.rootMultiplicity (aOf e i h).val ∣ g := by
    intro e i h
    have he : e.val + 1 = m.rootMultiplicity (aOf e i h).val := (haOf e i h).1
    simp only [hx, dif_pos h]
    rw [ov_aeval_adjoinRoot_shift (e := e.val + 1) (a := (aOf e i h).val) g, he]
  have hcomp_nsel : ∀ e i, ¬ sel e i → (aeval (x e i) g = 0 ↔ (X - C a₀) ∣ g) := by
    intro e i h
    simp only [hx, dif_neg h]
    rw [Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval]
    constructor
    · intro hg
      have : eval a₀ g = 0 := by
        by_contra hne
        have hmk : algebraMap F (AdjoinRoot ((X : F[X]) ^ (e.val + 1)))
            (eval a₀ g) = AdjoinRoot.mk _ (C (eval a₀ g)) := by
          simp [AdjoinRoot.mk_C]
        rw [hmk, AdjoinRoot.mk_eq_zero] at hg
        have hdeg := Polynomial.natDegree_le_of_dvd hg (by simp [hne])
        simp at hdeg
      exact Polynomial.dvd_iff_isRoot.mpr this
    · intro hg
      have : eval a₀ g = 0 := Polynomial.dvd_iff_isRoot.mp hg
      simp [this]
  -- aeval x g = 0 ⟺ 每分量为零
  have hpi : aeval x g = 0 ↔ ∀ e i, aeval (x e i) g = 0 := by
    constructor
    · intro h e i
      have := congrFun (congrFun h e) i
      simpa [Polynomial.aeval_pi_apply] using this
    · intro h
      funext e
      funext i
      simpa [Polynomial.aeval_pi_apply] using h e i
  rw [hpi]
  constructor
  · intro h
    -- 每根因子整除 g，再由互素得 m ∣ g
    have hfactor : ∀ a ∈ s, (X - C a) ^ m.rootMultiplicity a ∣ g := by
      intro a ha
      set e : Fin D := ⟨m.rootMultiplicity a - 1, by
        have := (hμ a ha).2
        have := (hμ a ha).1
        omega⟩ with he
      have hsel' : sel e (ι ⟨a, ha⟩) := ⟨⟨a, ha⟩, by
        have h1 := (hμ a ha).1
        show (⟨m.rootMultiplicity a - 1, by
          have h2 := (hμ a ha).2; omega⟩ : Fin D).val + 1 =
          m.rootMultiplicity a
        simp only [Fin.val_mk]
        omega, rfl⟩
      have h1 := (hcomp_sel e (ι ⟨a, ha⟩) hsel').mp (h e (ι ⟨a, ha⟩))
      -- aOf 选出的根与 a 相同（ι 单射）
      have h2 : (aOf e (ι ⟨a, ha⟩) hsel').val = a := by
        have hi := (haOf e (ι ⟨a, ha⟩) hsel').2
        have : aOf e (ι ⟨a, ha⟩) hsel' = ⟨a, ha⟩ := hι hi.symm
        rw [this]
      rwa [h2] at h1
    have hmfact : m = ∏ a ∈ s, (X - C a) ^ m.rootMultiplicity a := by
      rw [← Polynomial.prod_multiset_root_eq_finset_root,
        Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm hcardroots]
    rw [hmfact]
    apply Finset.prod_dvd_of_coprime _ hfactor
    intro a _ha b _hb hab
    exact (Polynomial.isCoprime_X_sub_C_of_isUnit_sub
      (sub_ne_zero_of_ne hab).isUnit).pow
  · intro hg e i
    by_cases hsel' : sel e i
    · rw [hcomp_sel e i hsel']
      exact dvd_trans (Polynomial.pow_rootMultiplicity_dvd m _) hg
    · rw [hcomp_nsel e i hsel']
      exact dvd_trans (by
        rw [Polynomial.dvd_iff_isRoot]
        exact Polynomial.isRoot_of_mem_roots (by simpa [hs] using ha₀)) hg

/-! ## §2 选有限域 F_q -/

/-- 测试多项式模 2 约化。 -/
noncomputable def ov_pbar (s : OvSentence) (j : Fin s.n) : (ZMod 2)[X] :=
  (s.p j).map (Int.castRingHom (ZMod 2))

/-- D：非零约化多项式次数上界（至少 1）。 -/
noncomputable def ov_D (s : OvSentence) : ℕ :=
  max 1 (Finset.univ.sup fun j => (ov_pbar s j).natDegree)

/-- 约化多项式次数和。 -/
noncomputable def ov_sumDeg (s : OvSentence) : ℕ :=
  ∑ j, (ov_pbar s j).natDegree

theorem ov_natDegree_pbar_le (s : OvSentence) (j : Fin s.n) :
    (ov_pbar s j).natDegree ≤ ov_D s := by
  show _ ≤ max 1 _
  exact le_trans (Finset.le_sup (f := fun j => (ov_pbar s j).natDegree) (Finset.mem_univ j)) (le_max_right _ _)

/-- 选 F：分裂域使每个约化多项式分裂且 q 大于次数和。
取 P = (∏ 非零约化多项式)(X^{2^{L}}-X)，L = 次数和+1，F 为其分裂域；
X^{2^L}-X 在 F 中有 2^L 个根，故 q ≥ 2^L > 次数和。 -/
theorem ov_exists_field (s : OvSentence) :
    ∃ (F : Type) (_ : Field F) (_ : Algebra (ZMod 2) F),
      (∀ j, ((ov_pbar s j).map (algebraMap (ZMod 2) F)).Splits) ∧
      ov_sumDeg s < Nat.card F ∧ CharP F 2 := by
  classical
  set L := ov_sumDeg s + 1 with hL
  set k := 2 ^ L with hk
  have hk2 : 2 ≤ k := by
    rw [hk]
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) (by omega)
  set P : (ZMod 2)[X] :=
    (∏ j, if ov_pbar s j = 0 then 1 else ov_pbar s j) * (X ^ k - X) with hP
  have hP0 : P ≠ 0 := by
    rw [hP]
    apply mul_ne_zero
    · apply Finset.prod_ne_zero_iff.mpr
      intro j _
      by_cases hj : ov_pbar s j = 0 <;> simp [hj]
    · apply ne_zero_of_natDegree_gt (n := 0)
      rw [natDegree_X_pow_sub_X (by omega : 1 < k)]
      omega
  refine ⟨P.SplittingField, inferInstance, inferInstance, ?_, ?_, ?_⟩
  · intro j
    by_cases hj : ov_pbar s j = 0
    · simp [hj]
    · have hdvd : ov_pbar s j ∣ P := by
        rw [hP]
        apply dvd_mul_of_dvd_left
        apply dvd_trans _ (Finset.dvd_prod_of_mem _ (Finset.mem_univ j))
        simp [hj]
      have hmap : (ov_pbar s j).map (algebraMap (ZMod 2) P.SplittingField) ∣
          P.map (algebraMap (ZMod 2) P.SplittingField) :=
        Polynomial.map_dvd _ hdvd
      exact Polynomial.Splits.of_dvd (Polynomial.SplittingField.splits P)
        (by
          rw [Ne, Polynomial.map_eq_zero_iff
            (algebraMap (ZMod 2) P.SplittingField).injective]
          exact hP0) hmap
  · -- q ≥ k > 次数和
    have hdvd : (X ^ k - X : (ZMod 2)[X]) ∣ P := by
      rw [hP]; exact dvd_mul_left _ _
    have hsplit : ((X ^ k - X : (ZMod 2)[X]).map
        (algebraMap (ZMod 2) P.SplittingField)).Splits :=
      Polynomial.Splits.of_dvd (Polynomial.SplittingField.splits P)
        (by
          rw [Ne, Polynomial.map_eq_zero_iff
            (algebraMap (ZMod 2) P.SplittingField).injective]
          exact hP0) (Polynomial.map_dvd _ hdvd)
    have hmap_eq : (X ^ k - X : (ZMod 2)[X]).map
          (algebraMap (ZMod 2) P.SplittingField) =
        (X ^ k - X : P.SplittingField[X]) := by simp
    rw [hmap_eq] at hsplit
    have hroots : (X ^ k - X : P.SplittingField[X]).roots.card = k := by
      rw [← hsplit.natDegree_eq_card_roots, natDegree_X_pow_sub_X (by omega)]
    -- 根互不相同（导数为 -1）
    have hchar : CharP P.SplittingField 2 :=
      charP_of_injective_algebraMap
        (algebraMap (ZMod 2) P.SplittingField).injective 2
    have hsep : (X ^ k - X : P.SplittingField[X]).Separable := by
      rw [Polynomial.separable_def]
      have hder : derivative (X ^ k - X : P.SplittingField[X]) = -1 := by
        have hk0 : (k : P.SplittingField) = 0 := by
          haveI := hchar
          have h2 : (2 : P.SplittingField) = 0 := by
            exact_mod_cast CharP.cast_eq_zero P.SplittingField 2
          rw [hk]
          push_cast
          rw [h2]
          exact zero_pow (by omega)
        simp [derivative_sub, derivative_pow, hk0]
      rw [hder]
      exact isCoprime_one_right.neg_right
    have hnodup := Polynomial.nodup_roots hsep
    haveI : Fintype P.SplittingField := Fintype.ofFinite _
    have hcard : k ≤ Nat.card P.SplittingField := by
      rw [← hroots, ← Multiset.toFinset_card_of_nodup hnodup, Nat.card_eq_fintype_card]
      exact Finset.card_le_univ _
    have hksum : ov_sumDeg s < k := by
      rw [hk, hL]
      calc ov_sumDeg s < ov_sumDeg s + 1 := by omega
        _ ≤ 2 ^ (ov_sumDeg s + 1) := (ov_sumDeg s + 1).lt_two_pow_self.le
    exact lt_of_lt_of_le hksum hcard
  · exact charP_of_injective_algebraMap
      (algebraMap (ZMod 2) P.SplittingField).injective 2

/-- 整数测试多项式在 F-代数中的求值等于约化后求值。 -/
theorem ov_aeval_eq_pF {F A : Type*} [Field F] [Algebra (ZMod 2) F]
    [Ring A] [Algebra F A] (s : OvSentence) (x : A) (j : Fin s.n) :
    aeval x (s.p j) =
      aeval x ((ov_pbar s j).map (algebraMap (ZMod 2) F)) := by
  have hmap : (ov_pbar s j).map (algebraMap (ZMod 2) F) =
      (s.p j).map ((algebraMap (ZMod 2) F).comp (Int.castRingHom (ZMod 2))) := by
    rw [ov_pbar, Polynomial.map_map]
  rw [hmap]
  apply Polynomial.aeval_eq_aeval_map
  exact Subsingleton.elim _ _

theorem ov_typeOf_eq_of_forall {s : OvSentence} {A B : Type*} [Ring A] [Ring B]
    {x : A} {y : B}
    (h : ∀ j, aeval x (s.p j) = 0 ↔ aeval y (s.p j) = 0) :
    Formula.typeOf s.p x = Formula.typeOf s.p y := by
  funext j
  by_cases hx : aeval x (s.p j) = 0 <;> by_cases hy : aeval y (s.p j) = 0
  · simp [Formula.typeOf, hx, hy]
  · exact absurd ((h j).mp hx) hy
  · exact absurd ((h j).mpr hy) hx
  · simp [Formula.typeOf, hx, hy]

/-- 类型匹配（§2 核心）：A 中每元的类型在 B 中实现，
只要 B 能实现每个 split monic m（1≤deg≤D）的零化子。 -/
theorem ov_match {F : Type*} [Field F] [Algebra (ZMod 2) F] {s : OvSentence}
    (hsplit : ∀ j, ((ov_pbar s j).map (algebraMap (ZMod 2) F)).Splits)
    (hq : ov_sumDeg s < Nat.card F)
    {A B : Type} [Ring A] [Ring B] [Algebra F A] [Algebra F B]
    [Module.Finite F A] (hA1 : (1 : A) ≠ 0)
    (hBinj : Function.Injective (algebraMap F B))
    (hreal : ∀ m : F[X], m.Monic → m.Splits → 1 ≤ m.natDegree →
      m.natDegree ≤ ov_D s → ∃ y : B, ∀ g : F[X], aeval y g = 0 ↔ m ∣ g)
    (x : A) :
    ∃ y : B, Formula.typeOf s.p x = Formula.typeOf s.p y := by
  classical
  by_cases hcase : ∃ j, ov_pbar s j ≠ 0 ∧ aeval x (s.p j) = 0
  · -- 情形一：x 满足某个非零测试，取 m = minpoly x 在 B 中实现
    obtain ⟨j₀, hj₀, hxj₀⟩ := hcase
    set m := minpoly F x with hm
    have hint : IsIntegral F x := IsIntegral.of_finite F x
    have hmmonic : m.Monic := minpoly.monic hint
    have hann : ∀ g : F[X], aeval x g = 0 ↔ m ∣ g := fun g =>
      ⟨fun h => minpoly.dvd F x h, fun h => by
        obtain ⟨c, hc⟩ := h
        rw [hc, map_mul, minpoly.aeval, zero_mul]⟩
    have hmdvd : m ∣ (ov_pbar s j₀).map (algebraMap (ZMod 2) F) := by
      apply (hann _).mp
      rw [← ov_aeval_eq_pF (F := F) s x j₀]
      exact hxj₀
    have hpF0 : (ov_pbar s j₀).map (algebraMap (ZMod 2) F) ≠ 0 := by
      rw [Ne, Polynomial.map_eq_zero_iff (algebraMap (ZMod 2) F).injective]
      exact hj₀
    have hmsplit : m.Splits :=
      Polynomial.Splits.of_dvd (hsplit j₀) hpF0 hmdvd
    have hmdegD : m.natDegree ≤ ov_D s :=
      le_trans (le_trans (Polynomial.natDegree_le_of_dvd hmdvd hpF0)
        (le_of_eq (Polynomial.natDegree_map _))) (ov_natDegree_pbar_le s j₀)
    have hmdeg1 : 1 ≤ m.natDegree := by
      by_contra hlt
      push Not at hlt
      interval_cases h : m.natDegree
      · have hm1 : m = 1 := hmmonic.natDegree_eq_zero.mp h
        have : aeval x m = 0 := minpoly.aeval F x
        rw [hm1] at this
        simp at this
        exact hA1 this
    obtain ⟨y, hy⟩ := hreal m hmmonic hmsplit hmdeg1 hmdegD
    refine ⟨y, ov_typeOf_eq_of_forall fun j => ?_⟩
    rw [ov_aeval_eq_pF (F := F) s x j, ov_aeval_eq_pF (F := F) s y j]
    exact (hann ((ov_pbar s j).map (algebraMap (ZMod 2) F))).trans
      (hy ((ov_pbar s j).map (algebraMap (ZMod 2) F))).symm
  · -- 情形二：x 不满足任何非零测试，取标量 c 避开所有根
    push Not at hcase
    haveI : Finite F := Nat.finite_of_card_ne_zero (by omega)
    haveI : Fintype F := Fintype.ofFinite F
    set bad : Finset F := Finset.univ.biUnion (fun j =>
      if ov_pbar s j = 0 then ∅
      else ((ov_pbar s j).map (algebraMap (ZMod 2) F)).roots.toFinset) with hbad
    have hbadcard : bad.card ≤ ov_sumDeg s := by
      calc bad.card ≤ ∑ j, (if ov_pbar s j = 0 then ∅
              else ((ov_pbar s j).map (algebraMap (ZMod 2) F)).roots.toFinset).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ j, (ov_pbar s j).natDegree := by
            apply Finset.sum_le_sum
            intro j _
            by_cases hj : ov_pbar s j = 0
            · simp [hj]
            · simp only [hj, if_false]
              calc (((ov_pbar s j).map (algebraMap (ZMod 2) F)).roots.toFinset).card
                  ≤ ((ov_pbar s j).map (algebraMap (ZMod 2) F)).roots.card :=
                    Multiset.toFinset_card_le _
                _ ≤ ((ov_pbar s j).map (algebraMap (ZMod 2) F)).natDegree :=
                    Polynomial.card_roots' _
                _ = (ov_pbar s j).natDegree := Polynomial.natDegree_map _
        _ = ov_sumDeg s := rfl
    obtain ⟨c, hc⟩ : ∃ c : F, c ∉ bad := by
      by_contra h
      push Not at h
      have : Finset.univ ⊆ bad := fun c _ => h c
      have hcard := Finset.card_le_card this
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card] at hcard
      omega
    refine ⟨algebraMap F B c, ov_typeOf_eq_of_forall fun j => ?_⟩
    by_cases hj : ov_pbar s j = 0
    · have hpF : (ov_pbar s j).map (algebraMap (ZMod 2) F) = 0 := by simp [hj]
      rw [ov_aeval_eq_pF (F := F) s x j, ov_aeval_eq_pF (F := F) s (algebraMap F B c) j, hpF]
      simp
    · have hxne : aeval x (s.p j) ≠ 0 := hcase j hj
      have hyne : aeval (algebraMap F B c) (s.p j) ≠ 0 := by
        rw [ov_aeval_eq_pF (F := F) s (algebraMap F B c) j,
          Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval]
        intro hzero
        have heval : eval c ((ov_pbar s j).map (algebraMap (ZMod 2) F)) = 0 :=
          hBinj (by rw [hzero, map_zero])
        apply hc
        rw [hbad]
        apply Finset.mem_biUnion.mpr
        refine ⟨j, Finset.mem_univ j, ?_⟩
        simp only [hj, if_false, Multiset.mem_toFinset]
        exact Polynomial.mem_roots'.mpr ⟨by
          rw [Ne, Polynomial.map_eq_zero_iff (algebraMap (ZMod 2) F).injective]
          exact hj, heval⟩
      exact iff_of_false hxne hyne

/-- §2 结论：φ ∈ B 时每个 n ≥ D 的矩阵环 M_n(F) 都满足 φ。 -/
theorem ov_holds_matrix {F : Type} [Field F] [Algebra (ZMod 2) F]
    {s : OvSentence} (hs : ov_B s)
    (hsplit : ∀ j, ((ov_pbar s j).map (algebraMap (ZMod 2) F)).Splits)
    (hq : ov_sumDeg s < Nat.card F)
    {n : ℕ} (hn : ov_D s ≤ n) :
    Formula.Holds s.p (Matrix (Fin n) (Fin n) F) s.φ := by
  classical
  have hD1 : 1 ≤ ov_D s := le_max_left _ _
  have hn1 : 1 ≤ n := le_trans hD1 hn
  -- R 与矩阵环实现类型相同
  have hreal_matrix : ∀ m : F[X], m.Monic → m.Splits → 1 ≤ m.natDegree →
      m.natDegree ≤ ov_D s →
      ∃ y : Matrix (Fin n) (Fin n) F, ∀ g : F[X], aeval y g = 0 ↔ m ∣ g := by
    intro m hm hmsplit hm1 hmD
    obtain ⟨a, ha⟩ : ∃ a, a ∈ m.roots := by
      have hcard : m.roots.card = m.natDegree :=
        hmsplit.natDegree_eq_card_roots.symm
      apply Multiset.exists_mem_of_ne_zero
      rw [← Multiset.card_pos, hcard]
      omega
    exact ov_exists_matrix_ann hm (le_trans hmD hn)
      (Polynomial.dvd_iff_isRoot.mpr (Polynomial.isRoot_of_mem_roots ha))
  have hreal_R : ∀ m : F[X], m.Monic → m.Splits → 1 ≤ m.natDegree →
      m.natDegree ≤ ov_D s →
      ∃ y : ov_R F (ov_D s), ∀ g : F[X], aeval y g = 0 ↔ m ∣ g :=
    fun m hm hmsplit hm1 hmD => ov_exists_R_ann hm hmsplit hm1 hmD
  have hR1 : (1 : ov_R F (ov_D s)) ≠ 0 := by
    intro h
    have hcomp := congrFun (congrFun h ⟨0, hD1⟩) ⟨0, hD1⟩
    simp only [Pi.one_apply, Pi.zero_apply] at hcomp
    -- AdjoinRoot (X^1) 中 1 ≠ 0
    have : (1 : AdjoinRoot ((X : F[X]) ^ (0 + 1))) ≠ 0 := by
      intro h10
      have hmk : AdjoinRoot.mk ((X : F[X]) ^ (0 + 1)) 1 = 0 := by
        rw [← h10]
        simp
      rw [AdjoinRoot.mk_eq_zero] at hmk
      have hdeg := Polynomial.natDegree_le_of_dvd hmk (by simp)
      simp at hdeg
    exact this hcomp
  have hM1 : (1 : Matrix (Fin n) (Fin n) F) ≠ 0 := by
    intro h
    have hcomp := congrFun (congrFun h ⟨0, hn1⟩) ⟨0, hn1⟩
    simp at hcomp
  have hinj_matrix : Function.Injective
      (algebraMap F (Matrix (Fin n) (Fin n) F)) := by
    intro c d h
    have hcomp := congrFun (congrFun h ⟨0, hn1⟩) ⟨0, hn1⟩
    simpa [Matrix.algebraMap_eq_diagonal] using hcomp
  have hinj_R : Function.Injective (algebraMap F (ov_R F (ov_D s))) := by
    intro c d h
    have hcomp := congrFun (congrFun h ⟨0, hD1⟩) ⟨0, hD1⟩
    simp only [Pi.algebraMap_apply] at hcomp
    have hinj : Function.Injective
        (algebraMap F (AdjoinRoot ((X : F[X]) ^ (0 + 1)))) := by
      rw [AdjoinRoot.algebraMap_eq]
      apply AdjoinRoot.of.injective_of_monic_of_degree_pos (monic_X_pow _)
      rw [Polynomial.degree_X_pow]
      simp
    exact hinj hcomp
  haveI : Finite F := Nat.finite_of_card_ne_zero (by omega)
  haveI : Fintype F := Fintype.ofFinite F
  haveI : Module.Finite F (ov_R F (ov_D s)) := by
    have hfin : ∀ (e : Fin (ov_D s)) (i : Fin (ov_D s)),
        Finite (AdjoinRoot ((X : F[X]) ^ (e.val + 1))) := by
      intro e i
      exact (AdjoinRoot.powerBasisAux
          (f := (X : F[X]) ^ (e.val + 1)) (monic_X_pow _).ne_zero).equivFun.toEquiv
        |>.finite_iff.mpr inferInstance
    haveI : Finite (ov_R F (ov_D s)) :=
      @Pi.finite _ _ _ (fun e => @Pi.finite _ _ _ (fun i => hfin e i))
    exact Module.Finite.of_finite
  have htypes : Formula.realizedTypes s.p (ov_R F (ov_D s)) =
      Formula.realizedTypes s.p (Matrix (Fin n) (Fin n) F) := by
    apply Set.Subset.antisymm
    · rintro _ ⟨x, rfl⟩
      obtain ⟨y, hy⟩ := ov_match hsplit hq hR1 hinj_matrix hreal_matrix x
      exact ⟨y, hy.symm⟩
    · rintro _ ⟨x, rfl⟩
      obtain ⟨y, hy⟩ := ov_match hsplit hq hM1 hinj_R hreal_R x
      exact ⟨y, hy.symm⟩
  have hRholds : Formula.Holds s.p (ov_R F (ov_D s)) s.φ := hs.2 _
  exact (Formula.holds_iff_of_realizedTypes_eq htypes s.φ).mp hRholds

/-! ## §3 素数阶与不可约因子次数 -/

/-- 选素数 r ∣ 1+q+⋯+q^{d-1}：q 模 r 的阶恰为素数 d。 -/
theorem ov_exists_prime_order {q d : ℕ} (hd : d.Prime) (hq : 2 ≤ q)
    (hdq : q - 1 < d) :
    ∃ r : ℕ, r.Prime ∧ r ∣ q ^ d - 1 ∧ ¬ r ∣ q ∧
      ∀ k : ℕ, r ∣ q ^ k - 1 → d ∣ k := by
  set s : ℕ := ∑ i ∈ Finset.range d, q ^ i with hs
  have hs1 : 1 < s := by
    rw [hs]
    calc 1 < 1 + q := by omega
      _ = ∑ i ∈ Finset.range 2, q ^ i := by
          rw [Finset.sum_range_succ, Finset.sum_range_succ]
          simp
      _ ≤ ∑ i ∈ Finset.range d, q ^ i := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro i hi
            simp only [Finset.mem_range] at hi ⊢
            omega
          · intro i _ _
            exact Nat.zero_le _
  obtain ⟨r, hr, hrs⟩ := Nat.exists_prime_and_dvd (by omega : s ≠ 1)
  have hrq : ¬ r ∣ q := by
    intro hrq
    have : r ∣ 1 := by
      have h1 : s = 1 + q * ∑ i ∈ Finset.range (d - 1), q ^ i := by
        rw [hs, show d = (d - 1) + 1 by omega, Finset.sum_range_succ']
        simp only [pow_zero, Finset.mul_sum, pow_succ]
        rw [add_comm]
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        rw [mul_comm]
      rw [h1] at hrs
      have hsub := Nat.dvd_sub hrs (dvd_mul_of_dvd_left hrq (∑ i ∈ Finset.range (d - 1), q ^ i))
      simpa using hsub
    exact hr.not_dvd_one this
  have hqdvd : r ∣ q ^ d - 1 := by
    have hcast : ((q ^ d - 1 : ℕ) : ZMod r) = 0 := by
      rw [Nat.cast_sub (Nat.one_le_pow d q (by omega)), Nat.cast_pow,
        Nat.cast_one]
      have hgeom := geom_sum_mul (q : ZMod r) d
      have hs0 : ((s : ℕ) : ZMod r) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr hrs
      rw [hs] at hs0
      push_cast at hs0
      rw [← hgeom, hs0, zero_mul]
    exact (ZMod.natCast_eq_zero_iff _ _).mp hcast
  refine ⟨r, hr, hqdvd, hrq, fun k hk => ?_⟩
  -- q 模 r 阶为 d
  have hcop : Nat.Coprime q r :=
    (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hr).mpr hrq))
  set u : (ZMod r)ˣ := ZMod.unitOfCoprime q hcop with hu
  have huval : (u : ZMod r) = q := ZMod.coe_unitOfCoprime q hcop
  have hupow : ∀ k : ℕ, r ∣ q ^ k - 1 → u ^ k = 1 := by
    intro k hk
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, huval, Units.val_one]
    have hcast : ((q ^ k - 1 : ℕ) : ZMod r) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr hk
    rw [Nat.cast_sub (Nat.one_le_pow k q (by omega)), Nat.cast_pow,
      Nat.cast_one, sub_eq_zero] at hcast
    exact hcast
  have hord_dvd : orderOf u ∣ d := orderOf_dvd_of_pow_eq_one (hupow d hqdvd)
  have hord_ne_one : orderOf u ≠ 1 := by
    intro h1
    have hu1 : u = 1 := orderOf_eq_one_iff.mp h1
    -- q ≡ 1 (mod r) 蕴含 r ∣ q-1 且 r ∣ d，矛盾
    have hq1 : (q : ZMod r) = 1 := by
      have := congrArg Units.val hu1
      rwa [huval, Units.val_one] at this
    have hr_dvd_qsub : r ∣ q - 1 := by
      have hcast : ((q - 1 : ℕ) : ZMod r) = 0 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one, hq1, sub_self]
      exact (ZMod.natCast_eq_zero_iff _ _).mp hcast
    have hr_dvd_d : r ∣ d := by
      have hcast : ((s : ℕ) : ZMod r) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr hrs
      rw [hs] at hcast
      push_cast at hcast
      rw [hq1] at hcast
      simp at hcast
      exact (ZMod.natCast_eq_zero_iff _ _).mp hcast
    have hrd : r = d := (Nat.prime_dvd_prime_iff_eq hr hd).mp hr_dvd_d
    have : r ≤ q - 1 := Nat.le_of_dvd (by omega) hr_dvd_qsub
    omega
  have hord : orderOf u = d := by
    rcases (Nat.Prime.eq_one_or_self_of_dvd hd _ hord_dvd) with h | h
    · exact absurd h hord_ne_one
    · exact h
  rw [← hord]
  exact orderOf_dvd_of_pow_eq_one (hupow k hk)

/-- 无平方因子 m 不整除 h 时，有不可约因子不整除 h。 -/
theorem ov_exists_irreducible_dvd_not_dvd {F : Type*} [Field F]
    {m h : F[X]} (hm : m ≠ 0) (hsq : Squarefree m) (hnd : ¬ m ∣ h) :
    ∃ f : F[X], Irreducible f ∧ f ∣ m ∧ ¬ f ∣ h := by
  classical
  letI : StrongNormalizationMonoid F[X] :=
    UniqueFactorizationMonoid.strongNormalizationMonoid
  by_contra hcon
  push Not at hcon
  apply hnd
  -- m 的规范因子两两互素且都整除 h
  have hnodup : (UniqueFactorizationMonoid.normalizedFactors m).Nodup :=
    (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hm).mp hsq
  have hprod_dvd : (UniqueFactorizationMonoid.normalizedFactors m).prod ∣ h := by
    rw [show (UniqueFactorizationMonoid.normalizedFactors m).prod =
        ∏ f ∈ (UniqueFactorizationMonoid.normalizedFactors m).toFinset, f from by
      rw [Finset.prod, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnodup]
      simp]
    apply Finset.prod_dvd_of_coprime
    · intro f hf g hg hfg
      replace hf : f ∈ UniqueFactorizationMonoid.normalizedFactors m :=
        by simpa only [Finset.mem_coe, Multiset.mem_toFinset] using hf
      replace hg : g ∈ UniqueFactorizationMonoid.normalizedFactors m :=
        by simpa only [Finset.mem_coe, Multiset.mem_toFinset] using hg
      have hfp := UniqueFactorizationMonoid.prime_of_normalized_factor _ hf
      have hgp := UniqueFactorizationMonoid.prime_of_normalized_factor _ hg
      show IsCoprime f g
      rw [Prime.coprime_iff_not_dvd hfp]
      intro hfdvdg
      apply hfg
      have hassoc : Associated f g :=
        (hfp.irreducible.associated_of_dvd hgp.irreducible hfdvdg)
      have hfnorm : normalize f = f :=
        UniqueFactorizationMonoid.normalize_normalized_factor f hf
      have hgnorm : normalize g = g :=
        UniqueFactorizationMonoid.normalize_normalized_factor g hg
      rw [← hfnorm, ← hgnorm]
      exact normalize_eq_normalize_iff.mpr ⟨hfdvdg, hassoc.symm.dvd⟩
    · intro f hf
      replace hf : f ∈ UniqueFactorizationMonoid.normalizedFactors m :=
        by simpa only [Finset.mem_coe, Multiset.mem_toFinset] using hf
      have hfp := UniqueFactorizationMonoid.prime_of_normalized_factor _ hf
      exact hcon f hfp.irreducible
        (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hf)
  have hassoc := UniqueFactorizationMonoid.prod_normalizedFactors hm
  exact hassoc.dvd_iff_dvd_left.mp hprod_dvd

/-- 不可约因子次数被 d 整除：f ∣ X^{rs}-1、f ∤ X^s-1、
r 素数且 r ∣ q^k-1 ⇒ d ∣ k 时 d ∣ deg f（Frobenius 轨道论证的次数版）。 -/
theorem ov_dvd_natDegree_of_irreducible {F : Type*} [Field F] [Fintype F]
    {f : F[X]} (hf : Irreducible f) {r s d : ℕ} (hr : r.Prime)
    (hdvd : f ∣ X ^ (r * s) - 1) (hndvd : ¬ f ∣ X ^ s - 1)
    (hord : ∀ k : ℕ, r ∣ Nat.card F ^ k - 1 → d ∣ k) :
    d ∣ f.natDegree := by
  classical
  haveI : Fact (Irreducible f) := ⟨hf⟩
  set E := AdjoinRoot f with hE
  set α : E := AdjoinRoot.root f with hα
  haveI : Module.Finite F E :=
    Module.Finite.of_basis (AdjoinRoot.powerBasisAux hf.ne_zero)
  haveI : Finite F := Finite.of_fintype F
  haveI : Finite E :=
    (AdjoinRoot.powerBasisAux hf.ne_zero).equivFun.toEquiv.finite_iff.mpr
      inferInstance
  haveI : Fintype E := Fintype.ofFinite E
  have hfinrank : Module.finrank F E = f.natDegree := by
    simpa using Module.finrank_eq_card_basis
      (AdjoinRoot.powerBasisAux hf.ne_zero)
  have hcardE : Nat.card E = Nat.card F ^ f.natDegree := by
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F) (V := E),
      hfinrank, Nat.card_eq_fintype_card]
  have hαpow : α ^ (r * s) = 1 := by
    have h0 : aeval α (X ^ (r * s) - 1 : F[X]) = 0 := by
      rw [hα, AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero]
      exact hdvd
    simp only [map_sub, map_pow, aeval_X, map_one] at h0
    exact sub_eq_zero.mp h0
  have hαs : α ^ s ≠ 1 := by
    intro h1
    apply hndvd
    have h0 : aeval α (X ^ s - 1 : F[X]) = 0 := by simp [h1]
    rw [hα, AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero] at h0
    exact h0
  have hα0 : α ≠ 0 := by
    intro h0
    rw [h0] at hαpow
    by_cases hrs : r * s = 0
    · have hs0 : s = 0 := by
        rcases Nat.mul_eq_zero.mp hrs with h | h
        · have := hr.two_le; omega
        · exact h
      exact hαs (by simp [hs0])
    · rw [zero_pow hrs] at hαpow
      exact zero_ne_one hαpow
  -- r ∣ orderOf α
  set u : Eˣ := Units.mk0 α hα0 with hu
  have hu_rs : u ^ (r * s) = 1 := by
    apply Units.ext
    simpa [hu] using hαpow
  have hu_s : u ^ s ≠ 1 := by
    intro h1
    apply hαs
    have := congrArg Units.val h1
    simpa [hu] using this
  have hr_order : r ∣ orderOf u := by
    by_contra hnd
    have hcop : Nat.Coprime (orderOf u) r :=
      Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hr).mpr hnd)
    have hord_s : orderOf u ∣ s :=
      hcop.dvd_of_dvd_mul_left (orderOf_dvd_of_pow_eq_one hu_rs)
    exact hu_s (orderOf_dvd_iff_pow_eq_one.mp hord_s)
  -- α^{q^{deg f}} = α，故 orderOf α ∣ q^{deg f}-1
  have hαcard : α ^ Nat.card E = α := by
    rw [Nat.card_eq_fintype_card]
    exact FiniteField.pow_card α
  have hqdeg : 1 ≤ Nat.card F ^ f.natDegree :=
    Nat.one_le_pow _ _ (Nat.card_pos)
  have hu_q : u ^ (Nat.card F ^ f.natDegree - 1) = 1 := by
    apply Units.ext
    simp only [hu, Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one]
    apply mul_right_cancel₀ hα0
    rw [← pow_succ, Nat.sub_add_cancel hqdeg, ← hcardE, one_mul]
    exact hαcard
  have hr_q : r ∣ Nat.card F ^ f.natDegree - 1 :=
    dvd_trans hr_order (orderOf_dvd_of_pow_eq_one hu_q)
  exact hord _ hr_q

/-- 矩阵环中存在精确阶 r 的元（d = q 模 r 的阶，d ≤ n）。 -/
theorem ov_exists_matrix_ord {F : Type} [Field F] [Fintype F]
    {n d r : ℕ} (hd : d.Prime) (hr : r.Prime)
    (hrdvd : r ∣ Nat.card F ^ d - 1)
    (hord : ∀ k : ℕ, r ∣ Nat.card F ^ k - 1 → d ∣ k)
    (hrF : (r : F) ≠ 0) (hdn : d ≤ n) :
    ∃ A : Matrix (Fin n) (Fin n) F, ov_ord r A := by
  classical
  -- X^r-1 的不可约因子 f ∤ X-1
  obtain ⟨f, hf, hfdvd, hfndvd⟩ := ov_exists_irreducible_dvd_not_dvd
    (m := X ^ r - 1) (h := X - 1)
    (by
      apply ne_zero_of_natDegree_gt (n := 0)
      rw [show (X ^ r - 1 : F[X]) = X ^ r - C 1 by simp,
        natDegree_X_pow_sub_C]
      exact hr.pos)
    (Polynomial.Separable.squarefree
      (Polynomial.separable_X_pow_sub_C 1 hrF one_ne_zero))
    (by
      intro hdvd
      have hdeg := Polynomial.natDegree_le_of_dvd hdvd (by
        rw [show (X - 1 : F[X]) = X - C 1 by simp]
        exact X_sub_C_ne_zero 1)
      rw [show (X ^ r - 1 : F[X]) = X ^ r - C 1 by simp,
        natDegree_X_pow_sub_C,
        show (X - 1 : F[X]) = X - C 1 by simp, natDegree_X_sub_C] at hdeg
      have := hr.two_le
      omega)
  -- deg f = d
  have hdeg_dvd : d ∣ f.natDegree := by
    have := ov_dvd_natDegree_of_irreducible hf hr (s := 1) (d := d)
      (by simpa using hfdvd) (by simpa using hfndvd) hord
    exact this
  have hdeg_dvd_d : f.natDegree ∣ d := by
    -- Frobenius σ 的阶 = deg f，且 σ^d 固定 root f
    haveI : Fact (Irreducible f) := ⟨hf⟩
    set E := AdjoinRoot f with hE
    haveI : Module.Finite F E := Module.Finite.of_basis (AdjoinRoot.powerBasisAux hf.ne_zero)
    haveI : Finite F := Finite.of_fintype F
    haveI : Finite E :=
      (AdjoinRoot.powerBasisAux hf.ne_zero).equivFun.toEquiv.finite_iff.mpr
        inferInstance
    have hfinrank : Module.finrank F E = f.natDegree := by
      simpa using Module.finrank_eq_card_basis
        (AdjoinRoot.powerBasisAux hf.ne_zero)
    set σ : E →ₐ[F] E := FiniteField.frobeniusAlgHom F E with hσ
    have hσord : orderOf σ = f.natDegree := by
      rw [hσ, FiniteField.orderOf_frobeniusAlgHom, hfinrank]
    have hαr : (AdjoinRoot.root f) ^ r = 1 := by
      have h0 : aeval (AdjoinRoot.root f) (X ^ r - 1 : F[X]) = 0 := by
        rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero]
        exact hfdvd
      simp only [map_sub, map_pow, aeval_X, map_one] at h0
      exact sub_eq_zero.mp h0
    have hαqd : (AdjoinRoot.root f) ^ Nat.card F ^ d = AdjoinRoot.root f := by
      obtain ⟨t, ht⟩ := hrdvd
      have h1 : (AdjoinRoot.root f) ^ (Nat.card F ^ d - 1) = 1 := by
        rw [ht, pow_mul, hαr, one_pow]
      have hq1 : 1 ≤ Nat.card F ^ d :=
        Nat.one_le_pow _ _ Nat.card_pos
      calc (AdjoinRoot.root f) ^ Nat.card F ^ d
          = (AdjoinRoot.root f) ^ (Nat.card F ^ d - 1) * AdjoinRoot.root f := by
            rw [← pow_succ, Nat.sub_add_cancel hq1]
        _ = AdjoinRoot.root f := by rw [h1, one_mul]
    have hσd : σ ^ d = 1 := by
      apply AdjoinRoot.algHom_ext
      show (σ ^ d) (AdjoinRoot.root f) = (1 : E →ₐ[F] E) (AdjoinRoot.root f)
      rw [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate,
        AlgHom.one_apply, ← Nat.card_eq_fintype_card]
      exact hαqd
    rw [← hσord]
    exact orderOf_dvd_of_pow_eq_one hσd
  have hdeg : f.natDegree = d :=
    Nat.dvd_antisymm hdeg_dvd_d hdeg_dvd
  -- 规范化 f 后用矩阵实现（标量块取 1）
  set m := C f.leadingCoeff⁻¹ * f with hm
  have hlc : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf.ne_zero
  have hmmonic : m.Monic := by
    rw [hm, Polynomial.Monic.def, leadingCoeff_mul, leadingCoeff_C]
    field_simp
  have hmdeg : m.natDegree = d := by
    rw [hm, natDegree_C_mul (by simp [hlc])]
    exact hdeg
  have hassoc : Associated m f := by
    refine ⟨(isUnit_C.mpr (isUnit_iff_ne_zero.mpr hlc)).unit, ?_⟩
    simp only [IsUnit.unit_spec, hm]
    rw [mul_assoc, mul_comm f (C f.leadingCoeff), ← mul_assoc, ← C_mul,
      inv_mul_cancel₀ hlc, C_1, one_mul]
  have hmdvd : m ∣ X ^ r - 1 := hassoc.dvd_iff_dvd_left.mpr hfdvd
  have hmndvd : ¬ m ∣ X - 1 := by
    intro h
    apply hfndvd
    exact hassoc.dvd_iff_dvd_left.mp h
  obtain ⟨A, hAann, hAann'⟩ := ov_exists_matrix_ann' (n := n) hmmonic
    (by rw [hmdeg]; exact hdn) (a := 1)
  have hAr : A ^ r = 1 := by
    have h0 : aeval A (X ^ r - 1 : F[X]) = 0 :=
      hAann _ hmdvd (by
        have hdvd1 : (X - C (1 : F)) ∣ X ^ r - 1 := by
          rw [Polynomial.dvd_iff_isRoot]
          simp
        simpa using hdvd1)
    simp only [map_sub, map_pow, aeval_X, map_one] at h0
    exact sub_eq_zero.mp h0
  have hA1 : A ≠ 1 := by
    intro h1
    apply hmndvd
    apply hAann'
    rw [h1]
    simp
  refine ⟨A, hAr, fun j hj1 hjr hjpow => ?_⟩
  haveI : Fact r.Prime := ⟨hr⟩
  set u := ov_unitOfPow hr.one_le hAr with hu
  have hu1 : u ≠ 1 := by
    intro h1
    apply hA1
    have := congrArg Units.val h1
    simpa [hu, ov_unitOfPow] using this
  have hordA : orderOf u = r := by
    apply orderOf_eq_prime _ hu1
    apply Units.ext
    simp [hu, ov_unitOfPow, hAr]
  have huj : u ^ j = 1 := by
    apply Units.ext
    simpa [hu, ov_unitOfPow] using hjpow
  have : r ∣ j := hordA ▸ orderOf_dvd_of_pow_eq_one huj
  have := Nat.le_of_dvd (by omega) this
  omega

/-- 矩阵环中无精确阶 r₁r₂ 的元。 -/
theorem ov_no_matrix_ord {F : Type} [Field F] [Fintype F] [CharP F 2]
    {n d₁ d₂ r₁ r₂ : ℕ} (hd₁ : d₁.Prime) (hd₂ : d₂.Prime) (hdlt : d₂ < d₁)
    (hr₁ : r₁.Prime) (hr₂ : r₂.Prime)
    (hord₁ : ∀ k : ℕ, r₁ ∣ Nat.card F ^ k - 1 → d₁ ∣ k)
    (hord₂ : ∀ k : ℕ, r₂ ∣ Nat.card F ^ k - 1 → d₂ ∣ k)
    (hr₁F : (r₁ : F) ≠ 0) (hr₂F : (r₂ : F) ≠ 0)
    (hn : n = d₁) (A : Matrix (Fin n) (Fin n) F) :
    ¬ ov_ord (r₁ * r₂) A := by
  intro hA
  classical
  set m := minpoly F A with hm
  have hint : IsIntegral F A := IsIntegral.of_finite F A
  have hmmonic : m.Monic := minpoly.monic hint
  have hann : ∀ g : F[X], aeval A g = 0 ↔ m ∣ g := fun g =>
    ⟨fun h => minpoly.dvd F A h, fun h => by
      obtain ⟨c, hc⟩ := h
      rw [hc, map_mul, minpoly.aeval, zero_mul]⟩
  have hmdvd : m ∣ X ^ (r₁ * r₂) - 1 := by
    apply (hann _).mp
    simp [hA.1]
  have hmndvd₂ : ¬ m ∣ X ^ r₂ - 1 := by
    intro h
    have h0 : aeval A (X ^ r₂ - 1 : F[X]) = 0 := (hann _).mpr h
    have : A ^ r₂ = 1 := by
      simp only [map_sub, map_pow, aeval_X, map_one] at h0
      exact sub_eq_zero.mp h0
    exact hA.2 r₂ hr₂.one_le (by
      have : r₂ < r₁ * r₂ := by
        calc r₂ = 1 * r₂ := by rw [one_mul]
          _ < r₁ * r₂ :=
              mul_lt_mul_of_pos_right hr₁.one_lt hr₂.pos
      exact this) this
  have hmndvd₁ : ¬ m ∣ X ^ r₁ - 1 := by
    intro h
    have h0 : aeval A (X ^ r₁ - 1 : F[X]) = 0 := (hann _).mpr h
    have : A ^ r₁ = 1 := by
      simp only [map_sub, map_pow, aeval_X, map_one] at h0
      exact sub_eq_zero.mp h0
    exact hA.2 r₁ hr₁.one_le (by
      have : r₁ < r₁ * r₂ := by
        calc r₁ = r₁ * 1 := by rw [mul_one]
          _ < r₁ * r₂ :=
              mul_lt_mul_of_pos_left hr₂.one_lt hr₁.pos
      exact this) this
  have hmdeg : m.natDegree ≤ n := by
    have hdvd_char : m ∣ A.charpoly :=
      minpoly.dvd F A (Matrix.aeval_self_charpoly A)
    calc m.natDegree ≤ A.charpoly.natDegree :=
          Polynomial.natDegree_le_of_dvd hdvd_char
            (Matrix.charpoly_monic A).ne_zero
      _ = n := by
          rw [Matrix.charpoly_natDegree_eq_dim]
          simp
  have hmsq : Squarefree m := by
    have hsep : (X ^ (r₁ * r₂) - 1 : F[X]).Separable :=
      Polynomial.separable_X_pow_sub_C 1 (by
        simp [Nat.cast_mul, hr₁F, hr₂F]) one_ne_zero
    exact (hsep.of_dvd hmdvd).squarefree
  obtain ⟨f₁, hf₁, hf₁dvd, hf₁ndvd⟩ :=
    ov_exists_irreducible_dvd_not_dvd hmmonic.ne_zero hmsq hmndvd₂
  obtain ⟨f₂, hf₂, hf₂dvd, hf₂ndvd⟩ :=
    ov_exists_irreducible_dvd_not_dvd hmmonic.ne_zero hmsq hmndvd₁
  have hd₁deg : d₁ ∣ f₁.natDegree :=
    ov_dvd_natDegree_of_irreducible hf₁ hr₁
      (dvd_trans hf₁dvd hmdvd) hf₁ndvd hord₁
  have hd₂deg : d₂ ∣ f₂.natDegree := by
    have := ov_dvd_natDegree_of_irreducible hf₂ hr₂ (s := r₁) (d := d₂)
      (by
        rw [mul_comm] at hmdvd
        exact dvd_trans hf₂dvd hmdvd) hf₂ndvd hord₂
    exact this
  have hf₁deg_le : f₁.natDegree ≤ d₁ := by
    calc f₁.natDegree ≤ m.natDegree :=
          Polynomial.natDegree_le_of_dvd hf₁dvd hmmonic.ne_zero
      _ ≤ n := hmdeg
      _ = d₁ := hn
  have hf₁deg_pos : 0 < f₁.natDegree := hf₁.natDegree_pos
  have hf₁deg : f₁.natDegree = d₁ := by
    rcases Nat.le_of_dvd hf₁deg_pos hd₁deg with h
    omega
  -- f₂ ∣ m 且 deg m ≤ d₁ = deg f₁，故 f₂ 与 f₁ 相伴，d₂ ∣ d₁ 矛盾
  have hf₂deg_le : f₂.natDegree ≤ d₁ := by
    calc f₂.natDegree ≤ m.natDegree :=
          Polynomial.natDegree_le_of_dvd hf₂dvd hmmonic.ne_zero
      _ ≤ n := hmdeg
      _ = d₁ := hn
  have hmdeg_eq : m.natDegree = d₁ := by
    have h1 : f₁.natDegree ≤ m.natDegree :=
      Polynomial.natDegree_le_of_dvd hf₁dvd hmmonic.ne_zero
    omega
  have hm_dvd_f₁ : m ∣ f₁ := by
    -- deg 相等且 f₁ ∣ m 蕴含 m ∣ f₁
    obtain ⟨c, hc⟩ := hf₁dvd
    have hcdeg : c.natDegree = 0 := by
      have hmul : m.natDegree = f₁.natDegree + c.natDegree := by
        rw [hc]
        exact Polynomial.natDegree_mul hf₁.ne_zero (by
          intro hc0
          rw [hc0, mul_zero] at hc
          exact hmmonic.ne_zero hc)
      omega
    have hcunit : IsUnit c := by
      rw [Polynomial.isUnit_iff]
      refine ⟨c.coeff 0, isUnit_iff_ne_zero.mpr (fun hcoeff => ?_),
        (Polynomial.eq_C_of_natDegree_eq_zero hcdeg).symm⟩
      have hc0 : c = 0 := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hcdeg, hcoeff, C_0]
      rw [hc0, mul_zero] at hc
      exact hmmonic.ne_zero hc
    obtain ⟨u, hu⟩ := hcunit
    refine ⟨((u⁻¹ : F[X]ˣ) : F[X]), ?_⟩
    rw [hc, ← hu]
    simp [mul_assoc]
  have hassoc_m_f₁ : Associated m f₁ :=
    (associated_of_dvd_dvd hf₁dvd hm_dvd_f₁).symm
  have hf₂dvd_f₁ : f₂ ∣ f₁ :=
    dvd_trans hf₂dvd hassoc_m_f₁.dvd
  have hassoc : Associated f₂ f₁ :=
    hf₂.associated_of_dvd hf₁ hf₂dvd_f₁
  have hf₂deg : f₂.natDegree = d₁ := by
    rw [← hf₁deg]
    exact le_antisymm
      (Polynomial.natDegree_le_of_dvd hassoc.dvd hf₁.ne_zero)
      (Polynomial.natDegree_le_of_dvd hassoc.symm.dvd hf₂.ne_zero)
  rw [hf₂deg] at hd₂deg
  have : d₂ = d₁ := (Nat.prime_dvd_prime_iff_eq hd₂ hd₁).mp hd₂deg
  omega

/-! ## §4 结论：B 无最小元 -/

/-- 主定理：每个 φ ∈ B 都有 ψ ∈ B 不被 φ 蕴含。 -/
theorem ov_no_least (s : OvSentence) (hs : ov_B s) :
    ∃ t : OvSentence, ov_B t ∧ ¬ ov_implies s t := by
  classical
  obtain ⟨F, hF, halg, hsplit, hq, hchar⟩ := ov_exists_field s
  letI := hF
  letI := halg
  haveI : Finite F := Nat.finite_of_card_ne_zero (by omega)
  haveI : Fintype F := Fintype.ofFinite F
  set q := Nat.card F with hqdef
  have hq2 : 2 ≤ q := by
    rw [hqdef, Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card
  have hD1 : 1 ≤ ov_D s := le_max_left _ _
  -- 选素数 d₁ > d₂ > max(D, q-1)
  obtain ⟨d₂, hd₂ge, hd₂⟩ :=
    Nat.exists_infinite_primes (max (ov_D s) (q - 1) + 1)
  obtain ⟨d₁, hd₁ge, hd₁⟩ := Nat.exists_infinite_primes (d₂ + 1)
  have hd₂gt : max (ov_D s) (q - 1) < d₂ := by omega
  have hd₁gt : d₂ < d₁ := by omega
  have hd₂D : ov_D s < d₂ := lt_of_le_of_lt (le_max_left _ _) hd₂gt
  have hd₂q : q - 1 < d₂ := lt_of_le_of_lt (le_max_right _ _) hd₂gt
  -- 素数 r₁, r₂
  obtain ⟨r₁, hr₁, hr₁dvd, hr₁q, hord₁⟩ :=
    ov_exists_prime_order hd₁ hq2 (by omega)
  obtain ⟨r₂, hr₂, hr₂dvd, hr₂q, hord₂⟩ :=
    ov_exists_prime_order hd₂ hq2 hd₂q
  have hrne : r₁ ≠ r₂ := by
    intro h
    have hdvd : d₁ ∣ d₂ := hord₁ d₂ (h ▸ hr₂dvd)
    have := Nat.le_of_dvd hd₂.pos hdvd
    omega
  -- (rᵢ : F) ≠ 0：否则 2 ∣ rᵢ，而 q 为偶数与 rᵢ ∤ q 矛盾
  have hqeven : 2 ∣ q := by
    have hcard : Fintype.card F = 2 ^ Module.finrank (ZMod 2) F := by
      rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := F), ZMod.card]
    have hfinpos : 0 < Module.finrank (ZMod 2) F := by
      apply Module.finrank_pos
    rw [hqdef, Nat.card_eq_fintype_card, hcard]
    exact dvd_pow_self 2 (by omega)
  have hrF : ∀ r : ℕ, r.Prime → ¬ r ∣ q → (r : F) ≠ 0 := by
    intro r hr hrq hr0
    have h2r : 2 ∣ r := by
      haveI := hchar
      exact (CharP.cast_eq_zero_iff F 2 r).mp hr0
    have hr2 : r = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hr).mp h2r).symm
    exact hrq (by rw [hr2]; exact hqeven)
  have hr₁F : (r₁ : F) ≠ 0 := hrF r₁ hr₁ hr₁q
  have hr₂F : (r₂ : F) ≠ 0 := hrF r₂ hr₂ hr₂q
  -- ψ = ψ_{r₁,r₂} ∈ B，矩阵环 M_{d₁}(F) 满足 φ 不满足 ψ
  refine ⟨ov_psi r₁ r₂ hr₁.one_lt hr₂.one_lt, ov_B_psi hr₁ hr₂ hrne, ?_⟩
  intro himp
  have hholds_s : Formula.Holds s.p (Matrix (Fin d₁) (Fin d₁) F) s.φ :=
    ov_holds_matrix hs hsplit hq (by omega)
  have hholds_psi := himp (Matrix (Fin d₁) (Fin d₁) F) hholds_s
  have heval := hholds_psi 0
  rw [ov_eval_psi hr₁.one_lt hr₂.one_lt] at heval
  obtain ⟨A₁, hA₁⟩ := ov_exists_matrix_ord hd₁ hr₁ hr₁dvd hord₁ hr₁F (le_refl d₁)
  obtain ⟨A₂, hA₂⟩ := ov_exists_matrix_ord hd₂ hr₂ hr₂dvd hord₂ hr₂F
    (le_of_lt hd₁gt)
  obtain ⟨c, hc⟩ := heval ⟨⟨A₁, hA₁⟩, ⟨A₂, hA₂⟩⟩
  haveI := hchar
  exact ov_no_matrix_ord hd₁ hd₂ hd₁gt hr₁ hr₂ hord₁ hord₂ hr₁F hr₂F rfl c hc

/-- B 无最小元。 -/
theorem ov_no_least_element :
    ¬ ∃ s : OvSentence, ov_B s ∧ ∀ t : OvSentence, ov_B t → ov_implies s t := by
  rintro ⟨s, hs, hleast⟩
  obtain ⟨t, ht, hnot⟩ := ov_no_least s hs
  exact hnot (hleast t ht)

/-- φ ∧ ψ 严格强于 φ。 -/
theorem ov_strictly_stronger (s : OvSentence) (hs : ov_B s) :
    ∃ t : OvSentence, ov_B t ∧ ov_B (ov_and s t) ∧
      ov_implies (ov_and s t) s ∧ ¬ ov_implies s (ov_and s t) := by
  obtain ⟨t, ht, hnot⟩ := ov_no_least s hs
  refine ⟨t, ht, ov_B_and hs ht, fun S _ h => (ov_holds_and.mp h).1, ?_⟩
  intro himp
  apply hnot
  intro S _ hS
  exact (ov_holds_and.mp (himp S hS)).2

/-- 有限合取句子：B 中有限族的合取仍在 B 中且等价于全族。 -/
theorem ov_exists_finite_and (l : List OvSentence)
    (hl : ∀ t ∈ l, ov_B t) :
    ∃ c : OvSentence, ov_B c ∧
      ∀ (S : Type) [Ring S], Formula.Holds c.p S c.φ ↔
        ∀ t ∈ l, Formula.Holds t.p S t.φ := by
  induction l with
  | nil =>
    refine ⟨⟨0, fun j => j.elim0, .not .falsum⟩, ⟨trivial, fun S _ x => ?_⟩,
      fun S _ => ?_⟩
    · simp [Formula.eval]
    · simp [Formula.Holds, Formula.eval]
  | cons t l ih =>
    obtain ⟨c, hc, hcequiv⟩ := ih (fun u hu => hl u (List.mem_cons_of_mem t hu))
    refine ⟨ov_and t c, ov_B_and (hl t (by simp)) hc, fun S _ => ?_⟩
    rw [ov_holds_and, hcequiv S]
    constructor
    · rintro ⟨ht, hl'⟩ u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact ht
      · exact hl' u hu
    · intro hall
      exact ⟨hall t (by simp), fun u hu => hall u (List.mem_cons_of_mem t hu)⟩

/-- 无有限公理化：一元交换环理论不能由有限个一元后承公理化。 -/
theorem ov_no_finite_axiomatization (l : List OvSentence)
    (hl : ∀ t ∈ l, ov_B t) :
    ∃ t : OvSentence, ov_B t ∧
      ∃ (S : Type) (_ : Ring S),
        (∀ u ∈ l, Formula.Holds u.p S u.φ) ∧ ¬ Formula.Holds t.p S t.φ := by
  obtain ⟨c, hc, hcequiv⟩ := ov_exists_finite_and l hl
  obtain ⟨t, ht, hnot⟩ := ov_no_least c hc
  refine ⟨t, ht, ?_⟩
  by_contra hcon
  push Not at hcon
  apply hnot
  intro S _ hS
  by_contra htS
  exact htS (hcon S inferInstance ((hcequiv S).mp hS))

end OneVariableCommutativity
