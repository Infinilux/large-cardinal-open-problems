/-
秩一 Borel 多色形状 §2–§4 形式化的核心定义。
原文：problems/rank-one-borel-polychromatic-shapes/PaperProof.md。
§1 的 de Bruijn 对应已在 DeBruijnCorrespondence.lean（命名空间
RankOnePolychromatic）；本文件起新命名空间 Rb，模块间以此为准。
-/
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Common

namespace Rb

attribute [local instance] Classical.propDecidable

/-- 有向图中的定长步行：`Walk E n a b` 表示从 a 到 b 的 n 步有向步行。 -/
inductive Walk {V : Type*} (E : V → V → Prop) : ℕ → V → V → Prop
  | nil (a : V) : Walk E 0 a a
  | cons {a b c : V} {n : ℕ} (h : E a b) (w : Walk E n b c) : Walk E (n + 1) a c

namespace Walk

theorem append {V : Type*} {E : V → V → Prop} {m n : ℕ} {a b c : V}
    (w₁ : Walk E m a b) (w₂ : Walk E n b c) : Walk E (m + n) a c := by
  induction w₁ with
  | nil => simpa using w₂
  | cons h _ ih =>
    have h2 := Walk.cons h (ih w₂)
    rwa [Nat.add_right_comm] at h2

theorem single {V : Type*} {E : V → V → Prop} {a b : V} (h : E a b) :
    Walk E 1 a b :=
  Walk.cons h (Walk.nil b)

end Walk

/-- 可达性。 -/
def Reach {V : Type*} (E : V → V → Prop) (a b : V) : Prop :=
  ∃ n, Walk E n a b

/-- 强连通等价：互可达。 -/
def SccEq {V : Type*} (E : V → V → Prop) (a b : V) : Prop :=
  Reach E a b ∧ Reach E b a

/-- 顶点在有向圈上：有正长度返回步行。 -/
def Cyclic {V : Type*} (E : V → V → Prop) (v : V) : Prop :=
  ∃ n, 0 < n ∧ Walk E n v v

/-- 顶点 v 处的周期：返回步行长度的最大公约数。
取不超过 |V| 的最大公约数（最短正返回长度 ≤ |V|，见 RbPeriod）；
仅对 Cyclic 顶点使用其 gcd 性质。 -/
noncomputable def periodAt {V : Type*} [Fintype V] (E : V → V → Prop) (v : V) : ℕ :=
  Nat.findGreatest (fun d => ∀ n, Walk E n v v → d ∣ n) (Fintype.card V)

/-- 周期集 P：所有圈上顶点的周期。 -/
noncomputable def periods {V : Type*} [Fintype V] [DecidableEq V] (E : V → V → Prop) : Finset ℕ :=
  (Finset.univ.filter (fun v => Cyclic E v)).image (periodAt E)

/-- 自由 Borel ℤ-作用：S 是可测置换、逆可测、处处无周期点。
另备一个单射可测的实值函数 f（标准 Borel 空间存在，见
`exists_measurableEmbedding_real`），供光滑部分选代表元与 marker 构造用；
这是最弱强度假设，不要求拓扑。 -/
structure Action (X : Type*) [MeasurableSpace X] where
  S : Equiv.Perm X
  measurable_S : Measurable (S : X → X)
  measurable_Sinv : Measurable (S.symm : X → X)
  free : ∀ n : ℤ, n ≠ 0 → ∀ x, (S ^ n) x ≠ x
  f : X → ℝ
  measurable_f : Measurable f
  injective_f : Function.Injective f

namespace Action

variable {X : Type*} [MeasurableSpace X] (A : Action X)

/-- 第 n 次迭代的可测性。 -/
theorem measurable_iter (n : ℤ) : Measurable ((A.S ^ n : Equiv.Perm X) : X → X) := by
  have hpow : ∀ m : ℕ, Measurable ((A.S ^ m : Equiv.Perm X) : X → X) := by
    intro m
    induction m with
    | zero => simpa using measurable_id
    | succ m ih =>
      have : ((A.S ^ (m + 1) : Equiv.Perm X) : X → X) = A.S ∘ (A.S ^ m) := by
        funext x
        simp [pow_succ', Equiv.Perm.coe_mul]
      rw [this]
      exact A.measurable_S.comp ih
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · simpa using hpow m
  · have h1 : ((A.S ^ (-(m : ℤ)) : Equiv.Perm X) : X → X)
        = ((A.S.symm ^ m : Equiv.Perm X) : X → X) := by
      congr 1
      rw [zpow_neg, zpow_natCast, ← inv_pow]
      rfl
    rw [h1]
    clear h1
    induction m with
    | zero => simpa using measurable_id
    | succ m ih =>
      have : ((A.S.symm ^ (m + 1) : Equiv.Perm X) : X → X) = A.S.symm ∘ (A.S.symm ^ m) := by
        funext x
        simp [pow_succ', Equiv.Perm.coe_mul]
      rw [this]
      exact A.measurable_Sinv.comp ih

theorem iter_add (m n : ℤ) (x : X) : (A.S ^ (m + n)) x = (A.S ^ m) ((A.S ^ n) x) := by
  rw [zpow_add]; rfl

theorem iter_one (x : X) : (A.S ^ (1 : ℤ)) x = A.S x := by simp

theorem iter_zero (x : X) : (A.S ^ (0 : ℤ)) x = x := by simp

/-- 不变集。 -/
def Invariant (Y : Set X) : Prop := ∀ x, x ∈ Y ↔ A.S x ∈ Y

theorem invariant_iter {Y : Set X} (hY : A.Invariant Y) (n : ℤ) (x : X) :
    x ∈ Y ↔ (A.S ^ n) x ∈ Y := by
  have hnat : ∀ m : ℕ, ∀ x, x ∈ Y ↔ (A.S ^ (m : ℤ)) x ∈ Y := by
    intro m
    induction m with
    | zero => intro x; simp
    | succ m ih =>
      intro x
      have e : (A.S ^ ((m + 1 : ℕ) : ℤ)) x = (A.S ^ (m : ℤ)) (A.S x) := by
        rw [Nat.cast_add, Nat.cast_one, A.iter_add, A.iter_one]
      rw [e]
      exact (hY x).trans (ih (A.S x))
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · exact hnat m x
  ·
    constructor
    · intro hx
      by_contra hcon
      have : (A.S ^ (m : ℤ)) ((A.S ^ (-(m : ℤ))) x) ∈ Y := by
        rw [← A.iter_add]; simpa using hx
      exact hcon ((hnat m _).mpr this)
    · intro hx
      have h2 := (hnat m ((A.S ^ (-(m : ℤ))) x)).mp hx
      rw [← A.iter_add] at h2
      simpa using h2

end Action

/-- p-循环片：不变可测集 Y 上有 Borel 相位坐标 a，a(Sx)=a(x)+1。 -/
def PCyclic {X : Type*} [MeasurableSpace X] (A : Action X) (p : ℕ) (Y : Set X) : Prop :=
  A.Invariant Y ∧ MeasurableSet Y ∧
    ∃ a : X → ZMod p, (∀ r, MeasurableSet (a ⁻¹' {r})) ∧ ∀ x ∈ Y, a (A.S x) = a x + 1

/-- 到有限有向图的 Borel 同态。 -/
def Hom {X V : Type*} [MeasurableSpace X] (A : Action X) (E : V → V → Prop)
    (h : X → V) : Prop :=
  (∀ v, MeasurableSet (h ⁻¹' {v})) ∧ ∀ x, E (h x) (h (A.S x))

end Rb
