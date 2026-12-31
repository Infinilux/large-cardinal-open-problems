/-
整题完整形式化：problems/continuish-function-characterization
原文 paper/ExistentialTestsContinuity.md 全部结论：
- 定理 1：f:ℝ→ℝ 连续 ⟺ ∀*∃*-continuish ⟺ ∀∃-continuish（各一变量）
  ⟺ 单存在变量 continuish；
- 推论 1：处处区间满射的函数（如 Conway base-13 函数，原文只用其
  处处区间满射性，该性质在原文中为已知事实、未证）不是 ∀∃-continuish，
  且处处不连续；
- 推论 2：∀∃-continuish 函数是 Darboux 函数的真子类；
- 定理 2：每个 f:ℝ→ℝ 都是 ∀*-continuish；
- 定理 3：度量空间有非常值连续道路（此处以 q:ℝ→X 连续、q 0≠q 1
  的等价形式给出，重参数化即原文 [0,1] 道路）时，∃-continuish
  （从而 ∀∃-continuish）自映射必连续。

编码：原文的一阶语言在此完整编码——有限个连续辅助映射（任意元数）、
项、量词自由矩阵（等式/不等式/布尔组合）、量词前缀类。仓库原有
ExistentialTestsContinuity.lean 只编码了句子 (1) 的形状且只证定理 1 的
(1)(3)(4)；本文件取代之。证明完全按原文路线：句子 (1) 反驳不连续函数；
定理 2 记录有限多次 F 求值的参数并连续延拓（帐篷函数逐点插值，
原文线性插值的等价实现）；推论 2 的 Darboux 反例用 ℚ-陪集满射
（每纤维为陪集、稠密，故每区间满射），原文用 Conway 函数，
此处构造满足同一性质的函数并证明该性质足够。
-/

import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.Order.IntermediateValue

open Filter Topology

namespace Cf

/-! ## 一阶语言：项与量词自由公式 -/

/-- 项：变量、辅助映射应用、被测映射 F 应用。`ι` 为辅助映射指标集，
`ar i` 为其元数，`n` 为变量个数。 -/
inductive CfTm (ι : Type) (ar : ι → ℕ) (X : Type) (n : ℕ)
  | var : Fin n → CfTm ι ar X n
  | app : (i : ι) → (Fin (ar i) → CfTm ι ar X n) → CfTm ι ar X n
  | fapp : CfTm ι ar X n → CfTm ι ar X n

/-- 量词自由公式：等式、不等式与布尔组合。 -/
inductive CfQF (ι : Type) (ar : ι → ℕ) (X : Type) (n : ℕ)
  | eq : CfTm ι ar X n → CfTm ι ar X n → CfQF ι ar X n
  | ne : CfTm ι ar X n → CfTm ι ar X n → CfQF ι ar X n
  | and : CfQF ι ar X n → CfQF ι ar X n → CfQF ι ar X n
  | or : CfQF ι ar X n → CfQF ι ar X n → CfQF ι ar X n
  | imp : CfQF ι ar X n → CfQF ι ar X n → CfQF ι ar X n
  | not : CfQF ι ar X n → CfQF ι ar X n
  | top : CfQF ι ar X n
  | bot : CfQF ι ar X n

/-- 一组连续辅助映射。 -/
structure CfAux (X : Type) [TopologicalSpace X] where
  ι : Type
  ar : ι → ℕ
  h : ∀ i, (Fin (ar i) → X) → X
  cont : ∀ i, Continuous (h i)

/-- 项求值：`h` 辅助映射，`F` 被测映射，`e` 变量赋值。 -/
def cf_eval {ι X : Type} {ar : ι → ℕ} {n : ℕ}
    (h : ∀ i, (Fin (ar i) → X) → X) (F : X → X) (e : Fin n → X) :
    CfTm ι ar X n → X
  | .var i => e i
  | .app i args => h i (fun j => cf_eval h F e (args j))
  | .fapp t => F (cf_eval h F e t)

@[simp] theorem cf_eval_var {ι X : Type} {ar : ι → ℕ} {n : ℕ}
    (h : ∀ i, (Fin (ar i) → X) → X) (F : X → X) (e : Fin n → X) (i : Fin n) :
    cf_eval h F e (CfTm.var i) = e i := rfl

@[simp] theorem cf_eval_app {ι X : Type} {ar : ι → ℕ} {n : ℕ}
    (h : ∀ i, (Fin (ar i) → X) → X) (F : X → X) (e : Fin n → X)
    (i : ι) (args : Fin (ar i) → CfTm ι ar X n) :
    cf_eval h F e (CfTm.app i args) = h i (fun j => cf_eval h F e (args j)) :=
  rfl

@[simp] theorem cf_eval_fapp {ι X : Type} {ar : ι → ℕ} {n : ℕ}
    (h : ∀ i, (Fin (ar i) → X) → X) (F : X → X) (e : Fin n → X)
    (t : CfTm ι ar X n) :
    cf_eval h F e (CfTm.fapp t) = F (cf_eval h F e t) := rfl

/-- 量词自由公式的真值。 -/
def cf_holds {ι X : Type} {ar : ι → ℕ} {n : ℕ}
    (h : ∀ i, (Fin (ar i) → X) → X) (F : X → X) (e : Fin n → X) :
    CfQF ι ar X n → Prop
  | .eq s t => cf_eval h F e s = cf_eval h F e t
  | .ne s t => cf_eval h F e s ≠ cf_eval h F e t
  | .and φ ψ => cf_holds h F e φ ∧ cf_holds h F e ψ
  | .or φ ψ => cf_holds h F e φ ∨ cf_holds h F e ψ
  | .imp φ ψ => cf_holds h F e φ → cf_holds h F e ψ
  | .not φ => ¬ cf_holds h F e φ
  | .top => True
  | .bot => False

/-- 变量重命名（加哑变量时用）。 -/
def cf_mapVar {ι X : Type} {ar : ι → ℕ} {n m : ℕ} (σ : Fin n → Fin m) :
    CfTm ι ar X n → CfTm ι ar X m
  | .var i => CfTm.var (σ i)
  | .app i args => CfTm.app i (fun j => cf_mapVar σ (args j))
  | .fapp t => CfTm.fapp (cf_mapVar σ t)

def cf_mapVarQF {ι X : Type} {ar : ι → ℕ} {n m : ℕ} (σ : Fin n → Fin m) :
    CfQF ι ar X n → CfQF ι ar X m
  | .eq s t => .eq (cf_mapVar σ s) (cf_mapVar σ t)
  | .ne s t => .ne (cf_mapVar σ s) (cf_mapVar σ t)
  | .and φ ψ => .and (cf_mapVarQF σ φ) (cf_mapVarQF σ ψ)
  | .or φ ψ => .or (cf_mapVarQF σ φ) (cf_mapVarQF σ ψ)
  | .imp φ ψ => .imp (cf_mapVarQF σ φ) (cf_mapVarQF σ ψ)
  | .not φ => .not (cf_mapVarQF σ φ)
  | .top => .top
  | .bot => .bot

theorem cf_eval_mapVar {ι X : Type} {ar : ι → ℕ} {n m : ℕ}
    (h : ∀ i, (Fin (ar i) → X) → X) (F : X → X) (e : Fin m → X)
    (σ : Fin n → Fin m) (t : CfTm ι ar X n) :
    cf_eval h F e (cf_mapVar σ t) = cf_eval h F (e ∘ σ) t := by
  induction t with
  | var i => rfl
  | app i args ih =>
      show h i (fun j => cf_eval h F e (cf_mapVar σ (args j))) = _
      simp only [cf_eval_app]
      congr 1
      funext j
      exact ih j
  | fapp t ih =>
      show F (cf_eval h F e (cf_mapVar σ t)) = _
      rw [ih]
      rfl

theorem cf_holds_mapVar {ι X : Type} {ar : ι → ℕ} {n m : ℕ}
    (h : ∀ i, (Fin (ar i) → X) → X) (F : X → X) (e : Fin m → X)
    (σ : Fin n → Fin m) (φ : CfQF ι ar X n) :
    cf_holds h F e (cf_mapVarQF σ φ) ↔ cf_holds h F (e ∘ σ) φ := by
  induction φ with
  | eq s t => simp [cf_holds, cf_mapVarQF, cf_eval_mapVar]
  | ne s t => simp [cf_holds, cf_mapVarQF, cf_eval_mapVar]
  | and φ ψ ihφ ihψ => simp [cf_holds, cf_mapVarQF, ihφ, ihψ]
  | or φ ψ ihφ ihψ => simp [cf_holds, cf_mapVarQF, ihφ, ihψ]
  | imp φ ψ ihφ ihψ => simp [cf_holds, cf_mapVarQF, ihφ, ihψ]
  | not φ ih => simp [cf_holds, cf_mapVarQF, ih]
  | top => simp [cf_holds, cf_mapVarQF]
  | bot => simp [cf_holds, cf_mapVarQF]

/-! ## continuish 的定义（各量词前缀类） -/

/-- 单存在变量 continuish（定理 1 的 (4)）。 -/
def cf_exist_continuish {X : Type} [TopologicalSpace X] (f : X → X) : Prop :=
  ∀ (A : CfAux X) (θ : CfQF A.ι A.ar X 1),
    (∀ g : X → X, Continuous g → ∃ x, cf_holds A.h g (fun _ => x) θ) →
    ∃ x, cf_holds A.h f (fun _ => x) θ

/-- ∀∃-continuish，各一变量（定理 1 的 (3)）。 -/
def cf_forallExists_continuish {X : Type} [TopologicalSpace X]
    (f : X → X) : Prop :=
  ∀ (A : CfAux X) (θ : CfQF A.ι A.ar X 2),
    (∀ g : X → X, Continuous g →
      ∀ y, ∃ x, cf_holds A.h g ![y, x] θ) →
    ∀ y, ∃ x, cf_holds A.h f ![y, x] θ

/-- ∀*∃*-continuish（定理 1 的 (2)）。 -/
def cf_forallStarExistsStar_continuish {X : Type} [TopologicalSpace X]
    (f : X → X) : Prop :=
  ∀ (A : CfAux X) (m k : ℕ) (θ : CfQF A.ι A.ar X (m + k)),
    (∀ g : X → X, Continuous g →
      ∀ e : Fin m → X, ∃ e' : Fin k → X,
        cf_holds A.h g (Fin.append e e') θ) →
    ∀ e : Fin m → X, ∃ e' : Fin k → X,
      cf_holds A.h f (Fin.append e e') θ

/-- ∀*-continuish（定理 2）。 -/
def cf_forallStar_continuish {X : Type} [TopologicalSpace X]
    (f : X → X) : Prop :=
  ∀ (A : CfAux X) (k : ℕ) (θ : CfQF A.ι A.ar X k),
    (∀ g : X → X, Continuous g → ∀ e : Fin k → X, cf_holds A.h g e θ) →
    ∀ e : Fin k → X, cf_holds A.h f e θ

/-- 连续函数对任何测试类都 continuish（定义直接给出）。 -/
theorem cf_continuous_exist {X : Type} [TopologicalSpace X] {f : X → X}
    (hf : Continuous f) : cf_exist_continuish f :=
  fun A θ hθ => hθ f hf

theorem cf_continuous_forallExists {X : Type} [TopologicalSpace X] {f : X → X}
    (hf : Continuous f) : cf_forallExists_continuish f :=
  fun A θ hθ => hθ f hf

theorem cf_continuous_forallStarExistsStar {X : Type} [TopologicalSpace X]
    {f : X → X} (hf : Continuous f) :
    cf_forallStarExistsStar_continuish f :=
  fun A m k θ hθ => hθ f hf

/-- ∀*∃*-continuish 蕴含单存在 continuish（取 m=0、k=1）。 -/
theorem cf_exist_of_forallStarExistsStar {X : Type} [TopologicalSpace X]
    {f : X → X} (hf : cf_forallStarExistsStar_continuish f) :
    cf_exist_continuish f := by
  intro A θ hθ
  obtain ⟨e', he'⟩ := hf A 0 1 θ (fun g hg e => by
    obtain ⟨x, hx⟩ := hθ g hg
    refine ⟨fun _ => x, ?_⟩
    have : Fin.append e ((fun _ => x) : Fin 1 → X) = fun _ => x := by
      funext i
      fin_cases i
      rfl
    rwa [this]) Fin.elim0
  refine ⟨e' 0, ?_⟩
  have : Fin.append (Fin.elim0 : Fin 0 → X) e' = fun _ => e' 0 := by
    funext i
    fin_cases i
    rfl
  rwa [this] at he'

/-- ∀∃-continuish 蕴含单存在 continuish（加哑全称变量）。 -/
theorem cf_exist_of_forallExists {X : Type} [TopologicalSpace X]
    {f : X → X} (hf : cf_forallExists_continuish f) :
    cf_exist_continuish f := by
  intro A θ hθ
  obtain ⟨x₀, -⟩ := hθ id continuous_id
  obtain ⟨x, hx⟩ := hf A (cf_mapVarQF Fin.succ θ) (fun g hg y => by
    obtain ⟨x, hx⟩ := hθ g hg
    refine ⟨x, ?_⟩
    rw [cf_holds_mapVar]
    have : ![y, x] ∘ Fin.succ = fun _ => x := by
      funext i
      fin_cases i
      simp
    rwa [this]) x₀
  refine ⟨x, ?_⟩
  rw [cf_holds_mapVar] at hx
  have : ![x₀, x] ∘ Fin.succ = fun _ => x := by
    funext i
    fin_cases i
    simp
  rwa [this] at hx

/-! ## 句子 (1) 的辅助映射组与反驳引理 -/

/-- 句子 (1) 的辅助映射元数：三个一元 D、C、Z 与一个二元 B。 -/
@[reducible]
def cf_ar4 : Fin 3 ⊕ Unit → ℕ
  | .inl _ => 1
  | .inr _ => 2

/-- 由 D、C、Z、B 组装辅助映射组。 -/
def cf_aux4 {X : Type} [TopologicalSpace X] (D C Z : X → X) (B : X → X → X)
    (hD : Continuous D) (hC : Continuous C) (hZ : Continuous Z)
    (hB : Continuous (fun p : X × X => B p.1 p.2)) : CfAux X where
  ι := Fin 3 ⊕ Unit
  ar := cf_ar4
  h := fun i v => match i with
    | .inl j => ![D, C, Z] j (v 0)
    | .inr _ => B (v 0) (v 1)
  cont := by
    intro i
    rcases i with j | _
    · fin_cases j
      · exact hD.comp (continuous_apply 0)
      · exact hC.comp (continuous_apply 0)
      · exact hZ.comp (continuous_apply 0)
    · show Continuous (fun v : Fin 2 → X => B (v 0) (v 1))
      have hv : Continuous (fun v : Fin 2 → X => (v 0, v 1)) := by continuity
      exact hB.comp hv

/-- 原文句子 (1)：∃x, D x = Z x ∧ x ≠ C x ∧ B (F x) (F (C x)) = Z x。 -/
def cf_sentence1 (X : Type) : CfQF (Fin 3 ⊕ Unit) cf_ar4 X 1 :=
  .and (.eq (.app (.inl 0) (fun _ => .var 0))
            (.app (.inl 2) (fun _ => .var 0)))
    (.and (.ne (.var 0) (.app (.inl 1) (fun _ => .var 0)))
      (.eq (.app (.inr ()) ![.fapp (.var 0),
              .fapp (.app (.inl 1) (fun _ => .var 0))])
           (.app (.inl 2) (fun _ => .var 0))))

theorem cf_holds_sentence1 {X : Type} [TopologicalSpace X]
    (D C Z : X → X) (B : X → X → X)
    (hD : Continuous D) (hC : Continuous C) (hZ : Continuous Z)
    (hB : Continuous (fun p : X × X => B p.1 p.2))
    (F : X → X) (x : X) :
    cf_holds (cf_aux4 D C Z B hD hC hZ hB).h F (fun _ => x)
        (cf_sentence1 X) ↔
      D x = Z x ∧ x ≠ C x ∧ B (F x) (F (C x)) = Z x := by
  simp [cf_sentence1, cf_holds, cf_aux4, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons]

/-- 不连续点的序列见证（原文定理 1、3 共用）。 -/
theorem cf_exists_seq_of_not_continuous {X : Type} [MetricSpace X]
    {f : X → X} (hf : ¬ Continuous f) :
    ∃ (a : X) (ε : ℝ) (u : ℕ → X), 0 < ε ∧
      Tendsto u atTop (𝓝 a) ∧ (∀ n, u n ≠ a) ∧
      ∀ n, ε ≤ dist (f (u n)) (f a) := by
  obtain ⟨a, ha⟩ : ∃ a, ¬ ContinuousAt f a := by
    by_contra h
    push_neg at h
    exact hf (continuous_iff_continuousAt.mpr h)
  rw [Metric.continuousAt_iff] at ha
  push_neg at ha
  obtain ⟨ε, hε, hε'⟩ := ha
  have key : ∀ n : ℕ, ∃ x : X,
      dist x a < 1 / (n + 1 : ℝ) ∧ ε ≤ dist (f x) (f a) := by
    intro n
    obtain ⟨x, hx1, hx2⟩ := hε' (1 / (n + 1 : ℝ)) (by positivity)
    exact ⟨x, hx1, hx2⟩
  choose u hu_dist hu_far using key
  refine ⟨a, ε, u, hε, ?_, fun n hn => by
    have h := hu_far n
    rw [hn] at h
    simp at h
    linarith, hu_far⟩
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  refine ⟨N, fun n hn => ?_⟩
  have h2 : (1 : ℝ) / (n + 1 : ℝ) ≤ 1 / (N + 1 : ℝ) := by
    apply one_div_le_one_div_of_le (by positivity)
    have h3 : (N : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have := hu_dist n
  linarith

/-- 反驳引理：满足原文条件的 D、C、Z、B 使不连续的 f 不是
单存在 continuish。`A = {a} ∪ range u`，D x = Z x ⟺ x ∈ A，
C x = a，B s t = Z x ⟺ dist s t ≤ ε/2。 -/
theorem cf_not_exist_of_test {X : Type} [MetricSpace X] {f : X → X}
    {a : X} {ε : ℝ} {u : ℕ → X} (hε : 0 < ε)
    (hu : Tendsto u atTop (𝓝 a)) (hu_ne : ∀ n, u n ≠ a)
    (hu_far : ∀ n, ε ≤ dist (f (u n)) (f a))
    (D C Z : X → X) (B : X → X → X)
    (hD : Continuous D) (hC : Continuous C) (hZ : Continuous Z)
    (hB : Continuous (fun p : X × X => B p.1 p.2))
    (hDZ : ∀ x, D x = Z x ↔ x ∈ insert a (Set.range u))
    (hC' : ∀ x, C x = a)
    (hBZ : ∀ x s t, B s t = Z x ↔ dist s t ≤ ε / 2) :
    ¬ cf_exist_continuish f := by
  intro hcont
  -- 每个连续 g 都通过测试：充分靠后的 u n 是见证。
  have hpass : ∀ g : X → X, Continuous g →
      ∃ x, cf_holds (cf_aux4 D C Z B hD hC hZ hB).h g (fun _ => x)
        (cf_sentence1 X) := by
    intro g hg
    have hlim : Tendsto (fun n => dist (g (u n)) (g a)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n => g (u n)) atTop (𝓝 (g a)) :=
        (hg.tendsto a).comp hu
      have h2 := h1.dist (tendsto_const_nhds (x := g a))
      simpa using h2
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim) (ε / 2) (by linarith)
    refine ⟨u N, (cf_holds_sentence1 D C Z B hD hC hZ hB g (u N)).mpr
      ⟨(hDZ _).mpr (Or.inr ⟨N, rfl⟩), by rw [hC']; exact hu_ne N, ?_⟩⟩
    rw [hC', hBZ]
    have h := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at h
    exact h.le
  obtain ⟨x, hx⟩ := hcont _ _ hpass
  rw [cf_holds_sentence1] at hx
  obtain ⟨hxD, hxne, hxB⟩ := hx
  rw [hC'] at hxne hxB
  have hxA := (hDZ x).mp hxD
  obtain ⟨n, rfl⟩ : ∃ n, x = u n := by
    rcases hxA with rfl | ⟨n, hn⟩
    · exact absurd rfl hxne
    · exact ⟨n, hn.symm⟩
  have hle := (hBZ (u n) (f (u n)) (f a)).mp hxB
  have := hu_far n
  linarith

/-! ## 定理 1：实线上的精确刻画 -/

/-- 不连续的 f:ℝ→ℝ 不是单存在 continuish（原文句子 (1)，
d(x)=dist(x,A)，c(x)=a，z(x)=0，H(u,v)=max(|u−v|−ε/2,0)）。 -/
theorem cf_not_exist_real {f : ℝ → ℝ} (hf : ¬ Continuous f) :
    ¬ cf_exist_continuish f := by
  obtain ⟨a, ε, u, hε, hu, hu_ne, hu_far⟩ :=
    cf_exists_seq_of_not_continuous hf
  set A : Set ℝ := insert a (Set.range u) with hA
  have hA_closed : IsClosed A := hu.isCompact_insert_range.isClosed
  have hA_nonempty : A.Nonempty := ⟨a, Or.inl rfl⟩
  refine cf_not_exist_of_test hε hu hu_ne hu_far
    (fun x => Metric.infDist x A) (fun _ => a) (fun _ => 0)
    (fun s t => max (dist s t - ε / 2) 0)
    (Metric.continuous_infDist_pt A) continuous_const continuous_const
    (by continuity) ?_ (fun _ => rfl) ?_
  · intro x
    exact (hA_closed.mem_iff_infDist_zero hA_nonempty).symm
  · intro x s t
    constructor
    · intro h
      have h2 := le_max_left (dist s t - ε / 2) 0
      rw [h] at h2
      linarith
    · intro h
      exact max_eq_right (by linarith)

/-- 定理 1：连续 ⟺ ∀*∃*-continuish ⟺ ∀∃-continuish ⟺ 单存在 continuish。 -/
theorem cf_theorem1 (f : ℝ → ℝ) :
    (Continuous f ↔ cf_forallStarExistsStar_continuish f) ∧
    (Continuous f ↔ cf_forallExists_continuish f) ∧
    (Continuous f ↔ cf_exist_continuish f) := by
  have key : cf_exist_continuish f → Continuous f := by
    intro h
    by_contra hf
    exact cf_not_exist_real hf h
  exact ⟨⟨cf_continuous_forallStarExistsStar,
      fun h => key (cf_exist_of_forallStarExistsStar h)⟩,
    ⟨cf_continuous_forallExists,
      fun h => key (cf_exist_of_forallExists h)⟩,
    ⟨cf_continuous_exist, key⟩⟩

/-! ## 定理 3：有非常值道路的度量空间 -/

/-- 定理 3：度量空间 X 有连续道路 q（q 0≠q 1）时，
∃-continuish 自映射必连续，从而 ∀∃-continuish 自映射必连续。 -/
theorem cf_theorem3 {X : Type} [MetricSpace X] (q : ℝ → X)
    (hq : Continuous q) (h01 : q 0 ≠ q 1) (f : X → X) :
    (cf_exist_continuish f → Continuous f) ∧
    (cf_forallExists_continuish f → Continuous f) := by
  -- 取 t₀ 为 q⁻¹{q 0} ∩ [0,1] 的最大值，p(t)=q(t₀+(1−t₀)t)。
  set S : Set ℝ := {t ∈ Set.Icc 0 1 | q t = q 0} with hS
  have hS_compact : IsCompact S := by
    have : S = Set.Icc 0 1 ∩ q ⁻¹' {q 0} := rfl
    rw [this]
    exact isCompact_Icc.inter_right (isClosed_singleton.preimage hq)
  obtain ⟨t₀, ht₀S, ht₀max⟩ :=
    hS_compact.exists_isMaxOn ⟨0, by simp [hS]⟩ continuousOn_id
  obtain ⟨ht₀Icc, ht₀q⟩ := ht₀S
  have ht₀lt : t₀ < 1 := by
    rcases ht₀Icc with ⟨h0, h1⟩
    rcases eq_or_lt_of_le h1 with rfl | h
    · exact absurd ht₀q.symm h01
    · exact h
  set p : ℝ → X := fun s => q (t₀ + (1 - t₀) * s) with hp
  have hp_cont : Continuous p := hq.comp (by continuity)
  have hp0 : p 0 = q 0 := by
    show q (t₀ + (1 - t₀) * 0) = q 0
    rw [mul_zero, add_zero]
    exact ht₀q
  have hp_inj : ∀ s ∈ Set.Icc (0 : ℝ) 1, p s = p 0 → s = 0 := by
    intro s hs hps
    rcases hs with ⟨hs0, hs1⟩
    by_contra hsne
    have hspos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hsne)
    have ht_mem : t₀ + (1 - t₀) * s ∈ S := by
      refine ⟨⟨by
          have hnn : 0 ≤ (1 - t₀) * s :=
            mul_nonneg (by linarith [ht₀Icc.2]) hs0
          linarith [ht₀Icc.1], ?_⟩, ?_⟩
      · have h1 : (1 - t₀) * s ≤ 1 - t₀ := by
          apply mul_le_of_le_one_right (by linarith) hs1
        linarith
      · have : p s = q 0 := by rw [hps, hp0]
        exact this
    have hle : t₀ + (1 - t₀) * s ≤ t₀ := ht₀max ht_mem
    have : t₀ < t₀ + (1 - t₀) * s := by
      have : 0 < (1 - t₀) * s := mul_pos (by linarith) hspos
      linarith
    linarith
  have key : cf_exist_continuish f → Continuous f := by
    intro hcont
    by_contra hf
    obtain ⟨a, ε, u, hε, hu, hu_ne, hu_far⟩ :=
      cf_exists_seq_of_not_continuous hf
    set A : Set X := insert a (Set.range u) with hA
    have hA_closed : IsClosed A := hu.isCompact_insert_range.isClosed
    have hA_nonempty : A.Nonempty := ⟨a, Or.inl rfl⟩
    refine cf_not_exist_of_test hε hu hu_ne hu_far
      (fun x => p (min 1 (Metric.infDist x A))) (fun _ => a)
      (fun _ => p 0)
      (fun s t => p (min 1 (max (dist s t - ε / 2) 0)))
      ?_ continuous_const continuous_const ?_ ?_ (fun _ => rfl) ?_ hcont
    · have h1 : Continuous (fun x : X => min 1 (Metric.infDist x A)) :=
        continuous_const.min (Metric.continuous_infDist_pt A)
      show Continuous (p ∘ fun x : X => min 1 (Metric.infDist x A))
      exact hp_cont.comp h1
    · have h1 : Continuous (fun p' : X × X =>
          min 1 (max (dist p'.1 p'.2 - ε / 2) 0)) :=
        continuous_const.min
          (((continuous_fst.dist continuous_snd).sub
            continuous_const).max continuous_const)
      show Continuous (p ∘ fun p' : X × X =>
        min 1 (max (dist p'.1 p'.2 - ε / 2) 0))
      exact hp_cont.comp h1
    · intro x
      constructor
      · intro h
        have hs : min 1 (Metric.infDist x A) ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨le_min (by norm_num) Metric.infDist_nonneg, min_le_left _ _⟩
        have h0 := hp_inj _ hs h
        have hinf : Metric.infDist x A = 0 := by
          by_contra hne
          have hpos : 0 < Metric.infDist x A :=
            lt_of_le_of_ne Metric.infDist_nonneg (Ne.symm hne)
          have : 0 < min 1 (Metric.infDist x A) :=
            lt_min (by norm_num) hpos
          rw [h0] at this
          exact lt_irrefl 0 this
        exact (hA_closed.mem_iff_infDist_zero hA_nonempty).mpr hinf
      · intro hx
        rw [Metric.infDist_zero_of_mem hx,
          min_eq_right (by norm_num : (0 : ℝ) ≤ 1)]
    · intro x s t
      constructor
      · intro h
        have hs : min 1 (max (dist s t - ε / 2) 0) ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨le_min (by norm_num) (le_max_right _ _), min_le_left _ _⟩
        have h0 := hp_inj _ hs h
        have hmax : max (dist s t - ε / 2) 0 = 0 := by
          by_contra hne
          have hpos : 0 < max (dist s t - ε / 2) 0 :=
            lt_of_le_of_ne (le_max_right _ _) (Ne.symm hne)
          have : 0 < min 1 (max (dist s t - ε / 2) 0) :=
            lt_min (by norm_num) hpos
          rw [h0] at this
          exact lt_irrefl 0 this
        have h2 := le_max_left (dist s t - ε / 2) 0
        rw [hmax] at h2
        linarith
      · intro h
        have : max (dist s t - ε / 2) 0 = 0 := max_eq_right (by linarith)
        rw [this, min_eq_right (by norm_num : (0 : ℝ) ≤ 1)]
  exact ⟨key, fun h => key (cf_exist_of_forallExists h)⟩

/-! ## 定理 2：纯全称测试无区分力 -/

/-- 项求值中向 F 询问的参数的有限集（原文的 S）。 -/
noncomputable def cf_tmArgs {ι : Type} {ar : ι → ℕ} {n : ℕ}
    (h : ∀ i, (Fin (ar i) → ℝ) → ℝ) (F : ℝ → ℝ) (e : Fin n → ℝ) :
    CfTm ι ar ℝ n → Finset ℝ
  | .var _ => ∅
  | .app _ args => Finset.univ.biUnion (fun j => cf_tmArgs h F e (args j))
  | .fapp t => insert (cf_eval h F e t) (cf_tmArgs h F e t)

/-- 公式求值中向 F 询问的参数的有限集。 -/
noncomputable def cf_qfArgs {ι : Type} {ar : ι → ℕ} {n : ℕ}
    (h : ∀ i, (Fin (ar i) → ℝ) → ℝ) (F : ℝ → ℝ) (e : Fin n → ℝ) :
    CfQF ι ar ℝ n → Finset ℝ
  | .eq s t => cf_tmArgs h F e s ∪ cf_tmArgs h F e t
  | .ne s t => cf_tmArgs h F e s ∪ cf_tmArgs h F e t
  | .and φ ψ => cf_qfArgs h F e φ ∪ cf_qfArgs h F e ψ
  | .or φ ψ => cf_qfArgs h F e φ ∪ cf_qfArgs h F e ψ
  | .imp φ ψ => cf_qfArgs h F e φ ∪ cf_qfArgs h F e ψ
  | .not φ => cf_qfArgs h F e φ
  | .top => ∅
  | .bot => ∅

/-- 在询问参数集上一致的两个被测映射给出相同项值。 -/
theorem cf_eval_congr {ι : Type} {ar : ι → ℕ} {n : ℕ}
    (h : ∀ i, (Fin (ar i) → ℝ) → ℝ) (F G : ℝ → ℝ) (e : Fin n → ℝ)
    (t : CfTm ι ar ℝ n)
    (hagree : ∀ x ∈ cf_tmArgs h F e t, G x = F x) :
    cf_eval h G e t = cf_eval h F e t := by
  induction t with
  | var i => rfl
  | app i args ih =>
      simp only [cf_eval_app]
      congr 1
      funext j
      refine ih j (fun x hx => hagree x ?_)
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hx⟩
  | fapp t ih =>
      simp only [cf_eval_fapp]
      have hsub : ∀ x ∈ cf_tmArgs h F e t, G x = F x :=
        fun x hx => hagree x (Finset.mem_insert_of_mem hx)
      rw [ih hsub]
      exact hagree _ (Finset.mem_insert_self _ _)

/-- 在询问参数集上一致的两个被测映射给出相同公式真值。 -/
theorem cf_holds_congr {ι : Type} {ar : ι → ℕ} {n : ℕ}
    (h : ∀ i, (Fin (ar i) → ℝ) → ℝ) (F G : ℝ → ℝ) (e : Fin n → ℝ)
    (φ : CfQF ι ar ℝ n)
    (hagree : ∀ x ∈ cf_qfArgs h F e φ, G x = F x) :
    cf_holds h G e φ ↔ cf_holds h F e φ := by
  induction φ with
  | eq s t =>
      simp only [cf_holds]
      rw [cf_eval_congr h F G e s
            (fun x hx => hagree x (Finset.mem_union_left _ hx)),
        cf_eval_congr h F G e t
          (fun x hx => hagree x (Finset.mem_union_right _ hx))]
  | ne s t =>
      simp only [cf_holds]
      rw [cf_eval_congr h F G e s
            (fun x hx => hagree x (Finset.mem_union_left _ hx)),
        cf_eval_congr h F G e t
          (fun x hx => hagree x (Finset.mem_union_right _ hx))]
  | and φ ψ ihφ ihψ =>
      simp only [cf_holds]
      rw [ihφ (fun x hx => hagree x (Finset.mem_union_left _ hx)),
        ihψ (fun x hx => hagree x (Finset.mem_union_right _ hx))]
  | or φ ψ ihφ ihψ =>
      simp only [cf_holds]
      rw [ihφ (fun x hx => hagree x (Finset.mem_union_left _ hx)),
        ihψ (fun x hx => hagree x (Finset.mem_union_right _ hx))]
  | imp φ ψ ihφ ihψ =>
      simp only [cf_holds]
      rw [ihφ (fun x hx => hagree x (Finset.mem_union_left _ hx)),
        ihψ (fun x hx => hagree x (Finset.mem_union_right _ hx))]
  | not φ ih =>
      simp only [cf_holds]
      rw [ih hagree]
  | top => simp [cf_holds]
  | bot => simp [cf_holds]

/-- 有限集上的任意函数可连续延拓（逐点加帐篷函数；
原文排序线性插值的等价实现）。 -/
theorem cf_exists_continuous_agree (S : Finset ℝ) (f : ℝ → ℝ) :
    ∃ g : ℝ → ℝ, Continuous g ∧ ∀ x ∈ S, g x = f x := by
  induction S using Finset.induction with
  | empty => exact ⟨fun _ => 0, continuous_const, by simp⟩
  | insert a S ha ih =>
      obtain ⟨g, hg, hagree⟩ := ih
      by_cases hS : S = ∅
      · refine ⟨fun _ => f a, continuous_const, ?_⟩
        intro x hx
        simp [hS] at hx
        rw [hx]
      · have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS
        set δ := S.inf' hSne (fun s => |a - s|) with hδ
        have hδpos : 0 < δ := by
          rw [hδ, Finset.lt_inf'_iff]
          intro s hs
          exact abs_pos.mpr (sub_ne_zero.mpr (fun h => ha (h ▸ hs)))
        have ht : Continuous (fun x : ℝ => max (0 : ℝ) (1 - |x - a| / δ)) :=
          continuous_const.max (continuous_const.sub
            (((continuous_id'.sub continuous_const).abs).div_const δ))
        refine ⟨fun x => g x + (f a - g a) * max 0 (1 - |x - a| / δ),
          hg.add (continuous_const.mul ht), ?_⟩
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxS
        · simp [hδpos.ne']
        · have hle : δ ≤ |a - x| := Finset.inf'_le _ hxS
          have h1 : 1 - |x - a| / δ ≤ 0 := by
            have hdiv : (1 : ℝ) ≤ |x - a| / δ :=
              (le_div_iff₀ hδpos).mpr (by
                rw [one_mul, abs_sub_comm]
                exact hle)
            linarith
          show g x + (f a - g a) * max 0 (1 - |x - a| / δ) = f x
          rw [max_eq_left h1]
          simp [hagree x hxS]

/-- 定理 2：每个 f:ℝ→ℝ 都是 ∀*-continuish。 -/
theorem cf_theorem2 (f : ℝ → ℝ) : cf_forallStar_continuish f := by
  intro A k θ hθ e
  obtain ⟨g, hg, hagree⟩ :=
    cf_exists_continuous_agree (cf_qfArgs A.h f e θ) f
  exact (cf_holds_congr A.h f g e θ hagree).mp (hθ g hg e)

/-! ## 推论：Conway 型函数与 Darboux 真子类 -/

/-- Darboux（介值）性质。 -/
def cf_darboux (f : ℝ → ℝ) : Prop :=
  ∀ a b, a ≤ b → ∀ y ∈ Set.Icc (f a) (f b) ∪ Set.Icc (f b) (f a),
    ∃ x ∈ Set.Icc a b, f x = y

theorem cf_darboux_of_continuous {f : ℝ → ℝ} (hf : Continuous f) :
    cf_darboux f := by
  intro a b hab y hy
  rcases hy with hy | hy
  · obtain ⟨x, hx, hfx⟩ :=
      intermediate_value_Icc hab hf.continuousOn hy
    exact ⟨x, hx, hfx⟩
  · obtain ⟨x, hx, hfx⟩ :=
      intermediate_value_Icc' hab hf.continuousOn hy
    exact ⟨x, hx, hfx⟩

/-- 处处区间满射的函数处处不连续（Conway 函数的已知性质所给的结论）。 -/
theorem cf_not_continuous_of_surjOn {f : ℝ → ℝ}
    (hfs : ∀ a b, a < b → Set.SurjOn f (Set.Ioo a b) Set.univ) :
    ¬ Continuous f := by
  intro hf
  rw [Metric.continuous_iff] at hf
  obtain ⟨δ, hδ, hδε⟩ := hf 0 1 one_pos
  obtain ⟨x, hxIoo, hfx⟩ := hfs (-δ) δ (by linarith) (Set.mem_univ (f 0 + 2))
  have hxdist : dist x 0 < δ := by
    rw [Real.dist_eq, sub_zero]
    exact abs_lt.mpr ⟨hxIoo.1, hxIoo.2⟩
  have h := hδε x hxdist
  rw [hfx, Real.dist_eq] at h
  have : |(f 0 + 2) - f 0| = 2 := by
    rw [show f 0 + 2 - f 0 = 2 by ring]
    norm_num
  rw [this] at h
  linarith

/-- 推论 1：处处区间满射的函数（如 Conway base-13 函数）不是
∀∃-continuish。 -/
theorem cf_corollary1 {f : ℝ → ℝ}
    (hfs : ∀ a b, a < b → Set.SurjOn f (Set.Ioo a b) Set.univ) :
    ¬ cf_forallExists_continuish f := by
  intro h
  exact cf_not_continuous_of_surjOn hfs
    ((cf_theorem1 f).2.1.mpr h)

/-- ℚ-陪集等价关系。 -/
def cf_cosetSetoid : Setoid ℝ where
  r x y := ∃ q : ℚ, x = y + q
  iseqv :=
    ⟨fun x => ⟨0, by simp⟩,
     fun ⟨q, hq⟩ => ⟨-q, by rw [hq]; push_cast; ring⟩,
     fun ⟨q, hq⟩ ⟨r, hr⟩ => ⟨q + r, by rw [hq, hr]; push_cast; ring⟩⟩

/-- 存在处处区间满射的函数：ℚ-陪集的每条纤维稠密，
陪集集与 ℝ 等势，取双射复合商映射。 -/
theorem cf_exists_surjOn :
    ∃ f : ℝ → ℝ, ∀ a b, a < b → Set.SurjOn f (Set.Ioo a b) Set.univ := by
  classical
  -- 陪集集与 ℝ 等势。
  have hcard : Cardinal.mk (Quotient cf_cosetSetoid) = Cardinal.mk ℝ := by
    apply le_antisymm
    · exact Cardinal.mk_le_of_surjective Quotient.mk_surjective
    · -- 单射 ℝ → 陪集 × ℚ。
      have hchoice : ∀ x : ℝ, ∃ q : ℚ,
          (Quotient.mk cf_cosetSetoid x).out = x + q := by
        intro x
        have h := Quotient.out_eq (Quotient.mk cf_cosetSetoid x)
        exact Quotient.eq.mp h
      choose cfq hcfq using hchoice
      have hinj : Function.Injective
          (fun x : ℝ => (Quotient.mk cf_cosetSetoid x, cfq x)) := by
        intro x y hxy
        simp only [Prod.mk.injEq] at hxy
        have h1 := hcfq x
        have h2 := hcfq y
        rw [hxy.1] at h1
        rw [← hxy.2] at h2
        have : (x : ℝ) + cfq x = y + cfq x := by rw [← h1, ← h2]
        exact add_right_cancel this
      have hle : Cardinal.mk ℝ ≤
          Cardinal.mk (Quotient cf_cosetSetoid) * Cardinal.aleph0 := by
        have h := Cardinal.mk_le_of_injective hinj
        rwa [Cardinal.mk_prod, Cardinal.mk_eq_aleph0 ℚ, Cardinal.lift_id,
          Cardinal.lift_id] at h
      rw [Cardinal.mk_real] at hle ⊢
      by_contra hlt
      push_neg at hlt
      rcases le_total Cardinal.aleph0
          (Cardinal.mk (Quotient cf_cosetSetoid)) with hle0 | hle0
      · rw [Cardinal.mul_eq_max hle0 le_rfl,
          max_eq_left hle0] at hle
        exact not_lt.mpr hle hlt
      · have hprod : Cardinal.mk (Quotient cf_cosetSetoid) *
            Cardinal.aleph0 ≤ Cardinal.aleph0 * Cardinal.aleph0 :=
          mul_le_mul hle0 le_rfl bot_le bot_le
        rw [Cardinal.aleph0_mul_aleph0] at hprod
        have := lt_of_le_of_lt (le_trans hle hprod)
          Cardinal.aleph0_lt_continuum
        exact lt_irrefl _ this
  obtain ⟨e⟩ := Cardinal.eq.mp hcard
  refine ⟨fun x => e (Quotient.mk cf_cosetSetoid x), ?_⟩
  intro a b hab y _
  set r := (e.symm y).out with hr
  have hrq : Quotient.mk cf_cosetSetoid r = e.symm y := Quotient.out_eq _
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show a - r < b - r by linarith)
  refine ⟨r + q, ⟨by linarith, by linarith⟩, ?_⟩
  have hcoset : Quotient.mk cf_cosetSetoid (r + (q : ℝ)) =
      Quotient.mk cf_cosetSetoid r :=
    Quotient.eq.mpr ⟨q, by ring⟩
  show e (Quotient.mk cf_cosetSetoid (r + (q : ℝ))) = y
  rw [hcoset, hrq, Equiv.apply_symm_apply]

/-- 推论 2：∀∃-continuish 函数是 Darboux 函数的真子类。 -/
theorem cf_corollary2 :
    (∀ f : ℝ → ℝ, cf_forallExists_continuish f → cf_darboux f) ∧
    ∃ f : ℝ → ℝ, cf_darboux f ∧ ¬ cf_forallExists_continuish f := by
  refine ⟨fun f h => cf_darboux_of_continuous
    ((cf_theorem1 f).2.1.mpr h), ?_⟩
  obtain ⟨f, hf⟩ := cf_exists_surjOn
  refine ⟨f, ?_, cf_corollary1 hf⟩
  intro a b hab y _
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact ⟨a, by simp, by
      rcases ‹y ∈ Set.Icc (f a) (f a) ∪ Set.Icc (f a) (f a)› with hy | hy <;>
        simp at hy ⊢ <;> rw [hy]⟩
  · obtain ⟨x, hx, hfx⟩ := hf a b hlt (Set.mem_univ y)
    exact ⟨x, ⟨hx.1.le, hx.2.le⟩, hfx⟩

end Cf
