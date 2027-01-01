/-
整题补齐：`adjacent-math/rational-series-relative-degree` 原文
（PolynomialDecisionProcedure.md）判定程序的组装部分。

已有 `FiniteTestsRelativeDegree.lean` 证了有限检验等价、候选唯一性与
Cayley–Hamilton 界 `r < d`。本文件补齐原文其余数学结论：

* `reachable_le_of_invariant`：W 是含 γ 且对 A、B 不变的最小子空间；
* `exists_reachable_eq_span_length_le`（W 稳定化）：有限维时存在
  `n ≤ d = finrank K V`，W 已由长度 `≤ n` 的词的像张成，特别地由
  长度 `≤ d` 的词张成（原文：至多 d 个独立向量后稳定、基向量可取
  长度 `≤ d` 的原始乘积 `A_w γ`）；
* `exists_basis_words_length_le`：W 有一组基，每个基向量都是某个
  长度 `≤ d` 的词的像；
* `finiteTests_iff_basis`：有限检验等价于只在 W 的一组基上检验
  （原文：第二个检验在 W 的基上做）；
* `exists_isRelativeDegree_iff`（判定组装）：相对次数存在 ⟺ 存在
  `r < d` 使 h(r) ≠ 0、h 在 r 之前全零且有限检验通过；
  `not_exists_isRelativeDegree_of_first_eq_zero`：h 的前 d 项全零则
  无相对次数。结合唯一性，这就是原文程序的正确性：候选只能是 h 的
  首个非零项（且在 d 之前），再做有限个基上检验定去留。

未形式化：原文的位复杂度（多项式时间）分析与有理表达式到线性表示的
转换——前者是计算模型层面的计数，后者原文明确作为标准构造引用；
判定本身的有限性与正确性已由上述组装给出。原文在 ℚ 上，这里 K 为
任意域，陈述更强。
-/

import FiniteTestsRelativeDegree
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

namespace RationalSeriesRelativeDegree

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable (A B : Module.End K V) (γ : V) (lam : V →ₗ[K] K)

/-- γ ∈ W（空词）。 -/
theorem gamma_mem_reachable : γ ∈ reachable A B γ :=
  Submodule.subset_span ⟨[], rfl⟩

/-- W 对 A 不变：生成元 `A_w γ` 映到 `A_{aw} γ`。 -/
theorem map_A_reachable_le : (reachable A B γ).map A ≤ reachable A B γ := by
  rw [reachable, Submodule.map_span]
  apply Submodule.span_le.mpr
  rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩
  exact Submodule.subset_span ⟨false :: w, rfl⟩

/-- W 对 B 不变。 -/
theorem map_B_reachable_le : (reachable A B γ).map B ≤ reachable A B γ := by
  rw [reachable, Submodule.map_span]
  apply Submodule.span_le.mpr
  rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩
  exact Submodule.subset_span ⟨true :: w, rfl⟩

/-- W 是含 γ 且对 A、B 不变的最小子空间（原文稳定化论证的抽象版）。 -/
theorem reachable_le_of_invariant {W : Submodule K V} (hγ : γ ∈ W)
    (hA : W.map A ≤ W) (hB : W.map B ≤ W) : reachable A B γ ≤ W := by
  apply Submodule.span_le.mpr
  rintro _ ⟨w, rfl⟩
  induction w with
  | nil => exact hγ
  | cons c w ih =>
    cases c with
    | false => exact hA ⟨applyWord A B w γ, ih, rfl⟩
    | true => exact hB ⟨applyWord A B w γ, ih, rfl⟩

/-- 长度 `≤ n` 的词的像张成的子空间，原文迭代的第 n 步。 -/
def reachableLe (n : ℕ) : Submodule K V :=
  Submodule.span K {v | ∃ w : List Bool, w.length ≤ n ∧ applyWord A B w γ = v}

theorem reachableLe_mono : Monotone (reachableLe A B γ) := by
  intro m n hmn
  apply Submodule.span_mono
  rintro _ ⟨w, hw, rfl⟩
  exact ⟨w, le_trans hw hmn, rfl⟩

theorem reachableLe_le_reachable (n : ℕ) :
    reachableLe A B γ n ≤ reachable A B γ := by
  apply Submodule.span_le.mpr
  rintro _ ⟨w, -, rfl⟩
  exact Submodule.subset_span ⟨w, rfl⟩

/-- 若迭代在第 n 步稳定，则已等于 W：稳定即对 A、B 不变。 -/
theorem reachable_eq_reachableLe_of_stable {n : ℕ}
    (h : reachableLe A B γ (n + 1) = reachableLe A B γ n) :
    reachable A B γ = reachableLe A B γ n := by
  apply le_antisymm _ (reachableLe_le_reachable A B γ n)
  apply reachable_le_of_invariant A B γ
  · exact Submodule.subset_span ⟨[], Nat.zero_le n, rfl⟩
  · rw [reachableLe, Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    have : A (applyWord A B w γ) ∈ reachableLe A B γ (n + 1) :=
      Submodule.subset_span ⟨false :: w, by simp; omega, rfl⟩
    rwa [h] at this
  · rw [reachableLe, Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    have : B (applyWord A B w γ) ∈ reachableLe A B γ (n + 1) :=
      Submodule.subset_span ⟨true :: w, by simp; omega, rfl⟩
    rwa [h] at this

section FiniteDimensional

variable [FiniteDimensional K V]

/-- **W 稳定化**：存在 `n ≤ d` 使 W 由长度 `≤ n` 的词的像张成。
若 d 步内未稳定，维数每步至少涨 1，第 d 步已是全空间。 -/
theorem exists_reachable_eq_reachableLe :
    ∃ n ≤ Module.finrank K V, reachable A B γ = reachableLe A B γ n := by
  by_cases hstab : ∃ n < Module.finrank K V,
      reachableLe A B γ (n + 1) = reachableLe A B γ n
  · obtain ⟨n, hn, h⟩ := hstab
    exact ⟨n, le_of_lt hn, reachable_eq_reachableLe_of_stable A B γ h⟩
  · -- 每步真涨，finrank (reachableLe n) ≥ n。
    have hlt : ∀ n < Module.finrank K V,
        reachableLe A B γ n < reachableLe A B γ (n + 1) := by
      intro n hn
      refine lt_of_le_of_ne (reachableLe_mono A B γ (Nat.le_succ n)) ?_
      intro hEq
      exact hstab ⟨n, hn, hEq.symm⟩
    have hfin : ∀ n ≤ Module.finrank K V,
        n ≤ Module.finrank K (reachableLe A B γ n) := by
      intro n
      induction n with
      | zero => intro _; exact Nat.zero_le _
      | succ n ih =>
        intro hn
        have h1 := ih (by omega)
        have h2 := Submodule.finrank_lt_finrank_of_lt
          (hlt n (by omega))
        omega
    have hd := hfin _ le_rfl
    have htop : reachableLe A B γ (Module.finrank K V) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      exact le_antisymm (Submodule.finrank_le _) hd
    refine ⟨Module.finrank K V, le_rfl, ?_⟩
    rw [htop]
    exact le_antisymm le_top (htop ▸ reachableLe_le_reachable A B γ _)

/-- W 由长度 `≤ d` 的词的像张成。 -/
theorem reachable_eq_span_length_le :
    reachable A B γ = Submodule.span K
      {v | ∃ w : List Bool, w.length ≤ Module.finrank K V ∧
        applyWord A B w γ = v} := by
  obtain ⟨n, hn, h⟩ := exists_reachable_eq_reachableLe A B γ
  apply le_antisymm
  · rw [h]
    exact Submodule.span_mono (fun _ ⟨w, hw, hwv⟩ =>
      ⟨w, le_trans hw hn, hwv⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨w, -, rfl⟩
    exact Submodule.subset_span ⟨w, rfl⟩

/-- W 有一组基（以 `Fin m → V` 线性无关且张成 W 表述），每个基向量
是某个长度 `≤ d` 的词的像（原文：基向量可取长度 `≤ d` 的原始乘积）。 -/
theorem exists_basis_words_length_le :
    ∃ (m : ℕ) (f : Fin m → V), LinearIndependent K f ∧
      Submodule.span K (Set.range f) = reachable A B γ ∧
      ∀ i, ∃ w : List Bool, w.length ≤ Module.finrank K V ∧
        f i = applyWord A B w γ := by
  classical
  obtain ⟨f, hf_mem, hf_span, hf_ind⟩ :=
    Submodule.exists_fun_fin_finrank_span_eq K
      {v | ∃ w : List Bool, w.length ≤ Module.finrank K V ∧
        applyWord A B w γ = v}
  refine ⟨_, f, hf_ind, ?_, fun i => ?_⟩
  · rw [hf_span, ← reachable_eq_span_length_le A B γ]
  · obtain ⟨w, hw, hwv⟩ := hf_mem i
    exact ⟨w, hw, hwv.symm⟩

/-- **基上检验**：有限检验等价于第二个检验只在一组张成 W 的向量上做
（原文：在 W 的基上检验 `λ A^k B`）。 -/
theorem finiteTests_iff_on_span {ι : Type*} {f : ι → V}
    (hf : Submodule.span K (Set.range f) = reachable A B γ) (r : ℕ) :
    FiniteTests A B γ lam r ↔
      ∀ k < r, lam ((A ^ k) γ) = 0 ∧ ∀ i, lam ((A ^ k) (B (f i))) = 0 := by
  constructor
  · intro h k hk
    exact ⟨(h k hk).1, fun i => (h k hk).2 _ (hf ▸ Submodule.subset_span ⟨i, rfl⟩)⟩
  · intro h k hk
    refine ⟨(h k hk).1, ?_⟩
    have hker : Set.range f ⊆ LinearMap.ker (lam.comp ((A ^ k).comp B)) := by
      rintro _ ⟨i, rfl⟩
      exact (h k hk).2 i
    intro v hv
    have hv' : v ∈ Submodule.span K (Set.range f) := hf.symm ▸ hv
    have : v ∈ LinearMap.ker (lam.comp ((A ^ k).comp B)) :=
      Submodule.span_le.mpr hker hv'
    exact this

/-- **判定组装**（正维数）：相对次数存在 ⟺ 存在 `r < d`，h(r) ≠ 0、
h 在 r 之前全零且有限检验通过。候选即 h 的首个非零项，只需查
`k = 0, …, d-1` 与有限个检验。 -/
theorem exists_isRelativeDegree_iff (hd : 0 < Module.finrank K V) :
    (∃ r, IsRelativeDegree A B γ lam r) ↔
      ∃ r < Module.finrank K V, hSeq A B γ lam r ≠ 0 ∧
        (∀ k < r, hSeq A B γ lam k = 0) ∧ FiniteTests A B γ lam r := by
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨r, hr.lt_finrank A B γ lam hd, hr.2, ?_,
      (supportIn_iff_finiteTests A B γ lam r).mp hr.1⟩
    intro k hk
    rw [hSeq_eq_seriesValue]
    exact hr.1 _ (fun u => replicate_append_true_ne hk [] u)
  · rintro ⟨r, -, hr0, -, htests⟩
    exact ⟨r, (supportIn_iff_finiteTests A B γ lam r).mpr htests, hr0⟩

/-- h 的前 d 项全零则无相对次数（原文：先查 h(0),…,h(d-1)）。 -/
theorem not_exists_isRelativeDegree_of_first_eq_zero
    (hd : 0 < Module.finrank K V)
    (hfirst : ∀ k < Module.finrank K V, hSeq A B γ lam k = 0) :
    ¬ ∃ r, IsRelativeDegree A B γ lam r := by
  rintro ⟨r, hr⟩
  exact hr.2 (hSeq_eq_zero_of_first_eq_zero A B γ lam hd hfirst r)

/-- 零维情形：级数恒零，无相对次数。 -/
theorem not_exists_isRelativeDegree_of_finrank_eq_zero
    (hd : Module.finrank K V = 0) :
    ¬ ∃ r, IsRelativeDegree A B γ lam r := by
  rintro ⟨r, hr⟩
  apply hr.2
  have : B γ = 0 := by
    haveI : Subsingleton V := Module.finrank_zero_iff.mp hd
    exact Subsingleton.elim _ _
  simp [hSeq, this]


end FiniteDimensional

end RationalSeriesRelativeDegree
