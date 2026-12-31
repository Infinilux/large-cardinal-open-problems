/-
小题狂做 adjacent-math/power-monoid-arithmetic 第二情形形式化。

原文 OrdinaryUnionsOfLengths.md：H 为幺半群，P 为含 1 的有限子集在集合
乘法下的约化幂幺半群，L(X) 为普通不可约分解的长度集，U_k 为含 k 的
长度集之并。原文三情形中本文件只做第二情形：H 有非单位元 x 使
x²=1 或 x²=x，则对一切 k≥1 有 U_k = ℕ>0。

路线完全按原文：A={1,x} 满足 A²=A 且不可约（原文引 Proposition 4.6
说二元集是 quark，此处直接按定义证：B、C 含 1 且 BC=A 时 B,C⊆A，
故 B={1} 或 B=A），于是 A 的 n 重乘积给出每个正长度，L(A)=ℕ>0；
长度 0 只属于单位元 {1}，而 k≥1 的长度集不含 0，故 U_k=ℕ>0。

不可约取原文意义：X≠1 且 X=BC（B、C 含 1）蕴含 X=B 或 X=C，
不同于 atom。未做：平凡情形、第三情形（引用 Theorem 4.7(ii) 与
Cossu–Tringali 奇阶循环公式）、极小长度之并。
DecidableEq H 仅为写二元集 {1,x} 所需，参数有现成实例。
-/
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.List.Defs

open scoped Pointwise
open Finset

namespace Pm

variable {H : Type*} [Monoid H] [DecidableEq H]

/-- 原文意义的不可约：非单位元，且任一分解 X=BC（B、C 含 1）
必有 X=B 或 X=C。 -/
def pm_irred (X : Finset H) : Prop :=
  (1 : H) ∈ X ∧ X ≠ 1 ∧
    ∀ B C : Finset H, (1 : H) ∈ B → (1 : H) ∈ C → X = B * C → X = B ∨ X = C

/-- 长度集 L(X)：不可约因子个数之集。 -/
def pm_len (X : Finset H) : Set ℕ :=
  {n | ∃ l : List (Finset H), l.length = n ∧ (∀ Y ∈ l, pm_irred Y) ∧ l.prod = X}

/-- 普通长度之并 U_k：所有含 k 的长度集之并。 -/
def pm_union (k : ℕ) : Set ℕ :=
  ⋃ X : Finset H, ⋃ _ : k ∈ pm_len X, pm_len X

/-- 含 1 的集合之积仍含 1。 -/
theorem pm_one_mem_prod {l : List (Finset H)} (h : ∀ Y ∈ l, (1 : H) ∈ Y) :
    (1 : H) ∈ l.prod := by
  induction l with
  | nil => exact (one_mem_one : (1 : H) ∈ (1 : Finset H))
  | cons a l ih =>
    exact mem_mul.2 ⟨1, h a (by simp), 1,
      ih fun Y hY => h Y (List.mem_cons_of_mem a hY), mul_one 1⟩

/-- 每个因子含于全积：其余因子含 1，故因子被积吸收包含。 -/
theorem pm_subset_prod {l : List (Finset H)} {Y : Finset H} (hY : Y ∈ l)
    (h : ∀ Z ∈ l, (1 : H) ∈ Z) : Y ⊆ l.prod := by
  induction l with
  | nil => simp at hY
  | cons a l ih =>
    rcases List.mem_cons.1 hY with rfl | hY
    · exact subset_mul_left Y (pm_one_mem_prod fun Z hZ =>
        h Z (List.mem_cons_of_mem Y hZ))
    · exact (ih hY fun Z hZ => h Z (List.mem_cons_of_mem a hZ)).trans
        (subset_mul_right l.prod (h a (by simp)))

/-- 长度 0 当且仅当 X 是单位元 {1}。 -/
theorem pm_zero_mem_len_iff {X : Finset H} : 0 ∈ pm_len X ↔ X = 1 := by
  constructor
  · rintro ⟨l, hl, -, hp⟩
    rw [List.length_eq_zero_iff.1 hl] at hp
    exact hp.symm
  · rintro rfl
    exact ⟨[], rfl, by simp, rfl⟩

/-- 含正长度的长度集不含 0：正长度分解的因子不可约，
而单位元的任一因子只能是 {1} 本身。 -/
theorem pm_ne_one_of_mem_len {k : ℕ} (hk : 1 ≤ k) {X : Finset H}
    (h : k ∈ pm_len X) : X ≠ 1 := by
  rintro rfl
  obtain ⟨l, hl, hir, hp⟩ := h
  obtain ⟨Y, l', rfl⟩ : ∃ Y l', l = Y :: l' := by
    cases l with
    | nil => simp at hl; omega
    | cons Y l' => exact ⟨Y, l', rfl⟩
  have hY : Y ∈ Y :: l' := List.mem_cons_self
  have hsub : Y ⊆ 1 := hp ▸ pm_subset_prod hY fun Z hZ => (hir Z hZ).1
  exact (hir Y hY).2.1 (by
    ext a
    simp only [mem_one]
    exact ⟨fun ha => mem_one.1 (hsub ha),
      fun ha => ha ▸ (hir Y hY).1⟩)

/-- 二元集 A={1,x}。 -/
def pm_pair (x : H) : Finset H := {1, x}

/-- x²=1 或 x²=x 时 A²=A。 -/
theorem pm_pair_mul_self {x : H} (h : x * x = 1 ∨ x * x = x) :
    pm_pair x * pm_pair x = pm_pair x := by
  ext a
  simp only [mem_mul, pm_pair, mem_insert, mem_singleton]
  constructor
  · rintro ⟨b, rfl | rfl, c, rfl | rfl, rfl⟩
    · simp
    · simp
    · simp
    · rcases h with h | h <;> simp [h]
  · rintro (rfl | rfl)
    · exact ⟨1, Or.inl rfl, 1, Or.inl rfl, mul_one 1⟩
    · exact ⟨1, Or.inl rfl, a, Or.inr rfl, one_mul a⟩

/-- 二元集不可约（原文 Proposition 4.6 的 quark 事实，此处直证）：
B、C 含 1 且 BC={1,x} 时 B⊆{1,x}，故 B={1} 或 B={1,x}。 -/
theorem pm_irred_pair {x : H} (hx : x ≠ 1) : pm_irred (pm_pair x) := by
  refine ⟨by simp [pm_pair], ?_, fun B C hB hC h => ?_⟩
  · intro e
    exact hx (mem_one.1 (e ▸ by simp [pm_pair]))
  · have hsub : B ⊆ pm_pair x := h ▸ subset_mul_left B hC
    by_cases hxB : x ∈ B
    · left
      exact (Finset.Subset.antisymm hsub
        (by intro a ha; simp only [pm_pair, mem_insert, mem_singleton] at ha
            rcases ha with rfl | rfl <;> assumption)).symm
    · right
      have hB1 : B = 1 := by
        ext a
        simp only [mem_one]
        constructor
        · intro ha
          have := hsub ha
          simp only [pm_pair, mem_insert, mem_singleton] at this
          rcases this with rfl | rfl
          · rfl
          · exact absurd ha hxB
        · rintro rfl; exact hB
      rw [h, hB1, one_mul]

/-- 幂等元的正次幂仍是自身。 -/
theorem pm_pow_succ_eq {a : Finset H} (h : a * a = a) (m : ℕ) :
    a ^ (m + 1) = a := by
  induction m with
  | zero => exact pow_one a
  | succ m ih => rw [pow_succ', ih, h]

/-- L(A)=ℕ>0：A 的 n 重乘积给出每个正长度，0 不在其中。 -/
theorem pm_len_pair {x : H} (hx : x ≠ 1) (h : x * x = 1 ∨ x * x = x) :
    pm_len (pm_pair x) = {n | 1 ≤ n} := by
  ext n
  constructor
  · rintro ⟨l, rfl, hir, hp⟩
    rcases Nat.eq_zero_or_pos l.length with e | e
    · rw [List.length_eq_zero_iff.1 e] at hp
      exact absurd hp.symm (pm_irred_pair hx).2.1
    · exact e
  · intro hn
    have hn' : 1 ≤ n := hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    refine ⟨List.replicate (m + 1) (pm_pair x), by simp, ?_, ?_⟩
    · intro Y hY
      rw [List.mem_replicate.1 hY |>.2]
      exact pm_irred_pair hx
    · rw [List.prod_replicate]
      exact pm_pow_succ_eq (pm_pair_mul_self h) m

/-- 主定理（原文第二情形）：存在非单位元 x 使 x²=1 或 x²=x，
则对一切 k≥1，U_k = ℕ>0。 -/
theorem pm_union_eq_pos {x : H} (hx : x ≠ 1) (h : x * x = 1 ∨ x * x = x)
    {k : ℕ} (hk : 1 ≤ k) : pm_union (H := H) k = {n | 1 ≤ n} := by
  ext n
  simp only [pm_union, Set.mem_iUnion, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨X, hkX, hnX⟩
    by_contra hn
    have : n = 0 := by omega
    subst this
    exact pm_ne_one_of_mem_len hk hkX (pm_zero_mem_len_iff.1 hnX)
  · intro hn
    exact ⟨pm_pair x, by rw [pm_len_pair hx h]; exact hk,
      by rw [pm_len_pair hx h]; exact hn⟩

end Pm
