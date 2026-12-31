import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.Parity
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Ore 条件小奇集：计数步

原文 `SmallOddSetsAndCliqueObstruction.md` 第一段的计数：
`S = R ⊔ L ⊔ C`（省略集、叶、度三点），`|L| = |C| + 2`，`r = |R|` 为正偶数。
假设来源为原文引用的源论文 Lemma 3.1（在普通 Ore 条件下成立）：
每片叶在 `R` 中至多一个邻居，且每 `z ∈ R` 有
`b_z = d_L(z) − d_C(z) ≥ r + 1 − d_R(z) ≥ 2`。
本文件只取计数真正用到的最弱形式 `d_C(z) + 2 ≤ d_L(z)`，证
`|L| ≥ e(L,R) = ∑_{z∈R} d_L(z) ≥ 2r`，从而
`|S| = r + 2|L| − 2 ≥ 5r − 2 ≥ 8`，即 `|S| ≤ 6` 时 `r = 0`。
未做：admissible tree 的存在性（源 Proposition 2.4）、Lemma 3.1 本身、
极值省略集的团结构部分。
-/

open Finset

namespace Ore

variable {V : Type*} [DecidableEq V] {e : V → V → Prop} [DecidableRel e]
  {R L C : Finset V}

/-- `z` 在有限集 `A` 中的邻居数。 -/
def deg (e : V → V → Prop) [DecidableRel e] (A : Finset V) (z : V) : ℕ :=
  (A.filter (e z)).card

/-- 二部边双计数：`∑_{a∈L} d_R(a) = ∑_{z∈R} d_L(z)`，只用 `L`–`R` 间对称性。 -/
theorem sum_deg_comm (hsym : ∀ a ∈ L, ∀ z ∈ R, e a z ↔ e z a) :
    ∑ a ∈ L, deg e R a = ∑ z ∈ R, deg e L z := by
  simp only [deg, card_filter]
  rw [sum_comm]
  exact sum_congr rfl fun z hz => sum_congr rfl fun a ha =>
    by by_cases h : e a z
       · simp [h, (hsym a ha z hz).mp h]
       · rw [if_neg h, if_neg fun h' => h ((hsym a ha z hz).mpr h')]

/-- 计数核心：叶在 `R` 中至多一邻居、`b_z ≥ 2` ⟹ `2r ≤ |L|`。 -/
theorem two_card_le (hsym : ∀ a ∈ L, ∀ z ∈ R, e a z ↔ e z a)
    (hleaf : ∀ a ∈ L, deg e R a ≤ 1)
    (hb : ∀ z ∈ R, deg e C z + 2 ≤ deg e L z) :
    2 * R.card ≤ L.card := by
  have h1 : ∑ z ∈ R, deg e L z ≤ L.card := by
    rw [← sum_deg_comm hsym]
    calc ∑ a ∈ L, deg e R a ≤ ∑ _a ∈ L, 1 := sum_le_sum hleaf
      _ = L.card := by simp
  have h2 : 2 * R.card ≤ ∑ z ∈ R, deg e L z := by
    calc 2 * R.card = ∑ z ∈ R, 2 := by simp [sum_const, mul_comm]
      _ ≤ ∑ z ∈ R, deg e L z :=
          sum_le_sum fun z hz => le_trans (Nat.le_add_left 2 _) (hb z hz)
  exact le_trans h2 h1

/-- 主定理：Lemma 3.1 假设下 `r > 0`（偶）⟹ `|S| = r + |L| + |C| ≥ 8`。
故 `|S| ≤ 6` 时省略集为空，这正是原文对 `|S| = 2, 4, 6` 的结论。 -/
theorem card_ge_eight (hsym : ∀ a ∈ L, ∀ z ∈ R, e a z ↔ e z a)
    (hleaf : ∀ a ∈ L, deg e R a ≤ 1)
    (hb : ∀ z ∈ R, deg e C z + 2 ≤ deg e L z)
    (hLC : L.card = C.card + 2) (hr : Even R.card) (hr0 : 0 < R.card) :
    8 ≤ R.card + L.card + C.card := by
  have h := two_card_le hsym hleaf hb
  obtain ⟨k, hk⟩ := hr
  omega

/-- 逆否形式：`|S| ≤ 6` ⟹ `R` 为空。 -/
theorem eq_empty_of_card_le_six (hsym : ∀ a ∈ L, ∀ z ∈ R, e a z ↔ e z a)
    (hleaf : ∀ a ∈ L, deg e R a ≤ 1)
    (hb : ∀ z ∈ R, deg e C z + 2 ≤ deg e L z)
    (hLC : L.card = C.card + 2) (hr : Even R.card)
    (hS : R.card + L.card + C.card ≤ 6) :
    R = ∅ := by
  by_contra hne
  have hr0 : 0 < R.card := card_pos.mpr (nonempty_iff_ne_empty.mpr hne)
  have := card_ge_eight hsym hleaf hb hLC hr hr0
  omega

end Ore
