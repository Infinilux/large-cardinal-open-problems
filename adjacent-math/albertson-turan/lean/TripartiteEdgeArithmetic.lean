import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Arithmetic core of the three-colour Albertson–Turán reduction

Source: `adjacent-math/albertson-turan/paper/ThreeColourCase.md`
("The three-colour case of the Albertson–Turán degree-monotone problem").

## What is formalized

The purely arithmetic steps of the paper's "Reduction to five templates",
where `triEdges a b c = a*b + b*c + c*a` is the edge count of the complete
tripartite graph `K_{a,b,c}` taken as an arithmetic quantity:

* `triEdges_le_three_mul` / `triEdges_eq_three_mul_iff`: for `a + b + c = 3t`,
  `triEdges a b c ≤ 3t²` (the Turán count `T₃(3t)`), with equality iff
  `a = b = c = t` (the balanced equality case used for `n = 3t`).
* `triEdges_lt_of_distinct` / `exists_distinct_triEdges`: for distinct
  `a < b < c` with `a + b + c = 3t`, `triEdges a b c + 1 ≤ 3t²`, and the bound
  is attained at `(t-1, t, t+1)` for `t ≥ 2`.  This is the gap
  `T₃(n) - f(n,4) = 1` for `n = 3t` from the paper.
* `deviation_sum_one` / `deviation_sum_two`: the two integer-triple
  classifications quoted in the paper — sum `1` and square-sum `3` forces a
  permutation of `(-1, 1, 1)`; sum `2` and square-sum `4` forces a
  permutation of `(0, 0, 2)`.
* `template_of_deficit_one_odd` / `template_of_deficit_one_even`: the
  resulting classification of complete tripartite graphs with one edge fewer
  than the Turán count: for `a + b + c = 3t + 1` and
  `triEdges a b c = 3t² + 2t - 1 = T₃(3t+1) - 1`, `(a,b,c)` is a permutation
  of `(t-1, t+1, t+1)`; for `a + b + c = 3t + 2` and
  `triEdges a b c = 3t² + 4t = T₃(3t+2) - 1`, `(a,b,c)` is a permutation of
  `(t, t, t+2)`.  These are exactly the two unbalanced templates
  `K_{t-1,t+1,t+1}` and `K_{t,t,t+2}` in the paper.
* `triEdges_balanced_*`: the Turán values `T₃(3t) = 3t²`,
  `T₃(3t+1) = 3t² + 2t`, `T₃(3t+2) = 3t² + 4t + 1` as edge counts of the
  balanced triples.
* `triEdges_le_balanced_one` / `triEdges_eq_balanced_one_iff` and the
  `two` analogues: the balanced bounds for `n = 3t+1, 3t+2` with equality
  iff the parts are a permutation of `(t, t, t+1)` resp. `(t, t+1, t+1)`.
* `triEdges_distinct_le_zero` / `_one` / `_two`: pairwise distinct parts
  lose at least `1` edge for `n = 3t` and at least `2` for
  `n = 3t+1, 3t+2` (the gaps `T₃(n) - f(n,4)`), and
  `triEdges_distinct_attain_one` / `_two` show the loss `2` is attained at
  `(t-1, t, t+2)` resp. `(t-1, t+1, t+2)` for `t ≥ 2`.

## 整题覆盖范围

本文件只含算术部分。图论部分在同目录其余文件：`AtMp`（度单调路、
`mp` 与 `χ(G) ≤ mp(G)`，自行证明、不引用 Caro–Tuza）、`AtTemplate`
（完全三部图完成、删边模板、边数与度公式）、`AtPath`（模板中的
4 点度单调路、相异色类时 `mp ≤ 3`）、`AtCount`（重复度边计数）、
`AtMain`（五模板分类、定理 1 `g(n,4) = f(n,4)` 与定理 2 五种情形
重复度边数精确最小值）。原文全部结论已形式化。
-/

namespace AlbertsonTuran

/-- Edge count of the complete tripartite graph `K_{a,b,c}`, as an
arithmetic quantity. -/
def triEdges (a b c : ℕ) : ℕ := a * b + b * c + c * a

/-- Key identity: `(a+b+c)² - 3·triEdges a b c` is half the sum of the
squared pairwise differences (stated doubled, over `ℤ`). -/
theorem two_mul_sq_sub (a b c : ℤ) :
    2 * ((a + b + c) ^ 2 - 3 * (a * b + b * c + c * a))
      = (a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2 := by ring

/-- Balanced bound for `n = 3t`: `triEdges a b c ≤ 3t² = T₃(3t)`. -/
theorem triEdges_le_three_mul {a b c t : ℕ} (h : a + b + c = 3 * t) :
    triEdges a b c ≤ 3 * t ^ 2 := by
  have h' : (a : ℤ) + b + c = 3 * t := by exact_mod_cast h
  have key : (3 : ℤ) * (a * b + b * c + c * a) ≤ (a + b + c) ^ 2 := by
    nlinarith [sq_nonneg ((a : ℤ) - b), sq_nonneg ((b : ℤ) - c),
      sq_nonneg ((c : ℤ) - a)]
  rw [h'] at key
  have : (triEdges a b c : ℤ) ≤ 3 * t ^ 2 := by
    unfold triEdges; push_cast; nlinarith
  exact_mod_cast this

/-- Equality case for `n = 3t`: `triEdges a b c = 3t²` iff `a = b = c = t`. -/
theorem triEdges_eq_three_mul_iff {a b c t : ℕ} (h : a + b + c = 3 * t) :
    triEdges a b c = 3 * t ^ 2 ↔ a = t ∧ b = t ∧ c = t := by
  constructor
  · intro he
    have h' : (a : ℤ) + b + c = 3 * t := by exact_mod_cast h
    have he' : (a : ℤ) * b + b * c + c * a = 3 * t ^ 2 := by
      have := congrArg (Nat.cast (R := ℤ)) he
      unfold triEdges at this; push_cast at this; linarith
    have hsum : ((a : ℤ) - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2 = 0 := by
      have := two_mul_sq_sub (a : ℤ) b c
      rw [h', he'] at this; linarith
    have hab : (a : ℤ) = b := by
      have h1 : ((a : ℤ) - b) ^ 2 = 0 := by
        nlinarith [sq_nonneg ((b : ℤ) - c), sq_nonneg ((c : ℤ) - a),
          sq_nonneg ((a : ℤ) - b)]
      have : (a : ℤ) - b = 0 := pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0) |>.mp h1
      linarith
    have hbc : (b : ℤ) = c := by
      have h1 : ((b : ℤ) - c) ^ 2 = 0 := by
        nlinarith [sq_nonneg ((a : ℤ) - b), sq_nonneg ((c : ℤ) - a),
          sq_nonneg ((b : ℤ) - c)]
      have : (b : ℤ) - c = 0 := pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0) |>.mp h1
      linarith
    have hat : (a : ℤ) = t := by linarith
    exact ⟨by exact_mod_cast hat, by exact_mod_cast (by linarith : (b : ℤ) = t),
      by exact_mod_cast (by linarith : (c : ℤ) = t)⟩
  · rintro ⟨rfl, rfl, rfl⟩
    unfold triEdges; ring

/-- Distinct part sizes lose at least one edge when `n = 3t`:
`triEdges a b c + 1 ≤ 3t²` for `a < b < c`, `a + b + c = 3t`. -/
theorem triEdges_lt_of_distinct {a b c t : ℕ} (h : a + b + c = 3 * t)
    (hab : a < b) (hbc : b < c) : triEdges a b c + 1 ≤ 3 * t ^ 2 := by
  have h' : (a : ℤ) + b + c = 3 * t := by exact_mod_cast h
  have hab' : (a : ℤ) + 1 ≤ b := by exact_mod_cast hab
  have hbc' : (b : ℤ) + 1 ≤ c := by exact_mod_cast hbc
  have d1 : (1 : ℤ) ≤ ((b : ℤ) - a) ^ 2 := by
    nlinarith [sq_nonneg ((b : ℤ) - a - 1)]
  have d2 : (1 : ℤ) ≤ ((c : ℤ) - b) ^ 2 := by
    nlinarith [sq_nonneg ((c : ℤ) - b - 1)]
  have d3 : (4 : ℤ) ≤ ((c : ℤ) - a) ^ 2 := by
    nlinarith [sq_nonneg ((c : ℤ) - a - 2)]
  have key := two_mul_sq_sub (a : ℤ) b c
  rw [h'] at key
  have : (triEdges a b c : ℤ) + 1 ≤ 3 * t ^ 2 := by
    unfold triEdges; push_cast; nlinarith
  exact_mod_cast this

/-- The distinct bound is sharp: `(t-1, t, t+1)` attains `3t² - 1`
for `t ≥ 2`.  Together with `triEdges_lt_of_distinct` this is the gap
`T₃(3t) - f(3t,4) = 1`. -/
theorem exists_distinct_triEdges {t : ℕ} (ht : 2 ≤ t) :
    ∃ a b c : ℕ, a < b ∧ b < c ∧ a + b + c = 3 * t ∧
      triEdges a b c + 1 = 3 * t ^ 2 := by
  obtain ⟨u, rfl⟩ : ∃ u, t = u + 2 := ⟨t - 2, by omega⟩
  refine ⟨u + 1, u + 2, u + 3, by omega, by omega, by omega, ?_⟩
  unfold triEdges; ring

/-- Turán values as balanced edge counts. -/
theorem triEdges_balanced_zero (t : ℕ) : triEdges t t t = 3 * t ^ 2 := by
  unfold triEdges; ring

theorem triEdges_balanced_one (t : ℕ) :
    triEdges t t (t + 1) = 3 * t ^ 2 + 2 * t := by
  unfold triEdges; ring

theorem triEdges_balanced_two (t : ℕ) :
    triEdges t (t + 1) (t + 1) = 3 * t ^ 2 + 4 * t + 1 := by
  unfold triEdges; ring

/-- Helper: an integer with square at most `3` lies in `[-1, 1]`. -/
theorem abs_le_one_of_sq_le_three {d : ℤ} (h : d ^ 2 ≤ 3) :
    -1 ≤ d ∧ d ≤ 1 := by
  constructor <;> by_contra hc <;> push Not at hc
  · have : d ≤ -2 := by omega
    nlinarith [sq_nonneg (d + 2)]
  · have : 2 ≤ d := by omega
    nlinarith [sq_nonneg (d - 2)]

/-- Helper: an integer with square at most `4` lies in `[-2, 2]`. -/
theorem abs_le_two_of_sq_le_four {d : ℤ} (h : d ^ 2 ≤ 4) :
    -2 ≤ d ∧ d ≤ 2 := by
  constructor <;> by_contra hc <;> push Not at hc
  · have : d ≤ -3 := by omega
    nlinarith [sq_nonneg (d + 3)]
  · have : 3 ≤ d := by omega
    nlinarith [sq_nonneg (d - 3)]

/-- Paper's classification for `n = 3t + 1`: the only integer triple with
sum `1` and square-sum `3`, up to ordering, is `(-1, 1, 1)`. -/
theorem deviation_sum_one {d₁ d₂ d₃ : ℤ} (h1 : d₁ + d₂ + d₃ = 1)
    (h2 : d₁ ^ 2 + d₂ ^ 2 + d₃ ^ 2 = 3) :
    (d₁, d₂, d₃) = (-1, 1, 1) ∨ (d₁, d₂, d₃) = (1, -1, 1) ∨
      (d₁, d₂, d₃) = (1, 1, -1) := by
  obtain ⟨b1lo, b1hi⟩ := abs_le_one_of_sq_le_three (d := d₁) (by
    nlinarith [sq_nonneg d₂, sq_nonneg d₃])
  obtain ⟨b2lo, b2hi⟩ := abs_le_one_of_sq_le_three (d := d₂) (by
    nlinarith [sq_nonneg d₁, sq_nonneg d₃])
  have hd₃ : d₃ = 1 - d₁ - d₂ := by omega
  subst hd₃
  interval_cases d₁ <;> interval_cases d₂ <;> norm_num at h2 <;> norm_num

/-- Paper's classification for `n = 3t + 2`: the only integer triple with
sum `2` and square-sum `4`, up to ordering, is `(0, 0, 2)`. -/
theorem deviation_sum_two {d₁ d₂ d₃ : ℤ} (h1 : d₁ + d₂ + d₃ = 2)
    (h2 : d₁ ^ 2 + d₂ ^ 2 + d₃ ^ 2 = 4) :
    (d₁, d₂, d₃) = (2, 0, 0) ∨ (d₁, d₂, d₃) = (0, 2, 0) ∨
      (d₁, d₂, d₃) = (0, 0, 2) := by
  obtain ⟨b1lo, b1hi⟩ := abs_le_two_of_sq_le_four (d := d₁) (by
    nlinarith [sq_nonneg d₂, sq_nonneg d₃])
  obtain ⟨b2lo, b2hi⟩ := abs_le_two_of_sq_le_four (d := d₂) (by
    nlinarith [sq_nonneg d₁, sq_nonneg d₃])
  have hd₃ : d₃ = 2 - d₁ - d₂ := by omega
  subst hd₃
  interval_cases d₁ <;> interval_cases d₂ <;> norm_num at h2 <;> norm_num

/-- One-edge-deficit template for `n = 3t + 1`: a complete tripartite graph
with `T₃(3t+1) - 1 = 3t² + 2t - 1` edges has part sizes a permutation of
`(t-1, t+1, t+1)`. -/
theorem template_of_deficit_one_odd {a b c t : ℕ} (ht : 1 ≤ t)
    (hsum : a + b + c = 3 * t + 1)
    (hedges : triEdges a b c + 1 = 3 * t ^ 2 + 2 * t) :
    (a, b, c) = (t - 1, t + 1, t + 1) ∨ (a, b, c) = (t + 1, t - 1, t + 1) ∨
      (a, b, c) = (t + 1, t + 1, t - 1) := by
  have hsum' : (a : ℤ) + b + c = 3 * t + 1 := by exact_mod_cast hsum
  have hedges' : (a : ℤ) * b + b * c + c * a + 1 = 3 * t ^ 2 + 2 * t := by
    have := congrArg (Nat.cast (R := ℤ)) hedges
    unfold triEdges at this; push_cast at this; linarith
  have hdev := deviation_sum_one (d₁ := (a : ℤ) - t) (d₂ := (b : ℤ) - t)
    (d₃ := (c : ℤ) - t) (by linarith) (by nlinarith)
  have ht' : (1 : ℤ) ≤ t := by exact_mod_cast ht
  rcases hdev with h | h | h <;>
    simp only [Prod.mk.injEq] at h <;>
    obtain ⟨h1, h2, h3⟩ := h
  · left; simp only [Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> omega
  · right; left; simp only [Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> omega
  · right; right; simp only [Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> omega

/-- One-edge-deficit template for `n = 3t + 2`: a complete tripartite graph
with `T₃(3t+2) - 1 = 3t² + 4t` edges has part sizes a permutation of
`(t, t, t+2)`. -/
theorem template_of_deficit_one_even {a b c t : ℕ}
    (hsum : a + b + c = 3 * t + 2)
    (hedges : triEdges a b c = 3 * t ^ 2 + 4 * t) :
    (a, b, c) = (t, t, t + 2) ∨ (a, b, c) = (t, t + 2, t) ∨
      (a, b, c) = (t + 2, t, t) := by
  have hsum' : (a : ℤ) + b + c = 3 * t + 2 := by exact_mod_cast hsum
  have hedges' : (a : ℤ) * b + b * c + c * a = 3 * t ^ 2 + 4 * t := by
    have := congrArg (Nat.cast (R := ℤ)) hedges
    unfold triEdges at this; push_cast at this; linarith
  have hdev := deviation_sum_two (d₁ := (a : ℤ) - t) (d₂ := (b : ℤ) - t)
    (d₃ := (c : ℤ) - t) (by linarith) (by nlinarith)
  rcases hdev with h | h | h <;>
    simp only [Prod.mk.injEq] at h <;>
    obtain ⟨h1, h2, h3⟩ := h
  · right; right; simp only [Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> omega
  · right; left; simp only [Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> omega
  · left; simp only [Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> omega

/-- 偏差分类（`n = 3t + 1` 等号情形）：整数三元组和为 `1`、平方和为 `1`
时，必为 `(1, 0, 0)` 的置换。 -/
theorem deviation_balanced_one {d₁ d₂ d₃ : ℤ} (h1 : d₁ + d₂ + d₃ = 1)
    (h2 : d₁ ^ 2 + d₂ ^ 2 + d₃ ^ 2 = 1) :
    (d₁, d₂, d₃) = (1, 0, 0) ∨ (d₁, d₂, d₃) = (0, 1, 0) ∨
      (d₁, d₂, d₃) = (0, 0, 1) := by
  obtain ⟨b1lo, b1hi⟩ := abs_le_one_of_sq_le_three (d := d₁) (by
    nlinarith [sq_nonneg d₂, sq_nonneg d₃])
  obtain ⟨b2lo, b2hi⟩ := abs_le_one_of_sq_le_three (d := d₂) (by
    nlinarith [sq_nonneg d₁, sq_nonneg d₃])
  have hd₃ : d₃ = 1 - d₁ - d₂ := by omega
  subst hd₃
  interval_cases d₁ <;> interval_cases d₂ <;> norm_num at h2 <;> norm_num

/-- 偏差分类（`n = 3t + 2` 等号情形）：整数三元组和为 `2`、平方和为 `2`
时，必为 `(1, 1, 0)` 的置换。 -/
theorem deviation_balanced_two {d₁ d₂ d₃ : ℤ} (h1 : d₁ + d₂ + d₃ = 2)
    (h2 : d₁ ^ 2 + d₂ ^ 2 + d₃ ^ 2 = 2) :
    (d₁, d₂, d₃) = (1, 1, 0) ∨ (d₁, d₂, d₃) = (1, 0, 1) ∨
      (d₁, d₂, d₃) = (0, 1, 1) := by
  obtain ⟨b1lo, b1hi⟩ := abs_le_one_of_sq_le_three (d := d₁) (by
    nlinarith [sq_nonneg d₂, sq_nonneg d₃])
  obtain ⟨b2lo, b2hi⟩ := abs_le_one_of_sq_le_three (d := d₂) (by
    nlinarith [sq_nonneg d₁, sq_nonneg d₃])
  have hd₃ : d₃ = 2 - d₁ - d₂ := by omega
  subst hd₃
  interval_cases d₁ <;> interval_cases d₂ <;> norm_num at h2 <;> norm_num

/-- 平衡界（`n = 3t + 1`）：`triEdges a b c ≤ 3t² + 2t = T₃(3t+1)`。 -/
theorem triEdges_le_balanced_one {a b c t : ℕ} (h : a + b + c = 3 * t + 1) :
    triEdges a b c ≤ 3 * t ^ 2 + 2 * t := by
  have h' : (a : ℤ) + b + c = 3 * t + 1 := by exact_mod_cast h
  have key : (triEdges a b c : ℤ) ≤ 3 * t ^ 2 + 2 * t := by
    unfold triEdges; push_cast
    nlinarith [sq_nonneg ((a : ℤ) - b), sq_nonneg ((b : ℤ) - c),
      sq_nonneg ((c : ℤ) - a)]
  exact_mod_cast key

/-- 等号情形（`n = 3t + 1`）：取到 `3t² + 2t` 当且仅当三部分为
`(t, t, t+1)` 的置换。 -/
theorem triEdges_eq_balanced_one_iff {a b c t : ℕ} (h : a + b + c = 3 * t + 1) :
    triEdges a b c = 3 * t ^ 2 + 2 * t ↔
      (a, b, c) = (t, t, t + 1) ∨ (a, b, c) = (t, t + 1, t) ∨
        (a, b, c) = (t + 1, t, t) := by
  constructor
  · intro he
    have h' : (a : ℤ) + b + c = 3 * t + 1 := by exact_mod_cast h
    have he' : (a : ℤ) * b + b * c + c * a = 3 * t ^ 2 + 2 * t := by
      have := congrArg (Nat.cast (R := ℤ)) he
      unfold triEdges at this; push_cast at this; linarith
    -- 偏差平方和为 1，套用偏差分类
    have hdev := deviation_balanced_one (d₁ := (a : ℤ) - t) (d₂ := (b : ℤ) - t)
      (d₃ := (c : ℤ) - t) (by linarith) (by nlinarith)
    rcases hdev with hdev | hdev | hdev <;>
      simp only [Prod.mk.injEq] at hdev <;>
      obtain ⟨h1, h2, h3⟩ := hdev
    · right; right; simp only [Prod.mk.injEq]
      refine ⟨?_, ?_, ?_⟩ <;> omega
    · right; left; simp only [Prod.mk.injEq]
      refine ⟨?_, ?_, ?_⟩ <;> omega
    · left; simp only [Prod.mk.injEq]
      refine ⟨?_, ?_, ?_⟩ <;> omega
  · rintro (h | h | h) <;>
      simp only [Prod.mk.injEq] at h <;>
      obtain ⟨rfl, rfl, rfl⟩ := h <;>
      unfold triEdges <;> ring

/-- 平衡界（`n = 3t + 2`）：`triEdges a b c ≤ 3t² + 4t + 1 = T₃(3t+2)`。 -/
theorem triEdges_le_balanced_two {a b c t : ℕ} (h : a + b + c = 3 * t + 2) :
    triEdges a b c ≤ 3 * t ^ 2 + 4 * t + 1 := by
  have h' : (a : ℤ) + b + c = 3 * t + 2 := by exact_mod_cast h
  have key : (triEdges a b c : ℤ) ≤ 3 * t ^ 2 + 4 * t + 1 := by
    unfold triEdges; push_cast
    nlinarith [sq_nonneg ((a : ℤ) - b), sq_nonneg ((b : ℤ) - c),
      sq_nonneg ((c : ℤ) - a)]
  exact_mod_cast key

/-- 等号情形（`n = 3t + 2`）：取到 `3t² + 4t + 1` 当且仅当三部分为
`(t, t+1, t+1)` 的置换。 -/
theorem triEdges_eq_balanced_two_iff {a b c t : ℕ} (h : a + b + c = 3 * t + 2) :
    triEdges a b c = 3 * t ^ 2 + 4 * t + 1 ↔
      (a, b, c) = (t, t + 1, t + 1) ∨ (a, b, c) = (t + 1, t, t + 1) ∨
        (a, b, c) = (t + 1, t + 1, t) := by
  constructor
  · intro he
    have h' : (a : ℤ) + b + c = 3 * t + 2 := by exact_mod_cast h
    have he' : (a : ℤ) * b + b * c + c * a = 3 * t ^ 2 + 4 * t + 1 := by
      have := congrArg (Nat.cast (R := ℤ)) he
      unfold triEdges at this; push_cast at this; linarith
    -- 偏差平方和为 2，套用偏差分类
    have hdev := deviation_balanced_two (d₁ := (a : ℤ) - t) (d₂ := (b : ℤ) - t)
      (d₃ := (c : ℤ) - t) (by linarith) (by nlinarith)
    rcases hdev with hdev | hdev | hdev <;>
      simp only [Prod.mk.injEq] at hdev <;>
      obtain ⟨h1, h2, h3⟩ := hdev
    · right; right; simp only [Prod.mk.injEq]
      refine ⟨?_, ?_, ?_⟩ <;> omega
    · right; left; simp only [Prod.mk.injEq]
      refine ⟨?_, ?_, ?_⟩ <;> omega
    · left; simp only [Prod.mk.injEq]
      refine ⟨?_, ?_, ?_⟩ <;> omega
  · rintro (h | h | h) <;>
      simp only [Prod.mk.injEq] at h <;>
      obtain ⟨rfl, rfl, rfl⟩ := h <;>
      unfold triEdges <;> ring

/-- 辅助：和为零的三个非零整数，平方和至少为 `6`
（每个平方至少 `1`，且不能三个都恰为 `1`，否则和为奇数）。 -/
theorem sq_sum_ge_six_of_sum_zero {d₁ d₂ d₃ : ℤ} (hsum : d₁ + d₂ + d₃ = 0)
    (h1 : d₁ ≠ 0) (h2 : d₂ ≠ 0) (h3 : d₃ ≠ 0) :
    6 ≤ d₁ ^ 2 + d₂ ^ 2 + d₃ ^ 2 := by
  have s1 : 1 ≤ d₁ ^ 2 := by have := sq_pos_of_ne_zero h1; omega
  have s2 : 1 ≤ d₂ ^ 2 := by have := sq_pos_of_ne_zero h2; omega
  have s3 : 1 ≤ d₃ ^ 2 := by have := sq_pos_of_ne_zero h3; omega
  by_contra hc
  push Not at hc
  obtain ⟨lo1, hi1⟩ := abs_le_one_of_sq_le_three (d := d₁) (by omega)
  obtain ⟨lo2, hi2⟩ := abs_le_one_of_sq_le_three (d := d₂) (by omega)
  obtain ⟨lo3, hi3⟩ := abs_le_one_of_sq_le_three (d := d₃) (by omega)
  interval_cases d₁ <;> interval_cases d₂ <;> interval_cases d₃ <;> omega

/-- 相异界（`n = 3t`）：三部分两两不同时至少损失一条边，
`triEdges a b c + 1 ≤ 3t²`。 -/
theorem triEdges_distinct_le_zero {a b c t : ℕ} (h : a + b + c = 3 * t)
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    triEdges a b c + 1 ≤ 3 * t ^ 2 := by
  have h' : (a : ℤ) + b + c = 3 * t := by exact_mod_cast h
  have hS := sq_sum_ge_six_of_sum_zero (d₁ := (a : ℤ) - b) (d₂ := (b : ℤ) - c)
    (d₃ := (c : ℤ) - a) (by ring)
    (sub_ne_zero.mpr (by exact_mod_cast hab))
    (sub_ne_zero.mpr (by exact_mod_cast hbc))
    (sub_ne_zero.mpr (by exact_mod_cast hca))
  have key := two_mul_sq_sub (a : ℤ) b c
  rw [h'] at key
  have hle : (triEdges a b c : ℤ) + 1 ≤ 3 * t ^ 2 := by
    unfold triEdges; push_cast; nlinarith
  exact_mod_cast hle

/-- 相异界（`n = 3t + 1`）：三部分两两不同时至少损失两条边，
`triEdges a b c + 2 ≤ 3t² + 2t`。偏差平方和 `Q` 为奇数且 `≥ 3`，
`Q = 3` 时由 `deviation_sum_one` 知有两部分相等，故 `Q ≥ 5`。 -/
theorem triEdges_distinct_le_one {a b c t : ℕ} (h : a + b + c = 3 * t + 1)
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    triEdges a b c + 2 ≤ 3 * t ^ 2 + 2 * t := by
  have h' : (a : ℤ) + b + c = 3 * t + 1 := by exact_mod_cast h
  -- 偏差平方和与边数亏损的关系：Q = 2·亏损 + 1
  have hQid : ((a : ℤ) - t) ^ 2 + ((b : ℤ) - t) ^ 2 + ((c : ℤ) - t) ^ 2
      = 2 * (3 * t ^ 2 + 2 * t - ((a : ℤ) * b + b * c + c * a)) + 1 := by
    nlinarith
  have hSid : ((a : ℤ) - b) ^ 2 + ((b : ℤ) - c) ^ 2 + ((c : ℤ) - a) ^ 2
      = 3 * (((a : ℤ) - t) ^ 2 + ((b : ℤ) - t) ^ 2 + ((c : ℤ) - t) ^ 2) - 1 := by
    nlinarith
  have hS := sq_sum_ge_six_of_sum_zero (d₁ := (a : ℤ) - b) (d₂ := (b : ℤ) - c)
    (d₃ := (c : ℤ) - a) (by ring)
    (sub_ne_zero.mpr (by exact_mod_cast hab))
    (sub_ne_zero.mpr (by exact_mod_cast hbc))
    (sub_ne_zero.mpr (by exact_mod_cast hca))
  have hQ : 5 ≤ ((a : ℤ) - t) ^ 2 + ((b : ℤ) - t) ^ 2 + ((c : ℤ) - t) ^ 2 := by
    by_contra hc
    push Not at hc
    -- Q ≤ 4、3Q ≥ 7 且 Q 为奇数，故 Q = 3
    have hQ3 : ((a : ℤ) - t) ^ 2 + ((b : ℤ) - t) ^ 2 + ((c : ℤ) - t) ^ 2 = 3 := by
      omega
    have hdev := deviation_sum_one (d₁ := (a : ℤ) - t) (d₂ := (b : ℤ) - t)
      (d₃ := (c : ℤ) - t) (by linarith) hQ3
    rcases hdev with hdev | hdev | hdev <;>
      simp only [Prod.mk.injEq] at hdev <;>
      obtain ⟨h1, h2, h3⟩ := hdev <;> omega
  have hle : (triEdges a b c : ℤ) + 2 ≤ 3 * t ^ 2 + 2 * t := by
    unfold triEdges; push_cast; linarith
  exact_mod_cast hle

/-- 相异界（`n = 3t + 2`）：三部分两两不同时至少损失两条边，
`triEdges a b c + 2 ≤ 3t² + 4t + 1`。偏差平方和 `Q` 为偶数且 `≥ 4`，
`Q = 4` 时由 `deviation_sum_two` 知有两部分相等，故 `Q ≥ 6`。 -/
theorem triEdges_distinct_le_two {a b c t : ℕ} (h : a + b + c = 3 * t + 2)
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    triEdges a b c + 2 ≤ 3 * t ^ 2 + 4 * t + 1 := by
  have h' : (a : ℤ) + b + c = 3 * t + 2 := by exact_mod_cast h
  -- 偏差平方和与边数亏损的关系：Q = 2·亏损 + 2
  have hQid : ((a : ℤ) - t) ^ 2 + ((b : ℤ) - t) ^ 2 + ((c : ℤ) - t) ^ 2
      = 2 * (3 * t ^ 2 + 4 * t + 1 - ((a : ℤ) * b + b * c + c * a)) + 2 := by
    nlinarith
  have hSid : ((a : ℤ) - b) ^ 2 + ((b : ℤ) - c) ^ 2 + ((c : ℤ) - a) ^ 2
      = 3 * (((a : ℤ) - t) ^ 2 + ((b : ℤ) - t) ^ 2 + ((c : ℤ) - t) ^ 2) - 4 := by
    nlinarith
  have hS := sq_sum_ge_six_of_sum_zero (d₁ := (a : ℤ) - b) (d₂ := (b : ℤ) - c)
    (d₃ := (c : ℤ) - a) (by ring)
    (sub_ne_zero.mpr (by exact_mod_cast hab))
    (sub_ne_zero.mpr (by exact_mod_cast hbc))
    (sub_ne_zero.mpr (by exact_mod_cast hca))
  have hQ : 6 ≤ ((a : ℤ) - t) ^ 2 + ((b : ℤ) - t) ^ 2 + ((c : ℤ) - t) ^ 2 := by
    by_contra hc
    push Not at hc
    -- Q ≤ 5、3Q ≥ 10 且 Q 为偶数，故 Q = 4
    have hQ4 : ((a : ℤ) - t) ^ 2 + ((b : ℤ) - t) ^ 2 + ((c : ℤ) - t) ^ 2 = 4 := by
      omega
    have hdev := deviation_sum_two (d₁ := (a : ℤ) - t) (d₂ := (b : ℤ) - t)
      (d₃ := (c : ℤ) - t) (by linarith) hQ4
    rcases hdev with hdev | hdev | hdev <;>
      simp only [Prod.mk.injEq] at hdev <;>
      obtain ⟨h1, h2, h3⟩ := hdev <;> omega
  have hle : (triEdges a b c : ℤ) + 2 ≤ 3 * t ^ 2 + 4 * t + 1 := by
    unfold triEdges; push_cast; linarith
  exact_mod_cast hle

/-- 相异界取到（`n = 3t + 1`）：`(t-1, t, t+2)` 恰损失两条边（`t ≥ 2`）。 -/
theorem triEdges_distinct_attain_one {t : ℕ} (ht : 2 ≤ t) :
    triEdges (t - 1) t (t + 2) + 2 = 3 * t ^ 2 + 2 * t := by
  obtain ⟨u, rfl⟩ : ∃ u, t = u + 2 := ⟨t - 2, by omega⟩
  show triEdges (u + 1) (u + 2) (u + 4) + 2 = 3 * (u + 2) ^ 2 + 2 * (u + 2)
  unfold triEdges; ring

/-- 相异界取到（`n = 3t + 2`）：`(t-1, t+1, t+2)` 恰损失两条边（`t ≥ 2`）。 -/
theorem triEdges_distinct_attain_two {t : ℕ} (ht : 2 ≤ t) :
    triEdges (t - 1) (t + 1) (t + 2) + 2 = 3 * t ^ 2 + 4 * t + 1 := by
  obtain ⟨u, rfl⟩ : ∃ u, t = u + 2 := ⟨t - 2, by omega⟩
  show triEdges (u + 1) (u + 3) (u + 4) + 2
    = 3 * (u + 2) ^ 2 + 4 * (u + 2) + 1
  unfold triEdges; ring

end AlbertsonTuran
