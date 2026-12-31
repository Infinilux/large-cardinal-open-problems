import Mathlib.Tactic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Order.Interval.Set.Infinite

/-!
# well-splitting 保无界族（原文 §2 组合核心）

形式化范围：原文 §2 证明中纯组合的构造一步。给定可数族无限集
`Z i ⊆ ℕ`（原文可数初等子模型 `M` 中无限集的枚举）、无界族
`H ⊆ ℕ → ℕ`、单调且逐点 `n < h n` 的 `h`（原文 (1) 后正规化的
名字所指函数），且 `h` 最终支配 `H` 的每个成员。按原文 (3)–(5)
选 `g`、`a ∈ H` 与严格递增的 `n_j`，令 `f (2j) = n_j`、
`f (2j+1) = g (n_j)`，则：

1. `f` 严格递增，且对每个 `Z i`，偶区间 `[f (2j), f (2j+1))`
   与奇区间 `[f (2j+1), f (2j+2))` 各有无限多个含 `Z i` 的
   至少两点——即 `f` well-splits 族 `Z`（原文 (3)(4)）；
2. `h` 的迭代集 `Y = {h^[k] 0}`（原文 (2)）在充分晚的偶区间
   中至多一点（原文 (6) 后的论证），故 `f` 不 well-split 含
   `Y` 的族。

未做部分：forcing 语义、初等子模型与 `(M,P)`-generic 条件、
well-splitting 偏序的定义本身、§3 等价与 §4 开覆盖论证。
Lean 含选择公理，此处只形式化组合论证，不声称 forcing 结论。
-/

namespace Wsab

/-- 区间 `[x, y)` 含集合 `s` 的至少两点。 -/
def Wsab_Two (s : Set ℕ) (x y : ℕ) : Prop :=
  ∃ u ∈ s, ∃ v ∈ s, x ≤ u ∧ u < v ∧ v < y

/-- 无限集在任意下界之上含两点。 -/
theorem wsab_two_ge {s : Set ℕ} (hs : s.Infinite) (m : ℕ) :
    ∃ u ∈ s, ∃ v ∈ s, m ≤ u ∧ u < v := by
  obtain ⟨u, hu, hmu⟩ := hs.exists_gt m
  obtain ⟨v, hv, huv⟩ := hs.exists_gt u
  exact ⟨u, hu, v, hv, hmu.le, huv⟩

/-- 原文 (3)：可选 `g`，`n < g n` 且每个 `i ≤ n` 的 `Z i`
在 `[n, g n)` 中至少两点。 -/
theorem wsab_exists_g {Z : ℕ → Set ℕ} (hZ : ∀ i, (Z i).Infinite) :
    ∃ g : ℕ → ℕ, ∀ n, n < g n ∧ ∀ i ≤ n, Wsab_Two (Z i) n (g n) := by
  have key : ∀ n, ∃ m, n < m ∧ ∀ i ≤ n, Wsab_Two (Z i) n m := by
    intro n
    -- 对每个 `i ≤ n` 取 `Z i` 中 `≥ n` 的两点，上界取有限最大值
    have h2 : ∀ i, ∃ u ∈ Z i, ∃ v ∈ Z i, n ≤ u ∧ u < v :=
      fun i => wsab_two_ge (hZ i) n
    choose u hu v hv hnu huv using h2
    refine ⟨(Finset.range (n + 1)).sup (fun i => v i + 1) + (n + 1), by omega, ?_⟩
    intro i hi
    refine ⟨u i, hu i, v i, hv i, hnu i, huv i, ?_⟩
    have hle : v i + 1 ≤ (Finset.range (n + 1)).sup (fun i => v i + 1) :=
      Finset.le_sup (f := fun i => v i + 1) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
    omega
  choose g hg using key
  exact ⟨g, hg⟩

/-- 原文 §2 主构造：`f` well-splits `Z`，但迭代集 `Y` 在
充分晚的偶区间中至多一点。 -/
theorem wsab_exists_f {Z : ℕ → Set ℕ} (hZ : ∀ i, (Z i).Infinite)
    {H : Set (ℕ → ℕ)}
    (hH : ∀ b : ℕ → ℕ, ∃ a ∈ H, {n | b n < a n}.Infinite)
    {h : ℕ → ℕ} (hm : Monotone h) (hh : ∀ n, n < h n)
    (hdom : ∀ a ∈ H, ∀ᶠ n in Filter.atTop, a n ≤ h n) :
    ∃ f : ℕ → ℕ, StrictMono f ∧
      (∀ i, {j | Wsab_Two (Z i) (f (2 * j)) (f (2 * j + 1))}.Infinite ∧
            {j | Wsab_Two (Z i) (f (2 * j + 1)) (f (2 * j + 2))}.Infinite) ∧
      ∀ᶠ j in Filter.atTop,
        (Set.range (fun k => h^[k] 0) ∩ Set.Ico (f (2 * j)) (f (2 * j + 1))).Subsingleton := by
  obtain ⟨g, hg⟩ := wsab_exists_g hZ
  -- 无界性给出 `a ∈ H`，`I = {n | g n < a n}` 无限
  obtain ⟨a, haH, hI⟩ := hH g
  -- 原文 (4) 的一步：给定下界 `m` 与阶段 `j`，在 `I` 中取下一点
  have step : ∀ j m, ∃ x, g x < a x ∧ m < x ∧ j ≤ x ∧
      ∀ i < j, Wsab_Two (Z i) m x := by
    intro j m
    have h2 : ∀ i, ∃ u ∈ Z i, ∃ v ∈ Z i, m ≤ u ∧ u < v :=
      fun i => wsab_two_ge (hZ i) m
    choose u hu v hv hmu huv using h2
    set B := (Finset.range j).sup (fun i => v i + 1) + (m + j + 1) with hB
    obtain ⟨x, hxI, hxB⟩ := hI.exists_gt B
    refine ⟨x, hxI, by omega, by omega, fun i hi => ?_⟩
    have hle : v i + 1 ≤ (Finset.range j).sup (fun i => v i + 1) :=
      Finset.le_sup (f := fun i => v i + 1) (Finset.mem_range.mpr hi)
    exact ⟨u i, hu i, v i, hv i, hmu i, huv i, by omega⟩
  choose nxt hnxt using step
  -- 递归选 `n_j`：`n_0` 在 `I` 中，`n_{j+1}` 在 `g (n_j)` 之上
  let s : ℕ → ℕ := fun j => Nat.rec (motive := fun _ => ℕ)
    (nxt 0 0) (fun j x => nxt (j + 1) (g x)) j
  have hs0 : s 0 = nxt 0 0 := rfl
  have hss : ∀ j, s (j + 1) = nxt (j + 1) (g (s j)) := fun j => rfl
  have hsa : ∀ j, g (s j) < a (s j) := by
    intro j
    cases j with
    | zero => exact (hnxt 0 0).1
    | succ j => rw [hss]; exact (hnxt (j + 1) (g (s j))).1
  have hsj : ∀ j, j ≤ s j := by
    intro j
    cases j with
    | zero => exact Nat.zero_le _
    | succ j => rw [hss]; exact (hnxt (j + 1) (g (s j))).2.2.1
  have hsg : ∀ j, g (s j) < s (j + 1) := by
    intro j; rw [hss]; exact (hnxt (j + 1) (g (s j))).2.1
  have hsz : ∀ j i, i ≤ j → Wsab_Two (Z i) (g (s j)) (s (j + 1)) := by
    intro j i hi; rw [hss]
    exact (hnxt (j + 1) (g (s j))).2.2.2 i (Nat.lt_succ_of_le hi)
  -- 原文 (5)：`f (2j) = s j`，`f (2j+1) = g (s j)`
  refine ⟨fun k => if Even k then s (k / 2) else g (s (k / 2)), ?_, ?_, ?_⟩
  · -- 严格递增：只需相邻步
    apply strictMono_nat_of_lt_succ
    intro k
    by_cases hk : Even k
    · obtain ⟨j, rfl⟩ : ∃ j, k = 2 * j := ⟨k / 2, (Nat.two_mul_div_two_of_even hk).symm⟩
      have e1 : (2 * j) / 2 = j := by omega
      have e2 : (2 * j + 1) / 2 = j := by omega
      rw [if_pos (by exact ⟨j, by ring⟩), if_neg (by simp), e1, e2]
      exact (hg (s j)).1
    · obtain ⟨j, rfl⟩ : ∃ j, k = 2 * j + 1 := ⟨k / 2, by
        have h1 := Nat.div_add_mod k 2
        have h2 : k % 2 < 2 := Nat.mod_lt k (by norm_num)
        have h3 : k % 2 ≠ 0 := fun hm => hk (Nat.even_iff.mpr hm)
        omega⟩
      have e1 : (2 * j + 1 + 1) / 2 = j + 1 := by omega
      have e2 : (2 * j + 1) / 2 = j := by omega
      rw [if_neg (by simp), if_pos (by exact ⟨j + 1, by ring⟩), e1, e2]
      exact hsg j
  · intro i
    constructor
    · -- 偶区间：`j ≥ i` 时由 (3)（`i ≤ j ≤ s j`）
      apply Set.Infinite.mono (s := Set.Ici i)
      · intro j hj
        simp only [Set.mem_setOf_eq]
        have e1 : (2 * j) / 2 = j := by omega
        have e2 : (2 * j + 1) / 2 = j := by omega
        rw [if_pos (by exact ⟨j, by ring⟩), if_neg (by simp), e1, e2]
        exact (hg (s j)).2 i (le_trans hj (hsj j))
      · exact Set.Ici_infinite i
    · -- 奇区间：`j ≥ i` 时由 (4)
      apply Set.Infinite.mono (s := Set.Ici i)
      · intro j hj
        simp only [Set.mem_setOf_eq]
        have e1 : (2 * j + 1) / 2 = j := by omega
        have e2 : (2 * j + 2) / 2 = j + 1 := by omega
        rw [if_neg (by simp), if_pos (by exact ⟨j + 1, by ring⟩), e1, e2]
        exact hsz j i hj
      · exact Set.Ici_infinite i
  · -- 迭代集 `Y` 在充分晚偶区间至多一点（原文 (6) 后论证）
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hdom a haH)
    rw [Filter.eventually_atTop]
    refine ⟨N, fun j hj u hu v hv => ?_⟩
    obtain ⟨⟨k, rfl⟩, hku⟩ := hu
    obtain ⟨⟨l, rfl⟩, hlv⟩ := hv
    simp only [Set.mem_Ico] at hku hlv
    have e1 : (2 * j) / 2 = j := by omega
    have e2 : (2 * j + 1) / 2 = j := by omega
    rw [if_pos (by exact ⟨j, by ring⟩), e1] at hku hlv
    rw [if_neg (by simp), e2] at hku hlv
    -- 迭代严格递增
    have hy : StrictMono (fun k => h^[k] 0) := by
      apply strictMono_nat_of_lt_succ
      intro k
      simp only [Function.iterate_succ_apply']
      exact hh _
    -- 两点中较小者迭代一步即越过区间右端，矛盾
    have claim : ∀ k l, k < l → s j ≤ h^[k] 0 → h^[l] 0 < g (s j) → False := by
      intro k l hkl hk1 hl1
      have h1 : h^[k + 1] 0 ≤ h^[l] 0 := hy.monotone (Nat.succ_le_of_lt hkl)
      have h2 : h^[k + 1] 0 = h (h^[k] 0) := Function.iterate_succ_apply' h k 0
      have h3 : h (s j) ≤ h (h^[k] 0) := hm hk1
      have h4 : a (s j) ≤ h (s j) := hN (s j) (le_trans hj (hsj j))
      have h5 := hsa j
      omega
    rcases lt_trichotomy k l with hkl | hkl | hkl
    · exact (claim k l hkl hku.1 hlv.2).elim
    · rw [hkl]
    · exact (claim l k hkl hlv.1 hku.2).elim

end Wsab
