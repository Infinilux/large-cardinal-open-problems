import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Common

/-!
# colorable-k-plane：强制交叉密度的割与计数

原文 `ForcedCrossingDensity.md`：八边形轮缘加全部距离二弦的二重边，
每种非同伦 2-可染色 1-平面画法恰有 16 个交叉。本文件形式化其中
组合部分，完全按原文 §2 的分情形路线：

- 双边对 `{0,2}` 的 Jordan 曲线两侧给出 `G − {0,2}` 的非平凡割；
  奇顶点 `1,3,5,7` 成二重边 4-圈，偶顶点 `4,6` 二重相连，
  另有单边 `3-4,4-5,5-6,6-7`。任一非平凡割至少 4 条边
  （按重数计）：奇圈被分开则至少两条二重链被割；奇顶点同侧则
  分开一个偶顶点割其两条单边与二重边，分开两个偶顶点割四条单边。
- 八个双边对各至少 4 个交叉关联、每个交叉至多贡献 2，
  故交叉总数至少 16。
- §1 达到界的染色 `0,0,1,1,0,0,1,1`：每条弦的两个交叉邻居
  颜色不同；总数 `16 = 8/3 · (8 − 2)`（以 `3 · 16 = 8 · 6` 记）。

编码：`x : ℕ → Bool` 为割的侧指示，`x v` 表示顶点 `v` 所在侧；
割边数按重数计。未做：Jordan 曲线与非同伦条件的拓扑论证、
画法存在性、源定理的上界 16，及 `FourPlanarSeparation.md`。
-/

namespace Ckp

/-- 两端异侧指示：异侧记 1，同侧记 0。 -/
def ckp_xor (a b : Bool) : ℕ := if a = b then 0 else 1

/-- 奇顶点二重边 4-圈 `1-3-5-7-1` 对割的贡献。 -/
def ckp_odd (x : ℕ → Bool) : ℕ :=
  2 * (ckp_xor (x 1) (x 3) + ckp_xor (x 3) (x 5)
    + ckp_xor (x 5) (x 7) + ckp_xor (x 7) (x 1))

/-- 其余边对割的贡献：偶顶点二重边 `4-6` 与四条单边。 -/
def ckp_rest (x : ℕ → Bool) : ℕ :=
  2 * ckp_xor (x 4) (x 6) + ckp_xor (x 3) (x 4) + ckp_xor (x 4) (x 5)
    + ckp_xor (x 5) (x 6) + ckp_xor (x 6) (x 7)

/-- `G − {0,2}` 中该割的边数（按重数计）。 -/
def ckp_cut (x : ℕ → Bool) : ℕ := ckp_odd x + ckp_rest x

/-- 情形一：奇圈被分开，则至少两条二重链被割，贡献至少 4。 -/
theorem ckp_odd_ge (x : ℕ → Bool)
    (h : ¬ (x 1 = x 3 ∧ x 3 = x 5 ∧ x 5 = x 7)) : 4 ≤ ckp_odd x := by
  have g : ∀ a b c d : Bool, ¬ (a = b ∧ b = c ∧ c = d) →
      4 ≤ 2 * (ckp_xor a b + ckp_xor b c + ckp_xor c d + ckp_xor d a) := by
    decide
  exact g _ _ _ _ h

/-- 情形二：奇顶点同侧而割非平凡，则偶边与单边贡献至少 4：
分开一个偶顶点割二重边与两条单边，分开两个割四条单边。 -/
theorem ckp_rest_ge (x : ℕ → Bool)
    (h : x 1 = x 3 ∧ x 3 = x 5 ∧ x 5 = x 7)
    (k : ¬ (x 4 = x 1 ∧ x 6 = x 1)) : 4 ≤ ckp_rest x := by
  have g : ∀ b c d : Bool, ¬ (c = b ∧ d = b) →
      4 ≤ 2 * ckp_xor c d + ckp_xor b c + ckp_xor c b
        + ckp_xor b d + ckp_xor d b := by
    decide
  have e3 : x 3 = x 1 := h.1.symm
  have e5 : x 5 = x 1 := h.2.1 ▸ e3
  have e7 : x 7 = x 1 := h.2.2 ▸ e5
  unfold ckp_rest
  rw [e3, e5, e7]
  exact g _ _ _ k

/-- 主定理（原文 §2 割引理）：`G − {0,2}` 的任一非平凡割
（六个顶点不全同侧）至少含 4 条边（按重数计）。 -/
theorem ckp_cut_ge_four (x : ℕ → Bool)
    (h : ¬ (x 1 = x 3 ∧ x 3 = x 5 ∧ x 5 = x 7 ∧ x 4 = x 1 ∧ x 6 = x 1)) :
    4 ≤ ckp_cut x := by
  by_cases o : x 1 = x 3 ∧ x 3 = x 5 ∧ x 5 = x 7
  · have k : ¬ (x 4 = x 1 ∧ x 6 = x 1) :=
      fun k => h ⟨o.1, o.2.1, o.2.2, k.1, k.2⟩
    unfold ckp_cut
    have := ckp_rest_ge x o k
    omega
  · unfold ckp_cut
    have := ckp_odd_ge x o
    omega

/-- 计数步：八个双边对各至少 4 个交叉关联，每个交叉至多贡献 2，
故交叉总数 `c` 至少 16。 -/
theorem ckp_crossings_ge (n : Fin 8 → ℕ) (c : ℕ)
    (hn : ∀ i, 4 ≤ n i) (hc : ∑ i, n i ≤ 2 * c) : 16 ≤ c := by
  have s : (∑ _i : Fin 8, 4) ≤ ∑ i, n i :=
    Finset.sum_le_sum fun i _ => hn i
  simp at s
  omega

/-- §1 染色：八条距离二弦按环序染 `0,0,1,1,0,0,1,1`。 -/
def ckp_color (i : ℕ) : ℕ := [0, 0, 1, 1, 0, 0, 1, 1][i % 8]!

/-- 每条弦的两个交叉邻居（环序前后两条）颜色不同。 -/
theorem ckp_color_neighbors : ∀ i, i < 8 →
    ckp_color ((i + 7) % 8) ≠ ckp_color ((i + 1) % 8) := by
  decide

/-- 达到界的算术：两面各 8 个交叉，总数恰为 `8/3 · (8 − 2)`，即 `3 · 16 = 8 · 6`。 -/
theorem ckp_bound_eq : 3 * (8 + 8) = 8 * (8 - 2) := by decide

end Ckp
