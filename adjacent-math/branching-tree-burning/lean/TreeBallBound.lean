import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# 最大度 ≤ k 的图中半径 j 球的基数界

形式化范围：`adjacent-math/branching-tree-burning` 原文 §1 的层计数一步——
最大度至多 `k` 的树中半径 `j` 的球至多 `B_j = 1 + k((k-1)^j - 1)/(k-2)` 个顶点。
层计数路线实际只用到连通性与最大度界（树是特例），故按最弱参数陈述为连通图；
证明完全按原文路线：逐层计数 `|S_0| = 1`、`|S_1| ≤ k`、`|S_{i+1}| ≤ (k-1)|S_i|`（`i ≥ 1`），
再求和得闭式。未做：§1 其余部分（球覆盖刻画、`W` 的收缩计数、`m ≤ M_k(t)`）、
§2 极值构造、§3 中间阶与逆问题。
-/

open Finset SimpleGraph

namespace Tbb

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}

/-- 以 `v` 为心、半径 `i` 的球面层：距 `v` 恰为 `i` 的顶点集。 -/
noncomputable def sphere (G : SimpleGraph V) (v : V) (i : ℕ) : Finset V :=
  univ.filter fun u => G.dist v u = i

/-- 以 `v` 为心、半径 `j` 的闭球。 -/
noncomputable def ball (G : SimpleGraph V) (v : V) (j : ℕ) : Finset V :=
  univ.filter fun u => G.dist v u ≤ j

theorem mem_sphere {v u : V} {i : ℕ} : u ∈ sphere G v i ↔ G.dist v u = i := by
  simp [sphere]

theorem mem_ball {v u : V} {j : ℕ} : u ∈ ball G v j ↔ G.dist v u ≤ j := by
  simp [ball]

/-- 最短路的倒数第二个顶点：距 `v` 为 `i+1` 的顶点有距 `v` 为 `i` 的邻居。 -/
theorem exists_adj_dist_eq (hc : G.Connected) {v u : V} {i : ℕ}
    (h : G.dist v u = i + 1) : ∃ w, G.Adj w u ∧ G.dist v w = i := by
  obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist v u
  refine ⟨p.getVert i, ?_, ?_⟩
  · have h1 : p.getVert (i + 1) = u := by
      rw [← h, ← hp]; exact p.getVert_length
    have hadj := p.adj_getVert_succ (show i < p.length by rw [hp, h]; omega)
    rwa [h1] at hadj
  · -- 上界：`p` 的前 `i` 步给出 `dist v (p.getVert i) ≤ i`；下界由三角不等式。
    have hle : G.dist v (p.getVert i) ≤ i := by
      have := dist_le (p.take i)
      rwa [Walk.take_length, hp, h, Nat.min_eq_left (by omega)] at this
    have htri : G.dist v u ≤ G.dist v (p.getVert i) + 1 := by
      have h1 : p.getVert (i + 1) = u := by
        rw [← h, ← hp]; exact p.getVert_length
      have hadj : G.Adj (p.getVert i) u := by
        have h2 := p.adj_getVert_succ (show i < p.length by rw [hp, h]; omega)
        rwa [h1] at h2
      calc G.dist v u ≤ G.dist v (p.getVert i) + G.dist (p.getVert i) u :=
            hc.dist_triangle
        _ = G.dist v (p.getVert i) + 1 := by rw [dist_eq_one_iff_adj.mpr hadj]
    omega

/-- 第 0 层只有心本身（连通性保证距离为 0 当且仅当相等）。 -/
theorem card_sphere_zero (hc : G.Connected) (v : V) : (sphere G v 0).card = 1 := by
  rw [Finset.card_eq_one]
  exact ⟨v, by ext u; simp [mem_sphere, hc.dist_eq_zero_iff, eq_comm]⟩

/-- 第 1 层是心的邻居集，基数至多 `k`。 -/
theorem card_sphere_one_le (hk : ∀ x, G.degree x ≤ k) (v : V) :
    (sphere G v 1).card ≤ k := by
  have : sphere G v 1 = G.neighborFinset v := by
    ext u; simp [mem_sphere, mem_neighborFinset, dist_eq_one_iff_adj]
  rw [this, card_neighborFinset_eq_degree]
  exact hk v

/-- 层递推（`i ≥ 1`）：数层间边对。`S_{i+1}` 每点至少一个 `S_i` 邻居，
而 `S_i` 每点有一个不在 `S_{i+1}` 的邻居（朝向心的上一层邻居），
故其在 `S_{i+1}` 中的邻居至多 `k - 1` 个。 -/
theorem card_sphere_succ_le (hc : G.Connected) (hk : ∀ x, G.degree x ≤ k)
    (v : V) {i : ℕ} (hi : 1 ≤ i) :
    (sphere G v (i + 1)).card ≤ (k - 1) * (sphere G v i).card := by
  -- 层间边对集合
  set P : Finset (V × V) :=
    (sphere G v i ×ˢ sphere G v (i + 1)).filter fun q => G.Adj q.1 q.2 with hP
  -- 按第二坐标数：每点至少一条入边
  have hlow : (sphere G v (i + 1)).card ≤ P.card := by
    rw [Finset.card_eq_sum_card_fiberwise (s := P) (t := sphere G v (i + 1))
      (f := Prod.snd) (by intro q hq; simp [hP] at hq; exact hq.1.2)]
    rw [Finset.card_eq_sum_ones]
    apply Finset.sum_le_sum
    intro u hu
    rw [mem_sphere] at hu
    obtain ⟨w, hadj, hw⟩ := exists_adj_dist_eq hc hu
    apply Finset.card_pos.mpr
    exact ⟨(w, u), by simp [hP, mem_sphere, hw, hu, hadj]⟩
  -- 按第一坐标数：每点至多 `k - 1` 条出边
  have hhigh : P.card ≤ (k - 1) * (sphere G v i).card := by
    rw [Finset.card_eq_sum_card_fiberwise (s := P) (t := sphere G v i)
      (f := Prod.fst) (by intro q hq; simp [hP] at hq; exact hq.1.1)]
    have hconst : (k - 1) * (sphere G v i).card
        = ∑ _x ∈ sphere G v i, (k - 1) := by
      rw [Finset.sum_const, smul_eq_mul, mul_comm]
    rw [hconst]
    apply Finset.sum_le_sum
    intro x hx
    rw [mem_sphere] at hx
    -- `x` 的上一层邻居 `w` 不在 `S_{i+1}`，故 `S_{i+1}` 中邻居 ⊆ 邻居集去掉 `w`
    obtain ⟨w, hadj, hw⟩ := exists_adj_dist_eq hc (show G.dist v x = (i - 1) + 1 by omega)
    have hsub : (P.filter fun q => q.1 = x) ⊆
        (G.neighborFinset x \ {w}).image fun u => (x, u) := by
      intro q hq
      rw [mem_filter] at hq
      obtain ⟨hqP, hqx⟩ := hq
      rw [hP, mem_filter, mem_product, mem_sphere, mem_sphere] at hqP
      obtain ⟨⟨-, hq2⟩, hqadj⟩ := hqP
      rw [mem_image]
      refine ⟨q.2, ?_, by rw [← hqx]⟩
      rw [mem_sdiff, mem_neighborFinset, mem_singleton]
      refine ⟨?_, fun h => ?_⟩
      · rw [← hqx]; exact hqadj
      · rw [h, hw] at hq2; omega
    calc (P.filter fun q => q.1 = x).card
        ≤ ((G.neighborFinset x \ {w}).image fun u => (x, u)).card :=
          Finset.card_le_card hsub
      _ ≤ (G.neighborFinset x \ {w}).card := Finset.card_image_le
      _ = G.degree x - 1 := by
          rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr (by simp [mem_neighborFinset, hadj.symm])),
            card_neighborFinset_eq_degree, Finset.card_singleton]
      _ ≤ k - 1 := Nat.sub_le_sub_right (hk x) 1
  exact hlow.trans hhigh

/-- 第 `i+1` 层基数至多 `k (k-1)^i`（对 `i` 归纳，`i = 0` 是第 1 层界）。 -/
theorem card_sphere_succ_le_pow (hc : G.Connected) (hk : ∀ x, G.degree x ≤ k)
    (v : V) (i : ℕ) : (sphere G v (i + 1)).card ≤ k * (k - 1) ^ i := by
  induction i with
  | zero => simpa using card_sphere_one_le hk v
  | succ i ih =>
    calc (sphere G v (i + 1 + 1)).card
        ≤ (k - 1) * (sphere G v (i + 1)).card :=
          card_sphere_succ_le hc hk v (by omega)
      _ ≤ (k - 1) * (k * (k - 1) ^ i) := Nat.mul_le_mul_left _ ih
      _ = k * (k - 1) ^ (i + 1) := by ring

/-- 球基数的求和形式：`|B(v,j)| ≤ 1 + k * ∑_{i<j} (k-1)^i`。 -/
theorem card_ball_le_sum (hc : G.Connected) (hk : ∀ x, G.degree x ≤ k)
    (v : V) (j : ℕ) :
    (ball G v j).card ≤ 1 + k * ∑ i ∈ range j, (k - 1) ^ i := by
  -- 球按距离分层
  have hsplit : (ball G v j).card = ∑ i ∈ range (j + 1), (sphere G v i).card := by
    rw [Finset.card_eq_sum_card_fiberwise (s := ball G v j) (t := range (j + 1))
      (f := fun u => G.dist v u) (by
        intro u hu
        have hle : G.dist v u ≤ j := by simpa [ball] using hu
        simpa using Finset.mem_range.mpr (show G.dist v u < j + 1 by omega))]
    apply Finset.sum_congr rfl
    intro i hi
    rw [mem_range] at hi
    congr 1
    ext u
    simp only [mem_filter, mem_ball, mem_sphere]
    constructor
    · rintro ⟨-, h⟩; exact h
    · intro h; exact ⟨by omega, h⟩
  rw [hsplit, Finset.sum_range_succ', card_sphere_zero hc v]
  have hsum : ∑ i ∈ range j, (sphere G v (i + 1)).card
      ≤ k * ∑ i ∈ range j, (k - 1) ^ i := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => card_sphere_succ_le_pow hc hk v i
  omega

/-- 原文闭式（`k ≥ 3`）：`|B(v,j)| ≤ B_j = 1 + k((k-1)^j - 1)/(k-2)`。
特别地最大度至多 `k` 的树（连通）满足此界，即原文 §1 的层计数结论。 -/
theorem card_ball_le (hc : G.Connected) (hk : ∀ x, G.degree x ≤ k) (hk3 : 3 ≤ k)
    (v : V) (j : ℕ) :
    ((ball G v j).card : ℚ) ≤ 1 + k * ((k - 1 : ℚ) ^ j - 1) / (k - 2) := by
  have h := card_ball_le_sum hc hk v j
  have hgeom : (∑ i ∈ range j, ((k - 1 : ℕ) : ℚ) ^ i)
      = ((k - 1 : ℚ) ^ j - 1) / (k - 2) := by
    have h1 : ((k - 1 : ℕ) : ℚ) = (k : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega)]; norm_num
    rw [h1, geom_sum_eq (by
      have : (3 : ℚ) ≤ k := by exact_mod_cast hk3
      intro hcon; linarith)]
    congr 1; ring
  have hcast : ((ball G v j).card : ℚ)
      ≤ 1 + k * ∑ i ∈ range j, ((k - 1 : ℕ) : ℚ) ^ i := by
    have := h
    rw [← Nat.cast_le (α := ℚ)] at this
    push_cast at this
    convert this using 2
  rwa [hgeom, ← mul_div_assoc] at hcast

end Tbb
