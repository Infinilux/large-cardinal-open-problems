/-
形式化范围：小题狂做 problems/bounded-graph-theory-unbounded-types 原文 §2 的块结构。
原文类 𝒦 为无长度 ≥4 简单圈的图，块定义为每个三角形、以及每条不属于三角形的边；
结论为：不同三角形不共边、每边恰属一个块、两不同块交至多一点。
原文证明只用 ℓ=4 的情形（共边两三角形之并含四圈），故按最弱强度假设无四圈
（四个不同顶点循环相邻，弦允许存在），这正是三条结论所需的全部输入。
未做：§2 的关联图为森林、有限高度树逼近与 EF 等价，§1 理论公理化，
§3 完备性，§4 无界 1-型。
-/
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

namespace Blk

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

/-- 无四圈：不存在四个两两不同的顶点循环相邻。 -/
def No4 (G : SimpleGraph V) : Prop :=
  ∀ a b c d : V, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → False

/-- 三角形：三元集且两两相邻。 -/
def IsTri (G : SimpleGraph V) (s : Finset V) : Prop :=
  s.card = 3 ∧ ∀ x ∈ s, ∀ y ∈ s, x ≠ y → G.Adj x y

/-- 块：三角形，或不属于任何三角形的边（以其两端点集表示）。 -/
def IsBlock (G : SimpleGraph V) (s : Finset V) : Prop :=
  IsTri G s ∨ ∃ a b, G.Adj a b ∧ s = {a, b} ∧ ¬ ∃ c, G.Adj a c ∧ G.Adj c b

/-- 三角形中两个不同顶点之外恰有第三个顶点。 -/
theorem tri_third {s : Finset V} (h : IsTri G s) {x y : V}
    (hx : x ∈ s) (hy : y ∈ s) (hxy : x ≠ y) :
    ∃ z, z ≠ x ∧ z ≠ y ∧ s = {x, y, z} := by
  have hcard : (s.erase x).card = 2 := by
    rw [Finset.card_erase_of_mem hx, h.1]
  obtain ⟨z, hz, hzy⟩ : ∃ z ∈ s.erase x, z ≠ y := by
    by_contra h
    push Not at h
    have hsub : s.erase x ⊆ {y} := fun w hw ↦ by simp [h w hw]
    have := Finset.card_le_card hsub
    simp at this
    omega
  rw [Finset.mem_erase] at hz
  refine ⟨z, hz.1, hzy, ?_⟩
  symm
  apply Finset.eq_of_subset_of_card_le _
    (by rw [h.1, Finset.card_insert_of_notMem (by simp [hxy, Ne.symm hz.1]),
      Finset.card_pair (Ne.symm hzy)])
  intro w hw
  have hw : w = x ∨ w = y ∨ w = z := by simpa using hw
  rcases hw with rfl | rfl | rfl
  · exact hx
  · exact hy
  · exact hz.2

/-- 边块含两个不同顶点时，该块就是这两点，且两点无公共邻居。 -/
theorem edgeBlock_eq_of_mem_mem {s : Finset V} {a b x y : V}
    (hs : s = {a, b}) (hno : ¬ ∃ c, G.Adj a c ∧ G.Adj c b)
    (hx : x ∈ s) (hy : y ∈ s) (hxy : x ≠ y) :
    s = {x, y} ∧ ¬ ∃ c, G.Adj x c ∧ G.Adj c y := by
  subst hs
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact absurd rfl hxy
  · exact ⟨rfl, hno⟩
  · exact ⟨Finset.pair_comm _ _, fun ⟨c, h1, h2⟩ ↦ hno ⟨c, h2.symm, h1.symm⟩⟩
  · exact absurd rfl hxy

/-- 核心步（原文：共边两三角形之并含四圈）：无四圈时，
含同两个不同顶点的两个三角形必相等。 -/
theorem tri_eq_of_mem_mem (hG : No4 G) {s t : Finset V}
    (hs : IsTri G s) (ht : IsTri G t) {x y : V}
    (hxs : x ∈ s) (hys : y ∈ s) (hxt : x ∈ t) (hyt : y ∈ t) (hxy : x ≠ y) :
    s = t := by
  obtain ⟨z, hzx, hzy, rfl⟩ := tri_third hs hxs hys hxy
  obtain ⟨w, hwx, hwy, rfl⟩ := tri_third ht hxt hyt hxy
  -- 若第三顶点不同，z-x-w-y-z 是四圈，与假设矛盾。
  have hzw : z = w := by
    by_contra hne
    exact hG z x w y hzx (fun h ↦ hne h) hzy
      (Ne.symm hwx) hxy hwy
      (hs.2 z (by simp) x (by simp) hzx)
      (ht.2 x (by simp) w (by simp) (Ne.symm hwx))
      (ht.2 w (by simp) y (by simp) hwy)
      (hs.2 y (by simp) z (by simp) (Ne.symm hzy))
  rw [hzw]

/-- 每条边恰属一个块。 -/
theorem edge_unique_block (hG : No4 G) {a b : V} (hab : G.Adj a b) :
    ∃! s, IsBlock G s ∧ a ∈ s ∧ b ∈ s := by
  have hne : a ≠ b := hab.ne
  by_cases hc : ∃ c, G.Adj a c ∧ G.Adj c b
  · -- 边在三角形 {a,b,c} 中；该三角形即唯一块。
    obtain ⟨c, hac, hcb⟩ := hc
    have hca : c ≠ a := hac.symm.ne
    have hcb' : c ≠ b := hcb.ne
    have htri : IsTri G {a, b, c} := by
      refine ⟨by rw [Finset.card_insert_of_notMem (by simp [hne, Ne.symm hca]),
        Finset.card_pair (Ne.symm hcb')], ?_⟩
      intro x hx y hy hxy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact absurd rfl hxy
      · exact hab
      · exact hac
      · exact hab.symm
      · exact absurd rfl hxy
      · exact hcb.symm
      · exact hac.symm
      · exact hcb
      · exact absurd rfl hxy
    refine ⟨{a, b, c}, ⟨Or.inl htri, by simp, by simp⟩, ?_⟩
    rintro s ⟨hs | ⟨x, y, -, rfl, hno⟩, ha, hb⟩
    · exact tri_eq_of_mem_mem hG hs htri ha hb (by simp) (by simp) hne
    · -- 边块含 a、b 将与 c 为公共邻居矛盾。
      exact absurd ⟨c, hac, hcb⟩ (edgeBlock_eq_of_mem_mem rfl hno ha hb hne).2
  · -- 边不在任何三角形中；{a,b} 本身即唯一块。
    refine ⟨{a, b}, ⟨Or.inr ⟨a, b, hab, rfl, hc⟩, by simp, by simp⟩, ?_⟩
    rintro s ⟨hs | ⟨x, y, -, rfl, hno⟩, ha, hb⟩
    · obtain ⟨z, hza, hzb, hsz⟩ := tri_third hs ha hb hne
      have hz : z ∈ s := by rw [hsz]; simp
      exact absurd ⟨z, hs.2 a ha z hz (Ne.symm hza), hs.2 z hz b hb hzb⟩ hc
    · exact (edgeBlock_eq_of_mem_mem rfl hno ha hb hne).1

/-- 两不同块交至多一点。 -/
theorem block_inter_card_le_one (hG : No4 G) {s t : Finset V}
    (hs : IsBlock G s) (ht : IsBlock G t) (hne : s ≠ t) :
    (s ∩ t).card ≤ 1 := by
  by_contra h
  obtain ⟨x, y, hx, hy, hxy⟩ := Finset.one_lt_card_iff.mp (Nat.lt_of_not_le h)
  rw [Finset.mem_inter] at hx hy
  -- 交中两不同点 x、y：按两块类型逐一导出 s = t 或公共邻居矛盾。
  rcases hs with hs | ⟨a, b, -, rfl, hno⟩ <;> rcases ht with ht | ⟨c, d, -, rfl, hno'⟩
  · exact hne (tri_eq_of_mem_mem hG hs ht hx.1 hy.1 hx.2 hy.2 hxy)
  · obtain ⟨z, hzx, hzy, hsz⟩ := tri_third hs hx.1 hy.1 hxy
    have hz : z ∈ s := by rw [hsz]; simp
    exact (edgeBlock_eq_of_mem_mem rfl hno' hx.2 hy.2 hxy).2
      ⟨z, hs.2 x hx.1 z hz (Ne.symm hzx), hs.2 z hz y hy.1 hzy⟩
  · obtain ⟨z, hzx, hzy, htz⟩ := tri_third ht hx.2 hy.2 hxy
    have hz : z ∈ t := by rw [htz]; simp
    exact (edgeBlock_eq_of_mem_mem rfl hno hx.1 hy.1 hxy).2
      ⟨z, ht.2 x hx.2 z hz (Ne.symm hzx), ht.2 z hz y hy.2 hzy⟩
  · exact hne ((edgeBlock_eq_of_mem_mem rfl hno hx.1 hy.1 hxy).1.trans
      (edgeBlock_eq_of_mem_mem rfl hno' hx.2 hy.2 hxy).1.symm)

end Blk
