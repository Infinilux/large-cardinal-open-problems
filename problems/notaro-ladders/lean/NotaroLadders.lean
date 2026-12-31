/-
小题狂做 problems/notaro-ladders §1 命题形式化。

原文：LocalExtraction.md §1。陈述：lower finite、breadth ≤ n、
join-semidistributive 的格中，每元至多 n 个下覆盖（即自身为 n-ladder）。
原文路线：固定 x 与下覆盖集 Y；对 y ∈ Y，集合 A_y = {a ≤ x : y ∨ a = x}
非空有限，join-semidistributivity 使其对二元 meet 封闭，故有最小元 a_y；
a_y ≰ y，而 z ∈ Y∖{y} 时 a_y ≤ z 且 a_z ≤ y；全体 a_y 的 join 为 x 且
不可约（去掉 a_y 后 join ≤ y < x），a_y 两两不同，故 |Y| ≤ n。

编码说明：lower finite 取 ∀ x, (Set.Iic x).Finite；breadth ≤ n 取
「任一非空有限集的 join 可由至多 n 个元素实现」；下覆盖即 CovBy。
未做：§2 相对扩张判据、§3–§5 障碍构造、§6 上半模计数、§7–§8。
-/
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Set.Card
import Mathlib.Order.Cover

open Finset

namespace Nl

variable {α : Type*} [Lattice α]

/-- breadth ≤ n：任一非空有限集的 join 由至多 n 个元素实现。 -/
def nl_breadth_le (n : ℕ) : Prop :=
  ∀ s : Finset α, ∀ hs : s.Nonempty,
    ∃ t ⊆ s, ∃ ht : t.Nonempty, t.card ≤ n ∧ t.sup' ht id = s.sup' hs id

/-- join-semidistributivity：y ∨ a = y ∨ b ⟹ y ∨ (a ∧ b) = y ∨ a。 -/
def nl_join_semidist : Prop :=
  ∀ y a b : α, y ⊔ a = y ⊔ b → y ⊔ (a ⊓ b) = y ⊔ a

/-- 核心一步：下覆盖 y 的 join 见证集 A_y 有最小元。
    A_y 对二元 meet 封闭（semidistributivity），有限非空故全体 meet 即最小元。 -/
theorem nl_exists_least_witness (hfin : ∀ x : α, (Set.Iic x).Finite)
    (hsd : nl_join_semidist (α := α)) {x y : α} (hy : y ⋖ x) :
    ∃ a, a ≤ x ∧ y ⊔ a = x ∧ ∀ b, b ≤ x → y ⊔ b = x → a ≤ b := by
  classical
  -- A_y：↓x 中与 y 的 join 达到 x 的元素
  set A := (hfin x).toFinset.filter (fun a => y ⊔ a = x) with hA
  have hxA : x ∈ A := by
    simp [hA, sup_eq_right.mpr hy.le]
  refine ⟨A.inf' ⟨x, hxA⟩ id, ?_, ?_, ?_⟩
  · -- 最小元 ≤ x：inf' 不超过成员 x
    exact inf'_le id hxA
  · -- y ∨ (全体 meet) = x：对 A 归纳，meet 封闭性逐步并入
    have key : ∀ s : Finset α, ∀ hs : s.Nonempty,
        (∀ b ∈ s, y ⊔ b = x) → y ⊔ s.inf' hs id = x := by
      intro s
      induction s using Finset.induction with
      | empty => intro hs; exact absurd hs (by simp)
      | insert a s _ ih =>
        intro _ hmem
        by_cases hs : s.Nonempty
        · rw [inf'_insert hs]
          have h1 : y ⊔ a = x := hmem a (mem_insert_self a s)
          have h2 : y ⊔ s.inf' hs id = x :=
            ih hs fun b hb => hmem b (mem_insert_of_mem hb)
          -- y ∨ (a ∧ rest) = y ∨ a = x，由 semidistributivity
          exact (hsd y a _ (by rw [h1, h2])).trans h1
        · rw [not_nonempty_iff_eq_empty] at hs
          subst hs
          simpa using hmem a (mem_insert_self a ∅)
    exact key A ⟨x, hxA⟩ fun b hb => by
      have := mem_filter.mp hb
      exact this.2
  · -- 最小性：inf' 不超过任一见证
    intro b hbx hb
    have hbA : b ∈ A := by
      rw [hA]
      exact mem_filter.mpr ⟨(Set.Finite.mem_toFinset (hfin x)).mpr hbx, hb⟩
    exact inf'_le id hbA

/-- 主定理（原文 §1 命题）：lower finite、breadth ≤ n、join-semidistributive
    的格中，每元至多 n 个下覆盖。 -/
theorem nl_card_lower_covers_le (hfin : ∀ x : α, (Set.Iic x).Finite)
    (hsd : nl_join_semidist (α := α)) {n : ℕ} (hb : nl_breadth_le (α := α) n)
    (x : α) : {y | y ⋖ x}.ncard ≤ n := by
  classical
  -- Y：x 的下覆盖集（有限）
  set Y := (hfin x).toFinset.filter (· ⋖ x) with hY
  have hYmem : ∀ y, y ∈ Y ↔ y ⋖ x := by
    intro y
    simp only [hY, mem_filter, Set.Finite.mem_toFinset, Set.mem_Iic]
    exact ⟨fun h => h.2, fun h => ⟨h.le, h⟩⟩
  have hcard : {y | y ⋖ x}.ncard = Y.card := by
    have hset : {y | y ⋖ x} = ↑Y := by
      ext y
      simp [hYmem]
    rw [hset]
    simp
  rw [hcard]
  rcases Y.eq_empty_or_nonempty with h | hYne
  · rw [h]; simp
  -- 每 y ∈ Y 取最小见证 a_y
  have hex : ∀ y, ∃ a, y ∈ Y → a ≤ x ∧ y ⊔ a = x ∧
      ∀ b, b ≤ x → y ⊔ b = x → a ≤ b := by
    intro y
    by_cases hy : y ∈ Y
    · obtain ⟨a, h⟩ := nl_exists_least_witness hfin hsd ((hYmem y).mp hy)
      exact ⟨a, fun _ => h⟩
    · exact ⟨x, fun h => absurd h hy⟩
  choose a ha' using hex
  have ha : ∀ y ∈ Y, a y ≤ x ∧ y ⊔ a y = x ∧
      ∀ b, b ≤ x → y ⊔ b = x → a y ≤ b := fun y hy => ha' y hy
  -- a_y ≰ y，否则 y ∨ a_y = y ≠ x
  have hnot : ∀ y ∈ Y, ¬ a y ≤ y := by
    intro y hy hle
    have h := (ha y hy).2.1
    rw [sup_eq_left.mpr hle] at h
    exact ((hYmem y).mp hy).ne h
  -- z ∈ Y、z ≠ y 时 a_y ≤ z：z 本身是 y 的见证（y ∨ z = x）
  have hle : ∀ y ∈ Y, ∀ z ∈ Y, z ≠ y → a y ≤ z := by
    intro y hy z hz hne
    have hy' := (hYmem y).mp hy
    have hz' := (hYmem z).mp hz
    apply (ha y hy).2.2 z hz'.le
    -- y < y ∨ z ≤ x 且 y ⋖ x，故 y ∨ z = x
    have hlt : y < y ⊔ z := by
      refine lt_of_le_of_ne le_sup_left ?_
      intro h
      -- y ∨ z = y ⟹ z ≤ y，与 z ⋖ x、y < x 矛盾（除非 z = y）
      have hzy : z ≤ y := le_sup_right.trans_eq h.symm
      rcases hz'.eq_or_eq hzy hy'.le with h1 | h1
      · exact hne h1.symm
      · exact hy'.ne h1
    rcases hy'.eq_or_eq hlt.le (sup_le hy'.le hz'.le) with h1 | h1
    · exact absurd h1 hlt.ne'
    · exact h1
  -- a 在 Y 上单射：a_y = a_z（y ≠ z）⟹ a_y = a_z ≤ y，矛盾
  have hinj : Set.InjOn a ↑Y := by
    intro y hy z hz h
    by_contra hne
    exact hnot y hy (h ▸ hle z hz y hy hne)
  -- 全体 a_y 的 join 为 x
  set S := Y.image a with hS
  have hSne : S.Nonempty := hYne.image a
  have hsup_le : S.sup' hSne id ≤ x := by
    apply sup'_le
    intro b hb
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hb
    exact (ha y hy).1
  have hsup : S.sup' hSne id = x := by
    by_contra hne
    -- join < x 时，取 ↓x 中 ≥ join 且 < x 的极大元 w，则 w ⋖ x
    set T := (hfin x).toFinset.filter
      (fun w => S.sup' hSne id ≤ w ∧ w ≠ x) with hT
    have hsupT : S.sup' hSne id ∈ T :=
      mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr hsup_le, le_rfl, hne⟩
    -- 有限非空集有极大元（对 T 归纳）
    have hmax : ∀ s : Finset α, s.Nonempty →
        ∃ w ∈ s, ∀ c ∈ s, ¬ w < c := by
      intro s
      induction s using Finset.induction with
      | empty => intro h; exact absurd h (by simp)
      | insert a s _ ih =>
        intro _
        by_cases hs : s.Nonempty
        · obtain ⟨w, hw, hwm⟩ := ih hs
          by_cases hwa : w < a
          · exact ⟨a, mem_insert_self a s, fun c hc hac => by
              rcases mem_insert.mp hc with rfl | hc
              · exact lt_irrefl c hac
              · exact hwm c hc (hwa.trans hac)⟩
          · exact ⟨w, mem_insert_of_mem hw, fun c hc hwc => by
              rcases mem_insert.mp hc with rfl | hc
              · exact hwa hwc
              · exact hwm c hc hwc⟩
        · rw [not_nonempty_iff_eq_empty] at hs
          subst hs
          exact ⟨a, mem_insert_self a ∅, fun c hc hac => by
            simp at hc; subst hc; exact lt_irrefl c hac⟩
    obtain ⟨w, hwT, hwmax⟩ := hmax T ⟨_, hsupT⟩
    have hw := mem_filter.mp hwT
    have hwx : w ≤ x := (Set.Finite.mem_toFinset _).mp hw.1
    have hcov : w ⋖ x := by
      refine ⟨lt_of_le_of_ne hwx hw.2.2, ?_⟩
      intro c hc hcx
      have hcT : c ∈ T := by
        refine mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr hcx.le, ?_, hcx.ne⟩
        exact hw.2.1.trans hc.le
      exact hwmax c hcT hc
    -- a_w ≤ join ≤ w，与 a_w ≰ w 矛盾
    have hwY : w ∈ Y := (hYmem w).mpr hcov
    exact hnot w hwY ((le_sup' id (mem_image.mpr ⟨w, hwY, rfl⟩)).trans hw.2.1)
  -- breadth 给出至多 n 元的子集实现同一 join；不可约性迫使它就是全体
  obtain ⟨t, htS, htne, htcard, htsup⟩ := hb S hSne
  rw [hsup] at htsup
  have ht_eq : t = S := by
    apply Subset.antisymm htS
    intro b hb
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hb
    by_contra hnotmem
    -- 去掉 a_y 后其余 a_z（z ≠ y）都 ≤ y，join ≤ y < x，矛盾
    have : t.sup' htne id ≤ y := by
      apply sup'_le
      intro c hc
      obtain ⟨z, hz, rfl⟩ := mem_image.mp (htS hc)
      by_cases hzy : z = y
      · subst hzy; exact absurd hc hnotmem
      · exact hle z hz y hy (fun h => hzy h.symm)
    rw [htsup] at this
    exact ((hYmem y).mp hy).ne (le_antisymm ((hYmem y).mp hy).le this)
  calc Y.card = S.card := (card_image_of_injOn hinj).symm
    _ = t.card := by rw [ht_eq]
    _ ≤ n := htcard

end Nl
