/-
形式化范围：isometric-universal-graphs 单元 TwoOuterplanarComplexity.md 的
hub 嵌入抽象等价。原文把 3-PARTITION 实例 (a₁,…,a_{3m}, b)（b/4<aᵢ<b/2、
Σaᵢ=mb）做成两图：A 为路森林 ⊔ᵢ P_{aᵢ−1} 加一个与所有点相邻的 hub，
B 为 m 条 P_{b−1} 加 hub；K=|B| 使公共 isometric host 问题等价于 A 诱导
嵌入 B。本文件形式化其组合核心：

  iu_emb_iff_sol：A 有到 B 的诱导嵌入 ⟺ 存在指派 g 把 3m 个物品分入 m 个
  箱、每箱物品和恰为 b 且恰含 3 个物品（即 3-PARTITION 有解）。

正向按原文路线：hub 度数论证的抽象版（三个不同物品分量的点两两不相邻，
迫使 hub 映到 hub）、每条物品路落入单个箱、箱内像两两不相邻故需分隔点
计数 Σ(aᵢ−1)+(|I|−1)≤b−1 即 Σaᵢ≤b、总量 mb 迫使每箱恰 b、严格界迫使
每箱恰 3 个。反向按原文：每箱内物品路依次放成连续段、段间留一分隔点。

未做：外平面性与 pathwidth≤2、直径二时诱导嵌入即 isometric、K=|B| 的
host 化约、NP 成员资格与强 NP 完全性引用。
-/
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Choose

open Finset

/-- hub 加路森林的顶点：`none` 为 hub，`some ⟨i, x⟩` 为第 `i` 条路的第 `x` 点。 -/
abbrev iu_Vtx (n : ℕ) (len : Fin n → ℕ) := Option (Σ i, Fin (len i))

/-- 邻接：hub 与所有路点相邻；路点相邻当且仅当同路且位置相差 1。 -/
def iu_Adj {n : ℕ} {len : Fin n → ℕ} : iu_Vtx n len → iu_Vtx n len → Prop
  | none, none => False
  | none, some _ => True
  | some _, none => True
  | some ⟨i, x⟩, some ⟨j, y⟩ => i = j ∧ (x.1 + 1 = y.1 ∨ y.1 + 1 = x.1)

/-- 分量编号（hub 记 0），仅作提取工具。 -/
def iu_comp {n : ℕ} {len : Fin n → ℕ} : iu_Vtx n len → ℕ
  | none => 0
  | some ⟨i, _⟩ => i.1

/-- 路内位置（hub 记 0），仅作提取工具。 -/
def iu_pos {n : ℕ} {len : Fin n → ℕ} : iu_Vtx n len → ℕ
  | none => 0
  | some ⟨_, x⟩ => x.1

/-- 诱导嵌入：单射且邻接双向保持。 -/
structure iu_Emb {n n' : ℕ} {len : Fin n → ℕ} {len' : Fin n' → ℕ} where
  f : iu_Vtx n len → iu_Vtx n' len'
  inj : Function.Injective f
  adj : ∀ x y, iu_Adj x y ↔ iu_Adj (f x) (f y)

variable {m b : ℕ} {a : Fin (3 * m) → ℕ}

/-- 3-PARTITION 有解：指派 `g` 使每箱物品和为 `b` 且恰含 3 个物品。 -/
def iu_Sol (m b : ℕ) (a : Fin (3 * m) → ℕ) : Prop :=
  ∃ g : Fin (3 * m) → Fin m, ∀ j,
    (∑ i ∈ univ.filter (fun i => g i = j), a i) = b ∧
    (univ.filter (fun i => g i = j)).card = 3

/-- 箱和为 `b` 时严格界 `b/4 < aᵢ < b/2` 迫使箱内恰 3 个物品。 -/
theorem iu_card_eq_three {I : Finset (Fin (3 * m))} (hm : 0 < m)
    (ha : ∀ i, 2 ≤ a i) (hlt : ∀ i, 2 * a i < b) (hgt : ∀ i, b < 4 * a i)
    (hs : ∑ i ∈ I, a i = b) : I.card = 3 := by
  have hb : 0 < b := by
    have h1 := ha ⟨0, by omega⟩; have h2 := hlt ⟨0, by omega⟩; omega
  have hne : I.Nonempty := by
    rcases I.eq_empty_or_nonempty with rfl | h
    · rw [Finset.sum_empty] at hs; exact absurd hs (by omega)
    · exact h
  have h1 : I.card * b < 4 * b := by
    have h := Finset.sum_lt_sum_of_nonempty hne (fun i _ => hgt i)
    simp [Finset.sum_const, ← Finset.mul_sum, hs] at h
    omega
  have h2 : 2 * b < I.card * b := by
    have h := Finset.sum_lt_sum_of_nonempty hne (fun i _ => hlt i)
    simp [Finset.sum_const, ← Finset.mul_sum, hs] at h
    omega
  have := (Nat.mul_lt_mul_right hb).mp h1
  have := (Nat.mul_lt_mul_right hb).mp h2
  omega

/-- 正向：诱导嵌入给出 3-PARTITION 的解（原文 hub 论证与分隔点计数）。 -/
theorem iu_emb_imp_sol (hm : 0 < m) (ha : ∀ i, 2 ≤ a i)
    (hlt : ∀ i, 2 * a i < b) (hgt : ∀ i, b < 4 * a i)
    (hsum : ∑ i, a i = m * b)
    (e : iu_Emb (n := 3 * m) (n' := m) (len := fun i => a i - 1) (len' := fun _ => b - 1)) :
    iu_Sol m b a := by
  have hb : 4 < b := by
    have h1 := ha ⟨0, by omega⟩; have h2 := hlt ⟨0, by omega⟩; omega
  -- 第一步：hub 映到 hub。否则三个不同分量的点两两不相邻、
  -- 却都与 hub 的像相邻，而非 hub 点的邻居至多容纳两个两两不相邻点。
  have hhub : e.f none = none := by
    by_contra hne
    obtain ⟨⟨j, t⟩, ht⟩ := Option.ne_none_iff_exists'.mp hne
    -- 三个物品分量的首点
    set idx : Fin 3 → Fin (3 * m) := fun k => ⟨k.1, Nat.lt_of_lt_of_le k.2 (by omega)⟩ with hidx
    set x : Fin 3 → iu_Vtx (3 * m) (fun i => a i - 1) :=
      fun k => some ⟨idx k, ⟨0, by have := ha (idx k); show 0 < a (idx k) - 1; omega⟩⟩ with hx
    have hx_inj : Function.Injective x := by
      intro k l h
      have := congrArg iu_comp h
      simp [hx, hidx, iu_comp] at this
      exact Fin.ext this
    have hy_inj : Function.Injective (fun k => e.f (x k)) := e.inj.comp hx_inj
    have hnonadj : ∀ k l : Fin 3, k ≠ l → ¬ iu_Adj (e.f (x k)) (e.f (x l)) := by
      intro k l hkl h
      rw [← e.adj] at h
      simp only [hx, iu_Adj] at h
      exact hkl (Fin.ext (by have := congrArg Fin.val h.1; simpa [hidx] using this))
    have hadj : ∀ k, iu_Adj (some ⟨j, t⟩) (e.f (x k)) := by
      intro k
      rw [← ht, ← e.adj]
      trivial
    -- 像都不是 hub：否则与另一像相邻， 与两两不相邻矛盾
    have hsome : ∀ k, ∃ s : Fin (b - 1), e.f (x k) = some ⟨j, s⟩ := by
      intro k
      obtain ⟨l, hl⟩ := exists_ne k
      have hne' : e.f (x k) ≠ none := by
        intro hk
        have hl' : e.f (x l) ≠ none := fun hl'' =>
          hl (hy_inj (by show e.f (x l) = e.f (x k); rw [hk, hl'']))
        obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp hl'
        exact hnonadj k l (Ne.symm hl) (by rw [hk, hv]; trivial)
      obtain ⟨⟨j', s⟩, hs⟩ := Option.ne_none_iff_exists'.mp hne'
      have hadj_k := hadj k
      rw [hs] at hadj_k
      exact ⟨s, by rw [hs, ← hadj_k.1]⟩
    choose s hs using hsome
    -- 三个位置都落在 {t−1, t+1}，鸽巢给出两像相等，矛盾
    have hpos : ∀ k, (s k).1 = t.1 - 1 ∨ (s k).1 = t.1 + 1 := by
      intro k
      have h := hadj k
      rw [hs k] at h
      rcases h.2 with h | h <;> omega
    obtain ⟨k, -, l, -, hkl, hEq⟩ :=
      Finset.exists_ne_map_eq_of_card_lt_of_maps_to
        (s := (univ : Finset (Fin 3))) (t := {t.1 - 1, t.1 + 1})
        (f := fun k => (s k).1)
        (by simp)
        (by intro k _; simp [hpos k])
    exact hkl (hy_inj (by show e.f (x k) = e.f (x l); rw [hs k, hs l, Fin.ext hEq]))
  -- 第二步：每条物品路落入单个箱。先取首点的箱，再沿路归纳。
  have hne_none : ∀ v : Σ i, Fin (a i - 1), e.f (some v) ≠ none := by
    intro v hv
    have := e.inj (by rw [hv, hhub] : e.f (some v) = e.f none)
    simp at this
  have hfirst : ∀ i, ∃ (j : Fin m) (s : Fin (b - 1)),
      e.f (some ⟨i, ⟨0, by have := ha i; show 0 < a i - 1; omega⟩⟩) = some ⟨j, s⟩ := by
    intro i
    obtain ⟨⟨j, s⟩, hs⟩ := Option.ne_none_iff_exists'.mp (hne_none _)
    exact ⟨j, s, hs⟩
  choose g s0 hs0 using hfirst
  have hpath : ∀ i (x : Fin (a i - 1)), ∃ s : Fin (b - 1),
      e.f (some ⟨i, x⟩) = some ⟨g i, s⟩ := by
    intro i x
    have key : ∀ t (h : t < a i - 1), ∃ s : Fin (b - 1),
        e.f (some ⟨i, ⟨t, h⟩⟩) = some ⟨g i, s⟩ := by
      intro t
      induction t with
      | zero => intro h; exact ⟨s0 i, by simpa using hs0 i⟩
      | succ t ih =>
        intro h
        obtain ⟨s, hs⟩ := ih (by show t < a i - 1; omega)
        obtain ⟨⟨j', s'⟩, hs'⟩ :=
          Option.ne_none_iff_exists'.mp (hne_none ⟨i, ⟨t + 1, h⟩⟩)
        have hadj : iu_Adj (e.f (some ⟨i, ⟨t, by show t < a i - 1; omega⟩⟩))
            (e.f (some ⟨i, ⟨t + 1, h⟩⟩)) := by
          rw [← e.adj]; exact ⟨rfl, Or.inl rfl⟩
        rw [hs, hs'] at hadj
        exact ⟨s', by rw [hs', hadj.1]⟩
    obtain ⟨s, hs⟩ := key x.1 x.2
    exact ⟨s, by simpa using hs⟩
  choose p hp using hpath
  -- 位置的单射性与跨物品不相邻
  have hp_inj : ∀ i, Function.Injective (p i) := by
    intro i x y h
    have h' : e.f (some ⟨i, x⟩) = e.f (some ⟨i, y⟩) := by rw [hp, hp, h]
    have := congrArg iu_pos (e.inj h')
    exact Fin.ext (by simpa [iu_pos] using this)
  have hcross : ∀ i k, i ≠ k → g i = g k → ∀ x y,
      (p i x).1 ≠ (p k y).1 ∧
      ¬ ((p i x).1 + 1 = (p k y).1 ∨ (p k y).1 + 1 = (p i x).1) := by
    intro i k hik hg x y
    constructor
    · intro hval
      have h' : e.f (some ⟨i, x⟩) = e.f (some ⟨k, y⟩) := by
        rw [hp, hp, hg]; congr 2; exact Fin.ext hval
      have := congrArg iu_comp (e.inj h')
      exact hik (Fin.ext (by simpa [iu_comp] using this))
    · intro hadj
      have h : iu_Adj (e.f (some ⟨i, x⟩)) (e.f (some ⟨k, y⟩)) := by
        rw [hp, hp]; exact ⟨hg, hadj⟩
      rw [← e.adj] at h
      exact hik h.1
  -- 第三步：每箱物品和 ≤ b（分隔点计数）
  have hbin : ∀ j, ∑ i ∈ univ.filter (fun i => g i = j), a i ≤ b := by
    intro j
    set I := univ.filter (fun i => g i = j) with hI
    have hgI : ∀ i ∈ I, g i = j := fun i hi => (Finset.mem_filter.mp hi).2
    -- 箱内被占位置集 S
    set S := I.biUnion (fun i => univ.image (fun x => (p i x).1)) with hS
    have hScard : S.card = ∑ i ∈ I, (a i - 1) := by
      rw [hS, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.card_image_of_injective _ (fun x y h =>
          hp_inj i (Fin.ext h)), Finset.card_univ, Fintype.card_fin]
      · intro i hi k hk hik
        rw [Function.onFun, Finset.disjoint_left]
        intro z hz1 hz2
        obtain ⟨x, -, hx⟩ := Finset.mem_image.mp hz1
        obtain ⟨y, -, hy⟩ := Finset.mem_image.mp hz2
        exact (hcross i k hik (by rw [hgI i hi, hgI k hk]) x y).1 (hx.trans hy.symm)
    -- 每物品像的最大位置 M i
    have hne_img : ∀ i, (univ.image (fun x => (p i x).1)).Nonempty := fun i =>
      Finset.Nonempty.image ⟨⟨0, by have := ha i; show 0 < a i - 1; omega⟩,
        Finset.mem_univ _⟩ _
    set M : Fin (3 * m) → ℕ := fun i =>
      (univ.image (fun x => (p i x).1)).max' (hne_img i) with hM
    have hM_mem : ∀ i, ∃ x, (p i x).1 = M i := by
      intro i
      have h := Finset.max'_mem (univ.image (fun x => (p i x).1)) (hne_img i)
      obtain ⟨x, -, hx⟩ := Finset.mem_image.mp h
      exact ⟨x, hx⟩
    have hM_le : ∀ i x, (p i x).1 ≤ M i := by
      intro i x
      show (p i x).1 ≤ (univ.image (fun x => (p i x).1)).max' _
      exact Finset.le_max' _ ((p i x).1) (Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩)
    have hM_lt : ∀ i, M i < b - 1 := by
      intro i; obtain ⟨x, hx⟩ := hM_mem i; rw [← hx]; exact (p i x).2
    have hM_inj : ∀ i ∈ I, ∀ k ∈ I, M i = M k → i = k := by
      intro i hi k hk h
      by_contra hik
      obtain ⟨x, hx⟩ := hM_mem i; obtain ⟨y, hy⟩ := hM_mem k
      exact (hcross i k hik (by rw [hgI i hi, hgI k hk]) x y).1 (by rw [hx, hy, h])
    -- 分隔点集 T：各 M i + 1（未越界者），与 S 不交
    set T := (I.filter (fun i => M i + 1 < b - 1)).image (fun i => M i + 1) with hT
    have hTcard : T.card = (I.filter (fun i => M i + 1 < b - 1)).card := by
      rw [hT, Finset.card_image_of_injOn]
      intro i hi k hk h
      have h' : M i + 1 = M k + 1 := h
      exact hM_inj i (Finset.mem_filter.mp hi).1 k (Finset.mem_filter.mp hk).1
        (by omega)
    have hIcard : I.card ≤ T.card + 1 := by
      have hle : (I.filter (fun i => ¬ M i + 1 < b - 1)).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro i hi k hk
        have hi' := Finset.mem_filter.mp hi; have hk' := Finset.mem_filter.mp hk
        have h1 := hM_lt i; have h2 := hM_lt k
        exact hM_inj i hi'.1 k hk'.1 (by omega)
      have h := Finset.card_filter_add_card_filter_not
        (s := I) (p := fun i => M i + 1 < b - 1)
      omega
    have hdisj : Disjoint S T := by
      rw [Finset.disjoint_left]
      intro z hzS hzT
      obtain ⟨i, hi, hzS'⟩ := Finset.mem_biUnion.mp hzS
      obtain ⟨x, -, hz⟩ := Finset.mem_image.mp hzS'
      obtain ⟨k, hk, hz'⟩ := Finset.mem_image.mp hzT
      have hkI : k ∈ I := (Finset.mem_filter.mp hk).1
      by_cases hik : i = k
      · subst hik; have := hM_le i x; omega
      · obtain ⟨y, hy⟩ := hM_mem k
        exact (hcross i k hik (by rw [hgI i hi, hgI k hkI]) x y).2
          (Or.inr (by omega))
    have hsub : S ∪ T ⊆ Finset.range (b - 1) := by
      intro z hz
      rw [Finset.mem_range]
      rcases Finset.mem_union.mp hz with hz | hz
      · obtain ⟨i, -, hz'⟩ := Finset.mem_biUnion.mp hz
        obtain ⟨x, -, hz⟩ := Finset.mem_image.mp hz'
        rw [← hz]; exact (p i x).2
      · obtain ⟨k, hk, hz⟩ := Finset.mem_image.mp hz
        rw [← hz]; exact (Finset.mem_filter.mp hk).2
    have hST : S.card + T.card ≤ b - 1 := by
      have h := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_range] at h
      exact h
    have hsumI : ∑ i ∈ I, a i = (∑ i ∈ I, (a i - 1)) + I.card := by
      rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by have := ha i; omega
    omega
  -- 第四步：总量 mb 迫使每箱恰 b，再由严格界得每箱恰 3 个
  have hfib_eq : ∀ j, ∑ i ∈ univ.filter (fun i => g i = j), a i = b := by
    have htot : ∑ j, ∑ i ∈ univ.filter (fun i => g i = j), a i = m * b := by
      rw [Finset.sum_fiberwise_of_maps_to (fun i _ => Finset.mem_univ (g i))]
      exact hsum
    have hle : ∀ j ∈ (univ : Finset (Fin m)),
        (∑ i ∈ univ.filter (fun i => g i = j), a i) ≤ b := fun j _ => hbin j
    have heq : (∑ j, ∑ i ∈ univ.filter (fun i => g i = j), a i) = ∑ _j : Fin m, b := by
      rw [htot]; simp [Finset.sum_const, Finset.card_univ]
    exact fun j => (Finset.sum_eq_sum_iff_of_le hle).mp heq j (Finset.mem_univ j)
  exact ⟨g, fun j => ⟨hfib_eq j, iu_card_eq_three hm ha hlt hgt (hfib_eq j)⟩⟩

/-- 物品 `i` 在箱内的段起点：同箱排在它之前的物品各占 `a k`（段长加一分隔点）。 -/
def iu_off (a : Fin (3 * m) → ℕ) (g : Fin (3 * m) → Fin m) (i : Fin (3 * m)) : ℕ :=
  ∑ k ∈ univ.filter (fun k => g k = g i ∧ k < i), a k

/-- 同箱中 `i < k` 时 `k` 的段起点至少越过 `i` 的整段加分隔点。 -/
theorem iu_off_add_le_of_lt {g : Fin (3 * m) → Fin m} {i k : Fin (3 * m)}
    (hik : i < k) (hg : g i = g k) : iu_off a g i + a i ≤ iu_off a g k := by
  have hsub : insert i (univ.filter (fun x => g x = g i ∧ x < i)) ⊆
      univ.filter (fun x => g x = g k ∧ x < k) := by
    intro x hx
    rw [Finset.mem_filter]
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ⟨Finset.mem_univ x, hg, hik⟩
    · have hx' := (Finset.mem_filter.mp hx).2
      exact ⟨Finset.mem_univ x, by rw [hx'.1, hg], lt_trans hx'.2 hik⟩
  have h := Finset.sum_le_sum_of_subset_of_nonneg (f := a) hsub (fun x _ _ => Nat.zero_le _)
  rw [Finset.sum_insert (by simp)] at h
  unfold iu_off
  omega

/-- 段起点加物品大小不超过箱和 `b`。 -/
theorem iu_off_add_le {g : Fin (3 * m) → Fin m} {i : Fin (3 * m)}
    (hfib : ∀ j, ∑ x ∈ univ.filter (fun x => g x = j), a x = b) :
    iu_off a g i + a i ≤ b := by
  have hsub : insert i (univ.filter (fun x => g x = g i ∧ x < i)) ⊆
      univ.filter (fun x => g x = g i) := by
    intro x hx
    rw [Finset.mem_filter]
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ⟨Finset.mem_univ x, rfl⟩
    · exact ⟨Finset.mem_univ x, (Finset.mem_filter.mp hx).2.1⟩
  have h := Finset.sum_le_sum_of_subset_of_nonneg (f := a) hsub (fun x _ _ => Nat.zero_le _)
  rw [Finset.sum_insert (by simp), hfib (g i)] at h
  unfold iu_off
  omega

/-- 反向：3-PARTITION 的解给出诱导嵌入（箱内连续段加分隔点）。 -/
theorem iu_sol_imp_emb (ha : ∀ i, 2 ≤ a i) (hlt : ∀ i, 2 * a i < b)
    (hm : 0 < m) (hsol : iu_Sol m b a) :
    Nonempty (iu_Emb (n := 3 * m) (n' := m) (len := fun i => a i - 1) (len' := fun _ => b - 1)) := by
  obtain ⟨g, hg⟩ := hsol
  have hb : 4 < b := by
    have h1 := ha ⟨0, by omega⟩; have h2 := hlt ⟨0, by omega⟩; omega
  have hfib : ∀ j, ∑ x ∈ univ.filter (fun x => g x = j), a x = b :=
    fun j => (hg j).1
  have hbound : ∀ i (x : Fin (a i - 1)), iu_off a g i + x.1 < b - 1 := by
    intro i x
    have h1 := iu_off_add_le (a := a) hfib (i := i)
    have h2 := ha i; have h3 := x.2
    omega
  refine ⟨⟨fun v => match v with
    | none => none
    | some ⟨i, x⟩ => some ⟨g i, ⟨iu_off a g i + x.1, hbound i x⟩⟩, ?_, ?_⟩⟩
  · -- 单射：同箱段互不重叠
    rintro (_ | ⟨i, x⟩) (_ | ⟨k, y⟩) h
    · rfl
    · simp at h
    · simp at h
    · have hg' : g i = g k := Fin.ext (by
        have := congrArg iu_comp h; simpa [iu_comp] using this)
      have hpos : iu_off a g i + x.1 = iu_off a g k + y.1 := by
        have := congrArg iu_pos h; simpa [iu_pos] using this
      have hik : i = k := by
        rcases lt_trichotomy i k with hlt' | heq | hgt'
        · have h1 := iu_off_add_le_of_lt (a := a) hlt' hg'
          have h2 : x.1 < a i - 1 := x.2; have h3 := ha i; omega
        · exact heq
        · have h1 := iu_off_add_le_of_lt (a := a) hgt' hg'.symm
          have h2 : y.1 < a k - 1 := y.2; have h3 := ha k; omega
      subst hik
      have : x = y := Fin.ext (by omega)
      subst this; rfl
  · -- 邻接保持：同物品相邻点映为相邻点；不同物品段间至少隔一分隔点
    rintro (_ | ⟨i, x⟩) (_ | ⟨k, y⟩)
    · exact Iff.rfl
    · exact ⟨fun _ => trivial, fun _ => trivial⟩
    · exact ⟨fun _ => trivial, fun _ => trivial⟩
    · constructor
      · rintro ⟨rfl, hadj⟩
        refine ⟨rfl, ?_⟩
        show (iu_off a g i + x.1) + 1 = iu_off a g i + y.1 ∨
          (iu_off a g i + y.1) + 1 = iu_off a g i + x.1
        rcases hadj with h | h <;> omega
      · rintro ⟨hg', hadj⟩
        have hadj' : (iu_off a g i + x.1) + 1 = iu_off a g k + y.1 ∨
            (iu_off a g k + y.1) + 1 = iu_off a g i + x.1 := hadj
        have hik : i = k := by
          rcases lt_trichotomy i k with hlt' | heq | hgt'
          · have h1 := iu_off_add_le_of_lt (a := a) hlt' hg'
            have h2 : x.1 < a i - 1 := x.2; have h3 := ha i
            rcases hadj' with h | h <;> omega
          · exact heq
          · have h1 := iu_off_add_le_of_lt (a := a) hgt' hg'.symm
            have h2 : y.1 < a k - 1 := y.2; have h3 := ha k
            rcases hadj' with h | h <;> omega
        subst hik
        exact ⟨rfl, by rcases hadj' with h | h <;> omega⟩

/-- 主定理：hub 路森林 A 诱导嵌入 B ⟺ 3-PARTITION 有解。 -/
theorem iu_emb_iff_sol (hm : 0 < m) (ha : ∀ i, 2 ≤ a i)
    (hlt : ∀ i, 2 * a i < b) (hgt : ∀ i, b < 4 * a i)
    (hsum : ∑ i, a i = m * b) :
    Nonempty (iu_Emb (n := 3 * m) (n' := m) (len := fun i => a i - 1) (len' := fun _ => b - 1)) ↔
    iu_Sol m b a :=
  ⟨fun ⟨e⟩ => iu_emb_imp_sol hm ha hlt hgt hsum e,
   fun h => iu_sol_imp_emb ha hlt hm h⟩
