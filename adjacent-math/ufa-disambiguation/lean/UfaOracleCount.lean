import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-
形式化范围：小题狂做 adjacent-math/ufa-disambiguation 原文 §1 的计数恒等式
「最优 oracle 可达状态数 = 3 + bp(H)」，在原文构造的抽象模型中证明。

原文构造：初始状态 r、每列 j 一个状态 p_j、公共终状态 f；行 i 的字母 a_i
从 r 到邻居列集 S_i，列 j 的字母 b_j 只从 p_j 到 f，字母 t 从 r 到两个终
死状态 g_1、g_2。partition oracle 对每个被查询子集给出一个划分，输出状态
是各划分的块。按原文论证编码为：列状态块是各划分 O(S_i) 的块之并（同一
子集 S_i 只查一次、答案一致，这由 O 是子集的函数保证，原文「相同邻居集的
行取代表行」一步在此自动成立）；r、f 各一个状态；{g_1,g_2} 的划分块数
记为 Og.card，词 t 无歧义当且仅当它合并为一块（引理 ufa_g_cases 说明只有
合并与两单点两种可能，后者给出 t 的两条接受运行）。列侧选择恒无歧义
（a_i b_j 恰有一个块含 p_j）由划分定义直接给出。主定理：无歧义方案的
可达状态数最小值恰为 3 + bp(H)。

未做部分：§2 二进制字母编码与填充层计数、§3 NP 成员资格与 P=NP 推论；
NFA 语言保持与无歧义性的运行语义（原文引用 Cari–Muñoz–Riveros 的模型，
此处只形式化其状态计数）；bp(H) 本身的 NP 完全性（原文引用的经典结果）。
原文假设 H 无孤立点，计数恒等式不需要，按最弱强度不假设。
-/

namespace Ufa

/-- 划分：`P` 的块都是 `T` 的非空子集，且 `T` 中每点恰属一个块。 -/
def ufa_IsPart {α : Type*} [DecidableEq α] (P : Finset (Finset α)) (T : Finset α) :
    Prop :=
  (∀ B ∈ P, B ⊆ T ∧ B.Nonempty) ∧ ∀ j ∈ T, ∃! B, B ∈ P ∧ j ∈ B

variable {R C : Type*} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]
variable (E : R → C → Prop) [DecidableRel E]

/-- 行 `i` 的邻居列集 `S_i`。 -/
def ufa_S (i : R) : Finset C := Finset.univ.filter (E i)

theorem ufa_mem_S {i : R} {j : C} : j ∈ ufa_S E i ↔ E i j := by
  simp [ufa_S]

/-- 边集的双团矩形划分：每矩形行列非空且全是边，每条边恰属一个矩形。 -/
def ufa_IsRectPart (P : Finset (Finset R × Finset C)) : Prop :=
  (∀ k ∈ P, k.1.Nonempty ∧ k.2.Nonempty ∧ ∀ i ∈ k.1, ∀ j ∈ k.2, E i j) ∧
    ∀ i j, E i j → ∃! k, k ∈ P ∧ i ∈ k.1 ∧ j ∈ k.2

/-- 单点矩形给出一个划分，故 `bp` 的定义集非空。 -/
theorem ufa_exists_rectPart : ∃ P, ufa_IsRectPart E P := by
  refine ⟨((Finset.univ ×ˢ Finset.univ).filter (fun p => E p.1 p.2)).image
    (fun p => ({p.1}, {p.2})), ?_, ?_⟩
  · rintro k hk
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product,
      Finset.mem_univ, true_and] at hk
    obtain ⟨⟨i, j⟩, hij, rfl⟩ := hk
    exact ⟨⟨i, Finset.mem_singleton_self i⟩, ⟨j, Finset.mem_singleton_self j⟩,
      by simpa using hij⟩
  · intro i j hij
    refine ⟨({i}, {j}), ⟨by simp [hij], Finset.mem_singleton_self i,
      Finset.mem_singleton_self j⟩, ?_⟩
    rintro k ⟨hk, hi, hj⟩
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product,
      Finset.mem_univ, true_and] at hk
    obtain ⟨⟨i', j'⟩, -, rfl⟩ := hk
    simp only [Finset.mem_singleton] at hi hj
    rw [← hi, ← hj]

instance : DecidablePred (ufa_IsRectPart E) := fun P => by
  unfold ufa_IsRectPart
  refine decidable_of_iff
    ((∀ k ∈ P, k.1.Nonempty ∧ k.2.Nonempty ∧ ∀ i ∈ k.1, ∀ j ∈ k.2, E i j) ∧
      ∀ i j, E i j → (P.filter (fun k => i ∈ k.1 ∧ j ∈ k.2)).card = 1) ?_
  constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨h1, fun i j hij => ?_⟩
  · have hcard := h2 i j hij
    rw [Finset.card_eq_one] at hcard
    obtain ⟨k, hk⟩ := hcard
    have hkmem : k ∈ P.filter (fun k => i ∈ k.1 ∧ j ∈ k.2) := by
      rw [hk]; exact Finset.mem_singleton_self k
    obtain ⟨hkP, hi, hj⟩ := Finset.mem_filter.mp hkmem
    refine ⟨k, ⟨hkP, hi, hj⟩, fun k' hk' => ?_⟩
    have : k' ∈ P.filter (fun k => i ∈ k.1 ∧ j ∈ k.2) :=
      Finset.mem_filter.mpr ⟨hk'.1, hk'.2.1, hk'.2.2⟩
    rw [hk] at this
    exact Finset.mem_singleton.mp this
  · obtain ⟨k, ⟨hkP, hi, hj⟩, hu⟩ := h2 i j hij
    rw [Finset.card_eq_one]
    refine ⟨k, Finset.eq_singleton_iff_unique_mem.mpr
      ⟨Finset.mem_filter.mpr ⟨hkP, hi, hj⟩, fun k' hk' => ?_⟩⟩
    obtain ⟨hk'P, hi', hj'⟩ := Finset.mem_filter.mp hk'
    exact hu k' ⟨hk'P, hi', hj'⟩

/-- `bp(H)`：双团矩形划分的最少矩形数（可计算定义）。 -/
def ufa_bp : ℕ :=
  ((Finset.univ.filter (ufa_IsRectPart E)).image Finset.card).min' (by
    obtain ⟨P, hP⟩ := ufa_exists_rectPart E
    exact Finset.Nonempty.image
      ⟨P, Finset.mem_filter.mpr ⟨Finset.mem_univ P, hP⟩⟩ _)

/-- `bp` 由某个划分达到。 -/
theorem ufa_bp_spec : ∃ P, ufa_IsRectPart E P ∧ P.card = ufa_bp E := by
  have hmem : ufa_bp E ∈
      (Finset.univ.filter (ufa_IsRectPart E)).image Finset.card :=
    Finset.min'_mem _ _
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
  obtain ⟨P, hP, hcard⟩ := hmem
  exact ⟨P, hP, hcard⟩

/-- 任一划分的矩形数不小于 `bp`。 -/
theorem ufa_bp_le {P : Finset (Finset R × Finset C)} (hP : ufa_IsRectPart E P) :
    ufa_bp E ≤ P.card :=
  Finset.min'_le _ _ (Finset.mem_image.mpr
    ⟨P, Finset.mem_filter.mpr ⟨Finset.mem_univ P, hP⟩, rfl⟩)

/-- oracle 方案：对每个列子集给出划分，对 `{g_1, g_2}` 给出划分。 -/
structure ufa_Scheme (C : Type*) [DecidableEq C] where
  /-- 列子集的划分答案。 -/
  O : Finset C → Finset (Finset C)
  /-- `{g_1, g_2}` 的划分答案。 -/
  Og : Finset (Finset (Fin 2))
  hO : ∀ T, ufa_IsPart (O T) T
  hOg : ufa_IsPart Og Finset.univ

/-- 可达状态数：`r`、`f` 两个，`{g_1,g_2}` 的块，以及全部列块。 -/
def ufa_cost (s : ufa_Scheme C) : ℕ :=
  2 + s.Og.card + (Finset.univ.biUnion fun i => s.O (ufa_S E i)).card

/-- `{g_1, g_2}` 的划分只有合并为一块、或两单点两种可能；
后者使词 `t` 有两条接受运行，故无歧义迫使合并。 -/
theorem ufa_g_cases (s : ufa_Scheme C) :
    s.Og.card = 1 ∨ s.Og = {{0}, {1}} := by
  obtain ⟨hsub, huniq⟩ := s.hOg
  obtain ⟨B₀, ⟨hB₀, h0⟩, hu₀⟩ := huniq 0 (Finset.mem_univ 0)
  obtain ⟨B₁, ⟨hB₁, h1⟩, hu₁⟩ := huniq 1 (Finset.mem_univ 1)
  have h01 : ∀ j : Fin 2, j = 0 ∨ j = 1 := by decide
  by_cases h : B₀ = B₁
  · left
    have huniv : B₀ = Finset.univ := by
      apply Finset.eq_univ_of_forall
      intro j
      rcases h01 j with rfl | rfl
      · exact h0
      · rw [h]; exact h1
    have : s.Og = {Finset.univ} := by
      apply Finset.eq_singleton_iff_unique_mem.mpr
      refine ⟨by rw [← huniv]; exact hB₀, fun B hB => ?_⟩
      obtain ⟨j, hj⟩ := (hsub B hB).2
      rcases h01 j with rfl | rfl
      · rw [hu₀ B ⟨hB, hj⟩, huniv]
      · rw [hu₁ B ⟨hB, hj⟩, ← h, huniv]
    rw [this, Finset.card_singleton]
  · right
    have hB₀' : B₀ = {0} := by
      apply Finset.eq_singleton_iff_unique_mem.mpr
      refine ⟨h0, fun j hj => ?_⟩
      rcases h01 j with rfl | rfl
      · rfl
      · exact absurd (hu₁ B₀ ⟨hB₀, hj⟩) h
    have hB₁' : B₁ = {1} := by
      apply Finset.eq_singleton_iff_unique_mem.mpr
      refine ⟨h1, fun j hj => ?_⟩
      rcases h01 j with rfl | rfl
      · exact absurd (hu₀ B₁ ⟨hB₁, hj⟩) (Ne.symm h)
      · rfl
    apply Finset.Subset.antisymm
    · intro B hB
      obtain ⟨j, hj⟩ := (hsub B hB).2
      rcases h01 j with rfl | rfl
      · rw [hu₀ B ⟨hB, hj⟩, hB₀']; simp
      · rw [hu₁ B ⟨hB, hj⟩, hB₁']; simp
    · intro B hB
      simp only [Finset.mem_insert, Finset.mem_singleton] at hB
      rcases hB with rfl | rfl
      · rw [← hB₀']; exact hB₀
      · rw [← hB₁']; exact hB₁

/-- 下界核心：不同列块给出的矩形（使用该块的行集 × 块）划分边集，
故列块数不小于 `bp(H)`。 -/
theorem ufa_bp_le_blocks (s : ufa_Scheme C) :
    ufa_bp E ≤ (Finset.univ.biUnion fun i => s.O (ufa_S E i)).card := by
  set Bl := Finset.univ.biUnion fun i => s.O (ufa_S E i) with hBl
  set rect := Bl.image (fun B => (Finset.univ.filter (fun i => B ∈ s.O (ufa_S E i)), B))
  have hrect : ufa_IsRectPart E rect := by
    constructor
    · rintro k hk
      simp only [rect, Finset.mem_image] at hk
      obtain ⟨B, hB, rfl⟩ := hk
      simp only [hBl, Finset.mem_biUnion, Finset.mem_univ, true_and] at hB
      obtain ⟨i, hi⟩ := hB
      refine ⟨⟨i, by simp [hi]⟩, ((s.hO _).1 B hi).2, ?_⟩
      intro i' hi' j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi'
      exact (ufa_mem_S E).mp (((s.hO _).1 B hi').1 hj)
    · intro i j hij
      obtain ⟨B, ⟨hB, hjB⟩, hu⟩ := (s.hO (ufa_S E i)).2 j ((ufa_mem_S E).mpr hij)
      have hBBl : B ∈ Bl := by
        simp only [hBl, Finset.mem_biUnion, Finset.mem_univ, true_and]
        exact ⟨i, hB⟩
      refine ⟨(Finset.univ.filter (fun i => B ∈ s.O (ufa_S E i)), B),
        ⟨Finset.mem_image.mpr ⟨B, hBBl, rfl⟩, by simp [hB], hjB⟩, ?_⟩
      rintro k ⟨hk, hi, hj⟩
      simp only [rect, Finset.mem_image] at hk
      obtain ⟨B', -, rfl⟩ := hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rw [hu B' ⟨hi, hj⟩]
  exact le_trans (ufa_bp_le E hrect) Finset.card_image_le

/-- 上界：最优双团划分按代表行给出 oracle 方案，列块数不超过 `bp(H)`，
且 `{g_1, g_2}` 合并为一块。 -/
theorem ufa_exists_scheme :
    ∃ s : ufa_Scheme C, s.Og.card = 1 ∧ ufa_cost E s = 3 + ufa_bp E := by
  obtain ⟨P, hP, hcard⟩ := ufa_bp_spec E
  -- 被查询子集 `T = S_i` 取代表行 `i₀`，块为含 `i₀` 的矩形的列集；
  -- 未被查询的子集取单点划分。`O` 只依赖 `T`，答案自动一致。
  set O : Finset C → Finset (Finset C) := fun T =>
    if h : ∃ i, ufa_S E i = T then
      (P.filter (fun k => Classical.choose h ∈ k.1)).image Prod.snd
    else T.image (fun j => {j}) with hOdef
  have hpart : ∀ T, ufa_IsPart (O T) T := by
    intro T
    by_cases h : ∃ i, ufa_S E i = T
    · have hT : ufa_S E (Classical.choose h) = T := Classical.choose_spec h
      rw [hOdef]
      simp only [dite_eq_left h]
      constructor
      · intro B hB
        simp only [Finset.mem_image, Finset.mem_filter] at hB
        obtain ⟨k, ⟨hkP, hkrow⟩, rfl⟩ := hB
        refine ⟨fun j hj => ?_, (hP.1 k hkP).2.1⟩
        rw [← hT]
        exact (ufa_mem_S E).mpr ((hP.1 k hkP).2.2 _ hkrow j hj)
      · intro j hjT
        have hij : E (Classical.choose h) j :=
          (ufa_mem_S E).mp (hT.symm ▸ hjT)
        obtain ⟨k, ⟨hkP, hkrow, hkcol⟩, hu⟩ := hP.2 _ j hij
        refine ⟨k.2, ⟨Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨hkP, hkrow⟩, rfl⟩, hkcol⟩, ?_⟩
        rintro B ⟨hB, hjB⟩
        simp only [Finset.mem_image, Finset.mem_filter] at hB
        obtain ⟨k', ⟨hk'P, hk'row⟩, rfl⟩ := hB
        rw [hu k' ⟨hk'P, hk'row, hjB⟩]
    · rw [hOdef]
      simp only [dite_eq_right h]
      constructor
      · intro B hB
        simp only [Finset.mem_image] at hB
        obtain ⟨j, hjT, rfl⟩ := hB
        exact ⟨Finset.singleton_subset_iff.mpr hjT, ⟨j, Finset.mem_singleton_self j⟩⟩
      · intro j hjT
        refine ⟨{j}, ⟨Finset.mem_image.mpr ⟨j, hjT, rfl⟩,
          Finset.mem_singleton_self j⟩, ?_⟩
        rintro B ⟨hB, hjB⟩
        simp only [Finset.mem_image] at hB
        obtain ⟨j', -, rfl⟩ := hB
        simp only [Finset.mem_singleton] at hjB
        rw [hjB]
  have hOg : ufa_IsPart ({Finset.univ} : Finset (Finset (Fin 2))) Finset.univ := by
    constructor
    · intro B hB
      rw [Finset.mem_singleton] at hB
      exact ⟨hB ▸ Finset.Subset.refl _, ⟨0, by rw [hB]; exact Finset.mem_univ 0⟩⟩
    · intro j _
      refine ⟨Finset.univ, ⟨Finset.mem_singleton_self _, Finset.mem_univ j⟩, ?_⟩
      rintro B ⟨hB, -⟩
      exact Finset.mem_singleton.mp hB
  refine ⟨⟨O, {Finset.univ}, hpart, hOg⟩, Finset.card_singleton _, ?_⟩
  -- 列块都来自最优划分的矩形列集，故块数 ≤ bp；与下界合并得等号。
  have hsub : (Finset.univ.biUnion fun i => O (ufa_S E i)) ⊆ P.image Prod.snd := by
    intro B hB
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at hB
    obtain ⟨i, hi⟩ := hB
    have h : ∃ i', ufa_S E i' = ufa_S E i := ⟨i, rfl⟩
    rw [hOdef] at hi
    simp only [dite_eq_left h, Finset.mem_image, Finset.mem_filter] at hi
    obtain ⟨k, ⟨hkP, -⟩, rfl⟩ := hi
    exact Finset.mem_image.mpr ⟨k, hkP, rfl⟩
  have hle : (Finset.univ.biUnion fun i => O (ufa_S E i)).card ≤ ufa_bp E :=
    le_trans (Finset.card_le_card hsub)
      (le_trans Finset.card_image_le (le_of_eq hcard))
  have hge : ufa_bp E ≤ (Finset.univ.biUnion fun i => O (ufa_S E i)).card :=
    ufa_bp_le_blocks E ⟨O, {Finset.univ}, hpart, hOg⟩
  simp only [ufa_cost, Finset.card_singleton]
  omega

/-- 主定理（原文 §1）：无歧义 oracle 方案的可达状态数最小值恰为
`3 + bp(H)`，其中 3 是 `r`、`f` 与合并的 `{g_1, g_2}`。 -/
theorem ufa_optimum :
    IsLeast {n | ∃ s : ufa_Scheme C, s.Og.card = 1 ∧ ufa_cost E s = n}
      (3 + ufa_bp E) := by
  obtain ⟨s, hs, hcost⟩ := ufa_exists_scheme E
  refine ⟨⟨s, hs, hcost⟩, ?_⟩
  rintro n ⟨s, hs, rfl⟩
  have hge := ufa_bp_le_blocks E s
  simp only [ufa_cost, hs]
  omega

end Ufa
