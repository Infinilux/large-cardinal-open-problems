import AtMp
import AtTemplate
import AtCount
import AtPath
import Mathlib.Tactic

/-!
# 三色 Albertson–Turán：定理 1 与定理 2

原文 `adjacent-math/albertson-turan/paper/ThreeColourCase.md`：
`g(n,4)` 是无 4 点度单调路的 `n` 点图的最大边数，
`f(n,4)` 是色类大小两两不同、正的完全三部图的最大边数，
`T₃(n)` 是完全三部图的最大边数（Turán 数）。
定理 1：`n ≥ 6` 时 `g(n,4) = f(n,4)`。
定理 2：`m > f(n,4)` 的三染色图中重复度边数的精确最小值（五种情形）。
`χ(G) ≤ mp(G)` 在 `AtMp` 中证明，不再引用 Caro–Tuza。
-/

noncomputable section
attribute [local instance] Classical.propDecidable

namespace AlbertsonTuran

/-- `g(n,4)`：无 4 点度单调路（`mp ≤ 3`）的图的最大边数。 -/
def gVal (n : ℕ) : ℕ :=
  sSup {m | ∃ G : SimpleGraph (Fin n), mp G ≤ 3 ∧ edgeCount G = m}

/-- `f(n,4)`：色类大小两两不同、正的完全三部图的最大边数。 -/
def fVal (n : ℕ) : ℕ :=
  sSup {m | ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a ≠ b ∧ b ≠ c ∧ c ≠ a ∧
    a + b + c = n ∧ triEdges a b c = m}

/-- `T₃(n)`：完全三部图的最大边数。 -/
def turan3 (n : ℕ) : ℕ :=
  sSup {m | ∃ a b c : ℕ, a + b + c = n ∧ triEdges a b c = m}

theorem sSup_le_nat {s : Set ℕ} {a : ℕ} (h : ∀ m ∈ s, m ≤ a) :
    sSup s ≤ a := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp [csSup_empty]
  · exact csSup_le hne h

theorem turan3_three_mul (t : ℕ) : turan3 (3 * t) = 3 * t ^ 2 := by
  apply le_antisymm
  · apply sSup_le_nat
    rintro m ⟨a, b, c, hsum, rfl⟩
    exact triEdges_le_three_mul hsum
  · apply le_csSup
    · refine ⟨3 * t ^ 2, ?_⟩
      rintro m ⟨a, b, c, hsum, rfl⟩
      exact triEdges_le_three_mul hsum
    · exact ⟨t, t, t, by ring, triEdges_balanced_zero t⟩

theorem turan3_three_mul_add_one (t : ℕ) :
    turan3 (3 * t + 1) = 3 * t ^ 2 + 2 * t := by
  apply le_antisymm
  · apply sSup_le_nat
    rintro m ⟨a, b, c, hsum, rfl⟩
    exact triEdges_le_balanced_one hsum
  · apply le_csSup
    · refine ⟨3 * t ^ 2 + 2 * t, ?_⟩
      rintro m ⟨a, b, c, hsum, rfl⟩
      exact triEdges_le_balanced_one hsum
    · exact ⟨t, t, t + 1, by ring, triEdges_balanced_one t⟩

theorem turan3_three_mul_add_two (t : ℕ) :
    turan3 (3 * t + 2) = 3 * t ^ 2 + 4 * t + 1 := by
  apply le_antisymm
  · apply sSup_le_nat
    rintro m ⟨a, b, c, hsum, rfl⟩
    exact triEdges_le_balanced_two hsum
  · apply le_csSup
    · refine ⟨3 * t ^ 2 + 4 * t + 1, ?_⟩
      rintro m ⟨a, b, c, hsum, rfl⟩
      exact triEdges_le_balanced_two hsum
    · exact ⟨t, t + 1, t + 1, by ring, by unfold triEdges; ring⟩

theorem fVal_three_mul {t : ℕ} (ht : 2 ≤ t) :
    fVal (3 * t) + 1 = 3 * t ^ 2 := by
  have hle : fVal (3 * t) + 1 ≤ 3 * t ^ 2 := by
    have : fVal (3 * t) ≤ 3 * t ^ 2 - 1 := by
      apply sSup_le_nat
      rintro m ⟨a, b, c, -, -, -, hab, hbc, hca, hsum, rfl⟩
      have := triEdges_distinct_le_zero hsum hab hbc hca
      omega
    have hpow : 4 ≤ t ^ 2 := by nlinarith
    omega
  have hge : 3 * t ^ 2 - 1 ≤ fVal (3 * t) := by
    apply le_csSup
    · refine ⟨3 * t ^ 2, ?_⟩
      rintro m ⟨a, b, c, -, -, -, -, -, -, hsum, rfl⟩
      exact triEdges_le_three_mul hsum
    · refine ⟨t - 1, t, t + 1, by omega, by omega, by omega, by omega,
        by omega, by omega, by omega, ?_⟩
      obtain ⟨u, rfl⟩ : ∃ u, t = u + 2 := ⟨t - 2, by omega⟩
      show triEdges (u + 1) (u + 2) (u + 3) = 3 * (u + 2) ^ 2 - 1
      have h : triEdges (u + 1) (u + 2) (u + 3) + 1 = 3 * (u + 2) ^ 2 := by
        unfold triEdges; ring
      omega
  omega

theorem fVal_three_mul_add_one {t : ℕ} (ht : 2 ≤ t) :
    fVal (3 * t + 1) + 2 = 3 * t ^ 2 + 2 * t := by
  have hle : fVal (3 * t + 1) + 2 ≤ 3 * t ^ 2 + 2 * t := by
    have : fVal (3 * t + 1) ≤ 3 * t ^ 2 + 2 * t - 2 := by
      apply sSup_le_nat
      rintro m ⟨a, b, c, -, -, -, hab, hbc, hca, hsum, rfl⟩
      have := triEdges_distinct_le_one hsum hab hbc hca
      omega
    omega
  have hge : 3 * t ^ 2 + 2 * t - 2 ≤ fVal (3 * t + 1) := by
    apply le_csSup
    · refine ⟨3 * t ^ 2 + 2 * t, ?_⟩
      rintro m ⟨a, b, c, -, -, -, -, -, -, hsum, rfl⟩
      exact triEdges_le_balanced_one hsum
    · exact ⟨t - 1, t, t + 2, by omega, by omega, by omega, by omega, by omega,
        by omega, by omega, by
          have := triEdges_distinct_attain_one ht; omega⟩
  omega

theorem fVal_three_mul_add_two {t : ℕ} (ht : 2 ≤ t) :
    fVal (3 * t + 2) + 2 = 3 * t ^ 2 + 4 * t + 1 := by
  have hle : fVal (3 * t + 2) + 2 ≤ 3 * t ^ 2 + 4 * t + 1 := by
    have : fVal (3 * t + 2) ≤ 3 * t ^ 2 + 4 * t + 1 - 2 := by
      apply sSup_le_nat
      rintro m ⟨a, b, c, -, -, -, hab, hbc, hca, hsum, rfl⟩
      have := triEdges_distinct_le_two hsum hab hbc hca
      omega
    omega
  have hge : 3 * t ^ 2 + 4 * t + 1 - 2 ≤ fVal (3 * t + 2) := by
    apply le_csSup
    · refine ⟨3 * t ^ 2 + 4 * t + 1, ?_⟩
      rintro m ⟨a, b, c, -, -, -, -, -, -, hsum, rfl⟩
      exact triEdges_le_balanced_two hsum
    · exact ⟨t - 1, t + 1, t + 2, by omega, by omega, by omega, by omega,
        by omega, by omega, by omega, by
          have := triEdges_distinct_attain_two ht; omega⟩
  omega

/-- 模板分类（`n = 3t`）：边数超过 `f` 的三染色图只能是 `K_{t,t,t}`。 -/
theorem classify_three_mul {t : ℕ} (ht : 2 ≤ t)
    {G : SimpleGraph (Fin (3 * t))} (hcol : G.Colorable 3)
    (he : fVal (3 * t) < edgeCount G) :
    ∃ c : Fin (3 * t) → Fin 3, G = triGraph c ∧
      psize c 0 = t ∧ psize c 1 = t ∧ psize c 2 = t ∧
      edgeCount G = 3 * t ^ 2 := by
  obtain ⟨col⟩ := hcol
  refine ⟨col, ?_, ?_, ?_, ?_, ?_⟩
  · apply eq_of_le_of_edgeCount_eq (le_triGraph_of_coloring col)
    rw [edgeCount_triGraph]
    have hsum := psize_sum col
    have hle1 : edgeCount G ≤ triEdges (psize col 0) (psize col 1) (psize col 2) := by
      rw [← edgeCount_triGraph]
      exact edgeCount_le_of_le (le_triGraph_of_coloring col)
    have hle2 := triEdges_le_three_mul hsum
    have hf := fVal_three_mul ht
    omega
  all_goals
    have hsum := psize_sum col
    have hle1 : edgeCount G ≤ triEdges (psize col 0) (psize col 1) (psize col 2) := by
      rw [← edgeCount_triGraph]
      exact edgeCount_le_of_le (le_triGraph_of_coloring col)
    have hle2 := triEdges_le_three_mul hsum
    have hf := fVal_three_mul ht
    have heq : triEdges (psize col 0) (psize col 1) (psize col 2) = 3 * t ^ 2 := by
      omega
    have hiff := (triEdges_eq_three_mul_iff hsum).mp heq
    omega

/-- 模板分类（`n = 3t+1`）：边数超过 `f` 时，边数是 `T₃` 或 `T₃-1`；
前者为平衡完全三部图，后者为平衡删一边或不平衡完全三部图
`K_{t-1,t+1,t+1}`（色类大小取排列）。 -/
theorem classify_three_mul_add_one {t : ℕ} (ht : 2 ≤ t)
    {G : SimpleGraph (Fin (3 * t + 1))} (hcol : G.Colorable 3)
    (he : fVal (3 * t + 1) < edgeCount G) :
    ∃ c : Fin (3 * t + 1) → Fin 3,
      (edgeCount G = 3 * t ^ 2 + 2 * t ∧ G = triGraph c ∧
        ((psize c 0, psize c 1, psize c 2) = (t, t, t + 1) ∨
         (psize c 0, psize c 1, psize c 2) = (t, t + 1, t) ∨
         (psize c 0, psize c 1, psize c 2) = (t + 1, t, t))) ∨
      (edgeCount G + 1 = 3 * t ^ 2 + 2 * t ∧
        ((∃ x y, c x ≠ c y ∧ G = triGraphDel c x y) ∧
          ((psize c 0, psize c 1, psize c 2) = (t, t, t + 1) ∨
           (psize c 0, psize c 1, psize c 2) = (t, t + 1, t) ∨
           (psize c 0, psize c 1, psize c 2) = (t + 1, t, t)) ∨
         G = triGraph c ∧
          ((psize c 0, psize c 1, psize c 2) = (t - 1, t + 1, t + 1) ∨
           (psize c 0, psize c 1, psize c 2) = (t + 1, t - 1, t + 1) ∨
           (psize c 0, psize c 1, psize c 2) = (t + 1, t + 1, t - 1)))) := by
  obtain ⟨col⟩ := hcol
  refine ⟨col, ?_⟩
  have hsum := psize_sum col
  have hle1 : edgeCount G ≤ triEdges (psize col 0) (psize col 1) (psize col 2) := by
    rw [← edgeCount_triGraph]
    exact edgeCount_le_of_le (le_triGraph_of_coloring col)
  have hle2 := triEdges_le_balanced_one hsum
  have hf := fVal_three_mul_add_one ht
  by_cases htop : edgeCount G = 3 * t ^ 2 + 2 * t
  · left
    refine ⟨htop, ?_, ?_⟩
    · apply eq_of_le_of_edgeCount_eq (le_triGraph_of_coloring col)
      rw [edgeCount_triGraph]
      omega
    · exact (triEdges_eq_balanced_one_iff hsum).mp (by omega)
  · right
    have he1 : edgeCount G + 1 = 3 * t ^ 2 + 2 * t := by omega
    refine ⟨he1, ?_⟩
    by_cases htri : triEdges (psize col 0) (psize col 1) (psize col 2)
        = 3 * t ^ 2 + 2 * t
    · left
      refine ⟨?_, (triEdges_eq_balanced_one_iff hsum).mp htri⟩
      apply exists_triGraphDel_of_le_of_edgeCount_succ
        (le_triGraph_of_coloring col)
      rw [edgeCount_triGraph]
      omega
    · right
      have htri1 : triEdges (psize col 0) (psize col 1) (psize col 2) + 1
          = 3 * t ^ 2 + 2 * t := by omega
      refine ⟨?_, template_of_deficit_one_odd (by omega) hsum htri1⟩
      apply eq_of_le_of_edgeCount_eq (le_triGraph_of_coloring col)
      rw [edgeCount_triGraph]
      omega

/-- 模板分类（`n = 3t+2`）：与上一条平行，不平衡模板为 `K_{t,t,t+2}`。 -/
theorem classify_three_mul_add_two {t : ℕ} (ht : 2 ≤ t)
    {G : SimpleGraph (Fin (3 * t + 2))} (hcol : G.Colorable 3)
    (he : fVal (3 * t + 2) < edgeCount G) :
    ∃ c : Fin (3 * t + 2) → Fin 3,
      (edgeCount G = 3 * t ^ 2 + 4 * t + 1 ∧ G = triGraph c ∧
        ((psize c 0, psize c 1, psize c 2) = (t, t + 1, t + 1) ∨
         (psize c 0, psize c 1, psize c 2) = (t + 1, t, t + 1) ∨
         (psize c 0, psize c 1, psize c 2) = (t + 1, t + 1, t))) ∨
      (edgeCount G + 1 = 3 * t ^ 2 + 4 * t + 1 ∧
        ((∃ x y, c x ≠ c y ∧ G = triGraphDel c x y) ∧
          ((psize c 0, psize c 1, psize c 2) = (t, t + 1, t + 1) ∨
           (psize c 0, psize c 1, psize c 2) = (t + 1, t, t + 1) ∨
           (psize c 0, psize c 1, psize c 2) = (t + 1, t + 1, t)) ∨
         G = triGraph c ∧
          ((psize c 0, psize c 1, psize c 2) = (t, t, t + 2) ∨
           (psize c 0, psize c 1, psize c 2) = (t, t + 2, t) ∨
           (psize c 0, psize c 1, psize c 2) = (t + 2, t, t)))) := by
  obtain ⟨col⟩ := hcol
  refine ⟨col, ?_⟩
  have hsum := psize_sum col
  have hle1 : edgeCount G ≤ triEdges (psize col 0) (psize col 1) (psize col 2) := by
    rw [← edgeCount_triGraph]
    exact edgeCount_le_of_le (le_triGraph_of_coloring col)
  have hle2 := triEdges_le_balanced_two hsum
  have hf := fVal_three_mul_add_two ht
  by_cases htop : edgeCount G = 3 * t ^ 2 + 4 * t + 1
  · left
    refine ⟨htop, ?_, ?_⟩
    · apply eq_of_le_of_edgeCount_eq (le_triGraph_of_coloring col)
      rw [edgeCount_triGraph]
      omega
    · exact (triEdges_eq_balanced_two_iff hsum).mp (by omega)
  · right
    have he1 : edgeCount G + 1 = 3 * t ^ 2 + 4 * t + 1 := by omega
    refine ⟨he1, ?_⟩
    by_cases htri : triEdges (psize col 0) (psize col 1) (psize col 2)
        = 3 * t ^ 2 + 4 * t + 1
    · left
      refine ⟨?_, (triEdges_eq_balanced_two_iff hsum).mp htri⟩
      apply exists_triGraphDel_of_le_of_edgeCount_succ
        (le_triGraph_of_coloring col)
      rw [edgeCount_triGraph]
      omega
    · right
      have htri1 : triEdges (psize col 0) (psize col 1) (psize col 2)
          = 3 * t ^ 2 + 4 * t := by omega
      refine ⟨?_, template_of_deficit_one_even hsum htri1⟩
      apply eq_of_le_of_edgeCount_eq (le_triGraph_of_coloring col)
      rw [edgeCount_triGraph]
      omega


/-- 完全三部图色类大小为排列 `(a,b,d)` 且有一对等大（≥2）时有 4 点度单调路。 -/
theorem four_le_mp_triGraph_perm {n : ℕ} {c : Fin n → Fin 3} {a b d : ℕ}
    (h : (psize c 0, psize c 1, psize c 2) = (a, b, d))
    (hpair : (a = b ∧ 2 ≤ a) ∨ (b = d ∧ 2 ≤ b) ∨ (d = a ∧ 2 ≤ d)) :
    4 ≤ mp (triGraph c) := by
  simp only [Prod.mk.injEq] at h
  obtain ⟨h0, h1, h2⟩ := h
  rcases hpair with ⟨hab, ha⟩ | ⟨hbd, hb⟩ | ⟨hda, hd⟩
  · exact four_le_mp_triGraph_of_eq (i := 0) (j := 1) (by decide)
      (by omega) (by omega)
  · exact four_le_mp_triGraph_of_eq (i := 1) (j := 2) (by decide)
      (by omega) (by omega)
  · exact four_le_mp_triGraph_of_eq (i := 2) (j := 0) (by decide)
      (by omega) (by omega)

/-- 完全三部图重复度边数按色类大小排列计算。 -/
theorem repCount_triGraph_perm {n : ℕ} {c : Fin n → Fin 3} {a b d : ℕ}
    (h : (psize c 0, psize c 1, psize c 2) = (a, b, d)) :
    repCount (triGraph c) =
      (if a = b then a * b else 0) + (if b = d then b * d else 0) +
        (if d = a then d * a else 0) := by
  simp only [Prod.mk.injEq] at h
  obtain ⟨h0, h1, h2⟩ := h
  rw [repCount_triGraph, h0, h1, h2]

/-- 定理 1 的上界方向：`mp ≤ 3` 的图边数不超过 `f(n,4)`（`n ≥ 6`）。 -/
theorem edgeCount_le_fVal_of_mp_le_three {n : ℕ} (hn : 6 ≤ n)
    {G : SimpleGraph (Fin n)} (hmp : mp G ≤ 3) :
    edgeCount G ≤ fVal n := by
  by_contra hgt
  push_neg at hgt
  have hcol : G.Colorable 3 := colorable_three_of_mp_le G hmp
  obtain ⟨t, rfl | rfl | rfl⟩ :
      ∃ t, n = 3 * t ∨ n = 3 * t + 1 ∨ n = 3 * t + 2 := ⟨n / 3, by omega⟩
  · have ht : 2 ≤ t := by omega
    obtain ⟨c, hG, h0, h1, h2, -⟩ := classify_three_mul ht hcol hgt
    rw [hG] at hmp
    have := four_le_mp_triGraph_of_eq (c := c) (i := 0) (j := 1) (by decide)
      (by omega) (by omega)
    omega
  · have ht : 2 ≤ t := by omega
    obtain ⟨c, hcase⟩ := classify_three_mul_add_one ht hcol hgt
    rcases hcase with ⟨-, hG, hsizes⟩ | ⟨-, hsub⟩
    · rw [hG] at hmp
      rcases hsizes with h | h | h <;>
        have := four_le_mp_triGraph_perm h (by omega) <;> omega
    · rcases hsub with ⟨⟨x, y, hxy, hG⟩, hsizes⟩ | ⟨hG, hsizes⟩
      · rw [hG] at hmp
        have := four_le_mp_triGraphDel_balanced_one ht hxy hsizes
        omega
      · rw [hG] at hmp
        rcases hsizes with h | h | h <;>
          have := four_le_mp_triGraph_perm h (by omega) <;> omega
  · have ht : 2 ≤ t := by omega
    obtain ⟨c, hcase⟩ := classify_three_mul_add_two ht hcol hgt
    rcases hcase with ⟨-, hG, hsizes⟩ | ⟨-, hsub⟩
    · rw [hG] at hmp
      rcases hsizes with h | h | h <;>
        have := four_le_mp_triGraph_perm h (by omega) <;> omega
    · rcases hsub with ⟨⟨x, y, hxy, hG⟩, hsizes⟩ | ⟨hG, hsizes⟩
      · rw [hG] at hmp
        have := four_le_mp_triGraphDel_balanced_two ht hxy hsizes
        omega
      · rw [hG] at hmp
        rcases hsizes with h | h | h <;>
          have := four_le_mp_triGraph_perm h (by omega) <;> omega

theorem bddAbove_gVal (n : ℕ) :
    BddAbove {m | ∃ G : SimpleGraph (Fin n), mp G ≤ 3 ∧ edgeCount G = m} := by
  refine ⟨n * n, ?_⟩
  rintro m ⟨G, -, rfl⟩
  have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges (G := G)
  have hdeg : ∀ v : Fin n, G.degree v ≤ n := by
    intro v
    have h1 : (G.neighborFinset v).card ≤ n := by
      calc (G.neighborFinset v).card ≤ Finset.univ.card :=
            Finset.card_le_card (Finset.subset_univ _)
        _ = n := by simp
    rwa [SimpleGraph.card_neighborFinset_eq_degree] at h1
  have : ∑ v, G.degree v ≤ n * n := by
    calc ∑ v, G.degree v ≤ ∑ _v : Fin n, n :=
          Finset.sum_le_sum (fun v _ => hdeg v)
      _ = n * n := by simp [Finset.sum_const, nsmul_eq_mul]
  unfold edgeCount
  omega

/-- 定理 1 的下界方向：相异色类完全三部图达到 `f(n,4)` 且 `mp ≤ 3`。 -/
theorem fVal_le_gVal_three_mul {t : ℕ} (ht : 2 ≤ t) :
    fVal (3 * t) ≤ gVal (3 * t) := by
  obtain ⟨c, h0, h1, h2⟩ := exists_coloring_psize (a := t - 1) (b := t)
    (d := t + 1) (n := 3 * t) (by omega)
  apply le_csSup (bddAbove_gVal _)
  refine ⟨triGraph c, mp_triGraph_le_three_of_distinct (by omega) (by omega)
    (by omega), ?_⟩
  rw [edgeCount_triGraph, h0, h1, h2]
  have hf := fVal_three_mul ht
  obtain ⟨u, rfl⟩ : ∃ u, t = u + 2 := ⟨t - 2, by omega⟩
  show triEdges (u + 1) (u + 2) (u + 3) = fVal (3 * (u + 2))
  have h : triEdges (u + 1) (u + 2) (u + 3) + 1 = 3 * (u + 2) ^ 2 := by
    unfold triEdges; ring
  omega

theorem fVal_le_gVal_three_mul_add_one {t : ℕ} (ht : 2 ≤ t) :
    fVal (3 * t + 1) ≤ gVal (3 * t + 1) := by
  obtain ⟨c, h0, h1, h2⟩ := exists_coloring_psize (a := t - 1) (b := t)
    (d := t + 2) (n := 3 * t + 1) (by omega)
  apply le_csSup (bddAbove_gVal _)
  refine ⟨triGraph c, mp_triGraph_le_three_of_distinct (by omega) (by omega)
    (by omega), ?_⟩
  rw [edgeCount_triGraph, h0, h1, h2]
  have hf := fVal_three_mul_add_one ht
  have htri := triEdges_distinct_attain_one ht
  omega

theorem fVal_le_gVal_three_mul_add_two {t : ℕ} (ht : 2 ≤ t) :
    fVal (3 * t + 2) ≤ gVal (3 * t + 2) := by
  obtain ⟨c, h0, h1, h2⟩ := exists_coloring_psize (a := t - 1) (b := t + 1)
    (d := t + 2) (n := 3 * t + 2) (by omega)
  apply le_csSup (bddAbove_gVal _)
  refine ⟨triGraph c, mp_triGraph_le_three_of_distinct (by omega) (by omega)
    (by omega), ?_⟩
  rw [edgeCount_triGraph, h0, h1, h2]
  have hf := fVal_three_mul_add_two ht
  have htri := triEdges_distinct_attain_two ht
  omega

/-- **定理 1**：`n ≥ 6` 时 `g(n,4) = f(n,4)`。 -/
theorem theorem1 {n : ℕ} (hn : 6 ≤ n) : gVal n = fVal n := by
  apply le_antisymm
  · apply sSup_le_nat
    rintro m ⟨G, hmp, rfl⟩
    exact edgeCount_le_fVal_of_mp_le_three hn hmp
  · obtain ⟨t, rfl | rfl | rfl⟩ :
        ∃ t, n = 3 * t ∨ n = 3 * t + 1 ∨ n = 3 * t + 2 := ⟨n / 3, by omega⟩
    · exact fVal_le_gVal_three_mul (by omega)
    · exact fVal_le_gVal_three_mul_add_one (by omega)
    · exact fVal_le_gVal_three_mul_add_two (by omega)


/-- 重复度边数精确最小值的陈述：下界对所有三染色图成立且可达到。 -/
def IsMinRep (n m v : ℕ) : Prop :=
  (∀ G : SimpleGraph (Fin n), G.Colorable 3 → edgeCount G = m →
    v ≤ repCount G) ∧
  ∃ G : SimpleGraph (Fin n), G.Colorable 3 ∧ edgeCount G = m ∧ repCount G = v

theorem colorable_triGraph {n : ℕ} (c : Fin n → Fin 3) :
    (triGraph c).Colorable 3 :=
  ⟨⟨c, fun h => h⟩⟩

theorem colorable_triGraphDel {n : ℕ} (c : Fin n → Fin 3) (x y : Fin n) :
    (triGraphDel c x y).Colorable 3 :=
  ⟨⟨c, fun h => h.1⟩⟩

theorem exists_mem_part {n : ℕ} {c : Fin n → Fin 3} {i : Fin 3}
    (h : 0 < psize c i) : ∃ v, c v = i := by
  have : (part c i).Nonempty := Finset.card_pos.mp h
  obtain ⟨v, hv⟩ := this
  exact ⟨v, mem_part.mp hv⟩

/-- **定理 2**：五种情形下重复度边数的精确最小值。 -/
theorem theorem2 {t : ℕ} (ht : 2 ≤ t) :
    IsMinRep (3 * t) (turan3 (3 * t)) (3 * t ^ 2) ∧
    IsMinRep (3 * t + 1) (turan3 (3 * t + 1)) (t ^ 2) ∧
    IsMinRep (3 * t + 1) (turan3 (3 * t + 1) - 1) (t ^ 2) ∧
    IsMinRep (3 * t + 2) (turan3 (3 * t + 2)) ((t + 1) ^ 2) ∧
    IsMinRep (3 * t + 2) (turan3 (3 * t + 2) - 1) (t ^ 2) := by
  rw [turan3_three_mul, turan3_three_mul_add_one, turan3_three_mul_add_two]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · -- n = 3t, m = T₃：只能是 K_{t,t,t}
    intro G hcol he
    have hf := fVal_three_mul ht
    obtain ⟨c, hG, h0, h1, h2, -⟩ := classify_three_mul ht hcol (by omega)
    rw [hG, repCount_triGraph, h0, h1, h2]
    simp
    ring_nf
    omega
  · obtain ⟨c, h0, h1, h2⟩ := exists_coloring_psize (a := t) (b := t) (d := t)
      (n := 3 * t) (by ring)
    refine ⟨triGraph c, colorable_triGraph c, ?_, ?_⟩
    · rw [edgeCount_triGraph, h0, h1, h2, triEdges_balanced_zero]
    · rw [repCount_triGraph, h0, h1, h2]
      simp
      ring
  · -- n = 3t+1, m = T₃：平衡完全三部图
    intro G hcol he
    have hf := fVal_three_mul_add_one ht
    obtain ⟨c, hcase⟩ := classify_three_mul_add_one ht hcol (by omega)
    rcases hcase with ⟨-, hG, hsizes⟩ | ⟨he1, -⟩
    · rw [hG]
      rcases hsizes with h | h | h <;>
        rw [repCount_triGraph_perm h] <;> simp <;> (try split_ifs) <;> nlinarith
    · omega
  · obtain ⟨c, h0, h1, h2⟩ := exists_coloring_psize (a := t) (b := t)
      (d := t + 1) (n := 3 * t + 1) (by ring)
    refine ⟨triGraph c, colorable_triGraph c, ?_, ?_⟩
    · rw [edgeCount_triGraph, h0, h1, h2, triEdges_balanced_one]
    · rw [repCount_triGraph, h0, h1, h2]
      simp
      ring
  · -- n = 3t+1, m = T₃-1：平衡删一边或 K_{t-1,t+1,t+1}
    intro G hcol he
    have hf := fVal_three_mul_add_one ht
    obtain ⟨c, hcase⟩ := classify_three_mul_add_one ht hcol (by omega)
    rcases hcase with ⟨he0, -, -⟩ | ⟨-, hsub⟩
    · omega
    · rcases hsub with ⟨⟨x, y, hxy, hG⟩, hsizes⟩ | ⟨hG, hsizes⟩
      · rw [hG]
        rcases repCount_triGraphDel_balanced_one ht hxy hsizes with h | h <;>
          omega
      · rw [hG]
        rcases hsizes with h | h | h <;>
          rw [repCount_triGraph_perm h] <;> simp <;> (try split_ifs) <;> nlinarith
  · obtain ⟨c, h0, h1, h2⟩ := exists_coloring_psize (a := t) (b := t)
      (d := t + 1) (n := 3 * t + 1) (by ring)
    obtain ⟨x, hx⟩ := exists_mem_part (c := c) (i := 0) (by omega)
    obtain ⟨y, hy⟩ := exists_mem_part (c := c) (i := 2) (by omega)
    refine ⟨triGraphDel c x y, colorable_triGraphDel c x y, ?_,
      repCount_triGraphDel_one_small_large ht h0 h1 h2 hx hy⟩
    have hdel := edgeCount_triGraphDel (c := c) (x := x) (y := y)
      (by rw [hx, hy]; decide)
    rw [edgeCount_triGraph, h0, h1, h2, triEdges_balanced_one] at hdel
    omega
  · -- n = 3t+2, m = T₃：平衡完全三部图
    intro G hcol he
    have hf := fVal_three_mul_add_two ht
    obtain ⟨c, hcase⟩ := classify_three_mul_add_two ht hcol (by omega)
    rcases hcase with ⟨-, hG, hsizes⟩ | ⟨he1, -⟩
    · rw [hG]
      rcases hsizes with h | h | h <;>
        rw [repCount_triGraph_perm h] <;> simp <;> (try split_ifs) <;> nlinarith
    · omega
  · obtain ⟨c, h0, h1, h2⟩ := exists_coloring_psize (a := t) (b := t + 1)
      (d := t + 1) (n := 3 * t + 2) (by ring)
    refine ⟨triGraph c, colorable_triGraph c, ?_, ?_⟩
    · rw [edgeCount_triGraph, h0, h1, h2]
      unfold triEdges
      ring
    · rw [repCount_triGraph, h0, h1, h2]
      simp
      ring
  · -- n = 3t+2, m = T₃-1：平衡删一边或 K_{t,t,t+2}
    intro G hcol he
    have hf := fVal_three_mul_add_two ht
    obtain ⟨c, hcase⟩ := classify_three_mul_add_two ht hcol (by omega)
    rcases hcase with ⟨he0, -, -⟩ | ⟨-, hsub⟩
    · omega
    · rcases hsub with ⟨⟨x, y, hxy, hG⟩, hsizes⟩ | ⟨hG, hsizes⟩
      · rw [hG]
        rcases repCount_triGraphDel_balanced_two ht hxy hsizes with h | h <;>
          nlinarith
      · rw [hG]
        rcases hsizes with h | h | h <;>
          rw [repCount_triGraph_perm h] <;> simp <;> (try split_ifs) <;> nlinarith
  · obtain ⟨c, h0, h1, h2⟩ := exists_coloring_psize (a := t) (b := t + 1)
      (d := t + 1) (n := 3 * t + 2) (by ring)
    obtain ⟨x, hx⟩ := exists_mem_part (c := c) (i := 1) (by omega)
    obtain ⟨y, hy⟩ := exists_mem_part (c := c) (i := 2) (by omega)
    refine ⟨triGraphDel c x y, colorable_triGraphDel c x y, ?_,
      repCount_triGraphDel_two_large_large ht h0 h1 h2 hx hy⟩
    have hdel := edgeCount_triGraphDel (c := c) (x := x) (y := y)
      (by rw [hx, hy]; decide)
    rw [edgeCount_triGraph, h0, h1, h2] at hdel
    have htri : triEdges t (t + 1) (t + 1) = 3 * t ^ 2 + 4 * t + 1 := by
      unfold triEdges; ring
    omega


end AlbertsonTuran

end
