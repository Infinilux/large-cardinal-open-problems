/-
整题补齐 §2「Enumerating maximal cliques」：
`adjacent-math/upper-clique-transversal/paper/SimultaneousIntervalXP.md`。

原文 §1 已删去空标签顶点，故本节设所有标签非空。内容：
  * 候选团 C(p,T)：区间含端点 p 且标签属于两两相交族 T 的顶点集，是团；
  * 每个极大团都等于某个候选团（p 取团内左端点最大值，T 取团的标签集）；
  * 候选至多 2n·2^(2^d) 个，故极大团至多这么多；
  * 给每个极大团指派一个公共输入端点（左端点最大值）。
-/
import PrivatePointBound
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

open Classical

namespace UpperCliqueTransversal

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
variable (l r : V → ℝ) (L : V → Finset (Fin d))

/-- 全部输入端点。 -/
noncomputable def endpoints : Finset ℝ := Finset.univ.image l ∪ Finset.univ.image r

theorem card_endpoints_le : (endpoints l r).card ≤ 2 * Fintype.card V := by
  calc (endpoints l r).card
      ≤ (Finset.univ.image l).card + (Finset.univ.image r).card :=
        Finset.card_union_le _ _
    _ ≤ Fintype.card V + Fintype.card V := by
        gcongr <;> exact Finset.card_image_le.trans_eq (by simp)
    _ = 2 * Fintype.card V := by ring

/-- 标签族两两相交。 -/
def PairwiseIntersecting (T : Finset (Finset (Fin d))) : Prop :=
  ∀ A ∈ T, ∀ B ∈ T, (A ∩ B).Nonempty

/-- 候选团：区间含 p 且标签属于 T 的顶点。 -/
noncomputable def candidate (p : ℝ) (T : Finset (Finset (Fin d))) : Finset V :=
  Finset.univ.filter (fun v => p ∈ Set.Icc (l v) (r v) ∧ L v ∈ T)

theorem candidate_isClique {p : ℝ} {T : Finset (Finset (Fin d))}
    (hT : PairwiseIntersecting T) : IsClique l r L (candidate l r L p T) := by
  intro u hu v hv huv
  obtain ⟨-, hpu, huT⟩ := Finset.mem_filter.mp hu
  obtain ⟨-, hpv, hvT⟩ := Finset.mem_filter.mp hv
  exact ⟨huv, ⟨p, hpu, hpv⟩, hT (L u) huT (L v) hvT⟩

/-- 极大团指派的公共端点：团内左端点的最大值（空团取 0）。 -/
noncomputable def assignPoint (K : Finset V) : ℝ :=
  if h : K.Nonempty then (K.image l).max' (h.image l) else 0

theorem assignPoint_mem_endpoints {K : Finset V} (hK : K.Nonempty) :
    assignPoint l K ∈ endpoints l r := by
  rw [assignPoint, dif_pos hK]
  obtain ⟨u, hu, hlu⟩ := Finset.mem_image.mp (Finset.max'_mem _ (hK.image l))
  apply Finset.mem_union_left
  exact Finset.mem_image.mpr ⟨u, Finset.mem_univ u, by rw [← hlu]⟩

/-- 指派点在团的每个区间内（团非空）。 -/
theorem assignPoint_mem_Icc (hlr : ∀ v, l v ≤ r v) {K : Finset V}
    (hK : IsClique l r L K) (hne : K.Nonempty) :
    ∀ v ∈ K, assignPoint l K ∈ Set.Icc (l v) (r v) := by
  intro v hv
  rw [assignPoint, dif_pos hne]
  constructor
  · exact Finset.le_max' _ _ (Finset.mem_image.mpr ⟨v, hv, rfl⟩)
  · obtain ⟨u, hu, hlu⟩ := Finset.mem_image.mp (Finset.max'_mem _ (hne.image l))
    rw [← hlu]
    by_cases huv : u = v
    · exact huv ▸ hlr v
    · obtain ⟨t, ht⟩ := (hK u hu v hv huv).2.1
      exact le_trans ht.1.1 ht.2.2

/-- 每个极大团等于一个候选团（标签全非空时）。 -/
theorem maximal_eq_candidate (hlr : ∀ v, l v ≤ r v)
    (hL : ∀ v, (L v).Nonempty) {K : Finset V}
    (hK : IsMaximalClique l r L K) (hne : K.Nonempty) :
    ∃ p ∈ endpoints l r, ∃ T : Finset (Finset (Fin d)),
      PairwiseIntersecting T ∧ K = candidate l r L p T := by
  refine ⟨assignPoint l K, assignPoint_mem_endpoints l r hne,
    K.image L, ?_, ?_⟩
  · intro A hA B hB
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hB
    by_cases huv : u = v
    · subst huv
      obtain ⟨x, hx⟩ := hL u
      exact ⟨x, Finset.mem_inter.mpr ⟨hx, hx⟩⟩
    · exact (hK.1 u hu v hv huv).2.2
  · ext v
    constructor
    · intro hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ v,
        assignPoint_mem_Icc l r L hlr hK.1 hne v hv,
        Finset.mem_image.mpr ⟨v, hv, rfl⟩⟩
    · intro hv
      obtain ⟨-, hpv, hvT⟩ := Finset.mem_filter.mp hv
      obtain ⟨u₀, hu₀, hLu₀⟩ := Finset.mem_image.mp hvT
      -- v 与 K 中每个顶点相邻，故由极大性 v ∈ K。
      have hadj : ∀ u ∈ K, v ≠ u → Adj l r L v u := by
        intro u hu hvu
        refine ⟨hvu, ⟨assignPoint l K, hpv,
          assignPoint_mem_Icc l r L hlr hK.1 hne u hu⟩, ?_⟩
        by_cases huu : u₀ = u
        · subst huu
          obtain ⟨x, hx⟩ := hL v
          exact ⟨x, Finset.mem_inter.mpr ⟨hx, hLu₀ ▸ hx⟩⟩
        · obtain ⟨x, hx⟩ := (hK.1 u₀ hu₀ u hu huu).2.2
          exact ⟨x, Finset.mem_inter.mpr
            ⟨hLu₀ ▸ (Finset.mem_inter.mp hx).1, (Finset.mem_inter.mp hx).2⟩⟩
      have hclique : IsClique l r L (insert v K) := by
        intro a ha b hb hab
        simp only [Finset.mem_insert] at ha hb
        rcases ha with rfl | ha <;> rcases hb with rfl | hb
        · exact absurd rfl hab
        · exact hadj b hb hab
        · obtain ⟨h1, ⟨t, ht⟩, ⟨x, hx⟩⟩ := hadj a ha (Ne.symm hab)
          exact ⟨Ne.symm h1, ⟨t, ht.2, ht.1⟩,
            ⟨x, Finset.mem_inter.mpr
              ⟨(Finset.mem_inter.mp hx).2, (Finset.mem_inter.mp hx).1⟩⟩⟩
        · exact hK.1 a ha b hb hab
      exact hK.2 (insert v K) hclique (Finset.subset_insert v K)
        (Finset.mem_insert_self v K)

/-- 全部候选团的集合。 -/
noncomputable def candidates : Finset (Finset V) :=
  ((endpoints l r) ×ˢ (Finset.univ.filter
    (fun T : Finset (Finset (Fin d)) => PairwiseIntersecting T))).image
    (fun q => candidate l r L q.1 q.2)

theorem card_candidates_le :
    (candidates l r L).card ≤ 2 * Fintype.card V * 2 ^ (2 ^ d) := by
  calc (candidates l r L).card
      ≤ ((endpoints l r) ×ˢ (Finset.univ.filter
          (fun T : Finset (Finset (Fin d)) =>
            PairwiseIntersecting T))).card := Finset.card_image_le
    _ = (endpoints l r).card * (Finset.univ.filter
          (fun T : Finset (Finset (Fin d)) =>
            PairwiseIntersecting T)).card := Finset.card_product _ _
    _ ≤ (2 * Fintype.card V) * 2 ^ (2 ^ d) := by
        gcongr
        · exact card_endpoints_le l r
        · calc (Finset.univ.filter
                (fun T : Finset (Finset (Fin d)) =>
                  PairwiseIntersecting T)).card
              ≤ Fintype.card (Finset (Finset (Fin d))) := by
                rw [← Finset.card_univ]; exact Finset.card_filter_le _ _
            _ = 2 ^ (2 ^ d) := by
                rw [Fintype.card_finset, Fintype.card_finset, Fintype.card_fin]
    _ = 2 * Fintype.card V * 2 ^ (2 ^ d) := by ring

/-- 极大团的集合。 -/
noncomputable def maximalCliques : Finset (Finset V) :=
  Finset.univ.filter (fun K => IsMaximalClique l r L K)

theorem mem_maximalCliques {K : Finset V} :
    K ∈ maximalCliques l r L ↔ IsMaximalClique l r L K := by
  simp [maximalCliques]

theorem maximalClique_nonempty [Nonempty V] {K : Finset V}
    (hK : IsMaximalClique l r L K) : K.Nonempty := by
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  obtain ⟨v⟩ := ‹Nonempty V›
  have hclique : IsClique l r L {v} := by
    intro a ha b hb hab
    simp at ha hb
    exact absurd (ha.trans hb.symm) hab
  have := hK.2 {v} hclique (by rw [hne]; exact Finset.empty_subset _)
  rw [hne] at this
  exact Finset.notMem_empty v (this (Finset.mem_singleton_self v))

/-- §2 计数结论：极大团至多 2n·2^(2^d) 个。 -/
theorem card_maximalCliques_le [Nonempty V] (hlr : ∀ v, l v ≤ r v)
    (hL : ∀ v, (L v).Nonempty) :
    (maximalCliques l r L).card ≤ 2 * Fintype.card V * 2 ^ (2 ^ d) := by
  refine le_trans (Finset.card_le_card ?_) (card_candidates_le l r L)
  intro K hK
  have hKmax : IsMaximalClique l r L K := (mem_maximalCliques l r L).mp hK
  obtain ⟨p, hp, T, hT, rfl⟩ := maximal_eq_candidate l r L hlr hL hKmax
    (maximalClique_nonempty l r L hKmax)
  exact Finset.mem_image.mpr ⟨(p, T), Finset.mem_product.mpr
    ⟨hp, Finset.mem_filter.mpr ⟨Finset.mem_univ T, hT⟩⟩, rfl⟩

end UpperCliqueTransversal
