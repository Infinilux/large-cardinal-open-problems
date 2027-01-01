import TripartiteEdgeArithmetic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Tactic

/-!
# 三色 Albertson–Turán：完全三部模板的基础设施

原文 `adjacent-math/albertson-turan/paper/ThreeColourCase.md`。
本文件给出：由三染色 `c : Fin n → Fin 3` 得到的完全三部图 `triGraph c`、
删去一条边的 `triGraphDel c x y`、边数与度公式、三染色图的完成
（`G ≤ triGraph c`，边数相等时相等，差一条边时为删边模板），
以及重复度边数的有序对计数刻画。
-/

noncomputable section
attribute [local instance] Classical.propDecidable

namespace AlbertsonTuran

variable {n : ℕ}

/-- 染色 `c` 的第 `i` 个色类。 -/
def part (c : Fin n → Fin 3) (i : Fin 3) : Finset (Fin n) :=
  Finset.univ.filter (fun v => c v = i)

/-- 色类大小。 -/
def psize (c : Fin n → Fin 3) (i : Fin 3) : ℕ := (part c i).card

theorem mem_part {c : Fin n → Fin 3} {i : Fin 3} {v : Fin n} :
    v ∈ part c i ↔ c v = i := by simp [part]

theorem psize_le (c : Fin n → Fin 3) (i : Fin 3) : psize c i ≤ n := by
  unfold psize part
  calc (Finset.univ.filter (fun v => c v = i)).card
      ≤ Finset.univ.card := Finset.card_filter_le _ _
    _ = n := by simp

theorem psize_sum (c : Fin n → Fin 3) :
    psize c 0 + psize c 1 + psize c 2 = n := by
  have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin n)))
    (t := (Finset.univ : Finset (Fin 3))) (f := c) (by simp)
  simp only [Finset.card_univ, Fintype.card_fin] at h
  rw [Fin.sum_univ_three] at h
  unfold psize part
  omega

/-- 完全三部图：不同色类之间全连边。 -/
def triGraph (c : Fin n → Fin 3) : SimpleGraph (Fin n) where
  Adj u v := c u ≠ c v
  symm := ⟨fun _ _ h => Ne.symm h⟩
  loopless := ⟨fun _ h => h rfl⟩

theorem triGraph_adj {c : Fin n → Fin 3} {u v : Fin n} :
    (triGraph c).Adj u v ↔ c u ≠ c v := Iff.rfl

/-- 完全三部图删去边 `x-y`。 -/
def triGraphDel (c : Fin n → Fin 3) (x y : Fin n) : SimpleGraph (Fin n) where
  Adj u v := c u ≠ c v ∧ ¬((u = x ∧ v = y) ∨ (u = y ∧ v = x))
  symm := ⟨by
    intro u v h
    refine ⟨Ne.symm h.1, ?_⟩
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact h.2 (Or.inr ⟨rfl, rfl⟩)
    · exact h.2 (Or.inl ⟨rfl, rfl⟩)⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem triGraphDel_adj {c : Fin n → Fin 3} {x y u v : Fin n} :
    (triGraphDel c x y).Adj u v ↔
      c u ≠ c v ∧ ¬((u = x ∧ v = y) ∨ (u = y ∧ v = x)) := Iff.rfl

/-- 边数。 -/
def edgeCount (G : SimpleGraph (Fin n)) : ℕ := G.edgeFinset.card

/-- 重复度边的有序对计数（每条重复度边计两次）。 -/
def repOrdered (G : SimpleGraph (Fin n)) : ℕ :=
  ((Finset.univ ×ˢ Finset.univ).filter
    (fun p => G.Adj p.1 p.2 ∧ G.degree p.1 = G.degree p.2)).card

/-- 重复度边数。 -/
def repCount (G : SimpleGraph (Fin n)) : ℕ := repOrdered G / 2

theorem degree_triGraph_add (c : Fin n → Fin 3) (v : Fin n) :
    (triGraph c).degree v + psize c (c v) = n := by
  have hnb : (triGraph c).neighborFinset v = Finset.univ \ part c (c v) := by
    ext u
    simp [SimpleGraph.mem_neighborFinset, triGraph_adj, part, eq_comm]
  have hcard : (triGraph c).degree v = n - psize c (c v) := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb,
      Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    simp [psize]
  have := psize_le c (c v)
  omega

theorem degree_triGraph (c : Fin n → Fin 3) (v : Fin n) :
    (triGraph c).degree v = n - psize c (c v) := by
  have h := degree_triGraph_add c v
  have := psize_le c (c v)
  omega

/-- 完全三部图的边数是色类大小的 `triEdges`。 -/
theorem edgeCount_triGraph (c : Fin n → Fin 3) :
    edgeCount (triGraph c) = triEdges (psize c 0) (psize c 1) (psize c 2) := by
  have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges (G := triGraph c)
  have hgroup : ∑ v, (triGraph c).degree v
      = ∑ i : Fin 3, psize c i * (n - psize c i) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := c)
      (t := (Finset.univ : Finset (Fin 3))) (by simp)
      (fun v => (triGraph c).degree v)]
    apply Finset.sum_congr rfl
    intro i _
    have hconst : ∑ v ∈ Finset.univ.filter (fun v => c v = i),
        (triGraph c).degree v
        = ∑ _v ∈ Finset.univ.filter (fun v => c v = i), (n - psize c i) :=
      Finset.sum_congr rfl (fun v hv => by
        have hcv : c v = i := by simpa using hv
        rw [degree_triGraph, hcv])
    rw [hconst]
    simp [Finset.sum_const, psize, part, nsmul_eq_mul]
  rw [hgroup, Fin.sum_univ_three] at hsum
  have hps := psize_sum c
  have hkey : psize c 0 * (n - psize c 0) + psize c 1 * (n - psize c 1)
        + psize c 2 * (n - psize c 2)
      = 2 * (psize c 0 * psize c 1 + psize c 1 * psize c 2
        + psize c 2 * psize c 0) := by
    have e0 : n - psize c 0 = psize c 1 + psize c 2 := by omega
    have e1 : n - psize c 1 = psize c 0 + psize c 2 := by omega
    have e2 : n - psize c 2 = psize c 0 + psize c 1 := by omega
    rw [e0, e1, e2]
    ring
  unfold edgeCount triEdges
  omega

/-- 删边模板的度：端点比完全三部图少 1，其余不变。 -/
theorem degree_triGraphDel_add {c : Fin n → Fin 3} {x y : Fin n}
    (hxy : c x ≠ c y) (v : Fin n) :
    (triGraphDel c x y).degree v + psize c (c v)
      + (if v = x ∨ v = y then 1 else 0) = n := by
  have hdeg := degree_triGraph_add c v
  by_cases hv : v = x ∨ v = y
  · rw [if_pos hv]
    have hnb : (triGraphDel c x y).neighborFinset v
        = (triGraph c).neighborFinset v \ {if v = x then y else x} := by
      ext u
      simp only [SimpleGraph.mem_neighborFinset, triGraphDel_adj, triGraph_adj,
        Finset.mem_sdiff, Finset.mem_singleton]
      constructor
      · rintro ⟨hcu, hpair⟩
        refine ⟨hcu, ?_⟩
        rcases hv with h | h
        · simp only [if_pos h]
          rintro rfl
          exact hpair (Or.inl ⟨h, rfl⟩)
        · have hne : ¬(v = x) := fun hvx => hxy (by rw [← hvx, h])
          simp only [if_neg hne]
          rintro rfl
          exact hpair (Or.inr ⟨h, rfl⟩)
      · rintro ⟨hcu, hu⟩
        refine ⟨hcu, ?_⟩
        rcases hv with h | h
        · simp only [if_pos h] at hu
          rintro (⟨-, h2⟩ | ⟨h1, -⟩)
          · exact hu h2
          · exact hxy (by rw [← h, h1])
        · have hne : ¬(v = x) := fun hvx => hxy (by rw [← hvx, h])
          simp only [if_neg hne] at hu
          rintro (⟨h1, -⟩ | ⟨-, h2⟩)
          · exact hxy (by rw [← h1, h])
          · exact hu h2
    have hmem : (if v = x then y else x) ∈ (triGraph c).neighborFinset v := by
      simp only [SimpleGraph.mem_neighborFinset, triGraph_adj]
      rcases hv with h | h
      · simp only [if_pos h]
        rw [h]
        exact hxy
      · have hne : ¬(v = x) := fun hvx => hxy (by rw [← hvx, h])
        simp only [if_neg hne]
        rw [h]
        exact Ne.symm hxy
    have hcard : (triGraphDel c x y).degree v + 1 = (triGraph c).degree v := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree,
        ← SimpleGraph.card_neighborFinset_eq_degree, hnb,
        Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hmem)]
      simp only [Finset.card_singleton]
      have hpos : 0 < ((triGraph c).neighborFinset v).card :=
        Finset.card_pos.mpr ⟨_, hmem⟩
      omega
    omega
  · rw [if_neg hv]
    have hnb : (triGraphDel c x y).neighborFinset v
        = (triGraph c).neighborFinset v := by
      ext u
      simp only [SimpleGraph.mem_neighborFinset, triGraphDel_adj, triGraph_adj]
      constructor
      · exact fun h => h.1
      · intro hcu
        refine ⟨hcu, ?_⟩
        rintro (⟨h, -⟩ | ⟨h, -⟩) <;> exact hv (by tauto)
    have hcard : (triGraphDel c x y).degree v = (triGraph c).degree v := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree,
        ← SimpleGraph.card_neighborFinset_eq_degree, hnb]
    omega

/-- 删边模板的边数比完全三部图少 1。 -/
theorem edgeCount_triGraphDel {c : Fin n → Fin 3} {x y : Fin n}
    (hxy : c x ≠ c y) :
    edgeCount (triGraphDel c x y) + 1 = edgeCount (triGraph c) := by
  have hsub : (triGraphDel c x y).edgeFinset
      = (triGraph c).edgeFinset \ {s(x, y)} := by
    ext e
    induction e using Sym2.inductionOn with
    | _ u v =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, triGraphDel_adj, triGraph_adj,
        Finset.mem_sdiff, Finset.mem_singleton]
      constructor
      · rintro ⟨hcu, hpair⟩
        refine ⟨hcu, ?_⟩
        intro he
        rw [Sym2.eq, Sym2.rel_iff'] at he
        rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hpair (Or.inl ⟨rfl, rfl⟩)
        · exact hpair (Or.inr ⟨rfl, rfl⟩)
      · rintro ⟨hcu, he⟩
        refine ⟨hcu, ?_⟩
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact he rfl
        · exact he (Sym2.eq_swap)
  have hmem : s(x, y) ∈ (triGraph c).edgeFinset := by
    simp [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, triGraph_adj, hxy]
  unfold edgeCount
  rw [hsub, Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hmem)]
  simp
  have : 0 < (triGraph c).edgeFinset.card :=
    Finset.card_pos.mpr ⟨s(x, y), hmem⟩
  omega

/-- 三染色图的完成：`G ≤ triGraph c`。 -/
theorem le_triGraph_of_coloring {G : SimpleGraph (Fin n)}
    (col : G.Coloring (Fin 3)) : G ≤ triGraph col := by
  intro u v huv
  exact col.valid huv

theorem edgeCount_le_of_le {G H : SimpleGraph (Fin n)} (h : G ≤ H) :
    edgeCount G ≤ edgeCount H := by
  unfold edgeCount
  apply Finset.card_le_card
  intro e he
  induction e using Sym2.inductionOn with
  | _ u v =>
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he ⊢
    exact h he

theorem eq_of_le_of_edgeCount_eq {G H : SimpleGraph (Fin n)} (h : G ≤ H)
    (he : edgeCount G = edgeCount H) : G = H := by
  have hsub : G.edgeFinset ⊆ H.edgeFinset := by
    intro e he
    induction e using Sym2.inductionOn with
    | _ u v =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he ⊢
      exact h he
  have heq : G.edgeFinset = H.edgeFinset :=
    Finset.eq_of_subset_of_card_le hsub (by unfold edgeCount at he; omega)
  ext u v
  have : s(u, v) ∈ G.edgeFinset ↔ s(u, v) ∈ H.edgeFinset := by rw [heq]
  simpa [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] using this

/-- 差一条边的完成是删边模板。 -/
theorem exists_triGraphDel_of_le_of_edgeCount_succ {G : SimpleGraph (Fin n)}
    {c : Fin n → Fin 3} (h : G ≤ triGraph c)
    (he : edgeCount G + 1 = edgeCount (triGraph c)) :
    ∃ x y, c x ≠ c y ∧ G = triGraphDel c x y := by
  have hsub : G.edgeFinset ⊆ (triGraph c).edgeFinset := by
    intro e he
    induction e using Sym2.inductionOn with
    | _ u v =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he ⊢
      exact h he
  have hcard : ((triGraph c).edgeFinset \ G.edgeFinset).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub]
    unfold edgeCount at he
    omega
  obtain ⟨e, he1⟩ := Finset.card_eq_one.mp hcard
  induction e using Sym2.inductionOn with
  | _ x y =>
    have hmem : s(x, y) ∈ (triGraph c).edgeFinset \ G.edgeFinset := by
      rw [he1]; exact Finset.mem_singleton_self _
    rw [Finset.mem_sdiff] at hmem
    have hcxy : c x ≠ c y := by
      have := hmem.1
      rwa [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, triGraph_adj] at this
    refine ⟨x, y, hcxy, ?_⟩
    ext u v
    simp only [triGraphDel_adj]
    constructor
    · intro huv
      refine ⟨h huv, ?_⟩
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact hmem.2 (by rwa [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet])
      · exact hmem.2 (by
          rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
          exact huv.symm)
    · rintro ⟨hcu, hpair⟩
      by_contra hgu
      have hmem2 : s(u, v) ∈ (triGraph c).edgeFinset \ G.edgeFinset := by
        rw [Finset.mem_sdiff, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
          SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
        exact ⟨hcu, hgu⟩
      rw [he1, Finset.mem_singleton] at hmem2
      rw [Sym2.eq, Sym2.rel_iff'] at hmem2
      rcases hmem2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hpair (Or.inl ⟨rfl, rfl⟩)
      · exact hpair (Or.inr ⟨rfl, rfl⟩)

/-- 模板：完全三部图，或删去一条边。 -/
def IsTemplate (G : SimpleGraph (Fin n)) (c : Fin n → Fin 3) : Prop :=
  G = triGraph c ∨ ∃ x y, c x ≠ c y ∧ G = triGraphDel c x y

end AlbertsonTuran

end
