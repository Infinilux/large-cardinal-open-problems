/-
Sidestepping domination and exact graph optimization
(adjacent-math/sidestep-complexity/paper/DominationAndExactOptimization.md)

Scope of this formalization: only the elementary graph construction in the
Q4 paragraph and its exact optima.  The vertices are partitioned into `k`
nonempty groups (encoded by a group map `grp : V → Fin k` together with a
representative `rep i` in each group).  Completing every group to a clique
and removing all edges among the representatives yields the disjoint union
of the group cliques (`fiberAdj`): the representatives form an independent
set of size `k`, and no independent set is larger since each group is a
clique, so the independence number is exactly `k`; the complement of the
representatives is a minimum vertex cover of size `N - k`; and the groups
form a minimum clique cover with `k` cliques.  The dual construction
(`dualAdj`: groups independent, representatives pairwise joined) has the
representatives as a `k`-clique and admits a proper coloring with `k` colors
(the group index), so its chromatic number is exactly `k`.

Adjacency is kept as a plain symmetric irreflexive relation and independent
sets / cliques are stated via `Set.Pairwise`, to keep imports light.
Not formalized: the balanced group sizes and the edit-distance bounds
(maximum-degree and edge-edit), the NP-hardness / sidestep complexity
statements (Q3 and the hardness half of Q4), and the cited literature
results.  No sorry, no custom axioms.
-/
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card

namespace SidestepFiber

variable {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
variable (grp : V → Fin k) (rep : Fin k → V) (hrep : ∀ i, grp (rep i) = i)

/-- The Q4 modified graph: every group completed to a clique, no edges
between different groups (in particular none among the representatives). -/
def fiberAdj (u v : V) : Prop := u ≠ v ∧ grp u = grp v

/-- The dual construction: groups independent, representatives pairwise
joined, all other vertices isolated. -/
def dualAdj (u v : V) : Prop :=
  u ≠ v ∧ (∃ i, u = rep i) ∧ ∃ j, v = rep j

/-- An independent set for an adjacency relation. -/
def IsIndep (Adj : V → V → Prop) (s : Finset V) : Prop :=
  (s : Set V).Pairwise (fun u v => ¬ Adj u v)

/-- A clique for an adjacency relation. -/
def IsClique (Adj : V → V → Prop) (s : Finset V) : Prop :=
  (s : Set V).Pairwise Adj

/-- A vertex cover: every edge has an endpoint in the set. -/
def IsVertexCover (Adj : V → V → Prop) (s : Finset V) : Prop :=
  ∀ u v, Adj u v → u ∈ s ∨ v ∈ s

include grp hrep in
theorem rep_injective : Function.Injective rep := by
  intro i j hij
  have h := congrArg grp hij
  rwa [hrep i, hrep j] at h

include grp hrep in
/-- The representatives, as a finset, have cardinality `k`. -/
theorem card_rep_image : (Finset.univ.image rep).card = k := by
  rw [Finset.card_image_of_injective _ (rep_injective grp rep hrep),
    Finset.card_univ, Fintype.card_fin]

include hrep in
/-- The representatives form an independent set in the fiber graph. -/
theorem isIndep_rep_image :
    IsIndep (fiberAdj grp) (Finset.univ.image rep) := by
  intro u hu v hv huv hadj
  simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ] at hu hv
  obtain ⟨i, rfl⟩ := hu
  obtain ⟨j, rfl⟩ := hv
  apply huv
  have h : i = j := by
    have h2 := hadj.2
    rwa [hrep i, hrep j] at h2
  rw [h]

/-- Every independent set in the fiber graph has at most `k` vertices:
at most one per group, since each group is a clique. -/
theorem card_le_of_isIndep {s : Finset V}
    (hs : IsIndep (fiberAdj grp) s) : s.card ≤ k := by
  have hinj : Set.InjOn grp s := by
    intro u hu v hv huv
    by_contra hne
    exact hs (Finset.mem_coe.mpr hu) (Finset.mem_coe.mpr hv) hne ⟨hne, huv⟩
  calc s.card = (s.image grp).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ Fintype.card (Fin k) := Finset.card_le_univ _
    _ = k := Fintype.card_fin k

include rep hrep in
/-- The independence number of the fiber graph is exactly `k`: there is an
independent set of size `k` and none larger. -/
theorem indepNum_fiber :
    (∃ s : Finset V, IsIndep (fiberAdj grp) s ∧ s.card = k) ∧
    ∀ s : Finset V, IsIndep (fiberAdj grp) s → s.card ≤ k :=
  ⟨⟨Finset.univ.image rep, isIndep_rep_image grp rep hrep,
    card_rep_image grp rep hrep⟩,
   fun _ hs => card_le_of_isIndep grp hs⟩

include hrep in
/-- The complement of the representatives is a vertex cover of the
fiber graph. -/
theorem isVertexCover_compl_rep :
    IsVertexCover (fiberAdj grp) (Finset.univ.image rep)ᶜ := by
  intro u v hadj
  by_contra h
  push_neg at h
  obtain ⟨hu, hv⟩ := h
  rw [Finset.mem_compl, not_not] at hu hv
  exact isIndep_rep_image grp rep hrep
    (Finset.mem_coe.mpr hu) (Finset.mem_coe.mpr hv) hadj.1 hadj

/-- Every vertex cover of the fiber graph has at least `N - k` vertices,
since its complement is independent. -/
theorem card_vertexCover_ge {s : Finset V}
    (hs : IsVertexCover (fiberAdj grp) s) :
    Fintype.card V - k ≤ s.card := by
  have hindep : IsIndep (fiberAdj grp) sᶜ := by
    intro u hu v hv _ hadj
    rw [Finset.mem_coe, Finset.mem_compl] at hu hv
    rcases hs u v hadj with h | h
    · exact hu h
    · exact hv h
  have h1 := card_le_of_isIndep grp hindep
  have h2 : sᶜ.card + s.card = Fintype.card V := by
    rw [Finset.card_compl]
    exact Nat.sub_add_cancel (Finset.card_le_univ s)
  omega

include grp hrep in
/-- The complement of the representatives is a minimum vertex cover,
of size exactly `N - k`. -/
theorem card_compl_rep : (Finset.univ.image rep)ᶜ.card = Fintype.card V - k := by
  rw [Finset.card_compl, card_rep_image grp rep hrep]

/-- Each group is a clique in the fiber graph. -/
theorem isClique_group (i : Fin k) :
    IsClique (fiberAdj grp) (Finset.univ.filter (fun v => grp v = i)) := by
  intro u hu v hv huv
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
    at hu hv
  exact ⟨huv, by rw [hu, hv]⟩

include rep hrep in
/-- Any clique cover of the fiber graph has at least `k` cliques: the
representatives are pairwise nonadjacent, so no clique contains two. -/
theorem card_cliqueCover_ge {𝒞 : Finset (Finset V)}
    (hclique : ∀ c ∈ 𝒞, IsClique (fiberAdj grp) c)
    (hcover : ∀ v : V, ∃ c ∈ 𝒞, v ∈ c) : k ≤ 𝒞.card := by
  classical
  choose f hf hmem using fun i => hcover (rep i)
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have hrepne : rep i ≠ rep j :=
      fun h => hne (rep_injective grp rep hrep h)
    have hadj := hclique (f i) (hf i)
      (Finset.mem_coe.mpr (hmem i))
      (Finset.mem_coe.mpr (hij ▸ hmem j)) hrepne
    have h := hadj.2
    rw [hrep i, hrep j] at h
    exact hne h
  calc k = Fintype.card (Fin k) := (Fintype.card_fin k).symm
    _ ≤ 𝒞.card := by
        rw [← Finset.card_univ]
        exact Finset.card_le_card_of_injOn f
          (fun i _ => hf i) (fun i _ j _ hij => hinj hij)

/-- The representatives form a clique in the dual graph. -/
theorem isClique_rep_image_dual :
    IsClique (dualAdj rep) (Finset.univ.image rep) := by
  intro u hu v hv huv
  simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ] at hu hv
  obtain ⟨i, rfl⟩ := hu
  obtain ⟨j, rfl⟩ := hv
  exact ⟨huv, ⟨i, rfl⟩, j, rfl⟩

include hrep in
/-- The group index is a proper coloring of the dual graph with `k` colors:
adjacent vertices are distinct representatives, hence in distinct groups. -/
theorem coloring_dual : ∀ u v, dualAdj rep u v → grp u ≠ grp v := by
  rintro u v ⟨hne, ⟨i, rfl⟩, ⟨j, rfl⟩⟩ h
  rw [hrep i, hrep j] at h
  exact hne (by rw [h])

include grp hrep in
/-- Any proper coloring of the dual graph is injective on the
representatives, so it uses at least `k` colors. -/
theorem injective_coloring_rep {c : V → Fin k}
    (hc : ∀ u v, dualAdj rep u v → c u ≠ c v) :
    Function.Injective (c ∘ rep) := by
  intro i j hij
  by_contra hne
  have hrepne : rep i ≠ rep j :=
    fun h => hne (rep_injective grp rep hrep h)
  exact hc (rep i) (rep j) ⟨hrepne, ⟨i, rfl⟩, j, rfl⟩ hij

end SidestepFiber
