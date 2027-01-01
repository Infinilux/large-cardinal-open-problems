/-
Formalization of one elementary step from
`adjacent-math/strong-equistability/paper/SubstitutionCounterexample.md`
("Strongly equistable graphs are not closed under substitution").

What is formalized here (Section 1, the cubic degree-counting step):
* For a finite cubic graph `G` and a vertex subset `U`, the number of
  boundary edges of `U` (counted from the `U` side, which equals the cut
  size `|δ_G(U)|`) plus twice the number of edges inside `U` equals
  `3 * |U|`.
* Consequently, if the induced subgraph on `U` is a tree (connected and
  acyclic, nonempty), then `|δ_G(U)| = |U| + 2`, exactly as stated in the
  paper ("A connected acyclic U in cubic H has cut size |U| + 2").
* Hence if moreover `|δ_G(U)| ≤ 3`, then `U` is a singleton
  ("so it is a singleton if its cut size <= 3").

What is NOT formalized: the construction of the 34-vertex graph `H`
(Heawood graph, dodecahedron, subdivision, bridge), the cut properties of
the Heawood and dodecahedral graphs, the required property of `H` for
bipartite `U` containing a cycle, the strong equistability of the
complement of the line graph (Section 2), and the substitution
counterexample (Section 3). The forest formula `t + 2k` for a forest side
with `k` components is also not formalized; only the connected case
(`k = 1`) used for acyclic `U` is proved.
-/
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

namespace StrongEquistability

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj]

/-- The number of boundary edges of `U`, counted from the `U` side:
the sum over `u ∈ U` of the number of neighbours of `u` outside `U`.
This is the cut size `|δ_G(U)|` of the paper. -/
def cutCount (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) : ℕ :=
  ∑ u ∈ U, #(G.neighborFinset u \ U)

/-- Degree counting in a cubic graph: boundary edges plus twice the
internal edges equals `3 * |U|`. -/
theorem cutCount_add_two_mul_card_edgeFinset_induce
    (hcubic : ∀ v, G.degree v = 3) (U : Finset V) :
    cutCount G U + 2 * #(G.induce (U : Set V)).edgeFinset = 3 * #U := by
  classical
  -- Internal neighbour counts are the degrees in the induced subgraph.
  have hdeg : ∀ u : (U : Set V), (G.induce (U : Set V)).degree u
      = #(G.neighborFinset u.val ∩ U) := by
    intro u
    rw [← card_neighborFinset_eq_degree]
    apply Finset.card_bij (fun x _ => x.val)
    · intro x hx
      simp only [mem_neighborFinset, induce_adj] at hx
      simp only [Finset.mem_inter, mem_neighborFinset]
      exact ⟨hx, x.property⟩
    · intro x _ y _ hxy
      exact Subtype.ext hxy
    · intro y hy
      simp only [Finset.mem_inter, mem_neighborFinset] at hy
      exact ⟨⟨y, hy.2⟩, by
        simp only [mem_neighborFinset, induce_adj]
        exact hy.1, rfl⟩
  have hinternal : (∑ u ∈ U, #(G.neighborFinset u ∩ U))
      = 2 * #(G.induce (U : Set V)).edgeFinset := by
    rw [← (G.induce (U : Set V)).sum_degrees_eq_twice_card_edges]
    simp_rw [hdeg]
    rw [Finset.univ_eq_attach]
    exact (Finset.sum_attach U _).symm
  have hsplit : cutCount G U + (∑ u ∈ U, #(G.neighborFinset u ∩ U))
      = ∑ _u ∈ U, 3 := by
    rw [cutCount, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro u _
    rw [Finset.card_sdiff_add_card_inter, ← degree, hcubic u]
  rw [← hinternal]
  rw [hsplit, Finset.sum_const, smul_eq_mul, mul_comm]

/-- Main statement (paper, Section 1): a connected acyclic vertex subset
`U` of a cubic graph has cut size `|U| + 2`. Connectedness and acyclicity
of the induced subgraph are packaged as `IsTree` (which also gives
nonemptiness). -/
theorem cutCount_eq_card_add_two_of_isTree
    (hcubic : ∀ v, G.degree v = 3) (U : Finset V)
    (hU : (G.induce (U : Set V)).IsTree) :
    cutCount G U = #U + 2 := by
  have hcount := cutCount_add_two_mul_card_edgeFinset_induce hcubic U
  have hedge := hU.card_edgeFinset
  have hcardU : Fintype.card (U : Set V) = #U := by simp
  rw [hcardU] at hedge
  omega

/-- Corollary (paper, Section 1): such a `U` with cut size at most `3`
consists of just one vertex. -/
theorem eq_singleton_of_isTree_of_cutCount_le_three
    (hcubic : ∀ v, G.degree v = 3) (U : Finset V)
    (hU : (G.induce (U : Set V)).IsTree)
    (hcut : cutCount G U ≤ 3) :
    ∃ a, U = {a} := by
  have hcount := cutCount_add_two_mul_card_edgeFinset_induce hcubic U
  have hedge := hU.card_edgeFinset
  have hcardU : Fintype.card (U : Set V) = #U := by simp
  rw [hcardU] at hedge
  have hcard : #U = 1 := by omega
  exact Finset.card_eq_one.mp hcard

end StrongEquistability
