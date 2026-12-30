import Mathlib.Tactic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Extremal bound for `Q = K₁,₃ ⊔ K₂`-free graphs

Formalization of the elementary extremal bound in the sufficiency
proof of `adjacent-math/maximal-planar-ramsey/paper/`
`DisconnectedDiagonalClassification.md` in Infinilux/xiaoti-kuangzuo:

> every `n`-vertex graph containing no `Q = K₁,₃ ⊔ K₂` has at most
> `n` edges if `n ≥ 16`.

The proof is the paper's: if the maximum degree is at most `2`, the
degree sum gives at most `n` edges; if some vertex `v` has degree at
least `5`, every edge is incident with `v` (a disjoint edge together
with three neighbours of `v` avoiding its endpoints would form `Q`),
so there are at most `n - 1` edges; in the remaining case the
maximum degree is `3` or `4`, every edge meets the four vertices of
a claw, and each of those has degree at most `4`, giving at most
`16 ≤ n` edges.

Only this bound is formalized.  The classification of disconnected
diagonal Ramsey pairs, the maximal-planar application
(`3n - 6 > 2n`), and the obstruction constructions are not.

No `sorry`, no custom axioms.
-/

namespace MaximalPlanarRamsey

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj]

/-- `G` contains `Q = K₁,₃ ⊔ K₂` as a (not necessarily induced)
subgraph: a claw with centre `c` and distinct leaves `a, b, d`,
together with an edge `x-y` vertex-disjoint from the claw. -/
def ContainsQ (G : SimpleGraph V) : Prop :=
  ∃ c a b d x y : V,
    G.Adj c a ∧ G.Adj c b ∧ G.Adj c d ∧
    a ≠ b ∧ a ≠ d ∧ b ≠ d ∧
    G.Adj x y ∧ x ∉ ({c, a, b, d} : Finset V) ∧
    y ∉ ({c, a, b, d} : Finset V)

/-- A finset with at least three elements contains three distinct
elements. -/
theorem exists_three_distinct {s : Finset V} (hs : 3 ≤ s.card) :
    ∃ a b d : V, a ∈ s ∧ b ∈ s ∧ d ∈ s ∧ a ≠ b ∧ a ≠ d ∧ b ≠ d := by
  obtain ⟨a, ha⟩ : s.Nonempty :=
    Finset.card_pos.mp (by omega)
  have h1 : 2 ≤ (s.erase a).card := by
    rw [Finset.card_erase_of_mem ha]; omega
  obtain ⟨b, hb⟩ : (s.erase a).Nonempty :=
    Finset.card_pos.mp (by omega)
  have h2 : 1 ≤ ((s.erase a).erase b).card := by
    rw [Finset.card_erase_of_mem hb]; omega
  obtain ⟨d, hd⟩ : ((s.erase a).erase b).Nonempty :=
    Finset.card_pos.mp (by omega)
  simp only [Finset.mem_erase, ne_eq] at hb hd
  exact ⟨a, b, d, ha, hb.2, hd.2.2,
    fun h => hb.1 h.symm, fun h => hd.2.1 h.symm,
    fun h => hd.1 h.symm⟩

/-- **Extremal bound**: a `Q`-free graph on `n ≥ 16` vertices has at
most `n` edges. -/
theorem card_edgeFinset_le_of_not_containsQ
    (hn : 16 ≤ Fintype.card V) (hQ : ¬ ContainsQ G) :
    G.edgeFinset.card ≤ Fintype.card V := by
  by_cases hdeg5 : ∃ v : V, 5 ≤ G.degree v
  · -- Some vertex has degree at least 5: every edge is incident
    -- with it, so there are at most `n - 1` edges.
    obtain ⟨v, hv⟩ := hdeg5
    have hincident : G.edgeFinset ⊆ G.incidenceFinset v := by
      intro e he
      rw [SimpleGraph.mem_edgeFinset] at he
      rw [SimpleGraph.mem_incidenceFinset]
      refine ⟨he, ?_⟩
      induction e using Sym2.inductionOn with
      | _ x y =>
        rw [SimpleGraph.mem_edgeSet] at he
        by_contra hnot
        simp only [Sym2.mem_iff] at hnot
        push Not at hnot
        -- Three neighbours of `v` avoiding both endpoints `x, y`.
        have hcard : 3 ≤ ((G.neighborFinset v).erase x |>.erase y).card := by
          have h1 : (G.neighborFinset v).card = G.degree v :=
            G.card_neighborFinset_eq_degree v
          have h2 := Finset.pred_card_le_card_erase
            (s := G.neighborFinset v) (a := x)
          have h3 := Finset.pred_card_le_card_erase
            (s := (G.neighborFinset v).erase x) (a := y)
          omega
        obtain ⟨a, b, d, ha, hb, hd, hab, had, hbd⟩ :=
          exists_three_distinct hcard
        simp only [Finset.mem_erase, ne_eq,
          SimpleGraph.mem_neighborFinset] at ha hb hd
        exact hQ ⟨v, a, b, d, x, y,
          ha.2.2, hb.2.2, hd.2.2, hab, had, hbd, he,
          by simp [Ne.symm hnot.1, Ne.symm ha.2.1, Ne.symm hb.2.1, Ne.symm hd.2.1],
          by simp [Ne.symm hnot.2, Ne.symm ha.1, Ne.symm hb.1, Ne.symm hd.1]⟩
    calc G.edgeFinset.card ≤ (G.incidenceFinset v).card :=
          Finset.card_le_card hincident
      _ = G.degree v := G.card_incidenceFinset_eq_degree v
      _ ≤ Fintype.card V - 1 := by
          have := G.degree_lt_card_verts v
          omega
      _ ≤ Fintype.card V := Nat.sub_le _ _
  · -- All degrees are at most 4.
    push Not at hdeg5
    by_cases hdeg3 : ∃ v : V, 3 ≤ G.degree v
    · -- Maximum degree 3 or 4: every edge meets the four vertices
      -- of a claw, each of degree at most 4, so at most 16 edges.
      obtain ⟨v, hv⟩ := hdeg3
      have hcard : 3 ≤ (G.neighborFinset v).card := by
        rw [G.card_neighborFinset_eq_degree]; exact hv
      obtain ⟨a, b, d, ha, hb, hd, hab, had, hbd⟩ :=
        exists_three_distinct hcard
      rw [SimpleGraph.mem_neighborFinset] at ha hb hd
      set S : Finset V := {v, a, b, d} with hS
      have hScard : S.card ≤ 4 := by
        refine le_trans (Finset.card_insert_le _ _) ?_
        refine le_trans (Nat.add_le_add_right
          (Finset.card_insert_le _ _) 1) ?_
        refine le_trans (Nat.add_le_add_right
          (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) 1) ?_
        simp
      have hmeet : G.edgeFinset ⊆
          S.biUnion (fun s => G.incidenceFinset s) := by
        intro e he
        rw [SimpleGraph.mem_edgeFinset] at he
        induction e using Sym2.inductionOn with
        | _ x y =>
          rw [SimpleGraph.mem_edgeSet] at he
          by_cases hx : x ∈ S
          · exact Finset.mem_biUnion.mpr ⟨x, hx, by
              rw [SimpleGraph.mem_incidenceFinset]
              exact ⟨he, by simp⟩⟩
          · by_cases hy : y ∈ S
            · exact Finset.mem_biUnion.mpr ⟨y, hy, by
                rw [SimpleGraph.mem_incidenceFinset]
                exact ⟨he, by simp⟩⟩
            · exact absurd ⟨v, a, b, d, x, y, ha, hb, hd,
                hab, had, hbd, he, hx, hy⟩ hQ
      calc G.edgeFinset.card
          ≤ (S.biUnion (fun s => G.incidenceFinset s)).card :=
            Finset.card_le_card hmeet
        _ ≤ ∑ s ∈ S, (G.incidenceFinset s).card :=
            Finset.card_biUnion_le
        _ = ∑ s ∈ S, G.degree s := by
            refine Finset.sum_congr rfl fun s _ => ?_
            exact G.card_incidenceFinset_eq_degree s
        _ ≤ ∑ _s ∈ S, 4 := by
            refine Finset.sum_le_sum fun s _ => ?_
            have := hdeg5 s; omega
        _ = S.card * 4 := by simp [Finset.sum_const]
        _ ≤ 16 := by
            have : S.card * 4 ≤ 4 * 4 :=
              Nat.mul_le_mul_right 4 hScard
            omega
        _ ≤ Fintype.card V := hn
    · -- Maximum degree at most 2: the degree sum gives at most
      -- `n` edges.
      push Not at hdeg3
      have hsum : ∑ v : V, G.degree v = 2 * G.edgeFinset.card :=
        G.sum_degrees_eq_twice_card_edges
      have hle : ∑ v : V, G.degree v ≤ 2 * Fintype.card V := by
        calc ∑ v : V, G.degree v ≤ ∑ _v : V, 2 := by
              refine Finset.sum_le_sum fun v _ => ?_
              have := hdeg3 v; omega
          _ = 2 * Fintype.card V := by
              simp [Finset.sum_const, Finset.card_univ, mul_comm]
      omega

end MaximalPlanarRamsey
