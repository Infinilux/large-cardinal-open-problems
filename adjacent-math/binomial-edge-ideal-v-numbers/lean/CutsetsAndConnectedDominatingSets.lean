/-
Formalization of an elementary sub-result from
`adjacent-math/binomial-edge-ideal-v-numbers/paper/CutsetBoundaryProfiles.md`
("Graph-theoretic formulas for the two v-number bounds without the
noncomplete-component hypothesis").

What is formalized (all from §1–§2 of the paper, using the paper's
cutset convention: `R ⊊ V` is a cutset if every `x ∈ R` has neighbors
in at least two distinct connected components of `G[V ∖ R]`; in
particular `R = ∅` is a cutset):

1. A complete graph has no nonempty cutsets
   ("Complete graphs have no nonempty cutsets", end of §2).
2. The useful consequence stated after Lemma 1: if `U` is a connected
   dominating set of `G` and `R ∩ U = ∅`, then the remainder
   `G[V ∖ R]` is nonempty and connected (it contains `U`, and every
   other surviving vertex has a neighbor in `U`).
3. Consequently (the "conversely" direction of the characterization in
   the proof of Lemma 1) a connected dominating set meets every
   nonempty cutset: "any cutset disjoint from a connected dominating
   set has connected complement and hence must be empty".

What is NOT formalized: the separation lemma and the forward direction
of Lemma 1 (a set meeting every nonempty cutset of a connected
noncomplete graph is a connected dominating set), local admissibility
of lower transversals, the boundary profiles of §3, the two formulas
(5) and (7) for `v_S⁻(G)` and `v_S⁺(G)`, and everything about binomial
edge ideals / v-numbers themselves.
-/

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

namespace BinomialEdgeIdealVNumbers

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- The paper's cutset convention (§1): `R ⊊ V`, and every removed
vertex `x ∈ R` has neighbors in at least two distinct connected
components of the induced graph on the survivors `V ∖ R`. Distinctness
of components is expressed as non-reachability in `G.induce Rᶜ`. -/
def IsCutset (G : SimpleGraph V) (R : Set V) : Prop :=
  R ≠ Set.univ ∧
    ∀ x ∈ R, ∃ y z : V, ∃ hy : y ∉ R, ∃ hz : z ∉ R,
      G.Adj x y ∧ G.Adj x z ∧
        ¬ (G.induce Rᶜ).Reachable ⟨y, by simpa using hy⟩
          ⟨z, by simpa using hz⟩

/-- A connected dominating set, as in §2: nonempty, the induced graph
on it is connected (pairwise reachable), and every vertex outside it
has a neighbor in it. -/
def IsConnectedDominatingSet (G : SimpleGraph V) (U : Set V) : Prop :=
  U.Nonempty ∧
    (∀ a (ha : a ∈ U), ∀ b (hb : b ∈ U),
      (G.induce U).Reachable ⟨a, ha⟩ ⟨b, hb⟩) ∧
    ∀ v ∉ U, ∃ u ∈ U, G.Adj v u

/-- §2, end: complete graphs have no nonempty cutsets. The survivors
induce a complete graph, hence lie in a single component. -/
theorem eq_empty_of_isCutset_of_complete (hG : G = ⊤) {R : Set V}
    (hR : IsCutset G R) : R = ∅ := by
  by_contra hne
  obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hne
  obtain ⟨-, hcut⟩ := hR
  obtain ⟨y, z, hy, hz, -, -, hreach⟩ := hcut x hx
  -- (hy, hz unused: completeness alone joins the two neighbors)
  apply hreach
  by_cases hyz : y = z
  · subst hyz
    exact Reachable.refl _
  · apply Adj.reachable
    show G.Adj y z
    rw [hG]
    exact hyz

/-- The useful consequence after Lemma 1 (§2): deleting a set `R`
disjoint from a connected dominating set `U` leaves a nonempty
connected remainder. Every surviving vertex either lies in `U` or has
a neighbor in `U`, and `U` itself stays connected. -/
theorem remainder_connected_of_disjoint_cds {U R : Set V}
    (hU : IsConnectedDominatingSet G U) (hdisj : Disjoint R U) :
    (Rᶜ).Nonempty ∧
      ∀ a (ha : a ∈ Rᶜ), ∀ b (hb : b ∈ Rᶜ),
        (G.induce Rᶜ).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
  obtain ⟨⟨u₀, hu₀⟩, hconn, hdom⟩ := hU
  have hUR : U ⊆ Rᶜ := by
    intro u hu
    simp only [Set.mem_compl_iff]
    exact fun huR => Set.disjoint_left.mp hdisj huR hu
  -- Every surviving vertex reaches some vertex of `U` inside the remainder.
  have key : ∀ a (ha : a ∈ Rᶜ), ∃ u, ∃ hu : u ∈ U,
      (G.induce Rᶜ).Reachable ⟨a, ha⟩ ⟨u, hUR hu⟩ := by
    intro a ha
    by_cases haU : a ∈ U
    · exact ⟨a, haU, Reachable.refl _⟩
    · obtain ⟨u, hu, hadj⟩ := hdom a haU
      exact ⟨u, hu, Adj.reachable hadj⟩
  refine ⟨⟨u₀, hUR hu₀⟩, fun a ha b hb => ?_⟩
  obtain ⟨ua, hua, hra⟩ := key a ha
  obtain ⟨ub, hub, hrb⟩ := key b hb
  -- The `U`-internal path lifts to the remainder along the inclusion.
  have lift : (G.induce Rᶜ).Reachable ⟨ua, hUR hua⟩ ⟨ub, hUR hub⟩ := by
    obtain ⟨p⟩ := hconn ua hua ub hub
    exact ⟨p.map (⟨fun w => ⟨w.1, hUR w.2⟩, fun {w w'} h => h⟩ :
      G.induce U →g G.induce Rᶜ)⟩
  exact (hra.trans lift).trans hrb.symm

/-- The "conversely" direction of the characterization in the proof of
Lemma 1 (§2): a connected dominating set meets every nonempty
cutset. Equivalently, a cutset disjoint from a connected dominating
set must be empty, since its complement is connected. -/
theorem eq_empty_of_isCutset_disjoint_cds {U R : Set V}
    (hU : IsConnectedDominatingSet G U) (hR : IsCutset G R)
    (hdisj : Disjoint R U) : R = ∅ := by
  by_contra hne
  obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hne
  obtain ⟨y, z, hy, hz, -, -, hreach⟩ := hR.2 x hx
  exact hreach
    ((remainder_connected_of_disjoint_cds hU hdisj).2 y (by simpa using hy)
      z (by simpa using hz))

/-- Restatement: every nonempty cutset intersects every connected
dominating set. -/
theorem nonempty_inter_of_isCutset_cds {U R : Set V}
    (hU : IsConnectedDominatingSet G U) (hR : IsCutset G R)
    (hne : R.Nonempty) : (R ∩ U).Nonempty := by
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty] at hempty
  have hdisj : Disjoint R U := Set.disjoint_iff_inter_eq_empty.mpr hempty
  rw [eq_empty_of_isCutset_disjoint_cds hU hR hdisj] at hne
  exact Set.not_nonempty_empty hne

end BinomialEdgeIdealVNumbers
