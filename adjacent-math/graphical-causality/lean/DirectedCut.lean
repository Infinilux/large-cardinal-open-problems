/-
Formalization of §1 (cut description, first paragraph) of
`adjacent-math/graphical-causality/paper/BiCausalCutFacets.md`
in Infinilux/xiaoti-kuangzuo.

Scope: only the elementary digraph fact used there — a digraph is not
strongly connected iff it omits every arc of some directed cut
`C_S = {(i,j) : i ∈ S, j ∉ S}` for a nonempty proper `S`.
The polytope descriptions, facet classification (§2–§3) and the
polynomial-time membership test (§4) are NOT formalized.

Here a digraph is a relation `Adj : V → V → Prop` on an arbitrary
vertex type `V` (the paper takes `V = [n]`, `n ≥ 2`; the statement
needs neither finiteness nor `n ≥ 2`), strong connectivity is
`∀ u v, Relation.ReflTransGen Adj u v`, and "omits every arc of `C_S`"
is `∀ u ∈ S, ∀ v ∉ S, ¬ Adj u v`.
-/

import Mathlib.Logic.Relation
import Mathlib.Data.Set.Basic

namespace GraphicalCausality

open Relation

variable {V : Type*} {Adj : V → V → Prop}

/-- Reachability cannot leave a set with no outgoing arcs. -/
theorem mem_of_reflTransGen {S : Set V}
    (hS : ∀ u ∈ S, ∀ v ∉ S, ¬ Adj u v) {a b : V}
    (hab : ReflTransGen Adj a b) (ha : a ∈ S) : b ∈ S := by
  induction hab with
  | refl => exact ha
  | tail _ hbc ih =>
      exact Classical.byContradiction fun hb => hS _ ih _ hb hbc

/-- §1 cut characterization: a digraph is not strongly connected iff
there is a nonempty proper vertex set `S` with no arc leaving `S`,
i.e. the digraph omits every arc of the directed cut `C_S`. -/
theorem not_stronglyConnected_iff_exists_cut :
    (¬ ∀ u v, ReflTransGen Adj u v) ↔
      ∃ S : Set V, S.Nonempty ∧ S ≠ Set.univ ∧
        ∀ u ∈ S, ∀ v ∉ S, ¬ Adj u v := by
  constructor
  · intro h
    obtain ⟨u, hu⟩ := not_forall.mp h
    obtain ⟨v, huv⟩ := not_forall.mp hu
    -- `S` = vertices reachable from `u`, as in the paper.
    refine ⟨{w | ReflTransGen Adj u w}, ⟨u, ReflTransGen.refl⟩, ?_, ?_⟩
    · intro hS
      exact huv (by
        have : v ∈ ({w | ReflTransGen Adj u w} : Set V) := by
          rw [hS]; exact Set.mem_univ v
        exact this)
    · intro a ha b hb hab
      exact hb (ha.tail hab)
  · rintro ⟨S, ⟨u, hu⟩, hS, hcut⟩ hstrong
    obtain ⟨v, hv⟩ : ∃ v, v ∉ S :=
      Classical.byContradiction fun hcon =>
        hS (Set.eq_univ_of_forall fun v =>
          Classical.byContradiction fun hv => hcon ⟨v, hv⟩)
    exact hv (mem_of_reflTransGen hcut (hstrong u v) hu)

end GraphicalCausality
