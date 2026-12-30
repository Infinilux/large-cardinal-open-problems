import Mathlib.Tactic.Push
import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
# Maximum cut gain above the spanning star equals the independence number

Formalization of the elementary gain identity in
`adjacent-math/maxcut-maxst/paper/WeightedHardness.md` in
Infinilux/xiaoti-kuangzuo.  In the paper's reduction, moving a subset
`S` of the vertices of a finite simple graph `H` to the centre's side
of the cut gains

  `e_H(S, V(H) \ S) - ∑ v ∈ S, (deg_H v - 1) = |S| - 2 * e_H(S)`

relative to the spanning star, where `e_H(S)` is the number of edges
with both ends in `S`.  The paper then observes:

> If `H[S]` contains an edge, choose an endpoint of positive induced
> degree `d_S(v)` and remove it from `S`; the expression increases by
> `2 * d_S(v) - 1 ≥ 1`.  Repeatedly removing such a vertex reaches an
> independent set, where the expression is its size.  Conversely any
> independent set `S` realizes gain `|S|`.  Hence the maximum excess
> weight is exactly `α(H)`.

This file formalizes exactly that identity:

  `max_S (|S| - 2 * e_H(S)) = α(H) = max_{I independent} |I|`,

with `α(H)` Mathlib's `SimpleGraph.indepNum`.  The weighted MaxCut
construction, the maximum spanning tree argument, and the
W[1]-hardness conclusion are not formalized.

No `sorry`, no custom axioms.
-/

namespace MaxCutMaxST

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V}
  [DecidableRel H.Adj]

/-- The edges of `H` with both ends in `S`; its cardinality is the
paper's `e_H(S)`. -/
noncomputable def internalEdges (H : SimpleGraph V) (S : Finset V) :
    Finset (Sym2 V) :=
  @Finset.filter _ (fun e => e ∈ H.edgeSet ∧ ∀ v ∈ e, v ∈ S)
    (Classical.decPred _) Finset.univ

/-- The gain `|S| - 2 * e_H(S)` of moving `S` to the centre's side. -/
noncomputable def gain (H : SimpleGraph V) (S : Finset V) : ℤ :=
  S.card - 2 * (internalEdges H S).card

theorem mem_internalEdges {e : Sym2 V} {S : Finset V} :
    e ∈ internalEdges H S ↔ e ∈ H.edgeSet ∧ ∀ v ∈ e, v ∈ S := by
  simp [internalEdges]

/-- An independent set spans no internal edge. -/
theorem internalEdges_eq_empty_of_isIndepSet {S : Finset V}
    (hS : H.IsIndepSet S) : internalEdges H S = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  rintro ⟨a, b⟩ he
  rw [mem_internalEdges] at he
  exact hS (he.2 a (Sym2.mem_mk_left a b)) (he.2 b (Sym2.mem_mk_right a b))
    (H.ne_of_adj he.1) he.1

/-- The gain of an independent set is its size. -/
theorem gain_of_isIndepSet {S : Finset V} (hS : H.IsIndepSet S) :
    gain H S = S.card := by
  simp [gain, internalEdges_eq_empty_of_isIndepSet hS]

/-- Deleting a vertex `v ∈ S` removes exactly the internal edges
incident with `v`, one for each neighbour of `v` inside `S`. -/
theorem card_internalEdges_erase_add {S : Finset V} {v : V} (hv : v ∈ S) :
    (internalEdges H (S.erase v)).card + (S.filter (H.Adj v)).card
      = (internalEdges H S).card := by
  classical
  have hdecomp : internalEdges H S
      = internalEdges H (S.erase v)
        ∪ (S.filter (H.Adj v)).image (fun w => s(v, w)) := by
    ext e
    obtain ⟨a, b⟩ := e
    simp only [mem_internalEdges, SimpleGraph.mem_edgeSet, Finset.mem_union,
      Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨hadj, hmem⟩
      have ha : a ∈ S := hmem a (Sym2.mem_mk_left a b)
      have hb : b ∈ S := hmem b (Sym2.mem_mk_right a b)
      by_cases hav : a = v
      · right
        exact ⟨b, ⟨hb, hav ▸ hadj⟩, by rw [← hav]⟩
      · by_cases hbv : b = v
        · right
          refine ⟨a, ⟨ha, ?_⟩, ?_⟩
          · rw [← hbv]; exact hadj.symm
          · rw [Sym2.eq_iff]; exact Or.inr ⟨hbv.symm, rfl⟩
        · left
          refine ⟨hadj, fun x hx => ?_⟩
          rw [Finset.mem_erase]
          have hxS : x ∈ S := hmem x hx
          refine ⟨?_, hxS⟩
          -- `x` is one of the two ends `a`, `b`, neither of which is `v`.
          rw [Sym2.mem_iff] at hx
          rcases hx with rfl | rfl
          · exact hav
          · exact hbv
    · rintro (⟨hadj, hmem⟩ | ⟨w, ⟨hwS, hvw⟩, hw⟩)
      · refine ⟨hadj, fun x hx => (Finset.mem_erase.mp (hmem x hx)).2⟩
      · rw [Sym2.eq_iff] at hw
        rcases hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hvw, by
            intro x hx
            rw [Sym2.mem_iff] at hx
            rcases hx with rfl | rfl
            · exact hv
            · exact hwS⟩
        · exact ⟨hvw.symm, by
            intro x hx
            rw [Sym2.mem_iff] at hx
            rcases hx with rfl | rfl
            · exact hwS
            · exact hv⟩
  have hdisj : Disjoint (internalEdges H (S.erase v))
      ((S.filter (H.Adj v)).image (fun w => s(v, w))) := by
    rw [Finset.disjoint_left]
    rintro e he he'
    rw [Finset.mem_image] at he'
    obtain ⟨w, -, rfl⟩ := he'
    rw [mem_internalEdges] at he
    exact (Finset.mem_erase.mp (he.2 v (Sym2.mem_mk_left v w))).1 rfl
  have hinj : Set.InjOn (fun w => s(v, w)) (S.filter (H.Adj v)) := by
    intro w₁ hw₁ w₂ hw₂ h
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hw₁ hw₂
    rw [Sym2.eq_iff] at h
    rcases h with ⟨-, h⟩ | ⟨h₁, h₂⟩
    · exact h
    · -- `w₁ = v` contradicts `H.Adj v w₁`.
      exact absurd (h₂ ▸ hw₁.2) H.irrefl
  rw [hdecomp, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injOn hinj]

/-- Removing a vertex of positive induced degree strictly increases
the gain, by `2 * d_S(v) - 1 ≥ 1` as in the paper. -/
theorem gain_lt_gain_erase {S : Finset V} {v : V} (hv : v ∈ S)
    (hd : 0 < (S.filter (H.Adj v)).card) :
    gain H S < gain H (S.erase v) := by
  have hcard : (S.erase v).card + 1 = S.card := Finset.card_erase_add_one hv
  have hedge := card_internalEdges_erase_add (H := H) hv
  unfold gain
  omega

/-- Every set `S` can be thinned to an independent set whose size is
at least the gain of `S`: repeatedly delete an endpoint of an
internal edge, which only increases the gain. -/
theorem exists_isIndepSet_gain_le (S : Finset V) :
    ∃ I : Finset V, H.IsIndepSet I ∧ gain H S ≤ I.card := by
  induction h : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    by_cases hS : H.IsIndepSet S
    · exact ⟨S, hS, le_of_eq (gain_of_isIndepSet hS)⟩
    · -- `S` contains an edge `a-b`; delete `a`.
      rw [SimpleGraph.isIndepSet_iff, Set.Pairwise] at hS
      push Not at hS
      obtain ⟨a, haS, b, hbS, hab, hadj⟩ := hS
      have hd : 0 < (S.filter (H.Adj a)).card := by
        rw [Finset.card_pos]
        exact ⟨b, Finset.mem_filter.mpr ⟨hbS, hadj⟩⟩
      have hlt : (S.erase a).card < n := by
        rw [← h]
        exact Finset.card_erase_lt_of_mem haS
      obtain ⟨I, hI, hle⟩ := ih _ hlt (S.erase a) rfl
      exact ⟨I, hI, le_trans (le_of_lt (gain_lt_gain_erase haS hd)) hle⟩

/-- The gain of every set is at most the independence number. -/
theorem gain_le_indepNum (S : Finset V) : gain H S ≤ H.indepNum := by
  obtain ⟨I, hI, hle⟩ := exists_isIndepSet_gain_le (H := H) S
  refine le_trans hle ?_
  exact_mod_cast hI.card_le_indepNum

/-- The independence number is realized as the gain of a maximum
independent set. -/
theorem exists_gain_eq_indepNum :
    ∃ S : Finset V, gain H S = H.indepNum := by
  obtain ⟨I, hI⟩ := H.exists_isNIndepSet_indepNum
  exact ⟨I, by rw [gain_of_isIndepSet hI.isIndepSet, hI.card_eq]⟩

/-- Main identity: the maximum gain `max_S (|S| - 2 * e_H(S))` equals
the independence number `α(H) = max_{I independent} |I|`. -/
theorem max_gain_eq_indepNum :
    Finset.univ.sup' ⟨∅, Finset.mem_univ ∅⟩ (gain H) = H.indepNum := by
  apply le_antisymm
  · apply Finset.sup'_le
    intro S _
    exact gain_le_indepNum S
  · obtain ⟨S, hS⟩ := exists_gain_eq_indepNum (H := H)
    rw [← hS]
    exact Finset.le_sup' (gain H) (Finset.mem_univ S)

end MaxCutMaxST
