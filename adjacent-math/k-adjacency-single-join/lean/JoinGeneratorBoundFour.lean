/-
Formalization of the `k = 4` generating-set upper bound from
`adjacent-math/k-adjacency-single-join/paper/SingleVertexJoinExcess.md`
(§1, the first inequality of (1), i.e. the case `k = 4` of the Theorem),
in existence form.

Scope and encoding
------------------
For a finite simple graph `H` and a vertex `x`, the paper writes
`B_x = V(H) \ N_H(x)` for the closed non-neighborhood of `x`.  The set of
landmarks distinguishing distinct `x y` is
`C_H(x, y) = (B_x △ B_y) ∪ {x, y}`, and for the join `J = K₁ + H` with new
universal vertex `z` one has `C_J(x, y) = C_H(x, y)` and
`C_J(z, x) = {z} ∪ B_x` (equation (3) of the paper).

We abstract `H` by an arbitrary family `B : V → Finset V` with `x ∈ B x`
(the symmetry `y ∈ B x ↔ x ∈ B y` of a genuine graph is not needed for
this bound), and define distinguishing sets and `4`-adjacency generators
directly from `B`.  The join is encoded on `Option V` with `z = none`.

Main theorem (`exists_join_generator_card_le`): if `S` is a `4`-adjacency
generator for `H`, `s = |S|`, and `|B_x| ≥ 3` for every `x` (the paper's
feasibility consequence `|B_x| ≥ k - 1`), then `J` has a `4`-adjacency
generator `T` with

  `|T| ≤ s + max 4 (1 + s / 2)`.

Applied to a minimum `S` this is the paper's
`adim₄(J) - adim₄(H) ≤ max {4, 1 + ⌊s/2⌋}`; the minimum-cardinality
function `adim₄` itself is not defined here.

The proof follows the paper: with `A_x = S ∩ B_x`, a vertex is deficient
when `|A_x| ≤ 2`.  Equation (5) of the paper gives, for distinct `x y`,
`4 ≤ |A_x| + |A_y| - |A_x ∩ A_y|`.  Hence a deficient set of size `< 2`
is the unique deficient set (repair cost `≤ 3`), and otherwise all
deficient sets have size exactly `2` and are pairwise disjoint, so there
are at most `⌊s/2⌋` of them (repair cost `≤ ⌊s/2⌋`).  Adding `z` gives
the bound.

Not formalized: the case `k = 5`, the exact excess `E₄(s)` and its lower
bound, the eleven-vertex example, and the small-excess companion note.
-/

import Mathlib.Data.Finset.Card
import Mathlib.Tactic

namespace KAdjacencySingleJoin

variable {V : Type*} [Fintype V] [DecidableEq V] {B : V → Finset V}

/-- Distinguishing set of two distinct vertices, from the closed
non-neighborhoods: `C_H(x, y) = (B_x △ B_y) ∪ {x, y}`. -/
def distinguish (B : V → Finset V) (x y : V) : Finset V :=
  (B x \ B y) ∪ (B y \ B x) ∪ {x, y}

/-- `S` is a `4`-adjacency generator: every pair of distinct vertices is
distinguished by at least four landmarks of `S`. -/
def IsGenerator (B : V → Finset V) (S : Finset V) : Prop :=
  ∀ x y : V, x ≠ y → 4 ≤ (distinguish B x y ∩ S).card

/-- `T` is a `4`-adjacency generator for the join `K₁ + H`, encoded on
`Option V` with the new universal vertex `z = none`: old pairs keep their
distinguishing sets, and `C_J(z, x) = {z} ∪ B_x`. -/
def IsJoinGenerator (B : V → Finset V) (T : Finset (Option V)) : Prop :=
  (∀ x y : V, x ≠ y → 4 ≤ ((distinguish B x y).image some ∩ T).card) ∧
    ∀ x : V, 4 ≤ (({none} ∪ (B x).image some) ∩ T).card

/-- Equation (4) of the paper: `S ∩ C_H(x, y)` is the symmetric difference
of `A_x = S ∩ B_x` and `A_y = S ∩ B_y`, together with the endpoints in
`S`.  (Stated with the intersection on the other side.) -/
theorem distinguish_inter_eq (S : Finset V) (x y : V) :
    distinguish B x y ∩ S =
      ((S ∩ B x) \ (S ∩ B y)) ∪ ((S ∩ B y) \ (S ∩ B x)) ∪ ({x, y} ∩ S) := by
  ext w
  simp only [distinguish, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff,
    Finset.mem_insert, Finset.mem_singleton]
  tauto

/-- The key estimate behind equation (5) of the paper: for distinct
`x y` distinguished at least four times by `S`,
`4 ≤ |A_x| + |A_y| - |A_x ∩ A_y|` where `A_x = S ∩ B_x`.
Indeed `|A_x △ A_y| = |A_x| + |A_y| - 2|A_x ∩ A_y|`, and the endpoints
of `{x, y} ∩ S` not already in the symmetric difference lie in
`A_x ∩ A_y` (using `x ∈ B_x`, `y ∈ B_y`). -/
theorem four_le_card_add_card_sub_card_inter (hB : ∀ x, x ∈ B x)
    {S : Finset V} (hS : IsGenerator B S) {x y : V} (hxy : x ≠ y) :
    4 ≤ (S ∩ B x).card + (S ∩ B y).card - ((S ∩ B x) ∩ (S ∩ B y)).card := by
  set A := S ∩ B x with hA
  set C := S ∩ B y with hC
  have hgen := hS x y hxy
  rw [distinguish_inter_eq, ← hA, ← hC] at hgen
  -- The extra endpoints lie in `A ∩ C` or in the symmetric difference.
  have hsub : {x, y} ∩ S ⊆ (A \ C) ∪ (C \ A) ∪ (A ∩ C) := by
    intro w hw
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hw
    obtain ⟨rfl | rfl, hwS⟩ := hw
    · by_cases hx : w ∈ B y
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr
          ⟨Finset.mem_inter.mpr ⟨hwS, hB w⟩, Finset.mem_inter.mpr ⟨hwS, hx⟩⟩)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hwS, hB w⟩,
            fun h => hx (Finset.mem_inter.mp h).2⟩))
    · by_cases hy : w ∈ B x
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr
          ⟨Finset.mem_inter.mpr ⟨hwS, hy⟩, Finset.mem_inter.mpr ⟨hwS, hB w⟩⟩)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hwS, hB w⟩,
            fun h => hy (Finset.mem_inter.mp h).2⟩))
  have hunion : (A \ C) ∪ (C \ A) ∪ ({x, y} ∩ S) ⊆ (A \ C) ∪ (C \ A) ∪ (A ∩ C) :=
    Finset.union_subset Finset.subset_union_left hsub
  have hcard := Finset.card_le_card hunion
  -- Cardinalities of the two sides.
  have hdisj1 : Disjoint (A \ C) (C \ A) := by
    rw [Finset.disjoint_left]
    intro w hw hw'
    exact (Finset.mem_sdiff.mp hw).2 (Finset.mem_sdiff.mp hw').1
  have hdisj2 : Disjoint ((A \ C) ∪ (C \ A)) (A ∩ C) := by
    rw [Finset.disjoint_left]
    intro w hw hw'
    rcases Finset.mem_union.mp hw with hw | hw
    · exact (Finset.mem_sdiff.mp hw).2 (Finset.mem_inter.mp hw').2
    · exact (Finset.mem_sdiff.mp hw).2 (Finset.mem_inter.mp hw').1
  rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1] at hcard
  have h1 : (A \ C).card = A.card - (A ∩ C).card := by
    rw [Finset.card_sdiff, Finset.inter_comm C A]
  have h2 : (C \ A).card = C.card - (A ∩ C).card := Finset.card_sdiff
  have hle1 : (A ∩ C).card ≤ A.card := Finset.card_le_card Finset.inter_subset_left
  have hle2 : (A ∩ C).card ≤ C.card := Finset.card_le_card Finset.inter_subset_right
  omega

/-- Repair step: if `R` tops up every closed non-neighborhood to at least
three members of `S ∪ R`, then `{z} ∪ (S ∪ R)` is a generator for the
join, of cardinality at most `1 + |S| + |R|`. -/
theorem isJoinGenerator_insert_image {S R : Finset V}
    (hS : IsGenerator B S) (hR : ∀ x, 3 ≤ (B x ∩ (S ∪ R)).card) :
    IsJoinGenerator B ({none} ∪ (S ∪ R).image some) ∧
      ({none} ∪ (S ∪ R).image some).card ≤ 1 + S.card + R.card := by
  constructor
  · constructor
    · intro x y hxy
      have hsub : (distinguish B x y ∩ S).image some ⊆
          (distinguish B x y).image some ∩ ({none} ∪ (S ∪ R).image some) := by
        intro w hw
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
        rw [Finset.mem_inter] at hv
        exact Finset.mem_inter.mpr
          ⟨Finset.mem_image.mpr ⟨v, hv.1, rfl⟩,
            Finset.mem_union_right _ (Finset.mem_image.mpr
              ⟨v, Finset.mem_union_left R hv.2, rfl⟩)⟩
      calc 4 ≤ (distinguish B x y ∩ S).card := hS x y hxy
        _ = ((distinguish B x y ∩ S).image some).card :=
            (Finset.card_image_of_injective _ (Option.some_injective (α := V))).symm
        _ ≤ _ := Finset.card_le_card hsub
    · intro x
      have hsub : {none} ∪ (B x ∩ (S ∪ R)).image some ⊆
          ({none} ∪ (B x).image some) ∩ ({none} ∪ (S ∪ R).image some) := by
        intro w hw
        rcases Finset.mem_union.mp hw with hw | hw
        · rw [Finset.mem_singleton] at hw
          subst hw
          exact Finset.mem_inter.mpr
            ⟨Finset.mem_union_left _ (Finset.mem_singleton_self none),
              Finset.mem_union_left _ (Finset.mem_singleton_self none)⟩
        · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
          rw [Finset.mem_inter] at hv
          exact Finset.mem_inter.mpr
            ⟨Finset.mem_union_right _ (Finset.mem_image.mpr ⟨v, hv.1, rfl⟩),
              Finset.mem_union_right _ (Finset.mem_image.mpr ⟨v, hv.2, rfl⟩)⟩
      have hcard : ({none} ∪ (B x ∩ (S ∪ R)).image some).card =
          1 + (B x ∩ (S ∪ R)).card := by
        rw [Finset.card_union_of_disjoint, Finset.card_singleton,
          Finset.card_image_of_injective _ (Option.some_injective (α := V))]
        rw [Finset.disjoint_left]
        intro w hw hw'
        rw [Finset.mem_singleton] at hw
        subst hw
        obtain ⟨v, -, hv⟩ := Finset.mem_image.mp hw'
        exact Option.some_ne_none v hv
      calc 4 ≤ 1 + (B x ∩ (S ∪ R)).card := by have := hR x; omega
        _ = ({none} ∪ (B x ∩ (S ∪ R)).image some).card := hcard.symm
        _ ≤ _ := Finset.card_le_card hsub
  · calc ({none} ∪ (S ∪ R).image some).card
        ≤ ({none} : Finset (Option V)).card + ((S ∪ R).image some).card :=
          Finset.card_union_le _ _
      _ ≤ 1 + (S.card + R.card) := by
          have h1 : ((S ∪ R).image some).card ≤ (S ∪ R).card := Finset.card_image_le
          have h2 := Finset.card_union_le S R
          simp only [Finset.card_singleton]
          omega
      _ = 1 + S.card + R.card := by ring

/-- **Main theorem** (`k = 4` generating-set upper bound, existence form):
if `S` is a `4`-adjacency generator for `H` with `|S| = s` and every
closed non-neighborhood has at least three vertices, then the join
`K₁ + H` has a `4`-adjacency generator of cardinality at most
`s + max 4 (1 + s / 2)`. -/
theorem exists_join_generator_card_le (hB : ∀ x, x ∈ B x) {S : Finset V}
    (hS : IsGenerator B S) (hB3 : ∀ x, 3 ≤ (B x).card) :
    ∃ T : Finset (Option V), IsJoinGenerator B T ∧
      T.card ≤ S.card + max 4 (1 + S.card / 2) := by
  -- `A x = S ∩ B x`; `x` is deficient when `|A x| ≤ 2`.
  by_cases hsmall : ∃ x, (S ∩ B x).card ≤ 1
  · -- Case 1: a deficient set of size `< 2` is the only deficient set.
    obtain ⟨x₀, hx₀⟩ := hsmall
    have huniq : ∀ y, y ≠ x₀ → 3 ≤ (S ∩ B y).card := by
      intro y hy
      by_contra hlt
      push Not at hlt
      have h := four_le_card_add_card_sub_card_inter hB hS (x := y) (y := x₀) hy
      have hle : ((S ∩ B y) ∩ (S ∩ B x₀)).card ≤ (S ∩ B y).card :=
        Finset.card_le_card Finset.inter_subset_left
      omega
    -- Repair `x₀` alone, adding at most three vertices of `B x₀ \ S`.
    have hdiff : 3 - (S ∩ B x₀).card ≤ (B x₀ \ S).card := by
      have h1 : (B x₀ \ S).card = (B x₀).card - (S ∩ B x₀).card := Finset.card_sdiff
      have h3 := hB3 x₀
      omega
    obtain ⟨R, hRsub, hRcard⟩ := Finset.exists_subset_card_eq hdiff
    have hrepair : ∀ x, 3 ≤ (B x ∩ (S ∪ R)).card := by
      intro x
      by_cases hx : x = x₀
      · subst hx
        -- `B x ∩ (S ∪ R) ⊇ (S ∩ B x) ∪ R`, disjoint union.
        have hsub : (S ∩ B x) ∪ R ⊆ B x ∩ (S ∪ R) := by
          intro w hw
          rcases Finset.mem_union.mp hw with hw | hw
          · exact Finset.mem_inter.mpr
              ⟨(Finset.mem_inter.mp hw).2,
                Finset.mem_union_left R (Finset.mem_inter.mp hw).1⟩
          · exact Finset.mem_inter.mpr
              ⟨(Finset.mem_sdiff.mp (hRsub hw)).1, Finset.mem_union_right S hw⟩
        have hdisj : Disjoint (S ∩ B x) R := by
          rw [Finset.disjoint_left]
          intro w hw hwR
          exact (Finset.mem_sdiff.mp (hRsub hwR)).2 (Finset.mem_inter.mp hw).1
        calc 3 = (S ∩ B x).card + R.card := by omega
          _ = ((S ∩ B x) ∪ R).card :=
              (Finset.card_union_of_disjoint hdisj).symm
          _ ≤ (B x ∩ (S ∪ R)).card := Finset.card_le_card hsub
      · have hsub : S ∩ B x ⊆ B x ∩ (S ∪ R) := by
          intro w hw
          exact Finset.mem_inter.mpr
            ⟨(Finset.mem_inter.mp hw).2,
              Finset.mem_union_left R (Finset.mem_inter.mp hw).1⟩
        exact le_trans (huniq x hx) (Finset.card_le_card hsub)
    refine ⟨{none} ∪ (S ∪ R).image some,
      (isJoinGenerator_insert_image hS hrepair).1, ?_⟩
    have hcard := (isJoinGenerator_insert_image hS hrepair).2
    have hRle : R.card ≤ 3 := by omega
    omega
  · -- Case 2: every deficient set has size exactly `2`, and the deficient
    -- sets are pairwise disjoint.
    push Not at hsmall
    set Df : Finset V := Finset.univ.filter (fun x => (S ∩ B x).card ≤ 2) with hDf
    have hmem : ∀ x, x ∈ Df ↔ (S ∩ B x).card ≤ 2 := by
      intro x
      simp [hDf]
    have hcard2 : ∀ x ∈ Df, (S ∩ B x).card = 2 := by
      intro x hx
      have h1 := (hmem x).mp hx
      have h2 := hsmall x
      omega
    have hdisj : (Df : Set V).PairwiseDisjoint (fun x => S ∩ B x) := by
      intro x hx y hy hxy
      have h := four_le_card_add_card_sub_card_inter hB hS hxy
      rw [hcard2 x hx, hcard2 y hy] at h
      have hinter : ((S ∩ B x) ∩ (S ∩ B y)).card = 0 := by omega
      rw [Function.onFun, Finset.disjoint_iff_inter_eq_empty]
      exact Finset.card_eq_zero.mp hinter
    -- At most `⌊s/2⌋` deficient vertices.
    have hcount : 2 * Df.card ≤ S.card := by
      have hsum : (Df.biUnion (fun x => S ∩ B x)).card =
          ∑ x ∈ Df, (S ∩ B x).card := Finset.card_biUnion hdisj
      have hsub : Df.biUnion (fun x => S ∩ B x) ⊆ S := by
        intro w hw
        obtain ⟨x, -, hwx⟩ := Finset.mem_biUnion.mp hw
        exact (Finset.mem_inter.mp hwx).1
      have hle := Finset.card_le_card hsub
      rw [hsum] at hle
      have : ∑ x ∈ Df, (S ∩ B x).card = 2 * Df.card := by
        rw [Finset.sum_congr rfl (fun x hx => hcard2 x hx)]
        simp [Finset.sum_const, mul_comm]
      omega
    -- Choose one repair vertex in `B x \ S` for each deficient `x`.
    have hchoice : ∀ x ∈ Df, ∃ r, r ∈ B x ∧ r ∉ S := by
      intro x hx
      have h1 : (B x \ S).card = (B x).card - (S ∩ B x).card := Finset.card_sdiff
      have h2 : (S ∩ B x).card = 2 := hcard2 x hx
      have h3 := hB3 x
      have hne : (B x \ S).Nonempty := by
        rw [← Finset.card_pos]
        omega
      obtain ⟨r, hr⟩ := hne
      exact ⟨r, (Finset.mem_sdiff.mp hr).1, (Finset.mem_sdiff.mp hr).2⟩
    choose! r hrB hrS using hchoice
    set R : Finset V := Df.image r with hR
    have hRcard : R.card ≤ S.card / 2 := by
      have h1 : R.card ≤ Df.card := Finset.card_image_le
      omega
    have hrepair : ∀ x, 3 ≤ (B x ∩ (S ∪ R)).card := by
      intro x
      by_cases hx : x ∈ Df
      · have hsub : insert (r x) (S ∩ B x) ⊆ B x ∩ (S ∪ R) := by
          intro w hw
          rcases Finset.mem_insert.mp hw with rfl | hw
          · exact Finset.mem_inter.mpr
              ⟨hrB x hx, Finset.mem_union_right S
                (Finset.mem_image.mpr ⟨x, hx, rfl⟩)⟩
          · exact Finset.mem_inter.mpr
              ⟨(Finset.mem_inter.mp hw).2,
                Finset.mem_union_left R (Finset.mem_inter.mp hw).1⟩
        have hnotmem : r x ∉ S ∩ B x := fun h => hrS x hx (Finset.mem_inter.mp h).1
        calc 3 = (insert (r x) (S ∩ B x)).card := by
              rw [Finset.card_insert_of_notMem hnotmem, hcard2 x hx]
          _ ≤ (B x ∩ (S ∪ R)).card := Finset.card_le_card hsub
      · have h3 : 3 ≤ (S ∩ B x).card := by
          by_contra hlt
          push Not at hlt
          exact hx ((hmem x).mpr (by omega))
        have hsub : S ∩ B x ⊆ B x ∩ (S ∪ R) := by
          intro w hw
          exact Finset.mem_inter.mpr
            ⟨(Finset.mem_inter.mp hw).2,
              Finset.mem_union_left R (Finset.mem_inter.mp hw).1⟩
        exact le_trans h3 (Finset.card_le_card hsub)
    refine ⟨{none} ∪ (S ∪ R).image some,
      (isJoinGenerator_insert_image hS hrepair).1, ?_⟩
    have hcard := (isJoinGenerator_insert_image hS hrepair).2
    omega

end KAdjacencySingleJoin
