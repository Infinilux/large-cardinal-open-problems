/-
Formalization of §2 (box-splitting step) of
`adjacent-math/local-bound-sets/paper/ExtendedBounds.md`
("Extended-real local bounds and a compactified approximation algorithm").

Scope: only the finite lower-box representation of the region
  D = {x ∈ [0,1]^m : no n ∈ N has n < x}
for a finite sample set `N ⊆ [0,1]^m`, where `n < x` means strict
inequality in every coordinate (the paper's convention).  The proof is the
paper's box-splitting induction: start from the single box `[0, (1,…,1)]`;
inserting `n` replaces each box `[0, u]` with `n < u` by the `m` boxes
obtained by replacing `u i` with `n i`, and leaves other boxes unchanged,
since excluding strict domination by `n` is equivalent to `x i ≤ n i` for
some coordinate `i`.

The statement is proved for points in `Fin m → α` for an arbitrary linear
order `α` with `0 ≤ 1`; the paper's case is `α = ℝ`.

Not formalized: §1 (extended-real transfer via `H`), the ε-net / Hausdorff
convergence statements of §2, and §3 (separated-box initial sets).
-/
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Basic
import Mathlib.Order.SetNotation

import Mathlib.Order.Interval.Set.Basic

open Classical

namespace LocalBoundSets

variable {m : ℕ} {α : Type*} [LinearOrder α] [Zero α] [One α]

/-- Strict domination in every coordinate, the paper's `n < x`. -/
def StrictDom (n x : Fin m → α) : Prop := ∀ i, n i < x i

/-- The region `D` of §2: points of the unit cube not strictly dominated
by any sample point of `N`. -/
def DomRegion (N : Finset (Fin m → α)) : Set (Fin m → α) :=
  {x | x ∈ Set.Icc 0 1 ∧ ∀ n ∈ N, ¬ StrictDom n x}

/-- A lower box `[0, u]` (coordinatewise, via the Pi order). -/
def lowerBox (u : Fin m → α) : Set (Fin m → α) := Set.Icc 0 u

theorem mem_lowerBox {u x : Fin m → α} :
    x ∈ lowerBox u ↔ (∀ i, 0 ≤ x i) ∧ ∀ i, x i ≤ u i := by
  constructor
  · intro h
    exact ⟨fun i => h.1 i, fun i => h.2 i⟩
  · intro h
    exact ⟨fun i => h.1 i, fun i => h.2 i⟩

/-- Splitting step: if `n < u`, then excluding strict domination by `n`
from the box `[0, u]` gives the union of the `m` boxes obtained by
replacing `u i` with `n i`. -/
theorem split_box {n u : Fin m → α} (hnu : StrictDom n u) :
    {x ∈ lowerBox u | ¬ StrictDom n x}
      = ⋃ i, lowerBox (Function.update u i (n i)) := by
  apply Set.ext
  intro x
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
  constructor
  · intro h
    have hx : x ∈ lowerBox u := h.1
    have hnd : ¬ StrictDom n x := h.2
    rw [mem_lowerBox] at hx
    -- `¬ ∀ i, n i < x i` gives a coordinate with `x i ≤ n i`.
    cases not_forall.mp hnd with
    | intro i hi =>
      have hi' : x i ≤ n i := not_lt.mp hi
      refine ⟨i, ?_⟩
      rw [mem_lowerBox]
      refine ⟨hx.1, fun j => ?_⟩
      cases Classical.em (j = i) with
      | inl hji =>
        subst hji
        rw [Function.update_self]
        exact hi'
      | inr hji =>
        rw [Function.update_of_ne hji]
        exact hx.2 j
  · intro h
    cases h with
    | intro i hx =>
      rw [mem_lowerBox] at hx
      have hxi : x i ≤ n i := by
        have := hx.2 i
        rwa [Function.update_self] at this
      constructor
      · rw [mem_lowerBox]
        refine ⟨hx.1, fun j => ?_⟩
        cases Classical.em (j = i) with
        | inl hji =>
          subst hji
          exact le_trans hxi (le_of_lt (hnu j))
        | inr hji =>
          have := hx.2 j
          rwa [Function.update_of_ne hji] at this
      · intro hdom
        exact absurd (hdom i) (not_lt.mpr hxi)

/-- If some coordinate of `u` does not exceed the corresponding coordinate
of `n`, no point of `[0, u]` is strictly dominated by `n`, so the box is
left unchanged. -/
theorem keep_box {n u : Fin m → α} (h : ∃ i, u i ≤ n i) :
    {x ∈ lowerBox u | ¬ StrictDom n x} = lowerBox u := by
  cases h with
  | intro i hi =>
    apply Set.ext
    intro x
    simp only [Set.mem_ofPred_eq]
    constructor
    · exact fun hx => hx.1
    · intro hx
      refine ⟨hx, fun hdom => ?_⟩
      rw [mem_lowerBox] at hx
      exact absurd (hdom i) (not_lt.mpr (le_trans (hx.2 i) hi))

/-- The box family obtained from `U` by inserting the sample point `n`:
boxes `[0, u]` with `n < u` are split into the `m` coordinate boxes,
other boxes are kept. -/
noncomputable def insertBoxes (U : Finset (Fin m → α)) (n : Fin m → α) :
    Finset (Fin m → α) :=
  U.biUnion fun u =>
    if StrictDom n u then
      Finset.univ.image fun i => Function.update u i (n i)
    else
      {u}

/-- If `n` does not strictly dominate `u`, some coordinate of `u` is at
most the corresponding coordinate of `n`. -/
theorem exists_le_of_not_strictDom {n u : Fin m → α}
    (h : ¬ StrictDom n u) : ∃ i, u i ≤ n i := by
  cases Classical.em (∃ i, u i ≤ n i) with
  | inl hle => exact hle
  | inr hle =>
    exfalso
    apply h
    intro i
    exact not_le.mp (fun hi => hle ⟨i, hi⟩)

/-- Main theorem (§2): for a finite sample set `N` in the unit cube, the
region of cube points not strictly dominated by any sample point is a
finite union of lower boxes `[0, u]`, with all upper corners `u` in the
cube. -/
theorem exists_finite_lower_boxes (h01 : (0 : α) ≤ 1)
    (N : Finset (Fin m → α))
    (hN : ∀ n ∈ N, n ∈ Set.Icc (0 : Fin m → α) 1) :
    ∃ U : Finset (Fin m → α),
      (∀ u ∈ U, u ∈ Set.Icc (0 : Fin m → α) 1) ∧
      DomRegion N = ⋃ u ∈ U, lowerBox u := by
  induction N using Finset.induction with
  | empty =>
    refine ⟨{1}, ?_, ?_⟩
    · intro u hu
      rw [Finset.mem_singleton] at hu
      subst hu
      exact ⟨fun i => h01, le_rfl⟩
    · apply Set.ext
      intro x
      simp [DomRegion, lowerBox]
  | insert n N hn ih =>
    have ih' := ih (fun k hk => hN k (Finset.mem_insert_of_mem hk))
    cases ih' with
    | intro U hU =>
      have hUcube := hU.1
      have hUeq := hU.2
      have hn1 : n ∈ Set.Icc (0 : Fin m → α) 1 :=
        hN n (Finset.mem_insert_self n N)
      refine ⟨insertBoxes U n, ?_, ?_⟩
      · -- Upper corners stay in the cube.
        intro v hv
        rw [insertBoxes, Finset.mem_biUnion] at hv
        cases hv with
        | intro u hu =>
          have huU : u ∈ U := hu.1
          have hv : v ∈ (if StrictDom n u then
              Finset.univ.image fun i => Function.update u i (n i)
            else {u}) := hu.2
          have huCube := hUcube u huU
          cases Classical.em (StrictDom n u) with
          | inl hdom =>
            rw [if_pos hdom, Finset.mem_image] at hv
            cases hv with
            | intro i hi =>
              cases hi with
              | intro _ hvi =>
                subst hvi
                constructor <;> intro j
                · cases Classical.em (j = i) with
                  | inl hji =>
                    subst hji
                    rw [Function.update_self]
                    exact hn1.1 j
                  | inr hji =>
                    rw [Function.update_of_ne hji]
                    exact huCube.1 j
                · cases Classical.em (j = i) with
                  | inl hji =>
                    subst hji
                    rw [Function.update_self]
                    exact hn1.2 j
                  | inr hji =>
                    rw [Function.update_of_ne hji]
                    exact huCube.2 j
          | inr hdom =>
            rw [if_neg hdom, Finset.mem_singleton] at hv
            subst hv
            exact huCube
      · -- The region after insertion is the union of the split/kept boxes.
        have step : DomRegion (insert n N)
            = ⋃ u ∈ U, {x ∈ lowerBox u | ¬ StrictDom n x} := by
          apply Set.ext
          intro x
          simp only [DomRegion, Set.mem_ofPred_eq, Set.mem_iUnion]
          constructor
          · intro h
            have hxD : x ∈ DomRegion N :=
              ⟨h.1, fun k hk => h.2 k (Finset.mem_insert_of_mem hk)⟩
            rw [hUeq] at hxD
            simp only [Set.mem_iUnion] at hxD
            cases hxD with
            | intro u hu =>
              cases hu with
              | intro huU hxu =>
                exact ⟨u, huU, hxu, h.2 n (Finset.mem_insert_self n N)⟩
          · intro h
            cases h with
            | intro u hu =>
              cases hu with
              | intro huU hx =>
                have hxD : x ∈ DomRegion N := by
                  rw [hUeq]
                  exact Set.mem_iUnion.mpr ⟨u, Set.mem_iUnion.mpr ⟨huU, hx.1⟩⟩
                refine ⟨hxD.1, fun k hk => ?_⟩
                rw [Finset.mem_insert] at hk
                cases hk with
                | inl hk =>
                  subst hk
                  exact hx.2
                | inr hk =>
                  exact hxD.2 k hk
        rw [step]
        apply Set.ext
        intro x
        simp only [Set.mem_iUnion, insertBoxes, Finset.mem_biUnion]
        constructor
        · intro h
          cases h with
          | intro u hu =>
            cases hu with
            | intro huU hx =>
              cases Classical.em (StrictDom n u) with
              | inl hdom =>
                rw [split_box hdom] at hx
                simp only [Set.mem_iUnion] at hx
                cases hx with
                | intro i hxi =>
                  exact ⟨Function.update u i (n i),
                    ⟨u, huU, by
                      rw [if_pos hdom]
                      exact Finset.mem_image.mpr
                        ⟨i, Finset.mem_univ i, rfl⟩⟩,
                    hxi⟩
              | inr hdom =>
                rw [keep_box (exists_le_of_not_strictDom hdom)] at hx
                exact ⟨u, ⟨u, huU, by
                  rw [if_neg hdom]
                  exact Finset.mem_singleton_self u⟩, hx⟩
        · intro h
          cases h with
          | intro v hv =>
            cases hv with
            | intro hvU hx =>
              cases hvU with
              | intro u hu =>
                refine ⟨u, hu.1, ?_⟩
                have hv : v ∈ (if StrictDom n u then
                    Finset.univ.image fun i => Function.update u i (n i)
                  else {u}) := hu.2
                cases Classical.em (StrictDom n u) with
                | inl hdom =>
                  rw [if_pos hdom, Finset.mem_image] at hv
                  cases hv with
                  | intro i hi =>
                    cases hi with
                    | intro _ hvi =>
                      subst hvi
                      rw [split_box hdom]
                      exact Set.mem_iUnion.mpr ⟨i, hx⟩
                | inr hdom =>
                  rw [if_neg hdom, Finset.mem_singleton] at hv
                  subst hv
                  rw [keep_box (exists_le_of_not_strictDom hdom)]
                  exact hx

end LocalBoundSets
