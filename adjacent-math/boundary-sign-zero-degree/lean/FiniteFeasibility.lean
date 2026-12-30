/-
Finite feasibility for self-map zeros: the finite-set classification.

Source: `adjacent-math/boundary-sign-zero-degree/paper/FiniteFeasibilityForSelfMapZeros.md`
in Infinilux/xiaoti-kuangzuo, section "Finite sets: complete classification".

Scope: only the finite-set classification is formalized. The finite-net
feasibility criterion for general compact sets and the one-dimensional
classification are NOT formalized here.

For finite `C` every point is a boundary point and every map `C → C` is
continuous, so the zero property of the source becomes: every self-map
`f : C → C` with `⟪x, f x⟫ ≤ 0` for all `x` has a zero. The theorem below
states that this property fails iff `C` has a nonzero point and every
nonzero `x ∈ C` admits a nonzero `y ∈ C` with `⟪x, y⟫ ≤ 0`. The ambient
space is an arbitrary real inner product space (the source has `C ⊂ ℝⁿ`);
finiteness of `C` is not needed for the argument, only `0 ∈ C`.
-/
import Mathlib.Analysis.InnerProductSpace.Basic

open scoped RealInnerProductSpace

namespace BoundarySignZeroDegree

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {C : Set E}

/-- The zero property for a set `C` containing `0`, in the finite-set form:
every self-map `f : C → C` satisfying the sign condition `⟪x, f x⟫ ≤ 0`
everywhere has a zero. -/
def ZeroProperty (C : Set E) : Prop :=
  ∀ f : C → C, (∀ x : C, ⟪(x : E), (f x : E)⟫ ≤ 0) → ∃ x : C, (f x : E) = 0

/-- Finite-set classification: the zero property fails iff `C` has a nonzero
point and every nonzero `x ∈ C` admits a nonzero `y ∈ C` with `⟪x, y⟫ ≤ 0`. -/
theorem not_zeroProperty_iff (h0 : (0 : E) ∈ C) :
    ¬ ZeroProperty C ↔
      (∃ x ∈ C, x ≠ 0) ∧ ∀ x ∈ C, x ≠ 0 → ∃ y ∈ C, y ≠ 0 ∧ ⟪x, y⟫ ≤ 0 := by
  constructor
  · -- Necessity: a zero-free signed self-map supplies all the witnesses.
    intro h
    rw [ZeroProperty] at h
    push Not at h
    obtain ⟨f, hsign, hzero⟩ := h
    constructor
    · -- `f 0` is a nonzero point of `C`.
      exact ⟨(f ⟨0, h0⟩ : E), (f ⟨0, h0⟩).2, hzero ⟨0, h0⟩⟩
    · intro x hxC hx0
      exact ⟨(f ⟨x, hxC⟩ : E), (f ⟨x, hxC⟩).2, hzero ⟨x, hxC⟩, hsign ⟨x, hxC⟩⟩
  · -- Sufficiency: choose such a `y` independently for each nonzero `x`,
    -- and assign any nonzero value at `0`.
    rintro ⟨⟨a, haC, ha0⟩, hy⟩
    have key : ∀ x : C, ∃ y : C, (y : E) ≠ 0 ∧ ((x : E) ≠ 0 → ⟪(x : E), (y : E)⟫ ≤ 0) := by
      intro x
      by_cases hx : (x : E) = 0
      · exact ⟨⟨a, haC⟩, ha0, fun h => absurd hx h⟩
      · obtain ⟨y, hyC, hy0, hxy⟩ := hy (x : E) x.2 hx
        exact ⟨⟨y, hyC⟩, hy0, fun _ => hxy⟩
    choose f hf0 hfsign using key
    rw [ZeroProperty]
    push Not
    refine ⟨f, ?_, fun x => hf0 x⟩
    intro x
    by_cases hx : (x : E) = 0
    · rw [hx]
      simp
    · exact hfsign x hx

end BoundarySignZeroDegree
