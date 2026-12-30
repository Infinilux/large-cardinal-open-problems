import Mathlib.Tactic

/-!
# Product-nice classes: the automorphism obstruction (Theorem 1)

Formalization of the core obstruction in Theorem 1 of
`problems/product-nice-structures/paper/AutomorphismCriterion.md`
in Infinilux/xiaoti-kuangzuo (source: Schweber, MathOverflow 512289).

The paper's Theorem 1: if a class `𝒦` of structures contains a
structure isomorphic to `M²` for a structure `M` with at least two
elements, then `𝒦` is not product-nice.  Writing `N = M²`, the
product of the relation `x ≠ y` on `N` with itself is, in
`N² = M⁴`, the relation

  `R = {(x, y) : (x₁, x₂) ≠ (y₁, y₂) ∧ (x₃, x₄) ≠ (y₃, y₄)}`.

For distinct `a, b ∈ M`, the pair `x = (a, a, a, a)`,
`y = (b, a, b, a)` lies in `R`, but simultaneously permuting
coordinates 2 and 3 fixes `x` and sends `y` to `(b, b, a, a)`,
which is not in `R`.  Coordinate permutations are automorphisms of
`M⁴` in any language, and a parameter-free definable relation is
invariant under every automorphism: contradiction.

Scope of this formalization: the model-theoretic notions are
abstracted away.  "Parameter-free definable" is replaced by its
necessary consequence used in the proof, invariance under all
coordinate-permutation automorphisms of `M⁴`; the structure `M`
is replaced by its underlying type, assumed to contain two
distinct elements `a ≠ b` (i.e. `|M| ≥ 2`).  What is proved is
exactly the combinatorial heart of the argument: the relation `R`
above is not invariant under the transposition of coordinates
2 and 3, hence is not invariant under all coordinate
permutations, hence cannot be parameter-free definable in `M⁴`
in any language.  The deduction "therefore `𝒦` is not
product-nice" and the variety corollary are not formalized.

No `sorry`, no custom axioms.
-/

namespace ProductNice

variable {M : Type*}

/-- The relation `R` on `M⁴ = N²` (where `N = M²`): the product of
`x ≠ y` on `N` with itself.  Coordinates are indexed by `Fin 4`;
the first half of `x` is `(x 0, x 1)`, the second half is
`(x 2, x 3)`. -/
def relR (x y : Fin 4 → M) : Prop :=
  (x 0, x 1) ≠ (y 0, y 1) ∧ (x 2, x 3) ≠ (y 2, y 3)

/-- Permuting the coordinates of a point of `M⁴` by `σ`.
Coordinate permutations are automorphisms of `M⁴` in any
first-order language. -/
def coordPerm (σ : Equiv.Perm (Fin 4)) (u : Fin 4 → M) : Fin 4 → M :=
  fun i => u (σ i)

/-- A coordinate permutation acts bijectively on `M⁴`. -/
theorem coordPerm_bijective (σ : Equiv.Perm (Fin 4)) :
    Function.Bijective (coordPerm σ : (Fin 4 → M) → Fin 4 → M) := by
  refine Function.bijective_iff_has_inverse.mpr
    ⟨coordPerm σ.symm, ?_, ?_⟩ <;>
    · intro u
      funext i
      simp [coordPerm]

/-- The abstraction of "parameter-free definable" used here:
invariance under every coordinate-permutation automorphism.
Every parameter-free definable relation on `M⁴` has this
property. -/
def InvariantUnderCoordPerms (R : (Fin 4 → M) → (Fin 4 → M) → Prop) :
    Prop :=
  ∀ (σ : Equiv.Perm (Fin 4)) (x y : Fin 4 → M),
    R x y → R (coordPerm σ x) (coordPerm σ y)

/-- The transposition of coordinates 2 and 3 (indices `1` and `2`
in `Fin 4`), the automorphism used in the paper's proof. -/
def swap23 : Equiv.Perm (Fin 4) := Equiv.swap 1 2

/-- **Core obstruction of Theorem 1.**  If `M` has at least two
elements (witnessed by `a ≠ b`), then the relation
`R = {(x, y) : (x₁, x₂) ≠ (y₁, y₂) ∧ (x₃, x₄) ≠ (y₃, y₄)}`
on `M⁴` is not invariant under the transposition of coordinates
2 and 3: the pair `x = (a, a, a, a)`, `y = (b, a, b, a)` lies in
`R`, but its image `(x, (b, b, a, a))` does not. -/
theorem relR_not_invariant_swap23 {a b : M} (hab : a ≠ b) :
    ¬ ∀ x y : Fin 4 → M,
      relR x y → relR (coordPerm swap23 x) (coordPerm swap23 y) := by
  intro h
  -- The witness pair from the paper.
  set x : Fin 4 → M := fun _ => a with hx
  set y : Fin 4 → M := ![b, a, b, a] with hy
  have hxy : relR x y := by
    constructor <;> simp [hx, hy, hab]
  have h' := h x y hxy
  -- `coordPerm swap23 x = x` and `coordPerm swap23 y = (b, b, a, a)`,
  -- whose second half `(a, a)` equals that of `x`.
  obtain ⟨-, hsecond⟩ := h'
  apply hsecond
  have e2 : (Equiv.swap (1 : Fin 4) 2) 2 = 1 := by decide
  have e3 : (Equiv.swap (1 : Fin 4) 2) 3 = 3 := by decide
  simp [coordPerm, swap23, hx, hy, e2, e3]

/-- Hence `R` is not invariant under all coordinate permutations,
so `R` cannot be parameter-free definable in `M⁴` in any
language.  This is the contradiction that proves Theorem 1 of
the paper: a class containing `M²` with `|M| ≥ 2` would require
this product relation to be parameter-free definable in
`(M²)² = M⁴`. -/
theorem relR_not_invariant {a b : M} (hab : a ≠ b) :
    ¬ InvariantUnderCoordPerms (relR (M := M)) :=
  fun h => relR_not_invariant_swap23 hab (h swap23)

end ProductNice
