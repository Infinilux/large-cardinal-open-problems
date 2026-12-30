/-
Formalization of the elementary compatibility-equation fact underlying §2 of
`adjacent-math/weighted-tree-decoration/paper/WeightedTreeDecorationCriteria.md`
in Infinilux/xiaoti-kuangzuo.

Scope: only the statement that the formal solution space of the compatibility
equation `τ(u,v) f(u) + τ(v,u) f(v) = 0` on every edge of a connected graph
is at most one-dimensional, in the form: if `g` is a solution that is nowhere
zero, then every solution `f` is a scalar multiple of `g`.  In the paper this
is the observation (§2, first paragraph) that on a tree the compatibility
equation has exactly the formal solutions `f = t g`.  Here the tree is
generalized to any connected simple graph (only connectedness is used), and
the real coefficients are generalized to an arbitrary field.

Not formalized: the decorated operator, square-summability and the mass
criterion (part 1), closed range / weighted expansion (part 2), kernel
dimension via effective resistances (part 3), and eigenspace independence
(part 4) — i.e. all of the operator theory.
-/

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace WeightedTreeDecoration

variable {V 𝕜 : Type*} [Field 𝕜] {G : SimpleGraph V}

/-- A formal solution of the compatibility equation with endpoint
coefficients `τ`: on every edge `u ~ v`,
`τ u v * f u + τ v u * f v = 0`. -/
def IsCompatible (G : SimpleGraph V) (τ : V → V → 𝕜) (f : V → 𝕜) : Prop :=
  ∀ u v : V, G.Adj u v → τ u v * f u + τ v u * f v = 0

/-- One step of propagation: if `f` and `g` are compatible, `τ` is nonzero
on the edge `u ~ v`, `g v ≠ 0`, and `f u = c * g u`, then `f v = c * g v`.
The ratio `f / g` is constant across every edge. -/
theorem eq_mul_of_adj {τ : V → V → 𝕜} {f g : V → 𝕜} {c : 𝕜} {u v : V}
    (hf : IsCompatible G τ f) (hg : IsCompatible G τ g)
    (hτ : τ v u ≠ 0) (h : G.Adj u v) (hu : f u = c * g u) :
    f v = c * g v := by
  have hfe := hf u v h
  have hge := hg u v h
  -- `τ v u * f v = -τ u v * f u = c * (τ v u * g v)`, then cancel `τ v u`.
  apply mul_left_cancel₀ hτ
  have : τ v u * f v = -(τ u v * f u) := by linear_combination hfe
  rw [this, hu]
  have : τ u v * (c * g u) = c * (-(τ v u * g v)) := by
    linear_combination c * hge
  rw [this]
  ring

/-- The compatibility solution space is at most one-dimensional: on a
connected graph, if the endpoint coefficients `τ` are nonzero on every edge
and `g` is a nowhere-zero compatible solution, then every compatible
solution `f` is a scalar multiple of `g`. -/
theorem exists_smul_of_isCompatible [Nonempty V] (hG : G.Preconnected)
    {τ : V → V → 𝕜} (hτ : ∀ u v : V, G.Adj u v → τ u v ≠ 0)
    {f g : V → 𝕜} (hf : IsCompatible G τ f) (hg : IsCompatible G τ g)
    (hg0 : ∀ v : V, g v ≠ 0) :
    ∃ c : 𝕜, f = c • g := by
  obtain ⟨o⟩ := ‹Nonempty V›
  refine ⟨f o / g o, funext fun v => ?_⟩
  -- Propagate `f x = (f o / g o) * g x` along a path from `o` to `v`.
  have hreach : Relation.ReflTransGen G.Adj o v :=
    (G.reachable_iff_reflTransGen o v).mp (hG o v)
  have key : ∀ x : V, Relation.ReflTransGen G.Adj o x →
      f x = (f o / g o) * g x := by
    intro x hx
    induction hx with
    | refl => exact (div_mul_cancel₀ (f o) (hg0 o)).symm
    | tail _ hadj ih =>
        exact eq_mul_of_adj hf hg (hτ _ _ hadj.symm) hadj ih
  have := key v hreach
  simpa [Pi.smul_apply, smul_eq_mul] using this

/-- Corollary in the paper's form: two compatible solutions, one of them
nowhere zero, are proportional; in particular the solution space has
dimension at most one. -/
theorem exists_smul_of_isCompatible' [Nonempty V] (hG : G.Preconnected)
    {τ : V → V → 𝕜} (hτ : ∀ u v : V, G.Adj u v → τ u v ≠ 0)
    {f g : V → 𝕜} (hf : IsCompatible G τ f) (hg : IsCompatible G τ g)
    (hg0 : ∀ v : V, g v ≠ 0) :
    ∃ c : 𝕜, ∀ v : V, f v = c * g v := by
  obtain ⟨c, hc⟩ := exists_smul_of_isCompatible hG hτ hf hg hg0
  exact ⟨c, fun v => by rw [hc]; rfl⟩

end WeightedTreeDecoration
