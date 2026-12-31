/-
Formalization of one elementary sub-result from
`adjacent-math/vector-metric-contractions/paper/CoupledMemoryContractions.md`,
the **Uniqueness** paragraph of the maximum-type memory theorem:

  "Assume additionally G preserves R and D(Gx,Gy) ≤ χ(D(x,y)) on R, where χ
  is monotone and χ^j(v) ↓ 0 for every v ≥ 0. If every pair of fixed points
  is connected by a finite R-chain, they coincide: each edge contracts under
  G^j with bound χ^j(D(edge)), and the finite sum decreases to zero while the
  endpoints remain fixed."

What is formalized here: exactly that chain argument, in the scalar
(real-valued metric) specialization.  `X` is a metric space, `R` a binary
relation preserved by `G`, `χ : ℝ → ℝ` monotone with `χ^[j] v → 0` for every
`v`, and `dist (G a) (G b) ≤ χ (dist a b)` whenever `R a b`.  Two fixed
points of `G` joined by a finite `R`-chain (a sequence `a 0, …, a k` with
adjacent terms `R`-related) are equal.  The proof follows the paper: each
edge satisfies `dist (G^[j] (a i)) (G^[j] (a (i+1))) ≤ χ^[j] (dist (a i)
(a (i+1)))`, the triangle inequality bounds `dist x y` by the finite sum of
these bounds for every `j`, and the sum tends to `0`.

What is NOT formalized: the vector-metric (pre-Riesz-valued) setting, the
maximum-type memory theorem itself (orbit convergence, the lag/shift
hypotheses, completeness), the derivation of the diagonal estimate with
`χ = pφ`, the coupled/tupled signed-monotonicity discussion, the
scalarizable regime, and everything in `AlmostPCompactSpaces.md`.  The
paper's hypothesis `χ^j(v) ↓ 0` (decreasing to zero in the order) is
specialized to ordinary convergence `χ^[j] v → 0`; monotonicity of `χ` is
kept, as the paper assumes, and is used to iterate the edge bound.
-/

import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Order.Monotone.Basic

open Finset Filter Topology

namespace VectorMetricContractions

variable {X : Type*} [MetricSpace X] {R : X → X → Prop} {G : X → X} {χ : ℝ → ℝ}

/-- Triangle inequality along a finite chain:
`dist (a 0) (a k) ≤ ∑ i ∈ range k, dist (a i) (a (i+1))`. -/
lemma dist_le_sum_chain (a : ℕ → X) (k : ℕ) :
    dist (a 0) (a k) ≤ ∑ i ∈ range k, dist (a i) (a (i + 1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [sum_range_succ]
      calc dist (a 0) (a (k + 1))
          ≤ dist (a 0) (a k) + dist (a k) (a (k + 1)) := dist_triangle _ _ _
        _ ≤ (∑ i ∈ range k, dist (a i) (a (i + 1))) + dist (a k) (a (k + 1)) :=
            add_le_add ih le_rfl

/-- Each edge of an `R`-chain contracts under `G^[j]` with bound
`χ^[j]` of the original edge length, and stays `R`-related. -/
lemma edge_iterate_bound
    (hR : ∀ a b, R a b → R (G a) (G b))
    (hχ : Monotone χ)
    (hcontr : ∀ a b, R a b → dist (G a) (G b) ≤ χ (dist a b))
    {a b : X} (hab : R a b) (j : ℕ) :
    R (G^[j] a) (G^[j] b) ∧ dist (G^[j] a) (G^[j] b) ≤ χ^[j] (dist a b) := by
  induction j with
  | zero => exact ⟨hab, le_refl _⟩
  | succ j ih =>
      constructor
      · rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact hR _ _ ih.1
      · rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
          Function.iterate_succ_apply' χ]
        exact le_trans (hcontr _ _ ih.1) (hχ ih.2)

/-- A finite sum of iterates `χ^[j] (d i)`, each tending to zero, tends to
zero. -/
lemma tendsto_sum_iterate
    (hχ0 : ∀ v : ℝ, Tendsto (fun j => χ^[j] v) atTop (𝓝 0))
    (d : ℕ → ℝ) (k : ℕ) :
    Tendsto (fun j => ∑ i ∈ range k, χ^[j] (d i)) atTop (𝓝 0) := by
  induction k with
  | zero => simp
  | succ k ih =>
      have h1 : Tendsto (fun j => ∑ i ∈ range (k + 1), χ^[j] (d i)) atTop
          (𝓝 (0 + 0)) :=
        Tendsto.congr (fun j => (sum_range_succ _ _).symm) (ih.add (hχ0 _))
      simpa using h1

/-- **Uniqueness via a finite `R`-chain** (scalar specialization of the
Uniqueness paragraph of `CoupledMemoryContractions.md`): if `G` preserves
`R`, contracts `R`-edges by a monotone control `χ` whose iterates tend to
zero, then two fixed points of `G` joined by a finite `R`-chain coincide. -/
theorem eq_of_fixed_of_chain
    (hR : ∀ a b, R a b → R (G a) (G b))
    (hχ : Monotone χ)
    (hχ0 : ∀ v : ℝ, Tendsto (fun j => χ^[j] v) atTop (𝓝 0))
    (hcontr : ∀ a b, R a b → dist (G a) (G b) ≤ χ (dist a b))
    {x y : X} (hx : G x = x) (hy : G y = y)
    (k : ℕ) (a : ℕ → X) (ha0 : a 0 = x) (hak : a k = y)
    (hchain : ∀ i < k, R (a i) (a (i + 1))) :
    x = y := by
  -- For every `j`, `dist x y` is at most the sum of the contracted edges.
  have hbound : ∀ j : ℕ,
      dist x y ≤ ∑ i ∈ range k, χ^[j] (dist (a i) (a (i + 1))) := by
    intro j
    have hfix : ∀ z : X, G z = z → G^[j] z = z := fun z hz =>
      Function.iterate_fixed hz j
    calc dist x y
        = dist (G^[j] (a 0)) (G^[j] (a k)) := by rw [ha0, hak, hfix x hx, hfix y hy]
      _ ≤ ∑ i ∈ range k, dist (G^[j] (a i)) (G^[j] (a (i + 1))) :=
          dist_le_sum_chain (fun i => G^[j] (a i)) k
      _ ≤ ∑ i ∈ range k, χ^[j] (dist (a i) (a (i + 1))) :=
          sum_le_sum fun i hi =>
            (edge_iterate_bound hR hχ hcontr (hchain i (mem_range.mp hi)) j).2
  -- The finite sum of contracted edges tends to zero.
  have hsum : Tendsto (fun j => ∑ i ∈ range k, χ^[j] (dist (a i) (a (i + 1))))
      atTop (𝓝 0) :=
    tendsto_sum_iterate hχ0 (fun i => dist (a i) (a (i + 1))) k
  -- Hence `dist x y ≤ 0`, so `x = y`.
  have hle : dist x y ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hsum
      (Eventually.of_forall hbound)
  exact dist_eq_zero.mp (le_antisymm hle dist_nonneg)

end VectorMetricContractions
