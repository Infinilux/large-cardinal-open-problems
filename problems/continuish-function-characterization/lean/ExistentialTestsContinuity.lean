/-
Formalization of Theorem 1 of
`problems/continuish-function-characterization/paper/ExistentialTestsContinuity.md`
in Infinilux/xiaoti-kuangzuo: a map `f : ℝ → ℝ` is continuous iff it is
continuish for single-existential tests, and hence iff it is
`∀∃`-continuish (one universal, one existential variable).

Encoding and scope.  The paper defines `Γ`-continuishness using arbitrary
finite tuples of continuous auxiliary maps and arbitrary first-order sentences
in `Γ`.  Following the task's allowance, the formula syntax is encoded only
in the shape actually needed, namely the paper's sentence (1)

  ∃ x, d x = z x ∧ x ≠ c x ∧ H (F x) (F (c x)) = z x,

where `d c z : ℝ → ℝ` and `H : ℝ → ℝ → ℝ` are continuous auxiliary maps and
`F` is the distinguished unary map being tested.  This is a genuine
single-existential sentence in the paper's sense, so the characterization
proved here is the paper's: continuity trivially implies continuishness for
any class of tests, and the refuting test constructed from a discontinuity
has exactly this shape.  The `∀∃` version adds a dummy universal variable in
front, as in the paper.  The `∀*∃*` item (2) of Theorem 1, the Conway and
Darboux corollaries, Theorem 2 (universal tests) and Theorem 3 (metric
spaces) are not formalized.
-/

import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.Real.Lemmas

open Filter Topology

namespace Continuish

/-- A single-existential test of the shape of the paper's sentence (1):
continuous auxiliary maps `d c z` and `H`, with `F` the tested map. -/
structure ExistTest where
  d : ℝ → ℝ
  c : ℝ → ℝ
  z : ℝ → ℝ
  H : ℝ → ℝ → ℝ
  hd : Continuous d
  hc : Continuous c
  hz : Continuous z
  hH : Continuous (fun p : ℝ × ℝ => H p.1 p.2)

/-- The body of sentence (1) at the witness `x`, for the tested map `F`. -/
def Body (t : ExistTest) (F : ℝ → ℝ) (x : ℝ) : Prop :=
  t.d x = t.z x ∧ x ≠ t.c x ∧ t.H (F x) (F (t.c x)) = t.z x

/-- Sentence (1) holds for `F`: a single existential quantifier. -/
def Holds (t : ExistTest) (F : ℝ → ℝ) : Prop :=
  ∃ x, Body t F x

/-- Sentence (1) with a dummy universal variable in front: a `∀∃` sentence
with the same truth value, as in the paper. -/
def HoldsForallExists (t : ExistTest) (F : ℝ → ℝ) : Prop :=
  ∀ _y : ℝ, ∃ x, Body t F x

theorem holdsForallExists_iff (t : ExistTest) (F : ℝ → ℝ) :
    HoldsForallExists t F ↔ Holds t F := by
  constructor
  · intro h
    exact h 0
  · intro h _y
    exact h

/-- `f` is continuish for single-existential tests (of the encoded shape):
every such sentence true for all continuous `g` is true for `f`. -/
def ExistContinuish (f : ℝ → ℝ) : Prop :=
  ∀ t : ExistTest, (∀ g : ℝ → ℝ, Continuous g → Holds t g) → Holds t f

/-- `f` is `∀∃`-continuish (one universal, one existential variable). -/
def ForallExistsContinuish (f : ℝ → ℝ) : Prop :=
  ∀ t : ExistTest,
    (∀ g : ℝ → ℝ, Continuous g → HoldsForallExists t g) →
      HoldsForallExists t f

theorem forallExistsContinuish_iff_existContinuish (f : ℝ → ℝ) :
    ForallExistsContinuish f ↔ ExistContinuish f := by
  constructor
  · intro hf t ht
    rw [← holdsForallExists_iff]
    exact hf t (fun g hg => (holdsForallExists_iff t g).mpr (ht g hg))
  · intro hf t ht
    rw [holdsForallExists_iff]
    exact hf t (fun g hg => (holdsForallExists_iff t g).mp (ht g hg))

/-- The heart of Theorem 1: a discontinuous `f` fails a single-existential
test that every continuous `g` passes.  The test is the paper's: for a
sequence `u n → a` with `dist (f (u n)) (f a) ≥ ε`, take
`d x = dist(x, {a} ∪ range u)`, `c x = a`, `z x = 0`,
`H u v = max (dist u v - ε / 2) 0`. -/
theorem not_existContinuish_of_not_continuous {f : ℝ → ℝ}
    (hf : ¬ Continuous f) : ¬ ExistContinuish f := by
  -- A point of discontinuity `a` and a witnessing `ε`.
  obtain ⟨a, ha⟩ : ∃ a, ¬ ContinuousAt f a := by
    by_contra h
    push_neg at h
    exact hf (continuous_iff_continuousAt.mpr h)
  rw [Metric.continuousAt_iff] at ha
  push_neg at ha
  obtain ⟨ε, hε, hε'⟩ := ha
  -- A sequence `u n → a`, `u n ≠ a`, with `dist (f (u n)) (f a) ≥ ε`.
  have key : ∀ n : ℕ, ∃ x : ℝ,
      dist x a < 1 / (n + 1 : ℝ) ∧ ε ≤ dist (f x) (f a) := by
    intro n
    have hpos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
    obtain ⟨x, hx1, hx2⟩ := hε' _ hpos
    exact ⟨x, hx1, hx2⟩
  choose u hu_dist hu_far using key
  have hu_ne : ∀ n, u n ≠ a := by
    intro n hn
    have h := hu_far n
    rw [hn] at h
    simp at h
    linarith
  have hu_tendsto : Tendsto u atTop (𝓝 a) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
    refine ⟨N, fun n hn => ?_⟩
    have h1 : dist (u n) a < 1 / (n + 1 : ℝ) := hu_dist n
    have h2 : (1 : ℝ) / (n + 1 : ℝ) ≤ 1 / (N + 1 : ℝ) := by
      apply one_div_le_one_div_of_le (by positivity)
      have h3 : (N : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    linarith
  -- The set `A = {a} ∪ range u` is compact, hence closed.
  set A : Set ℝ := insert a (Set.range u) with hA
  have hA_closed : IsClosed A :=
    hu_tendsto.isCompact_insert_range.isClosed
  have hA_nonempty : A.Nonempty := ⟨a, Or.inl rfl⟩
  -- The test.
  let t : ExistTest :=
    { d := fun x => Metric.infDist x A
      c := fun _ => a
      z := fun _ => 0
      H := fun u v => max (dist u v - ε / 2) 0
      hd := Metric.continuous_infDist_pt A
      hc := continuous_const
      hz := continuous_const
      hH := by
        apply Continuous.max _ continuous_const
        exact (continuous_fst.dist continuous_snd).sub continuous_const }
  intro hcont
  -- Every continuous `g` passes the test: late `u n` are witnesses.
  have hpass : ∀ g : ℝ → ℝ, Continuous g → Holds t g := by
    intro g hg
    have hlim : Tendsto (fun n => dist (g (u n)) (g a)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n => g (u n)) atTop (𝓝 (g a)) :=
        (hg.tendsto a).comp hu_tendsto
      have h2 : Tendsto (fun n => dist (g (u n)) (g a)) atTop
          (𝓝 (dist (g a) (g a))) := h1.dist tendsto_const_nhds
      simpa using h2
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim) (ε / 2) (by linarith)
    refine ⟨u N, ?_, ?_, ?_⟩
    · show Metric.infDist (u N) A = 0
      exact Metric.infDist_zero_of_mem (Or.inr ⟨N, rfl⟩)
    · exact hu_ne N
    · show max (dist (g (u N)) (g a) - ε / 2) 0 = 0
      have hlt : dist (g (u N)) (g a) < ε / 2 := by
        have h := hN N le_rfl
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at h
      exact max_eq_right (by linarith)
  -- But `f` fails it.
  obtain ⟨x, hx_d, hx_ne, hx_H⟩ := hcont t hpass
  have hx_mem : x ∈ A := by
    rw [hA_closed.mem_iff_infDist_zero hA_nonempty]
    exact hx_d
  have hx_eq : ∃ n, x = u n := by
    rcases hx_mem with rfl | ⟨n, hn⟩
    · exact absurd rfl hx_ne
    · exact ⟨n, hn.symm⟩
  obtain ⟨n, rfl⟩ := hx_eq
  have hle : dist (f (u n)) (f a) ≤ ε / 2 := by
    have h : max (dist (f (u n)) (f a) - ε / 2) 0 = 0 := hx_H
    have h2 : dist (f (u n)) (f a) - ε / 2 ≤
        max (dist (f (u n)) (f a) - ε / 2) 0 := le_max_left _ _
    rw [h] at h2
    linarith
  have := hu_far n
  linarith

/-- Theorem 1, items (1) ⟺ (4): continuity is equivalent to continuishness
for single-existential tests. -/
theorem continuous_iff_existContinuish (f : ℝ → ℝ) :
    Continuous f ↔ ExistContinuish f := by
  constructor
  · intro hf t ht
    exact ht f hf
  · intro hf
    by_contra hnc
    exact not_existContinuish_of_not_continuous hnc hf

/-- Theorem 1, items (1) ⟺ (3): continuity is equivalent to
`∀∃`-continuishness with one universal and one existential variable. -/
theorem continuous_iff_forallExistsContinuish (f : ℝ → ℝ) :
    Continuous f ↔ ForallExistsContinuish f := by
  rw [forallExistsContinuish_iff_existContinuish]
  exact continuous_iff_existContinuish f

end Continuish
