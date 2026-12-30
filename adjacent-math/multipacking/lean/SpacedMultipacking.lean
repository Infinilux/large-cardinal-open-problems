/-
Formalization of §2 (the geodesic-spacing observation) of
`adjacent-math/multipacking/paper/PlanarFPT.md` in Infinilux/xiaoti-kuangzuo.

Scope: only the elementary spacing lemma. If `x : Fin k → V` satisfies
`dist (x i) (x j) ≥ 3 * |i - j|` for all `i, j` (in the paper: `k` vertices
spaced three edges apart along a geodesic), then the range of `x` is a
multipacking: every ball `B(v, r)` with `r ≥ 1` contains at most `r` of the
chosen vertices. The proof is the paper's: a radius-`r` ball containing `t`
chosen vertices has first and last at distance at least `3 (t - 1)` and at
most `2r`, so `t ≤ ⌊2r/3⌋ + 1 ≤ r` for `r ≥ 1`.

Not formalized: §1 (FO expression / nowhere-dense model checking), the
planar diameter/treewidth reduction in the rest of §2, and the construction
of `x` from a long geodesic (the spacing hypothesis is taken as given).

Encoding notes: distances use `SimpleGraph.edist` (values in `ℕ∞`, `⊤` for
unreachable pairs) rather than `SimpleGraph.dist`, whose value `0` on
unreachable pairs would wrongly put unreachable vertices in every ball.
The ball is `{u | G.edist v u ≤ r}`.
-/
import Mathlib.Combinatorics.SimpleGraph.Metric

namespace Multipacking

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {k : ℕ} {x : Fin k → V}

/-- The spacing hypothesis of §2: chosen vertices are pairwise at distance
at least three times their index distance. -/
def Spaced (G : SimpleGraph V) (x : Fin k → V) : Prop :=
  ∀ i j : Fin k, ((3 * (j.val - i.val) : ℕ) : ℕ∞) ≤ G.edist (x i) (x j)

/-- A set `S` of vertices is a multipacking if every ball of radius `r ≥ 1`
contains at most `r` points of `S` (paper, opening paragraph). -/
def IsMultipacking (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ (v : V) (r : ℕ), 1 ≤ r →
    (S.filter (fun u => G.edist v u ≤ (r : ℕ∞))).card ≤ r

/-- Spaced vertices are distinct: distinct indices are at distance `≥ 3`. -/
theorem injective_of_spaced (hx : Spaced G x) : Function.Injective x := by
  intro i j hij
  by_contra hne
  have hval : i.val ≠ j.val := fun hv => hne (Fin.ext hv)
  rcases lt_or_gt_of_ne hval with hlt | hlt
  · have h := hx i j
    rw [hij, SimpleGraph.edist_self] at h
    have hpos : (0 : ℕ∞) < ((3 * (j.val - i.val) : ℕ) : ℕ∞) := by
      rw [← Nat.cast_zero, ENat.natCast_lt_natCast]
      exact Nat.mul_pos (by decide) (Nat.sub_pos_of_lt hlt)
    exact absurd h (not_le.mpr hpos)
  · have h := hx j i
    rw [hij, SimpleGraph.edist_self] at h
    have hpos : (0 : ℕ∞) < ((3 * (i.val - j.val) : ℕ) : ℕ∞) := by
      rw [← Nat.cast_zero, ENat.natCast_lt_natCast]
      exact Nat.mul_pos (by decide) (Nat.sub_pos_of_lt hlt)
    exact absurd h (not_le.mpr hpos)

/-- Index form of the §2 bound: a radius-`r` ball (`r ≥ 1`) contains at
most `r` of the spaced vertices, counted by index. -/
theorem card_filter_edist_le (hx : Spaced G x) (v : V) {r : ℕ} (hr : 1 ≤ r) :
    (Finset.univ.filter (fun i => G.edist v (x i) ≤ (r : ℕ∞))).card ≤ r := by
  set S := Finset.univ.filter (fun i => G.edist v (x i) ≤ (r : ℕ∞)) with hS
  rcases S.eq_empty_or_nonempty with h | h
  · rw [h]; exact Nat.zero_le r
  · -- First and last chosen indices inside the ball.
    set i₀ := S.min' h with hi₀
    set i₁ := S.max' h with hi₁
    have hi₀S : i₀ ∈ S := S.min'_mem h
    have hi₁S : i₁ ∈ S := S.max'_mem h
    have hle : i₀ ≤ i₁ := le_trans (S.min'_le i₀ hi₀S) (S.le_max' i₀ hi₀S)
    -- `S` has at most `i₁ - i₀ + 1` elements.
    have hcard : S.card ≤ i₁.val - i₀.val + 1 := by
      have hsub : S.image Fin.val ⊆ Finset.Icc i₀.val i₁.val := by
        intro n hn
        simp only [Finset.mem_image, Finset.mem_Icc] at hn ⊢
        obtain ⟨i, hiS, rfl⟩ := hn
        exact ⟨S.min'_le i hiS, S.le_max' i hiS⟩
      calc S.card = (S.image Fin.val).card :=
            (Finset.card_image_of_injective S Fin.val_injective).symm
        _ ≤ (Finset.Icc i₀.val i₁.val).card := Finset.card_le_card hsub
        _ = i₁.val - i₀.val + 1 := by rw [Nat.card_Icc]; omega
    -- First and last are at distance `≥ 3 (i₁ - i₀)` by spacing, and at
    -- distance `≤ 2r` through the center `v`.
    have hmem₀ : G.edist v (x i₀) ≤ (r : ℕ∞) := by
      have := hi₀S; simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact this
    have hmem₁ : G.edist v (x i₁) ≤ (r : ℕ∞) := by
      have := hi₁S; simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact this
    have hge : ((3 * (i₁.val - i₀.val) : ℕ) : ℕ∞) ≤ G.edist (x i₀) (x i₁) := hx i₀ i₁
    have hle2 : G.edist (x i₀) (x i₁) ≤ ((2 * r : ℕ) : ℕ∞) := by
      calc G.edist (x i₀) (x i₁)
          ≤ G.edist (x i₀) v + G.edist v (x i₁) := G.edist_triangle
        _ = G.edist v (x i₀) + G.edist v (x i₁) := by rw [SimpleGraph.edist_comm]
        _ ≤ (r : ℕ∞) + (r : ℕ∞) := add_le_add hmem₀ hmem₁
        _ = ((2 * r : ℕ) : ℕ∞) := by rw [← Nat.cast_add]; congr 1; omega
    have hnat : 3 * (i₁.val - i₀.val) ≤ 2 * r :=
      ENat.natCast_le_natCast.mp (le_trans hge hle2)
    -- `t ≤ (i₁ - i₀) + 1` and `3 (i₁ - i₀) ≤ 2r` give `t ≤ r` for `r ≥ 1`
    -- (the paper's `t ≤ ⌊2r/3⌋ + 1 ≤ r`).
    omega

/-- Main theorem (§2): the range of a spaced family is a multipacking. -/
theorem isMultipacking_range_of_spaced (hx : Spaced G x) :
    IsMultipacking G (Finset.univ.image x) := by
  intro v r hr
  have hinj := injective_of_spaced hx
  have h1 : (Finset.univ.image x).filter (fun u => G.edist v u ≤ (r : ℕ∞))
      = (Finset.univ.filter (fun i => G.edist v (x i) ≤ (r : ℕ∞))).image x := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨i, rfl⟩, hu⟩
      exact ⟨i, hu, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, rfl⟩, hi⟩
  rw [h1, Finset.card_image_of_injective _ hinj]
  exact card_filter_edist_le hx v hr

end Multipacking
