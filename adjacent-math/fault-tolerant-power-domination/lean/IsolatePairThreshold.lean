import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-!
# Isolate-pair thresholds in fault-tolerant power domination

Source: `adjacent-math/fault-tolerant-power-domination/paper/JoinsAndSpiderDynamicProgramming.md`,
§1 (the threshold parameter `b_z(t)` and the fort facts behind it).

## What is formalized

* The definition of a fort (nonempty `F` such that every vertex outside `F`
  has zero or at least two neighbors in `F`, written as "not exactly one")
  and of the closed neighborhood `N[F]`.
* A singleton `{v}` is a fort iff `v` is isolated.
* Two distinct isolated vertices form a fort `F = {x, y}` with `N[F] = F`.
  Hence, by the fort characterization quoted in the paper (Proposition 3.1
  of Digrazia–Lucci–Tolomei), a `k`-fault-tolerant power dominating set must
  meet every pair of isolates in at least `k + 1` vertices; these are exactly
  the constraints the paper isolates in §1 ("the minimal neighborhoods being
  every isolated pair").
* The exact values of the paper's `b_z(t)`, i.e. the minimum size of a set
  meeting every pair of a `z`-element isolate set in at least `t` points:
  - `z ≤ 1`: the empty set works for every `t`, so `b_z(t) = 0`;
  - `z ≥ 2`, `t = 1`: feasible iff the complement has at most one element,
    minimum `z - 1`;
  - `z ≥ 2`, `t = 2`: feasible iff the set is everything, minimum `z`;
  - `z ≥ 2`, `t ≥ 3`: infeasible (`b_z(t) = ∞` in the paper).

## What is not formalized

Proposition 3.1 itself (the fort characterization of `k`-FPDS), the formula
`τ_t(G) = γ^(t-1)(H) + b_z(t)`, the join formula, the spider constraints,
and the dynamic-programming algorithm (§§1–3 beyond the isolate-pair step).
-/

namespace FaultTolerantPowerDomination

variable {V : Type*} (G : SimpleGraph V)

/-- A fort: a nonempty vertex set `F` whose outside vertices have either
zero or at least two neighbors in `F` (i.e. never exactly one). -/
def IsFort (F : Set V) : Prop :=
  F.Nonempty ∧ ∀ v ∉ F, ¬ ∃! u, u ∈ F ∧ G.Adj v u

/-- The closed neighborhood `N[F] = F ∪ {neighbors of F}`. -/
def closedNbhd (F : Set V) : Set V :=
  F ∪ {v | ∃ u ∈ F, G.Adj v u}

/-- A vertex with no neighbors. -/
def IsIsolatedVertex (v : V) : Prop :=
  ∀ u, ¬ G.Adj v u

/-- A singleton is a fort iff its vertex is isolated. -/
theorem singleton_isFort_iff (v : V) :
    IsFort G {v} ↔ IsIsolatedVertex G v := by
  constructor
  · intro h u hadj
    -- `u ≠ v` since there are no loops, so `u` is outside `{v}` and has
    -- exactly one neighbor (`v`) in it.
    have huv : u ≠ v := G.ne_of_adj hadj.symm
    exact h.2 u (by simp [huv]) ⟨v, ⟨rfl, hadj.symm⟩, by
      rintro w ⟨hw, -⟩
      exact hw⟩
  · intro h
    refine ⟨⟨v, rfl⟩, ?_⟩
    rintro w - ⟨u, ⟨hu, hadj⟩, -⟩
    rw [Set.mem_singleton_iff] at hu
    subst hu
    exact h w hadj.symm

/-- Two distinct isolated vertices form a fort whose closed neighborhood
is the pair itself. This is why isolate pairs impose the constraints
`|S ∩ {x, y}| ≥ t` in §1 of the paper. -/
theorem isolate_pair_isFort {x y : V} (hxy : x ≠ y)
    (hx : IsIsolatedVertex G x) (hy : IsIsolatedVertex G y) :
    IsFort G {x, y} ∧ closedNbhd G {x, y} = {x, y} := by
  have hno : ∀ v u : V, u ∈ ({x, y} : Set V) → ¬ G.Adj v u := by
    intro v u hu hadj
    rcases hu with rfl | rfl
    · exact hx v hadj.symm
    · exact hy v hadj.symm
  constructor
  · refine ⟨⟨x, Or.inl rfl⟩, ?_⟩
    rintro v - ⟨u, ⟨hu, hadj⟩, -⟩
    exact hno v u hu hadj
  · ext v
    constructor
    · rintro (hv | ⟨u, hu, hadj⟩)
      · exact hv
      · exact absurd hadj (hno v u hu)
    · intro hv
      exact Or.inl hv

/-! ## The isolate-pair threshold `b_z(t)` -/

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- `S` meets every pair of the isolate set `α` in at least `t` points:
the constraints coming from isolate-pair forts. -/
def PairMeets (t : ℕ) (S : Finset α) : Prop :=
  ∀ x y : α, x ≠ y → t ≤ (S ∩ {x, y}).card

/-- If there is at most one isolate there are no pair constraints, so the
empty set is feasible for every `t`: `b_z(t) = 0` for `z ≤ 1`. -/
theorem pairMeets_empty_of_card_le_one {t : ℕ} (hz : Fintype.card α ≤ 1) :
    PairMeets t (∅ : Finset α) := by
  intro x y hxy
  exact absurd (Fintype.card_le_one_iff.mp hz x y) hxy

/-- For `t = 1`, feasibility is exactly that at most one isolate is missed. -/
theorem pairMeets_one_iff (S : Finset α) :
    PairMeets 1 S ↔ (Finset.univ \ S).card ≤ 1 := by
  constructor
  · intro h
    by_contra hcon
    push Not at hcon
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hcon
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hx hy
    have h1 := h x y hxy
    have hempty : S ∩ {x, y} = ∅ := by
      ext z
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
        Finset.notMem_empty, iff_false]
      rintro ⟨hz, rfl | rfl⟩
      · exact hx hz
      · exact hy hz
    rw [hempty] at h1
    simp at h1
  · intro h x y hxy
    by_contra hcon
    push Not at hcon
    interval_cases hc : (S ∩ {x, y}).card
    · -- Neither `x` nor `y` is in `S`, so `{x, y} ⊆ univ \ S`.
      have hx : x ∉ S := by
        intro hxS
        have : x ∈ S ∩ {x, y} := Finset.mem_inter.mpr ⟨hxS, by simp⟩
        rw [Finset.card_eq_zero] at hc
        rw [hc] at this
        exact Finset.notMem_empty x this
      have hy : y ∉ S := by
        intro hyS
        have : y ∈ S ∩ {x, y} := Finset.mem_inter.mpr ⟨hyS, by simp⟩
        rw [Finset.card_eq_zero] at hc
        rw [hc] at this
        exact Finset.notMem_empty y this
      have hsub : ({x, y} : Finset α) ⊆ Finset.univ \ S := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
        rcases hz with rfl | rfl
        · exact hx
        · exact hy
      have := Finset.card_le_card hsub
      rw [Finset.card_pair hxy] at this
      omega

/-- For `z ≥ 2` and `t = 1` the minimum is `z - 1`: `b_z(1) = z - 1`. -/
theorem pairMeets_one_min (hz : 2 ≤ Fintype.card α) :
    (∃ S : Finset α, PairMeets 1 S ∧ S.card = Fintype.card α - 1) ∧
      ∀ S : Finset α, PairMeets 1 S → Fintype.card α - 1 ≤ S.card := by
  constructor
  · obtain ⟨x⟩ : Nonempty α := by
      rw [← Fintype.card_pos_iff]
      omega
    refine ⟨Finset.univ \ {x}, ?_, ?_⟩
    · rw [pairMeets_one_iff]
      have : Finset.univ \ (Finset.univ \ {x}) = {x} := by
        ext z
        simp [eq_comm]
      rw [this]
      simp
    · rw [Finset.card_sdiff_of_subset (Finset.subset_univ {x}),
        Finset.card_univ, Finset.card_singleton]
  · intro S hS
    rw [pairMeets_one_iff] at hS
    have h := Finset.card_sdiff_of_subset (Finset.subset_univ S)
    rw [Finset.card_univ] at h
    omega

/-- For `z ≥ 2` and `t = 2`, feasibility forces taking every isolate:
`b_z(2) = z`. -/
theorem pairMeets_two_iff (hz : 2 ≤ Fintype.card α) (S : Finset α) :
    PairMeets 2 S ↔ S = Finset.univ := by
  constructor
  · intro h
    apply Finset.eq_univ_of_forall
    intro x
    -- Pick `y ≠ x`, possible since `z ≥ 2`.
    obtain ⟨y, hyx⟩ : ∃ y : α, y ≠ x := by
      by_contra hcon
      push Not at hcon
      have : Fintype.card α ≤ 1 :=
        Fintype.card_le_one_iff.mpr fun a b => by rw [hcon a, hcon b]
      omega
    have h2 := h x y (Ne.symm hyx)
    have hsub : S ∩ {x, y} ⊆ ({x, y} : Finset α) := Finset.inter_subset_right
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_pair (Ne.symm hyx)] at hcard
    have heq : S ∩ {x, y} = {x, y} :=
      Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair (Ne.symm hyx)]; omega)
    have hxmem : x ∈ ({x, y} : Finset α) := by simp
    rw [← heq] at hxmem
    exact (Finset.mem_inter.mp hxmem).1
  · intro h x y hxy
    rw [h]
    simp [Finset.card_pair hxy]

/-- For `z ≥ 2` and `t ≥ 3` the pair constraints are infeasible, since a
pair has only two points: `b_z(t) = ∞`. -/
theorem pairMeets_infeasible_of_three_le (hz : 2 ≤ Fintype.card α)
    {t : ℕ} (ht : 3 ≤ t) (S : Finset α) : ¬ PairMeets t S := by
  obtain ⟨x, -, y, -, hxy⟩ :
      ∃ x ∈ (Finset.univ : Finset α), ∃ y ∈ Finset.univ, x ≠ y := by
    apply Finset.one_lt_card.mp
    rw [Finset.card_univ]
    omega
  intro h
  have hle := h x y hxy
  have hsub : S ∩ {x, y} ⊆ ({x, y} : Finset α) := Finset.inter_subset_right
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_pair hxy] at hcard
  omega

end FaultTolerantPowerDomination
