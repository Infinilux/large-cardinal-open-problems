/-
Formalization of §1 (algebraic / covering part) of
`problems/bounded-finitely-periodic-free-extension/PaperProof.md`
("Free extensions of bounded finitely periodic permutation groups").

Scope: only the elementary facts of §1 are formalized:
  * `Per g = {u | ∃ k ≥ 1, (g ^ k) u = u}` finite implies the fixed-point
    set of `g` is finite and no positive power of `g` is the identity
    (in particular a nonidentity element of a finitely periodic group
    has infinite order);
  * for a bound `d : ℕ → ℕ`, the sets
    `K n = {g | ∀ j, max (g j) (g⁻¹ j) ≤ d j + n}`
    are closed under inversion, increasing in `n`, and cover every
    eventually bounded subgroup `G` (eventual bound: `g j < d j` for all
    but finitely many `j`, for each `g ∈ G`);
  * the elementary finiteness of coordinate images `{g a | g ∈ K n}`
    (and over a finite set of coordinates), which in the paper is
    deduced from compactness but here follows directly from the bound.

Not formalized: compactness of `K n` in the pointwise topology, the
converse construction of `d` from a `K_σ` cover, and everything in
§2–§4 (the free-extension construction and its consequences).
-/
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Order.Filter.Cofinite
import Mathlib.Data.Set.Finite.Lemmas

namespace BoundedFinitelyPeriodic

open Filter

/-- Periodic points of a permutation of `ℕ`: `Per(g)` in the paper. -/
def Per (g : Equiv.Perm ℕ) : Set ℕ :=
  {u | ∃ k : ℕ, 1 ≤ k ∧ (g ^ k) u = u}

/-- Fixed points of `g` are periodic (take `k = 1`). -/
theorem fixedPoints_subset_Per (g : Equiv.Perm ℕ) :
    {u | g u = u} ⊆ Per g := by
  intro u hu
  exact ⟨1, le_refl 1, by rw [pow_one]; exact hu⟩

/-- If `Per g` is finite then `g` has finitely many fixed points. -/
theorem finite_fixedPoints_of_finite_Per {g : Equiv.Perm ℕ}
    (h : (Per g).Finite) : {u | g u = u}.Finite :=
  h.subset (fixedPoints_subset_Per g)

/-- If some positive power of `g` is the identity, every point is
periodic. -/
theorem Per_eq_univ_of_pow_eq_one {g : Equiv.Perm ℕ} {m : ℕ}
    (hm : 1 ≤ m) (h : g ^ m = 1) : Per g = Set.univ := by
  apply Set.eq_univ_of_forall
  intro u
  exact ⟨m, hm, by rw [h]; rfl⟩

/-- If `Per g` is finite, no positive power of `g` is the identity;
in particular `g ≠ 1` and `g` has infinite order.  This is the paper's
"no nonidentity element of `G` can have finite order". -/
theorem pow_ne_one_of_finite_Per {g : Equiv.Perm ℕ}
    (h : (Per g).Finite) {m : ℕ} (hm : 1 ≤ m) : g ^ m ≠ 1 := by
  intro hpow
  rw [Per_eq_univ_of_pow_eq_one hm hpow] at h
  exact Set.infinite_univ h

/-- The covering sets `K_n` of §1, for a fixed bound `d : ℕ → ℕ`. -/
def K (d : ℕ → ℕ) (n : ℕ) : Set (Equiv.Perm ℕ) :=
  {g | ∀ j, max (g j) (g⁻¹ j) ≤ d j + n}

/-- `K n` is symmetric under inversion. -/
theorem inv_mem_K {d : ℕ → ℕ} {n : ℕ} {g : Equiv.Perm ℕ}
    (hg : g ∈ K d n) : g⁻¹ ∈ K d n := by
  intro j
  have h := hg j
  rw [inv_inv, max_comm]
  exact h

/-- Membership of `g⁻¹` in `K n` is equivalent to membership of `g`. -/
theorem inv_mem_K_iff {d : ℕ → ℕ} {n : ℕ} {g : Equiv.Perm ℕ} :
    g⁻¹ ∈ K d n ↔ g ∈ K d n :=
  ⟨fun h => by have h' := inv_mem_K h; rw [inv_inv] at h'; exact h', inv_mem_K⟩

/-- The sets `K n` increase with `n`. -/
theorem K_mono (d : ℕ → ℕ) : Monotone (K d) := by
  intro n m hnm g hg j
  exact le_trans (hg j) (by omega)

/-- Coordinate images of `K n` are finite, directly from the bound
`g a ≤ d a + n` (the paper deduces this from compactness). -/
theorem finite_image_K (d : ℕ → ℕ) (n a : ℕ) :
    {x | ∃ g ∈ K d n, g a = x}.Finite := by
  apply Set.Finite.subset (Finset.finite_toSet (Finset.range (d a + n + 1)))
  intro x hx
  cases hx with
  | intro g hg =>
    cases hg with
    | intro hg hgx =>
      rw [← hgx]
      simp only [Finset.coe_range, Set.mem_Iio]
      have hle := le_trans (le_max_left _ _) (hg a)
      omega

/-- More generally `K_n[F] = {g a | g ∈ K n, a ∈ F}` is finite for
finite `F`, as in §1. -/
theorem finite_image_K_of_finite (d : ℕ → ℕ) (n : ℕ) {F : Set ℕ}
    (hF : F.Finite) :
    {x | ∃ g ∈ K d n, ∃ a ∈ F, g a = x}.Finite := by
  have : {x | ∃ g ∈ K d n, ∃ a ∈ F, g a = x}
      = ⋃ a ∈ F, {x | ∃ g ∈ K d n, g a = x} := by
    apply Set.ext
    intro x
    constructor
    · intro hx
      cases hx with
      | intro g hg =>
        cases hg with
        | intro hg hgx =>
          cases hgx with
          | intro a ha =>
            cases ha with
            | intro haF hax =>
              exact Set.mem_biUnion haF ⟨g, hg, hax⟩
    · intro hx
      cases Set.mem_iUnion.mp hx with
      | intro a ha =>
        cases Set.mem_iUnion.mp ha with
        | intro haF hax =>
          cases hax with
          | intro g hg =>
            cases hg with
            | intro hg hgx => exact ⟨g, hg, a, haF, hgx⟩
  rw [this]
  exact hF.biUnion (fun a _ => finite_image_K d n a)

/-- Coverage: if `G ≤ Sym(ℕ)` is eventually bounded by `d`
(each `g ∈ G` satisfies `g j < d j` for all but finitely many `j`),
then every `g ∈ G` lies in some `K n`; i.e. `G ⊆ ⋃ n, K d n`.
The finitely many exceptional coordinates of `g` and `g⁻¹` are absorbed
by one `n`, as in the paper. -/
theorem exists_mem_K_of_eventually_bounded {d : ℕ → ℕ}
    {G : Subgroup (Equiv.Perm ℕ)}
    (hG : ∀ g ∈ G, ∀ᶠ j in cofinite, g j < d j)
    {g : Equiv.Perm ℕ} (hg : g ∈ G) :
    ∃ n, g ∈ K d n := by
  have h1 : {j | ¬ g j < d j}.Finite :=
    eventually_cofinite.mp (hG g hg)
  have h2 : {j | ¬ g⁻¹ j < d j}.Finite :=
    eventually_cofinite.mp (hG g⁻¹ (G.inv_mem hg))
  -- The exceptional set is finite, so the values there are bounded.
  refine ⟨(h1.union h2).toFinset.sup (fun j => max (g j) (g⁻¹ j)), fun j => ?_⟩
  by_cases hj : j ∈ {j | ¬ g j < d j} ∪ {j | ¬ g⁻¹ j < d j}
  · have hle : max (g j) (g⁻¹ j)
        ≤ (h1.union h2).toFinset.sup (fun j => max (g j) (g⁻¹ j)) :=
      Finset.le_sup (f := fun j => max (g j) (g⁻¹ j)) ((h1.union h2).mem_toFinset.mpr hj)
    omega
  · simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hj
    have hlt : max (g j) (g⁻¹ j) < d j := max_lt hj.1 hj.2
    omega

/-- The union of the `K n` contains `G`. -/
theorem subgroup_subset_iUnion_K {d : ℕ → ℕ}
    {G : Subgroup (Equiv.Perm ℕ)}
    (hG : ∀ g ∈ G, ∀ᶠ j in cofinite, g j < d j) :
    (G : Set (Equiv.Perm ℕ)) ⊆ ⋃ n, K d n := by
  intro g hg
  cases exists_mem_K_of_eventually_bounded hG hg with
  | intro n hn => exact Set.mem_iUnion_of_mem n hn

end BoundedFinitelyPeriodic
