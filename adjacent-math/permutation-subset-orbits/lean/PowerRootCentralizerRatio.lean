/-
Formalization of equation (2) of `SharpPowerCentralizerRatio.md`
(adjacent-math/permutation-subset-orbits): for `x ∈ Sₙ`, `q = x ^ m`, and
`R` the set of `m`-th roots of `q` conjugate to `x`,

  |R| * |C(x)| = |C(q)|,

i.e. `R` is one orbit of the centralizer `C(q)` acting by conjugation, with
stabilizer `C(x)`.  The statement is proved here for an arbitrary finite
group `G` (the permutation case is `G = Equiv.Perm α`), which is a
strengthening: nothing about cycle structure is used.

Not formalized: the injection on roots, the sharp bound (1), the shift-sum
analysis (3), and the divisor recurrence.
-/
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Algebra.Group.Conj
import Mathlib.Data.Fintype.Card
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Group

open Finset

namespace PowerRootCentralizerRatio

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

open Classical

/-- The centralizer of `z`, as a finset of commuting elements. -/
def centralizerFinset (z : G) : Finset G :=
  Finset.univ.filter (fun h => h * z = z * h)

@[simp]
lemma mem_centralizerFinset {h z : G} :
    h ∈ centralizerFinset z ↔ h * z = z * h := by
  simp [centralizerFinset]

/-- The finset version of the centralizer has the same cardinality as
Mathlib's centralizer subgroup. -/
lemma card_centralizerFinset (z : G) :
    (centralizerFinset z).card
      = Nat.card (Subgroup.centralizer ({z} : Set G)) := by
  have hmem : ∀ h : G, h ∈ Subgroup.centralizer ({z} : Set G)
      ↔ h * z = z * h := by
    intro h
    rw [Subgroup.mem_centralizer_iff]
    constructor
    · intro hh; exact (hh z rfl).symm
    · intro hh g hg
      simp only [Set.mem_singleton_iff] at hg
      subst hg; exact hh.symm
  rw [← Nat.card_congr
    (α := {h : G // h * z = z * h})
    { toFun := fun h => ⟨h.1, (hmem h.1).mpr h.2⟩
      invFun := fun h => ⟨h.1, (hmem h.1).mp h.2⟩
      left_inv := fun h => Subtype.ext rfl
      right_inv := fun h => Subtype.ext rfl }]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rfl

/-- The set `R` of the paper: `m`-th roots of `q = x ^ m` conjugate to `x`,
as a finset. -/
noncomputable def rootsFinset (x : G) (m : ℕ) : Finset G :=
  Finset.univ.filter (fun y => y ^ m = x ^ m ∧ IsConj x y)

@[simp]
lemma mem_rootsFinset {x y : G} {m : ℕ} :
    y ∈ rootsFinset x m ↔ y ^ m = x ^ m ∧ IsConj x y := by
  simp [rootsFinset]

/-- Conjugation by an element of `C(x ^ m)` sends `x` into `R`. -/
lemma conj_mem_rootsFinset {x h : G} {m : ℕ}
    (hh : h ∈ centralizerFinset (x ^ m)) :
    h * x * h⁻¹ ∈ rootsFinset x m := by
  rw [mem_centralizerFinset] at hh
  rw [mem_rootsFinset]
  constructor
  · rw [conj_pow]
    have : h * x ^ m = x ^ m * h := hh
    calc h * x ^ m * h⁻¹ = x ^ m * h * h⁻¹ := by rw [this]
      _ = x ^ m := by group
  · exact isConj_iff.mpr ⟨h, rfl⟩

/-- Every element of `R` is conjugate to `x` by an element of `C(x ^ m)`:
if `y = g * x * g⁻¹` and `y ^ m = x ^ m`, then `g` centralizes `x ^ m`. -/
lemma exists_mem_centralizer_conj_eq {x y : G} {m : ℕ}
    (hy : y ∈ rootsFinset x m) :
    ∃ g ∈ centralizerFinset (x ^ m), g * x * g⁻¹ = y := by
  rw [mem_rootsFinset] at hy
  obtain ⟨hym, hyconj⟩ := hy
  obtain ⟨g, hg⟩ := isConj_iff.mp hyconj
  have hyx : y = g * x * g⁻¹ := hg.symm
  refine ⟨g, ?_, hyx.symm⟩
  rw [mem_centralizerFinset]
  have hpow : g * x ^ m * g⁻¹ = x ^ m := by
    rw [← conj_pow, ← hyx]
    exact hym
  calc g * x ^ m = g * x ^ m * g⁻¹ * g := by group
    _ = x ^ m * g := by rw [hpow]

/-- Each fiber of the conjugation map `C(x ^ m) → R`, `h ↦ h * x * h⁻¹`,
has cardinality `|C(x)|`: fixing `g` with `g * x * g⁻¹ = y`, the fiber is
`g * C(x)`. -/
lemma card_fiber {x y : G} {m : ℕ} (hy : y ∈ rootsFinset x m) :
    ((centralizerFinset (x ^ m)).filter
      (fun h => h * x * h⁻¹ = y)).card
      = (centralizerFinset x).card := by
  obtain ⟨g, hgC, hgy⟩ := exists_mem_centralizer_conj_eq hy
  rw [mem_centralizerFinset] at hgC
  apply Finset.card_bij (fun h _ => g⁻¹ * h)
  · -- maps into `C(x)`
    intro h hh
    simp only [Finset.mem_filter, mem_centralizerFinset] at hh ⊢
    obtain ⟨-, hhy⟩ := hh
    -- `h * x * h⁻¹ = g * x * g⁻¹`, so `g⁻¹ * h` commutes with `x`
    have h1 : h * x = y * h := by
      calc h * x = h * x * h⁻¹ * h := by group
        _ = y * h := by rw [hhy]
    have hgy' : g⁻¹ * y = x * g⁻¹ := by
      rw [← hgy]; group
    calc g⁻¹ * h * x = g⁻¹ * (h * x) := by rw [mul_assoc]
      _ = g⁻¹ * (y * h) := by rw [h1]
      _ = (g⁻¹ * y) * h := by rw [mul_assoc]
      _ = (x * g⁻¹) * h := by rw [hgy']
      _ = x * (g⁻¹ * h) := by rw [mul_assoc]
  · -- injective
    intro h₁ _ h₂ _ h
    have := congrArg (g * ·) h
    simpa using this
  · -- surjective onto `C(x)`
    intro c hc
    rw [mem_centralizerFinset] at hc
    refine ⟨g * c, ?_, by group⟩
    simp only [Finset.mem_filter, mem_centralizerFinset]
    constructor
    · -- `g * c` centralizes `x ^ m`: `g` does, and `c` commutes with `x`
      have hcpow : c * x ^ m = x ^ m * c :=
        (Commute.pow_right hc m).eq
      calc g * c * x ^ m = g * (c * x ^ m) := by rw [mul_assoc]
        _ = g * (x ^ m * c) := by rw [hcpow]
        _ = x ^ m * (g * c) := by rw [← mul_assoc, hgC, mul_assoc]
    · calc g * c * x * (g * c)⁻¹ = g * (c * x * c⁻¹) * g⁻¹ := by group
        _ = g * x * g⁻¹ := by
            have : c * x * c⁻¹ = x := by
              calc c * x * c⁻¹ = x * c * c⁻¹ := by rw [hc]
                _ = x := by group
            rw [this]
        _ = y := hgy

/-- Equation (2) of the paper, finset form:
`|R| * |C(x)| = |C(x ^ m)|`. -/
theorem card_roots_mul_card_centralizer (x : G) (m : ℕ) :
    (rootsFinset x m).card * (centralizerFinset x).card
      = (centralizerFinset (x ^ m)).card := by
  rw [Finset.card_eq_sum_card_fiberwise
    (s := centralizerFinset (x ^ m)) (t := rootsFinset x m)
    (f := fun h => h * x * h⁻¹)
    (fun h hh => conj_mem_rootsFinset hh)]
  rw [Finset.sum_congr rfl (fun y hy => card_fiber hy),
    Finset.sum_const, smul_eq_mul, mul_comm]

/-- Equation (2) of the paper, stated with Mathlib's centralizer subgroups:
the number of `m`-th roots of `x ^ m` conjugate to `x`, times `|C(x)|`,
equals `|C(x ^ m)|`.  For `G = Equiv.Perm α` this is exactly the paper's
`|R(q, ν)| * |C(x)| = |C(q)|` with `q = x ^ m`. -/
theorem card_roots_mul_card_centralizer_subgroup (x : G) (m : ℕ) :
    (rootsFinset x m).card
        * Nat.card (Subgroup.centralizer ({x} : Set G))
      = Nat.card (Subgroup.centralizer ({x ^ m} : Set G)) := by
  rw [← card_centralizerFinset, ← card_centralizerFinset]
  exact card_roots_mul_card_centralizer x m

end PowerRootCentralizerRatio
