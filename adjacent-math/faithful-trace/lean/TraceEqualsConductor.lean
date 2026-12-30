/-
Formalization of §1 (core computation) of
`adjacent-math/faithful-trace/paper/ConductorAndMultiplicity.md`
in Infinilux/xiaoti-kuangzuo.

Scope: only the elementary identity behind §1.  For a commutative domain
`R`, its fraction field `K = Frac(R)`, and any intermediate `R`-subalgebra
`R ⊆ S ⊆ K` (no finiteness, Noetherian, local, or dimension-one hypothesis
is needed for this step), the trace ideal

  tr_R(S) = ⋁_{φ : S →ₗ[R] R} range φ

equals the conductor

  R : S = {r ∈ R | ∀ s ∈ S, r * s ∈ R}.

Not formalized: maximal Cohen–Macaulay/faithful-trace machinery, the
intersection over `R[x]` giving `ftr(R) ⊆ c`, the reverse inclusion
`c ⊆ ftr(R)`, and §§2–4 (multiplicity dichotomy and counterexamples).
-/

import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.RingTheory.Ideal.Basic

namespace FaithfulTrace

variable {R : Type*} [CommRing R] [IsDomain R]
variable (S : Subalgebra R (FractionRing R))

/-- The conductor `R : S`, as an ideal of `R`: those `r` with `r * s ∈ R`
for every `s ∈ S` (membership in `R` read inside `Frac(R)`). -/
def conductor : Ideal R where
  carrier := {r | ∀ s : S, ∃ r' : R,
    algebraMap R (FractionRing R) r' = algebraMap R (FractionRing R) r * s.1}
  zero_mem' := fun s => ⟨0, by simp⟩
  add_mem' := by
    rintro a b ha hb s
    obtain ⟨a', ha'⟩ := ha s
    obtain ⟨b', hb'⟩ := hb s
    exact ⟨a' + b', by rw [map_add, ha', hb', map_add]; ring⟩
  smul_mem' := by
    rintro c a ha s
    obtain ⟨a', ha'⟩ := ha s
    refine ⟨c * a', ?_⟩
    rw [map_mul, ha']
    simp [smul_eq_mul, map_mul]
    ring

/-- The trace ideal `tr_R(S)`: sum (supremum) of the ranges of all
`R`-linear maps `S → R`. -/
def traceIdeal : Ideal R :=
  ⨆ φ : S →ₗ[R] R, LinearMap.range φ

/-- Key step of §1: every `R`-linear `φ : S → R` is multiplication by
`φ 1 ∈ Frac(R)`, i.e. `φ a = φ(1) * a` inside `Frac(R)`. -/
theorem algebraMap_apply (φ : S →ₗ[R] R) (a : S) :
    algebraMap R (FractionRing R) (φ a)
      = algebraMap R (FractionRing R) (φ 1) * a.1 := by
  -- Write `a = x / y` in the fraction field, so `y • a = x` in `S`.
  obtain ⟨⟨x, y⟩, hy⟩ := IsLocalization.surj (nonZeroDivisors R) a.1
  have hy0 : (y : R) ≠ 0 := nonZeroDivisors.ne_zero y.2
  have hya : algebraMap R (FractionRing R) (y : R) * a.1
      = algebraMap R (FractionRing R) x := by
    rw [mul_comm]
    exact hy
  have hS : (y : R) • a = algebraMap R S x := by
    apply Subtype.ext
    show ((y : R) • a).1 = (algebraMap R S x).1
    rw [Algebra.smul_def]
    simp only [Subalgebra.coe_mul, Subalgebra.coe_algebraMap]
    exact hya
  have hφ : (y : R) * φ a = x * φ 1 := by
    have h1 : φ ((y : R) • a) = (y : R) * φ a := by
      rw [map_smul]; rfl
    have h2 : φ (algebraMap R S x) = x * φ 1 := by
      rw [Algebra.algebraMap_eq_smul_one, map_smul]; rfl
    rw [hS] at h1
    rw [h1] at h2
    exact h2
  -- Cancel the nonzero denominator inside `Frac(R)`.
  have hK : algebraMap R (FractionRing R) (y : R)
        * algebraMap R (FractionRing R) (φ a)
      = algebraMap R (FractionRing R) (y : R)
        * (algebraMap R (FractionRing R) (φ 1) * a.1) := by
    have := congrArg (algebraMap R (FractionRing R)) hφ
    rw [map_mul, map_mul] at this
    rw [this]
    have hx : algebraMap R (FractionRing R) x
        = algebraMap R (FractionRing R) (y : R) * a.1 := hya.symm
    rw [hx]; ring
  exact mul_left_cancel₀
    (fun h => hy0 (((IsFractionRing.injective R (FractionRing R)).eq_iff'
      (map_zero _)).mp h))
    hK

/-- Every value of every `φ : S →ₗ[R] R` lies in the conductor. -/
theorem apply_mem_conductor (φ : S →ₗ[R] R) (a : S) :
    φ a ∈ conductor S := by
  intro t
  refine ⟨φ (a * t), ?_⟩
  rw [algebraMap_apply S φ (a * t), algebraMap_apply S φ a]
  simp [Subalgebra.coe_mul]
  ring

/-- Multiplication by a conductor element, as an `R`-linear map `S → R`. -/
noncomputable def mulMap {r : R} (hr : r ∈ conductor S) : S →ₗ[R] R where
  toFun s := Classical.choose (hr s)
  map_add' := by
    intro s t
    apply IsFractionRing.injective R (FractionRing R)
    rw [map_add, Classical.choose_spec (hr (s + t)),
      Classical.choose_spec (hr s), Classical.choose_spec (hr t)]
    simp [Subalgebra.coe_add, mul_add]
  map_smul' := by
    intro c s
    apply IsFractionRing.injective R (FractionRing R)
    rw [RingHom.id_apply, smul_eq_mul, map_mul,
      Classical.choose_spec (hr (c • s)), Classical.choose_spec (hr s)]
    simp [Algebra.smul_def, Subalgebra.coe_mul]
    ring

theorem mulMap_one {r : R} (hr : r ∈ conductor S) : mulMap S hr 1 = r := by
  apply IsFractionRing.injective R (FractionRing R)
  show algebraMap R (FractionRing R) (Classical.choose (hr 1)) = _
  rw [Classical.choose_spec (hr 1)]
  simp

/-- **Main theorem (§1 core).** For any intermediate algebra
`R ⊆ S ⊆ Frac(R)`, the trace ideal of `S` equals its conductor:
`tr_R(S) = R : S`. -/
theorem traceIdeal_eq_conductor : traceIdeal S = conductor S := by
  apply le_antisymm
  · apply iSup_le
    rintro φ _ ⟨a, rfl⟩
    exact apply_mem_conductor S φ a
  · intro r hr
    have : r ∈ LinearMap.range (mulMap S hr) :=
      ⟨1, mulMap_one S hr⟩
    exact Submodule.mem_iSup_of_mem (mulMap S hr) this

end FaithfulTrace
