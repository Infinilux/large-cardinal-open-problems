/-
Formalization of one elementary step from §2 of
`adjacent-math/image-multiplication-modules/paper/DimensionThreeClassification.md`
in Infinilux/xiaoti-kuangzuo: "A linear map preserving every line is scalar,
say D = λI, also in the one-dimensional case."

Scope: only this linear-algebra fact.  The IMM criterion, the dimension-three
classification, and everything about the square-zero Artinian ring are NOT
formalized here.

Statement: if `f : V →ₗ[k] V` over a field `k` has every nonzero vector as an
eigenvector (each line is preserved), then there is a single scalar `c` with
`f v = c • v` for all `v`, i.e. `f = c • LinearMap.id`.
-/

import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Module.Torsion.Field
import Mathlib.Tactic.Abel

namespace ImageMultiplicationModules

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- If every nonzero vector is an eigenvector of `f`, the eigenvalue is
independent of the vector: `f` is a scalar multiple of the identity. -/
theorem exists_smul_apply_of_forall_eigenvector (f : V →ₗ[k] V)
    (h : ∀ v : V, v ≠ 0 → ∃ c : k, f v = c • v) :
    ∃ c : k, ∀ v : V, f v = c • v := by
  by_cases hV : ∃ x : V, x ≠ 0
  · obtain ⟨x, hx⟩ := hV
    obtain ⟨c, hc⟩ := h x hx
    refine ⟨c, fun v ↦ ?_⟩
    by_cases hv : v = 0
    · simp [hv]
    obtain ⟨d, hd⟩ := h v hv
    suffices hdc : d = c by rw [hd, hdc]
    -- It suffices to show `d • v = c • v`, since `v ≠ 0`.
    suffices hdv : d • v = c • v by
      have : (d - c) • v = 0 := by rw [sub_smul, hdv, sub_self]
      rcases smul_eq_zero.mp this with h' | h'
      · exact sub_eq_zero.mp h'
      · exact absurd h' hv
    by_cases hxv : x + v = 0
    · -- Then `v = -x`, so `f v = c • v` directly.
      have hvx : v = -x := by
        have := congrArg (· + -x) hxv
        simpa [add_assoc] using this
      rw [← hd, hvx, map_neg, hc]
      simp [smul_neg]
    · obtain ⟨e, he⟩ := h (x + v) hxv
      have key : (e - c) • x + (e - d) • v = 0 := by
        have hsum : e • (x + v) = c • x + d • v := by
          rw [← he, map_add, hc, hd]
        calc (e - c) • x + (e - d) • v
            = (e • x + e • v) - (c • x + d • v) := by
              rw [sub_smul, sub_smul]; abel
          _ = e • (x + v) - (c • x + d • v) := by rw [smul_add]
          _ = 0 := by rw [hsum, sub_self]
      by_cases hed : e = d
      · subst hed
        simp only [sub_self, zero_smul, add_zero] at key
        rcases smul_eq_zero.mp key with h' | h'
        · rw [sub_eq_zero.mp h']
        · exact absurd h' hx
      · -- Otherwise `v` is a scalar multiple of `x`, and `f` acts on it by `c`.
        have hvmul : (e - d) • v = (c - e) • x := by
          have h2 : (e - d) • v = -((e - c) • x) := eq_neg_of_add_eq_zero_right key
          rw [h2, ← neg_smul, neg_sub]
        have hfv : f v = c • v := by
          have h1 : (e - d) • f v = (e - d) • (c • v) := by
            calc (e - d) • f v = f ((e - d) • v) := (map_smul f (e - d) v).symm
              _ = f ((c - e) • x) := by rw [hvmul]
              _ = (c - e) • (c • x) := by rw [map_smul, hc]
              _ = c • ((c - e) • x) := by rw [smul_smul, smul_smul, mul_comm]
              _ = c • ((e - d) • v) := by rw [← hvmul]
              _ = (e - d) • (c • v) := by rw [smul_smul, smul_smul, mul_comm]
          have h2 : (e - d) • (f v - c • v) = 0 := by
            rw [smul_sub, h1, sub_self]
          rcases smul_eq_zero.mp h2 with h' | h'
          · exact absurd (sub_eq_zero.mp h') hed
          · exact sub_eq_zero.mp h'
        rw [← hd, hfv]
  · refine ⟨0, fun v ↦ ?_⟩
    by_cases hv : v = 0
    · simp [hv]
    · exact (hV ⟨v, hv⟩).elim

/-- Corollary in the form `f = c • LinearMap.id`. -/
theorem exists_smul_id_of_forall_eigenvector (f : V →ₗ[k] V)
    (h : ∀ v : V, v ≠ 0 → ∃ c : k, f v = c • v) :
    ∃ c : k, f = c • LinearMap.id := by
  obtain ⟨c, hc⟩ := exists_smul_apply_of_forall_eigenvector f h
  exact ⟨c, LinearMap.ext fun v ↦ by simp [hc v]⟩

end ImageMultiplicationModules
