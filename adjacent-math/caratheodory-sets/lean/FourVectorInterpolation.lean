/-
Formalization of the elementary interpolation-functional observation in
`adjacent-math/caratheodory-sets/paper/DistanceWithoutExtension.md`
("A Carathéodory set without norm-preserving extension").

Scope: only the four-vector linear algebra at the start of the paper.
With v₁=e₁, v₂=e₂, v₃=e₃, v₄=-(1,1,1) in ℂ³ (indexed here by `Fin 4`,
coordinates by `Fin 3`), we prove:
  * values `w : Fin 4 → ℂ` with `∑ i, w i = 0` are realized by a unique
    complex linear functional `ℓ` with `ℓ (v i) = w i` for all `i`
    (the sole linear relation `∑ v i = 0` is respected);
  * if `‖w i‖ ≤ M` for all `i`, then `‖ℓ z‖ ≤ M` on
    `B = {∑ i, c i • v i : ∑ i, ‖c i‖ ≤ 1}`;
  * consequently, for distinct `i j` and any `a b : ℂ` there is a linear
    functional with `ℓ (v i) = a`, `ℓ (v j) = b` (assigning `-a, -b` to
    the other two vectors, as in the paper) and `‖ℓ z‖ ≤ max ‖a‖ ‖b‖`
    on `B`; in particular `a, b` in the closed unit disk give `ℓ` mapping
    `B` into the closed unit disk.

Not formalized: strictness on the interior `Ω` (maximum modulus), the
Carathéodory distance equality (Schwarz–Pick, pseudohyperbolic geometry),
and the failure of norm-preserving extension (Schwarz lemma equality case,
holomorphic identity theorem). Those are the analytic parts of the paper.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin

open Finset

namespace CaratheodorySets

/-- The four vectors `v₁=e₁, v₂=e₂, v₃=e₃, v₄=-(1,1,1)` in `ℂ³`. -/
def vecs : Fin 4 → Fin 3 → ℂ :=
  ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![-1, -1, -1]]

/-- The balanced convex body `B = {∑ i, c i • v i : ∑ i, ‖c i‖ ≤ 1}`. -/
def bodyB : Set (Fin 3 → ℂ) :=
  {z | ∃ c : Fin 4 → ℂ, (∑ i, ‖c i‖) ≤ 1 ∧ z = ∑ i, c i • vecs i}

/-- The linear functional with coordinate weights `w 0, w 1, w 2`. -/
def functional (w : Fin 4 → ℂ) : (Fin 3 → ℂ) →ₗ[ℂ] ℂ where
  toFun z := w 0 * z 0 + w 1 * z 1 + w 2 * z 2
  map_add' x y := by
    simp only [Pi.add_apply]
    ring
  map_smul' c x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

theorem functional_apply (w : Fin 4 → ℂ) (z : Fin 3 → ℂ) :
    functional w z = w 0 * z 0 + w 1 * z 1 + w 2 * z 2 := rfl

/-- If the prescribed values sum to zero (the sole linear relation
`∑ v i = 0` is respected), `functional w` takes value `w i` at `v i`. -/
theorem functional_vecs (w : Fin 4 → ℂ) (hw : ∑ i, w i = 0) (i : Fin 4) :
    functional w (vecs i) = w i := by
  rw [Fin.sum_univ_four] at hw
  fin_cases i <;> simp [functional_apply, vecs]
  linear_combination -hw

/-- Uniqueness: a linear functional is determined by its values on the
first three vectors, which form the standard basis. -/
theorem eq_functional_of_apply_vecs (w : Fin 4 → ℂ)
    (ℓ : (Fin 3 → ℂ) →ₗ[ℂ] ℂ) (hℓ : ∀ i, ℓ (vecs i) = w i) :
    ℓ = functional w := by
  refine LinearMap.ext fun z => ?_
  have hz : z = z 0 • vecs 0 + z 1 • vecs 1 + z 2 • vecs 2 := by
    funext k
    fin_cases k <;> simp [vecs]
  calc ℓ z = ℓ (z 0 • vecs 0 + z 1 • vecs 1 + z 2 • vecs 2) := congrArg ℓ hz
    _ = z 0 * w 0 + z 1 * w 1 + z 2 * w 2 := by
        simp [map_add, map_smul, hℓ, smul_eq_mul]
    _ = functional w z := by
        rw [functional_apply]
        ring

/-- Existence and uniqueness of the interpolating functional for
sum-zero prescribed values. -/
theorem existsUnique_functional (w : Fin 4 → ℂ) (hw : ∑ i, w i = 0) :
    ∃! ℓ : (Fin 3 → ℂ) →ₗ[ℂ] ℂ, ∀ i, ℓ (vecs i) = w i :=
  ⟨functional w, functional_vecs w hw,
    fun ℓ hℓ => eq_functional_of_apply_vecs w ℓ hℓ⟩

/-- Bound on `B`: if all prescribed values have norm at most `M`, so does
`ℓ z` for `z ∈ B`, by the triangle inequality. -/
theorem norm_functional_le_of_mem_bodyB (w : Fin 4 → ℂ) (hw : ∑ i, w i = 0)
    {M : ℝ} (hM : ∀ i, ‖w i‖ ≤ M) {z : Fin 3 → ℂ} (hz : z ∈ bodyB) :
    ‖functional w z‖ ≤ M := by
  obtain ⟨c, hc, rfl⟩ := hz
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0)
  have hℓ : functional w (∑ i, c i • vecs i) = ∑ i, c i * w i := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul, functional_vecs w hw i, smul_eq_mul]
  rw [hℓ]
  calc ‖∑ i, c i * w i‖ ≤ ∑ i, ‖c i * w i‖ := norm_sum_le _ _
    _ = ∑ i, ‖c i‖ * ‖w i‖ := by
        apply Finset.sum_congr rfl
        intro i _
        rw [norm_mul]
    _ ≤ ∑ i, ‖c i‖ * M := by
        apply Finset.sum_le_sum
        intro i _
        exact mul_le_mul_of_nonneg_left (hM i) (norm_nonneg _)
    _ = (∑ i, ‖c i‖) * M := by rw [Finset.sum_mul]
    _ ≤ 1 * M := by
        exact mul_le_mul_of_nonneg_right hc hM0
    _ = M := one_mul M

/-- Two-point interpolation, as in the paper: for distinct `i j` and any
`a b`, assigning `-a, -b` to the other two vectors gives a linear
functional with `ℓ (v i) = a`, `ℓ (v j) = b`, bounded by `max ‖a‖ ‖b‖`
on `B`. -/
theorem exists_functional_two_point {i j : Fin 4} (hij : i ≠ j) (a b : ℂ) :
    ∃ ℓ : (Fin 3 → ℂ) →ₗ[ℂ] ℂ, ℓ (vecs i) = a ∧ ℓ (vecs j) = b ∧
      ∀ z ∈ bodyB, ‖ℓ z‖ ≤ max ‖a‖ ‖b‖ := by
  -- The two remaining indices.
  have hcard : (Finset.univ \ {i, j}).card = 2 := by
    rw [Finset.card_sdiff]
    simp [hij]
  obtain ⟨k, l, hkl, hcompl⟩ := Finset.card_eq_two.mp hcard
  have hk : k ∉ ({i, j} : Finset (Fin 4)) := by
    have : k ∈ Finset.univ \ {i, j} := by rw [hcompl]; simp
    exact (Finset.mem_sdiff.mp this).2
  have hl : l ∉ ({i, j} : Finset (Fin 4)) := by
    have : l ∈ Finset.univ \ {i, j} := by rw [hcompl]; simp
    exact (Finset.mem_sdiff.mp this).2
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk hl
  obtain ⟨hki, hkj⟩ := hk
  obtain ⟨hli, hlj⟩ := hl
  -- Every index is one of `i, j, k, l`.
  have hcover : ∀ x : Fin 4, x = i ∨ x = j ∨ x = k ∨ x = l := by
    intro x
    by_cases hxi : x = i
    · exact Or.inl hxi
    by_cases hxj : x = j
    · exact Or.inr (Or.inl hxj)
    have hx : x ∈ Finset.univ \ {i, j} := by
      simp [hxi, hxj]
    rw [hcompl] at hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  -- The prescribed values: `a` at `i`, `b` at `j`, `-a` at `k`, `-b` at `l`.
  set w : Fin 4 → ℂ :=
    Function.update (Function.update (Function.update
      (Function.update 0 i a) j b) k (-a)) l (-b) with hw_def
  have hwi : w i = a := by
    simp [hw_def, Function.update, hij, Ne.symm hki, Ne.symm hli]
  have hwj : w j = b := by
    simp [hw_def, Function.update, Ne.symm hkj, Ne.symm hlj]
  have hwk : w k = -a := by
    simp [hw_def, Function.update, hkl]
  have hwl : w l = -b := by
    simp [hw_def]
  have hwsum : ∑ x, w x = 0 := by
    have huniv : (Finset.univ : Finset (Fin 4)) = {i, j, k, l} := by
      ext x
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
        true_iff]
      exact hcover x
    rw [huniv]
    rw [Finset.sum_insert (by simp [hij, Ne.symm hki, Ne.symm hli]),
      Finset.sum_insert (by simp [Ne.symm hkj, Ne.symm hlj]),
      Finset.sum_insert (by simp [hkl]),
      Finset.sum_singleton, hwi, hwj, hwk, hwl]
    ring
  refine ⟨functional w, ?_, ?_, ?_⟩
  · rw [functional_vecs w hwsum i, hwi]
  · rw [functional_vecs w hwsum j, hwj]
  · intro z hz
    apply norm_functional_le_of_mem_bodyB w hwsum _ hz
    intro x
    rcases hcover x with rfl | rfl | rfl | rfl
    · rw [hwi]; exact le_max_left _ _
    · rw [hwj]; exact le_max_right _ _
    · rw [hwk, norm_neg]; exact le_max_left _ _
    · rw [hwl, norm_neg]; exact le_max_right _ _

/-- Corollary in the paper's form: `a, b` in the closed unit disk give a
functional mapping `B` into the closed unit disk with the prescribed
values at two distinct branch directions. -/
theorem exists_functional_two_point_disk {i j : Fin 4} (hij : i ≠ j)
    {a b : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    ∃ ℓ : (Fin 3 → ℂ) →ₗ[ℂ] ℂ, ℓ (vecs i) = a ∧ ℓ (vecs j) = b ∧
      ∀ z ∈ bodyB, ‖ℓ z‖ ≤ 1 := by
  obtain ⟨ℓ, hi, hj, hbound⟩ := exists_functional_two_point hij a b
  exact ⟨ℓ, hi, hj, fun z hz =>
    le_trans (hbound z hz) (max_le ha hb)⟩

end CaratheodorySets
