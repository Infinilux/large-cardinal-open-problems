/- 整题形式化 evasive-fields（原文 paper/TotalGraphField.md）模块 1/5：
归一化次首系数、共轭多项式与仿射代换。原文 §1 极点反射论证以归一化次首系数
实现（多项式消去避免选既约分式），结论与原文一致。 -/
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.FieldTheory.IsAlgClosed.Basic

noncomputable section
open Polynomial
namespace Kuba

abbrev P := ℂ[X]

def nextNorm (p : P) : ℂ := p.nextCoeff / p.leadingCoeff

theorem nextNorm_C_mul {p : P} {c : ℂ} (hc : c ≠ 0) :
    nextNorm (C c * p) = nextNorm p := by
  by_cases hp : p = 0
  · simp [hp, nextNorm]
  rw [nextNorm, nextNorm, nextCoeff_C_mul, leadingCoeff_mul, leadingCoeff_C]
  exact mul_div_mul_left _ _ hc

theorem nextNorm_mul {p q : P} (hp : p ≠ 0) (hq : q ≠ 0) :
    nextNorm (p * q) = nextNorm p + nextNorm q := by
  have hp' : (C p.leadingCoeff⁻¹ * p).Monic := by
    simp [Monic, leadingCoeff_mul, leadingCoeff_ne_zero.mpr hp]
  have hq' : (C q.leadingCoeff⁻¹ * q).Monic := by
    simp [Monic, leadingCoeff_mul, leadingCoeff_ne_zero.mpr hq]
  have h := hp'.nextCoeff_mul hq'
  simp only [nextCoeff_C_mul] at h
  rw [show (C p.leadingCoeff⁻¹ * p) * (C q.leadingCoeff⁻¹ * q) =
      C (p.leadingCoeff⁻¹ * q.leadingCoeff⁻¹) * (p*q) by simp [mul_mul_mul_comm],
      nextCoeff_C_mul] at h
  simpa [nextNorm, leadingCoeff_mul, div_eq_mul_inv, mul_comm] using h

def starPoly (p : P) : P := p.map (starRingEnd ℂ)

@[simp] theorem starPoly_C (c : ℂ) : starPoly (C c) = C (star c) := by simp [starPoly]
@[simp] theorem starPoly_zero : starPoly 0 = 0 := by simp [starPoly]

theorem starPoly_ne_zero {p : P} (hp : p ≠ 0) : starPoly p ≠ 0 := by
  simpa [starPoly] using hp

theorem nextNorm_starPoly (p : P) : nextNorm (starPoly p) = star (nextNorm p) := by
  simp [starPoly, nextNorm, nextCoeff_map_eq, leadingCoeff_map]

def affine (a : ℂ) (p : P) : P := p.comp (C Complex.I * X + C a)

@[simp] theorem affine_C (a c : ℂ) : affine a (C c) = C c := by simp [affine]
theorem affine_mul (a : ℂ) (p q : P) : affine a (p*q) = affine a p * affine a q := by
  simp [affine, mul_comp]
theorem affine_degree (a : ℂ) (p : P) : (affine a p).natDegree = p.natDegree := by
  simp [affine, natDegree_comp, natDegree_linear Complex.I_ne_zero]
theorem affine_ne_zero (a : ℂ) {p : P} (hp : p ≠ 0) : affine a p ≠ 0 := by
  simp [affine, comp_eq_zero_iff, hp]
theorem affine_leading (a : ℂ) (p : P) :
    (affine a p).leadingCoeff = p.leadingCoeff * Complex.I ^ p.natDegree := by
  simp [affine, leadingCoeff_comp (show (C Complex.I * X + C a : P).natDegree ≠ 0 by
     simp [natDegree_linear Complex.I_ne_zero]), leadingCoeff_linear Complex.I_ne_zero]

theorem nextNorm_affine (a : ℂ) {p : P} (hp : p ≠ 0) :
    nextNorm (affine a p) = (nextNorm p + (p.natDegree : ℂ) * a) / Complex.I := by
  have hs : p.Splits := IsAlgClosed.splits p
  -- Prove by split polynomial induction instead of manipulating roots of transformed polynomial.
  induction hs using Submonoid.closure_induction with
  | mem p hm =>
    obtain (⟨r,rfl⟩ | ⟨r,rfl⟩) := hm
    · simp [nextNorm, affine]
    · have hshape : affine a (X + C r) = C Complex.I * X + C (a+r) := by
        simp only [affine, add_comp, X_comp, C_comp, C_add, add_assoc]
      rw [hshape]
      rw [nextNorm, nextCoeff_C_mul_X_add_C Complex.I_ne_zero, leadingCoeff_linear Complex.I_ne_zero, nextNorm, nextCoeff_X_add_C, leadingCoeff_X_add_C, natDegree_X_add_C]
      simp; ring
  | one => rw [← C_1]; simp only [affine_C, nextNorm, nextCoeff_C_eq_zero, leadingCoeff_C, natDegree_C, Nat.cast_zero, zero_mul, add_zero, zero_div]
  | mul p q _ _ ihp ihq =>
    have hp' : p ≠ 0 := left_ne_zero_of_mul hp
    have hq' : q ≠ 0 := right_ne_zero_of_mul hp
    rw [affine_mul, nextNorm_mul (affine_ne_zero a hp') (affine_ne_zero a hq'),
      ihp hp', ihq hq', nextNorm_mul hp' hq', natDegree_mul hp' hq', Nat.cast_add]
    ring
end Kuba
