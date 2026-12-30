/-
Formalization of one sufficiency step from
`adjacent-math/product-numerical-range/paper/UniversalConvexProducts.md`
(Infinilux/xiaoti-kuangzuo).

Scope: only the radial-segment case of the sufficiency direction, after
rotating the segment to a real interval: if `0 ≤ a ≤ b` and `L ⊆ ℂ` is
nonempty and convex (over `ℝ`), then the pointwise product
`[a, b] • L = {t * z | t ∈ [a, b], z ∈ L}` is convex.
The centered-disk case and the necessity classification (support-function
argument) are not formalized.
-/
import Mathlib.Analysis.Convex.Basic
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

namespace ProductNumericalRange

/-- Pointwise product of the real interval `[a, b]` (embedded in `ℂ`)
with a set `L ⊆ ℂ`. -/
def intervalProduct (a b : ℝ) (L : Set ℂ) : Set ℂ :=
  {w | ∃ t ∈ Set.Icc a b, ∃ z ∈ L, w = (t : ℂ) * z}

/-- Radial segment times a nonempty convex set is convex.
Proof follows the paper: for `λ a₁ x + (1 - λ) a₂ y` put
`t = λ a₁ + (1 - λ) a₂`; if `t > 0` the bracket is a convex combination
of `x` and `y`, and if `t = 0` then `a = 0` and the expression is `0`. -/
theorem convex_intervalProduct {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    {L : Set ℂ} (hLne : L.Nonempty) (hL : Convex ℝ L) :
    Convex ℝ (intervalProduct a b L) := by
  intro x hx y hy p q hp hq hpq
  obtain ⟨a₁, ha₁, x', hx', rfl⟩ := hx
  obtain ⟨a₂, ha₂, y', hy', rfl⟩ := hy
  -- t = p * a₁ + q * a₂, the coefficient of the resulting product element
  set t : ℝ := p * a₁ + q * a₂ with ht
  have ha₁' : 0 ≤ a₁ := le_trans ha ha₁.1
  have ha₂' : 0 ≤ a₂ := le_trans ha ha₂.1
  have ht_nonneg : 0 ≤ t :=
    add_nonneg (mul_nonneg hp ha₁') (mul_nonneg hq ha₂')
  have ht_mem : t ∈ Set.Icc a b := by
    constructor
    · calc a = p * a + q * a := by rw [← add_mul, hpq, one_mul]
        _ ≤ p * a₁ + q * a₂ :=
            add_le_add (mul_le_mul_of_nonneg_left ha₁.1 hp)
              (mul_le_mul_of_nonneg_left ha₂.1 hq)
    · calc p * a₁ + q * a₂ ≤ p * b + q * b :=
            add_le_add (mul_le_mul_of_nonneg_left ha₁.2 hp)
              (mul_le_mul_of_nonneg_left ha₂.2 hq)
        _ = b := by rw [← add_mul, hpq, one_mul]
  rcases eq_or_lt_of_le ht_nonneg with ht0 | htpos
  · -- t = 0 forces a = 0, and the combination itself is 0
    have ha0 : a = 0 := le_antisymm (by linarith [ht_mem.1]) ha
    obtain ⟨z, hz⟩ := hLne
    refine ⟨0, ⟨by linarith, le_trans ha hab⟩, z, hz, ?_⟩
    have hsum : p * a₁ + q * a₂ = 0 := by rw [← ht]; exact ht0.symm
    have hpa : p * a₁ = 0 :=
      (add_eq_zero_iff_of_nonneg (mul_nonneg hp ha₁') (mul_nonneg hq ha₂')).mp hsum |>.1
    have hqa : q * a₂ = 0 :=
      (add_eq_zero_iff_of_nonneg (mul_nonneg hp ha₁') (mul_nonneg hq ha₂')).mp hsum |>.2
    simp [← mul_assoc, ← Complex.ofReal_mul, hpa, hqa]
  · -- t > 0: factor out t, the rest is a convex combination in L
    have htC : (t : ℂ) ≠ 0 := by exact_mod_cast htpos.ne'
    refine ⟨t, ht_mem, (p * a₁ / t) • x' + (q * a₂ / t) • y',
      hL hx' hy' (div_nonneg (mul_nonneg hp ha₁') ht_nonneg)
        (div_nonneg (mul_nonneg hq ha₂') ht_nonneg)
        (by rw [← add_div, ← ht, div_self htpos.ne']), ?_⟩
    simp only [Complex.real_smul]
    push_cast
    field_simp [htC]

end ProductNumericalRange
