import KubaPolynomial
import Mathlib.Algebra.Polynomial.Cardinal
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.SetTheory.Cardinal.Arithmetic

noncomputable section
open Polynomial Cardinal
namespace Kuba

def Good (K : Subfield ℂ) : Prop := ∀ x ∈ K, Complex.re x = 0 → x = 0

def Outside (K : Subfield ℂ) (a : ℝ) : Prop := ∀ x ∈ K, Complex.re x ≠ a

def coeffInside (K : Subfield ℂ) (p : P) : Prop := ∀ n, p.coeff n ∈ K

theorem leading_mem {K : Subfield ℂ} {p : P} (hp : coeffInside K p) : p.leadingCoeff ∈ K :=
  hp p.natDegree

theorem next_mem {K : Subfield ℂ} {p : P} (hp : coeffInside K p) : nextNorm p ∈ K := by
  apply K.div_mem _ (leading_mem hp)
  by_cases h : p.natDegree = 0
  · simp [nextCoeff,h]
  · simp only [nextCoeff, h, ite_false]
    exact hp _

theorem nextNorm_neg (p : P) : nextNorm (-p) = nextNorm p := by
  rw [show -p = C (-1) * p by simp]
  exact nextNorm_C_mul (by norm_num)

theorem starPoly_lead (p : P) : (starPoly p).leadingCoeff = star p.leadingCoeff := by
  simp [starPoly, leadingCoeff_map]

def cross (a : ℝ) (p q : P) : P :=
  affine (a : ℂ) p * starPoly (affine (a : ℂ) q) +
    starPoly (affine (a : ℂ) p) * affine (a : ℂ) q

theorem cross_ne_zero {K : Subfield ℂ} {a : ℝ} (hK : Good K) (ha : Outside K a)
    {p q : P} (hp : p ≠ 0) (hq : q ≠ 0)
    (hpm : coeffInside K p) (hqm : coeffInside K q) : cross a p q ≠ 0 := by
  intro h
  let u := affine (a : ℂ) p
  let v := affine (a : ℂ) q
  have hu : u ≠ 0 := affine_ne_zero _ hp
  have hv : v ≠ 0 := affine_ne_zero _ hq
  have heq : u * starPoly v = -(starPoly u * v) := eq_neg_of_add_eq_zero_left h
  have hn := congrArg nextNorm heq
  rw [nextNorm_mul hu (starPoly_ne_zero hv), nextNorm_neg,
      nextNorm_mul (starPoly_ne_zero hu) hv, nextNorm_starPoly, nextNorm_starPoly] at hn
  have hr : (nextNorm u).im = (nextNorm v).im := by
    have h' := congrArg Complex.im hn
    simp only [Complex.add_im, Complex.star_def, Complex.conj_im] at h'
    linarith
  by_cases hdeg : p.natDegree = q.natDegree
  · have hl := congrArg Polynomial.leadingCoeff heq
    rw [leadingCoeff_mul, leadingCoeff_neg, leadingCoeff_mul, starPoly_lead, starPoly_lead] at hl
    dsimp [u,v] at hl
    rw [affine_leading, affine_leading, hdeg] at hl
    let r := p.leadingCoeff / q.leadingCoeff
    have hqp : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hq
    have hpp : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp
    have hratio : r ≠ 0 := div_ne_zero hpp hqp
    have hratioK : r ∈ K := K.div_mem (leading_mem hpm) (leading_mem hqm)
    have hphase : Complex.I ^ q.natDegree ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
    have hdiv : r = -(star r) := by
      dsimp [r]
      rw [map_div₀ (starRingEnd ℂ)]
      have hqstar : (starRingEnd ℂ) q.leadingCoeff ≠ 0 := star_ne_zero.mpr hqp
      have hfac : (Complex.I ^ q.natDegree * (starRingEnd ℂ) (Complex.I ^ q.natDegree)) ≠ 0 :=
        mul_ne_zero hphase (star_ne_zero.mpr hphase)
      simp only [map_mul] at hl
      field_simp [hqp, hqstar]
      apply mul_right_cancel₀ hfac
      linear_combination hl
    have hzero : Complex.re r = 0 := by
      have h' := congrArg Complex.re hdiv
      simp only [Complex.neg_re, Complex.star_def, Complex.conj_re] at h'
      linarith
    exact hratio (hK r hratioK hzero)
  · dsimp [u,v] at hr
    rw [nextNorm_affine _ hp, nextNorm_affine _ hq] at hr
    simp [Complex.div_I, Complex.mul_im, Complex.mul_re] at hr
    let k : ℂ := (nextNorm q - nextNorm p) / ((p.natDegree : ℂ) - (q.natDegree : ℂ))
    have hden : ((p.natDegree : ℝ) - (q.natDegree : ℝ)) ≠ 0 := by
      exact sub_ne_zero.mpr (by exact_mod_cast hdeg)
    have hk : k ∈ K := K.div_mem (K.sub_mem (next_mem hqm) (next_mem hpm))
      (K.sub_mem (natCast_mem K _) (natCast_mem K _))
    apply ha k hk
    dsimp [k]
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_sub, Complex.div_ofReal_re]
    rw [Complex.sub_re]
    apply (div_eq_iff hden).2
    linarith
end Kuba
