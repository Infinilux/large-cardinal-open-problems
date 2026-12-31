/- 整题形式化 evasive-fields 模块 2/5：原文 §1 扩张引理的避让多项式。
cross 对应纯虚值避让，crossR 对应实值避让（crossR=0 时商为 K 中常数），
两者共用次首系数虚部与次数相等论证。 -/
import MathlibEnv.KubaPolynomial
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

/-- 实值版交叉多项式：在 `b` 处取值为零对应商 `p(a+ib)/q(a+ib)` 为实数。 -/
def crossR (a : ℝ) (p q : P) : P :=
  affine (a : ℂ) p * starPoly (affine (a : ℂ) q) -
    starPoly (affine (a : ℂ) p) * affine (a : ℂ) q

/-- 次首系数虚部相等且 `a ∉ Re K` 时两多项式次数必相等（原文 §1 极点反射论证的
归一化次首系数版本，`cross` 与 `crossR` 共用）。 -/
theorem deg_eq_of_im_nextNorm {K : Subfield ℂ} {a : ℝ} (ha : Outside K a)
    {p q : P} (hp : p ≠ 0) (hq : q ≠ 0)
    (hpm : coeffInside K p) (hqm : coeffInside K q)
    (hr : (nextNorm (affine (a : ℂ) p)).im = (nextNorm (affine (a : ℂ) q)).im) :
    p.natDegree = q.natDegree := by
  by_contra hdeg
  rw [nextNorm_affine _ hp, nextNorm_affine _ hq] at hr
  simp [Complex.div_I, Complex.mul_im, Complex.mul_re] at hr
  let k : ℂ := (nextNorm q - nextNorm p) / ((p.natDegree : ℂ) - (q.natDegree : ℂ))
  have hden : ((p.natDegree : ℝ) - (q.natDegree : ℝ)) ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast hdeg)
  have hk : k ∈ K := K.div_mem (K.sub_mem (next_mem hqm) (next_mem hpm))
    (K.sub_mem (natCast_mem K _) (natCast_mem K _))
  apply ha k hk
  dsimp [k]
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_sub,
    Complex.div_ofReal_re, Complex.sub_re]
  exact (div_eq_iff hden).2 (by linarith)

/-- `u·conj(v) = conj(u)·v`（多项式版）给出次首系数虚部相等。 -/
theorem im_nextNorm_of_cross_eq {a : ℝ} {p q : P} (hp : p ≠ 0) (hq : q ≠ 0)
    (heq : affine (a : ℂ) p * starPoly (affine (a : ℂ) q) =
      starPoly (affine (a : ℂ) p) * affine (a : ℂ) q) :
    (nextNorm (affine (a : ℂ) p)).im = (nextNorm (affine (a : ℂ) q)).im := by
  have hu := affine_ne_zero (a : ℂ) hp
  have hv := affine_ne_zero (a : ℂ) hq
  have hn := congrArg nextNorm heq
  rw [nextNorm_mul hu (starPoly_ne_zero hv), nextNorm_mul (starPoly_ne_zero hu) hv,
    nextNorm_starPoly, nextNorm_starPoly] at hn
  have h' := congrArg Complex.im hn
  simp only [Complex.add_im, Complex.star_def, Complex.conj_im] at h'
  linarith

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
  · exact hdeg (deg_eq_of_im_nextNorm ha hp hq hpm hqm hr)

/-- `crossR a p q = 0` 时商 `p/q` 是 `K` 中常数：先由首系数比为实数降次，
再由次数不等情形的矛盾得余项为零（原文 §1 实值部分的对应论证）。 -/
theorem crossR_eq_zero_imp {K : Subfield ℂ} {a : ℝ} (ha : Outside K a)
    {p q : P} (hp : p ≠ 0) (hq : q ≠ 0)
    (hpm : coeffInside K p) (hqm : coeffInside K q)
    (h : crossR a p q = 0) : ∃ r ∈ K, p = C r * q := by
  have heq : affine (a : ℂ) p * starPoly (affine (a : ℂ) q) =
      starPoly (affine (a : ℂ) p) * affine (a : ℂ) q := sub_eq_zero.mp h
  have hdeg := deg_eq_of_im_nextNorm ha hp hq hpm hqm
    (im_nextNorm_of_cross_eq hp hq heq)
  have hqp : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hq
  have hpp : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp
  set r := p.leadingCoeff / q.leadingCoeff with hr_def
  have hrK : r ∈ K := K.div_mem (leading_mem hpm) (leading_mem hqm)
  have hr0 : r ≠ 0 := div_ne_zero hpp hqp
  -- 首系数比较给出 r 为实数
  have hl := congrArg Polynomial.leadingCoeff heq
  rw [leadingCoeff_mul, leadingCoeff_mul, starPoly_lead, starPoly_lead,
    affine_leading, affine_leading, hdeg] at hl
  have hphase : Complex.I ^ q.natDegree ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
  have hrreal : star r = r := by
    have hqstar : (starRingEnd ℂ) q.leadingCoeff ≠ 0 := star_ne_zero.mpr hqp
    have hfac : (Complex.I ^ q.natDegree * (starRingEnd ℂ) (Complex.I ^ q.natDegree)) ≠ 0 :=
      mul_ne_zero hphase (star_ne_zero.mpr hphase)
    simp only [Complex.star_def, map_mul] at hl
    have hkey : p.leadingCoeff * (starRingEnd ℂ) q.leadingCoeff =
        (starRingEnd ℂ) p.leadingCoeff * q.leadingCoeff :=
      mul_right_cancel₀ hfac (by linear_combination hl)
    rw [hr_def, Complex.star_def, map_div₀ (starRingEnd ℂ),
      div_eq_div_iff hqstar hqp]
    linear_combination -hkey
  -- 降次：p' = p - r q
  set p' := p - C r * q with hp'_def
  have hp'm : coeffInside K p' := by
    intro n
    show (p - C r * q).coeff n ∈ K
    rw [coeff_sub, coeff_C_mul]
    exact K.sub_mem (hpm n) (K.mul_mem hrK (hqm n))
  have hcross' : crossR a p' q = 0 := by
    have haff : affine (a : ℂ) p' = affine (a : ℂ) p - C r * affine (a : ℂ) q := by
      show affine (a : ℂ) (p - C r * q) = _
      simp [affine, sub_comp, mul_comp]
    have hstar : starPoly (affine (a : ℂ) p - C r * affine (a : ℂ) q) =
        starPoly (affine (a : ℂ) p) - C r * starPoly (affine (a : ℂ) q) := by
      have hrreal' : (starRingEnd ℂ) r = r := hrreal
      simp [starPoly, hrreal']
    rw [crossR, haff, hstar]
    have := sub_eq_zero.mp h
    linear_combination this
  by_cases hp'0 : p' = 0
  · exact ⟨r, hrK, sub_eq_zero.mp (show p - C r * q = 0 from hp'0)⟩
  · -- p' 次数严格小于 q，与次数相等引理矛盾
    have hlead : (C r * q).leadingCoeff = p.leadingCoeff := by
      rw [leadingCoeff_mul, leadingCoeff_C, hr_def]
      field_simp
    have hdeg' : p'.natDegree < q.natDegree := by
      have h1 : p'.degree < p.degree := by
        show (p - C r * q).degree < p.degree
        exact degree_sub_lt_left (by rw [degree_C_mul hr0, degree_eq_natDegree hq,
          degree_eq_natDegree hp, hdeg]) hp hlead.symm
      have := natDegree_lt_natDegree hp'0 h1
      omega
    have heq' : affine (a : ℂ) p' * starPoly (affine (a : ℂ) q) =
        starPoly (affine (a : ℂ) p') * affine (a : ℂ) q := sub_eq_zero.mp hcross'
    have := deg_eq_of_im_nextNorm ha hp'0 hq hp'm hqm
      (im_nextNorm_of_cross_eq hp'0 hq heq')
    omega
end Kuba
