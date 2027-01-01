import Mathlib.Probability.Distributions.Cauchy
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Cauchy 分布的特征函数与尾概率，供 alternating-tverberg 整题使用。
特征函数路线：先算 `exp (-2πγ|s|)` 的 Fourier 变换（初等半线指数积分），
再用 Fourier 反演公式读出 Cauchy 密度积分。 -/

open MeasureTheory ProbabilityTheory Set
open scoped Real NNReal ENNReal FourierTransform RealInnerProductSpace

namespace AlternatingTverberg

/-- 标准 Cauchy 分布（位置 0、尺度 1）。 -/
noncomputable def cauchyStd : MeasureTheory.Measure ℝ :=
  ProbabilityTheory.cauchyMeasure 0 1

instance : IsProbabilityMeasure cauchyStd :=
  inferInstanceAs (IsProbabilityMeasure (ProbabilityTheory.cauchyMeasure 0 1))

/-- 密度显式公式。 -/
private lemma cauchy_pdfReal (γ : ℝ≥0) (x : ℝ) :
    cauchyPDFReal 0 γ x = π⁻¹ * (γ : ℝ) * (x ^ 2 + (γ : ℝ) ^ 2)⁻¹ := by
  simp [cauchyPDFReal_def]

/-- γ > 0 时集合测度的实数值等于密度在该集合上的积分。 -/
private lemma cauchy_measure_toReal {γ : ℝ≥0} (hγ : γ ≠ 0) {s : Set ℝ}
    (hs : MeasurableSet s) :
    ((ProbabilityTheory.cauchyMeasure 0 γ) s).toReal
      = ∫ x in s, cauchyPDFReal 0 γ x := by
  rw [cauchyMeasure_of_scale_ne_zero 0 hγ, withDensity_apply _ hs]
  have h_i : IntegrableOn (cauchyPDFReal 0 γ) s :=
    (integrable_cauchyPDFReal 0).integrableOn
  have h_nn : 0 ≤ᵐ[volume.restrict s] cauchyPDFReal 0 γ :=
    Filter.Eventually.of_forall fun x ↦ (cauchyPDF_pos 0 hγ x).le
  have h_eq : (∫⁻ a in s, cauchyPDF 0 γ a)
      = ENNReal.ofReal (∫ x in s, cauchyPDFReal 0 γ x) := by
    simp only [cauchyPDF_def]
    exact (ofReal_integral_eq_lintegral_ofReal h_i h_nn).symm
  rw [h_eq, ENNReal.toReal_ofReal
    (setIntegral_nonneg hs fun x _ ↦ (cauchyPDF_pos 0 hγ x).le)]

/-- `exp (-a|s|)`（a > 0）可积：两条半线分别是指数积分。 -/
private lemma cauchy_integrable_exp_neg_abs {a : ℝ} (ha : 0 < a) :
    Integrable (fun s : ℝ ↦ Real.exp (-a * |s|)) := by
  have h_l : IntegrableOn (fun s : ℝ ↦ Real.exp (-a * |s|)) (Iic 0) := by
    apply IntegrableOn.congr_fun (integrableOn_exp_mul_Iic ha 0) _ measurableSet_Iic
    intro s hs
    show Real.exp (a * s) = Real.exp (-a * |s|)
    rw [abs_of_nonpos (mem_Iic.mp hs)]
    ring_nf
  have h_r : IntegrableOn (fun s : ℝ ↦ Real.exp (-a * |s|)) (Ioi 0) := by
    apply IntegrableOn.congr_fun (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0)
      _ measurableSet_Ioi
    intro s hs
    show Real.exp (-a * s) = Real.exp (-a * |s|)
    rw [abs_of_pos (mem_Ioi.mp hs)]
  have h_u := h_l.union h_r
  rwa [Iic_union_Ioi, integrableOn_univ] at h_u

/-- `exp (-2πγ|s|)` 的 Fourier 变换恰是 Cauchy 密度（γ > 0）。 -/
private lemma cauchy_fourier_exp {g : ℝ} (hg : 0 < g) (w : ℝ) :
    𝓕 (fun s : ℝ ↦ ((Real.exp (-(2 * π * g) * |s|) : ℝ) : ℂ)) w
      = ((g / (π * (g ^ 2 + w ^ 2)) : ℝ) : ℂ) := by
  set a : ℝ := 2 * π * g with ha_def
  have ha : 0 < a := by positivity
  -- 被积函数及其可积性（模长即 exp (-a|s|)）
  set F : ℝ → ℂ := fun s ↦ Complex.exp ((-2 * π * (s * w) : ℝ) * Complex.I)
    • ((Real.exp (-a * |s|) : ℝ) : ℂ) with hF_def
  have hF_cont : Continuous F := by
    rw [hF_def]
    fun_prop
  have hF_int : Integrable F := by
    apply Integrable.mono' (cauchy_integrable_exp_neg_abs ha)
      hF_cont.aestronglyMeasurable
    apply Filter.Eventually.of_forall
    intro s
    have h_norm : ‖F s‖ = Real.exp (-a * |s|) := by
      show ‖Complex.exp ((-2 * π * (s * w) : ℝ) * Complex.I)
          • ((Real.exp (-a * |s|) : ℝ) : ℂ)‖ = _
      rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
      rw [Complex.ofReal_exp, Complex.norm_exp, Complex.ofReal_re]
    exact le_of_eq h_norm
  have h_split : 𝓕 (fun s : ℝ ↦ ((Real.exp (-a * |s|) : ℝ) : ℂ)) w
      = (∫ s in Iic 0, F s) + ∫ s in Ioi 0, F s := by
    rw [Real.fourier_eq']
    have h_congr : (∫ v : ℝ, Complex.exp ((-2 * π * ⟪v, w⟫ : ℝ) * Complex.I)
          • ((Real.exp (-a * |v|) : ℝ) : ℂ)) = ∫ v : ℝ, F v := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro s
      show Complex.exp ((-2 * π * ⟪s, w⟫ : ℝ) * Complex.I)
          • ((Real.exp (-a * |s|) : ℝ) : ℂ)
        = Complex.exp ((-2 * π * (s * w) : ℝ) * Complex.I)
          • ((Real.exp (-a * |s|) : ℝ) : ℂ)
      simp only [RCLike.inner_apply, RCLike.conj_to_real]
      congr 2
      push_cast
      ring
    rw [h_congr, ← intervalIntegral.integral_Iic_add_Ioi hF_int.integrableOn
      hF_int.integrableOn]
  -- 右半线：指数为 (-a - 2πw·I)·s
  have h_r : (∫ s in Ioi 0, F s)
      = -1 / (-(a : ℂ) - (2 * π * w : ℝ) * Complex.I) := by
    have h_congr : (∫ s in Ioi 0, F s)
        = ∫ s : ℝ in Ioi 0, Complex.exp ((-(a : ℂ) - (2 * π * w : ℝ) * Complex.I) * (s : ℂ)) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro s hs
      show Complex.exp ((-2 * π * (s * w) : ℝ) * Complex.I)
          • ((Real.exp (-a * |s|) : ℝ) : ℂ)
        = Complex.exp ((-(a : ℂ) - (2 * π * w : ℝ) * Complex.I) * (s : ℂ))
      rw [abs_of_pos (mem_Ioi.mp hs), smul_eq_mul, Complex.ofReal_exp,
        ← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [h_congr, integral_exp_mul_complex_Ioi _ 0]
    · simp
    · simp [ha]
  -- 左半线：指数为 (a - 2πw·I)·s
  have h_l : (∫ s in Iic 0, F s)
      = 1 / ((a : ℂ) - (2 * π * w : ℝ) * Complex.I) := by
    have h_congr : (∫ s in Iic 0, F s)
        = ∫ s : ℝ in Iic 0, Complex.exp (((a : ℂ) - (2 * π * w : ℝ) * Complex.I) * (s : ℂ)) := by
      apply setIntegral_congr_fun measurableSet_Iic
      intro s hs
      show Complex.exp ((-2 * π * (s * w) : ℝ) * Complex.I)
          • ((Real.exp (-a * |s|) : ℝ) : ℂ)
        = Complex.exp (((a : ℂ) - (2 * π * w : ℝ) * Complex.I) * (s : ℂ))
      rw [abs_of_nonpos (mem_Iic.mp hs), smul_eq_mul, Complex.ofReal_exp,
        ← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [h_congr, integral_exp_mul_complex_Iic _ 0]
    · simp
    · simp [ha]
  rw [h_split, h_l, h_r]
  -- 两项合并：1/(a-2πwI) - 1/(-a-2πwI) = 2a/(a²+(2πw)²)，再代 a = 2πg
  have h_ne1 : (a : ℂ) - (2 * π * w : ℝ) * Complex.I ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have h_ne2 : (-(a : ℂ) - (2 * π * w : ℝ) * Complex.I) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have h_real : 2 * a / (a ^ 2 + (2 * π * w) ^ 2) = g / (π * (g ^ 2 + w ^ 2)) := by
    rw [ha_def]
    field_simp
  have h_cplx : (1 : ℂ) / ((a : ℂ) - (2 * π * w : ℝ) * Complex.I)
        + -1 / (-(a : ℂ) - (2 * π * w : ℝ) * Complex.I)
      = ((2 * a / (a ^ 2 + (2 * π * w) ^ 2) : ℝ) : ℂ) := by
    have h_den : (a : ℂ) ^ 2 + (2 * (π : ℂ) * (w : ℂ)) ^ 2 ≠ 0 := by
      exact_mod_cast (by positivity : (0 : ℝ) < a ^ 2 + (2 * π * w) ^ 2).ne'
    rw [show ((2 * a / (a ^ 2 + (2 * π * w) ^ 2) : ℝ) : ℂ)
        = 2 * (a : ℂ) / ((a : ℂ) ^ 2 + (2 * (π : ℂ) * (w : ℂ)) ^ 2) by
      push_cast
      ring]
    rw [div_add_div _ _ h_ne1 h_ne2,
      div_eq_div_iff (mul_ne_zero h_ne1 h_ne2) h_den]
    apply Complex.ext <;> simp [pow_two, ha.ne'] <;> ring
  rw [h_cplx, h_real]

/-- Cauchy 分布（位置 0、尺度 γ）的特征函数是 `exp (-γ|t|)`。 -/
theorem charFun_cauchyMeasure_zero (γ : ℝ≥0) (t : ℝ) :
    MeasureTheory.charFun (ProbabilityTheory.cauchyMeasure 0 γ) t
      = Complex.exp (-(γ : ℝ) * |t|) := by
  by_cases hγ : γ = 0
  · simp [hγ, MeasureTheory.charFun_apply_real]
  set g : ℝ := (γ : ℝ) with hg_def
  have hg : 0 < g := by
    have h : 0 < γ := pos_iff_ne_zero.mpr hγ
    exact_mod_cast h
  -- 反演公式的输入函数及其 Fourier 变换
  set f : ℝ → ℂ := fun s ↦ ((Real.exp (-(2 * π * g) * |s|) : ℝ) : ℂ) with hf_def
  have hf_cont : Continuous f := by
    rw [hf_def]
    fun_prop
  have hf_int : Integrable f :=
    (cauchy_integrable_exp_neg_abs (by positivity)).ofReal
  have hF : 𝓕 f = fun w : ℝ ↦ ((g / (π * (g ^ 2 + w ^ 2)) : ℝ) : ℂ) :=
    funext fun w ↦ cauchy_fourier_exp hg w
  have hF_int : Integrable (𝓕 f) := by
    rw [hF]
    apply Integrable.ofReal
    have h1 : Integrable (fun w : ℝ ↦ (g / π) * (g⁻¹ ^ 2 * (1 + (w / g) ^ 2)⁻¹)) :=
      ((integrable_inv_one_add_sq.comp_div hg.ne').const_mul _).const_mul _
    apply h1.congr
    apply Filter.Eventually.of_forall
    intro w
    show (g / π) * (g⁻¹ ^ 2 * (1 + (w / g) ^ 2)⁻¹) = g / (π * (g ^ 2 + w ^ 2))
    have h_eq : (1 + (w / g) ^ 2) = (g ^ 2 + w ^ 2) / g ^ 2 := by
      rw [eq_div_iff (pow_ne_zero 2 hg.ne'), add_mul, one_mul, div_pow,
        div_mul_cancel₀ _ (pow_ne_zero 2 hg.ne')]
    rw [h_eq, inv_div, inv_pow, ← mul_div_assoc,
      inv_mul_cancel₀ (pow_ne_zero 2 hg.ne'), one_div, div_eq_mul_inv,
      div_eq_mul_inv, mul_inv_rev]
    ring
  have hinv := congrFun (Continuous.fourierInv_fourier_eq hf_cont hf_int hF_int)
    (t / (2 * π))
  -- 反演公式左端即 Cauchy 密度积分
  have hL : 𝓕⁻ (𝓕 f) (t / (2 * π))
      = ∫ s : ℝ, Complex.exp ((t * s : ℝ) * Complex.I)
          * ((g / (π * (g ^ 2 + s ^ 2)) : ℝ) : ℂ) := by
    rw [Real.fourierInv_eq']
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro s
    rw [hF]
    show Complex.exp ((2 * π * ⟪s, t / (2 * π)⟫ : ℝ) * Complex.I)
        • ((g / (π * (g ^ 2 + s ^ 2)) : ℝ) : ℂ)
      = Complex.exp ((t * s : ℝ) * Complex.I)
        * ((g / (π * (g ^ 2 + s ^ 2)) : ℝ) : ℂ)
    simp only [RCLike.inner_apply, RCLike.conj_to_real, smul_eq_mul]
    congr 2
    push_cast
    field_simp [Real.pi_ne_zero]
  have hR : f (t / (2 * π)) = Complex.exp (-(γ : ℝ) * |t|) := by
    show ((Real.exp (-(2 * π * g) * |t / (2 * π)|) : ℝ) : ℂ) = _
    rw [Complex.ofReal_exp]
    congr 1
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
    push_cast
    field_simp [show (π : ℂ) ≠ 0 by exact_mod_cast Real.pi_ne_zero]
    ring
  -- 特征函数按密度展开，与左端一致
  have hC : MeasureTheory.charFun (ProbabilityTheory.cauchyMeasure 0 γ) t
      = ∫ s : ℝ, Complex.exp ((t * s : ℝ) * Complex.I)
          * ((g / (π * (g ^ 2 + s ^ 2)) : ℝ) : ℂ) := by
    rw [MeasureTheory.charFun_apply_real, cauchyMeasure_of_scale_ne_zero 0 hγ,
      integral_withDensity_eq_integral_toReal_smul (measurable_cauchyPDF 0 γ)
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro x
    have h_pdf : (cauchyPDF 0 γ x).toReal = g / (π * (g ^ 2 + x ^ 2)) := by
      rw [cauchyPDF_def, ENNReal.toReal_ofReal (cauchyPDF_pos 0 hγ x).le,
        cauchy_pdfReal]
      have h_den : x ^ 2 + g ^ 2 ≠ 0 := by positivity
      have h_den' : g ^ 2 + x ^ 2 ≠ 0 := by positivity
      field_simp [Real.pi_ne_zero, h_den, h_den']
      ring
    show (cauchyPDF 0 γ x).toReal • Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)
      = Complex.exp ((t * x : ℝ) * Complex.I)
        * ((g / (π * (g ^ 2 + x ^ 2)) : ℝ) : ℂ)
    rw [h_pdf, Complex.real_smul, mul_comm,
      show ((t : ℂ) * (x : ℂ) * Complex.I) = ((t * x : ℝ) : ℂ) * Complex.I by
        push_cast
        ring]
  rw [hC, ← hL, hinv, hR]

/-- 标准 Cauchy 的双侧尾概率显式公式。 -/
theorem cauchyStd_tail_abs (t : ℝ) (ht : 0 ≤ t) :
    (cauchyStd {x | t < |x|}).toReal = 1 - 2 / Real.pi * Real.arctan t := by
  have h_set : {x : ℝ | t < |x|} = Iio (-t) ∪ Ioi t := by
    ext x
    simp only [mem_setOf_eq, mem_union, mem_Iio, mem_Ioi, lt_abs, lt_neg]
    tauto
  have h_pdf : ∀ x : ℝ, cauchyPDFReal 0 1 x = π⁻¹ * (1 + x ^ 2)⁻¹ := by
    intro x
    rw [cauchy_pdfReal]
    norm_num
    rw [add_comm]
  have h_int : Integrable (cauchyPDFReal 0 1) := integrable_cauchyPDFReal 0
  have h_disj : Disjoint (Iio (-t)) (Ioi t) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    simp only [mem_Iio] at hx1
    simp only [mem_Ioi] at hx2
    linarith
  show ((ProbabilityTheory.cauchyMeasure 0 1) {x | t < |x|}).toReal = _
  rw [h_set, cauchy_measure_toReal (by norm_num)
    (measurableSet_Iio.union measurableSet_Ioi),
    setIntegral_union h_disj measurableSet_Ioi h_int.integrableOn
      h_int.integrableOn]
  have h_r : (∫ x in Ioi t, cauchyPDFReal 0 1 x)
      = π⁻¹ * (π / 2 - Real.arctan t) := by
    rw [setIntegral_congr_fun measurableSet_Ioi (fun x _ ↦ h_pdf x),
      integral_const_mul, integral_Ioi_inv_one_add_sq]
  have h_l : (∫ x in Iio (-t), cauchyPDFReal 0 1 x)
      = π⁻¹ * (π / 2 - Real.arctan t) := by
    rw [setIntegral_congr_fun measurableSet_Iio (fun x _ ↦ h_pdf x),
      integral_const_mul,
      setIntegral_congr_set (Iio_ae_eq_Iic' (by simp)),
      integral_Iic_inv_one_add_sq, Real.arctan_neg]
    ring
  rw [h_l, h_r]
  field_simp [Real.pi_ne_zero]
  ring

/-- 一般尺度 γ 的双侧尾概率上界 `2γ/(πL)`。 -/
theorem cauchyMeasure_tail_abs_le (γ : ℝ≥0) {L : ℝ} (hL : 0 < L) :
    ((ProbabilityTheory.cauchyMeasure 0 γ) {x | L ≤ |x|}).toReal
      ≤ 2 * (γ : ℝ) / (Real.pi * L) := by
  by_cases hγ : γ = 0
  · subst hγ
    simp only [NNReal.coe_zero, mul_zero, zero_div]
    rw [cauchyMeasure_zero_scale]
    have h_not : (0 : ℝ) ∉ {x | L ≤ |x|} := by
      simp only [mem_setOf_eq, abs_zero]
      linarith
    rw [Measure.dirac_apply]
    simp [h_not]
  set g : ℝ := (γ : ℝ) with hg_def
  have hg : 0 < g := by
    have h : 0 < γ := pos_iff_ne_zero.mpr hγ
    exact_mod_cast h
  have h_set : {x : ℝ | L ≤ |x|} = Iic (-L) ∪ Ici L := by
    ext x
    simp only [mem_setOf_eq, mem_union, mem_Iic, mem_Ici, le_abs]
    constructor
    · rintro (h | h)
      · exact Or.inr h
      · exact Or.inl (by linarith)
    · rintro (h | h)
      · exact Or.inr (by linarith)
      · exact Or.inl h
  have h_meas : MeasurableSet {x : ℝ | L ≤ |x|} := by
    rw [h_set]
    exact measurableSet_Iic.union measurableSet_Ici
  rw [cauchy_measure_toReal hγ h_meas]
  -- 被积函数逐点 ≤ (π⁻¹g)·x⁻²
  set q : ℝ → ℝ := fun x ↦ (π⁻¹ * g) * (x ^ 2)⁻¹ with hq_def
  have h_le : ∀ x ∈ {x : ℝ | L ≤ |x|}, cauchyPDFReal 0 γ x ≤ q x := by
    intro x hx
    have hx0 : x ≠ 0 := by
      intro h
      subst h
      simp only [mem_setOf_eq, abs_zero] at hx
      linarith
    rw [cauchy_pdfReal, hq_def]
    show π⁻¹ * g * (x ^ 2 + g ^ 2)⁻¹ ≤ (π⁻¹ * g) * (x ^ 2)⁻¹
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply inv_anti₀ (by positivity : (0 : ℝ) < x ^ 2)
    nlinarith [sq_nonneg g]
  -- q 在右半线可积且积分 = π⁻¹g/L
  have h_q_rpow : ∀ x ∈ Ioi L, q x = (π⁻¹ * g) * x ^ (-2 : ℝ) := by
    intro x hx
    rw [hq_def]
    show (π⁻¹ * g) * (x ^ 2)⁻¹ = (π⁻¹ * g) * x ^ (-2 : ℝ)
    congr 1
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg (hL.le.trans (mem_Ioi.mp hx).le), Real.rpow_natCast]
  have h_q_int_r : IntegrableOn q (Ici L) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    apply IntegrableOn.congr_fun
      ((integrableOn_Ioi_rpow_of_lt (a := (-2 : ℝ)) (by norm_num) hL).const_mul (π⁻¹ * g))
      _ measurableSet_Ioi
    intro x hx
    exact (h_q_rpow x hx).symm
  have h_q_int_l : IntegrableOn q (Iic (-L)) := by
    have h_r' : IntegrableOn q (Ici (-(-L))) := by simpa using h_q_int_r
    have h := h_r'.comp_neg_Iic
    apply IntegrableOn.congr_fun h _ measurableSet_Iic
    intro x _
    show q (-x) = q x
    rw [hq_def]
    simp [neg_sq]
  have h_q_int : IntegrableOn q {x : ℝ | L ≤ |x|} := by
    rw [h_set]
    exact h_q_int_l.union h_q_int_r
  have h_q_integral_r : (∫ x in Ici L, q x) = π⁻¹ * g * L⁻¹ := by
    rw [integral_Ici_eq_integral_Ioi,
      setIntegral_congr_fun measurableSet_Ioi h_q_rpow,
      integral_const_mul, integral_Ioi_rpow_of_lt (a := (-2 : ℝ)) (by norm_num) hL]
    rw [show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]
    field_simp
  have h_q_integral_l : (∫ x in Iic (-L), q x) = π⁻¹ * g * L⁻¹ := by
    have h_even : (∫ x in Iic (-L), q x) = ∫ x in Iic (-L), q (-x) := by
      apply setIntegral_congr_fun measurableSet_Iic
      intro x _
      rw [hq_def]
      simp [neg_sq]
    rw [h_even, integral_comp_neg_Iic, neg_neg, ← integral_Ici_eq_integral_Ioi]
    exact h_q_integral_r
  have h_disj : Disjoint (Iic (-L)) (Ici L) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    simp only [mem_Iic] at hx1
    simp only [mem_Ici] at hx2
    linarith
  calc (∫ x in {x : ℝ | L ≤ |x|}, cauchyPDFReal 0 γ x)
      ≤ ∫ x in {x : ℝ | L ≤ |x|}, q x :=
        setIntegral_mono_on (integrable_cauchyPDFReal 0).integrableOn
          h_q_int h_meas h_le
    _ = 2 * (π⁻¹ * g * L⁻¹) := by
        rw [h_set, setIntegral_union h_disj measurableSet_Ici h_q_int_l
          h_q_int_r, h_q_integral_l, h_q_integral_r]
        ring
    _ = 2 * (γ : ℝ) / (Real.pi * L) := by
        rw [hg_def]
        field_simp [Real.pi_ne_zero, hL.ne']

/-- 标准 Cauchy 分布关于取负对称。 -/
theorem map_neg_cauchyStd : cauchyStd.map Neg.neg = cauchyStd := by
  ext s hs
  show (cauchyStd.map Neg.neg) s = cauchyStd s
  rw [Measure.map_apply measurable_neg hs]
  have h_std : cauchyStd = volume.withDensity (cauchyPDF 0 1) :=
    cauchyMeasure_of_scale_ne_zero 0 (by norm_num)
  rw [h_std, withDensity_apply _ (measurable_neg hs),
    withDensity_apply _ hs]
  -- 用指示函数把预像集合积分化为取负复合，再用 Lebesgue 测度取负不变
  have h_even : ∀ x : ℝ, cauchyPDF 0 1 (-x) = cauchyPDF 0 1 x := by
    intro x
    simp [cauchyPDF_def, cauchy_pdfReal]
  calc (∫⁻ x in Neg.neg ⁻¹' s, cauchyPDF 0 1 x)
      = ∫⁻ x, (Neg.neg ⁻¹' s).indicator (cauchyPDF 0 1) x :=
        (lintegral_indicator (measurable_neg hs) _).symm
    _ = ∫⁻ x, s.indicator (cauchyPDF 0 1) (-x) := by
        apply lintegral_congr
        intro x
        by_cases hx : -x ∈ s
        · rw [indicator_of_mem hx, indicator_of_mem]
          · exact (h_even x).symm
          · exact hx
        · rw [indicator_of_notMem hx, indicator_of_notMem]
          exact hx
    _ = ∫⁻ x, s.indicator (cauchyPDF 0 1) x := by
        rw [← lintegral_map
          ((measurable_cauchyPDF 0 1).indicator hs) measurable_neg,
          Measure.map_neg_eq_self]
    _ = ∫⁻ x in s, cauchyPDF 0 1 x := lintegral_indicator hs _

end AlternatingTverberg
