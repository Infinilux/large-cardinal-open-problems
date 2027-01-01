import McVar
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# 定理 1 充分性：v_G 可测 ⇒ C_G 可测

L_f(P) = ∫E_P(f|G)²dP 经 Riemann 和由 v_G(fP,tP) 表示；
极化得矩形求值可测，Dynkin 扩张到全部 Borel 集。
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace Mc

variable {X : Type*} (G : MeasurableSpace X) [mX : MeasurableSpace X]

/-- 单调函数的 Riemann 和收敛到积分。 -/
theorem tendsto_riemann_antitone {φ : ℝ → ℝ} (hφ : Antitone φ) :
    Tendsto (fun n : ℕ => (1 / (n + 1 : ℝ)) *
        ∑ k ∈ Finset.range (n + 1), φ (k / (n + 1 : ℝ)))
      atTop (𝓝 (∫ t in Icc 0 1, φ t)) := by
  -- 每个 n 的上和与积分差 ≤ (φ 0 - φ 1)/(n+1)
  have key : ∀ n : ℕ, |(1 / (n + 1 : ℝ)) *
        ∑ k ∈ Finset.range (n + 1), φ (k / (n + 1 : ℝ)) - ∫ t in Icc 0 1, φ t|
      ≤ (φ 0 - φ 1) / (n + 1 : ℝ) := by
    intro n
    set N : ℝ := n + 1 with hN
    have hNpos : 0 < N := by positivity
    have hint : ∀ a b : ℝ, IntegrableOn φ (Ico a b) volume := fun a b => by
      exact (integrableOn_Ico_iff_integrableOn_Ioo (f := φ) (a := a) (b := b) (by simp)).2
        ((integrableOn_Ioc_iff_integrableOn_Ioo (f := φ) (a := a) (b := b) (by simp)).1
          (hφ.intervalIntegrable (μ := volume)).1)
    have hpart : (∫ t in Icc 0 1, φ t)
        = ∑ k ∈ Finset.range (n + 1), ∫ t in Ico (k / N) ((k + 1) / N), φ t := by
      rw [integral_Icc_eq_integral_Ico]
      have hunion : Ico (0 : ℝ) 1 = ⋃ k ∈ Finset.range (n + 1), Ico (k / N) ((k + 1) / N) := by
        ext x
        simp only [mem_Ico, mem_iUnion, Finset.mem_range, exists_prop]
        constructor
        · rintro ⟨hx0, hx1⟩
          refine ⟨⌊N * x⌋₊, ?_, ?_, ?_⟩
          · rw [Nat.floor_lt (by positivity : 0 ≤ N * x)]
            have : N * x < n + 1 := by
              have h1 : N * x < N * 1 := by gcongr
              simp [hN, div_self (show ((n:ℝ)+1) ≠ 0 by positivity)] at h1 ⊢; linarith
            exact_mod_cast this
          · rw [div_le_iff₀ hNpos]
            have := Nat.floor_le (show 0 ≤ N * x by positivity)
            push_cast at this ⊢; linarith [this]
          · rw [lt_div_iff₀ hNpos]
            have := Nat.lt_floor_add_one (N * x)
            push_cast at this ⊢; linarith [this]
        · rintro ⟨k, hk, hk1, hk2⟩
          have hkN : (k : ℝ) / N ≥ 0 := by positivity
          constructor
          · have : (0 : ℝ) ≤ k / N := by positivity
            linarith
          · have : ((k : ℝ) + 1) / N ≤ 1 := by
              rw [div_le_one hNpos]
              have : k ≤ n := Nat.lt_succ_iff.1 hk
              simp [hN, div_self (show ((n:ℝ)+1) ≠ 0 by positivity)]; exact_mod_cast this
            linarith
      rw [hunion, integral_biUnion_finset _ (fun k _ => measurableSet_Ico) ?_
        (fun k _ => hint _ _)]
      · intro i _ j _ hij
        apply Set.disjoint_left.2
        rintro x ⟨hi1, hi2⟩ ⟨hj1, hj2⟩
        rcases lt_or_gt_of_ne hij with h | h
        · have : ((i : ℝ) + 1) / N ≤ j / N := by
            apply div_le_div_of_nonneg_right _ hNpos.le
            have : i + 1 ≤ j := h
            exact_mod_cast this
          linarith
        · have : ((j : ℝ) + 1) / N ≤ i / N := by
            apply div_le_div_of_nonneg_right _ hNpos.le
            have : j + 1 ≤ i := h
            exact_mod_cast this
          linarith
    have hpiece : ∀ k ∈ Finset.range (n + 1),
        φ ((k + 1) / N) / N ≤ ∫ t in Ico (k / N) ((k + 1) / N), φ t
          ∧ ∫ t in Ico (k / N) ((k + 1) / N), φ t ≤ φ (k / N) / N := by
      intro k _
      have hmeas : (volume (Ico (k / N) ((k + 1) / N))).toReal = 1 / N := by
        rw [Real.volume_Ico]
        have : ((k : ℝ) + 1) / N - k / N = 1 / N := by field_simp; ring
        rw [this, ENNReal.toReal_ofReal (by positivity)]
      constructor
      · calc φ ((k + 1) / N) / N = ∫ _t in Ico (k / N) ((k + 1) / N), φ ((k + 1) / N) := by
              rw [setIntegral_const, Measure.real, hmeas, smul_eq_mul]; ring
          _ ≤ ∫ t in Ico (k / N) ((k + 1) / N), φ t :=
              setIntegral_mono_on (integrableOn_const (by simp))
                (hint _ _) measurableSet_Ico
                (fun t ht => hφ (by
                  have : t ≤ (k + 1) / N := ht.2.le
                  exact this))
      · calc ∫ t in Ico (k / N) ((k + 1) / N), φ t
            ≤ ∫ _t in Ico (k / N) ((k + 1) / N), φ (k / N) :=
              setIntegral_mono_on (hint _ _)
                (integrableOn_const (by simp)) measurableSet_Ico
                (fun t ht => hφ ht.1)
          _ = φ (k / N) / N := by
              rw [setIntegral_const, Measure.real, hmeas, smul_eq_mul]; ring
    have hupper : ∫ t in Icc 0 1, φ t
        ≤ (1 / N) * ∑ k ∈ Finset.range (n + 1), φ (k / N) := by
      rw [hpart, Finset.mul_sum]
      exact Finset.sum_le_sum fun k hk => by
        have h2 := (hpiece k hk).2
        have heq : φ (k / N) / N = (1 / N) * φ (k / N) := by ring
        rwa [heq] at h2
    have hlower : (1 / N) * ∑ k ∈ Finset.range (n + 1), φ ((k + 1) / N)
        ≤ ∫ t in Icc 0 1, φ t := by
      rw [hpart, Finset.mul_sum]
      exact Finset.sum_le_sum fun k hk => by
        have h2 := (hpiece k hk).1
        have heq : φ ((k + 1) / N) / N = (1 / N) * φ ((k + 1) / N) := by ring
        rwa [heq] at h2
    have hdiff : (1 / N) * ∑ k ∈ Finset.range (n + 1), φ (k / N)
        - (1 / N) * ∑ k ∈ Finset.range (n + 1), φ ((k + 1) / N)
        = (φ 0 - φ 1) / N := by
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      have htele : ∑ k ∈ Finset.range (n + 1), (φ (k / N) - φ ((k + 1) / N))
          = φ 0 - φ 1 := by
        have htele2 := Finset.sum_range_sub' (fun k => φ (k / N)) (n + 1)
        simp only [Nat.cast_add, Nat.cast_one] at htele2
        rw [htele2]
        simp [hN, div_self (show ((n:ℝ)+1) ≠ 0 by positivity)]
      rw [htele]; ring
    rw [abs_le]
    constructor <;> linarith [hupper, hlower, hdiff, hφ (show (0:ℝ) ≤ 1 by norm_num)]
  rw [tendsto_iff_dist_tendsto_zero]
  have hlim : Tendsto (fun n : ℕ => (φ 0 - φ 1) / (n + 1 : ℝ)) atTop (𝓝 0) := by
    have : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_mono (fun n => by simp) tendsto_natCast_atTop_atTop)
    have := this.const_mul (φ 0 - φ 1)
    simpa [div_eq_mul_inv, add_comm] using this
  refine squeeze_zero (fun n => dist_nonneg) (fun n => ?_) hlim
  rw [Real.dist_eq]
  exact key n



/-- φ_P(t) = ∫(E_P(f|G)-t)₊dP。 -/
noncomputable def mcPhi (G : MeasurableSpace X) (P : @Measure X mX) (f : X → ℝ) (t : ℝ) : ℝ :=
  ∫ x, posPart (P[f | G] x - t) ∂P

theorem integrable_of_bound_one {P : @Measure X mX} [IsProbabilityMeasure P] {f : X → ℝ}
    (hf : Measurable[mX] f) (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) :
    Integrable f P := by
  refine (integrable_const (1 : ℝ)).mono' hf.aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun x => ?_
  simp only [Real.norm_eq_abs]
  rw [abs_of_nonneg (hf0 x)]
  exact hf1 x

/-- φ 由 v_G 表示：φ(t) = (v_G(fP,tP) + ∫f - t)/2。 -/
theorem mcPhi_eq (hG : G ≤ mX) {P : @Measure X mX} [IsProbabilityMeasure P] {f : X → ℝ}
    (hf : Measurable[mX] f) (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    mcPhi G P f t = (mcV G (P.withDensity (ENNReal.ofReal ∘ f)) (ENNReal.ofReal t • P)
      + (∫ x, f x ∂P) - t) / 2 := by
  have hfint : Integrable f P := integrable_of_bound_one hf hf0 hf1
  have hη : IsFiniteMeasure (P.withDensity (ENNReal.ofReal ∘ f)) := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ]
    calc ∫⁻ x in univ, (ENNReal.ofReal ∘ f) x ∂P
        ≤ ∫⁻ _x in univ, 1 ∂P := by
          apply lintegral_mono_ae
          refine (ae_restrict_iff' MeasurableSet.univ).2 (Filter.Eventually.of_forall fun x _ => ?_)
          simp only [Function.comp_apply]
          exact ENNReal.ofReal_le_one.2 (hf1 x)
      _ = 1 := by simp
      _ < ∞ := ENNReal.one_lt_top
  have hν : IsFiniteMeasure (ENNReal.ofReal t • P) := by
    refine ⟨?_⟩
    simp [Measure.smul_apply, smul_eq_mul, ENNReal.ofReal_lt_top]
  have hrep : ∀ H : Set X, MeasurableSet[mX] H →
      ∫ x in H, (f x - t) ∂P
        = ((P.withDensity (ENNReal.ofReal ∘ f)) H).toReal - ((ENNReal.ofReal t • P) H).toReal := by
    intro H hH
    have h1 : ((P.withDensity (ENNReal.ofReal ∘ f)) H).toReal = ∫ x in H, f x ∂P := by
      rw [withDensity_apply _ hH]
      simp only [Function.comp_apply]
      have h := ofReal_integral_eq_lintegral_ofReal (μ := P.restrict H) hfint.integrableOn
        ((ae_restrict_iff' hH).2 (Filter.Eventually.of_forall fun x _ => hf0 x))
      rw [← h, ENNReal.toReal_ofReal]
      exact setIntegral_nonneg hH (fun x _ => hf0 x)
    have h2 : ((ENNReal.ofReal t • P) H).toReal = t * (P H).toReal := by
      simp [Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal ht0]
    rw [h1, h2, integral_sub hfint.integrableOn (integrableOn_const (measure_ne_top P H) (by simp))]
    congr 1
    rw [setIntegral_const, Measure.real, smul_eq_mul, mul_comm]
  have hV := mcV_eq_integral_abs_condExp G hG (P := P)
    (η := P.withDensity (ENNReal.ofReal ∘ f)) (ν := ENNReal.ofReal t • P)
    (h := fun x => f x - t) (hfint.sub (integrable_const t)) hrep
  have hcond : P[fun x => f x - t | G] =ᵐ[P] fun x => P[f | G] x - t := by
    have hsub : (fun x => f x - t) = f - fun _ => t := rfl
    rw [hsub]
    filter_upwards [condExp_sub hfint (integrable_const t) G,
      Filter.Eventually.of_forall (fun x => congrFun (condExp_const (μ := P) hG t) x)]
      with x hx1 hx2
    simp only [Pi.sub_apply] at hx1 ⊢
    rw [hx1, hx2]
  have hgint : Integrable (P[f | G]) P := integrable_condExp
  have hφint : Integrable (fun x => posPart (P[f | G] x - t)) P := by
    refine ((hgint.abs.add (integrable_const (1 : ℝ)))).mono' (by fun_prop) ?_
    refine Filter.Eventually.of_forall fun x => ?_
    simp only [Real.norm_eq_abs, Pi.add_apply]
    have hle : posPart (P[f | G] x - t) ≤ |P[f | G] x| + 1 := by
      rcases le_total 0 (P[f | G] x - t) with hx | hx
      · rw [posPart_of_nonneg hx]
        have : P[f | G] x - t ≤ |P[f | G] x| := by
          have h := le_abs_self (P[f | G] x); linarith
        linarith
      · rw [posPart_of_nonpos hx]
        have := abs_nonneg (P[f | G] x); linarith
    rw [abs_of_nonneg (posPart_nonneg _)]
    exact hle
  have habs : ∫ x, |P[f | G] x - t| ∂P
      = 2 * mcPhi G P f t - ((∫ x, f x ∂P) - t) := by
    have h := integral_abs_eq_two_mul_integral_posPart_sub_integral
      (μ := P) (f := fun x => P[f | G] x - t) (by exact hgint.sub (integrable_const t))
    rw [mcPhi]
    rw [h]
    congr 1
    rw [integral_sub hgint (integrable_const t), integral_condExp hG, integral_const]
    simp
  have hV2 : mcV G (P.withDensity (ENNReal.ofReal ∘ f)) (ENNReal.ofReal t • P)
      = ∫ x, |P[f | G] x - t| ∂P :=
    hV.trans (integral_congr_ae (hcond.mono fun x hx => by dsimp only; rw [hx]))
  linarith [habs, hV2]

/-- mcL = 2∫₀¹φ。 -/
theorem mcL_eq_two_mul_integral_mcPhi (hG : G ≤ mX) {P : @Measure X mX}
    [IsProbabilityMeasure P] {f : X → ℝ}
    (hf : Measurable[mX] f) (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) :
    mcL G P f = 2 * ∫ t in Icc 0 1, mcPhi G P f t := by
  have hfint : Integrable f P := integrable_of_bound_one hf hf0 hf1
  set g := P[f | G] with hg
  have hgint : Integrable g P := integrable_condExp
  have hgmeas : Measurable[G] g := stronglyMeasurable_condExp.measurable
  have hgbdd : ∀ᵐ x ∂P, 0 ≤ g x ∧ g x ≤ 1 := by
    have h0 : ∀ᵐ x ∂P, 0 ≤ g x := condExp_nonneg (Filter.Eventually.of_forall hf0)
    have h1 : ∀ᵐ x ∂P, |g x| ≤ 1 :=
      ae_bdd_abs_condExp_of_ae_bdd_abs (Filter.Eventually.of_forall fun x => by
        rw [abs_of_nonneg (hf0 x)]; exact hf1 x)
    filter_upwards [h0, h1] with x hx0 hx1
    exact ⟨hx0, (abs_le.1 hx1).2⟩
  have hfin : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) 1)) := ⟨by simp⟩
  have hprod : Integrable (fun p : X × ℝ => posPart (g p.1 - p.2))
      (P.prod (volume.restrict (Icc (0 : ℝ) 1))) := by
    have hbound : Integrable (fun p : X × ℝ => |g p.1| + 1)
        (P.prod (volume.restrict (Icc (0 : ℝ) 1))) := by
      refine Integrable.add ?_ (integrable_const 1)
      exact ((memLp_one_iff_integrable.2 hgint.abs).comp_fst _).integrable le_rfl
    refine hbound.mono' ?_ ?_
    · exact ((((hgmeas.mono hG le_rfl).comp measurable_fst).sub measurable_snd).max
        measurable_const).aestronglyMeasurable
    · refine (Measure.ae_prod_iff_ae_ae ?_).2 (Filter.Eventually.of_forall fun x => ?_)
      · -- 可测集
        exact measurableSet_le
          (measurable_norm.comp ((((hgmeas.mono hG le_rfl).comp measurable_fst).sub
            measurable_snd).max measurable_const))
          ((measurable_norm.comp ((hgmeas.mono hG le_rfl).comp measurable_fst)).add_const 1)
      · rw [ae_restrict_iff' measurableSet_Icc]
        refine Filter.Eventually.of_forall fun t ht => ?_
        simp only [Real.norm_eq_abs]
        have hle : posPart (g x - t) ≤ |g x| + 1 := by
          rcases le_total 0 (g x - t) with hx | hx
          · rw [posPart_of_nonneg hx]
            have h := le_abs_self (g x)
            have ht0 : 0 ≤ t := ht.1
            linarith
          · rw [posPart_of_nonpos hx]
            have := abs_nonneg (g x); linarith
        rw [abs_of_nonneg (posPart_nonneg _)]
        exact hle
  have hswap : ∫ t in Icc 0 1, mcPhi G P f t
      = ∫ x, (∫ t in Icc 0 1, posPart (g x - t)) ∂P := by
    rw [integral_integral_swap hprod]
    rfl
  have hinner : ∀ a : ℝ, 0 ≤ a → a ≤ 1 →
      (∫ t in Icc 0 1, posPart (a - t)) = a ^ 2 / 2 := by
    intro a ha0 ha1
    have h1 : (∫ t in Icc 0 1, posPart (a - t)) = ∫ t in (0)..1, posPart (a - t) := by
      rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
        integral_Icc_eq_integral_Ioc]
    rw [h1, ← intervalIntegral.integral_add_adjacent_intervals
      (f := fun t => posPart (a - t)) (a := 0) (b := a) (c := 1)
      (((continuous_const.sub continuous_id).max continuous_const).intervalIntegrable 0 a)
      (((continuous_const.sub continuous_id).max continuous_const).intervalIntegrable a 1)]
    have hleft : ∫ t in (0)..a, posPart (a - t) = a ^ 2 / 2 := by
      rw [intervalIntegral.integral_congr (g := fun t => a - t) (fun t ht => by
        rw [Set.uIcc_of_le ha0] at ht
        rw [posPart_of_nonneg (by linarith [ht.2] : 0 ≤ a - t)]),
        intervalIntegral.integral_sub (intervalIntegrable_const)
          (show IntervalIntegrable (fun t : ℝ => t) volume 0 a from continuous_id.intervalIntegrable 0 a),
        intervalIntegral.integral_const, integral_id]
      simp
      ring
    have hright : ∫ t in a..1, posPart (a - t) = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) (fun t ht => by
        rw [Set.uIcc_of_le ha1] at ht
        rw [posPart_of_nonpos (by linarith [ht.1] : a - t ≤ 0)]),
        intervalIntegral.integral_zero]
    rw [hleft, hright, add_zero]
  have hhalf : (∫ x, (g x) ^ 2 / 2 ∂P) = (∫ x, (g x) ^ 2 ∂P) / 2 := by
    rw [show (∫ x, (g x) ^ 2 ∂P) / 2 = (2 : ℝ)⁻¹ * ∫ x, (g x) ^ 2 ∂P by ring,
      ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => by ring)
  rw [hswap, integral_congr_ae (hgbdd.mono fun x hx => hinner (g x) hx.1 hx.2), hhalf, mcL]
  ring

/-- mcL 是 φ 的 Riemann 和极限。 -/
theorem tendsto_mcL (hG : G ≤ mX) {P : @Measure X mX} [IsProbabilityMeasure P] {f : X → ℝ}
    (hf : Measurable[mX] f) (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) :
    Tendsto (fun n : ℕ => (2 / (n + 1 : ℝ)) *
        ∑ k ∈ Finset.range (n + 1), mcPhi G P f (k / (n + 1 : ℝ)))
      atTop (𝓝 (mcL G P f)) := by
  have hanti : Antitone (mcPhi G P f) := by
    intro s t hst
    apply integral_mono_ae
    · -- posPart 可积
      have hgint : Integrable (P[f | G]) P := integrable_condExp
      refine ((hgint.abs.add (integrable_const (|t| + 1)))).mono' (by fun_prop) ?_
      refine Filter.Eventually.of_forall fun x => ?_
      simp only [Real.norm_eq_abs, Pi.add_apply]
      have hle : posPart (P[f | G] x - t) ≤ |P[f | G] x| + (|t| + 1) := by
        rcases le_total 0 (P[f | G] x - t) with hx | hx
        · rw [posPart_of_nonneg hx]
          have h1 := le_abs_self (P[f | G] x)
          have h2 := neg_abs_le t
          linarith [abs_nonneg t]
        · rw [posPart_of_nonpos hx]
          have := abs_nonneg (P[f | G] x)
          have := abs_nonneg t
          linarith
      rw [abs_of_nonneg (posPart_nonneg _)]
      exact hle
    · have hgint : Integrable (P[f | G]) P := integrable_condExp
      refine ((hgint.abs.add (integrable_const (|s| + 1)))).mono' (by fun_prop) ?_
      refine Filter.Eventually.of_forall fun x => ?_
      simp only [Real.norm_eq_abs, Pi.add_apply]
      have hle : posPart (P[f | G] x - s) ≤ |P[f | G] x| + (|s| + 1) := by
        rcases le_total 0 (P[f | G] x - s) with hx | hx
        · rw [posPart_of_nonneg hx]
          have h1 := le_abs_self (P[f | G] x)
          have h2 := neg_abs_le s
          linarith [abs_nonneg s]
        · rw [posPart_of_nonpos hx]
          have := abs_nonneg (P[f | G] x)
          have := abs_nonneg s
          linarith
      rw [abs_of_nonneg (posPart_nonneg _)]
      exact hle
    · refine Filter.Eventually.of_forall fun x => ?_
      exact sup_le_sup (by linarith : P[f | G] x - t ≤ P[f | G] x - s) le_rfl
  have h := (tendsto_riemann_antitone hanti).const_mul 2
  rw [mcL_eq_two_mul_integral_mcPhi G hG hf hf0 hf1]
  refine h.congr fun n => ?_
  ring


/-- P ↦ fP（质量 ≤ 1）。 -/
noncomputable def mcFMap {f : X → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) :
    ProbabilityMeasure X → McM X :=
  fun P => ⟨P.toMeasure.withDensity (ENNReal.ofReal ∘ f), by
    rw [withDensity_apply _ MeasurableSet.univ]
    calc ∫⁻ x in univ, (ENNReal.ofReal ∘ f) x ∂P.toMeasure
        ≤ ∫⁻ _x in univ, 1 ∂P.toMeasure := by
          apply lintegral_mono_ae
          refine (ae_restrict_iff' MeasurableSet.univ).2 (Filter.Eventually.of_forall fun x _ => ?_)
          simp only [Function.comp_apply]
          exact ENNReal.ofReal_le_one.2 (hf1 x)
      _ = 1 := by simp⟩

/-- P ↦ tP（质量 ≤ 1）。 -/
noncomputable def mcTMap {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ProbabilityMeasure X → McM X :=
  fun P => ⟨ENNReal.ofReal t • P.toMeasure, by
    simp [Measure.smul_apply, smul_eq_mul, ENNReal.ofReal_le_one.2 ht1]⟩

theorem measurable_mcFMap {f : X → ℝ} (hf : Measurable[mX] f)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) :
    Measurable (mcFMap (X := X) hf0 hf1) := by
  refine Measurable.subtype_mk (f := fun P : ProbabilityMeasure X =>
    P.toMeasure.withDensity (ENNReal.ofReal ∘ f)) ?_
  refine Measure.measurable_of_measurable_coe _ fun H hH => ?_
  have heq : (fun P : ProbabilityMeasure X =>
        (P.toMeasure.withDensity (ENNReal.ofReal ∘ f)) H)
      = fun P => ∫⁻ x, H.indicator (fun x => ENNReal.ofReal (f x)) x ∂P.toMeasure := by
    funext P
    rw [withDensity_apply _ hH, lintegral_indicator hH]
    exact lintegral_congr_ae (Filter.Eventually.of_forall fun x => rfl)
  rw [heq]
  exact (Measure.measurable_lintegral
    ((ENNReal.measurable_ofReal.comp hf).indicator hH)).comp measurable_subtype_coe

theorem measurable_mcTMap {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Measurable (mcTMap (X := X) ht0 ht1) := by
  refine Measurable.subtype_mk (f := fun P : ProbabilityMeasure X =>
    ENNReal.ofReal t • P.toMeasure) ?_
  refine Measure.measurable_of_measurable_coe _ fun H hH => ?_
  simp only [Measure.smul_apply, smul_eq_mul]
  exact measurable_const.mul ((Measure.measurable_coe hH).comp measurable_subtype_coe)

/-- ∫f dP 关于 P 可测。 -/
theorem measurable_integral_prob {f : X → ℝ} (hf : Measurable[mX] f)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) :
    Measurable fun P : ProbabilityMeasure X => ∫ x, f x ∂P.toMeasure := by
  have heq : (fun P : ProbabilityMeasure X => ∫ x, f x ∂P.toMeasure)
      = fun P => (∫⁻ x, ENNReal.ofReal (f x) ∂P.toMeasure).toReal := by
    funext P
    have hfint : Integrable f P.toMeasure := integrable_of_bound_one hf hf0 hf1
    have h := ofReal_integral_eq_lintegral_ofReal hfint (Filter.Eventually.of_forall hf0)
    rw [← h, ENNReal.toReal_ofReal (integral_nonneg hf0)]
  rw [heq]
  exact ENNReal.measurable_toReal.comp
    ((Measure.measurable_lintegral (ENNReal.measurable_ofReal.comp hf)).comp
      measurable_subtype_coe)

/-- v_G Borel 可测 ⇒ L_f Borel 可测。 -/
theorem measurable_mcL (hG : G ≤ mX) {f : X → ℝ} (hf : Measurable[mX] f)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1)
    (hV : Measurable fun p : McM X × McM X => mcV G p.1.1 p.2.1) :
    Measurable fun P : ProbabilityMeasure X => mcL G P.toMeasure f := by
  refine measurable_of_tendsto_metrizable (f := fun n P => (2 / (n + 1 : ℝ)) *
      ∑ k ∈ Finset.range (n + 1), mcPhi G P.toMeasure f (k / (n + 1 : ℝ))) ?_ ?_
  · intro n
    refine Measurable.const_mul ?_ _
    refine Finset.measurable_sum _ fun k hk => ?_
    have hk1 : (k : ℝ) / (n + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
      simp; exact_mod_cast Nat.le_succ_of_le this
    have hk0 : 0 ≤ (k : ℝ) / (n + 1) := by positivity
    have heq : (fun P : ProbabilityMeasure X => mcPhi G P.toMeasure f (k / (n + 1 : ℝ)))
        = fun P => (mcV G (mcFMap hf0 hf1 P).1 (mcTMap hk0 hk1 P).1
            + (∫ x, f x ∂P.toMeasure) - k / (n + 1 : ℝ)) / 2 := by
      funext P
      exact mcPhi_eq G hG hf hf0 hf1 hk0 hk1
    rw [heq]
    exact ((hV.comp ((measurable_mcFMap hf hf0 hf1).prodMk
      (measurable_mcTMap hk0 hk1))).add (measurable_integral_prob hf hf0 hf1)
      |>.sub_const _).div_const 2
  · exact tendsto_pi_nhds.2 fun P => tendsto_mcL G hG hf hf0 hf1

/-- 普遍可测在逐点相等下不变。 -/
theorem UnivMeas.congr {α : Type*} [MeasurableSpace α] {f g : α → ℝ}
    (hf : UnivMeas f) (h : ∀ a, f a = g a) : UnivMeas g := by
  have : f = g := funext h
  rwa [this] at hf

/-- 普遍可测的有限和。 -/
theorem UnivMeas.finset_sum {α ι : Type*} [MeasurableSpace α] [DecidableEq ι] {s : Finset ι}
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, UnivMeas (f i)) :
    UnivMeas fun a => ∑ i ∈ s, f i a := by
  induction s using Finset.induction with
  | empty => simpa using UnivMeas.const 0
  | insert k s hk ih =>
    have heq : (fun a => ∑ i ∈ insert k s, f i a)
        = fun a => f k a + ∑ i ∈ s, f i a := by
      funext a
      rw [Finset.sum_insert hk]
    rw [heq]
    exact (hf k (Finset.mem_insert_self k s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- v_G 普遍可测 ⇒ L_f 普遍可测。 -/
theorem univMeas_mcL (hG : G ≤ mX) {f : X → ℝ} (hf : Measurable[mX] f)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1)
    (hV : UnivMeas fun p : McM X × McM X => mcV G p.1.1 p.2.1) :
    UnivMeas fun P : ProbabilityMeasure X => mcL G P.toMeasure f := by
  refine UnivMeas.of_tendsto (f := fun n P => (2 / (n + 1 : ℝ)) *
      ∑ k ∈ Finset.range (n + 1), mcPhi G P.toMeasure f (k / (n + 1 : ℝ))) ?_ ?_
  · intro n
    refine UnivMeas.const_mul _ ?_
    refine UnivMeas.finset_sum fun k hk => ?_
    have hk1 : (k : ℝ) / (n + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
      simp; exact_mod_cast Nat.le_succ_of_le this
    have hk0 : 0 ≤ (k : ℝ) / (n + 1) := by positivity
    have heq : (fun P : ProbabilityMeasure X => mcPhi G P.toMeasure f (k / (n + 1 : ℝ)))
        = fun P => (mcV G (mcFMap hf0 hf1 P).1 (mcTMap hk0 hk1 P).1
            + (∫ x, f x ∂P.toMeasure) - k / (n + 1 : ℝ)) / 2 := by
      funext P
      exact mcPhi_eq G hG hf hf0 hf1 hk0 hk1
    rw [heq]
    have h := (((hV.measurable_comp ((measurable_mcFMap hf hf0 hf1).prodMk
      (measurable_mcTMap hk0 hk1))).add
      (UnivMeas.of_measurable (measurable_integral_prob hf hf0 hf1))).sub
      (UnivMeas.const (k / (n + 1 : ℝ)))).const_mul (1 / 2)
    refine h.congr fun P => ?_
    simp only [Function.comp_apply]
    ring
  · intro P
    exact tendsto_mcL G hG hf hf0 hf1


/-- 矩形求值可测（Borel 版）。 -/
theorem measurable_coup_rectangle (hG : G ≤ mX)
    (hV : Measurable fun p : McM X × McM X => mcV G p.1.1 p.2.1)
    {A B : Set X} (hA : MeasurableSet[mX] A) (hB : MeasurableSet[mX] B) :
    Measurable fun P : ProbabilityMeasure X => mcCoup G P.toMeasure A B := by
  have heq : (fun P : ProbabilityMeasure X => mcCoup G P.toMeasure A B)
      = fun P => 2 * mcL G P.toMeasure
            (fun x => (A.indicator (1 : X → ℝ) x + B.indicator (1 : X → ℝ) x) / 2)
          - (mcL G P.toMeasure (A.indicator (1 : X → ℝ))
            + mcL G P.toMeasure (B.indicator (1 : X → ℝ))) / 2 :=
    funext fun P => mcCoup_eq G hG hA hB
  rw [heq]
  have hind : ∀ {s : Set X}, MeasurableSet[mX] s →
      Measurable[mX] (s.indicator (1 : X → ℝ))
        ∧ (∀ x, 0 ≤ s.indicator (1 : X → ℝ) x)
        ∧ ∀ x, s.indicator (1 : X → ℝ) x ≤ 1 := by
    intro s hs
    refine ⟨measurable_one.indicator hs, fun x => ?_, fun x => ?_⟩ <;>
      by_cases hx : x ∈ s <;> simp [indicator_of_mem, indicator_of_notMem, hx]
  have hmid : Measurable fun P : ProbabilityMeasure X => mcL G P.toMeasure
      (fun x => (A.indicator (1 : X → ℝ) x + B.indicator (1 : X → ℝ) x) / 2) := by
    refine measurable_mcL G hG ?_ ?_ ?_ hV
    · exact ((hind hA).1.add (hind hB).1).div_const 2
    · intro x; have := (hind hA).2.1 x; have := (hind hB).2.1 x; linarith
    · intro x; have := (hind hA).2.2 x; have := (hind hB).2.2 x; linarith
  have hLA : Measurable fun P : ProbabilityMeasure X =>
      mcL G P.toMeasure (A.indicator (1 : X → ℝ)) :=
    measurable_mcL G hG (hind hA).1 (hind hA).2.1 (hind hA).2.2 hV
  have hLB : Measurable fun P : ProbabilityMeasure X =>
      mcL G P.toMeasure (B.indicator (1 : X → ℝ)) :=
    measurable_mcL G hG (hind hB).1 (hind hB).2.1 (hind hB).2.2 hV
  exact (hmid.const_mul 2).sub ((hLA.add hLB).div_const 2)

/-- 矩形求值普遍可测。 -/
theorem univMeas_coup_rectangle (hG : G ≤ mX)
    (hV : UnivMeas fun p : McM X × McM X => mcV G p.1.1 p.2.1)
    {A B : Set X} (hA : MeasurableSet[mX] A) (hB : MeasurableSet[mX] B) :
    UnivMeas fun P : ProbabilityMeasure X => mcCoup G P.toMeasure A B := by
  have heq : (fun P : ProbabilityMeasure X => mcCoup G P.toMeasure A B)
      = fun P => 2 * mcL G P.toMeasure
            (fun x => (A.indicator (1 : X → ℝ) x + B.indicator (1 : X → ℝ) x) / 2)
          - (mcL G P.toMeasure (A.indicator (1 : X → ℝ))
            + mcL G P.toMeasure (B.indicator (1 : X → ℝ))) / 2 :=
    funext fun P => mcCoup_eq G hG hA hB
  rw [heq]
  have hind : ∀ {s : Set X}, MeasurableSet[mX] s →
      Measurable[mX] (s.indicator (1 : X → ℝ))
        ∧ (∀ x, 0 ≤ s.indicator (1 : X → ℝ) x)
        ∧ ∀ x, s.indicator (1 : X → ℝ) x ≤ 1 := by
    intro s hs
    refine ⟨measurable_one.indicator hs, fun x => ?_, fun x => ?_⟩ <;>
      by_cases hx : x ∈ s <;> simp [indicator_of_mem, indicator_of_notMem, hx]
  have hmid : UnivMeas fun P : ProbabilityMeasure X => mcL G P.toMeasure
      (fun x => (A.indicator (1 : X → ℝ) x + B.indicator (1 : X → ℝ) x) / 2) := by
    refine univMeas_mcL G hG ?_ ?_ ?_ hV
    · exact ((hind hA).1.add (hind hB).1).div_const 2
    · intro x; have := (hind hA).2.1 x; have := (hind hB).2.1 x; linarith
    · intro x; have := (hind hA).2.2 x; have := (hind hB).2.2 x; linarith
  have hLA : UnivMeas fun P : ProbabilityMeasure X =>
      mcL G P.toMeasure (A.indicator (1 : X → ℝ)) :=
    univMeas_mcL G hG (hind hA).1 (hind hA).2.1 (hind hA).2.2 hV
  have hLB : UnivMeas fun P : ProbabilityMeasure X =>
      mcL G P.toMeasure (B.indicator (1 : X → ℝ)) :=
    univMeas_mcL G hG (hind hB).1 (hind hB).2.1 (hind hB).2.2 hV
  refine ((hmid.const_mul 2).sub ((hLA.add hLB).const_mul (1 / 2))).congr fun P => ?_
  ring

/-- 求值的可和性与并集公式。 -/
theorem summable_eval {C : ProbabilityMeasure X → ProbabilityMeasure (X × X)}
    {s : ℕ → Set (X × X)} (hd : Pairwise (Function.onFun Disjoint s))
    (hs : ∀ i, MeasurableSet (s i)) (P : ProbabilityMeasure X) :
    Summable (fun i => ((C P).toMeasure (s i)).toReal)
      ∧ ((C P).toMeasure (⋃ i, s i)).toReal
        = ∑' i, ((C P).toMeasure (s i)).toReal := by
  have hsum : Summable fun i => ((C P).toMeasure (s i)).toReal := by
    refine summable_of_sum_range_le (c := 1) (fun i => ENNReal.toReal_nonneg) fun n => ?_
    have h1 : ∑ i ∈ Finset.range n, ((C P).toMeasure (s i)).toReal
        = ((C P).toMeasure (⋃ i ∈ Finset.range n, s i)).toReal := by
      rw [measure_biUnion_finset (fun i _ j _ hij => hd hij) (fun i _ => hs i),
        ENNReal.toReal_sum (fun i _ => measure_ne_top _ _)]
    rw [h1]
    calc ((C P).toMeasure (⋃ i ∈ Finset.range n, s i)).toReal
        ≤ ((C P).toMeasure univ).toReal :=
          ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (subset_univ _))
      _ = 1 := by simp
  refine ⟨hsum, ?_⟩
  rw [measure_iUnion hd hs, ENNReal.tsum_toReal_eq (fun i => measure_ne_top _ _)]

/-- Dynkin：矩形求值 Borel 可测 ⇒ 全部求值 Borel 可测。 -/
theorem measurable_eval_of_rectangle (hG : G ≤ mX)
    (hV : Measurable fun p : McM X × McM X => mcV G p.1.1 p.2.1)
    {C : ProbabilityMeasure X → ProbabilityMeasure (X × X)}
    (hC : ∀ (P : ProbabilityMeasure X) (A B : Set X),
      MeasurableSet[mX] A → MeasurableSet[mX] B →
      ((C P).toMeasure (A ×ˢ B)).toReal = mcCoup G P.toMeasure A B)
    {E : Set (X × X)} (hE : MeasurableSet E) :
    Measurable fun P => ((C P).toMeasure E).toReal := by
  induction E, hE using MeasurableSpace.induction_on_inter
    generateFrom_prod.symm isPiSystem_prod with
  | empty => simpa using measurable_const
  | basic E hE =>
    obtain ⟨A, hA, B, hB, rfl⟩ := hE
    have heq : (fun P => ((C P).toMeasure (A ×ˢ B)).toReal)
        = fun P => mcCoup G P.toMeasure A B := funext fun P => hC P A B hA hB
    rw [heq]
    exact measurable_coup_rectangle G hG hV hA hB
  | compl E hE ih =>
    have heq : (fun P => ((C P).toMeasure Eᶜ).toReal)
        = fun P => 1 - ((C P).toMeasure E).toReal := by
      funext P
      have hsum : (C P).toMeasure E + (C P).toMeasure Eᶜ = 1 := by
        rw [← measure_union disjoint_compl_right hE.compl, Set.union_compl_self,
          measure_univ]
      have h2 := congrArg ENNReal.toReal hsum
      rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
        ENNReal.toReal_one] at h2
      linarith
    rw [heq]
    exact measurable_const.sub ih
  | iUnion s hd hs ih =>
    have heq : (fun P => ((C P).toMeasure (⋃ i, s i)).toReal)
        = fun P => ∑' i, ((C P).toMeasure (s i)).toReal :=
      funext fun P => (summable_eval hd hs P).2
    rw [heq]
    refine measurable_of_tendsto_metrizable
      (f := fun n P => ∑ i ∈ Finset.range n, ((C P).toMeasure (s i)).toReal) ?_ ?_
    · intro n
      exact Finset.measurable_sum _ fun i _ => ih i
    · exact tendsto_pi_nhds.2 fun P =>
        (summable_eval hd hs P).1.hasSum.tendsto_sum_nat

/-- Dynkin：矩形求值普遍可测 ⇒ 全部求值普遍可测。 -/
theorem univMeas_eval_of_rectangle (hG : G ≤ mX)
    (hV : UnivMeas fun p : McM X × McM X => mcV G p.1.1 p.2.1)
    {C : ProbabilityMeasure X → ProbabilityMeasure (X × X)}
    (hC : ∀ (P : ProbabilityMeasure X) (A B : Set X),
      MeasurableSet[mX] A → MeasurableSet[mX] B →
      ((C P).toMeasure (A ×ˢ B)).toReal = mcCoup G P.toMeasure A B)
    {E : Set (X × X)} (hE : MeasurableSet E) :
    UnivMeas fun P => ((C P).toMeasure E).toReal := by
  induction E, hE using MeasurableSpace.induction_on_inter
    generateFrom_prod.symm isPiSystem_prod with
  | empty => simpa using UnivMeas.const 0
  | basic E hE =>
    obtain ⟨A, hA, B, hB, rfl⟩ := hE
    have heq : (fun P => ((C P).toMeasure (A ×ˢ B)).toReal)
        = fun P => mcCoup G P.toMeasure A B := funext fun P => hC P A B hA hB
    rw [heq]
    exact univMeas_coup_rectangle G hG hV hA hB
  | compl E hE ih =>
    have heq : (fun P => ((C P).toMeasure Eᶜ).toReal)
        = fun P => 1 - ((C P).toMeasure E).toReal := by
      funext P
      have hsum : (C P).toMeasure E + (C P).toMeasure Eᶜ = 1 := by
        rw [← measure_union disjoint_compl_right hE.compl, Set.union_compl_self,
          measure_univ]
      have h2 := congrArg ENNReal.toReal hsum
      rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
        ENNReal.toReal_one] at h2
      linarith
    rw [heq]
    exact (UnivMeas.const 1).sub ih
  | iUnion s hd hs ih =>
    have heq : (fun P => ((C P).toMeasure (⋃ i, s i)).toReal)
        = fun P => ∑' i, ((C P).toMeasure (s i)).toReal :=
      funext fun P => (summable_eval hd hs P).2
    rw [heq]
    refine UnivMeas.of_tendsto
      (f := fun n P => ∑ i ∈ Finset.range n, ((C P).toMeasure (s i)).toReal) ?_ ?_
    · intro n
      exact UnivMeas.finset_sum fun i _ => ih i
    · intro P
      exact (summable_eval hd hs P).1.hasSum.tendsto_sum_nat

/-- 充分性（Borel）：v_G 可测 ⇒ C 可测。 -/
theorem measurable_coup_of_measurable_mcV (hG : G ≤ mX)
    (hV : Measurable fun p : McM X × McM X => mcV G p.1.1 p.2.1)
    {C : ProbabilityMeasure X → ProbabilityMeasure (X × X)}
    (hC : ∀ (P : ProbabilityMeasure X) (A B : Set X),
      MeasurableSet[mX] A → MeasurableSet[mX] B →
      ((C P).toMeasure (A ×ˢ B)).toReal = mcCoup G P.toMeasure A B) :
    Measurable C := by
  refine Measurable.subtype_mk (f := fun P => (C P).toMeasure) ?_
  refine Measure.measurable_of_measurable_coe _ fun E hE => ?_
  have heq : (fun P => (C P).toMeasure E)
      = fun P => ENNReal.ofReal (((C P).toMeasure E).toReal) := by
    funext P
    rw [ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [heq]
  exact ENNReal.measurable_ofReal.comp (measurable_eval_of_rectangle G hG hV hC hE)

/-- 原像普遍可测集构成的 σ-代数。 -/
def mcUnivSpace {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (C : α → β) :
    MeasurableSpace β where
  MeasurableSet' s := UnivSet (C ⁻¹' s)
  measurableSet_empty := by
    show UnivSet (C ⁻¹' ∅)
    rw [Set.preimage_empty]
    exact UnivSet.measurableSet MeasurableSet.empty
  measurableSet_compl s hs := by
    show UnivSet (C ⁻¹' sᶜ)
    rw [Set.preimage_compl]
    exact hs.compl
  measurableSet_iUnion s hs := by
    show UnivSet (C ⁻¹' (⋃ i, s i))
    rw [Set.preimage_iUnion]
    exact UnivSet.iUnion hs

/-- 充分性（普遍可测）：v_G 普遍可测 ⇒ C 普遍可测。 -/
theorem univMeas_coup_of_univMeas_mcV (hG : G ≤ mX)
    (hV : UnivMeas fun p : McM X × McM X => mcV G p.1.1 p.2.1)
    {C : ProbabilityMeasure X → ProbabilityMeasure (X × X)}
    (hC : ∀ (P : ProbabilityMeasure X) (A B : Set X),
      MeasurableSet[mX] A → MeasurableSet[mX] B →
      ((C P).toMeasure (A ×ˢ B)).toReal = mcCoup G P.toMeasure A B) :
    UnivMeas C := by
  rw [univMeas_iff]
  intro s hs
  have hle : ProbabilityMeasure.instMeasurableSpace ≤ mcUnivSpace C := by
    unfold ProbabilityMeasure.instMeasurableSpace
    show MeasurableSpace.comap (fun P : ProbabilityMeasure (X × X) => P.toMeasure)
        (⨆ (E : Set (X × X)) (_ : MeasurableSet E),
          MeasurableSpace.comap (fun μ : Measure (X × X) => μ E) (borel ℝ≥0∞)) ≤ mcUnivSpace C
    rw [MeasurableSpace.comap_iSup]
    refine iSup_le fun E => ?_
    rw [MeasurableSpace.comap_iSup]
    refine iSup_le fun hE => ?_
    intro u hu
    obtain ⟨v, hv, rfl⟩ := hu
    obtain ⟨w, hw, rfl⟩ := hv
    show UnivSet (C ⁻¹' ((fun P : ProbabilityMeasure (X × X) => P.toMeasure) ⁻¹'
      ((fun μ : Measure (X × X) => μ E) ⁻¹' w)))
    have heval : UnivMeas fun P : ProbabilityMeasure X => (C P).toMeasure E := by
      have heq : (fun P : ProbabilityMeasure X => (C P).toMeasure E)
          = fun P => ENNReal.ofReal (((C P).toMeasure E).toReal) := by
        funext P
        rw [ENNReal.ofReal_toReal (measure_ne_top _ _)]
      rw [heq]
      exact (univMeas_eval_of_rectangle G hG hV hC hE).comp_measurable
        ENNReal.measurable_ofReal
    rw [univMeas_iff] at heval
    have h2 := heval w hw
    convert h2 using 1
    ext P
    simp [Set.mem_preimage]
  exact hle s hs
end Mc
