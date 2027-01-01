import McBasic

/-!
# 变差 v_G 与耦合矩形值

原文定理 1 的解析核心：v_G(η,ν) = ∫|E_P(h|G)|dP（h 为 η-ν 关于 P 的密度），
耦合矩形值 C_G(P)(A×B) = ∫E_P(1_A|G)E_P(1_B|G)dP 及极化恒等式。
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace Mc

variable {X : Type*} (G : MeasurableSpace X) [mX : MeasurableSpace X]

/-- 质量 ≤ 1 的有限测度空间 M（Giry 求值 σ-代数）。 -/
def McM (X : Type*) [MeasurableSpace X] : Type _ :=
  {η : Measure X // η univ ≤ 1}

instance : MeasurableSpace (McM X) := inferInstanceAs (MeasurableSpace {η : Measure X // η univ ≤ 1})

/-- 限制到 G 的全变差（无 1/2 因子）：v_G(η,ν) = 2 sup_{H∈G}(ηH-νH) - (ηX-νX)。 -/
noncomputable def mcV (G : MeasurableSpace X) (η ν : @Measure X mX) : ℝ :=
  2 * (⨆ H : {H : Set X // MeasurableSet[G] H}, ((η H.1).toReal - (ν H.1).toReal))
    - ((η univ).toReal - (ν univ).toReal)

/-- 耦合矩形值 C_G(P)(A×B)。 -/
noncomputable def mcCoup (G : MeasurableSpace X) (P : @Measure X mX) (A B : Set X) : ℝ :=
  ∫ x, P[A.indicator (1 : X → ℝ) | G] x * P[B.indicator (1 : X → ℝ) | G] x ∂P

/-- L_f(P) = ∫E_P(f|G)²dP。 -/
noncomputable def mcL (G : MeasurableSpace X) (P : @Measure X mX) (f : X → ℝ) : ℝ :=
  ∫ x, (P[f | G] x) ^ 2 ∂P

theorem integrable_indicator_one {P : Measure X} [IsFiniteMeasure P] {A : Set X}
    (hA : MeasurableSet[mX] A) : Integrable (A.indicator (1 : X → ℝ)) P := by
  exact (integrable_const (1 : ℝ)).indicator hA

/-- 核心恒等式：若 h 是 η-ν 关于概率测度 P 的密度，则
v_G(η,ν) = ∫|E_P(h|G)|dP。 -/
theorem mcV_eq_integral_abs_condExp (hG : G ≤ mX)
    {P η ν : Measure X} [IsProbabilityMeasure P] [IsFiniteMeasure η] [IsFiniteMeasure ν]
    {h : X → ℝ} (hh : Integrable h P)
    (hrep : ∀ H : Set X, MeasurableSet[mX] H →
      ∫ x in H, h x ∂P = (η H).toReal - (ν H).toReal) :
    mcV G η ν = ∫ x, |P[h | G] x| ∂P := by
  set g := P[h | G] with hg
  have hgint : Integrable g P := integrable_condExp
  have hgmeas : Measurable[G] g := stronglyMeasurable_condExp.measurable
  -- sup_{H∈G} (ηH-νH) = ∫ g₊
  have hgpos : Integrable (fun x => posPart (g x)) P :=
    hgint.abs.mono' (by fun_prop) (Filter.Eventually.of_forall fun x => by
      have hle : posPart (g x) ≤ |g x| := by
        rcases le_total 0 (g x) with hx | hx
        · rw [posPart_of_nonneg hx, abs_of_nonneg hx]
        · rw [posPart_of_nonpos hx]; exact abs_nonneg _
      simp only [Real.norm_eq_abs, Pi.abs_apply, abs_of_nonneg (posPart_nonneg (g x)), abs_abs]
      exact hle)
  have hsup : (⨆ H : {H : Set X // MeasurableSet[G] H}, ((η H.1).toReal - (ν H.1).toReal))
      = ∫ x, posPart (g x) ∂P := by
    apply le_antisymm
    · apply ciSup_le
      rintro ⟨H, hH⟩
      have hH' : MeasurableSet[mX] H := hG H hH
      rw [← hrep H hH', ← setIntegral_condExp hG hh hH]
      calc ∫ x in H, g x ∂P ≤ ∫ x in H, posPart (g x) ∂P :=
            setIntegral_mono_on hgint.integrableOn hgpos.integrableOn hH'
              (fun x _ => le_posPart (g x))
        _ ≤ ∫ x, posPart (g x) ∂P :=
            setIntegral_le_integral hgpos
              (Filter.Eventually.of_forall fun x => posPart_nonneg (g x))
    · have hH0 : MeasurableSet[G] {x | 0 < g x} := hgmeas (measurableSet_Ioi (a := (0:ℝ)))
      have hbdd : BddAbove (Set.range fun H : {H : Set X // MeasurableSet[G] H} =>
          ((η H.1).toReal - (ν H.1).toReal)) := by
        refine ⟨(η univ).toReal, ?_⟩
        rintro _ ⟨⟨H, _⟩, rfl⟩
        have h1 : (η H).toReal ≤ (η univ).toReal :=
          ENNReal.toReal_mono (measure_ne_top η univ) (measure_mono (subset_univ H))
        have h2 : 0 ≤ (ν H).toReal := ENNReal.toReal_nonneg
        linarith
      refine (le_ciSup hbdd ⟨{x | 0 < g x}, hH0⟩).trans_eq' ?_
      rw [← hrep _ (hG _ hH0), ← setIntegral_condExp hG hh hH0]
      symm
      rw [← integral_indicator (hG _ hH0)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      by_cases hx : 0 < g x
      · dsimp only
        rw [indicator_of_mem hx, posPart_of_nonneg hx.le, hg]
      · simp [indicator, hx, posPart_of_nonpos (le_of_not_gt hx)]
  have htot : ∫ x, g x ∂P = (η univ).toReal - (ν univ).toReal := by
    rw [← setIntegral_univ, setIntegral_condExp hG hh MeasurableSet.univ, hrep univ MeasurableSet.univ]
  have habs : ∫ x, |g x| ∂P = 2 * ∫ x, posPart (g x) ∂P - ∫ x, g x ∂P :=
    integral_abs_eq_two_mul_integral_posPart_sub_integral hgint
  rw [mcV, hsup, ← htot]
  exact habs.symm

/-- 有界函数的平方可积（概率测度）。 -/
theorem integrable_sq_of_ae_bound {P : @Measure X mX} [IsProbabilityMeasure P] {f : X → ℝ}
    (hf : AEStronglyMeasurable f P) (hb : ∀ᵐ x ∂P, |f x| ≤ 1) :
    Integrable (fun x => (f x) ^ 2) P := by
  refine (integrable_const (1 : ℝ)).mono' (hf.pow 2) ?_
  filter_upwards [hb] with x hx
  simp only [Real.norm_eq_abs]
  rw [abs_pow]
  exact pow_le_one₀ (abs_nonneg _) hx

/-- 指标函数条件期望的平方可积。 -/
theorem integrable_condExp_indicator_sq (hG : G ≤ mX) {P : @Measure X mX}
    [IsProbabilityMeasure P] {A : Set X} (hA : MeasurableSet[mX] A) :
    Integrable (fun x => (P[A.indicator (1 : X → ℝ) | G] x) ^ 2) P := by
  refine integrable_sq_of_ae_bound
    (stronglyMeasurable_condExp.mono hG).aestronglyMeasurable ?_
  refine ae_bdd_abs_condExp_of_ae_bdd_abs (Filter.Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ A <;> simp [indicator_of_mem, indicator_of_notMem, hx]

/-- 极化恒等式：耦合矩形值由 L_f 表示。 -/
theorem mcCoup_eq (hG : G ≤ mX) {P : @Measure X mX} [IsProbabilityMeasure P]
    {A B : Set X} (hA : MeasurableSet[mX] A) (hB : MeasurableSet[mX] B) :
    mcCoup G P A B = 2 * mcL G P (fun x => (A.indicator (1 : X → ℝ) x + B.indicator (1 : X → ℝ) x) / 2)
      - (mcL G P (A.indicator (1 : X → ℝ)) + mcL G P (B.indicator (1 : X → ℝ))) / 2 := by
  have hAi := integrable_indicator_one (P := P) hA
  have hBi := integrable_indicator_one (P := P) hB
  have hcond : P[fun x => (A.indicator (1 : X → ℝ) x + B.indicator (1 : X → ℝ) x) / 2 | G]
      =ᵐ[P] fun x => (P[A.indicator (1 : X → ℝ) | G] x + P[B.indicator (1 : X → ℝ) | G] x) / 2 := by
    have h1 : (fun x => (A.indicator (1 : X → ℝ) x + B.indicator (1 : X → ℝ) x) / 2)
        = (2 : ℝ)⁻¹ • (fun x => A.indicator (1 : X → ℝ) x + B.indicator (1 : X → ℝ) x) := by
      funext x
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    have h2 : (fun x => A.indicator (1 : X → ℝ) x + B.indicator (1 : X → ℝ) x)
        = A.indicator (1 : X → ℝ) + B.indicator (1 : X → ℝ) := rfl
    rw [h1, h2]
    filter_upwards [condExp_smul (2 : ℝ)⁻¹
        (A.indicator (1 : X → ℝ) + B.indicator (1 : X → ℝ)) G,
      condExp_add hAi hBi G] with x hx1 hx2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx1 hx2
    rw [hx1, hx2]; ring
  have hL : mcL G P (fun x => (A.indicator (1 : X → ℝ) x + B.indicator (1 : X → ℝ) x) / 2)
      = ∫ x, ((P[A.indicator (1 : X → ℝ) | G] x + P[B.indicator (1 : X → ℝ) | G] x) / 2) ^ 2 ∂P :=
    integral_congr_ae (hcond.mono fun x hx => by dsimp only; rw [hx])
  have hsqA := integrable_condExp_indicator_sq G hG (P := P) hA
  have hsqB := integrable_condExp_indicator_sq G hG (P := P) hB
  have hsqAB : Integrable
      (fun x => ((P[A.indicator (1 : X → ℝ) | G] x + P[B.indicator (1 : X → ℝ) | G] x) / 2) ^ 2) P := by
    refine @integrable_sq_of_ae_bound X mX P _
      (fun x => (P[A.indicator (1 : X → ℝ) | G] x + P[B.indicator (1 : X → ℝ) | G] x) / 2)
      (show AEStronglyMeasurable
          (fun x => (P[A.indicator (1 : X → ℝ) | G] x + P[B.indicator (1 : X → ℝ) | G] x) / 2) P from
        ((((show Measurable[G] (P[A.indicator (1 : X → ℝ) | G]) from
              stronglyMeasurable_condExp.measurable).add
            (show Measurable[G] (P[B.indicator (1 : X → ℝ) | G]) from
              stronglyMeasurable_condExp.measurable)).div_const 2).stronglyMeasurable.mono
          hG).aestronglyMeasurable) ?_
    have hbA : ∀ᵐ x ∂P, |P[A.indicator (1 : X → ℝ) | G] x| ≤ 1 :=
      ae_bdd_abs_condExp_of_ae_bdd_abs (Filter.Eventually.of_forall fun x => by
        by_cases hx : x ∈ A <;> simp [indicator_of_mem, indicator_of_notMem, hx])
    have hbB : ∀ᵐ x ∂P, |P[B.indicator (1 : X → ℝ) | G] x| ≤ 1 :=
      ae_bdd_abs_condExp_of_ae_bdd_abs (Filter.Eventually.of_forall fun x => by
        by_cases hx : x ∈ B <;> simp [indicator_of_mem, indicator_of_notMem, hx])
    filter_upwards [hbA, hbB] with x ha hb
    rw [abs_le] at ha hb ⊢
    constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
  have hdiv : (mcL G P (A.indicator (1 : X → ℝ)) + mcL G P (B.indicator (1 : X → ℝ))) / 2
      = ∫ x, ((P[A.indicator (1 : X → ℝ) | G] x) ^ 2
          + (P[B.indicator (1 : X → ℝ) | G] x) ^ 2) / 2 ∂P := by
    rw [mcL, mcL, ← integral_add hsqA hsqB,
      show (∫ x, (P[A.indicator (1 : X → ℝ) | G] x) ^ 2
          + (P[B.indicator (1 : X → ℝ) | G] x) ^ 2 ∂P) / 2
        = (2 : ℝ)⁻¹ * ∫ x, (P[A.indicator (1 : X → ℝ) | G] x) ^ 2
          + (P[B.indicator (1 : X → ℝ) | G] x) ^ 2 ∂P by ring, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    ring
  have hdivInt : Integrable (fun x => ((P[A.indicator (1 : X → ℝ) | G] x) ^ 2
      + (P[B.indicator (1 : X → ℝ) | G] x) ^ 2) / 2) P := by
    simpa using (hsqA.add hsqB).div_const 2
  rw [mcCoup, hL, hdiv, ← integral_const_mul,
    ← integral_sub (hsqAB.const_mul 2) hdivInt]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  ring

end Mc
