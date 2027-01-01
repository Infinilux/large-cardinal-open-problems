module
public import PackingClosures
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Tactic
@[expose] public section
namespace EntropyVariational
open Set Filter MeasureTheory PackingClosures TopologicalSpace Function
open scoped Topology ENNReal InnerProductSpace Classical
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

abbrev E_L2 (μ : Measure Ω) := Lp ℝ 2 μ

/-- 闭凸 packing 集的实际几乎处处取值约束。 -/
def E_box (a : E_L2 μ) : Prop := ∀ᵐ x ∂μ,a x∈Icc (0:ℝ) 1

omit [IsProbabilityMeasure μ] in
theorem E_box_convex : Convex ℝ {a : E_L2 μ | E_box a} := by
  intro a ha b hb u v hu hv huv
  filter_upwards [ha,hb,Lp.coeFn_add (u • a) (v • b),Lp.coeFn_smul u a,Lp.coeFn_smul v b]
    with x ha' hb' h₁ h₂ h₃
  change (u • a+v • b) x∈Icc (0:ℝ) 1
  rw [h₁,Pi.add_apply,h₂,h₃,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
  exact ⟨add_nonneg (mul_nonneg hu ha'.1) (mul_nonneg hv hb'.1),by
    nlinarith [mul_le_mul_of_nonneg_left ha'.2 hu,mul_le_mul_of_nonneg_left hb'.2 hv]⟩

omit [IsProbabilityMeasure μ] in
theorem E_box_closed : IsClosed {a : E_L2 μ | E_box a} := by
  apply isSeqClosed_iff_isClosed.mp
  intro F a hF ha
  obtain ⟨k,_,hk⟩ := (tendstoInMeasure_of_tendsto_Lp ha).exists_seq_tendsto_ae
  filter_upwards [hk,ae_all_iff.mpr hF] with x hx h
  exact isClosed_Icc.mem_of_tendsto hx (Eventually.of_forall fun n => h (k n))

noncomputable def E_C (μ : Measure Ω) [IsProbabilityMeasure μ] (I : Set (P_Set Ω)) : Set (E_L2 μ) :=
  closure (P_fin μ 2 I)

theorem E_C_convex (I : Set (P_Set Ω)) : Convex ℝ (E_C μ I) :=
  (convex_convexHull ℝ _).closure

theorem E_C_box (I : Set (P_Set Ω)) (a : E_L2 μ) (ha : a∈E_C μ I) : E_box a :=
  closure_minimal (convexHull_min (by
    rintro _ ⟨J,hJ,rfl⟩
    filter_upwards [(P_flag_memLp (μ:=μ) J 2).coeFn_toLp] with x hx
    change P_indicator μ 2 J x=P_flag J x at hx
    rw [hx]; exact P_flag_bound _ _) E_box_convex) E_box_closed ha

theorem E_indicator_mem (I : Set (P_Set Ω)) {J : P_Set Ω} (hJ : J∈I) :
    P_indicator μ 2 J∈E_C μ I := subset_closure (subset_convexHull ℝ _ ⟨J,hJ,rfl⟩)

/-- 熵 integrand 在零处为 ∞，不是 Lean 实对数的零值。 -/
noncomputable def E_pen (r : ℝ) : ℝ≥0∞ :=
  if r≤0 then ∞ else ENNReal.ofReal (-Real.log r)

theorem E_pen_meas : Measurable E_pen :=
  measurable_const.piecewise (measurableSet_le measurable_id measurable_const)
    (ENNReal.measurable_ofReal.comp Real.measurable_log.neg)

noncomputable def E_obj (a : E_L2 μ) : ℝ≥0∞ :=
  ∫⁻ x,E_pen (a x) ∂μ

omit [IsProbabilityMeasure μ] in
theorem E_positive {a : E_L2 μ} (hfin : E_obj a≠∞) : ∀ᵐ x ∂μ,0<a x := by
  have he := ae_lt_top (E_pen_meas.comp (Lp.stronglyMeasurable a).measurable) hfin
  filter_upwards [he] with x hx
  by_contra! h
  simp [E_pen,h] at hx

omit [IsProbabilityMeasure μ] in
private theorem E_log_int {a : E_L2 μ} (ha : E_box a) (hfin : E_obj a≠∞) :
    Integrable (fun x => -Real.log (a x)) μ := by
  refine ⟨(Real.measurable_log.comp (Lp.stronglyMeasurable a).measurable).neg.aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have he : (fun x => ‖-Real.log (a x)‖ₑ) =ᵐ[μ] fun x => E_pen (a x) := by
    filter_upwards [ha,E_positive hfin] with x hx hp
    rw [← ofReal_norm,Real.norm_eq_abs,abs_of_nonneg (neg_nonneg.mpr (Real.log_nonpos hp.le hx.2))]
    simp [E_pen,not_le.mpr hp]
  rw [lintegral_congr_ae he]
  exact lt_top_iff_ne_top.mpr hfin

omit [IsProbabilityMeasure μ] in
private theorem E_obj_real {a : E_L2 μ} (ha : E_box a) (hfin : E_obj a≠∞) :
    (E_obj a).toReal=∫ x,-Real.log (a x) ∂μ := by
  rw [integral_eq_lintegral_of_nonneg_ae ?_ (E_log_int ha hfin).1]
  · congr 1
    apply lintegral_congr_ae
    filter_upwards [E_positive hfin] with x hx
    simp [E_pen,not_le.mpr hx]
  · filter_upwards [ha,E_positive hfin] with x hx hp
    exact neg_nonneg.mpr (Real.log_nonpos hp.le hx.2)

omit [IsProbabilityMeasure μ] in
/-- 正值可行函数的 log integrable 与实际 extended entropy 有限等价。 -/
private theorem E_fin_of_log_int {a : E_L2 μ} (hpos : ∀ᵐ x ∂μ,0<a x) (hint : Integrable (fun x => -Real.log (a x)) μ) :
    E_obj a≠∞ := by
  apply (lt_top_iff_ne_top).mp
  rw [E_obj]
  calc
    _ ≤ ∫⁻ x,‖-Real.log (a x)‖ₑ ∂μ := lintegral_mono_ae (by
      filter_upwards [hpos] with x hx
      rw [← ofReal_norm]
      simp only [E_pen,not_le.mpr hx,ite_false]
      exact ENNReal.ofReal_le_ofReal (le_abs_self _))
    _ < ∞ := hasFiniteIntegral_iff_eNorm.mp hint.2

/-- 对偶 packing 约束使用实际指标及非负扩展积分。 -/
def E_dual (I : Set (P_Set Ω)) (a : E_L2 μ) : Prop :=
  (∀ᵐ x ∂μ,a x∈Ioc (0:ℝ) 1) ∧
    ∀ J∈I, ∫⁻ x in J.1, (ENNReal.ofReal (a x))⁻¹ ∂μ ≤ 1

/-- 变分不等式：任意可行 u 沿线段方向的正则商积分有上界。 -/
private theorem E_direction {a u : E_L2 μ} (ha : E_box a) (hu : E_box u) (hfin : E_obj a≠∞)
    {t : ℝ} (ht : t∈Ioo (0:ℝ) 1)
    (hmin : E_obj a ≤ E_obj ((1-t) • a+t • u)) :
    ∫⁻ x, ENNReal.ofReal (u x /(((1-t) • a+t • u : E_L2 μ) x)) ∂μ ≤
      ENNReal.ofReal (1/(1-t)) := by
  let b : E_L2 μ := (1-t) • a+t • u
  have ht' : 0<1-t := sub_pos.mpr ht.2
  have hb : E_box b := E_box_convex ha hu ht'.le ht.1.le (by ring)
  have he : ∀ᵐ x ∂μ,b x=(1-t)*a x+t*u x := by
    filter_upwards [Lp.coeFn_add ((1-t) • a) (t • u),Lp.coeFn_smul (1-t) a,Lp.coeFn_smul t u] with x h₁ h₂ h₃
    change ((1-t) • a+t • u : E_L2 μ) x=_
    rw [h₁,Pi.add_apply,h₂,h₃,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
  have hp := E_positive hfin
  have hbpos : ∀ᵐ x ∂μ,0<b x := by
    filter_upwards [he,hu,hp] with x hx hux hax
    rw [hx]; exact add_pos_of_pos_of_nonneg (mul_pos ht' hax) (mul_nonneg ht.1.le hux.1)
  have hlowa : ∀ᵐ x ∂μ,(1-t)*a x≤b x := by
    filter_upwards [he,hu] with x hx hux
    rw [hx]; exact le_add_of_nonneg_right (mul_nonneg ht.1.le hux.1)
  have hli := E_log_int ha hfin
  have hlogb : Integrable (fun x => -Real.log (b x)) μ := by
    apply Integrable.mono' (hli.sub (integrable_const (Real.log (1-t))))
      (Real.measurable_log.comp (Lp.stronglyMeasurable b).measurable).neg.aestronglyMeasurable
    filter_upwards [hb,hbpos,hlowa,hp] with x hbx hbp hbl hap
    change |(-Real.log (b x))|≤ -Real.log (a x)-Real.log (1-t)
    rw [abs_of_nonneg (neg_nonneg.mpr (Real.log_nonpos hbp.le hbx.2))]
    have hh := Real.strictMonoOn_log.monotoneOn (show (1-t)*a x∈Ioi (0:ℝ) from mul_pos ht' hap)
      (show b x∈Ioi (0:ℝ) from hbp) hbl
    rw [Real.log_mul ht'.ne' hap.ne'] at hh
    linarith
  have hbfin : E_obj b≠∞ := E_fin_of_log_int hbpos hlogb
  have hbi : Integrable (fun x => Real.log (b x)) μ := by
    convert hlogb.neg using 1; funext x; simp
  have hai : Integrable (fun x => Real.log (a x)) μ := by
    convert hli.neg using 1; funext x; simp
  have hlogs : ∫ x,Real.log (b x)-Real.log (a x) ∂μ ≤ 0 := by
    have h := ENNReal.toReal_mono hbfin hmin
    rw [E_obj_real ha hfin,E_obj_real hb hbfin] at h
    rw [integral_neg,integral_neg] at h
    rw [integral_sub hbi hai]
    linarith
  have hir (v : E_L2 μ) (c : ℝ) (hc : 0<c) (hv : E_box v) (hvb : ∀ᵐ x ∂μ,c*v x≤b x) :
      Integrable (fun x => v x/b x) μ := by
    apply Integrable.of_bound ((Lp.stronglyMeasurable v).measurable.div (Lp.stronglyMeasurable b).measurable).aestronglyMeasurable
      (1/c)
    filter_upwards [hbpos,hv,hvb] with x hbx hvx hsub
    change |v x/b x|≤1/c
    rw [abs_of_nonneg (div_nonneg hvx.1 hbx.le),div_le_div_iff₀ hbx hc]
    nlinarith
  have hUa : ∀ᵐ x ∂μ,t*u x≤b x := by
    filter_upwards [he,ha] with x hx hax
    rw [hx]; exact le_add_of_nonneg_left (mul_nonneg ht'.le hax.1)
  have hUi := hir u t ht.1 hu hUa
  have hAi := hir a (1-t) ht' ha hlowa
  have hpoint : ∀ᵐ x ∂μ,t*(u x/b x-a x/b x)≤ Real.log (b x)-Real.log (a x) := by
    filter_upwards [he,hp,hbpos] with x hx hap hbp
    have hh := Real.one_sub_inv_le_log_of_pos (div_pos hbp hap)
    rw [Real.log_div hbp.ne' hap.ne',inv_div] at hh
    have heq : t*(u x/b x-a x/b x)=1-a x/b x := by
      field_simp [hbp.ne']
      nlinarith [hx]
    rwa [heq]
  have hh := integral_mono_ae ((hUi.sub hAi).const_mul t) (hbi.sub hai) hpoint
  simp only [Pi.sub_apply,integral_const_mul,integral_sub hUi hAi] at hh
  have hUle : (∫ x,u x/b x ∂μ)≤∫ x,a x/b x ∂μ := by
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_right (hh.trans hlogs) ht.1)
  have hAle : (∫ x,a x/b x ∂μ)≤1/(1-t) := by
    calc
      _ ≤ ∫ _ : Ω,1/(1-t) ∂μ := integral_mono_ae hAi (integrable_const _) (by
        filter_upwards [hlowa,hbpos] with x hx hbx
        exact (div_le_div_iff₀ hbx ht').mpr (by nlinarith))
      _ = _ := by simp
  have hnn : ∀ᵐ x ∂μ,0≤u x/b x := by
    filter_upwards [hu,hbpos] with x hx hy using div_nonneg hx.1 hy.le
  have hr := integral_eq_lintegral_of_nonneg_ae hnn hUi.1
  rw [hr] at hUle
  have htop : (∫⁻ x, ENNReal.ofReal (u x/b x) ∂μ) ≠ ∞ := by
    apply (lt_top_iff_ne_top).mp
    calc
      _ ≤ ∫⁻ x, ‖u x/b x‖ₑ ∂μ := lintegral_mono (fun x => by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (le_abs_self _))
      _ < ∞ := hasFiniteIntegral_iff_eNorm.mp hUi.2
  exact (ENNReal.toReal_le_toReal htop ENNReal.ofReal_ne_top).mp (by
    rw [ENNReal.toReal_ofReal (by positivity)]; exact hUle.trans hAle)


/-- 原稿的一侧变分：用 Fatou 将正则化商极限推进到真正的倒数。 -/
theorem E_min_ratio {a u : E_L2 μ} (ha : E_box a) (hu : E_box u) (hfin : E_obj a≠∞)
    (hmin : ∀ t∈Ioo (0:ℝ) 1,E_obj a≤E_obj ((1-t) • a+t • u)) :
    ∫⁻ x,ENNReal.ofReal (u x/a x) ∂μ ≤1 := by
  let t (n : ℕ) : ℝ := 1/((n:ℝ)+2)
  have ht (n) : t n∈Ioo (0:ℝ) 1 :=
    ⟨by unfold t; positivity,(div_lt_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) n])⟩
  have htl : Tendsto t atTop (𝓝 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).comp (tendsto_add_atTop_nat 1)
    convert h using 1; funext n; simp only [t,Function.comp_apply,Nat.cast_add,Nat.cast_one]; ring
  let b (n : ℕ) : E_L2 μ := (1-t n) • a+t n • u
  let V (n : ℕ) (x : Ω) := ENNReal.ofReal (u x/b n x)
  have hV (n) : Measurable (V n) :=
    ENNReal.measurable_ofReal.comp ((Lp.stronglyMeasurable u).measurable.div (Lp.stronglyMeasurable (b n)).measurable)
  have hh (n) : (∫⁻ x,V n x ∂μ) ≤ ENNReal.ofReal (1/(1-t n)) :=
    E_direction ha hu hfin (ht n) (hmin (t n) (ht n))
  have he (n : ℕ) : ∀ᵐ x ∂μ, b n x=(1-t n)*a x+t n*u x := by
    filter_upwards [Lp.coeFn_add ((1-t n) • a) (t n • u),Lp.coeFn_smul (1-t n) a,Lp.coeFn_smul (t n) u]
      with x h₁ h₂ h₃
    change ((1-t n) • a+t n • u : E_L2 μ) x=_
    rw [h₁,Pi.add_apply,h₂,h₃,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun n => V n x) atTop (𝓝 (ENNReal.ofReal (u x/a x))) := by
    filter_upwards [E_positive hfin,ae_all_iff.mpr he] with x hx h
    have hbn : Tendsto (fun n => b n x) atTop (𝓝 (a x)) := by
      have hl := (((tendsto_const_nhds (x:=(1:ℝ))).sub htl).mul (tendsto_const_nhds (x:=a x))).add
        (htl.mul (tendsto_const_nhds (x:=u x)))
      simpa [h] using hl
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((tendsto_const_nhds (x:=u x)).div hbn (ne_of_gt hx))
  have hbound : Tendsto (fun n => ENNReal.ofReal (1/(1-t n))) atTop (𝓝 1) := by
    simpa [Function.comp_def,Pi.div_apply] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((tendsto_const_nhds (x:=(1:ℝ))).div ((tendsto_const_nhds (x:=(1:ℝ))).sub htl) (by norm_num))
  calc
    _ = ∫⁻ x,liminf (fun n => V n x) atTop ∂μ := lintegral_congr_ae (hlim.mono fun x hx => hx.liminf_eq.symm)
    _ ≤ liminf (fun n => ∫⁻ x,V n x ∂μ) atTop := lintegral_liminf_le hV
    _ ≤ _ := (liminf_le_liminf (Eventually.of_forall hh)).trans_eq hbound.liminf_eq

/-- 有限熵极小元确实属于对偶集合；这是原稿 Q2.17 有限情形的具体结论。 -/
theorem E_minimizer_dual (I : Set (P_Set Ω)) {a : E_L2 μ} (ha : a∈E_C μ I)
    (hfin : E_obj a≠∞) (hmin : ∀ u∈E_C μ I,E_obj a≤E_obj u) : E_dual I a := by
  have hab := E_C_box I a ha
  have hpos := E_positive hfin
  refine ⟨?_,fun J hJ => ?_⟩
  · filter_upwards [hpos,hab] with x hx hy using ⟨hx,hy.2⟩
  · let u := P_indicator μ 2 J
    have hu := E_indicator_mem (μ:=μ) I hJ
    have hratio := E_min_ratio hab (E_C_box I u hu) hfin
      (fun t ht => hmin _ (E_C_convex I ha hu (sub_nonneg.mpr ht.2.le) ht.1.le (by ring)))
    have he : J.1.indicator (fun x => (ENNReal.ofReal (a x))⁻¹) =ᵐ[μ]
        fun x => ENNReal.ofReal (u x/a x) := by
      filter_upwards [hpos,(P_flag_memLp (μ:=μ) J 2).coeFn_toLp] with x hx hy
      change u x=P_flag J x at hy
      by_cases h : x∈J.1
      · rw [indicator_of_mem h,hy]
        simp [P_flag,h,one_div,ENNReal.ofReal_inv_of_pos hx]
      · rw [indicator_of_notMem h,hy]
        simp [P_flag,h]
    rw [← lintegral_indicator J.2,lintegral_congr_ae he]
    exact hratio


noncomputable def E_ratio (a b : E_L2 μ) : ℝ≥0∞ :=
  ∫⁻ x,ENNReal.ofReal (a x/b x) ∂μ

omit [IsProbabilityMeasure μ] in
private theorem E_ratio_meas (a b : E_L2 μ) : Measurable (fun x => ENNReal.ofReal (a x/b x)) :=
  ENNReal.measurable_ofReal.comp ((Lp.stronglyMeasurable a).measurable.div (Lp.stronglyMeasurable b).measurable)

omit [IsProbabilityMeasure μ] in
/-- 固定对偶函数时，倒数加权积分在 L² 中下半连续。 -/
private theorem E_ratio_closed (b : E_L2 μ) : IsClosed {a : E_L2 μ | E_ratio a b≤1} := by
  apply isSeqClosed_iff_isClosed.mp
  intro F a hF ha
  obtain ⟨k,_,hk⟩ := (tendstoInMeasure_of_tendsto_Lp ha).exists_seq_tendsto_ae
  have hlim : ∀ᵐ x ∂μ,Tendsto (fun n => ENNReal.ofReal (F (k n) x/b x)) atTop
      (𝓝 (ENNReal.ofReal (a x/b x))) := hk.mono fun x hx =>
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hx.div_const _)
  calc
    E_ratio a b = ∫⁻ x,liminf (fun n => ENNReal.ofReal (F (k n) x/b x)) atTop ∂μ :=
      lintegral_congr_ae (hlim.mono fun x hx => hx.liminf_eq.symm)
    _ ≤ liminf (fun n => E_ratio (F (k n)) b) atTop := lintegral_liminf_le fun n => E_ratio_meas _ _
    _ ≤ 1 := (liminf_le_liminf (Eventually.of_forall fun n => hF (k n))).trans_eq tendsto_const_nhds.liminf_eq

omit [IsProbabilityMeasure μ] in
private theorem E_ratio_convex (b : E_L2 μ) (hb : ∀ᵐ x ∂μ,0<b x) :
    Convex ℝ {a : E_L2 μ | E_box a ∧ E_ratio a b≤1} := by
  rintro a ⟨ha,ha'⟩ c ⟨hc,hc'⟩ s t hs ht hst
  refine ⟨E_box_convex ha hc hs ht hst,?_⟩
  have he : (fun x => ENNReal.ofReal ((s • a+t • c : E_L2 μ) x/b x)) =ᵐ[μ]
      fun x => ENNReal.ofReal s * ENNReal.ofReal (a x/b x)+ENNReal.ofReal t * ENNReal.ofReal (c x/b x) := by
    filter_upwards [ha,hc,hb,Lp.coeFn_add (s • a) (t • c),Lp.coeFn_smul s a,Lp.coeFn_smul t c] with x ha hc hp h₁ h₂ h₃
    rw [h₁,Pi.add_apply,h₂,h₃,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,add_div,mul_div_assoc,mul_div_assoc,
      ENNReal.ofReal_add (mul_nonneg hs (div_nonneg ha.1 hp.le)) (mul_nonneg ht (div_nonneg hc.1 hp.le)),
      ENNReal.ofReal_mul hs,ENNReal.ofReal_mul ht]
  change (∫⁻ x,ENNReal.ofReal ((s • a+t • c : E_L2 μ) x/b x) ∂μ) ≤ 1
  rw [lintegral_congr_ae he,lintegral_add_left (f:=fun x => ENNReal.ofReal s*ENNReal.ofReal (a x/b x)) (measurable_const.mul (E_ratio_meas a b)),
    lintegral_const_mul _ (E_ratio_meas a b),lintegral_const_mul _ (E_ratio_meas c b)]
  change ENNReal.ofReal s*E_ratio a b+ENNReal.ofReal t*E_ratio c b≤1
  calc
    _ ≤ ENNReal.ofReal s*1+ENNReal.ofReal t*1 := by gcongr
    _ = _ := by rw [mul_one,mul_one,← ENNReal.ofReal_add hs ht,hst,ENNReal.ofReal_one]

/-- 对偶约束从原指标推广到整个闭凸 packing 集。 -/
theorem E_dual_ratio (I : Set (P_Set Ω)) {a b : E_L2 μ} (ha : a∈E_C μ I) (hb : E_dual I b) :
    E_ratio a b≤1 := by
  let K := {a : E_L2 μ | E_box a ∧ E_ratio a b≤1}
  have hK : IsClosed K := E_box_closed.inter (E_ratio_closed b)
  have hv : Convex ℝ K := E_ratio_convex b (hb.1.mono fun x hx => hx.1)
  have hgen : P_indicator μ 2 '' I ⊆ K := by
    rintro _ ⟨J,hJ,rfl⟩
    refine ⟨E_C_box I _ (E_indicator_mem I hJ),?_⟩
    have he : (fun x => ENNReal.ofReal (P_indicator μ 2 J x/b x)) =ᵐ[μ]
        J.1.indicator (fun x => (ENNReal.ofReal (b x))⁻¹) := by
      filter_upwards [hb.1,(P_flag_memLp (μ:=μ) J 2).coeFn_toLp] with x hx hy
      change P_indicator μ 2 J x=P_flag J x at hy
      rw [hy]
      by_cases h : x∈J.1
      · simp [P_flag,h,one_div,ENNReal.ofReal_inv_of_pos hx.1]
      · simp [P_flag,h]
    rw [E_ratio,lintegral_congr_ae he,lintegral_indicator J.2]
    exact hb.2 J hJ
  have h := closure_minimal (convexHull_min hgen hv) hK ha
  exact h.2

/-- 弱对偶的强形式：有限原值时，对偶值不超过原值，等号只能在同一函数取得。 -/
theorem E_weak_duality (I : Set (P_Set Ω)) {a b : E_L2 μ}
    (ha : a∈E_C μ I) (hfin : E_obj a≠∞) (hb : E_dual I b) :
    E_obj b≤E_obj a ∧ (E_obj b=E_obj a → b=a) := by
  have hab := E_C_box I a ha
  have hbp : ∀ᵐ x ∂μ,0<b x := hb.1.mono fun x hx => hx.1
  have hbb : E_box b := hb.1.mono fun x hx => ⟨hx.1.le,hx.2⟩
  have hap := E_positive hfin
  have hr := E_dual_ratio I ha hb
  have hnn : ∀ᵐ x ∂μ,0≤a x/b x := by
    filter_upwards [hab,hbp] with x hx hy using div_nonneg hx.1 hy.le
  have hri : Integrable (fun x => a x/b x) μ := by
    refine ⟨((Lp.stronglyMeasurable a).measurable.div (Lp.stronglyMeasurable b).measurable).aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have he : (fun x => ‖a x/b x‖ₑ) =ᵐ[μ] fun x => ENNReal.ofReal (a x/b x) :=
      hnn.mono fun x hx => by
        change ‖a x/b x‖ₑ=ENNReal.ofReal (a x/b x)
        rw [← ofReal_norm,Real.norm_eq_abs,abs_of_nonneg hx]
    rw [lintegral_congr_ae he]
    exact hr.trans_lt ENNReal.one_lt_top
  have hri' : (∫ x,a x/b x ∂μ)≤1 := by
    rw [integral_eq_lintegral_of_nonneg_ae hnn hri.1]
    simpa [E_ratio] using ENNReal.toReal_mono ENNReal.one_ne_top hr
  have hai := E_log_int hab hfin
  have hpoint : ∀ᵐ x ∂μ,-Real.log (b x)≤ -Real.log (a x)+a x/b x-1 := by
    filter_upwards [hap,hbp] with x hx hy
    have h := Real.log_le_sub_one_of_pos (div_pos hx hy)
    rw [Real.log_div (ne_of_gt hx) (ne_of_gt hy)] at h
    linarith
  have hbi : Integrable (fun x => -Real.log (b x)) μ := by
    apply Integrable.mono' (hai.add hri) ((Real.measurable_log.comp (Lp.stronglyMeasurable b).measurable).neg.aestronglyMeasurable)
    filter_upwards [hpoint,hb.1] with x hx hy
    change |(-Real.log (b x))|≤-Real.log (a x)+a x/b x
    rw [abs_of_nonneg (neg_nonneg.mpr (Real.log_nonpos hy.1.le hy.2))]
    linarith
  have hbfin := E_fin_of_log_int hbp hbi
  let g (x : Ω) := -Real.log (a x)+a x/b x-1-(-Real.log (b x))
  have hgi : Integrable g μ := ((hai.add hri).sub (integrable_const 1)).sub hbi
  have hgn : ∀ᵐ x ∂μ,0≤g x := hpoint.mono fun x hx => sub_nonneg.mpr hx
  have hgle : ∫ x,g x ∂μ = (E_obj a).toReal+(∫ x,a x/b x ∂μ)-1-(E_obj b).toReal := by
    unfold g
    have h₁ := integral_sub ((hai.add hri).sub (integrable_const (1:ℝ))) hbi
    have h₂ := integral_sub (hai.add hri) (integrable_const (1:ℝ))
    have h₃ := integral_add hai hri
    simp only [Pi.add_apply,Pi.sub_apply] at h₁ h₂ h₃
    rw [h₁,h₂,h₃,← E_obj_real hab hfin,← E_obj_real hbb hbfin]
    simp
  have hgpos := integral_nonneg_of_ae hgn
  rw [hgle] at hgpos
  refine ⟨(ENNReal.toReal_le_toReal hbfin hfin).mp (by linarith),fun hEq => ?_⟩
  have hgz : ∫ x,g x ∂μ = 0 := by
    rw [hgle,hEq]
    rw [hEq] at hgpos
    linarith
  have hzero := (integral_eq_zero_iff_of_nonneg_ae hgn hgi).mp hgz
  apply Lp.ext
  filter_upwards [hzero,hap,hbp] with x hz hx hy
  by_contra! hn
  have hh : a x/b x≠1 := by
    intro h
    have := (div_eq_one_iff_eq hy.ne').mp h
    exact hn this.symm
  have hlt := Real.log_lt_sub_one_of_pos (div_pos hx hy) hh
  rw [Real.log_div hx.ne' hy.ne'] at hlt
  change -Real.log (a x)+a x/b x-1-(-Real.log (b x))=0 at hz
  linarith

/-- 有限极小元存在时，原问题和对偶最大值完全相等，且极小元唯一。 -/
theorem E_finite_minmax (I : Set (P_Set Ω)) {a : E_L2 μ} (ha : a∈E_C μ I)
    (hfin : E_obj a≠∞) (hmin : ∀ u∈E_C μ I,E_obj a≤E_obj u) :
    E_dual I a ∧ E_obj a = sSup (E_obj '' {b : E_L2 μ | E_dual I b}) ∧
      ∀ u∈E_C μ I,E_obj u=E_obj a→u=a := by
  have hdual := E_minimizer_dual I ha hfin hmin
  refine ⟨hdual,le_antisymm (le_sSup ⟨a,hdual,rfl⟩) (sSup_le ?_),fun u hu he => ?_⟩
  · rintro _ ⟨b,hb,rfl⟩
    exact (E_weak_duality I ha hfin hb).1
  · have hdu := E_minimizer_dual I hu (he.symm ▸ hfin) (fun v hv => he.symm ▸ hmin v hv)
    exact (E_weak_duality I ha hfin hdu).2 he


/-- 扩展 log 熵 integrand 在零处仍连续（趋于 ∞）。 -/
theorem E_pen_cont : Continuous E_pen := by
  have he : E_pen = fun x => (-ENNReal.log (ENNReal.ofReal x)).toENNReal := by
    funext x
    rw [ENNReal.log_ofReal]
    by_cases h : x≤0 <;> simp [E_pen,h,EReal.toENNReal]
  rw [he]
  exact EReal.continuous_toENNReal.comp
    ((ENNReal.continuous_log.comp ENNReal.continuous_ofReal).neg)

omit [IsProbabilityMeasure μ] in
private theorem E_obj_liminf {F : ℕ → E_L2 μ} {a : E_L2 μ} (ha : Tendsto F atTop (𝓝 a))
    {r : ℝ≥0∞} (h : Tendsto (fun n => E_obj (F n)) atTop (𝓝 r)) : E_obj a≤r := by
  obtain ⟨k,hk,ht⟩ := (tendstoInMeasure_of_tendsto_Lp ha).exists_seq_tendsto_ae
  have he : ∀ᵐ x ∂μ, Tendsto (fun n => E_pen (F (k n) x)) atTop (𝓝 (E_pen (a x))) :=
    ht.mono fun x hx => E_pen_cont.continuousAt.tendsto.comp hx
  calc
    _ = ∫⁻ x,liminf (fun n => E_pen (F (k n) x)) atTop ∂μ :=
      lintegral_congr_ae (he.mono fun x hx => hx.liminf_eq.symm)
    _ ≤ liminf (fun n => E_obj (F (k n))) atTop :=
      lintegral_liminf_le fun n => E_pen_meas.comp (Lp.stronglyMeasurable (F (k n))).measurable
    _ = r := (h.comp hk.tendsto_atTop).liminf_eq

/-- 在单位区间的 log 中点不等式具有实际的平方误差。 -/
private theorem E_log_mid {x y : ℝ} (hx : x∈Ioc (0:ℝ) 1) (hy : y∈Ioc (0:ℝ) 1) :
    -Real.log ((x+y)/2)+(x-y)^2/8≤(-Real.log x-Real.log y)/2 := by
  let m := (x+y)/2
  have hm : 0<m := by dsimp [m]; linarith [hx.1,hy.1]
  have hm' : m≤1 := by dsimp [m]; linarith [hx.2,hy.2]
  have hq := Real.log_le_sub_one_of_pos (div_pos (mul_pos hx.1 hy.1) (by positivity : 0<m^2))
  rw [Real.log_div (mul_pos hx.1 hy.1).ne' (by positivity : m^2≠0),
    Real.log_mul hx.1.ne' hy.1.ne',Real.log_pow] at hq
  have he : x*y/m^2=1-(x-y)^2/(4*m^2) := by
    field_simp [hm.ne']; dsimp [m]; ring
  have hd : (x-y)^2/4≤(x-y)^2/(4*m^2) :=
    div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (by nlinarith [mul_nonneg hm.le (sub_nonneg.mpr hm')])
  change -Real.log m+(x-y)^2/8≤_
  rw [he] at hq
  linarith

omit [IsProbabilityMeasure μ] in
/-- 强凸性给出极小序列在 Hilbert 范数下的 Cauchy 控制。 -/
private theorem E_mid_gap {a b : E_L2 μ} (ha : E_box a) (hb : E_box b)
    (hfa : E_obj a≠∞) (hfb : E_obj b≠∞) :
    let m : E_L2 μ := (1/2:ℝ) • a+(1/2:ℝ) • b
    E_obj m≠∞ ∧ (E_obj m).toReal+‖a-b‖^2/8≤((E_obj a).toReal+(E_obj b).toReal)/2 := by
  intro m
  have hm : E_box m := E_box_convex ha hb (by norm_num) (by norm_num) (by norm_num)
  have hap := E_positive hfa
  have hbp := E_positive hfb
  have he : ∀ᵐ x ∂μ,m x=(a x+b x)/2 := by
    filter_upwards [Lp.coeFn_add ((1/2:ℝ) • a) ((1/2:ℝ) • b),Lp.coeFn_smul (1/2:ℝ) a,Lp.coeFn_smul (1/2:ℝ) b]
      with x h₁ h₂ h₃
    change ((1/2:ℝ) • a+(1/2:ℝ) • b : E_L2 μ) x=_
    rw [h₁,Pi.add_apply,h₂,h₃,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
    ring
  have hmp : ∀ᵐ x ∂μ,0<m x := by
    filter_upwards [he,hap,hbp] with x h hx hy
    rw [h]; positivity
  have hp : ∀ᵐ x ∂μ,-Real.log (m x)+(a x-b x)^2/8 ≤(-Real.log (a x)-Real.log (b x))/2 := by
    filter_upwards [he,ha,hb,hap,hbp] with x h hx hy hxp hyp
    rw [h]
    exact E_log_mid ⟨hxp,hx.2⟩ ⟨hyp,hy.2⟩
  have hai := E_log_int ha hfa
  have hbi := E_log_int hb hfb
  have hsum : Integrable (fun x => (-Real.log (a x)-Real.log (b x))/2) μ := by
    exact (hai.add hbi).div_const 2
  have hmi : Integrable (fun x => -Real.log (m x)) μ := by
    apply Integrable.mono' hsum ((Real.measurable_log.comp (Lp.stronglyMeasurable m).measurable).neg.aestronglyMeasurable)
    filter_upwards [hp,hm,hmp] with x hx hmx hpx
    change |(-Real.log (m x))|≤_
    rw [abs_of_nonneg (neg_nonneg.mpr (Real.log_nonpos hpx.le hmx.2))]
    linarith [sq_nonneg (a x-b x)]
  have hmf := E_fin_of_log_int hmp hmi
  have hsq : Integrable (fun x => (a x-b x)^2) μ :=
    (memLp_two_iff_integrable_sq ((Lp.memLp a).sub (Lp.memLp b)).aestronglyMeasurable).mp ((Lp.memLp a).sub (Lp.memLp b))
  have hn : ‖a-b‖^2 = ∫ x,(a x-b x)^2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub a b] with x hx
    change (a-b : E_L2 μ) x=a x-b x at hx
    rw [hx,Real.inner_apply,pow_two]
  have hd := integral_mono_ae (hmi.add (hsq.div_const 8)) hsum hp
  have h₁ := integral_add hmi (hsq.div_const 8)
  have h₂ := integral_div (μ:=μ) (8:ℝ) (fun x => (a x-b x)^2)
  have h₃ := integral_div (μ:=μ) (2:ℝ) (fun x => -Real.log (a x)-Real.log (b x))
  have h₄ := integral_add hai hbi
  simp only [Pi.add_apply] at hd h₁ h₄
  rw [h₁,h₂,h₃] at hd
  have hh : (∫ x,-Real.log (a x)-Real.log (b x) ∂μ) = (∫ x,-Real.log (a x) ∂μ)+(∫ x,-Real.log (b x) ∂μ) := by
    simpa [sub_eq_add_neg] using h₄
  rw [hh,← E_obj_real ha hfa,← E_obj_real hb hfb,← E_obj_real hm hmf,← hn] at hd
  exact ⟨hmf,hd⟩

/-- 若有有限值 packing 函数，闭凸 hull 上的极小元真正存在，不把存在性作假设。
若全为 ∞，任选非空 hull 元即取到极小值。 -/
theorem E_min_exists (I : Set (P_Set Ω)) (hI : I.Nonempty) :
    ∃ a∈E_C μ I, ∀ b∈E_C μ I,E_obj a≤E_obj b := by
  let S := E_obj '' E_C μ I
  let r := sInf S
  by_cases htop : r=∞
  · obtain ⟨J,hJ⟩ := hI
    refine ⟨_,E_indicator_mem I hJ,fun b hb => ?_⟩
    have h : r≤E_obj b := sInf_le ⟨b,hb,rfl⟩
    rw [htop] at h
    rw [top_le_iff.mp h]
    exact le_top
  have hfin : r≠∞ := htop
  have hf (n : ℕ) : ∃ a∈E_C μ I,E_obj a<r+ENNReal.ofReal (1/((n:ℝ)+1)) := by
    have hlt : r<r+ENNReal.ofReal (1/((n:ℝ)+1)) :=
      ENNReal.lt_add_right hfin (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    obtain ⟨s,⟨a,ha,rfl⟩,hs⟩ := sInf_lt_iff.mp hlt
    exact ⟨a,ha,hs⟩
  choose F hF hFb using hf
  have hfTop (n) : E_obj (F n)≠∞ :=
    ne_top_of_lt (hFb n)
  have hlow {a : E_L2 μ} (ha : a∈E_C μ I) (hfa : E_obj a≠∞) :
      r.toReal≤(E_obj a).toReal := ENNReal.toReal_mono hfa (sInf_le ⟨a,ha,rfl⟩)
  have hup (n) : (E_obj (F n)).toReal≤r.toReal+1/((n:ℝ)+1) := by
    have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin,ENNReal.ofReal_ne_top⟩) (hFb n).le
    rwa [ENNReal.toReal_add hfin ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal (by positivity)] at h
  have hC : CauchySeq F := Metric.cauchySeq_iff.mpr fun ε hε => by
    obtain ⟨N,hN⟩ := exists_nat_one_div_lt (show 0<ε^2/8 by positivity)
    refine ⟨N,fun n hn m hm => ?_⟩
    obtain ⟨hf,hgap⟩ := E_mid_gap (E_C_box I _ (hF n)) (E_C_box I _ (hF m)) (hfTop n) (hfTop m)
    have hmlow := hlow (E_C_convex I (hF n) (hF m) (by norm_num) (by norm_num) (by norm_num)) hf
    have hnn : 1/((n:ℝ)+1)≤1/((N:ℝ)+1) := one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
    have hmm : 1/((m:ℝ)+1)≤1/((N:ℝ)+1) := one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1)
    rw [dist_eq_norm]
    by_contra! h
    nlinarith [hup n,hup m,hgap,hmlow,hnn,hmm,hN,norm_nonneg (F n-F m)]
  obtain ⟨a,ha⟩ := cauchySeq_tendsto_of_complete hC
  have haC : a∈E_C μ I := isClosed_closure.mem_of_tendsto ha (Eventually.of_forall hF)
  have hseq : Tendsto (fun n => E_obj (F n)) atTop (𝓝 r) := by
    have ht := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))
    have hhigh : Tendsto (fun n : ℕ => r+ENNReal.ofReal (1/((n:ℝ)+1))) atTop (𝓝 r) := by
      simpa [Function.comp_def] using (tendsto_const_nhds (x:=r)).add ht
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hhigh
      (fun n => sInf_le (s:=S) ⟨F n,hF n,rfl⟩) (fun n => (hFb n).le)
  refine ⟨a,haC,fun b hb => (E_obj_liminf ha hseq).trans (sInf_le ⟨b,hb,rfl⟩)⟩


/-- 只要有一个有限值，原极小值与对偶最大值相等且唯一的极小元实际存在。 -/
theorem E_finite_optimum (I : Set (P_Set Ω)) (h : ∃ a∈E_C μ I,E_obj a≠∞) :
    ∃ a∈E_C μ I,E_obj a≠∞ ∧
      E_obj a=sInf (E_obj '' E_C μ I) ∧ E_dual I a ∧
      E_obj a=sSup (E_obj '' {b : E_L2 μ | E_dual I b}) ∧
      ∀ b∈E_C μ I,E_obj b=E_obj a→b=a := by
  obtain ⟨c,hc,hcf⟩ := h
  have hI : I.Nonempty := by
    by_contra! he
    simp [E_C,P_fin,he] at hc
  obtain ⟨a,ha,hmin⟩ := E_min_exists (μ:=μ) I hI
  have hfin := ne_top_of_le_ne_top hcf (hmin c hc)
  exact ⟨a,ha,hfin,le_antisymm (le_sInf (by rintro _ ⟨b,hb,rfl⟩; exact hmin b hb)) (sInf_le ⟨a,ha,rfl⟩),
    E_finite_minmax I ha hfin hmin⟩

end EntropyVariational
