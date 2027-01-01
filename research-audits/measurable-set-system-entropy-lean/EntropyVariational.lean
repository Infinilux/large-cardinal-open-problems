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
open scoped Topology ENNReal InnerProductSpace Classical Pointwise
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

omit [IsProbabilityMeasure μ] in
/-- 若有有限值 packing 函数，闭凸 hull 上的极小元真正存在，不把存在性作假设。
若全为 ∞，任选非空 hull 元即取到极小值。 -/
private theorem E_min_closedConvex (C : Set (E_L2 μ)) (hne : C.Nonempty)
    (hclosed : IsClosed C) (hconv : Convex ℝ C) (hbox : ∀ a∈C, E_box a) :
    ∃ a∈C, ∀ b∈C,E_obj a≤E_obj b := by
  let S := E_obj '' C
  let r := sInf S
  by_cases htop : r=∞
  · obtain ⟨a,ha⟩ := hne
    refine ⟨a,ha,fun b hb => ?_⟩
    have h : r≤E_obj b := sInf_le ⟨b,hb,rfl⟩
    rw [htop] at h
    rw [top_le_iff.mp h]
    exact le_top
  have hfin : r≠∞ := htop
  have hf (n : ℕ) : ∃ a∈C,E_obj a<r+ENNReal.ofReal (1/((n:ℝ)+1)) := by
    have hlt : r<r+ENNReal.ofReal (1/((n:ℝ)+1)) :=
      ENNReal.lt_add_right hfin (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    obtain ⟨s,⟨a,ha,rfl⟩,hs⟩ := sInf_lt_iff.mp hlt
    exact ⟨a,ha,hs⟩
  choose F hF hFb using hf
  have hfTop (n) : E_obj (F n)≠∞ :=
    ne_top_of_lt (hFb n)
  have hlow {a : E_L2 μ} (ha : a∈C) (hfa : E_obj a≠∞) :
      r.toReal≤(E_obj a).toReal := ENNReal.toReal_mono hfa (sInf_le ⟨a,ha,rfl⟩)
  have hup (n) : (E_obj (F n)).toReal≤r.toReal+1/((n:ℝ)+1) := by
    have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin,ENNReal.ofReal_ne_top⟩) (hFb n).le
    rwa [ENNReal.toReal_add hfin ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal (by positivity)] at h
  have hC : CauchySeq F := Metric.cauchySeq_iff.mpr fun ε hε => by
    obtain ⟨N,hN⟩ := exists_nat_one_div_lt (show 0<ε^2/8 by positivity)
    refine ⟨N,fun n hn m hm => ?_⟩
    obtain ⟨hf,hgap⟩ := E_mid_gap (hbox _ (hF n)) (hbox _ (hF m)) (hfTop n) (hfTop m)
    have hmlow := hlow (hconv (hF n) (hF m) (by norm_num) (by norm_num) (by norm_num)) hf
    have hnn : 1/((n:ℝ)+1)≤1/((N:ℝ)+1) := one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
    have hmm : 1/((m:ℝ)+1)≤1/((N:ℝ)+1) := one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1)
    rw [dist_eq_norm]
    by_contra! h
    nlinarith [hup n,hup m,hgap,hmlow,hnn,hmm,hN,norm_nonneg (F n-F m)]
  obtain ⟨a,ha⟩ := cauchySeq_tendsto_of_complete hC
  have haC : a∈C := hclosed.mem_of_tendsto ha (Eventually.of_forall hF)
  have hseq : Tendsto (fun n => E_obj (F n)) atTop (𝓝 r) := by
    have ht := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))
    have hhigh : Tendsto (fun n : ℕ => r+ENNReal.ofReal (1/((n:ℝ)+1))) atTop (𝓝 r) := by
      simpa [Function.comp_def] using (tendsto_const_nhds (x:=r)).add ht
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hhigh
      (fun n => sInf_le (s:=S) ⟨F n,hF n,rfl⟩) (fun n => (hFb n).le)
  refine ⟨a,haC,fun b hb => (E_obj_liminf ha hseq).trans (sInf_le ⟨b,hb,rfl⟩)⟩


/-- 原 packing hull 上的极小元真正存在，包括无有限值的情形。 -/
theorem E_min_exists (I : Set (P_Set Ω)) (hI : I.Nonempty) :
    ∃ a∈E_C μ I, ∀ b∈E_C μ I,E_obj a≤E_obj b := by
  obtain ⟨J,hJ⟩ := hI
  exact E_min_closedConvex _ ⟨_,E_indicator_mem I hJ⟩ isClosed_closure
    (E_C_convex I) (E_C_box I)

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


/-- 原稿的正则化：用一致下界 ε 截断 log 在零点的奇性。 -/
noncomputable def E_reg (ε : ℝ) (a : E_L2 μ) : E_L2 μ :=
  ε • Lp.const 2 μ 1+(1-ε) • a

private theorem E_reg_ae (ε : ℝ) (a : E_L2 μ) :
    ∀ᵐ x ∂μ,E_reg ε a x=ε+(1-ε)*a x := by
  filter_upwards [Lp.coeFn_add (ε • Lp.const 2 μ 1) ((1-ε) • a),
    Lp.coeFn_smul ε (Lp.const 2 μ (1:ℝ)),Lp.coeFn_const (p:=2) (μ:=μ) (1:ℝ),Lp.coeFn_smul (1-ε) a]
    with x h₁ h₂ h₃ h₄
  rw [E_reg,h₁,Pi.add_apply,h₂,h₄,Pi.smul_apply,Pi.smul_apply,h₃,smul_eq_mul,smul_eq_mul]
  simp

private theorem E_reg_bounds {ε : ℝ} (hε : ε∈Ioo (0:ℝ) 1) {a : E_L2 μ} (ha : E_box a) :
    ∀ᵐ x ∂μ,E_reg ε a x∈Icc ε 1 := by
  filter_upwards [ha,E_reg_ae ε a] with x hx h
  rw [h]
  exact ⟨by nlinarith [mul_nonneg (sub_nonneg.mpr hε.2.le) hx.1],
    by nlinarith [mul_le_mul_of_nonneg_left hx.2 (sub_nonneg.mpr hε.2.le)]⟩

private theorem E_reg_box {ε : ℝ} (hε : ε∈Ioo (0:ℝ) 1) {a : E_L2 μ} (ha : E_box a) :
    E_box (E_reg ε a) := (E_reg_bounds hε ha).mono fun _ hx => ⟨hε.1.le.trans hx.1,hx.2⟩

private theorem E_reg_fin {ε : ℝ} (hε : ε∈Ioo (0:ℝ) 1) {a : E_L2 μ} (ha : E_box a) :
    E_obj (E_reg ε a)≠∞ := by
  have hb := E_reg_bounds hε ha
  have hpos : ∀ᵐ x ∂μ,0<E_reg ε a x := hb.mono fun x hx => lt_of_lt_of_le hε.1 hx.1
  apply E_fin_of_log_int hpos
  apply Integrable.of_bound ((Real.measurable_log.comp (Lp.stronglyMeasurable (E_reg ε a)).measurable).neg.aestronglyMeasurable)
    (-Real.log ε)
  filter_upwards [hb,hpos] with x hx hp
  change |(-Real.log (E_reg ε a x))|≤ -Real.log ε
  rw [abs_of_nonneg (neg_nonneg.mpr (Real.log_nonpos hp.le hx.2))]
  exact neg_le_neg (Real.log_le_log hε.1 hx.1)

private theorem E_reg_obj_mono {ε δ : ℝ} (hδ : δ∈Ioo (0:ℝ) 1) (hε : ε∈Ioo (0:ℝ) 1)
    (h : δ≤ε) {a : E_L2 μ} (ha : E_box a) : E_obj (E_reg ε a)≤E_obj (E_reg δ a) := by
  apply lintegral_mono_ae
  filter_upwards [ha,E_reg_ae ε a,E_reg_ae δ a,E_reg_bounds hδ ha,E_reg_bounds hε ha] with x hx he hd hb ha'
  have hposδ := hδ.1.trans_le hb.1
  have hposε := hε.1.trans_le ha'.1
  have hle : E_reg δ a x≤ E_reg ε a x := by rw [he,hd]; nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hx.2)]
  simpa [E_pen,not_le.mpr hposδ,not_le.mpr hposε] using
    ENNReal.ofReal_le_ofReal (neg_le_neg (Real.log_le_log hposδ hle))

private theorem E_reg_affine (ε s t : ℝ) (a b : E_L2 μ) (h : s+t=1) :
    E_reg ε (s • a+t • b)=s • E_reg ε a+t • E_reg ε b := by
  let e := Lp.const 2 μ (1:ℝ)
  change ε • e+(1-ε) • (s • a+t • b)=s • (ε • e+(1-ε) • a)+t • (ε • e+(1-ε) • b)
  simp only [smul_add,smul_smul]
  have he : (s*ε+t*ε) • e=ε • e := by
    rw [← add_mul,h,one_mul]
  rw [add_smul] at he
  rw [← he,mul_comm (1-ε) s,mul_comm (1-ε) t]
  abel

/-- 每次正则化均有极小点；其正则化函数满足原来的倒数约束。 -/
private theorem E_reg_min (I : Set (P_Set Ω)) (hI : I.Nonempty) {ε : ℝ} (hε : ε∈Ioo (0:ℝ) 1) :
    ∃ a∈E_C μ I,E_dual I (E_reg ε a) ∧
      ∀ b∈E_C μ I,E_obj (E_reg ε a)≤E_obj (E_reg ε b) := by
  let D := E_reg (μ:=μ) ε '' E_C μ I
  have hD : IsClosed D :=
    ((isClosedMap_add_left (ε • Lp.const 2 μ (1:ℝ))).comp
      (isClosedMap_smul_of_ne_zero (sub_ne_zero.mpr hε.2.ne')) ) _ isClosed_closure
  have hDv : Convex ℝ D := by
    rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ s t hs ht hst
    exact ⟨s • a+t • b,E_C_convex I ha hb hs ht hst,E_reg_affine ε s t a b hst⟩
  have hDb : ∀ a∈D,E_box a := by
    rintro _ ⟨a,ha,rfl⟩
    exact E_reg_box hε (E_C_box I a ha)
  obtain ⟨J,hJ⟩ := hI
  obtain ⟨_,⟨a,ha,rfl⟩,hmin⟩ := E_min_closedConvex D ⟨_,⟨_,E_indicator_mem I hJ,rfl⟩⟩ hD hDv hDb
  have hab := E_C_box I a ha
  have hb := E_reg_box hε hab
  have hfin := E_reg_fin hε hab
  have hpos := E_positive hfin
  refine ⟨a,ha,⟨(hb.and hpos).mono (fun x hx => ⟨hx.2,hx.1.2⟩),fun J hJ => ?_⟩,
    fun b hb => hmin _ ⟨b,hb,rfl⟩⟩
  let u := P_indicator μ 2 J
  have hu := E_indicator_mem (μ:=μ) I hJ
  have hr := E_min_ratio hb (E_reg_box hε (E_C_box I u hu)) hfin
    (fun t ht => hmin _ (hDv ⟨a,ha,rfl⟩ ⟨u,hu,rfl⟩ (sub_nonneg.mpr ht.2.le) ht.1.le (by ring)))
  rw [← lintegral_indicator J.2]
  refine (lintegral_mono_ae ?_).trans hr
  filter_upwards [hpos,(P_flag_memLp (μ:=μ) J 2).coeFn_toLp,E_reg_ae ε u,E_reg_bounds hε (E_C_box I u hu)]
    with x hxp hflag hre hub
  change u x=P_flag J x at hflag
  by_cases hx : x∈J.1
  · have he : E_reg ε u x=1 := by rw [hre,hflag]; simp [P_flag,hx]
    rw [indicator_of_mem hx,he,one_div,ENNReal.ofReal_inv_of_pos hxp]
  · rw [indicator_of_notMem hx]; exact zero_le

/-- 正则化极小值的单调极限若有限，原闭凸 hull 内确有有限值点。 -/
private theorem E_reg_limit_finite (I : Set (P_Set Ω)) (hI : I.Nonempty)
    (hB : sSup (E_obj '' {b : E_L2 μ | E_dual I b})≠∞) :
    ∃ a∈E_C μ I,E_obj a≠∞ := by
  let ε (n : ℕ) : ℝ := 1/((n:ℝ)+2)
  have hε (n : ℕ) : ε n∈Ioo (0:ℝ) 1 :=
    ⟨by unfold ε; positivity, (div_lt_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) n])⟩
  have hεhalf (n : ℕ) : ε n≤1/2 := by
    unfold ε
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  have hεanti : Antitone ε := fun n m hnm =>
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hnm 2)
  have hεlim : Tendsto ε atTop (𝓝 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).comp (tendsto_add_atTop_nat 1)
    convert h using 1; funext n; simp only [ε,Function.comp_apply,Nat.cast_add,Nat.cast_one]; ring
  choose a ha had hmin using fun n => E_reg_min (μ:=μ) I hI (hε n)
  let r (n : ℕ) := E_obj (E_reg (ε n) (a n))
  let B := sSup (E_obj '' {b : E_L2 μ | E_dual I b})
  have hrBound (n : ℕ) : r n≤B := le_sSup ⟨_,had n,rfl⟩
  have hrfin (n : ℕ) : r n≠∞ := ne_top_of_le_ne_top hB (hrBound n)
  have hrmono : Monotone r := fun n m hnm =>
    (hmin n (a m) (ha m)).trans (E_reg_obj_mono (hε m) (hε n) (hεanti hnm) (E_C_box I _ (ha m)))
  let l := ⨆ n,r n
  have hlfin : l≠∞ := ne_top_of_le_ne_top hB (iSup_le hrBound)
  have hrReal (n : ℕ) : (r n).toReal≤l.toReal := ENNReal.toReal_mono hlfin (le_iSup r n)
  have hrLim : Tendsto (fun n => (r n).toReal) atTop (𝓝 l.toReal) :=
    (ENNReal.tendsto_toReal hlfin).comp (tendsto_atTop_iSup hrmono)
  have hcauchy : CauchySeq a := Metric.cauchySeq_iff.mpr fun η hη => by
    obtain ⟨N,hN⟩ := (tendsto_order.mp hrLim).1 (l.toReal-η^2/32) (sub_lt_self _ (by positivity))
      |>.exists
    refine ⟨N,fun n hn m hm => ?_⟩
    let b := E_reg (ε N) (a n)
    let c := E_reg (ε N) (a m)
    have hf : E_obj b≠∞ := E_reg_fin (hε N) (E_C_box I _ (ha n))
    have hg : E_obj c≠∞ := E_reg_fin (hε N) (E_C_box I _ (ha m))
    have hnr : (E_obj b).toReal≤l.toReal := (ENNReal.toReal_mono (hrfin n)
      (E_reg_obj_mono (hε n) (hε N) (hεanti hn) (E_C_box I _ (ha n)))).trans (hrReal n)
    have hmr : (E_obj c).toReal≤l.toReal := (ENNReal.toReal_mono (hrfin m)
      (E_reg_obj_mono (hε m) (hε N) (hεanti hm) (E_C_box I _ (ha m)))).trans (hrReal m)
    obtain ⟨hmid,hgap⟩ := E_mid_gap (E_reg_box (hε N) (E_C_box I _ (ha n)))
      (E_reg_box (hε N) (E_C_box I _ (ha m))) hf hg
    have hmC : (1/2:ℝ) • a n+(1/2:ℝ) • a m∈E_C μ I :=
      E_C_convex I (ha n) (ha m) (by norm_num) (by norm_num) (by norm_num)
    have hlow := ENNReal.toReal_mono hmid (show r N≤ E_obj ((1/2:ℝ) • b+(1/2:ℝ) • c) from by
      change r N≤ E_obj ((1/2:ℝ) • E_reg (ε N) (a n)+(1/2:ℝ) • E_reg (ε N) (a m))
      rw [← E_reg_affine _ _ _ (a n) (a m) (by norm_num)]
      exact hmin N _ hmC)
    have hnorm : ‖b-c‖=(1-ε N)*‖a n-a m‖ := by
      have he : b-c=(1-ε N) • (a n-a m) := by dsimp [b,c,E_reg]; module
      rw [he,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr (hε N).2.le)]
    have hhalf : ‖a n-a m‖/2 ≤ ‖b-c‖ := by
      rw [hnorm]; nlinarith [mul_nonneg (norm_nonneg (a n-a m)) (sub_nonneg.mpr (hεhalf N))]
    rw [dist_eq_norm]
    by_contra! h
    have hsq : η^2/4≤‖b-c‖^2 := by nlinarith [norm_nonneg (b-c),norm_nonneg (a n-a m)]
    change (E_obj ((1/2:ℝ) • b+(1/2:ℝ) • c)).toReal+‖b-c‖^2/8 ≤
      ((E_obj b).toReal+(E_obj c).toReal)/2 at hgap
    linarith
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hxC : x∈E_C μ I := isClosed_closure.mem_of_tendsto hx (Eventually.of_forall ha)
  have ht : Tendsto (fun n => E_reg (ε n) (a n)) atTop (𝓝 x) := by
    have h := (hεlim.smul (tendsto_const_nhds (x:=Lp.const 2 μ (1:ℝ)))).add
      (((tendsto_const_nhds (x:=(1:ℝ))).sub hεlim).smul hx)
    simpa [E_reg] using h
  exact ⟨x,hxC,ne_top_of_le_ne_top hlfin (E_obj_liminf ht (tendsto_atTop_iSup hrmono))⟩

/-- 所有扩展实值（包括 ∞）上的完整原/对偶变分等式。 -/
theorem E_minmax (I : Set (P_Set Ω)) (hI : I.Nonempty) :
    ∃ a∈E_C μ I, E_obj a=sInf (E_obj '' E_C μ I) ∧
      E_obj a=sSup (E_obj '' {b : E_L2 μ | E_dual I b}) := by
  by_cases h : ∃ a∈E_C μ I,E_obj a≠∞
  · obtain ⟨a,ha,_,hm,_,hd,_⟩ := E_finite_optimum I h
    exact ⟨a,ha,hm,hd⟩
  · push Not at h
    obtain ⟨a,ha,_⟩ := E_min_exists (μ:=μ) I hI
    have hdual : sSup (E_obj '' {b : E_L2 μ | E_dual I b})=∞ := by
      by_contra hn
      obtain ⟨b,hb,hfin⟩ := E_reg_limit_finite I hI hn
      exact hfin (h b hb)
    refine ⟨a,ha,?_,(h a ha).trans hdual.symm⟩
    rw [h a ha]
    exact (top_le_iff.mp (le_sInf (by rintro _ ⟨b,hb,rfl⟩; rw [h b hb]))).symm


/-- 真实可数分布的混合：每个分量的指标均值在混合后至少保留其权重。 -/
private theorem E_mix (I : Set (P_Set Ω)) (f : ℕ → E_L2 μ)
    (hf : ∀ n,f n∈P_count μ 2 I) (q : ℕ → ℝ) (hq : ∀ n,0≤q n)
    (hqsum : ∑' n, ENNReal.ofReal (q n)=1) :
    ∃ b∈P_count μ 2 I, ∀ᵐ x ∂μ,∀ n,q n*f n x≤b x := by
  choose D hD hsingle hreal using hf
  let A := Σ n : ℕ,(D n).A
  let : Countable A := by
    let : ∀ n,Countable (D n).A := hD
    dsimp [A]; infer_instance
  let m : MeasurableSpace A := ⊤
  let : MeasurableSpace A := m
  let : MeasurableSingletonClass A := ⟨fun _ => trivial⟩
  let v (n : ℕ) : Measure A := ENNReal.ofReal (q n) •
    @Measure.map (D n).A A (D n).σ m (@Sigma.mk ℕ (fun j => (D j).A) n) (D n).law
  let ν := Measure.sum v
  have hm (n : ℕ) : @Measurable (D n).A A (D n).σ m (@Sigma.mk ℕ (fun j => (D j).A) n) := by
    let := (D n).σ
    let : Countable (D n).A := hD n
    let : MeasurableSingletonClass (D n).A := ⟨hsingle n⟩
    exact measurable_of_countable _
  let : IsProbabilityMeasure ν := ⟨by
    rw [Measure.sum_apply _ MeasurableSet.univ]
    have hv (n : ℕ) : v n Set.univ=ENNReal.ofReal (q n) := by
      simp only [v]
      rw [smul_apply,smul_eq_mul,Measure.map_apply (hm n) MeasurableSet.univ,preimage_univ,
        (D n).prob.measure_univ,mul_one]
    simp_rw [hv]
    exact hqsum⟩
  let J (i : A) := (D i.1).draw i.2
  have hE : MeasurableSet {ix : A×Ω | ix.2∈(J ix.1).1} := by
    have he : {ix : A×Ω | ix.2∈(J ix.1).1} = ⋃ i : A,{i} ×ˢ (J i).1 := by
      ext ix; simp only [mem_ofPred_eq,mem_iUnion,mem_prod,mem_singleton_iff]
      exact ⟨fun h => ⟨ix.1,rfl,h⟩,fun ⟨i,hi,h⟩ => hi.symm ▸ h⟩
    rw [he]
    exact MeasurableSet.iUnion fun i => (measurableSet_singleton i).prod (J i).2
  let u (ix : A×Ω) := P_flag (J ix.1) ix.2
  have hu : Measurable u := measurable_const.piecewise hE measurable_const
  have hb := P_mean_bounded (ν:=ν) hu (fun ix => P_flag_bound _ _)
  have hLp : MemLp (P_mean u ν) 2 μ := MemLp.of_bound (P_mean_meas hu).aestronglyMeasurable 1
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (hb x).1]; exact (hb x).2)
  let b := hLp.toLp (P_mean u ν)
  let G : P_Distribution I := ⟨A,m,ν,inferInstance,J,fun i => (D i.1).valid _,hE⟩
  refine ⟨b,⟨G,inferInstance,fun _ => trivial,hLp.coeFn_toLp⟩,?_⟩
  have hreal' (n : ℕ) : ∀ᵐ x ∂μ,f n x=
      @P_mean Ω (D n).A (D n).σ (fun ix => P_flag ((D n).draw ix.1) ix.2) (D n).law x := hreal n
  filter_upwards [hLp.coeFn_toLp,ae_all_iff.mpr hreal'] with x hx hfx
  intro n
  change b x=P_mean u ν x at hx
  rw [hx,hfx n]
  have hi : Integrable (fun i => u (i,x)) ν :=
    Integrable.of_bound (hu.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable 1
      (ae_of_all _ fun i => by rw [Real.norm_eq_abs,abs_of_nonneg (P_flag_bound (J i) x).1]; exact (P_flag_bound (J i) x).2)
  have h := integral_mono_measure (Measure.le_sum v n)
    (ae_of_all _ fun i => (P_flag_bound (J i) x).1) hi
  change _ ≤ P_mean u ν x at h
  have he : (∫ i,u (i,x) ∂v n)=q n*
      @P_mean Ω (D n).A (D n).σ (fun ix => P_flag ((D n).draw ix.1) ix.2) (D n).law x := by
    let := (D n).σ
    simp only [v]
    rw [integral_smul_measure,integral_map (f:=fun i : A => u (i,x)) (hm n).aemeasurable
      (hu.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable,
      ENNReal.toReal_ofReal (hq n),smul_eq_mul]
    rfl
  rwa [he] at h

/-- 从 L² 闭包取出相对误差集合测度任意小的有限组合。 -/
private theorem E_approx_bad (I : Set (P_Set Ω)) {a : E_L2 μ} (ha : a∈E_C μ I)
    (hfin : E_obj a≠∞) {ρ : ℝ} (hρ : 0<ρ) {d : ℝ≥0∞} (hd : 0<d) :
    ∃ f∈P_fin μ 2 I, μ {x | f x < (1-ρ)*a x}<d := by
  obtain ⟨F,hF,ht⟩ := mem_closure_iff_seq_limit.mp ha
  obtain ⟨k,_,hk⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  let B (n : ℕ) := {x | F (k n) x<(1-ρ)*a x}
  have hB (n : ℕ) : MeasurableSet (B n) :=
    measurableSet_lt (Lp.stronglyMeasurable (F (k n))).measurable (measurable_const.mul (Lp.stronglyMeasurable a).measurable)
  let T (n : ℕ) := ⋃ m≥n,B m
  have hT (n : ℕ) : MeasurableSet (T n) := MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun _ => hB m
  have hAnti : Antitone T := fun n m hnm => by
    intro x hx
    simp only [T,mem_iUnion] at hx ⊢
    obtain ⟨j,hj,hx⟩ := hx
    exact ⟨j,hnm.trans hj,hx⟩
  have hzero : μ (⋂ n,T n)=0 := by
    have ht : ∀ᵐ x ∂μ,x∉⋂ n,T n := by
      filter_upwards [hk,E_positive hfin] with x hx hp
      have hlt : (1-ρ)*a x<a x := by nlinarith
      obtain ⟨N,hN⟩ := eventually_atTop.mp ((tendsto_order.mp hx).1 _ hlt)
      intro hz
      have hzN : x∈T N := mem_iInter.mp hz N
      simp only [T,mem_iUnion] at hzN
      obtain ⟨j,hj,hj'⟩ := hzN
      exact (not_lt_of_ge (hN j hj).le) hj'
    simpa only [ae_iff,not_not,Set.ofPred_mem_eq] using ht
  have hlim := tendsto_measure_iInter_atTop (μ:=μ) (fun n => (hT n).nullMeasurableSet)
    hAnti ⟨0,measure_ne_top μ _⟩
  rw [hzero] at hlim
  obtain ⟨n,hn⟩ := ((tendsto_order.mp hlim).2 d hd).exists
  exact ⟨F (k n),hF _,lt_of_le_of_lt (measure_mono (by
    intro x hx; exact mem_iUnion.mpr ⟨n,mem_iUnion.mpr ⟨le_rfl,hx⟩⟩)) hn⟩

private theorem E_geo_sum : ∑' n : ℕ, ENNReal.ofReal ((1/2:ℝ)^(n+1))=1 := by
  have hs := (summable_geometric_of_lt_one (by norm_num : 0≤(1/2:ℝ)) (by norm_num : (1/2:ℝ)<1)).mul_left (1/2)
  have he (n : ℕ) : (1/2:ℝ)^(n+1) = (1/2)* (1/2)^n := by rw [pow_succ,mul_comm]
  simp_rw [he]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs,tsum_mul_left,
    tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

/-- 原稿上界：由第一命中层控制几何混合的额外熵，真实可数分布可任意逼近。 -/
theorem E_count_approx (I : Set (P_Set Ω)) {a : E_L2 μ} (ha : a∈E_C μ I)
    (hfin : E_obj a≠∞) {e : ℝ} (he : 0<e) :
    ∃ b∈P_count μ 2 I,E_obj b≤E_obj a+ENNReal.ofReal e := by
  let ρ := 1-Real.exp (-e/4)
  have hρ : ρ∈Ioo (0:ℝ) 1 := ⟨sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)),
    sub_lt_self 1 (Real.exp_pos _)⟩
  have hlog : -Real.log (1-ρ)=e/4 := by
    rw [show 1-ρ=Real.exp (-e/4) by dsimp [ρ]; ring,Real.log_exp,neg_div,neg_neg]
  let C := -Real.log ρ+Real.log 2
  have hC : 0<C := add_pos_of_nonneg_of_pos (neg_nonneg.mpr (Real.log_nonpos hρ.1.le hρ.2.le))
    (Real.log_pos (by norm_num))
  let η := e/(2*C)
  have hη : 0<η := div_pos he (by positivity)
  let q : ℕ→ℝ := fun n => match n with | 0 => 1-ρ | n+1 => ρ*(1/2)^(n+1)
  have hq (n : ℕ) : 0<q n := by
    cases n with
    | zero => exact sub_pos.mpr hρ.2
    | succ k => exact mul_pos hρ.1 (by positivity)
  have hsum : ∑' n, ENNReal.ofReal (q n)=1 := by
    rw [tsum_eq_zero_add' CompleteLattice.summable]
    simp only [q,ENNReal.ofReal_mul hρ.1.le,ENNReal.tsum_mul_left,E_geo_sum,mul_one]
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr hρ.2.le) hρ.1.le]
    simp
  choose f hf hbad using fun n : ℕ => E_approx_bad I ha hfin hρ.1
    (d:=ENNReal.ofReal (η*((1/2:ℝ)^(n+1)))) (ENNReal.ofReal_pos.mpr (by positivity))
  obtain ⟨b,hb,hdom⟩ := E_mix I f (fun n => P_fin_sub_count I (hf n)) q (fun n => (hq n).le) hsum
  have hbC : b∈E_C μ I := by
    rw [E_C,(P_closures_equal (p:=2) (μ:=μ) (by norm_num) I).1]
    exact subset_closure hb
  let B (n : ℕ) := {x | f n x < (1-ρ)*a x}
  have hB (n : ℕ) : MeasurableSet (B n) :=
    measurableSet_lt (Lp.stronglyMeasurable (f n)).measurable (measurable_const.mul (Lp.stronglyMeasurable a).measurable)
  let V (n : ℕ) (x : Ω) : ℝ≥0∞ := (B n).indicator (fun _ => 1) x
  let W (x : Ω) := ∑' n,V n x
  have hV (n : ℕ) : Measurable (V n) := measurable_const.indicator (hB n)
  have hW : Measurable W := Measurable.tsum hV
  have hWint : ∫⁻ x,W x ∂μ≤ENNReal.ofReal η := by
    rw [show (∫⁻ x,W x ∂μ)=∑' n,∫⁻ x,V n x ∂μ from lintegral_tsum fun n => (hV n).aemeasurable]
    simp_rw [V,lintegral_indicator (hB _),lintegral_const,one_mul,Measure.restrict_apply MeasurableSet.univ,univ_inter]
    calc
      _ ≤ ∑' n,ENNReal.ofReal (η*((1/2:ℝ)^(n+1))) := tsum_le_tsum fun n => (hbad n).le
      _ = _ := by simp_rw [ENNReal.ofReal_mul hη.le,ENNReal.tsum_mul_left,E_geo_sum,mul_one]
  have hpt : ∀ᵐ x ∂μ,E_pen (b x)≤ E_pen (a x)+ENNReal.ofReal (e/2)+ENNReal.ofReal C*W x := by
    filter_upwards [hdom,E_positive hfin,E_C_box I a ha,E_C_box I b hbC,
      ae_lt_top hW (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hWint)] with x hd hp hax hbx hw
    have hgoal : ∃ n,x∉B n := by
      by_contra! hall
      have hge (n : ℕ) : (n:ℝ≥0∞)≤W x := by
        calc
          _ = ∑ i∈Finset.range n,V i x := by simp [V,hall]
          _ ≤ _ := sum_le_tsum _
      have htop : W x=∞ := by
        exact top_unique (by rw [← ENNReal.iSup_natCast]; exact iSup_le hge)
      exact hw.ne htop
    let n := Nat.find hgoal
    have hn : x∉B n := Nat.find_spec hgoal
    have hbad' (i : ℕ) (hi : i<n) : x∈B i := by
      by_contra hn'; exact (Nat.find_min' hgoal hn').not_gt hi
    have hWn : (n:ℝ≥0∞)≤W x := by
      calc
        _ = ∑ i∈Finset.range n,V i x := by
          symm
          exact (Finset.sum_congr rfl (fun i hi => indicator_of_mem (hbad' i (Finset.mem_range.mp hi)) _)).trans (by simp)
        _ ≤ _ := sum_le_tsum _
    have hfa : (1-ρ)*a x≤f n x := le_of_not_gt hn
    have hlow : q n*((1-ρ)*a x)≤ b x := (mul_le_mul_of_nonneg_left hfa (hq n).le).trans (hd n)
    have hpos : 0<b x := lt_of_lt_of_le (mul_pos (hq n) (mul_pos (sub_pos.mpr hρ.2) hp)) hlow
    have hln : -Real.log (b x)≤ -Real.log (q n)-Real.log (1-ρ)-Real.log (a x) := by
      have h := Real.log_le_log (mul_pos (hq n) (mul_pos (sub_pos.mpr hρ.2) hp)) hlow
      rw [Real.log_mul (hq n).ne' (mul_pos (sub_pos.mpr hρ.2) hp).ne',
        Real.log_mul (sub_pos.mpr hρ.2).ne' hp.ne'] at h
      linarith
    have hqlog : -Real.log (q n)-Real.log (1-ρ)≤ e/2+(n:ℝ)*C := by
      cases n with
      | zero => simp [q]; linarith
      | succ k =>
        simp only [q,Real.log_mul hρ.1.ne' (by positivity : (1/2:ℝ)^(k+1)≠0),
          Real.log_pow,Real.log_div (by norm_num : (1:ℝ)≠0) (by norm_num : (2:ℝ)≠0),Real.log_one,
          zero_sub,Nat.cast_add,Nat.cast_one]
        have hr := neg_nonneg.mpr (Real.log_nonpos hρ.1.le hρ.2.le)
        have hk := Nat.cast_nonneg (α:=ℝ) k
        dsimp [C]
        linarith [mul_nonneg hr hk]
    simp only [E_pen,not_le.mpr hpos,not_le.mpr hp,ite_false]
    calc
      _ ≤ ENNReal.ofReal (-Real.log (a x)+e/2+(n:ℝ)*C) :=
        ENNReal.ofReal_le_ofReal (by linarith)
      _ = ENNReal.ofReal (-Real.log (a x))+ENNReal.ofReal (e/2)+ENNReal.ofReal C*(n:ℝ≥0∞) := by
        rw [ENNReal.ofReal_add (add_nonneg (neg_nonneg.mpr (Real.log_nonpos hp.le hax.2)) (by positivity))
          (mul_nonneg (Nat.cast_nonneg n) hC.le),
          ENNReal.ofReal_add (neg_nonneg.mpr (Real.log_nonpos hp.le hax.2)) (by positivity),
          mul_comm (n:ℝ) C,ENNReal.ofReal_mul hC.le,ENNReal.ofReal_natCast]
      _ ≤ _ := by gcongr
  refine ⟨b,hb,(lintegral_mono_ae hpt).trans ?_⟩
  have hme : Measurable (fun x => E_pen (a x)) := E_pen_meas.comp (Lp.stronglyMeasurable a).measurable
  rw [lintegral_add_left (f:=fun x => E_pen (a x)+ENNReal.ofReal (e/2)) (hme.add measurable_const),
    lintegral_add_left hme,
    lintegral_const,measure_univ,mul_one,lintegral_const_mul _ hW]
  calc
    _ ≤ E_obj a+ENNReal.ofReal (e/2)+ENNReal.ofReal C*ENNReal.ofReal η := by
      unfold E_obj
      gcongr
    _ = _ := by
      rw [← ENNReal.ofReal_mul hC.le,add_assoc,← ENNReal.ofReal_add (by positivity) (mul_nonneg hC.le hη.le)]
      congr 2
      dsimp [η]; field_simp; ring

/-- 可数混合的下确界等于闭凸原极小值及对偶上确界（含 ∞）。 -/
theorem E_count_minmax (I : Set (P_Set Ω)) (hI : I.Nonempty) :
    sInf (E_obj '' P_count μ 2 I)=sSup (E_obj '' {b : E_L2 μ | E_dual I b}) := by
  obtain ⟨a,ha,hl,hr⟩ := E_minmax (μ:=μ) I hI
  rw [← hr]
  apply le_antisymm
  swap
  · rw [hl]; apply le_sInf; rintro _ ⟨b,hb,rfl⟩; apply sInf_le; refine ⟨b,?_,rfl⟩
    rw [E_C,(P_closures_equal (p:=2) (μ:=μ) (by norm_num) I).1]; exact subset_closure hb
  by_cases hfin : E_obj a=∞
  · rw [hfin]; exact le_top
  by_contra! h
  obtain ⟨r,hr₀,hr₁,hr₂⟩ := ENNReal.lt_iff_exists_real_btwn.mp h
  have hgap : 0<r-(E_obj a).toReal := by
    have := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hr₁
    rw [ENNReal.toReal_ofReal hr₀] at this
    linarith
  obtain ⟨b,hb,hba⟩ := E_count_approx I ha hfin hgap
  have hle := (sInf_le (s:=E_obj '' P_count μ 2 I) ⟨b,hb,rfl⟩).trans hba
  have hh : (E_obj a).toReal+(r-(E_obj a).toReal)=r := by ring
  have heq : E_obj a+ENNReal.ofReal (r-(E_obj a).toReal)=ENNReal.ofReal r := by
    conv_lhs => enter [1]; rw [← ENNReal.ofReal_toReal hfin]
    rw [← ENNReal.ofReal_add ENNReal.toReal_nonneg hgap.le,hh]
  rw [heq] at hle
  exact hr₂.not_ge hle


/-- 全分布和可数分布的最优熵相同（包括 ∞）。 -/
theorem E_full_minmax (I : Set (P_Set Ω)) (hI : I.Nonempty) :
    sInf (E_obj '' P_full μ 2 I)=sInf (E_obj '' P_count μ 2 I) := by
  refine le_antisymm (sInf_le_sInf ?_) ?_
  · rintro _ ⟨b,⟨D,_,_,hD⟩,rfl⟩
    exact ⟨b,⟨D,hD⟩,rfl⟩
  rw [E_count_minmax I hI]
  obtain ⟨a,_,hl,hr⟩ := E_minmax (μ:=μ) I hI
  rw [← hr,hl]
  apply sInf_le_sInf
  rintro _ ⟨b,hb,rfl⟩
  refine ⟨b,?_ ,rfl⟩
  rw [E_C,(P_closures_equal (p:=2) (μ:=μ) (by norm_num) I).1,
    (P_closures_equal (p:=2) (μ:=μ) (by norm_num) I).2]
  exact subset_closure hb

end EntropyVariational
