module
public import Mathlib.Probability.Moments.Variance
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.Indicator
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Tactic
@[expose] public section
namespace PackingClosures
open Set Filter MeasureTheory ProbabilityTheory Finset TopologicalSpace Function
open scoped Topology ENNReal ProbabilityTheory InnerProductSpace Classical

variable {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
variable {μ : Measure Ω} {ν : Measure Z} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

noncomputable def P_mean (u : Z × Ω → ℝ) (ν : Measure Z) (x : Ω) : ℝ :=
  ∫ z, u (z,x) ∂ν

noncomputable def P_sample (u : Z × Ω → ℝ) {n : ℕ} (t : Fin n → Z) (x : Ω) : ℝ :=
  (n:ℝ)⁻¹ * ∑ i, u (t i,x)

private theorem P_bounded_int {A : Type*} [MeasurableSpace A] {η : Measure A} [IsFiniteMeasure η]
    {f : A → ℝ} (hm : Measurable f) (hb : ∀ a,f a∈Set.Icc (0:ℝ) 1) : Integrable f η :=
  Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun a => by
    rw [Real.norm_eq_abs,abs_of_nonneg (hb a).1]; exact (hb a).2)

theorem P_mean_meas {u : Z × Ω → ℝ} (hu : Measurable u) :
    Measurable (P_mean u ν) :=
  hu.stronglyMeasurable.integral_prod_left'.measurable

theorem P_mean_bounded {u : Z × Ω → ℝ} (hu : Measurable u) (hb : ∀ zx,u zx∈Icc (0:ℝ) 1)
    (x : Ω) : P_mean u ν x∈Icc (0:ℝ) 1 := by
  change (∫ z,u (z,x) ∂ν)∈Icc (0:ℝ) 1
  have hi : Integrable (fun z => u (z,x)) ν := P_bounded_int (hu.comp (by fun_prop)) fun z => hb (z,x)
  exact ⟨integral_nonneg (fun z => (hb (z,x)).1),by
    simpa using integral_mono hi (integrable_const (1:ℝ)) (fun z => (hb (z,x)).2)⟩

theorem P_sample_meas {u : Z × Ω → ℝ} (hu : Measurable u) {n : ℕ} (t : Fin n → Z) :
    Measurable (P_sample u t) :=
  measurable_const.mul (Finset.measurable_sum _ fun i _ => hu.comp (by fun_prop))

private theorem P_sample_joint_meas {u : Z × Ω → ℝ} (hu : Measurable u) (n : ℕ) :
    Measurable (fun p : (Fin n → Z) × Ω => P_sample u p.1 p.2) :=
  measurable_const.mul (Finset.measurable_sum _ fun i _ => hu.comp (by fun_prop))

omit [MeasurableSpace Ω] [MeasurableSpace Z] in
theorem P_sample_bounded {u : Z × Ω → ℝ} (hb : ∀ zx,u zx∈Icc (0:ℝ) 1)
    {n : ℕ} (t : Fin n → Z) (x : Ω) : P_sample u t x∈Icc (0:ℝ) 1 := by
  refine ⟨mul_nonneg (by positivity) (sum_nonneg fun i _ => (hb (t i,x)).1),?_⟩
  unfold P_sample
  by_cases h : n=0
  · simp [h]
  · have hsum : (∑ i, u (t i,x))≤(n:ℝ) := by
      simpa using (sum_le_sum fun i _ => (hb (t i,x)).2 : (∑ i, u (t i,x))≤∑ i,(1:ℝ))
    calc
      _ ≤ (n:ℝ)⁻¹*(n:ℝ) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 1 := inv_mul_cancel₀ (by exact_mod_cast h)

/-- 独立样本均值的积分均方误差为原方差除以样本数。 -/
private theorem P_fixed_error {u : Z × Ω → ℝ} (hu : Measurable u) (hb : ∀ zx,u zx∈Icc (0:ℝ) 1)
    {n : ℕ} (hn : 0<n) (x : Ω) :
    ∫ t, (P_sample u (n:=n) t x-P_mean u ν x)^2 ∂Measure.pi (fun _ : Fin n => ν) ≤ 1/(4*(n:ℝ)) := by
  let η : Measure (Fin n→Z) := Measure.pi (fun _ : Fin n => ν)
  let f (z : Z) := u (z,x)
  let V (t : Fin n → Z) := P_sample u t x
  have hm : Measurable f := hu.comp (by fun_prop)
  have hf (z : Z) : f z∈Icc (0:ℝ) 1 := hb _
  have hi : Integrable f ν := P_bounded_int hm hf
  have hLp : MemLp f 2 ν := MemLp.of_bound hm.aestronglyMeasurable 1
    (ae_of_all _ fun z => by rw [Real.norm_eq_abs,abs_of_nonneg (hf z).1]; exact (hf z).2)
  have hV : Measurable V := measurable_const.mul (Finset.measurable_sum _ fun i _ =>
    hm.comp (measurable_pi_apply i))
  have he (i : Fin n) : (∫ t : Fin n→Z, f (t i) ∂η) = ∫ z,f z ∂ν := by
    have h := measurePreserving_eval (fun _ : Fin n => ν) i
    rw [← h.map_eq,integral_map h.measurable.aemeasurable hm.stronglyMeasurable.aestronglyMeasurable]
  have hmean : ∫ t,V t ∂η = P_mean u ν x := by
    change (∫ t, (n:ℝ)⁻¹*∑ i,f (t i) ∂η) = ∫ z,f z ∂ν
    rw [integral_const_mul,integral_finsetSum (μ:=η) (f:=fun i (t : Fin n→Z) => f (t i)) univ (fun i _ => (measurePreserving_eval (fun _ : Fin n => ν) i).integrable_comp_of_integrable hi)]
    simp only [he,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp
  change ∫ t, (V t-P_mean u ν x)^2 ∂η ≤ _
  rw [← hmean,← variance_eq_integral hV.aemeasurable]
  have hvar : Var[f;ν]≤1/4 := by
    have hv := variance_le_sub_mul_sub (ae_of_all ν hf) hm.aemeasurable
    nlinarith [sq_nonneg ((∫ z,f z ∂ν)-1/2)]
  change Var[(fun t => (n:ℝ)⁻¹*∑ i,f (t i));η]≤_
  rw [variance_const_mul]
  have heq : (fun t : Fin n→Z => ∑ i,f (t i)) = ∑ i,fun t => f (t i) := by
    funext t; simp only [Finset.sum_apply]
  rw [heq,variance_sum_pi (fun _ : Fin n => hLp)]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  calc
    _ ≤ (n:ℝ)⁻¹^2*((n:ℝ)*(1/4)) := by gcongr
    _ = _ := by field_simp

/-- 任意大小的非空有限独立样本中，可选一个实际样本列达到均方逼近。 -/
theorem P_empirical {u : Z × Ω → ℝ} (hu : Measurable u) (hb : ∀ zx,u zx∈Icc (0:ℝ) 1)
    {n : ℕ} (hn : 0<n) :
    ∃ t : Fin n → Z, (∫ x,(P_sample u t x-P_mean u ν x)^2 ∂μ) < 1/(n:ℝ) := by
  let η : Measure (Fin n→Z) := Measure.pi (fun _ : Fin n => ν)
  let G (p : (Fin n→Z) × Ω) := (P_sample u p.1 p.2-P_mean u ν p.2)^2
  have hG : Measurable G := ((P_sample_joint_meas hu n).sub ((P_mean_meas (ν:=ν) hu).comp measurable_snd)).pow_const _
  have hGb (p) : G p∈Icc (0:ℝ) 1 := by
    have h₁ := P_sample_bounded hb p.1 p.2
    have h₂ := P_mean_bounded (ν:=ν) hu hb p.2
    refine ⟨sq_nonneg _,?_⟩
    dsimp [G]
    exact (sq_le_one_iff_abs_le_one _).mpr (abs_le.mpr ⟨by linarith [h₁.1,h₂.2],by linarith [h₁.2,h₂.1]⟩)
  have hGi : Integrable G (η.prod μ) := P_bounded_int hG hGb
  have hswap : (∫ t,∫ x,G (t,x) ∂μ ∂η) = ∫ x,∫ t,G (t,x) ∂η ∂μ :=
    integral_integral_swap hGi
  have hupper : (∫ t,∫ x,G (t,x) ∂μ ∂η) ≤ 1/(4*(n:ℝ)) := by
    rw [hswap]
    calc
      _ ≤ ∫ _ : Ω, 1/(4*(n:ℝ)) ∂μ := integral_mono hGi.integral_prod_right (integrable_const _)
        (fun x => P_fixed_error hu hb hn x)
      _ = _ := by simp
  by_contra! hall
  have hlow : 1/(n:ℝ)≤ ∫ t,∫ x,G (t,x) ∂μ ∂η := by
    simpa using integral_mono (integrable_const (1/(n:ℝ))) hGi.integral_prod_left hall
  have hp : 0<(n:ℝ) := by exact_mod_cast hn
  have h := hlow.trans hupper
  rw [div_le_div_iff₀ hp (by positivity)] at h
  linarith

/-- 同一列经验均值在每个有限 L^p 中收敛；不要求参数空间可分。 -/
theorem P_empirical_allLp {u : Z × Ω → ℝ} (hu : Measurable u) (hb : ∀ zx,u zx∈Icc (0:ℝ) 1) :
    ∃ t : ∀ n : ℕ, Fin (n+1) → Z,
      ∀ p : ℝ≥0∞, 1≤p → p≠∞ →
        Tendsto (fun n => eLpNorm (P_sample u (t n)-P_mean u ν) p μ) atTop (𝓝 0) := by
  choose t ht using fun n : ℕ => P_empirical (μ:=μ) (ν:=ν) hu hb (n:=n+1) (by omega)
  let F (n : ℕ) := P_sample u (t n)
  let a := P_mean u ν
  have hm (n : ℕ) : Measurable (F n) := P_sample_meas hu _
  have ha : Measurable a := P_mean_meas hu
  have hFb (n : ℕ) (x : Ω) : F n x∈Icc (0:ℝ) 1 := P_sample_bounded hb _ _
  have hab (x : Ω) : a x∈Icc (0:ℝ) 1 := P_mean_bounded hu hb x
  have hF (p : ℝ≥0∞) (n : ℕ) : MemLp (F n) p μ := MemLp.of_bound (hm n).aestronglyMeasurable 1
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (hFb n x).1]; exact (hFb n x).2)
  have hA (p : ℝ≥0∞) : MemLp a p μ := MemLp.of_bound ha.aestronglyMeasurable 1
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (hab x).1]; exact (hab x).2)
  let g (n : ℕ) := ((hF 2 n).sub (hA 2)).toLp (F n-a)
  have hsq (n : ℕ) : ‖g n‖^2 ≤ 1/((n:ℝ)+1) := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    have he : (∫ x,⟪g n x,g n x⟫_ℝ ∂μ) = ∫ x,(F n x-a x)^2 ∂μ := by
      apply integral_congr_ae
      filter_upwards [((hF 2 n).sub (hA 2)).coeFn_toLp] with x hx
      change g n x=F n x-a x at hx
      rw [hx,Real.inner_apply,pow_two]
    rw [he]
    exact (by simpa only [F,a,Nat.cast_add,Nat.cast_one] using (ht n).le)
  have hst : Tendsto (fun n => ‖g n‖^2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tendsto_one_div_add_atTop_nhds_zero_nat
      (fun n => sq_nonneg _) hsq
  have hgt : Tendsto (fun n => ‖g n‖) atTop (𝓝 0) := by
    simpa [Function.comp_def,Real.sqrt_sq_eq_abs] using Real.continuous_sqrt.continuousAt.tendsto.comp hst
  have h2 : Tendsto (fun n => eLpNorm (F n-a) 2 μ) atTop (𝓝 0) := by
    have he (n : ℕ) : ENNReal.ofReal ‖g n‖=eLpNorm (F n-a) 2 μ := by
      rw [ofReal_norm]; exact Lp.eNorm_toLp _
    simpa only [Function.comp_def,he,ENNReal.ofReal_zero] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp hgt
  have hi := tendstoInMeasure_of_tendsto_eLpNorm (p:=2) (by norm_num) h2
  refine ⟨t,fun p hp hp' => ?_⟩
  have hUI : UnifIntegrable F p μ :=
    (unifIntegrable_const (ι:=ℕ) hp hp' (memLp_const (1:ℝ))).ae_mono
      (fun n => (hm n).aestronglyMeasurable)
      (fun n => ae_of_all _ fun x => by
        simp only [← ofReal_norm,Real.norm_eq_abs,abs_of_nonneg (hFb n x).1,abs_one]
        exact ENNReal.ofReal_le_ofReal (hFb n x).2)
  exact tendsto_Lp_finite_of_tendstoInMeasure hp hp' (fun n => (hm n).aestronglyMeasurable) (hA p) hUI hi


/-- 集合系统的实际可测成员及其 Lp 指标。 -/
abbrev P_Set (Ω : Type*) [MeasurableSpace Ω] := {J : Set Ω // MeasurableSet J}

noncomputable def P_flag (J : P_Set Ω) (x : Ω) : ℝ := if x∈J.1 then 1 else 0

theorem P_flag_meas (J : P_Set Ω) : Measurable (P_flag J) :=
  measurable_const.piecewise J.2 measurable_const

theorem P_flag_bound (J : P_Set Ω) (x : Ω) : P_flag J x∈Icc (0:ℝ) 1 := by
  unfold P_flag; split <;> simp

theorem P_flag_memLp (J : P_Set Ω) (p : ℝ≥0∞) : MemLp (P_flag J) p μ :=
  MemLp.of_bound (P_flag_meas J).aestronglyMeasurable 1 (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs,abs_of_nonneg (P_flag_bound J x).1]; exact (P_flag_bound J x).2)

noncomputable def P_indicator (μ : Measure Ω) [IsProbabilityMeasure μ] (p : ℝ≥0∞) (J : P_Set Ω) : Lp ℝ p μ :=
  (P_flag_memLp J p).toLp (P_flag J)

noncomputable def P_fin (μ : Measure Ω) [IsProbabilityMeasure μ] (p : ℝ≥0∞) [Fact (1≤p)] (I : Set (P_Set Ω)) :
    Set (Lp ℝ p μ) := convexHull ℝ (P_indicator μ p '' I)

/-- 任意兼容概率分布（任意参数类型，不预设可分性）的平均指标属于有限 packing 集的闭包。 -/
theorem P_full_in_closure {p : ℝ≥0∞} [Fact (1≤p)] (hp : p≠∞) (I : Set (P_Set Ω))
    (J : Z → P_Set Ω) (hJ : ∀ z,J z∈I) (hE : MeasurableSet {zx : Z×Ω | zx.2∈(J zx.1).1})
    (b : Lp ℝ p μ) (hb : ⇑b =ᵐ[μ] P_mean (fun zx => P_flag (J zx.1) zx.2) ν) :
    b∈closure (P_fin μ p I) := by
  let u (zx : Z×Ω) := P_flag (J zx.1) zx.2
  have hu : Measurable u := measurable_const.piecewise hE measurable_const
  obtain ⟨t,ht⟩ := P_empirical_allLp (μ:=μ) (ν:=ν) hu (fun zx => P_flag_bound _ _)
  let F (n : ℕ) : Lp ℝ p μ := (((n:ℝ)+1)⁻¹) • ∑ i : Fin (n+1),P_indicator μ p (J (t n i))
  have hF (n : ℕ) : F n∈P_fin μ p I := by
    unfold P_fin
    apply mem_convexHull_of_exists_fintype (fun _ : Fin (n+1) => ((n:ℝ)+1)⁻¹)
      (fun i => P_indicator μ p (J (t n i))) (fun _ => by positivity)
    · simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
      exact mul_inv_cancel₀ (by positivity)
    · exact fun i => ⟨J (t n i),hJ _,rfl⟩
    · simp [F,smul_sum]
  have hco (n : ℕ) : (F n : Ω → ℝ)=ᵐ[μ] P_sample u (t n) := by
    filter_upwards [Lp.coeFn_smul (((n:ℝ)+1)⁻¹) (∑ i : Fin (n+1),P_indicator μ p (J (t n i))),
      Lp.coeFn_finsetSum univ (fun i : Fin (n+1) => P_indicator μ p (J (t n i))),
      ae_all_iff.mpr fun i : Fin (n+1) => (P_flag_memLp (μ:=μ) (J (t n i)) p).coeFn_toLp] with x h₁ h₂ h₃
    change ((((n:ℝ)+1)⁻¹) • ∑ i : Fin (n+1),P_indicator μ p (J (t n i))) x = _
    rw [h₁,Pi.smul_apply,h₂,Finset.sum_apply]
    have he (i : Fin (n+1)) : P_indicator μ p (J (t n i)) x = u (t n i,x) := h₃ i
    simp only [P_sample,Nat.cast_add,Nat.cast_one,he,smul_eq_mul]
  refine mem_closure_of_tendsto (b:=atTop) ?_ (Eventually.of_forall hF)
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm' F b).mpr
  have he (n : ℕ) : eLpNorm (⇑(F n)-⇑b) p μ = eLpNorm (P_sample u (t n)-P_mean u ν) p μ :=
    eLpNorm_congr_ae ((hco n).sub hb)
  simpa only [he] using ht p Fact.out hp

/-- 兼容分布：抽取集合以及在样本、点上联合可测的隶属关系。
有限和可数分布就是离散参数空间的特殊情况。 -/
structure P_Distribution (I : Set (P_Set Ω)) where
  A : Type
  σ : MeasurableSpace A
  law : @Measure A σ
  prob : @IsProbabilityMeasure A σ law
  draw : A → P_Set Ω
  valid : ∀ i,draw i∈I
  event : letI := σ; MeasurableSet {ix : A×Ω | ix.2∈(draw ix.1).1}

def P_Distribution.realizes {I : Set (P_Set Ω)} (D : P_Distribution I) {p : ℝ≥0∞}
    (b : Lp ℝ p μ) : Prop :=
  letI := D.σ
  ⇑b =ᵐ[μ] P_mean (fun ix => P_flag (D.draw ix.1) ix.2) D.law

def P_count (μ : Measure Ω) (p : ℝ≥0∞) (I : Set (P_Set Ω)) : Set (Lp ℝ p μ) :=
  {b | ∃ D : P_Distribution I, Countable D.A ∧ (∀ i : D.A, @MeasurableSet D.A D.σ {i}) ∧ D.realizes b}

def P_full (μ : Measure Ω) (p : ℝ≥0∞) (I : Set (P_Set Ω)) : Set (Lp ℝ p μ) :=
  {b | ∃ D : P_Distribution I, D.realizes b}

omit [IsProbabilityMeasure μ] in
private theorem P_count_sub_full (p : ℝ≥0∞) (I : Set (P_Set Ω)) : P_count μ p I ⊆ P_full μ p I :=
  fun _ ⟨D,_,_,h⟩ => ⟨D,h⟩

private theorem P_full_sub_closure {p : ℝ≥0∞} [Fact (1≤p)] (hp : p≠∞) (I : Set (P_Set Ω)) :
    P_full μ p I ⊆ closure (P_fin μ p I) := by
  rintro b ⟨D,hD⟩
  let := D.σ
  let := D.prob
  exact P_full_in_closure (ν:=D.law) hp I D.draw D.valid D.event b hD


/-- 任意有限凸组合自己的离散权重概率分布，不借助抽象存在公理。 -/
private theorem P_fin_sub_count {p : ℝ≥0∞} [Fact (1≤p)] (I : Set (P_Set Ω)) :
    P_fin μ p I ⊆ P_count μ p I := by
  intro b hb
  unfold P_fin at hb
  obtain ⟨A,_,w,z,hw,hw₁,hz,hb⟩ := mem_convexHull_iff_exists_fintype.mp hb
  choose J hJ hJ' using hz
  let m : MeasurableSpace A := ⊤
  let : MeasurableSpace A := m
  let : MeasurableSingletonClass A := ⟨fun _ => trivial⟩
  let η : Measure A := ∑ i, ENNReal.ofReal (w i) • Measure.dirac i
  have hη : IsProbabilityMeasure η := ⟨by
    simp only [η,FunLike.coe_sum,Finset.sum_apply,smul_apply,measure_univ,smul_eq_mul,mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hw i),hw₁,ENNReal.ofReal_one]⟩
  have hE : MeasurableSet {ix : A×Ω | ix.2∈(J ix.1).1} := by
    have he : {ix : A×Ω | ix.2∈(J ix.1).1} = ⋃ i : A,{i} ×ˢ (J i).1 := by
      ext ix; simp only [mem_ofPred_eq,mem_iUnion,mem_prod,mem_singleton_iff]
      exact ⟨fun h => ⟨ix.1,rfl,h⟩,fun ⟨i,hi,h⟩ => hi.symm ▸ h⟩
    rw [he]
    exact MeasurableSet.iUnion fun i => (measurableSet_singleton i).prod (J i).2
  let D : P_Distribution I := ⟨A,m,η,hη,J,hJ,hE⟩
  refine ⟨D,inferInstance,fun _ => trivial,?_⟩
  have hmean (x : Ω) : P_mean (fun ix => P_flag (J ix.1) ix.2) η x =
      ∑ i,w i * P_flag (J i) x := by
    unfold P_mean η
    rw [integral_finsetSum_measure (fun i _ => (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)]
    simp [ENNReal.toReal_ofReal,hw,smul_eq_mul]
  change (⇑b : Ω→ℝ)=ᵐ[μ] P_mean (fun ix => P_flag (J ix.1) ix.2) η
  have hb' : (∑ i,w i • P_indicator μ p (J i))=b := by
    simp only [hJ']; exact hb
  rw [← hb']
  filter_upwards [Lp.coeFn_finsetSum univ (fun i => w i • P_indicator μ p (J i)),
    ae_all_iff.mpr (fun i => Lp.coeFn_smul (w i) (P_indicator μ p (J i))),
    ae_all_iff.mpr fun i => (P_flag_memLp (μ:=μ) (J i) p).coeFn_toLp] with x h₁ h₂ h₃
  rw [h₁,Finset.sum_apply,hmean]
  apply sum_congr rfl
  intro i _
  rw [h₂ i,Pi.smul_apply,smul_eq_mul]
  congr 1
  exact h₃ i

/-- Q2.9：三个实际 packing 集对每个有限 p≥1 有同一个 Lp 闭包。 -/
theorem P_closures_equal {p : ℝ≥0∞} [Fact (1≤p)] (hp : p≠∞) (I : Set (P_Set Ω)) :
    closure (P_fin μ p I)=closure (P_count μ p I) ∧
    closure (P_count μ p I)=closure (P_full μ p I) := by
  have h₁ := closure_mono (P_fin_sub_count (μ:=μ) (p:=p) I)
  have h₂ := closure_mono (P_count_sub_full (μ:=μ) p I)
  have h₃ := closure_minimal (P_full_sub_closure (μ:=μ) hp I) isClosed_closure
  exact ⟨Subset.antisymm h₁ (h₂.trans h₃),Subset.antisymm h₂ (h₃.trans h₁)⟩


section Interval
/-- 原稿严格性例子的同一集合系统：区间 [0,t]，0<t<1。 -/
noncomputable def P_unit : Measure ℝ := volume.restrict (Icc 0 1)
local instance : IsProbabilityMeasure P_unit := ⟨by
  rw [P_unit,Measure.restrict_apply_univ,Real.volume_Icc]; norm_num⟩

def P_intervals : Set (P_Set ℝ) := {J | ∃ t∈Ioo (0:ℝ) 1,J.1=Icc 0 t}

private theorem P_unit_ae : ∀ᵐ x ∂P_unit,x∈Ico (0:ℝ) 1 := by
  have h : ∀ᵐ x ∂P_unit, x≠1 := ae_iff.mpr (by
    change P_unit {x | ¬ x≠1}=0
    rw [show {x : ℝ | ¬ x≠1}={1} by ext x; simp]
    exact measure_mono_null (μ:=P_unit) le_rfl (by simp [P_unit]))
  filter_upwards [h,ae_restrict_mem (μ:=volume) (measurableSet_Icc : MeasurableSet (Icc (0:ℝ) 1))] with x hx hy
  exact ⟨hy.1,lt_of_le_of_ne hy.2 hx⟩

private theorem P_unit_mass (t : ℝ) (ht : t∈Ioo (0:ℝ) 1) :
    ∫ x,P_flag ⟨Icc 0 t,measurableSet_Icc⟩ x ∂P_unit = t := by
  have he : Icc (0:ℝ) t ∩ Icc 0 1 = Icc 0 t := inter_eq_left.mpr (Icc_subset_Icc_right ht.2.le)
  change (∫ x,(Icc (0:ℝ) t).indicator 1 x ∂P_unit)=_
  rw [integral_indicator_one measurableSet_Icc,measureReal_def,P_unit,Measure.restrict_apply measurableSet_Icc,he,
    Real.volume_Icc,sub_zero,ENNReal.toReal_ofReal ht.1.le]

/-- 满 packing 集自身不闭：常数 1 可逼近，但不是任何兼容概率分布的均值。 -/
theorem P_interval_full_not_closed {p : ℝ≥0∞} [Fact (1≤p)] (hp : p≠∞) :
    ∃ b : Lp ℝ p P_unit,b∈closure (P_fin P_unit p P_intervals) ∧ b∉P_full P_unit p P_intervals := by
  let b := (memLp_const (μ:=P_unit) (p:=p) (1:ℝ)).toLp (fun _ => (1:ℝ))
  let t (n : ℕ) : ℝ := 1-1/((n:ℝ)+2)
  have ht (n : ℕ) : t n∈Ioo (0:ℝ) 1 := by
    have hn : 0≤(n:ℝ) := by positivity
    have hpos : 0<(n:ℝ)+2 := by positivity
    refine ⟨sub_pos.mpr ((div_lt_one hpos).mpr (by linarith)),sub_lt_self _ (by positivity)⟩
  let J (n : ℕ) : P_Set ℝ := ⟨Icc 0 (t n),measurableSet_Icc⟩
  have htl : Tendsto t atTop (𝓝 1) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).comp (tendsto_add_atTop_nat 1)
    have he : Tendsto (fun n : ℕ => 1/((n:ℝ)+2)) atTop (𝓝 0) := by
      convert h using 1; funext n; simp only [Function.comp_apply,Nat.cast_add,Nat.cast_one]; ring
    simpa [t] using (tendsto_const_nhds (x:=(1:ℝ))).sub he
  have hlim : ∀ᵐ x ∂P_unit,Tendsto (fun n => P_flag (J n) x) atTop (𝓝 1) := by
    filter_upwards [P_unit_ae] with x hx
    have he : ∀ᶠ n in atTop, P_flag (J n) x=1 := by
      filter_upwards [htl.eventually (lt_mem_nhds hx.2)] with n hn
      simp [P_flag,J,hx.1,hn.le]
    exact Tendsto.congr' (EventuallyEq.symm he) tendsto_const_nhds
  refine ⟨b,?_,?_⟩
  · have hUI : UnifIntegrable (fun n => P_flag (J n)) p P_unit :=
      (unifIntegrable_const (ι:=ℕ) Fact.out hp (memLp_const (1:ℝ))).ae_mono
        (fun n => (P_flag_meas _).aestronglyMeasurable)
        (fun n => ae_of_all _ fun x => by
          simp only [← ofReal_norm,Real.norm_eq_abs,abs_of_nonneg (P_flag_bound (J n) x).1,abs_one]
          exact ENNReal.ofReal_le_ofReal (P_flag_bound (J n) x).2)
    have he := tendsto_Lp_finite_of_tendsto_ae Fact.out hp
      (fun n => (P_flag_meas (J n)).aestronglyMeasurable) (memLp_const (1:ℝ)) hUI hlim
    have hconv : Tendsto (fun n => P_indicator P_unit p (J n)) atTop (𝓝 b) :=
      (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun n => P_flag (J n))
        (fun n => P_flag_memLp (J n) p) (fun _ => 1) (memLp_const _)).mpr he
    exact mem_closure_of_tendsto hconv (Eventually.of_forall fun n =>
      subset_convexHull ℝ _ ⟨J n,⟨t n,ht n,rfl⟩,rfl⟩)
  · rintro ⟨D,hD⟩
    let := D.σ
    let := D.prob
    let u (ix : D.A×ℝ) := P_flag (D.draw ix.1) ix.2
    have hu : Measurable u := measurable_const.piecewise D.event measurable_const
    have hi : Integrable u (D.law.prod P_unit) := P_bounded_int hu fun ix => P_flag_bound _ _
    have ha : (fun _ : ℝ => (1:ℝ)) =ᵐ[P_unit] P_mean u D.law :=
      ((memLp_const (μ:=P_unit) (p:=p) (1:ℝ)).coeFn_toLp).symm.trans hD
    have hone : ∫ x,P_mean u D.law x ∂P_unit=1 := by rw [← integral_congr_ae ha]; simp
    have hsw : ∫ i,∫ x,u (i,x) ∂P_unit ∂D.law=1 :=
      (integral_integral_swap hi).trans hone
    have hpos (i : D.A) : 0<1-∫ x,u (i,x) ∂P_unit := by
      obtain ⟨r,hr,he⟩ := D.valid i
      have hJ : D.draw i=⟨Icc 0 r,measurableSet_Icc⟩ := Subtype.ext he
      simp only [u,hJ,P_unit_mass r hr]
      exact sub_pos.mpr hr.2
    have hint : Integrable (fun i => 1-∫ x,u (i,x) ∂P_unit) D.law :=
      (integrable_const 1).sub hi.integral_prod_left
    have hz : ∫ i, (1-∫ x,u (i,x) ∂P_unit) ∂D.law=0 := by
      rw [integral_sub (integrable_const _) hi.integral_prod_left,hsw]; simp
    have hzero := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun i => (hpos i).le) hint).mp hz
    exact (hzero.and (ae_of_all _ fun i => (hpos i).ne')).exists.elim fun i hi => hi.2 hi.1


/-- 正权原子在相应的端点产生不可消去的跳跃，即使只要求 a.e. 相等。 -/
private theorem P_interval_atom (D : P_Distribution P_intervals) (f : ℝ→ℝ)
    (hD : letI := D.σ; f =ᵐ[P_unit] P_mean (fun ix => P_flag (D.draw ix.1) ix.2) D.law)
    (i : D.A) (hi : @MeasurableSet D.A D.σ {i}) {r : ℝ} (hr : r∈Ioo (0:ℝ) 1)
    (hJ : (D.draw i).1=Icc 0 r) (hc : ContinuousAt f r) : D.law {i}=0 := by
  let := D.σ
  let := D.prob
  let u (ix : D.A×ℝ) := P_flag (D.draw ix.1) ix.2
  let a := P_mean u D.law
  have hu : Measurable u := measurable_const.piecewise D.event measurable_const
  have hint (x : ℝ) : Integrable (fun j => u (j,x)) D.law :=
    P_bounded_int (hu.comp (by fun_prop)) fun j => P_flag_bound _ _
  by_contra hn
  let w := (D.law {i}).toReal
  have hw : 0<w := ENNReal.toReal_pos hn (measure_ne_top _ _)
  have hjump (x y : ℝ) (hx : 0≤x) (hxr : x<r) (hry : r<y) :
      w≤a x-a y := by
    have he (j : D.A) : u (j,y)≤u (j,x) := by
      obtain ⟨s,hs,hs'⟩ := D.valid j
      unfold u P_flag
      rw [hs']
      by_cases h : y∈Icc (0:ℝ) s
      · have hx' : x∈Icc (0:ℝ) s := ⟨hx,(hxr.trans hry).le.trans h.2⟩
        simp [h,hx']
      · simp [h]; split <;> norm_num
    have hgap (j : D.A) : ({i}:Set D.A).indicator (fun _ => (1:ℝ)) j ≤ u (j,x)-u (j,y) := by
      by_cases h : j=i
      · subst j
        have hx' : x∈Icc (0:ℝ) r := ⟨hx,hxr.le⟩
        have hy' : y∉Icc (0:ℝ) r := fun h => hry.not_ge h.2
        simp only [indicator_of_mem (mem_singleton i),u,P_flag]
        rw [hJ,ite_eq_left hx',ite_eq_right hy']; norm_num
      · simpa [h] using sub_nonneg.mpr (he j)
    change (D.law {i}).toReal ≤ (∫ j,u (j,x) ∂D.law)-(∫ j,u (j,y) ∂D.law)
    rw [← integral_sub (hint x) (hint y),← measureReal_def,← integral_indicator_one hi]
    exact integral_mono ((integrable_const (1:ℝ)).indicator hi) ((hint x).sub (hint y)) hgap
  obtain ⟨δ,hδ,hδ'⟩ := Metric.continuousAt_iff.mp hc (w/3) (by positivity)
  let d := min (δ/2) (min (r/2) ((1-r)/2))
  have hd : 0<d := lt_min (by positivity) (lt_min (by linarith [hr.1]) (by linarith [hr.2]))
  have hdr : d≤r/2 := (min_le_right ..).trans (min_le_left ..)
  have hds : d≤(1-r)/2 := (min_le_right ..).trans (min_le_right ..)
  have hpos (c e : ℝ) (hce : c<e) (hc : 0≤c) (he : e≤1) : P_unit (Ioo c e)≠0 := by
    have heq : Ioo c e ∩ Icc 0 1=Ioo c e := inter_eq_left.mpr (fun x hx => ⟨hc.trans hx.1.le,hx.2.le.trans he⟩)
    rw [P_unit,Measure.restrict_apply measurableSet_Ioo,heq,Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hce)).ne'
  obtain ⟨x,hx,hfx⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (hpos (r-d) r (by linarith) (by linarith) hr.2.le) (hD.filter_mono ae_restrict_le)
  obtain ⟨y,hy,hfy⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (hpos r (r+d) (by linarith) hr.1.le (by linarith)) (hD.filter_mono ae_restrict_le)
  have hdx : dist x r<δ := by
    rw [Real.dist_eq,abs_lt]; constructor <;> linarith [hx.1,hx.2,min_le_left (δ/2) (min (r/2) ((1-r)/2))]
  have hdy : dist y r<δ := by
    rw [Real.dist_eq,abs_lt]; constructor <;> linarith [hy.1,hy.2,min_le_left (δ/2) (min (r/2) ((1-r)/2))]
  have hfx' := abs_lt.mp (by simpa [Real.dist_eq] using hδ' hdx)
  have hfy' := abs_lt.mp (by simpa [Real.dist_eq] using hδ' hdy)
  have hg := hjump x y (by linarith [hx.1]) hx.2 hy.1
  change f x=a x at hfx
  change f y=a y at hfy
  rw [← hfx,← hfy] at hg
  linarith [hfx'.2,hfy'.1]

/-- 均匀端点给出连续的存活函数，不能由可数个正权端点产生。 -/
theorem P_interval_count_strict {p : ℝ≥0∞} [Fact (1≤p)] :
    ∃ b : Lp ℝ p P_unit,b∈P_full P_unit p P_intervals ∧ b∉P_count P_unit p P_intervals := by
  let t (x : ℝ) := if x∈Ioo (0:ℝ) 1 then x else 1/2
  have ht (x : ℝ) : t x∈Ioo (0:ℝ) 1 := by
    unfold t; split
    · assumption
    · norm_num [Set.mem_Ioo]
  have hm : Measurable t := measurable_id.piecewise measurableSet_Ioo measurable_const
  let J (x : ℝ) : P_Set ℝ := ⟨Icc 0 (t x),measurableSet_Icc⟩
  have hE : MeasurableSet {ix : ℝ×ℝ | ix.2∈(J ix.1).1} :=
    (measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd (hm.comp measurable_fst))
  let D : P_Distribution P_intervals :=
    ⟨ℝ,inferInstance,P_unit,inferInstance,J,fun x => ⟨t x,ht x,rfl⟩,hE⟩
  let u (ix : ℝ×ℝ) := P_flag (J ix.1) ix.2
  have hu : Measurable u := measurable_const.piecewise hE measurable_const
  have ha : MemLp (P_mean u P_unit) p P_unit := MemLp.of_bound (P_mean_meas hu).aestronglyMeasurable 1
    (ae_of_all _ fun x => by
      have h := P_mean_bounded (ν:=P_unit) hu (fun ix => P_flag_bound _ _) x
      rw [Real.norm_eq_abs,abs_of_nonneg h.1]; exact h.2)
  let b := ha.toLp (P_mean u P_unit)
  have hform : (fun x : ℝ => 1-x) =ᵐ[P_unit] P_mean u P_unit := by
    have hI : ∀ᵐ x ∂P_unit,x∈Ioo (0:ℝ) 1 := by
      have h₀ : ∀ᵐ x ∂P_unit,x≠0 := ae_iff.mpr (by simp [P_unit])
      filter_upwards [h₀,P_unit_ae] with x hx hy
      exact ⟨lt_of_le_of_ne hy.1 hx.symm,hy.2⟩
    filter_upwards [hI] with x hx
    have hEq : (fun z => u (z,x)) =ᵐ[P_unit] (Icc x 1).indicator (fun _ => 1) := by
      filter_upwards [hI] with z hz
      simp [u,P_flag,J,t,hz.1,hz.2,Set.mem_Icc,hx.1.le,hz.2.le,indicator]
    rw [P_mean,integral_congr_ae hEq]
    change 1-x = ∫ a,(Icc x 1).indicator 1 a ∂P_unit
    rw [integral_indicator_one measurableSet_Icc,measureReal_def,P_unit,
      Measure.restrict_apply measurableSet_Icc,inter_eq_left.mpr (Icc_subset_Icc_left hx.1.le),
      Real.volume_Icc,ENNReal.toReal_ofReal (sub_nonneg.mpr hx.2.le)]
  refine ⟨b,⟨D,ha.coeFn_toLp⟩,?_⟩
  rintro ⟨D',hct,hs,hD'⟩
  let := D'.σ
  let := D'.prob
  let := hct
  have hn : ∃ i : D'.A,D'.law {i}≠0 := by
    by_contra! hn
    have hz := measure_iUnion_null hn
    rw [show (⋃ i : D'.A,{i})=Set.univ by ext j; simp,measure_univ] at hz
    exact one_ne_zero hz
  obtain ⟨i,hi⟩ := hn
  obtain ⟨r,hr,hJ⟩ := D'.valid i
  have he : (fun x : ℝ => 1-x) =ᵐ[P_unit] P_mean (fun ix => P_flag (D'.draw ix.1) ix.2) D'.law :=
    (hform.trans ha.coeFn_toLp.symm).trans hD'
  exact hi (P_interval_atom D' _ he i (hs i) hr hJ (by fun_prop))


/-- 无限多个正权端点的离散概率分布不可能是有限混合。 -/
theorem P_interval_fin_strict {p : ℝ≥0∞} [Fact (1≤p)] :
    ∃ b : Lp ℝ p P_unit,b∈P_count P_unit p P_intervals ∧ b∉P_fin P_unit p P_intervals := by
  let t (n : ℕ) : ℝ := 1-1/((n:ℝ)+2)
  have ht (n : ℕ) : t n∈Ioo (0:ℝ) 1 := by
    unfold t
    exact ⟨sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) n])),
      sub_lt_self _ (by positivity)⟩
  have hinj : Function.Injective t := (show StrictMono t from fun i j hij => by
    unfold t; apply sub_lt_sub_left
    exact one_div_lt_one_div_of_lt (by positivity) (by exact_mod_cast Nat.add_lt_add_right hij 2)).injective
  let J (n : ℕ) : P_Set ℝ := ⟨Icc 0 (t n),measurableSet_Icc⟩
  let η : Measure ℕ := Measure.sum (fun n => (2⁻¹:ℝ≥0∞)^(n+1) • Measure.dirac n)
  have hη : IsProbabilityMeasure η := ⟨by
    change Measure.sum (fun n : ℕ => (2⁻¹:ℝ≥0∞)^(n+1) • Measure.dirac n) Set.univ = 1
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp only [smul_apply,measure_univ,smul_eq_mul,mul_one,ENNReal.tsum_geometric_add_one,
      ENNReal.one_sub_inv_two,inv_inv]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩
  let := hη
  have hE : MeasurableSet {ix : ℕ×ℝ | ix.2∈(J ix.1).1} :=
    (measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd ((measurable_of_countable t).comp measurable_fst))
  let D : P_Distribution P_intervals := ⟨ℕ,inferInstance,η,hη,J,fun n => ⟨t n,ht n,rfl⟩,hE⟩
  let u (ix : ℕ×ℝ) := P_flag (J ix.1) ix.2
  have hu : Measurable u := measurable_const.piecewise hE measurable_const
  have ha : MemLp (P_mean u η) p P_unit := MemLp.of_bound (P_mean_meas hu).aestronglyMeasurable 1
    (ae_of_all _ fun x => by
      have h := P_mean_bounded (ν:=η) hu (fun ix => P_flag_bound _ _) x
      rw [Real.norm_eq_abs,abs_of_nonneg h.1]; exact h.2)
  let b := ha.toLp (P_mean u η)
  refine ⟨b,⟨D,inferInstance,fun _ => measurableSet_singleton _,ha.coeFn_toLp⟩,?_⟩
  intro h
  unfold P_fin at h
  obtain ⟨A,_,w,z,hw,hw₁,hz,hb⟩ := mem_convexHull_iff_exists_fintype.mp h
  choose K hK hK' using hz
  choose s hs hs' using hK
  have hn : ∃ n, t n∉Set.range s := by
    by_contra! h
    exact (infinite_range_of_injective hinj) ((finite_range s).subset (range_subset_iff.mpr h))
  obtain ⟨n,hn⟩ := hn
  let f (x : ℝ) := ∑ i,w i * P_flag (K i) x
  have hc (i : A) : ContinuousAt (P_flag (K i)) (t n) := by
    have he : K i=⟨Icc 0 (s i),measurableSet_Icc⟩ := Subtype.ext (hs' i)
    rw [he]
    change ContinuousAt ((Icc 0 (s i)).indicator (fun _ => (1:ℝ))) (t n)
    apply ContinuousOn.continuousAt_indicator continuousOn_const
    rw [frontier_Icc (hs i).1.le]
    simp only [mem_insert_iff,mem_singleton_iff,not_or]
    exact ⟨(ht n).1.ne',fun h => hn ⟨i,h.symm⟩⟩
  have hcf : ContinuousAt f (t n) := by unfold f; fun_prop
  have hb' : (∑ i,w i • P_indicator P_unit p (K i))=b := by simp only [hK']; exact hb
  have hform : ⇑b =ᵐ[P_unit] f := by
    rw [← hb']
    filter_upwards [Lp.coeFn_finsetSum univ (fun i => w i • P_indicator P_unit p (K i)),
      ae_all_iff.mpr (fun i => Lp.coeFn_smul (w i) (P_indicator P_unit p (K i))),
      ae_all_iff.mpr fun i => (P_flag_memLp (μ:=P_unit) (K i) p).coeFn_toLp] with x h₁ h₂ h₃
    rw [h₁,Finset.sum_apply]
    apply sum_congr rfl
    intro i _
    rw [h₂ i,Pi.smul_apply,smul_eq_mul]
    congr 1
    exact h₃ i
  have hzero := P_interval_atom D f (hform.symm.trans ha.coeFn_toLp) n (measurableSet_singleton _)
    (ht n) rfl hcf
  have hm := Measure.le_sum (fun n : ℕ => (2⁻¹:ℝ≥0∞)^(n+1) • Measure.dirac n) n {n}
  change η {n}=0 at hzero
  have hw : (2⁻¹:ℝ≥0∞)^(n+1)≤η {n} := by simpa [η,smul_apply,Measure.dirac_apply] using hm
  rw [hzero] at hw
  exact (not_le_of_gt (ENNReal.pow_pos (ENNReal.inv_pos.mpr (by norm_num : (2:ℝ≥0∞)≠∞)) _)) hw

/-- 同一具体集合系统三重严格包含，并且三个闭包完全一致。 -/
theorem P_interval_all_strict {p : ℝ≥0∞} [Fact (1≤p)] (hp : p≠∞) :
    P_fin P_unit p P_intervals ⊂ P_count P_unit p P_intervals ∧
    P_count P_unit p P_intervals ⊂ P_full P_unit p P_intervals ∧
    P_full P_unit p P_intervals ⊂ closure (P_fin P_unit p P_intervals) := by
  obtain ⟨b,hb,hnb⟩ := P_interval_fin_strict (p:=p)
  obtain ⟨c,hc,hnc⟩ := P_interval_count_strict (p:=p)
  obtain ⟨d,hd,hnd⟩ := P_interval_full_not_closed hp
  exact ⟨⟨P_fin_sub_count _,fun h => hnb (h hb)⟩,
    ⟨P_count_sub_full _ _,fun h => hnc (h hc)⟩,⟨P_full_sub_closure hp _,fun h => hnd (h hd)⟩⟩

end Interval
end PackingClosures
