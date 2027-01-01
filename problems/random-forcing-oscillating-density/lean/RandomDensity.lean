module
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.Analysis.PSeries
public import Mathlib.Tactic
@[expose] public section
namespace RandomDensity
open Set Filter MeasureTheory TopologicalSpace Finset
open scoped Topology ENNReal InnerProductSpace Classical

section Hilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- 在原序列的闭可分线性包中使用序列型 Banach–Alaoglu 和 Riesz 表示。 -/
theorem S_weak_subseq (u : ℕ → H) (hu : ∀ n, ‖u n‖≤1) :
    ∃ (f : H) (v : ℕ → ℕ), ‖f‖≤1 ∧ StrictMono v ∧
      ∀ w : H, Tendsto (fun n => ⟪u (v n),w⟫_ℝ) atTop (𝓝 ⟪f,w⟫_ℝ) := by
  let K := (Submodule.span ℝ (Set.range u)).topologicalClosure
  have hK : IsClosed (K : Set H) := Submodule.isClosed_topologicalClosure _
  let : CompleteSpace K := hK.completeSpace_coe
  let : SeparableSpace K := (Set.countable_range u).isSeparable.span.closure.separableSpace
  let U (n : ℕ) : K := ⟨u n,Submodule.le_topologicalClosure _ (Submodule.subset_span (mem_range_self n))⟩
  let L (n : ℕ) : WeakDual ℝ K := StrongDual.toWeakDual (InnerProductSpace.toDual ℝ K (U n))
  have hL (n : ℕ) : L n ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ K) 1 := by
    change dist (InnerProductSpace.toDual ℝ K (U n)) 0 ≤ 1
    simpa [dist_zero_right,U] using hu n
  obtain ⟨l,hl,v,hv,ht⟩ := (WeakDual.isSeqCompact_closedBall ℝ K 0 1) hL
  let F : K := (InnerProductSpace.toDual ℝ K).symm (WeakDual.toStrongDual l)
  have hF : ‖F‖≤1 := by
    have hh : ‖WeakDual.toStrongDual l‖ ≤ 1 := by simpa [Metric.mem_closedBall,dist_zero_right] using hl
    simpa [F] using hh
  refine ⟨F.1,v,hF,hv,fun w => ?_⟩
  let W : K := K.orthogonalProjectionOnto w
  have hw (a : K) : ⟪a,W⟫_ℝ=⟪a.1,w⟫_ℝ := by
    exact K.inner_orthogonalProjectionOnto_eq_of_mem_left a w
  have he := ((WeakDual.eval_continuous W).tendsto l).comp ht
  have hel : l W = ⟪F,W⟫_ℝ := by
    change WeakDual.toStrongDual l W = ⟪F,W⟫_ℝ
    simp [F,InnerProductSpace.toDual_symm_apply]
  rw [hel,hw] at he
  simpa [L,U,hw,Function.comp_def] using he

omit [CompleteSpace H] in
/-- 递归稀疏化：每次只需满足有限个已选向量的内积约束。 -/
private theorem S_thin (g : ℕ → H) (hg : ∀ w : H, Tendsto (fun n => ⟪g n,w⟫_ℝ) atTop (𝓝 0)) :
    ∃ t : ℕ → ℕ, (∀ i, t i+2≤t (i+1)) ∧
      ∀ i j, i<j → |⟪g (t i),g (t j)⟫_ℝ|≤1/((j:ℝ)+1) := by
  have hs (j : ℕ) (v : Fin j → ℕ) : ∃ n,
      (∀ i, v i+2≤n) ∧ ∀ i, |⟪g (v i),g n⟫_ℝ|≤1/((j:ℝ)+1) := by
    have he (i : Fin j) : ∀ᶠ n in atTop,
        v i+2≤n ∧ |⟪g (v i),g n⟫_ℝ|≤1/((j:ℝ)+1) := by
      refine (eventually_ge_atTop (v i+2)).and ?_
      have hh := (hg (g (v i))).abs
      rw [abs_zero] at hh
      filter_upwards [hh.eventually (gt_mem_nhds (by positivity : (0:ℝ)<1/((j:ℝ)+1)))] with n hn
      rw [real_inner_comm]
      exact hn.le
    obtain ⟨n,hn⟩ := (eventually_all.mpr he).exists
    exact ⟨n,fun i => (hn i).1,fun i => (hn i).2⟩
  choose R hR hR' using hs
  let t : ℕ → ℕ := Nat.lt_wfRel.wf.fix (fun j rec => R j (fun i => rec i i.2))
  have ht (j : ℕ) : t j=R j (fun i => t i) := by
    exact WellFounded.fix_eq _ _ _
  refine ⟨t,fun i => ?_,fun i j h => ?_⟩
  · rw [ht (i+1)]
    exact hR (i+1) (fun i => t i) ⟨i,by omega⟩
  · rw [ht j]
    exact hR' j (fun i => t i) ⟨i,h⟩

/-- 有界 Hilbert 序列有有间隔的 Cesàro 子列，其平方误差为 O(1/m)。 -/
theorem S_hilbert (u : ℕ → H) (hu : ∀ n, ‖u n‖≤1) :
    ∃ (f : H) (t : ℕ → ℕ), (∀ i,t i+2≤t (i+1)) ∧
      ∀ m : ℕ, 0<m → ‖((m:ℝ)⁻¹) • (∑ j ∈ range m,u (t j))-f‖^2≤6/(m:ℝ) := by
  obtain ⟨f,v,hf,hv,hw⟩ := S_weak_subseq u hu
  let g (n : ℕ) := u (v n)-f
  have hg (w : H) : Tendsto (fun n => ⟪g n,w⟫_ℝ) atTop (𝓝 0) := by
    simpa [g,inner_sub_left] using (hw w).sub (tendsto_const_nhds (x:=⟪f,w⟫_ℝ))
  obtain ⟨a,ha,hpair⟩ := S_thin g hg
  let t := v ∘ a
  have ht (i : ℕ) : t i+2≤t (i+1) := by
    change v (a i)+2≤v (a (i+1))
    have h₁ := hv (show a i<a i+1 by omega)
    have h₂ := hv (show a i+1<a (i+1) by have := ha i; omega)
    omega
  have hn (j : ℕ) : ‖g (a j)‖≤2 := (norm_sub_le ..).trans (by linarith [hu (v (a j))])
  have hb (m : ℕ) : ‖∑ j ∈ range m,g (a j)‖^2≤6*(m:ℝ) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ,norm_add_sq_real,sum_inner]
      have hsum : (∑ j ∈ range m,⟪g (a j),g (a m)⟫_ℝ)≤1 := by
        calc
          _ ≤ ∑ j ∈ range m,1/((m:ℝ)+1) :=
            sum_le_sum fun j hj => (le_abs_self _).trans (hpair j m (mem_range.mp hj))
          _ ≤ 1 := by
            simp only [sum_const,card_range,nsmul_eq_mul,one_div,← div_eq_mul_inv]
            exact (div_le_one (by positivity)).mpr (by linarith)
      have hh := hn m
      push_cast
      nlinarith [norm_nonneg (g (a m))]
  refine ⟨f,t,ht,fun m hm => ?_⟩
  have he : ((m:ℝ)⁻¹) • (∑ j ∈ range m,g (a j)) = ((m:ℝ)⁻¹) • (∑ j ∈ range m,u (t j))-f := by
    simp only [g,t,Finset.sum_sub_distrib,sum_const,card_range,smul_sub,Function.comp_apply]
    rw [← Nat.cast_smul_eq_nsmul ℝ,smul_smul,inv_mul_cancel₀ (by positivity : (m:ℝ)≠0),one_smul]
  rw [←he,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤(m:ℝ)⁻¹),mul_pow]
  calc
    _ ≤ ((m:ℝ)⁻¹)^2*(6*(m:ℝ)) := mul_le_mul_of_nonneg_left (hb m) (by positivity)
    _ = _ := by field_simp

end Hilbert

section Probability
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
/-- Chebyshev 与 Borel–Cantelli：平方可和的 L² 误差逐点趋零。 -/
private theorem S_ae_zero (g : ℕ → Lp ℝ 2 μ) (hg : ∀ n, ‖g n‖^2≤6/((n:ℝ)+1)^2) :
    ∀ᵐ x ∂μ, Tendsto (fun n => g n x) atTop (𝓝 0) := by
  have he (j : ℕ) : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, ‖g n x‖ < 1/((j:ℝ)+1) := by
    let ε : ℝ := 1/((j:ℝ)+1)
    have hp : 0<ε := by unfold ε; positivity
    let E (n : ℕ) := {x | ε≤‖g n x‖}
    have hbound (n : ℕ) : μ (E n) ≤ ENNReal.ofReal (ε⁻¹^2 * (6/((n:ℝ)+1)^2)) := by
      have hmark := Lp.meas_ge_le_mul_pow_eNorm (g n) (by norm_num) (by norm_num)
        (ENNReal.ofReal_pos.mpr hp).ne'
      have hset : {x | ENNReal.ofReal ε≤‖g n x‖ₑ} = E n := by
        ext x
        simp only [E, mem_ofPred_eq, ← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)
      rw [hset,show (2:ℝ≥0∞).toReal=2 by norm_num,ENNReal.rpow_two,ENNReal.rpow_two,
        ← ENNReal.ofReal_inv_of_pos hp,← ENNReal.ofReal_pow (by positivity),
        ← ENNReal.ofReal_pow (norm_nonneg _),← ENNReal.ofReal_mul (by positivity)] at hmark
      exact hmark.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hg n) (by positivity)))
    have hs : Summable (fun n : ℕ => ε⁻¹^2*(6/((n:ℝ)+1)^2)) := by
      have h := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num : 1<2))
      exact ((h.mul_left 6).mul_left (ε⁻¹^2)).congr fun n => by push_cast; ring
    have hs' : (∑' n, μ (E n))≠∞ := ne_top_of_le_ne_top hs.tsum_ofReal_ne_top (tsum_le_tsum hbound)
    filter_upwards [ae_finite_setOfPred_mem hs'] with x hx
    rw [← Nat.cofinite_eq_atTop,eventually_cofinite]
    simpa [E,ε,not_lt] using hx
  filter_upwards [ae_all_iff.mpr he] with x hx
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨j,hj⟩ := exists_nat_one_div_lt hε
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hx j)
  exact ⟨N,fun n hn => by simpa [dist_zero_right] using (hN n hn).trans hj⟩

noncomputable def S_mean (u : ℕ → ℝ) (m : ℕ) : ℝ := (∑ j ∈ range m,u j)/(m:ℝ)

/-- 对非负数列，从平方指标的收敛用夹逼补齐所有指标。 -/
private theorem S_all_means (u : ℕ → ℝ) (hu : ∀ n, 0≤u n) (a : ℝ)
    (h : Tendsto (fun n => S_mean u ((n+1)^2)) atTop (𝓝 a)) :
    Tendsto (S_mean u) atTop (𝓝 a) := by
  let A (m : ℕ) := ∑ j ∈ range m,u j
  have hA : Monotone A := fun m n hmn =>
    sum_le_sum_of_subset_of_nonneg (range_mono hmn) fun i _ _ => hu i
  have hAn (m : ℕ) : 0≤A m := sum_nonneg fun i _ => hu i
  have ht : Tendsto (fun n => S_mean u (n^2)) atTop (𝓝 a) := (tendsto_add_atTop_iff_nat 1).mp h
  have hr : Tendsto (fun n : ℕ => (n:ℝ)/((n:ℝ)+1)) atTop (𝓝 1) := tendsto_natCast_div_add_atTop 1
  have hl : Tendsto (fun n : ℕ => A (n^2)/((n:ℝ)+1)^2) atTop (𝓝 a) := by
    refine Tendsto.congr' ?_ (by simpa using ht.mul (hr.pow 2))
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp only [S_mean,A,Nat.cast_pow]
    field_simp [show (n:ℝ)≠0 by exact_mod_cast (by omega : n≠0)]
  have hh : Tendsto (fun n : ℕ => A ((n+1)^2)/(n:ℝ)^2) atTop (𝓝 a) := by
    have hv := (hr.pow 2).inv₀ (by norm_num : (1:ℝ)^2≠0)
    refine Tendsto.congr' ?_ (by simpa using h.mul hv)
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp only [S_mean,A,Nat.cast_pow,Nat.cast_add,Nat.cast_one]
    field_simp [show (n:ℝ)≠0 by exact_mod_cast (by omega : n≠0)]
  let k := Nat.sqrt
  have hk : Tendsto k atTop atTop := tendsto_atTop.mpr fun b =>
    (eventually_ge_atTop (b^2)).mono fun n hn => Nat.le_sqrt'.mpr hn
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (hl.comp hk) (hh.comp hk)
  · filter_upwards [hk.eventually (eventually_ge_atTop 1)] with n hn
    change A ((k n)^2)/((k n:ℝ)+1)^2 ≤ S_mean u n
    have hkn := Nat.sqrt_le' n
    have hnt := Nat.lt_succ_sqrt' n
    change A ((k n)^2)/((k n:ℝ)+1)^2 ≤ A n/(n:ℝ)
    exact div_le_div₀ (hAn _) (hA hkn) (by exact_mod_cast (Nat.sqrt_pos.mp (show 0<Nat.sqrt n from hn)))
      (by exact_mod_cast hnt.le)
  · filter_upwards [hk.eventually (eventually_ge_atTop 1)] with n hn
    change S_mean u n ≤ A ((k n+1)^2)/(k n:ℝ)^2
    change A n/(n:ℝ) ≤ A ((k n+1)^2)/(k n:ℝ)^2
    have hkn := Nat.sqrt_le' n
    have hnt := Nat.lt_succ_sqrt' n
    exact div_le_div₀ (hAn _) (hA hnt.le) (by positivity) (by exact_mod_cast hkn)

/-- 原稿的概率子列定理，不要求函数独立；极限取值在 [0,1]。 -/
theorem S_subsequence (u : ℕ → Ω → ℝ) (hm : ∀ n, Measurable (u n))
    (hb : ∀ n x, u n x∈Icc (0:ℝ) 1) :
    ∃ (t : ℕ → ℕ) (f : Ω → ℝ), (∀ j,t j+2≤t (j+1)) ∧ Measurable f ∧
      (∀ x,f x∈Icc (0:ℝ) 1) ∧ ∀ᵐ x ∂μ, Tendsto (S_mean (fun j => u (t j) x)) atTop (𝓝 (f x)) := by
  have hmem (n : ℕ) : MemLp (u n) 2 μ :=
    MemLp.of_bound (hm n).aestronglyMeasurable 1 (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (hb n x).1]; exact (hb n x).2)
  let U (n : ℕ) := (hmem n).toLp (u n)
  have hU (n : ℕ) : ‖U n‖≤1 := by
    have h := Lp.norm_le_of_ae_bound (f:=U n) (by norm_num : (0:ℝ)≤1)
      ((hmem n).coeFn_toLp.mono fun x hx => by
        rw [hx,Real.norm_eq_abs,abs_of_nonneg (hb n x).1]; exact (hb n x).2)
    have hμ : measureUnivNNReal μ=1 := by
      apply ENNReal.coe_injective
      rw [coe_measureUnivNNReal,measure_univ]; simp
    simpa [hμ] using h
  obtain ⟨F,t,ht,hF⟩ := S_hilbert U hU
  let G (m : ℕ) := ((m:ℝ)⁻¹) • (∑ j ∈ range m,U (t j))-F
  have hG (m : ℕ) : ∀ᵐ x ∂μ, G m x = S_mean (fun j => u (t j) x) m - F x := by
    filter_upwards [Lp.coeFn_sub (((m:ℝ)⁻¹) • (∑ j ∈ range m,U (t j))) F,
      Lp.coeFn_smul ((m:ℝ)⁻¹) (∑ j ∈ range m,U (t j)),
      Lp.coeFn_finsetSum (range m) (fun j => U (t j)),
      ae_all_iff.mpr (fun j : ℕ => (hmem (t j)).coeFn_toLp)] with x h1 h2 h3 h4
    change (((m:ℝ)⁻¹) • (∑ j ∈ range m,U (t j))-F) x = _
    have h4' (j : ℕ) : U (t j) x=u (t j) x := h4 j
    rw [h1,Pi.sub_apply,h2,Pi.smul_apply,h3,Finset.sum_apply]
    simp only [S_mean,h4',smul_eq_mul,div_eq_inv_mul]
  have hGbound (n : ℕ) : ‖G ((n+1)^2)‖^2 ≤ 6/((n:ℝ)+1)^2 := by
    have hh : ‖G ((n+1)^2)‖^2≤6/(((n+1)^2:ℕ):ℝ) := hF ((n+1)^2) (by positivity)
    simpa only [Nat.cast_pow,Nat.cast_add,Nat.cast_one] using hh
  have hzero : ∀ᵐ x ∂μ, Tendsto (fun n => G ((n+1)^2) x) atTop (𝓝 0) :=
    S_ae_zero (μ:=μ) (fun n => G ((n+1)^2)) hGbound
  have hconv : ∀ᵐ x ∂μ, Tendsto (S_mean (fun j => u (t j) x)) atTop (𝓝 (F x)) := by
    filter_upwards [hzero,ae_all_iff.mpr hG] with x hx hg
    apply S_all_means _ (fun j => (hb (t j) x).1)
    convert hx.add (tendsto_const_nhds (x:=F x)) using 1
    · funext n
      rw [hg]; ring
    · simp
  have hI : ∀ᵐ x ∂μ, F x∈Icc (0:ℝ) 1 := hconv.mono fun x hx =>
    isClosed_Icc.mem_of_tendsto hx (by
      filter_upwards [eventually_ge_atTop 1] with m hm
      have hm' : 0<(m:ℝ) := by exact_mod_cast (by omega : 0<m)
      exact ⟨div_nonneg (sum_nonneg fun j _ => (hb (t j) x).1) hm'.le,
        (div_le_one hm').mpr (by
          calc
            _ ≤ ∑ j ∈ range m,(1:ℝ) := sum_le_sum fun j _ => (hb (t j) x).2
            _ = _ := by simp)⟩)
  let f₀ := (Lp.aestronglyMeasurable F).mk F
  let f (x : Ω) : ℝ := max 0 (min 1 (f₀ x))
  refine ⟨t,f,ht,(measurable_const.max (measurable_const.min (Lp.aestronglyMeasurable F).measurable_mk)),
    fun x => ⟨le_max_left ..,max_le (by norm_num) (min_le_left ..)⟩,?_⟩
  filter_upwards [hconv,hI,(Lp.aestronglyMeasurable F).ae_eq_mk] with x hx hi he
  simpa [f,f₀,← he,min_eq_right hi.2,max_eq_right hi.1] using hx

/-- 相对密度按原稿定义为初始段中的两个计数之商。 -/
noncomputable def S_rel (R S : Set ℕ) (m : ℕ) : ℝ :=
  ((range m).filter (fun n => n∈R ∧ n∈S)).card / ((range m).filter (·∈R)).card

private theorem S_enum_cut (t : ℕ → ℕ) (ht : StrictMono t) :
    ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧
      ∀ m, (range (k m)).image t=(range m).filter (·∈Set.range t) := by
  have he (m : ℕ) : ∃ n, m≤t n := ⟨m,ht.id_le m⟩
  let k (m : ℕ) := Nat.find (he m)
  have hk (m j : ℕ) : j<k m ↔ t j<m := by
    refine ⟨fun h => lt_of_not_ge (Nat.find_min (he m) h),fun h => ?_⟩
    by_contra! hn
    exact h.not_ge ((Nat.find_spec (he m)).trans (ht.monotone hn))
  refine ⟨k,tendsto_atTop.mpr (fun b => ?_),fun m => ?_⟩
  · filter_upwards [eventually_gt_atTop (t b)] with m hm
    exact ((hk m b).mpr hm).le
  · ext n
    simp only [Finset.mem_image,Finset.mem_range,mem_filter,Set.mem_range]
    constructor
    · rintro ⟨j,hj,h⟩; subst n
      exact ⟨(hk m j).mp hj,mem_range_self _⟩
    · rintro ⟨hn,⟨j,hj⟩⟩
      exact ⟨j,(hk m j).mpr (hj ▸ hn),hj⟩

/-- 枚举的平均值收敛恰给出自然数实际初始段的相对密度。 -/
theorem S_rel_of_mean (t : ℕ → ℕ) (ht : StrictMono t) (S : Set ℕ) (a : ℝ)
    (h : Tendsto (S_mean (fun j => if t j∈S then 1 else 0)) atTop (𝓝 a)) :
    Tendsto (S_rel (Set.range t) S) atTop (𝓝 a) := by
  obtain ⟨k,hk,he⟩ := S_enum_cut t ht
  refine (h.comp hk).congr (fun m => ?_)
  have hnum : (range m).filter (fun n => n∈Set.range t ∧ n∈S) =
      ((range (k m)).filter (fun j => t j∈S)).image t := by
    rw [← filter_filter,← he]
    ext n
    simp only [mem_filter,Finset.mem_image]
    constructor
    · rintro ⟨⟨j,hj,h⟩,hs⟩; subst n
      exact ⟨j,⟨hj,hs⟩,rfl⟩
    · rintro ⟨j,⟨hj,hs⟩,h⟩; subst n
      exact ⟨⟨j,hj,rfl⟩,hs⟩
  unfold S_rel S_mean
  rw [hnum,← he,Finset.card_image_of_injective _ ht.injective,Finset.card_image_of_injective _ ht.injective,card_range]
  simp

private theorem S_gap_infinite (t : ℕ → ℕ) (ht : ∀ j,t j+2≤t (j+1)) :
    (Set.range t).Infinite ∧ (Set.range t)ᶜ.Infinite := by
  have h : StrictMono t := strictMono_nat_of_lt_succ fun n => (by have := ht n; omega)
  refine ⟨infinite_range_of_injective h.injective,?_⟩
  have h' : StrictMono (fun n => t n+1) := fun i j hij => Nat.add_lt_add_right (h hij) _
  refine (infinite_range_of_injective h'.injective).mono ?_
  rintro _ ⟨i,rfl⟩ ⟨j,hj⟩
  change t j=t i+1 at hj
  rcases le_or_gt j i with hji | hij
  · have := h.monotone hji
    omega
  · have := h.monotone (show i+1≤j by omega)
    have := ht i
    omega

/-- 随机子集由任意可测事件列表示。存在固定的无限余无限 R，使相对密度几乎必然存在。
不需要事件之间独立；因此直接适用于随机代数的任意成员关系真值列。 -/
theorem S_random_relative (E : ℕ → Set Ω) (hE : ∀ n, MeasurableSet (E n)) :
    ∃ R : Set ℕ, R.Infinite ∧ Rᶜ.Infinite ∧
      ∃ f : Ω → ℝ, Measurable f ∧ (∀ x,f x∈Icc (0:ℝ) 1) ∧
        ∀ᵐ x ∂μ, Tendsto (S_rel R {n | x∈E n}) atTop (𝓝 (f x)) := by
  let u (n : ℕ) : Ω → ℝ := (E n).indicator fun _ => 1
  obtain ⟨t,f,ht,hf,hI,hlim⟩ := S_subsequence (μ:=μ) u
    (fun n => measurable_const.indicator (hE n)) (fun n x => by
      unfold u; by_cases h : x∈E n <;> simp [h])
  have ht' : StrictMono t := strictMono_nat_of_lt_succ fun n => by have := ht n; omega
  exact ⟨Set.range t,(S_gap_infinite t ht).1,(S_gap_infinite t ht).2,f,hf,hI,
    hlim.mono fun x hx => S_rel_of_mean t ht' _ (f x) (by simpa [u,indicator] using hx)⟩

/-- 有限计数是有限布尔运算；收敛事件是这些运算的可数 Cauchy 组合。 -/
theorem S_rel_meas (R : Set ℕ) (E : ℕ → Set Ω) (hE : ∀ n,MeasurableSet (E n)) (m : ℕ) :
    Measurable (fun x => S_rel R {n | x∈E n} m) := by
  let v (j : ℕ) : Ω → ℝ := (E j).indicator fun _ => 1
  have he : (fun x => S_rel R {n | x∈E n} m) =
      fun x => (∑ j ∈ (range m).filter (·∈R),v j x) / (((range m).filter (·∈R)).card:ℝ) := by
    funext x
    unfold S_rel
    rw [← filter_filter]
    simp [v,indicator]
  rw [he]
  exact (Finset.measurable_sum _ fun j _ => measurable_const.indicator (hE j)).div measurable_const

theorem S_rel_bounded (R S : Set ℕ) (n : ℕ) : S_rel R S n∈Icc (0:ℝ) 1 := by
  have h : ((range n).filter (fun i => i∈R∧i∈S)).card ≤ ((range n).filter (·∈R)).card :=
    Finset.card_le_card (by intro i hi; simp only [mem_filter] at hi ⊢; exact ⟨hi.1,hi.2.1⟩)
  refine ⟨by unfold S_rel; positivity,?_⟩
  unfold S_rel
  by_cases hz : ((range n).filter (·∈R)).card=0
  · simp [hz]
  · exact (div_le_one (by exact_mod_cast Nat.pos_of_ne_zero hz)).mpr (by exact_mod_cast h)

theorem S_rel_truth_meas (R : Set ℕ) (E : ℕ → Set Ω) (hE : ∀ n,MeasurableSet (E n)) :
    MeasurableSet {x | ∃ a∈Icc (0:ℝ) 1,Tendsto (S_rel R {n | x∈E n}) atTop (𝓝 a)} := by
  have he : {x | ∃ a∈Icc (0:ℝ) 1,Tendsto (S_rel R {n | x∈E n}) atTop (𝓝 a)} =
      {x | ∃ a : ℝ,Tendsto (S_rel R {n | x∈E n}) atTop (𝓝 a)} := by
    ext x
    exact ⟨fun ⟨a,_,ha⟩ => ⟨a,ha⟩,fun ⟨a,ha⟩ =>
      ⟨a,isClosed_Icc.mem_of_tendsto ha (Eventually.of_forall (S_rel_bounded R _)),ha⟩⟩
  rw [he]
  exact measurableSet_exists_tendsto (S_rel_meas R E hE)

/-- 对所有布尔值成员事件同时成立的真值为 1；结论是实际测度 1 而非一个抽象假设。 -/
theorem S_random_truth (E : ℕ → Set Ω) (hE : ∀ n, MeasurableSet (E n)) :
    ∃ R : Set ℕ, R.Infinite ∧ Rᶜ.Infinite ∧
      MeasurableSet {x | ∃ a∈Icc (0:ℝ) 1, Tendsto (S_rel R {n | x∈E n}) atTop (𝓝 a)} ∧
      μ {x | ∃ a∈Icc (0:ℝ) 1, Tendsto (S_rel R {n | x∈E n}) atTop (𝓝 a)}=1 := by
  obtain ⟨R,hR,hRc,f,hf,hI,hlim⟩ := S_random_relative (μ:=μ) E hE
  refine ⟨R,hR,hRc,S_rel_truth_meas R E hE,?_⟩
  have he : {x | ∃ a∈Icc (0:ℝ) 1, Tendsto (S_rel R {n | x∈E n}) atTop (𝓝 a)} =ᵐ[μ] univ :=
    hlim.mono fun x hx => ⟨fun _ => mem_univ _, fun _ => ⟨f x,hI x,hx⟩⟩
  rw [measure_congr he,measure_univ]

end Probability

/-- 通常的初始段渐近密度。 -/
noncomputable def S_abs (S : Set ℕ) (m : ℕ) : ℝ :=
  ((range m).filter (·∈S)).card/(m:ℝ)

private def S_D : Set ℕ := (Set.range (fun n : ℕ => n^2))ᶜ

private theorem S_D_compl_infinite : S_Dᶜ.Infinite := by
  rw [S_D,compl_compl]
  exact infinite_range_of_injective (show StrictMono (fun n : ℕ => n^2) from fun i j hij => by change i^2<j^2; gcongr).injective

private theorem S_D_infinite : S_D.Infinite := by
  let t (i : ℕ) := (i+1)^2+1
  have ht : StrictMono t := fun i j hij => by dsimp [t]; gcongr
  refine (infinite_range_of_injective ht.injective).mono ?_
  rintro _ ⟨i,rfl⟩ ⟨j,hj⟩
  change j^2=(i+1)^2+1 at hj
  rcases le_or_gt j (i+1) with h | h
  · have hp : j^2≤(i+1)^2 := by gcongr
    omega
  · have hp : (i+2)^2≤j^2 := by gcongr; omega
    nlinarith

/-- 平方数集的密度为零，所以它的补集可用于置换。 -/
private theorem S_D_compl_zero : Tendsto (S_abs S_Dᶜ) atTop (𝓝 0) := by
  let k := Nat.sqrt
  have hk : Tendsto k atTop atTop := tendsto_atTop.mpr fun b =>
    (eventually_ge_atTop (b^2)).mono fun n hn => Nat.le_sqrt'.mpr hn
  have hz : Tendsto (fun n : ℕ => (k n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hk)
  have hb : Tendsto (fun n : ℕ => (k n:ℝ)⁻¹ + ((k n:ℝ)⁻¹)^2) atTop (𝓝 0) := by
    simpa using hz.add (hz.pow 2)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
  · exact Eventually.of_forall fun n => by unfold S_abs; positivity
  · filter_upwards [hk.eventually (eventually_ge_atTop 1)] with n hn
    have hsub : (range n).filter (·∈S_Dᶜ) ⊆ (range (k n+1)).image (fun j => j^2) := by
      intro x hx
      simp only [mem_filter,Finset.mem_range,S_D,compl_compl,Set.mem_range] at hx
      obtain ⟨hxn,j,rfl⟩ := hx
      exact Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr (by
        exact Nat.lt_succ_of_le (Nat.le_sqrt'.mpr hxn.le)),rfl⟩
    have hcard := (Finset.card_le_card hsub).trans ((Finset.card_image_le).trans_eq (card_range _))
    have hp : 0<(k n:ℝ) := by exact_mod_cast (show 0<k n from hn)
    have hn' : (k n:ℝ)^2≤(n:ℝ) := by exact_mod_cast Nat.sqrt_le' n
    calc
      _ ≤ ((k n:ℝ)+1)/(n:ℝ) := div_le_div_of_nonneg_right (by
        have hh : (((range n).filter (·∈S_Dᶜ)).card:ℝ) ≤ ((k n+1:ℕ):ℝ) := Nat.cast_le.mpr hcard
        push_cast at hh
        convert hh using 1
        congr 1
        exact congrArg Finset.card (by ext i; simp only [mem_filter])) (by positivity)
      _ ≤ ((k n:ℝ)+1)/(k n:ℝ)^2 := div_le_div_of_nonneg_left (by positivity) (by positivity) hn'
      _ = _ := by field_simp

private theorem S_abs_partition (D S : Set ℕ) (n : ℕ) :
    S_abs S n=S_abs (S∩D) n+S_abs (S∩Dᶜ) n := by
  have h := card_filter_add_card_filter_not (s:=(range n).filter (·∈S)) (p:=(·∈D))
  rw [filter_filter,filter_filter] at h
  unfold S_abs
  rw [← add_div,← Nat.cast_add]
  simpa only [mem_inter_iff,mem_compl_iff] using congrArg (fun z : ℕ => (z:ℝ)/(n:ℝ)) h.symm

/-- 密度为一的集合上收敛的相对密度就是通常密度。 -/
theorem S_abs_of_rel (D S : Set ℕ) (a : ℝ) (hD : Tendsto (S_abs Dᶜ) atTop (𝓝 0))
    (h : Tendsto (S_rel D S) atTop (𝓝 a)) :
    Tendsto (S_abs S) atTop (𝓝 a) := by
  have h1 : Tendsto (S_abs D) atTop (𝓝 1) := by
    apply Tendsto.congr' ?_ (by simpa using tendsto_const_nhds.sub hD)
    filter_upwards [eventually_ge_atTop 1] with n hn
    have he := S_abs_partition D univ n
    have hU : S_abs univ n=1 := by simp [S_abs, show (n:ℝ)≠0 by exact_mod_cast (by omega : n≠0)]
    simp only [hU,univ_inter] at he
    linarith
  have h2 : Tendsto (S_abs (S∩D)) atTop (𝓝 a) := by
    apply Tendsto.congr' (Eventually.of_forall fun n => ?_) (by simpa using h.mul h1)
    unfold S_abs S_rel
    have he : (range n).filter (fun i => i∈D ∧ i∈S)=(range n).filter (·∈S∩D) := by
      ext i; simp [and_comm]
    rw [he]
    by_cases hz : ((range n).filter (·∈D)).card=0
    · have hh : ((range n).filter (·∈S∩D)).card=0 :=
        Nat.eq_zero_of_le_zero (hz ▸ Finset.card_le_card (by intro i hi; simp only [mem_filter,mem_inter_iff] at hi ⊢; exact ⟨hi.1,hi.2.2⟩))
      rw [hh,hz]; simp only [Nat.cast_zero,zero_div,zero_mul]
      have hzero : (↑(#({x ∈ Finset.range n | x∈S∩D})) : ℝ)=0 := by exact_mod_cast hh
      convert (show (0:ℝ)=0/(n:ℝ) by simp) using 1
      symm
      apply congrArg (fun x : ℝ => x/(n:ℝ))
      convert hzero.symm using 2
      exact congrArg Finset.card (by ext i; simp only [mem_filter,mem_inter_iff])
    · field_simp [show (((range n).filter (·∈D)).card:ℝ)≠0 by exact_mod_cast hz]
      congr 2
      exact congrArg Finset.card (by ext i; simp only [mem_filter,mem_inter_iff])
  have h3 : Tendsto (S_abs (S∩Dᶜ)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hD
      (fun _ => by unfold S_abs; positivity)
      (fun n => div_le_div_of_nonneg_right (by
        exact_mod_cast Finset.card_le_card (by intro i hi; simp only [mem_filter,mem_inter_iff] at hi ⊢; exact ⟨hi.1,hi.2.2⟩))
        (by positivity))
  simpa only [← S_abs_partition D S,add_zero] using h2.add h3

/-- 将任意间隔枚举映到密度一集合的递增枚举，余集也以双射对应。 -/
theorem S_permutation (t : ℕ → ℕ) (ht : ∀ j,t j+2≤t (j+1)) :
    ∃ π : Equiv.Perm ℕ, ∀ S : Set ℕ, ∀ a : ℝ,
      Tendsto (S_mean (fun j => if t j∈S then 1 else 0)) atTop (𝓝 a) →
        Tendsto (S_abs (π '' S)) atTop (𝓝 a) := by
  have ht' : StrictMono t := strictMono_nat_of_lt_succ fun j => by have := ht j; omega
  let R := Set.range t
  let : Infinite ↥(Rᶜ : Set ℕ) := (S_gap_infinite t ht).2.to_subtype
  let : Infinite S_D := S_D_infinite.to_subtype
  let : Infinite ↥(S_Dᶜ : Set ℕ) := S_D_compl_infinite.to_subtype
  let e : ℕ ≃ R := Equiv.ofInjective t ht'.injective
  let d := Nat.Subtype.orderIsoOfNat S_D
  let r₁ : R ≃ S_D := e.symm.trans d.toEquiv
  let r₂ : ↥(Rᶜ : Set ℕ) ≃ ↥(S_Dᶜ : Set ℕ) := (Nat.Subtype.orderIsoOfNat Rᶜ).toEquiv.symm.trans (Nat.Subtype.orderIsoOfNat S_Dᶜ).toEquiv
  let π : Equiv.Perm ℕ := (Equiv.Set.sumCompl R).symm.trans
    ((Equiv.sumCongr r₁ r₂).trans (Equiv.Set.sumCompl S_D))
  let δ (j : ℕ) : ℕ := d j
  have hδ : StrictMono δ := d.strictMono
  have he (j : ℕ) : π (t j)=δ j := by
    change π ((e j).1)=δ j
    simp [π,r₁,δ]
  have hR : Set.range δ=S_D := by
    ext n
    exact ⟨fun ⟨j,hj⟩ => hj ▸ (d j).2,fun hn => ⟨d.symm ⟨n,hn⟩,congrArg Subtype.val (d.apply_symm_apply ⟨n,hn⟩)⟩⟩
  refine ⟨π,fun S a h => S_abs_of_rel S_D _ a S_D_compl_zero ?_⟩
  rw [← hR]
  apply S_rel_of_mean δ hδ
  have hmem (j : ℕ) : δ j∈π '' S ↔ t j∈S := by
    rw [← he]
    exact ⟨fun ⟨x,hx,heq⟩ => π.injective heq ▸ hx, fun hx => ⟨t j,hx,rfl⟩⟩
  simpa only [hmem] using h

/-- 第二个随机布尔断言：同一固定置换使普通密度几乎处处存在。 -/
theorem S_random_permutation {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (E : ℕ → Set Ω) (hE : ∀ n,MeasurableSet (E n)) :
    ∃ π : Equiv.Perm ℕ, MeasurableSet {x | ∃ a∈Icc (0:ℝ) 1,
      Tendsto (S_abs (π '' {n | x∈E n})) atTop (𝓝 a)} ∧
      μ {x | ∃ a∈Icc (0:ℝ) 1,
      Tendsto (S_abs (π '' {n | x∈E n})) atTop (𝓝 a)}=1 := by
  let u (n : ℕ) : Ω → ℝ := (E n).indicator fun _ => 1
  obtain ⟨t,f,ht,hf,hI,hlim⟩ := S_subsequence (μ:=μ) u
    (fun n => measurable_const.indicator (hE n)) (fun n x => by
      unfold u; by_cases h : x∈E n <;> simp [h])
  obtain ⟨π,hπ⟩ := S_permutation t ht
  refine ⟨π,?_,?_⟩
  · have he (S : Set ℕ) : π '' S = {n | π.symm n∈S} := by
      ext n
      simp only [Set.mem_image,mem_ofPred_eq]
      exact ⟨fun ⟨j,hj,h⟩ => by simpa [← h] using hj,fun h => ⟨π.symm n,h,π.apply_symm_apply n⟩⟩
    have hrel (S : Set ℕ) : S_abs S = S_rel univ S := by
      funext n; simp [S_abs,S_rel]
    simpa only [he,hrel,mem_ofPred_eq] using S_rel_truth_meas univ (fun n => E (π.symm n)) (fun n => hE _)
  · have he : {x | ∃ a∈Icc (0:ℝ) 1, Tendsto (S_abs (π '' {n | x∈E n})) atTop (𝓝 a)} =ᵐ[μ] univ :=
      hlim.mono fun x hx => ⟨fun _ => mem_univ _, fun _ => ⟨f x,hI x,
        hπ _ _ (by simpa [u,indicator] using hx)⟩⟩
    rw [measure_congr he,measure_univ]
end RandomDensity
