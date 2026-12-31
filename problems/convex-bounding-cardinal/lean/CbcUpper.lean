import MathlibEnv.CbcCover
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# 凸有界基数：上界 𝔟' ≤ 𝔟、夹逼与 MA 后果（原文 §5）

𝔟' 按 Banakh 定义：存在可分 Banach 空间、线性无关集 B、
可数 C ⊆ B 使 B∖C 不能被可数个与 C 不交的紧凸集覆盖的
最小 |B|。上界用 ℓ²(ω^{<ω}) 中 v_f 构造（取像的张成闭包
为空间以保证可分）；MA 部分按原文 σ-中心偏序论证 𝔭 = 𝔠。
-/

open Cardinal Filter Topology Metric

namespace Cbc

/-- Banakh 凸有界基数 𝔟' 的坏例谓词。 -/
def cbcBad (κ : Cardinal) : Prop :=
  ∃ (𝕜 X : Type) (_ : RCLike 𝕜) (_ : NormedAddCommGroup X)
    (_ : NormedSpace 𝕜 X) (_ : NormedSpace ℝ X) (_ : IsScalarTower ℝ 𝕜 X)
    (_ : CompleteSpace X) (_ : TopologicalSpace.SeparableSpace X)
    (B C : Set X),
    LinearIndependent 𝕜 (fun b : B => (b : X)) ∧ C ⊆ B ∧ C.Countable
      ∧ #B = κ ∧ ¬ ∃ K : ℕ → Set X, (∀ i, IsCompact (K i)
        ∧ Convex ℝ (K i) ∧ Disjoint (K i) C) ∧ B \ C ⊆ ⋃ i, K i

/-- 凸有界基数 𝔟'。 -/
noncomputable def bpCard : Cardinal := sInf {κ | cbcBad κ}

/-- ℓ²(ω^{<ω})。 -/
abbrev cbcH : Type := lp (fun _ : List ℕ => ℝ) 2

/-- v_f = Σ_{n≥1} 2^{-n} e_{f↾n}。 -/
noncomputable def cbcTerm (f : ℕ → ℕ) (n : ℕ) : cbcH :=
  (1 / 2 : ℝ) ^ (n + 1) • lp.single 2 ((List.range (n + 1)).map f) 1

noncomputable def cbcV (f : ℕ → ℕ) : cbcH :=
  ∑' n : ℕ, cbcTerm f n

theorem cbcV_summable (f : ℕ → ℕ) :
    Summable fun n : ℕ => cbcTerm f n := by
  apply Summable.of_norm_bounded (g := fun n => (1 / 2 : ℝ) ^ (n + 1))
  · exact (summable_geometric_two).comp_injective
      (fun a b h => by simpa using h)
  · intro n
    rw [cbcTerm, norm_smul, lp.norm_single (by norm_num)]
    simp [abs_of_nonneg (by positivity : (0:ℝ) ≤ (1 / 2) ^ (n + 1))]

/-- 坐标求值连续线性泛函。 -/
noncomputable def cbcEval (t : List ℕ) : cbcH →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun g => g t
      map_add' := fun g h => rfl
      map_smul' := fun a g => rfl } 1
    (fun g => by
      show ‖g t‖ ≤ 1 * ‖g‖
      rw [one_mul, Real.norm_eq_abs]
      exact lp.norm_apply_le_norm (by norm_num) g t)

open Classical in
/-- v_f 的坐标：前缀处为 2^{-|t|}，其余为 0。 -/
theorem cbcV_apply (f : ℕ → ℕ) (t : List ℕ) :
    cbcV f t = if ∃ n, t = (List.range (n + 1)).map f
      then (1 / 2 : ℝ) ^ t.length else 0 := by
  have hterm : ∀ n : ℕ, cbcEval t (cbcTerm f n)
      = if t = (List.range (n + 1)).map f
        then (1 / 2 : ℝ) ^ (n + 1) else 0 := by
    intro n
    have h0 : cbcEval t (cbcTerm f n) = cbcTerm f n t := rfl
    rw [h0]
    simp only [cbcTerm, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      lp.single_apply, Pi.single_apply]
    by_cases h : t = (List.range (n + 1)).map f
    · rw [if_pos h]
      simp [h]
    · rw [if_neg h, if_neg h]
      simp
  have hsum : cbcV f t = ∑' n : ℕ,
      if t = (List.range (n + 1)).map f
        then (1 / 2 : ℝ) ^ (n + 1) else 0 := by
    have h1 : cbcEval t (cbcV f) = ∑' n : ℕ, cbcEval t (cbcTerm f n) :=
      (cbcEval t).map_tsum (cbcV_summable f)
    have h2 : cbcV f t = cbcEval t (cbcV f) := rfl
    rw [h2, h1]
    exact tsum_congr hterm
  rw [hsum]
  by_cases h : ∃ n, t = (List.range (n + 1)).map f
  · obtain ⟨n, hn⟩ := h
    rw [if_pos ⟨n, hn⟩, tsum_eq_single n]
    · rw [if_pos hn]
      congr 1
      rw [hn]
      simp
    · intro m hm
      rw [if_neg]
      intro htm
      apply hm
      have hlen : t.length = n + 1 := by rw [hn]; simp
      have hlen2 : t.length = m + 1 := by rw [htm]; simp
      omega
  · rw [if_neg h, tsum_congr (fun n => if_neg (fun hn => h ⟨n, hn⟩)),
      tsum_zero]

/-- 前缀不一致给出范数下界。 -/
theorem cbcV_norm_sub_ge {f g : ℕ → ℕ} {n : ℕ}
    (h : (List.range (n + 1)).map f ≠ (List.range (n + 1)).map g) :
    (1 / 2 : ℝ) ^ (n + 1) ≤ ‖cbcV f - cbcV g‖ := by
  set t := (List.range (n + 1)).map f with ht
  have hcoord : (cbcV f - cbcV g) t = (1 / 2 : ℝ) ^ (n + 1) := by
    rw [lp.coeFn_sub, Pi.sub_apply, cbcV_apply, cbcV_apply,
      if_pos ⟨n, rfl⟩, if_neg]
    · simp [ht]
    · rintro ⟨m, hm⟩
      apply h
      have hlen : m = n := by
        have h1 : t.length = n + 1 := by simp [ht]
        have h2 : t.length = m + 1 := by rw [hm]; simp
        omega
      rw [hm, hlen]
  calc (1 / 2 : ℝ) ^ (n + 1) = ‖(cbcV f - cbcV g) t‖ := by
        rw [hcoord]
        exact (abs_of_nonneg (by positivity)).symm
    _ ≤ ‖cbcV f - cbcV g‖ :=
        lp.norm_apply_le_norm (by norm_num) _ t

/-- 前缀一致给出范数上界。 -/
theorem cbcV_norm_sub_le {f g : ℕ → ℕ} {N : ℕ}
    (h : ∀ i < N, f i = g i) :
    ‖cbcV f - cbcV g‖ ≤ 2 * (1 / 2 : ℝ) ^ N := by
  have hdiff : cbcV f - cbcV g = ∑' n : ℕ,
      (cbcTerm f n - cbcTerm g n) := by
    rw [cbcV, cbcV, ← (cbcV_summable f).tsum_sub (cbcV_summable g)]
  have htermnorm : ∀ n, ‖cbcTerm f n - cbcTerm g n‖
      ≤ if n < N then 0 else (1 / 2 : ℝ) ^ n := by
    intro n
    by_cases hn : n < N
    · rw [if_pos hn]
      have hmap : (List.range (n + 1)).map f
          = (List.range (n + 1)).map g := by
        apply List.map_congr_left
        intro i hi
        simp only [List.mem_range] at hi
        exact h i (by omega)
      simp [cbcTerm, hmap]
    · rw [if_neg hn]
      refine (norm_sub_le _ _).trans ?_
      have e : ∀ φ : ℕ → ℕ, ‖cbcTerm φ n‖
          = (1 / 2 : ℝ) ^ (n + 1) := by
        intro φ
        rw [cbcTerm, norm_smul, lp.norm_single (by norm_num)]
        simp [abs_of_nonneg (by positivity : (0:ℝ) ≤ (1 / 2) ^ (n + 1))]
      rw [e f, e g]
      have : (1 / 2 : ℝ) ^ n = 2 * (1 / 2) ^ (n + 1) := by
        rw [pow_succ]; ring
      linarith [this.le]
  have hsumm : Summable fun n : ℕ =>
      if n < N then (0 : ℝ) else (1 / 2) ^ n :=
    Summable.of_norm_bounded summable_geometric_two (fun n => by
      by_cases hn : n < N <;> simp [hn, abs_of_nonneg
        (by positivity : (0:ℝ) ≤ (1 / 2) ^ n)])
  have hsumm2 : Summable fun n : ℕ => ‖cbcTerm f n - cbcTerm g n‖ :=
    Summable.of_norm_bounded hsumm (fun n => by
      simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
        using htermnorm n)
  calc ‖cbcV f - cbcV g‖
      ≤ ∑' n : ℕ, if n < N then (0 : ℝ) else (1 / 2) ^ n := by
        rw [hdiff]
        exact (norm_tsum_le_tsum_norm hsumm2).trans
          (hsumm2.tsum_le_tsum htermnorm hsumm)
    _ = ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + N) := by
        have hshift : Summable fun n : ℕ => (1 / 2 : ℝ) ^ (n + N) := by
          have h := summable_geometric_two.mul_left ((1 / 2 : ℝ) ^ N)
          refine h.congr (fun n => ?_)
          rw [pow_add, mul_comm]
        have hsumshift : HasSum
            (fun n => if n + N < N then (0 : ℝ) else (1 / 2) ^ (n + N))
            (∑' n : ℕ, (1 / 2 : ℝ) ^ (n + N)) := by
          have h := hshift.hasSum
          refine h.congr_fun (fun n => ?_)
          simp
        have h := hsumshift.sum_range_add
          (f := fun n => if n < N then (0 : ℝ) else (1 / 2) ^ n) (k := N)
        rw [Finset.sum_eq_zero (fun i hi => by
          simp [Finset.mem_range.mp hi]), zero_add] at h
        exact hsumm.hasSum.unique h
    _ = 2 * (1 / 2 : ℝ) ^ N := by
        have h1 : (∑' n : ℕ, (1 / 2 : ℝ) ^ (n + N))
            = (1 / 2) ^ N * ∑' n : ℕ, (1 / 2 : ℝ) ^ n := by
          rw [← tsum_mul_left]
          apply tsum_congr
          intro n
          rw [pow_add, mul_comm]
        rw [h1, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        norm_num
        ring

/-- v 连续。 -/
theorem cbcV_continuous : Continuous cbcV := by
  rw [continuous_iff_continuousAt]
  intro f
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one
    (show (0:ℝ) < ε / 2 by positivity) (by norm_num : (1/2:ℝ) < 1)
  have hev : ∀ᶠ g in 𝓝 f, ∀ i < N, g i = f i := by
    have h : ∀ᶠ g in 𝓝 f, ∀ i ∈ Finset.range N, g i = f i := by
      rw [Filter.eventually_all_finset]
      intro i _
      exact (continuous_apply i).continuousAt.eventually
        ((isOpen_discrete {f i}).mem_nhds rfl)
    filter_upwards [h] with g hg i hi
    exact hg i (Finset.mem_range.mpr hi)
  filter_upwards [hev] with g hg
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (cbcV_norm_sub_le hg) ?_
  linarith [hN]

/-- 某坐标不同则相应前缀不同。 -/
theorem cbc_prefix_ne {f g : ℕ → ℕ} {i : ℕ} (h : f i ≠ g i) :
    (List.range (i + 1)).map f ≠ (List.range (i + 1)).map g := by
  intro hmap
  apply h
  have h1 : ((List.range (i + 1)).map f)[i]? = f i := by simp
  have h2 : ((List.range (i + 1)).map g)[i]? = g i := by simp
  rw [hmap] at h1
  rw [h1] at h2
  exact Option.some.inj h2

/-- v 单射。 -/
theorem cbcV_injective : Function.Injective cbcV := by
  intro f g hfg
  by_contra hne
  obtain ⟨i, hi⟩ : ∃ i, f i ≠ g i := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  have hge := cbcV_norm_sub_ge (cbc_prefix_ne hi)
  rw [hfg, sub_self, norm_zero] at hge
  exact (not_le.mpr (by positivity)) hge

/-- v(u_j) → v(f) 蕴含 u_j → f（前缀最终稳定）。 -/
theorem cbcV_tendsto_of_tendsto {u : ℕ → ℕ → ℕ} {f : ℕ → ℕ}
    (h : Tendsto (fun j => cbcV (u j)) atTop (𝓝 (cbcV f))) :
    Tendsto u atTop (𝓝 f) := by
  rw [tendsto_pi_nhds]
  intro i
  apply tendsto_nhds_of_eventually_eq
  by_contra hnot
  rw [Filter.not_eventually] at hnot
  have hev : ∀ᶠ j in atTop,
      dist (cbcV (u j)) (cbcV f) < (1 / 2 : ℝ) ^ (i + 1) :=
    Metric.tendsto_nhds.mp h _ (by positivity)
  obtain ⟨j, hjne, hjdist⟩ := (hnot.and_eventually hev).exists
  have hge := cbcV_norm_sub_ge (cbc_prefix_ne hjne)
  rw [dist_eq_norm] at hjdist
  linarith

/-- v 的像闭。 -/
theorem cbcV_isClosed_range : IsClosed (Set.range cbcV) := by
  rw [← isSeqClosed_iff_isClosed]
  intro u y hu hy
  have hu' : ∀ n, ∃ a, cbcV a = u n := hu
  choose f hf using hu'
  -- 每坐标最终恒定。
  have hconst : ∀ i, ∃ a, ∀ᶠ j in atTop, f j i = a := by
    intro i
    have hcauchy : CauchySeq (fun j => cbcV (f j)) := by
      have : (fun j => cbcV (f j)) = u := funext hf
      rw [this]
      exact hy.cauchySeq
    obtain ⟨J, hJ⟩ := Metric.cauchySeq_iff.mp hcauchy
      ((1 / 2 : ℝ) ^ (i + 1)) (by positivity)
    refine ⟨f J i, Filter.eventually_atTop.mpr ⟨J, fun j hj => ?_⟩⟩
    by_contra hne
    have hge := cbcV_norm_sub_ge (cbc_prefix_ne hne)
    have hdist := hJ j hj J le_rfl
    rw [dist_eq_norm] at hdist
    linarith
  choose a ha using hconst
  have hlim : Tendsto f atTop (𝓝 a) := by
    rw [tendsto_pi_nhds]
    intro i
    exact tendsto_nhds_of_eventually_eq (ha i)
  have hlim2 : Tendsto (fun j => cbcV (f j)) atTop (𝓝 (cbcV a)) :=
    (cbcV_continuous.tendsto a).comp hlim
  have hyeq : y = cbcV a := by
    have h1 : Tendsto u atTop (𝓝 (cbcV a)) := by
      have heq : u = fun j => cbcV (f j) := funext (fun j => (hf j).symm)
      rw [heq]
      exact hlim2
    exact tendsto_nhds_unique hy h1
  exact ⟨a, hyeq.symm⟩

/-- 紧集在 v 下的原像紧。 -/
theorem cbcV_isCompact_preimage {K : Set cbcH} (hK : IsCompact K) :
    IsCompact (cbcV ⁻¹' K) := by
  apply IsSeqCompact.isCompact
  intro u hu
  obtain ⟨y, hyK, φ, hφmono, hφlim⟩ :=
    hK.tendsto_subseq (fun j => hu j)
  obtain ⟨f, hf⟩ : y ∈ Set.range cbcV :=
    cbcV_isClosed_range.isSeqClosed (fun j => ⟨u (φ j), rfl⟩) hφlim
  refine ⟨f, ?_, φ, hφmono, ?_⟩
  · show cbcV f ∈ K
    rw [hf]
    exact hyK
  · apply cbcV_tendsto_of_tendsto
    rw [hf]
    exact hφlim

/-- Baire 空间紧集逐点有界。 -/
theorem cbc_compact_pointwise_bounded {K : Set (ℕ → ℕ)}
    (hK : IsCompact K) :
    ∃ u : ℕ → ℕ, ∀ f ∈ K, ∀ n, f n ≤ u n := by
  have hfin : ∀ n, ((fun f : ℕ → ℕ => f n) '' K).Finite := by
    intro n
    exact (hK.image (continuous_apply n)).finite_of_discrete
  refine ⟨fun n => ∑ x ∈ (hfin n).toFinset, x, fun f hf n => ?_⟩
  apply Finset.single_le_sum (fun x _ => Nat.zero_le x)
  simp only [Set.Finite.mem_toFinset, Set.mem_image]
  exact ⟨f, hf, rfl⟩

/-- {v_f} 线性无关。 -/
theorem cbcV_linearIndependent {ℱ : Set (ℕ → ℕ)} :
    LinearIndependent ℝ (fun f : ℱ => cbcV f.1) := by
  classical
  rw [linearIndependent_iff']
  intro s coeff hsum f hf
  -- 取 f 的足够长唯一前缀。
  have hchoice : ∀ g : ℱ, g ∈ s → g ≠ f →
      ∃ i, f.1 i ≠ g.1 i := by
    intro g _ hne
    by_contra hall
    push Not at hall
    exact hne (Subtype.ext (funext fun i => (hall i).symm))
  choose idx hidx using hchoice
  set N : ℕ := (s.sup (fun g => if h : g ∈ s ∧ g ≠ f
    then idx g h.1 h.2 else 0)) + 1 with hN
  set t : List ℕ := (List.range N).map f.1 with ht
  have hcoord : ∀ g : ℱ, g ∈ s →
      cbcV g.1 t = if g = f then (1 / 2 : ℝ) ^ N else 0 := by
    intro g hg
    by_cases hgf : g = f
    · rw [if_pos hgf, cbcV_apply,
        if_pos ⟨N - 1, by
          rw [hgf]
          simp only [ht]
          rw [Nat.sub_add_cancel (by omega : 1 ≤ N)]⟩]
      simp [ht]
    · rw [if_neg hgf, cbcV_apply, if_neg]
      rintro ⟨n, hn⟩
      have hi := hidx g hg hgf
      have hlen : N = n + 1 := by
        have h1 : t.length = N := by simp [ht]
        have h2 : t.length = n + 1 := by rw [hn]; simp
        omega
      have hprefix : (List.range (idx g hg hgf + 1)).map f.1
          = (List.range (idx g hg hgf + 1)).map g.1 := by
        have hle : idx g hg hgf + 1 ≤ N := by
          have hle2 := Finset.le_sup (f := fun g => if h : g ∈ s ∧ g ≠ f
              then idx g h.1 h.2 else 0) hg
          rw [dif_pos (⟨hg, hgf⟩ : g ∈ s ∧ g ≠ f)] at hle2
          omega
        -- 长前缀相等蕴含短前缀相等：取前 idx+1 个元素。
        have htake := congrArg (List.take (idx g hg hgf + 1)) hn
        rw [ht, ← List.map_take, ← List.map_take, List.take_range,
          List.take_range, Nat.min_eq_left hle,
          Nat.min_eq_left (by omega : idx g hg hgf + 1 ≤ n + 1)] at htake
        exact htake
      exact cbc_prefix_ne hi hprefix
  -- 坐标求值给出系数为零。
  have heval := congrArg (cbcEval t) hsum
  simp only [map_sum, map_smul, smul_eq_mul, map_zero] at heval
  have hterm : ∀ g : ℱ, g ∈ s →
      coeff g * cbcEval t (cbcV g.1)
        = if g = f then coeff f * (1 / 2 : ℝ) ^ N else 0 := by
    intro g hg
    have h0 : cbcEval t (cbcV g.1) = cbcV g.1 t := rfl
    rw [h0, hcoord g hg]
    by_cases hgf : g = f
    · rw [if_pos hgf, if_pos hgf, hgf]
    · rw [if_neg hgf, if_neg hgf, mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' s f] at heval
  simp only [hf, if_true] at heval
  have hpos : (0:ℝ) < (1 / 2) ^ N := by positivity
  exact (mul_eq_zero.mp heval).resolve_right (ne_of_gt hpos)

/-- §5 上界：𝔟 是坏例基数（ℓ² 中 v_f 构造，取 span 闭包
为可分 Banach 空间）。 -/
theorem cbcBad_bCard : cbcBad bCard := by
  classical
  obtain ⟨ℱ, hℱunbounded, hℱcard⟩ := exists_unbounded_card_eq
  set S : Submodule ℝ cbcH :=
    (Submodule.span ℝ (Set.range cbcV)).topologicalClosure with hS
  have hmemS : ∀ f, cbcV f ∈ S := fun f =>
    Submodule.le_topologicalClosure _
      (Submodule.subset_span ⟨f, rfl⟩)
  set B0 : Set S := {x | ∃ f ∈ ℱ, cbcV f = x.1} with hB0
  have hsep : TopologicalSpace.SeparableSpace S := by
    have h1 : TopologicalSpace.IsSeparable (S : Set cbcH) := by
      rw [hS, Submodule.topologicalClosure_coe]
      exact (TopologicalSpace.isSeparable_range cbcV_continuous).span.closure
    exact h1.separableSpace
  have hcomplete : CompleteSpace S := by
    rw [hS]
    infer_instance
  -- B0 与 ℱ 等势。
  set e : ℱ → B0 := fun f =>
    ⟨⟨cbcV f.1, hmemS f.1⟩, f.1, f.2, rfl⟩ with he
  have hebijective : Function.Bijective e := by
    constructor
    · intro f g hfg
      apply Subtype.ext
      apply cbcV_injective
      have h1 : (e f).1.1 = (e g).1.1 := congrArg (fun x : B0 => x.1.1) hfg
      exact h1
    · rintro ⟨x, f, hfℱ, hf⟩
      exact ⟨⟨f, hfℱ⟩, Subtype.ext (Subtype.ext hf)⟩
  refine ⟨ℝ, S, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, hcomplete, hsep, B0, ∅, ?_,
    Set.empty_subset _, Set.countable_empty, ?_, ?_⟩
  · -- 线性无关：经等势转移。
    apply LinearIndependent.of_comp S.subtype
    have hfam : (⇑S.subtype ∘ fun b : B0 => (b : S))
        = fun b => cbcV ((Equiv.ofBijective e hebijective).symm b).1 := by
      funext b
      obtain ⟨x, f, hfℱ, hf⟩ := b
      have hsymm : (Equiv.ofBijective e hebijective).symm ⟨x, f, hfℱ, hf⟩
          = ⟨f, hfℱ⟩ := by
        apply (Equiv.ofBijective e hebijective).injective
        simp [he, hf]
      simp only [Function.comp_apply, Submodule.subtype_apply]
      rw [hsymm]
      exact hf.symm
    rw [hfam]
    exact cbcV_linearIndependent.comp _
      (EquivLike.injective _)
  · rw [← hℱcard]
    exact Cardinal.mk_congr (Equiv.ofBijective e hebijective).symm
  · rintro ⟨K, hK, hcover⟩
    -- 紧覆盖拉回 Baire 空间给出逐点界，与无界矛盾。
    have hprecompact : ∀ i, IsCompact (cbcV ⁻¹' (Subtype.val '' K i)) :=
      fun i => cbcV_isCompact_preimage
        ((hK i).1.image continuous_subtype_val)
    choose u hu using fun i =>
      cbc_compact_pointwise_bounded (hprecompact i)
    apply hℱunbounded
    refine ⟨fun n => (Finset.range (n + 1)).sup (fun i => u i n),
      fun f hfℱ => ?_⟩
    have hfB0 : (e ⟨f, hfℱ⟩).1 ∈ B0 \ ∅ := ⟨(e ⟨f, hfℱ⟩).2, by simp⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcover hfB0)
    have hfpre : f ∈ cbcV ⁻¹' (Subtype.val '' K i) :=
      ⟨(e ⟨f, hfℱ⟩).1, hi, rfl⟩
    rw [Filter.EventuallyLE, Filter.eventually_atTop]
    exact ⟨i, fun n hn => le_trans (hu i f hfpre n)
      (Finset.le_sup (f := fun i => u i n)
        (Finset.mem_range.mpr (by omega)))⟩

/-- 𝔭 ≤ 𝔟'：坏例基数至少 𝔭。 -/
theorem pCard_le_bpCard : pCard ≤ bpCard := by
  apply le_csInf ⟨bCard, cbcBad_bCard⟩
  rintro κ ⟨𝕜, X, _, _, _, _, _, _, _, B, C, hB, hC, hCcount, hκ, hbad⟩
  by_contra hlt
  push Not at hlt
  -- 恢复实例后用主覆盖定理。
  letI : RCLike 𝕜 := ‹_›
  letI : NormedAddCommGroup X := ‹_›
  letI : NormedSpace 𝕜 X := ‹_›
  letI : NormedSpace ℝ X := ‹_›
  letI : IsScalarTower ℝ 𝕜 X := ‹_›
  letI : CompleteSpace X := ‹_›
  letI : TopologicalSpace.SeparableSpace X := ‹_›
  exact hbad (cbc_cover hB hC hCcount (hκ ▸ hlt))

/-- 𝔟' ≤ 𝔟。 -/
theorem bpCard_le_bCard : bpCard ≤ bCard :=
  csInf_le' cbcBad_bCard

/-- 夹逼 𝔭 ≤ 𝔟' ≤ 𝔟（原文主结论）。 -/
theorem cbc_sandwich : pCard ≤ bpCard ∧ bpCard ≤ bCard :=
  ⟨pCard_le_bpCard, bpCard_le_bCard⟩

/-- Martin 公理（ccc 偏序版）。 -/
def cbcMA : Prop :=
  ∀ (P : Type) [PartialOrder P],
    (∀ A : Set P, A.Pairwise
      (fun a b => ¬ ∃ c, c ≤ a ∧ c ≤ b) → A.Countable) →
    ∀ D : Set (Set P), #D < cCard →
      (∀ d ∈ D, ∀ p, ∃ q ∈ d, q ≤ p) →
    ∃ G : Set P, G.Nonempty ∧ (∀ a ∈ G, ∀ b, a ≤ b → b ∈ G)
      ∧ (∀ a ∈ G, ∀ b ∈ G, ∃ c ∈ G, c ≤ a ∧ c ≤ b)
      ∧ ∀ d ∈ D, (G ∩ d).Nonempty

theorem cCard_eq_continuum : cCard = 𝔠 := by
  simp [cCard, Cardinal.mk_arrow, Cardinal.aleph0_power_aleph0]


/-- MA 论证的 σ-中心偏序：有限对 (s, F)，F ⊆ ℱ。 -/
def cbcPoset (ℱ : Set (Set ℕ)) : Type :=
  {p : Finset ℕ × Finset (Set ℕ) // ↑p.2 ⊆ ℱ}

instance (ℱ : Set (Set ℕ)) : PartialOrder (cbcPoset ℱ) :=
  { le := fun q p => p.1.1 ⊆ q.1.1 ∧ p.1.2 ⊆ q.1.2
      ∧ (q.1.1 : Set ℕ) \ (p.1.1 : Set ℕ)
        ⊆ ⋂₀ (p.1.2 : Set (Set ℕ))
    lt := fun q p => (p.1.1 ⊆ q.1.1 ∧ p.1.2 ⊆ q.1.2
      ∧ (q.1.1 : Set ℕ) \ (p.1.1 : Set ℕ)
        ⊆ ⋂₀ (p.1.2 : Set (Set ℕ)))
      ∧ ¬ (q.1.1 ⊆ p.1.1 ∧ q.1.2 ⊆ p.1.2
      ∧ (p.1.1 : Set ℕ) \ (q.1.1 : Set ℕ)
        ⊆ ⋂₀ (q.1.2 : Set (Set ℕ)))
    lt_iff_le_not_ge := fun q p => Iff.rfl
    le_refl := fun p => ⟨Finset.Subset.refl _, Finset.Subset.refl _,
      by rw [Set.diff_self]; exact Set.empty_subset _⟩
    le_trans := by
      rintro q r p ⟨h1, h2, h3⟩ ⟨h4, h5, h6⟩
      refine ⟨Finset.Subset.trans h4 h1, Finset.Subset.trans h5 h2,
        fun x hx => ?_⟩
      by_cases hxr : x ∈ r.1.1
      · exact h6 ⟨Finset.mem_coe.mpr hxr, hx.2⟩
      · have hmem := h3 ⟨hx.1, fun h => hxr (Finset.mem_coe.mp h)⟩
        intro A hA
        exact hmem A (h5 hA)
    le_antisymm := by
      rintro q p ⟨h1, h2, -⟩ ⟨h3, h4, -⟩
      exact Subtype.ext (Prod.ext (Finset.Subset.antisymm h3 h1)
        (Finset.Subset.antisymm h4 h2)) }

/-- §5：MA 蕴含 𝔭 = 𝔠（σ-中心偏序论证）。 -/
theorem cbcMA_pCard_eq (hMA : cbcMA) : pCard = cCard := by
  classical
  apply le_antisymm pCard_le_cCard
  by_contra hlt
  push Not at hlt
  obtain ⟨ℱ, hℱFIP, hℱno, hℱcard⟩ := exists_no_pseudo_card_eq
  have hℱlt : #ℱ < cCard := hℱcard ▸ hlt
  -- 偏序：有限对 (s, F)，F ⊆ ℱ。
  -- ccc：同 s 的条件相容。
  have hccc : ∀ A : Set (cbcPoset ℱ), A.Pairwise
      (fun a b => ¬ ∃ c, c ≤ a ∧ c ≤ b) → A.Countable := by
    intro A hA
    have hinj : Set.InjOn (fun p : cbcPoset ℱ => p.1.1) A := by
      intro p hp q hq hpq
      by_contra hne
      apply hA hp hq hne
      refine ⟨⟨⟨p.1.1, p.1.2 ∪ q.1.2⟩, ?_⟩, ⟨?_, ?_⟩⟩
      · intro A hA
        simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at hA
        rcases hA with hA | hA
        · exact p.2 hA
        · exact q.2 hA
      · exact ⟨Finset.Subset.refl _, Finset.subset_union_left, by simp⟩
      · refine ⟨hpq.symm.subset, Finset.subset_union_right, ?_⟩
        simp [hpq]
    exact (Set.mapsTo_univ _ _).countable_of_injOn hinj
      Set.countable_univ
  -- 稠密集族。
  set DA : Set ℕ → Set (cbcPoset ℱ) := fun A => {p | A ∈ p.1.2} with hDA
  set Dm : ℕ → Set (cbcPoset ℱ) := fun m => {p | m ≤ p.1.1.card} with hDm
  set D : Set (Set (cbcPoset ℱ)) := DA '' ℱ ∪ Dm '' Set.univ with hD
  have hDcard : #D < cCard := by
    refine lt_of_le_of_lt (le_trans (Cardinal.mk_union_le _ _)
      (add_le_add Cardinal.mk_image_le
        (le_trans Cardinal.mk_image_le
          (le_of_eq (show #(Set.univ : Set ℕ) = ℵ₀ by simp))))) ?_
    apply Cardinal.add_lt_of_lt _ hℱlt
    · rw [cCard_eq_continuum]
      exact Cardinal.aleph0_lt_continuum
    · rw [cCard_eq_continuum]
      exact Cardinal.aleph0_lt_continuum.le
  have hDdense : ∀ d ∈ D, ∀ p, ∃ q ∈ d, q ≤ p := by
    intro d hd p
    rcases hd with ⟨A, hAℱ, rfl⟩ | ⟨m, -, rfl⟩
    · -- 加入 A。
      refine ⟨⟨⟨p.1.1, insert A p.1.2⟩, ?_⟩, ?_,
        ⟨Finset.Subset.refl _, Finset.subset_insert _ _, by
          rw [Set.diff_self]; exact Set.empty_subset _⟩⟩
      · intro B hB
        simp only [Finset.coe_insert, Set.mem_insert_iff,
          Finset.mem_coe] at hB
        rcases hB with rfl | hB
        · exact hAℱ
        · exact p.2 hB
      · exact Finset.mem_insert_self A _
    · -- 扩大 s。
      have hinf : (⋂₀ (p.1.2 : Set (Set ℕ))).Infinite :=
        hℱFIP p.1.2 p.2
      obtain ⟨t, ht, htcard⟩ := hinf.exists_subset_card_eq m
      refine ⟨⟨⟨p.1.1 ∪ t, p.1.2⟩, p.2⟩, ?_,
        ⟨Finset.subset_union_left, Finset.Subset.refl _, ?_⟩⟩
      · calc m = t.card := htcard.symm
          _ ≤ (p.1.1 ∪ t).card :=
            Finset.card_le_card Finset.subset_union_right
      · intro x hx
        exact ht (Finset.mem_coe.mp (by
          have := hx.1
          simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at this
          rcases this with h | h
          · exact absurd h hx.2
          · exact h))
  obtain ⟨G, hGne, -, hGdir, hGmeet⟩ := hMA (cbcPoset ℱ) hccc D hDcard hDdense
  -- 伪交为滤子第一坐标之并。
  set Pset : Set ℕ := ⋃ p ∈ G, ↑p.1.1 with hPset
  apply hℱno
  refine ⟨Pset, ?_, fun A hAℱ => ?_⟩
  · -- 无穷：与每个 Dm 相交。
    by_contra hfin
    rw [Set.not_infinite] at hfin
    obtain ⟨p, hpG, hpm⟩ := hGmeet (Dm (hfin.toFinset.card + 1))
      (Or.inr ⟨_, Set.mem_univ _, rfl⟩)
    have hsub : p.1.1 ⊆ hfin.toFinset := by
      intro x hx
      simp only [Set.Finite.mem_toFinset]
      exact Set.mem_biUnion hpG (Finset.mem_coe.mpr hx)
    have := Finset.card_le_card hsub
    simp only [hDm, Set.mem_setOf_eq] at hpm
    omega
  · -- 几乎包含于 A。
    obtain ⟨p, hpG, hpA⟩ := hGmeet (DA A) (Or.inl ⟨A, hAℱ, rfl⟩)
    refine Set.Finite.subset (s := ↑p.1.1) (Finset.finite_toSet _) ?_
    intro x hx
    obtain ⟨q, hqG, hxq⟩ := Set.mem_iUnion₂.mp hx.1
    obtain ⟨r, hrG, hrp, hrq⟩ := hGdir p hpG q hqG
    by_contra hxnot
    apply hx.2
    have hxr : x ∈ r.1.1 := hrq.1 (Finset.mem_coe.mp hxq)
    have hmem := hrp.2.2 ⟨Finset.mem_coe.mpr hxr, hxnot⟩
    exact hmem A hpA

/-- §5 结论：MA ⟹ 𝔟' = 𝔟 = 𝔭 = 𝔠。 -/
theorem cbcMA_eq (hMA : cbcMA) :
    bpCard = bCard ∧ bCard = pCard ∧ pCard = cCard := by
  have hp := cbcMA_pCard_eq hMA
  have h1 : bpCard = cCard :=
    le_antisymm (le_trans bpCard_le_bCard bCard_le_cCard)
      (hp ▸ pCard_le_bpCard)
  have h2 : bCard = cCard :=
    le_antisymm bCard_le_cCard (hp ▸ pCard_le_bCard)
  exact ⟨by rw [h1, h2], by rw [h2, hp], hp⟩

end Cbc
