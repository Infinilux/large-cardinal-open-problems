/-
球覆盖数基础（adjacent-math/ball-covering-banach 整题形式化之一）。

原文 `SharpSubspaceIncrease.md` §1：`b(X)` 为覆盖实有限维赋范空间 `X`
单位球面所需、不含原点的开球的最少个数。本文件给出定义、下界
`b(X) ≥ dim X + 1`（原文 §1 论证）、上界 `b(X) ≤ 2 dim X`
（原文引经典结果并给出暴露泛函路线；此处用暴露泛函对维数归纳证明：
暴露泛函的两个帽各用一个球、核超平面用归纳假设）、以及线性等距
不变性。无 sorry、无自定义公理。
-/
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.MetricSpace.ProperSpace

namespace Bc

open Metric

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- `m` 个不含原点的开球覆盖单位球面（原文 Definition 1.1 的编码）。 -/
def bc_cover (X : Type*) [NormedAddCommGroup X] (m : ℕ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (c : ι → X) (r : ι → ℝ),
    Fintype.card ι = m ∧
    (∀ i, (0 : X) ∉ Metric.ball (c i) (r i)) ∧
    ∀ x : X, ‖x‖ = 1 → ∃ i, x ∈ Metric.ball (c i) (r i)

/-- 加强版：半径严格小于中心范数（原文构造均满足此条）。 -/
def bc_cover_strict (X : Type*) [NormedAddCommGroup X] (m : ℕ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (c : ι → X) (r : ι → ℝ),
    Fintype.card ι = m ∧
    (∀ i, r i < ‖c i‖) ∧
    ∀ x : X, ‖x‖ = 1 → ∃ i, x ∈ Metric.ball (c i) (r i)

/-- 球覆盖数 `b(X)`。 -/
noncomputable def bc_b (X : Type*) [NormedAddCommGroup X] : ℕ :=
  sInf {m | bc_cover X m}

lemma bc_cover_of_strict {m : ℕ} (h : bc_cover_strict X m) : bc_cover X m := by
  obtain ⟨ι, hι, c, r, hcard, hr, hcov⟩ := h
  exact ⟨ι, hι, c, r, hcard, fun i hi => by
    rw [Metric.mem_ball, dist_comm, dist_zero_right] at hi
    exact absurd hi (not_lt.mpr (hr i).le), hcov⟩

lemma bc_b_le_of_cover {m : ℕ} (h : bc_cover X m) : bc_b X ≤ m :=
  Nat.sInf_le h

lemma bc_le_b_of_forall {n : ℕ} (hne : ∃ m, bc_cover X m)
    (h : ∀ m, bc_cover X m → n ≤ m) : n ≤ bc_b X :=
  h _ ((Nat.sInf_mem (s := {m | bc_cover X m}) (by obtain ⟨m, hm⟩ := hne; exact ⟨m, hm⟩)))

/-- 原文 §1 下界：`d` 维空间（`d ≥ 1`）的球面覆盖至少需 `d + 1` 个球。
每个避原点球给出一个范一泛函，球内点处泛函为正；若球数 `≤ d`，
这些泛函有公共非正方向，归一化后与覆盖矛盾。 -/
lemma bc_succ_le_of_cover [FiniteDimensional ℝ X] {d m : ℕ}
    (hd : Module.finrank ℝ X = d) (hd1 : 1 ≤ d) (h : bc_cover X m) : d + 1 ≤ m := by
  classical
  obtain ⟨ι, hι, c, r, hcard, h0, hcov⟩ := h
  by_contra hlt
  push Not at hlt
  -- 只看真正碰到球面的球；其中心非零。
  set S := {i : ι // ∃ x : X, ‖x‖ = 1 ∧ x ∈ Metric.ball (c i) (r i)} with hS
  have hcne : ∀ i : S, c i.1 ≠ 0 := by
    rintro ⟨i, x, hx, hxi⟩ hci
    apply h0 i
    rw [Metric.mem_ball, hci, dist_zero_right] at hxi ⊢
    rw [hx] at hxi
    exact lt_trans (by norm_num) hxi
  have hSne : Nonempty S := by
    obtain ⟨x, hx⟩ : ∃ x : X, x ≠ 0 := by
      by_contra hcon
      push Not at hcon
      have : Subsingleton X := ⟨fun a b => by rw [hcon a, hcon b]⟩
      rw [Module.finrank_zero_of_subsingleton] at hd
      omega
    have hx1 : ‖‖x‖⁻¹ • x‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
    obtain ⟨i, hi⟩ := hcov (‖x‖⁻¹ • x) hx1
    exact ⟨⟨i, ‖x‖⁻¹ • x, hx1, hi⟩⟩
  -- 每个这种球的中心取范一泛函。
  have hex : ∀ i : S, ∃ f : StrongDual ℝ X, ‖f‖ = 1 ∧ f (c i.1) = ‖c i.1‖ :=
    fun i => exists_dual_vector ℝ (c i.1) (norm_ne_zero_iff.mpr (hcne i))
  choose f hf1 hfc using hex
  -- 线性映射 `x ↦ (f_i x)_i`。
  set Φ : X →ₗ[ℝ] (S → ℝ) := LinearMap.pi (fun i => (f i).toLinearMap) with hΦ
  have hΦapply : ∀ (x : X) (i : S), Φ x i = f i x := fun x i => rfl
  -- 找非零 `z` 使所有 `f_i z ≤ 0`。
  obtain ⟨z, hz0, hz⟩ : ∃ z : X, z ≠ 0 ∧ ∀ i : S, f i z ≤ 0 := by
    by_cases hker : ∃ z : X, z ≠ 0 ∧ Φ z = 0
    · obtain ⟨z, hz0, hzΦ⟩ := hker
      exact ⟨z, hz0, fun i => by
        have := congrFun hzΦ i
        rw [hΦapply] at this
        simp [this]⟩
    · push Not at hker
      have hinj : Function.Injective Φ := by
        rw [← LinearMap.ker_eq_bot]
        rw [Submodule.eq_bot_iff]
        intro z hz
        rw [LinearMap.mem_ker] at hz
        by_contra hz0
        exact hker z hz0 hz
      have hcardS : Fintype.card S ≤ m := by
        calc Fintype.card S ≤ Fintype.card ι := Fintype.card_subtype_le _
          _ = m := hcard
      have hle : d ≤ Fintype.card S := by
        have h1 := LinearMap.finrank_le_finrank_of_injective hinj
        rwa [hd, Module.finrank_fintype_fun_eq_card] at h1
      have heq : Fintype.card S = d := by omega
      -- `Φ` 单射且两边维数相等，故满射；取 `-1` 的原像。
      have hrange : LinearMap.range Φ = ⊤ := by
        apply Submodule.eq_top_of_finrank_eq
        rw [LinearMap.finrank_range_of_inj hinj, hd,
          Module.finrank_fintype_fun_eq_card, heq]
      obtain ⟨z, hzΦ⟩ := LinearMap.range_eq_top.mp hrange (fun _ => -1)
      refine ⟨z, fun hz0 => ?_, fun i => ?_⟩
      · rw [hz0, map_zero] at hzΦ
        have := congrFun hzΦ (Classical.choice hSne)
        simp at this
      · have := congrFun hzΦ i
        rw [hΦapply] at this
        rw [this]; norm_num
  -- 归一化后被某个球覆盖，该球处泛函为正，矛盾。
  set u := ‖z‖⁻¹ • z with hu
  have hu1 : ‖u‖ = 1 := by
    rw [hu, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg z)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz0)]
  obtain ⟨i, hi⟩ := hcov u hu1
  obtain ⟨hiS, hhiS⟩ : ∃ j : S, j.1 = i := ⟨⟨i, u, hu1, hi⟩, rfl⟩
  have hpos : 0 < f hiS u := by
    have hr : r i ≤ ‖c i‖ := by
      by_contra hcon
      push Not at hcon
      exact h0 i (by
        rw [Metric.mem_ball, dist_comm, dist_zero_right]; exact hcon)
    rw [Metric.mem_ball, dist_eq_norm] at hi
    have h1 : f hiS (c i) = ‖c i‖ := by rw [← hhiS]; exact hfc hiS
    have h2 : f hiS (c i - u) ≤ ‖c i - u‖ := by
      calc f hiS (c i - u) ≤ ‖f hiS (c i - u)‖ := by rw [Real.norm_eq_abs]; exact le_abs_self _
        _ ≤ ‖f hiS‖ * ‖c i - u‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖c i - u‖ := by rw [hf1 hiS, one_mul]
    have h3 : ‖c i - u‖ < r i := by
      rw [norm_sub_rev]; exact hi
    have h4 : f hiS u = f hiS (c i) - f hiS (c i - u) := by
      rw [map_sub]; ring
    linarith
  have hnonpos : f hiS u ≤ 0 := by
    rw [hu, map_smul]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (norm_nonneg z)) (hz hiS)
  linarith


/-- 暴露泛函存在：对偶单位球上取欧氏范数（基坐标平方和）最大者 `f`，
则 `s = Σ f(b_i) b_i` 方向严格暴露 `f`。原文 §1 暴露泛函路线的核心。 -/
lemma bc_exists_exposed [FiniteDimensional ℝ X] [Nontrivial X] :
    ∃ (f : StrongDual ℝ X) (s : X), ‖f‖ = 1 ∧ ‖s‖ = 1 ∧ f s = 1 ∧
      ∀ w : StrongDual ℝ X, ‖w‖ ≤ 1 → w ≠ f → w s < 1 := by
  classical
  set b := Module.finBasis ℝ X with hb
  -- 欧氏平方范数（基坐标）。
  set E2 : StrongDual ℝ X → ℝ := fun w => ∑ i, (w (b i)) ^ 2 with hE2
  have hE2cont : Continuous E2 := by
    rw [hE2]
    fun_prop
  have hK : IsCompact (Metric.closedBall (0 : StrongDual ℝ X) 1) :=
    isCompact_closedBall _ _
  obtain ⟨f, hfK, hfmax⟩ := hK.exists_isMaxOn ⟨0, by simp⟩ hE2cont.continuousOn
  rw [Metric.mem_closedBall, dist_zero_right] at hfK
  -- `f ≠ 0`：与某个范一泛函比较。
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  obtain ⟨w0, hw01, -⟩ := exists_dual_vector ℝ x (norm_ne_zero_iff.mpr hx)
  have hw0E : 0 < E2 w0 := by
    rw [hE2]
    apply Finset.sum_pos'
    · intro i _; positivity
    · by_contra hcon
      push Not at hcon
      have hw0ne : w0 ≠ 0 := by
        intro h
        rw [h, norm_zero] at hw01
        exact one_ne_zero hw01.symm
      apply hw0ne
      -- 所有基坐标为零则泛函为零。
      ext y
      have hy : y = ∑ i, (b.repr y i) • b i := (b.sum_repr y).symm
      rw [hy, map_sum]
      apply Finset.sum_eq_zero
      intro i _
      have hi := hcon i (Finset.mem_univ i)
      have hi0 : w0 (b i) = 0 := by
        have h0 : (w0 (b i)) ^ 2 = 0 := le_antisymm hi (sq_nonneg _)
        exact pow_eq_zero_iff (by norm_num : (2:ℕ) ≠ 0) |>.mp h0
      rw [map_smul, hi0, smul_zero]
  have hfE : 0 < E2 f :=
    lt_of_lt_of_le hw0E (hfmax (by rw [Metric.mem_closedBall, dist_zero_right, hw01]))
  have hfne : f ≠ 0 := by
    intro h
    rw [h] at hfE
    simp [hE2] at hfE
  have hf1 : ‖f‖ = 1 := by
    apply le_antisymm hfK
    by_contra hlt
    push Not at hlt
    -- 放大到球面使 `E2` 更大，矛盾。
    set t := ‖f‖⁻¹ with ht
    have ht1 : 1 < t := by
      rw [ht, one_lt_inv₀ (norm_pos_iff.mpr hfne)]; exact hlt
    have hmem : t • f ∈ Metric.closedBall (0 : StrongDual ℝ X) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg f))]
      exact le_of_eq (inv_mul_cancel₀ (norm_ne_zero_iff.mpr hfne))
    have hle : E2 (t • f) ≤ E2 f := hfmax hmem
    have hscale : E2 (t • f) = t ^ 2 * E2 f := by
      rw [hE2, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [ContinuousLinearMap.smul_apply, smul_eq_mul, mul_pow]
    rw [hscale] at hle
    have : E2 f < t ^ 2 * E2 f := by
      nth_rewrite 1 [← one_mul (E2 f)]
      apply mul_lt_mul_of_pos_right _ hfE
      nlinarith
    linarith
  -- 暴露方向 `s₀ = Σ f(b_i) • b_i`，`w s₀ = Σ f(b_i) w(b_i)`。
  set s0 : X := ∑ i, (f (b i)) • b i with hs0
  have hws0 : ∀ w : StrongDual ℝ X, w s0 = ∑ i, f (b i) * w (b i) := by
    intro w
    rw [hs0, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul, smul_eq_mul]
  have hfs0 : f s0 = E2 f := by
    rw [hws0, hE2]
    apply Finset.sum_congr rfl
    intro i _
    rw [sq]
  have hkey : ∀ w : StrongDual ℝ X, ‖w‖ ≤ 1 → w ≠ f → w s0 < f s0 := by
    intro w hw hwf
    have hmem : w ∈ Metric.closedBall (0 : StrongDual ℝ X) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right]; exact hw
    have hle : E2 w ≤ E2 f := hfmax hmem
    -- 恒等式 `E2 w = E2 f + 2 (w s₀ - f s₀) + E2 (w - f)`。
    have hid : E2 w = E2 f + 2 * (w s0 - f s0) + E2 (w - f) := by
      have hsum : E2 w - E2 f - E2 (w - f) = 2 * (w s0 - f s0) := by
        rw [hws0, hfs0]
        simp only [hE2]
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, mul_sub, Finset.mul_sum,
          Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        rw [ContinuousLinearMap.sub_apply]
        ring
      linarith
    have hpos : 0 < E2 (w - f) := by
      rw [hE2]
      apply Finset.sum_pos'
      · intro i _; positivity
      · by_contra hcon
        push Not at hcon
        apply hwf
        ext y
        have hy : y = ∑ i, (b.repr y i) • b i := (b.sum_repr y).symm
        have hcoord : ∀ i, w (b i) = f (b i) := by
          intro i
          have hi := hcon i (Finset.mem_univ i)
          rw [ContinuousLinearMap.sub_apply] at hi
          have h0 : (w (b i) - f (b i)) ^ 2 = 0 := le_antisymm hi (sq_nonneg _)
          have h1 : w (b i) - f (b i) = 0 :=
            pow_eq_zero_iff (by norm_num : (2:ℕ) ≠ 0) |>.mp h0
          linarith
        rw [hy, map_sum, map_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [map_smul, map_smul, hcoord i]
    linarith
  have hs0norm : ‖s0‖ = f s0 := by
    apply le_antisymm _ _
    · obtain ⟨w, hw, hws⟩ := exists_dual_vector'' ℝ s0
      have hle : w s0 ≤ f s0 := by
        by_cases hwf : w = f
        · rw [hwf]
        · exact (hkey w hw hwf).le
      rw [hws] at hle
      exact_mod_cast hle
    · calc f s0 ≤ ‖f s0‖ := by rw [Real.norm_eq_abs]; exact le_abs_self _
        _ ≤ ‖f‖ * ‖s0‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖s0‖ := by rw [hf1, one_mul]
  have hs0ne : s0 ≠ 0 := by
    intro h
    rw [h, map_zero] at hfs0
    linarith
  refine ⟨f, ‖s0‖⁻¹ • s0, hf1, ?_, ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg s0)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hs0ne)]
  · rw [map_smul, smul_eq_mul, ← hs0norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hs0ne)]
  · intro w hw hwf
    rw [map_smul, smul_eq_mul]
    have h1 : w s0 < ‖s0‖ := by rw [hs0norm]; exact hkey w hw hwf
    have h2 : (0:ℝ) < ‖s0‖ := norm_pos_iff.mpr hs0ne
    rw [inv_mul_lt_iff₀ h2]
    simpa using h1

/-- 帽引理：暴露泛函 `f` 的帽 `{x : ‖x‖ = 1, f x ≥ η}` 被球
`B(R s, R - η/2)` 覆盖（`R` 充分大），该球不含原点。 -/
lemma bc_cap_ball [FiniteDimensional ℝ X] {f : StrongDual ℝ X} {s : X}
    (hs : ‖s‖ = 1) (hfs : f s = 1)
    (hexp : ∀ w : StrongDual ℝ X, ‖w‖ ≤ 1 → w ≠ f → w s < 1)
    {η : ℝ} (hη : 0 < η) :
    ∃ R : ℝ, η / 2 < R ∧ ∀ x : X, ‖x‖ = 1 → η ≤ f x → ‖R • s - x‖ < R - η / 2 := by
  classical
  -- 远离 `f` 的泛函在 `s` 处有一致间隙 `γ`。
  obtain ⟨γ, hγ, hgap⟩ : ∃ γ : ℝ, 0 < γ ∧
      ∀ w : StrongDual ℝ X, ‖w‖ ≤ 1 → η / 4 ≤ ‖w - f‖ → w s ≤ 1 - γ := by
    set K := {w : StrongDual ℝ X | ‖w‖ ≤ 1 ∧ η / 4 ≤ ‖w - f‖} with hK
    have hKcomp : IsCompact K := by
      have hclosed : IsClosed K := by
        have hKeq : K = {w : StrongDual ℝ X | ‖w‖ ≤ 1} ∩
            {w : StrongDual ℝ X | η / 4 ≤ ‖w - f‖} := rfl
        rw [hKeq]
        apply IsClosed.inter
        · exact isClosed_le continuous_norm continuous_const
        · exact isClosed_le continuous_const ((continuous_id.sub continuous_const).norm)
      exact (isCompact_closedBall (0 : StrongDual ℝ X) 1).of_isClosed_subset hclosed
        (fun w hw => by
          rw [Metric.mem_closedBall, dist_zero_right]; exact hw.1)
    by_cases hKne : K.Nonempty
    · obtain ⟨w0, hw0K, hw0max⟩ := hKcomp.exists_isMaxOn hKne
        ((ContinuousLinearMap.apply ℝ ℝ s).continuous).continuousOn
      have hw0ne : w0 ≠ f := by
        intro h
        have h2 := hw0K.2
        rw [h, sub_self, norm_zero] at h2
        linarith
      have hlt : w0 s < 1 := hexp w0 hw0K.1 hw0ne
      exact ⟨1 - w0 s, by linarith, fun w hw1 hw2 =>
        by have hle : w s ≤ w0 s := hw0max (show w ∈ K from ⟨hw1, hw2⟩); linarith⟩
    · exact ⟨1, one_pos, fun w hw1 hw2 =>
        absurd ⟨w, hw1, hw2⟩ hKne⟩
  obtain ⟨R, hR1, hR2⟩ : ∃ R : ℝ, η / 2 < R ∧ 1 + η / 2 < R * γ := by
    obtain ⟨N, hN⟩ := exists_nat_gt ((1 + η / 2) / γ + η / 2)
    refine ⟨N, by
      have h1 : η / 2 ≤ (1 + η / 2) / γ + η / 2 := by
        have : (0:ℝ) ≤ (1 + η / 2) / γ :=
          div_nonneg (by linarith) hγ.le
        linarith
      exact lt_of_le_of_lt h1 hN, ?_⟩
    have h2 : (1 + η / 2) / γ < N := by
      have : (0:ℝ) ≤ η / 2 := by linarith
      linarith [hN]
    rw [div_lt_iff₀ hγ] at h2
    linarith
  refine ⟨R, hR1, fun x hx hfx => ?_⟩
  by_cases hz : R • s - x = 0
  · rw [hz, norm_zero]; linarith
  obtain ⟨w, hw1, hwz⟩ := exists_dual_vector ℝ (R • s - x) (norm_ne_zero_iff.mpr hz)
  have hnorm : ‖R • s - x‖ = w (R • s - x) := by simpa using hwz.symm
  rw [hnorm, map_sub, map_smul, smul_eq_mul]
  by_cases hnear : ‖w - f‖ < η / 4
  · have hws : w s ≤ 1 := by
      calc w s ≤ ‖w s‖ := by rw [Real.norm_eq_abs]; exact le_abs_self _
        _ ≤ ‖w‖ * ‖s‖ := ContinuousLinearMap.le_opNorm _ _
        _ = 1 := by rw [hw1, hs, mul_one]
    have hwx : f x - η / 4 < w x := by
      have h1 : (f - w) x ≤ ‖f - w‖ * ‖x‖ := by
        calc (f - w) x ≤ ‖(f - w) x‖ := by
              rw [Real.norm_eq_abs]; exact le_abs_self _
          _ ≤ ‖f - w‖ * ‖x‖ := ContinuousLinearMap.le_opNorm _ _
      rw [ContinuousLinearMap.sub_apply, hx, mul_one, ← norm_neg (f - w),
        neg_sub] at h1
      linarith
    have hRpos : (0:ℝ) < R := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hws hRpos.le]
  · push Not at hnear
    have hws : w s ≤ 1 - γ := hgap w hw1.le hnear
    have hwx : -1 ≤ w x := by
      have h1 : ‖w x‖ ≤ 1 := by
        calc ‖w x‖ ≤ ‖w‖ * ‖x‖ := ContinuousLinearMap.le_opNorm _ _
          _ = 1 := by rw [hw1, hx, mul_one]
      rw [Real.norm_eq_abs] at h1
      linarith [neg_abs_le (w x)]
    have hRpos : (0:ℝ) < R := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hws hRpos.le]


/-- 紧性余量：有限开球覆盖球面时有统一余量 `ε > 0`。 -/
lemma bc_margin [FiniteDimensional ℝ X] {ι : Type} [Fintype ι]
    {c : ι → X} {r : ι → ℝ}
    (hcov : ∀ x : X, ‖x‖ = 1 → ∃ i, x ∈ Metric.ball (c i) (r i)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x : X, ‖x‖ = 1 → ∃ i, dist x (c i) ≤ r i - ε := by
  classical
  by_cases hsph : ∃ x : X, ‖x‖ = 1
  · obtain ⟨x0, hx0⟩ := hsph
    obtain ⟨i0, -⟩ := hcov x0 hx0
    -- `g x = max_i (r i - dist x (c i))` 在球面上取最小值。
    set g : X → ℝ := fun x =>
      Finset.univ.sup' ⟨i0, Finset.mem_univ i0⟩ (fun i => r i - dist x (c i)) with hg
    have hgcont : Continuous g := by
      rw [hg]
      fun_prop
    obtain ⟨y0, hy0, hymin⟩ := (isCompact_sphere (0 : X) 1).exists_isMinOn
      ⟨x0, by rw [Metric.mem_sphere, dist_zero_right]; exact hx0⟩
      hgcont.continuousOn
    rw [Metric.mem_sphere, dist_zero_right] at hy0
    have hgpos : 0 < g y0 := by
      obtain ⟨i, hi⟩ := hcov y0 hy0
      rw [Metric.mem_ball] at hi
      have hle : r i - dist y0 (c i) ≤ g y0 :=
        Finset.le_sup' (fun i => r i - dist y0 (c i)) (Finset.mem_univ i)
      linarith
    refine ⟨g y0, hgpos, fun x hx => ?_⟩
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' (s := Finset.univ)
      (H := ⟨i0, Finset.mem_univ i0⟩) (fun i => r i - dist x (c i))
    refine ⟨i, ?_⟩
    have hmin : g y0 ≤ g x :=
      hymin (by rw [Metric.mem_sphere, dist_zero_right]; exact hx)
    rw [hg] at hmin
    simp only [] at hmin
    rw [hi] at hmin
    linarith
  · push Not at hsph
    exact ⟨1, one_pos, fun x hx => absurd hx (hsph x)⟩

/-- 上界（加强版）：`d` 维空间球面可由 `2d` 个半径严格小于中心范数的
开球覆盖。对维数归纳：暴露泛函的正负帽各一球，中间带由核超平面
的归纳覆盖吸收。 -/
lemma bc_cover_strict_two_mul : ∀ d : ℕ, ∀ (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℝ X] [FiniteDimensional ℝ X],
    Module.finrank ℝ X = d → bc_cover_strict X (2 * d) := by
  intro d
  induction d with
  | zero =>
    intro X _ _ _ hd
    haveI : Subsingleton X := Module.finrank_zero_iff.mp hd
    refine ⟨Empty, inferInstance, fun i => i.elim, fun i => i.elim, by simp,
      fun i => i.elim, fun x hx => ?_⟩
    have : x = 0 := Subsingleton.elim x 0
    rw [this, norm_zero] at hx
    exact absurd hx (by norm_num)
  | succ d ih =>
    intro X _ _ _ hd
    haveI : Nontrivial X := by
      by_contra hcon
      rw [not_nontrivial_iff_subsingleton] at hcon
      haveI := hcon
      rw [Module.finrank_zero_of_subsingleton] at hd
      omega
    obtain ⟨f, s, hf1, hs1, hfs, hexp⟩ := bc_exists_exposed (X := X)
    -- 核超平面 `Y = ker f`，维数 `d`。
    set Y := LinearMap.ker f.toLinearMap with hY
    have hYdim : Module.finrank ℝ Y = d := by
      have h1 := LinearMap.finrank_range_add_finrank_ker f.toLinearMap
      have hrange : LinearMap.range f.toLinearMap = ⊤ := by
        rw [LinearMap.range_eq_top]
        intro t
        exact ⟨t • s, by
          show f (t • s) = t
          rw [map_smul, hfs, smul_eq_mul, mul_one]⟩
      rw [hrange] at h1
      have h2 : Module.finrank ℝ (⊤ : Submodule ℝ ℝ) = 1 := by
        rw [finrank_top, Module.finrank_self]
      rw [h2, hd] at h1
      have hYeq : Y = LinearMap.ker f.toLinearMap := rfl
      rw [hYeq]
      omega
    obtain ⟨ι, hι, cY, r, hcard, hrstrict, hcovY⟩ := ih Y hYdim
    obtain ⟨ε, hε, hmargin⟩ := bc_margin hcovY
    -- 中间带宽度 `δ`，帽球半径参数 `R`。
    set δ := min (ε / 3) (1 / 2) with hδ
    have hδpos : 0 < δ := lt_min (by linarith) (by norm_num)
    have hδε : 2 * δ < ε := by
      have : δ ≤ ε / 3 := min_le_left _ _
      linarith
    have hδ1 : δ ≤ 1 / 2 := min_le_right _ _
    obtain ⟨R, hRδ, hcap⟩ := bc_cap_ball hs1 hfs hexp hδpos
    refine ⟨ι ⊕ Fin 2, inferInstance,
      Sum.elim (fun i => (cY i : X)) (fun j => if j = 0 then R • s else -(R • s)),
      Sum.elim r (fun _ => R - δ / 2), ?_, ?_, ?_⟩
    · rw [Fintype.card_sum, hcard]
      simp
      omega
    · rintro (i | j)
      · simpa using hrstrict i
      · simp only [Sum.elim_inr]
        by_cases hj : j = 0
        · rw [if_pos hj, norm_smul, hs1, mul_one,
            Real.norm_of_nonneg (by linarith : (0:ℝ) ≤ R)]
          linarith
        · rw [if_neg hj, norm_neg, norm_smul, hs1, mul_one,
            Real.norm_of_nonneg (by linarith : (0:ℝ) ≤ R)]
          linarith
    · intro x hx
      by_cases hpos : δ ≤ f x
      · refine ⟨Sum.inr 0, ?_⟩
        simp only [Sum.elim_inr, if_pos rfl, Metric.mem_ball, dist_eq_norm]
        have := hcap x hx hpos
        rwa [norm_sub_rev] at this
      by_cases hneg : f x ≤ -δ
      · refine ⟨Sum.inr 1, ?_⟩
        simp only [Sum.elim_inr, Metric.mem_ball, dist_eq_norm]
        rw [if_neg (by decide : (1 : Fin 2) ≠ 0)]
        have h1 : ‖R • s - (-x)‖ < R - δ / 2 := by
          apply hcap
          · rw [norm_neg]; exact hx
          · rw [map_neg]; linarith
        have h2 : x - -(R • s) = R • s - -x := by abel
        rw [h2]; exact h1
      · -- 中间带：投影到 `Y` 后归一化，用归纳覆盖的余量。
        push Not at hpos hneg
        have hfx : |f x| < δ := abs_lt.mpr ⟨by linarith, hpos⟩
        set y : X := x - f x • s with hy
        have hyY : y ∈ Y := by
          show f y = 0
          rw [hy, map_sub, map_smul, hfs, smul_eq_mul, mul_one, sub_self]
        have hxy : ‖x - y‖ < δ := by
          have : x - y = f x • s := by rw [hy]; abel
          rw [this, norm_smul, hs1, mul_one, Real.norm_eq_abs]
          exact hfx
        have hyne : y ≠ 0 := by
          intro h
          rw [h, sub_zero, hx] at hxy
          linarith
        set yY : Y := ⟨y, hyY⟩ with hyYdef
        set ŷ : Y := ‖y‖⁻¹ • yY with hŷ
        have hŷ1 : ‖ŷ‖ = 1 := by
          rw [hŷ, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg y))]
          have : ‖yY‖ = ‖y‖ := rfl
          rw [this, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hyne)]
        obtain ⟨i, hi⟩ := hmargin ŷ hŷ1
        refine ⟨Sum.inl i, ?_⟩
        simp only [Sum.elim_inl, Metric.mem_ball]
        have hdist1 : dist (ŷ : X) (cY i : X) ≤ r i - ε := hi
        have hdist2 : dist x (ŷ : X) < ε := by
          have hŷcoe : (ŷ : X) = ‖y‖⁻¹ • y := rfl
          have h1 : dist x y < δ := by
            rw [dist_eq_norm]; exact hxy
          have h2 : dist y (ŷ : X) < δ := by
            rw [hŷcoe, dist_eq_norm]
            have h3 : y - ‖y‖⁻¹ • y = (1 - ‖y‖⁻¹) • y := by
              rw [sub_smul, one_smul]
            rw [h3, norm_smul]
            have hypos : (0:ℝ) < ‖y‖ := norm_pos_iff.mpr hyne
            have h4 : |(‖y‖ : ℝ) - 1| < δ := by
              have h5 : |‖y‖ - ‖x‖| ≤ ‖y - x‖ := abs_norm_sub_norm_le y x
              rw [hx, ← norm_neg (y - x), neg_sub] at h5
              exact lt_of_le_of_lt h5 hxy
            have h6 : ‖(1 - ‖y‖⁻¹ : ℝ)‖ * ‖y‖ = |‖y‖ - 1| := by
              rw [Real.norm_eq_abs]
              nth_rewrite 2 [← abs_of_nonneg (norm_nonneg y)]
              rw [← abs_mul]
              congr 1
              rw [sub_mul, one_mul, inv_mul_cancel₀ hypos.ne']
            rw [h6]; exact h4
          calc dist x (ŷ : X) ≤ dist x y + dist y (ŷ : X) := dist_triangle _ _ _
            _ < δ + δ := add_lt_add h1 h2
            _ < ε := by linarith
        calc dist x (cY i : X) ≤ dist x (ŷ : X) + dist (ŷ : X) (cY i : X) :=
              dist_triangle _ _ _
          _ < ε + (r i - ε) := add_lt_add_of_lt_of_le hdist2 hdist1
          _ = r i := by ring

/-- `b(X) ≤ 2 dim X`。 -/
lemma bc_b_le_two_mul [FiniteDimensional ℝ X] :
    bc_b X ≤ 2 * Module.finrank ℝ X :=
  bc_b_le_of_cover (bc_cover_of_strict
    (bc_cover_strict_two_mul _ X rfl))

/-- `dim X + 1 ≤ b(X)`（维数 ≥ 1）。 -/
lemma bc_succ_le_b [FiniteDimensional ℝ X]
    (hd1 : 1 ≤ Module.finrank ℝ X) :
    Module.finrank ℝ X + 1 ≤ bc_b X :=
  bc_le_b_of_forall
    ⟨2 * Module.finrank ℝ X, bc_cover_of_strict
      (bc_cover_strict_two_mul _ X rfl)⟩
    (fun m hm => bc_succ_le_of_cover rfl hd1 hm)

/-- 覆盖沿线性等距等价搬运。 -/
lemma bc_cover_map {Z W : Type*} [NormedAddCommGroup Z] [NormedAddCommGroup W]
    [NormedSpace ℝ Z] [NormedSpace ℝ W] (e : Z ≃ₗᵢ[ℝ] W) {m : ℕ}
    (h : bc_cover Z m) : bc_cover W m := by
  obtain ⟨ι, hι, c, r, hcard, h0, hcov⟩ := h
  refine ⟨ι, hι, fun i => e (c i), r, hcard, fun i hi => h0 i ?_, fun y hy => ?_⟩
  · rw [Metric.mem_ball] at hi ⊢
    have hdist : dist (0 : Z) (c i) = dist (0 : W) (e (c i)) := by
      rw [← e.map_zero]; exact (e.dist_map 0 (c i)).symm
    rwa [hdist]
  · obtain ⟨i, hi⟩ := hcov (e.symm y) (by
      calc ‖e.symm y‖ = ‖e (e.symm y)‖ := (e.norm_map _).symm
        _ = 1 := by simp [hy])
    refine ⟨i, ?_⟩
    rw [Metric.mem_ball] at hi ⊢
    have hdist : dist y (e (c i)) = dist (e.symm y) (c i) := by
      rw [← e.dist_map (e.symm y) (c i)]
      congr 1
      simp
    rwa [hdist]

/-- 球覆盖数在线性等距等价下不变。 -/
lemma bc_b_congr [FiniteDimensional ℝ X] {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (e : X ≃ₗᵢ[ℝ] Y) : bc_b X = bc_b Y := by
  have hcovX : ∃ m, bc_cover X m :=
    ⟨2 * Module.finrank ℝ X, bc_cover_of_strict
      (bc_cover_strict_two_mul _ X rfl)⟩
  obtain ⟨m0, hm0⟩ := hcovX
  apply le_antisymm
  · exact bc_le_b_of_forall ⟨m0, bc_cover_map e hm0⟩
      (fun m hm => bc_b_le_of_cover (bc_cover_map e.symm hm))
  · exact bc_le_b_of_forall ⟨m0, hm0⟩
      (fun m hm => bc_b_le_of_cover (bc_cover_map e hm))

end Bc
