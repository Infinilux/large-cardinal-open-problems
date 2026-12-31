import MathlibEnv.CbcCardinals
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Convex.TotallyBounded
import Mathlib.Analysis.Convex.Topology
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Bases

/-!
# 凸有界基数：主覆盖定理（原文 §2–§4）

可分 Banach 空间中线性无关集 B、|B| < 𝔭、可数 C ⊆ B 时，
B∖C 被可数个与 C 不交的紧凸集覆盖。路线按原文：可数个
弱星稠密泛函、伪交选出分离泛函列、支配函数分组、紧覆盖
与闭凸包紧性（Mazur）。凸性取实凸（ℂ 情形原文半空间论证
亦为实凸）。
-/

open Cardinal Filter Topology Metric

namespace Cbc


variable {𝕜 : Type} [RCLike 𝕜] {X : Type} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- §2：可数个泛函在有限集上任意逼近任意连续泛函，且每个
逼近指标集无穷（弱星稠密 + 整数倍 + 无穷重复）。 -/
theorem cbc_exists_functionals [TopologicalSpace.SeparableSpace X] :
    ∃ φ : ℕ → StrongDual 𝕜 X, ∀ ψ : StrongDual 𝕜 X, ∀ s : Finset X,
      ∀ ε > 0, {j | ∀ x ∈ s, ‖φ j x - ψ x‖ < ε}.Infinite := by
  classical
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq X
  -- 单位球经坐标映射进入可分乘积空间，取可数稠密子集拉回。
  set B : Set (StrongDual 𝕜 X) := {ψ | ‖ψ‖ ≤ 1} with hB
  set Φ : B → ℕ → ℝ × ℝ := fun ψ n =>
      (RCLike.re (ψ.1 (u n)) / (1 + ‖u n‖),
        RCLike.im (ψ.1 (u n)) / (1 + ‖u n‖)) with hΦ
  obtain ⟨D, hDcount, hDdense⟩ := TopologicalSpace.exists_countable_dense (Set.range Φ)
  have hDne : D.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have := hDdense (⟨Φ ⟨0, by simp [hB]⟩, ⟨⟨0, by simp [hB]⟩, rfl⟩⟩ :
      Set.range Φ)
    rw [h] at this
    simp at this
  choose pre hpre using fun d : D => d.1.2
  -- S 为 D 在 B 中的可数原像集。
  set S : Set B := Set.range pre with hS
  have hSne : S.Nonempty := ⟨pre ⟨hDne.some, hDne.some_mem⟩, ⟨_, rfl⟩⟩
  haveI : Countable D := hDcount
  obtain ⟨σ, hσ⟩ := (Set.countable_range pre).exists_surjective hSne
  -- 单位球内泛函在有限集上可被 S 中元逼近。
  have happrox : ∀ ψ : B, ∀ s : Finset X, ∀ ε > 0,
      ∃ ψ' ∈ S, ∀ x ∈ s, ‖ψ'.1 x - ψ.1 x‖ < ε := by
    intro ψ s ε hε
    -- 每点用稠密列元逼近。
    have hchoice : ∀ x : X, ∃ n, dist (u n) x < ε / 4 := by
      intro x
      have hx : x ∈ closure (Set.range u) := by
        rw [hu.closure_range]; exact Set.mem_univ x
      rw [Metric.mem_closure_iff] at hx
      obtain ⟨y, ⟨n, rfl⟩, hy⟩ := hx (ε / 4) (by positivity)
      exact ⟨n, by rwa [dist_comm] at hy⟩
    choose idx hidx using hchoice
    set M : ℝ := ∑ x ∈ s, ‖u (idx x)‖ with hM
    have hMnn : 0 ≤ M :=
      Finset.sum_nonneg fun x _ => norm_nonneg _
    set δ : ℝ := ε / (8 * (2 + M)) with hδ
    have hδpos : 0 < δ := by positivity
    -- 乘积拓扑基本邻域与 D 相交。
    set U : Set (ℕ → ℝ × ℝ) :=
      {y | ∀ x ∈ s, ‖y (idx x) - Φ ψ (idx x)‖ < δ} with hU
    have hUopen : IsOpen U := by
      have hUeq : U = ⋂ x ∈ s, {y : ℕ → ℝ × ℝ |
          ‖y (idx x) - Φ ψ (idx x)‖ < δ} := by
        ext y; simp [hU]
      rw [hUeq]
      apply isOpen_biInter_finset
      intro x _
      exact isOpen_lt ((continuous_apply (idx x)).sub continuous_const).norm
        continuous_const
    have hmem : (⟨Φ ψ, ⟨ψ, rfl⟩⟩ : Set.range Φ) ∈
        Subtype.val ⁻¹' U := by
      intro x _
      simp [hδpos]
    obtain ⟨d, hdU, hdD⟩ := mem_closure_iff.mp
      (hDdense ⟨Φ ψ, ⟨ψ, rfl⟩⟩) _ (hUopen.preimage continuous_subtype_val)
      hmem
    refine ⟨pre ⟨d, hdD⟩, ⟨⟨d, hdD⟩, rfl⟩, fun x hx => ?_⟩
    have hdcoord : ‖Φ (pre ⟨d, hdD⟩) (idx x) - Φ ψ (idx x)‖ < δ := by
      have h1 : d.1 = Φ (pre ⟨d, hdD⟩) := (hpre ⟨d, hdD⟩).symm
      have h2 := hdU x hx
      rwa [h1] at h2
    -- 坐标逼近推出该点逼近。
    have hnorm1 : ‖(pre ⟨d, hdD⟩).1‖ ≤ 1 := (pre ⟨d, hdD⟩).2
    have hnorm2 : ‖ψ.1‖ ≤ 1 := ψ.2
    have hle : ‖u (idx x)‖ ≤ M :=
      Finset.single_le_sum (fun y _ => norm_nonneg _) hx
    have hmid : ‖(pre ⟨d, hdD⟩).1 (u (idx x)) - ψ.1 (u (idx x))‖
        < ε / 4 := by
      -- 实、虚部坐标逼近给出范数逼近（‖z‖ ≤ |re z| + |im z|）。
      have hre : |RCLike.re ((pre ⟨d, hdD⟩).1 (u (idx x))
            - ψ.1 (u (idx x)))| < δ * (1 + ‖u (idx x)‖) := by
        have h4 := (norm_fst_le (Φ (pre ⟨d, hdD⟩) (idx x)
          - Φ ψ (idx x))).trans_lt hdcoord
        simp only [hΦ, Prod.fst_sub, Real.norm_eq_abs] at h4
        rw [← sub_div, abs_div, abs_of_nonneg
          (by positivity : (0:ℝ) ≤ 1 + ‖u (idx x)‖)] at h4
        have h5 : RCLike.re ((pre ⟨d, hdD⟩).1 (u (idx x)))
            - RCLike.re (ψ.1 (u (idx x)))
          = RCLike.re ((pre ⟨d, hdD⟩).1 (u (idx x))
            - ψ.1 (u (idx x))) := by simp [map_sub]
        rw [h5] at h4
        exact (div_lt_iff₀ (by positivity)).mp h4
      have him : |RCLike.im ((pre ⟨d, hdD⟩).1 (u (idx x))
            - ψ.1 (u (idx x)))| < δ * (1 + ‖u (idx x)‖) := by
        have h4 := (norm_snd_le (Φ (pre ⟨d, hdD⟩) (idx x)
          - Φ ψ (idx x))).trans_lt hdcoord
        simp only [hΦ, Prod.snd_sub, Real.norm_eq_abs] at h4
        rw [← sub_div, abs_div, abs_of_nonneg
          (by positivity : (0:ℝ) ≤ 1 + ‖u (idx x)‖)] at h4
        have h5 : RCLike.im ((pre ⟨d, hdD⟩).1 (u (idx x)))
            - RCLike.im (ψ.1 (u (idx x)))
          = RCLike.im ((pre ⟨d, hdD⟩).1 (u (idx x))
            - ψ.1 (u (idx x))) := by simp [map_sub]
        rw [h5] at h4
        exact (div_lt_iff₀ (by positivity)).mp h4
      have hnormz : ‖(pre ⟨d, hdD⟩).1 (u (idx x)) - ψ.1 (u (idx x))‖
          ≤ |RCLike.re ((pre ⟨d, hdD⟩).1 (u (idx x))
              - ψ.1 (u (idx x)))|
            + |RCLike.im ((pre ⟨d, hdD⟩).1 (u (idx x))
              - ψ.1 (u (idx x)))| := by
        conv_lhs => rw [← RCLike.re_add_im
          ((pre ⟨d, hdD⟩).1 (u (idx x)) - ψ.1 (u (idx x)))]
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [RCLike.norm_ofReal]
        · rw [norm_mul, RCLike.norm_ofReal, RCLike.norm_I]
          split_ifs <;> simp [abs_nonneg]
      refine hnormz.trans_lt ?_
      calc |RCLike.re ((pre ⟨d, hdD⟩).1 (u (idx x))
              - ψ.1 (u (idx x)))|
            + |RCLike.im ((pre ⟨d, hdD⟩).1 (u (idx x))
              - ψ.1 (u (idx x)))|
          < 2 * (δ * (2 + M)) := by
            have h6 : δ * (1 + ‖u (idx x)‖) ≤ δ * (2 + M) :=
              mul_le_mul_of_nonneg_left (by linarith [hle]) hδpos.le
            linarith [hre, him, h6]
        _ = ε / 4 := by rw [hδ]; field_simp; ring
    have htri : ‖(pre ⟨d, hdD⟩).1 x - ψ.1 x‖
        ≤ ‖(pre ⟨d, hdD⟩).1 (x - u (idx x))‖
          + ‖(pre ⟨d, hdD⟩).1 (u (idx x)) - ψ.1 (u (idx x))‖
          + ‖ψ.1 (u (idx x) - x)‖ := by
      have hdecomp : (pre ⟨d, hdD⟩).1 x - ψ.1 x
          = (pre ⟨d, hdD⟩).1 (x - u (idx x))
            + ((pre ⟨d, hdD⟩).1 (u (idx x)) - ψ.1 (u (idx x)))
            + ψ.1 (u (idx x) - x) := by
        simp only [map_sub]; abel
      rw [hdecomp]
      refine (norm_add_le _ _).trans ?_
      have h := norm_add_le ((pre ⟨d, hdD⟩).1 (x - u (idx x)))
        ((pre ⟨d, hdD⟩).1 (u (idx x)) - ψ.1 (u (idx x)))
      linarith
    refine htri.trans_lt ?_
    have e1 : ‖(pre ⟨d, hdD⟩).1 (x - u (idx x))‖ ≤ ε / 4 := by
      calc ‖(pre ⟨d, hdD⟩).1 (x - u (idx x))‖
          ≤ ‖(pre ⟨d, hdD⟩).1‖ * ‖x - u (idx x)‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ 1 * (ε / 4) := by
            apply mul_le_mul hnorm1 _ (norm_nonneg _) zero_le_one
            rw [← dist_eq_norm, dist_comm]
            exact (hidx x).le
        _ = ε / 4 := one_mul _
    have e3 : ‖ψ.1 (u (idx x) - x)‖ ≤ ε / 4 := by
      calc ‖ψ.1 (u (idx x) - x)‖ ≤ ‖ψ.1‖ * ‖u (idx x) - x‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ 1 * (ε / 4) := by
            apply mul_le_mul hnorm2 _ (norm_nonneg _) zero_le_one
            rw [← dist_eq_norm]
            exact (hidx x).le
        _ = ε / 4 := one_mul _
    linarith
  -- 枚举：整数倍 × S 的枚举 × 无穷重复。
  refine ⟨fun j => ((Nat.unpair (Nat.unpair j).1).1 + 1 : ℕ) •
      (σ (Nat.unpair (Nat.unpair j).1).2).1.1, fun ψ s ε hε => ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_ge (max 1 ‖ψ‖)
  have hk1 : 1 ≤ k := by
    have : (1:ℝ) ≤ k := le_trans (le_max_left 1 ‖ψ‖) hk
    exact_mod_cast this
  have hkψ : ‖ψ‖ ≤ k := le_trans (le_max_right 1 ‖ψ‖) hk
  have hkpos : (0:ℝ) < k := by exact_mod_cast hk1
  set ψk : B := ⟨(k : 𝕜)⁻¹ • ψ, by
    rw [hB]
    simp only [Set.mem_setOf_eq, norm_smul, norm_inv, RCLike.norm_natCast]
    rw [inv_mul_le_iff₀ hkpos]
    simpa using hkψ⟩ with hψk
  obtain ⟨ψ', hψ'S, hψ'⟩ := happrox ψk s (ε / k) (by positivity)
  obtain ⟨i, hi⟩ := hσ ⟨ψ', hψ'S⟩
  -- 指标集包含无穷重复纤维。
  apply Set.Infinite.mono _ (Set.infinite_range_of_injective
    (f := fun m => Nat.pair (Nat.pair (k - 1) i) m)
    (fun a b hab => by
      have h2 := congrArg (fun j => (Nat.unpair j).2) hab
      simpa using h2))
  rintro j ⟨m, rfl⟩
  simp only [Set.mem_setOf_eq, Nat.unpair_pair]
  have hk' : (k - 1) + 1 = k := by omega
  rw [hk']
  intro x hx
  have hσi : (σ i).1 = ψ' := congrArg Subtype.val hi
  have hlt := hψ' x hx
  rw [← hσi] at hlt
  -- k 倍缩放。
  have hdecomp : ((k : ℕ) • (σ i).1.1) x - ψ x
      = (k : 𝕜) * ((σ i).1.1 x - ((k : 𝕜)⁻¹ • ψ) x) := by
    simp only [ContinuousLinearMap.smul_apply, nsmul_eq_mul, smul_eq_mul]
    have hk0 : (k : 𝕜) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    field_simp
  rw [hdecomp, norm_mul, RCLike.norm_natCast]
  calc (k : ℝ) * ‖(σ i).1.1 x - ((k : 𝕜)⁻¹ • ψ) x‖
      < k * (ε / k) := by
        apply mul_lt_mul_of_pos_left _ hkpos
        exact hlt
    _ = ε := by field_simp

/-- §2 分离泛函：线性无关集有限子集上取 0、指定点取 1
（有限维坐标泛函 + Hahn–Banach 延拓）。 -/
theorem cbc_exists_separating {B : Set X}
    (hB : LinearIndependent 𝕜 (fun b : B => (b : X)))
    {F : Finset X} (hF : ↑F ⊆ B) {c : X} (hc : c ∈ B) (hcF : c ∉ F) :
    ∃ ψ : StrongDual 𝕜 X, (∀ b ∈ F, ψ b = 0) ∧ ψ c = 1 := by
  classical
  set s : Finset X := insert c F with hs
  have hsB : ↑s ⊆ B := by
    intro x hx
    simp only [hs, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
    rcases hx with rfl | hx
    · exact hc
    · exact hF hx
  -- s 在其张成空间中的基。
  have hindep : LinearIndependent 𝕜 (fun b : s => (b : X)) :=
    hB.comp (fun b : s => (⟨b.1, hsB b.2⟩ : B))
      (fun a b hab => Subtype.ext (congrArg (fun y : B => (y : X)) hab))
  set W := Submodule.span 𝕜 (s : Set X) with hW
  have hindepW : LinearIndependent 𝕜
      (fun b : s => (⟨b.1, Submodule.subset_span b.2⟩ : W)) :=
    LinearIndependent.of_comp W.subtype hindep
  have hfin : Fintype.card s = Module.finrank 𝕜 W := by
    rw [hW, finrank_span_set_eq_card]
    · simp
    · have hrange : Set.range (fun b : s => (b : X)) = (s : Set X) := by
        ext x; simp
      rw [← hrange]
      exact hindep.linearIndepOn_id
  haveI : Nonempty s := ⟨⟨c, Finset.mem_insert_self c F⟩⟩
  set b := basisOfLinearIndependentOfCardEqFinrank hindepW hfin with hb
  set coord : W →ₗ[𝕜] 𝕜 := b.coord ⟨c, Finset.mem_insert_self c F⟩ with hcoord
  have hcoordval : ∀ x : s, coord ⟨x.1, Submodule.subset_span x.2⟩
      = if x.1 = c then 1 else 0 := by
    intro x
    have hbx : b x = ⟨x.1, Submodule.subset_span x.2⟩ :=
      congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hindepW hfin) x
    rw [← hbx, hcoord]
    by_cases hx : x.1 = c
    · have : x = ⟨c, Finset.mem_insert_self c F⟩ := Subtype.ext hx
      rw [if_pos hx, this]
      simp [hcoord]
    · rw [if_neg hx]
      have hne : (⟨c, Finset.mem_insert_self c F⟩ : s) ≠ x :=
        fun h => hx (congrArg Subtype.val h).symm
      simp [hcoord, hne]
  obtain ⟨ψ, hψext, -⟩ := exists_extension_norm_eq W
    ⟨coord, coord.continuous_of_finiteDimensional⟩
  refine ⟨ψ, fun x hx => ?_, ?_⟩
  · have hxs : x ∈ s := Finset.mem_insert_of_mem hx
    have h1 := hψext ⟨x, Submodule.subset_span hxs⟩
    have h1' : ψ x = coord ⟨x, Submodule.subset_span hxs⟩ := by
      simpa using h1
    rw [h1', hcoordval ⟨x, hxs⟩,
      if_neg (fun h => hcF (by rw [← h]; exact hx))]
  · have h1 := hψext ⟨c, Submodule.subset_span
        (Finset.mem_insert_self c F)⟩
    have h1' : ψ c = coord ⟨c, Submodule.subset_span
        (Finset.mem_insert_self c F)⟩ := by simpa using h1
    rw [h1', hcoordval ⟨c, Finset.mem_insert_self c F⟩, if_pos rfl]

/-- §4 紧覆盖：基数 < 𝔭 的子集被可数个紧集覆盖。 -/
theorem cbc_compact_cover [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    {E : Set X} (hE : #E < pCard) :
    ∃ K : ℕ → Set X, (∀ i, IsCompact (K i)) ∧ E ⊆ ⋃ i, K i := by
  classical
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq X
  -- 每点选逼近指标函数。
  have hchoice : ∀ e : E, ∀ n : ℕ, ∃ j, dist e.1 (u j) < (1 / 2 : ℝ) ^ n := by
    intro e n
    have hx : e.1 ∈ closure (Set.range u) := by
      rw [hu.closure_range]; exact Set.mem_univ _
    rw [Metric.mem_closure_iff] at hx
    obtain ⟨y, ⟨j, rfl⟩, hy⟩ := hx ((1 / 2 : ℝ) ^ n) (by positivity)
    exact ⟨j, hy⟩
  choose f hf using hchoice
  have hcard : #(Set.range f) < pCard :=
    lt_of_le_of_lt Cardinal.mk_range_le hE
  obtain ⟨g₀, hg₀⟩ := bounded_of_card_lt_pCard hcard
  -- 有限初始段修正的指标族。
  set ι := Σ N : ℕ, Fin N → ℕ with hι
  set g' : ι → ℕ → ℕ := fun ⟨N, s⟩ n =>
    if h : n < N then s ⟨n, h⟩ else g₀ n with hg'
  set K : ι → Set X := fun t => ⋂ n, ⋃ j ∈ Set.Iic (g' t n),
    Metric.closedBall (u j) ((1 / 2 : ℝ) ^ n) with hK
  have hKcompact : ∀ t, IsCompact (K t) := by
    intro t
    rw [isCompact_iff_totallyBounded_isComplete]
    constructor
    · refine Metric.totallyBounded_iff.mpr ?_
      intro ε hε
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1/2:ℝ) < 1)
      refine ⟨↑((Finset.Iic (g' t n)).image u), Finset.finite_toSet _, ?_⟩
      intro x hx
      have hxn := Set.mem_iInter.mp hx n
      simp only [Set.mem_iUnion, Set.mem_Iic] at hxn
      obtain ⟨j, hj, hxj⟩ := hxn
      simp only [Finset.coe_image, Finset.coe_Iic, Set.mem_iUnion,
        Set.mem_image, Set.mem_Iic]
      exact ⟨u j, ⟨j, hj, rfl⟩, Metric.closedBall_subset_ball hn hxj⟩
    · apply IsClosed.isComplete
      apply isClosed_iInter
      intro n
      exact Set.Finite.isClosed_biUnion (Set.finite_Iic _)
        (fun j _ => Metric.isClosed_closedBall)
  have hcover : E ⊆ ⋃ t, K t := by
    intro e he
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hg₀ (f ⟨e, he⟩) ⟨⟨e, he⟩, rfl⟩)
    refine Set.mem_iUnion.mpr ⟨⟨N, fun i => f ⟨e, he⟩ i⟩, ?_⟩
    rw [Set.mem_iInter]
    intro n
    apply Set.mem_biUnion (x := f ⟨e, he⟩ n)
    · simp only [Set.mem_Iic, hg']
      by_cases hn : n < N
      · rw [dif_pos hn]
      · rw [dif_neg hn]
        exact hN n (Nat.le_of_not_lt hn)
    · exact Metric.mem_closedBall.mpr (hf ⟨e, he⟩ n).le
  -- 指标集可数非空，转为 ℕ 指标。
  obtain ⟨e, he⟩ := exists_surjective_nat ι
  exact ⟨fun i => K (e i), fun i => hKcompact (e i), by
    intro x hx
    obtain ⟨t, ht⟩ := Set.mem_iUnion.mp (hcover hx)
    obtain ⟨i, hi⟩ := he t
    exact Set.mem_iUnion.mpr ⟨i, hi ▸ ht⟩⟩

/-- 主定理（§2–§4）：|B| < 𝔭 时 B∖C 被可数个与 C 不交的
紧凸集覆盖。 -/
theorem cbc_cover [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X]
    {B C : Set X} (hB : LinearIndependent 𝕜 (fun b : B => (b : X)))
    (hC : C ⊆ B) (hCcount : C.Countable) (hcard : #B < pCard) :
    ∃ K : ℕ → Set X, (∀ i, IsCompact (K i) ∧ Convex ℝ (K i)
      ∧ Disjoint (K i) C) ∧ B \ C ⊆ ⋃ i, K i := by
  classical
  have hcardBC : #↥(B \ C) < pCard :=
    lt_of_le_of_lt (Cardinal.mk_le_of_injective
      (f := fun b : ↥(B \ C) => (⟨b.1, b.2.1⟩ : B))
      (fun a b hab => Subtype.ext (congrArg (fun y : B => (y : X)) hab))) hcard
  obtain ⟨Kc, hKc, hKcover⟩ := cbc_compact_cover hcardBC
  -- 闭凸包紧性（Mazur）：紧集子集的闭凸包紧。
  have hmazur : ∀ s : Set X, ∀ i, s ⊆ Kc i →
      IsCompact (closure (convexHull ℝ s)) := by
    intro s i hs
    rw [isCompact_iff_totallyBounded_isComplete]
    exact ⟨((hKc i).totallyBounded.subset hs).convexHull.closure,
      isClosed_closure.isComplete⟩
  by_cases hCempty : C = ∅
  · refine ⟨fun i => closure (convexHull ℝ (Kc i)), fun i =>
      ⟨hmazur _ i (Set.Subset.refl _), (convex_convexHull ℝ _).closure,
        by simp [hCempty]⟩, ?_⟩
    intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hKcover hx)
    exact Set.mem_iUnion.mpr ⟨i, subset_closure (subset_convexHull ℝ _ hi)⟩
  · -- 枚举 C。
    have hCne : C.Nonempty := Set.nonempty_iff_ne_empty.mpr hCempty
    obtain ⟨cseq, hcseq⟩ := hCcount.exists_surjective hCne
    set c : ℕ → X := fun n => (cseq n).1 with hc
    have hcC : ∀ n, c n ∈ C := fun n => (cseq n).2
    have hCrange : C ⊆ Set.range c := by
      intro x hx
      obtain ⟨n, hn⟩ := hcseq ⟨x, hx⟩
      exact ⟨n, congrArg Subtype.val hn⟩
    obtain ⟨φ, hφ⟩ := cbc_exists_functionals (𝕜 := 𝕜) (X := X)
    -- §2：每 n 的强有限交性质族与伪交。
    set A : ℕ → Option ↥(B \ C) → Set ℕ := fun n o =>
      {j | (∀ b : ↥(B \ C), o = some b → ‖φ j b.1‖ < 1 / 4)
        ∧ 3 / 4 < RCLike.re (φ j (c n))} with hA
    have hre_of_close : ∀ j n, ‖φ j (c n) - 1‖ < 1 / 4 →
        3 / 4 < RCLike.re (φ j (c n)) := by
      intro j n hj
      have h1 := (abs_le.mp (RCLike.abs_re_le_norm (φ j (c n) - 1))).1
      have h2 : RCLike.re (φ j (c n) - 1) = RCLike.re (φ j (c n)) - 1 := by
        simp [map_sub]
      linarith [hj.le, h1]
    have hFIP : ∀ n, StrongFIP (Set.range (A n)) := by
      intro n s hs
      -- 有限子族的指标原像。
      choose pre hpre using fun y : s => hs y.2
      set t : Finset (Option ↥(B \ C)) :=
        Finset.univ.image pre with ht
      set F : Finset X := t.biUnion (fun o =>
        o.elim ∅ (fun b => {b.1})) with hF
      have hFB : ↑F ⊆ B := by
        intro x hx
        simp only [hF, Finset.coe_biUnion, Finset.mem_coe, Set.mem_iUnion,
          Finset.mem_coe] at hx
        obtain ⟨o, -, hx⟩ := hx
        cases o with
        | none => simp at hx
        | some b =>
          simp only [Option.elim_some, Finset.coe_singleton,
            Set.mem_singleton_iff] at hx
          rw [Finset.mem_singleton.mp hx]; exact b.2.1
      have hcF : c n ∉ F := by
        intro hmem
        simp only [hF, Finset.mem_biUnion] at hmem
        obtain ⟨o, -, ho⟩ := hmem
        cases o with
        | none => simp at ho
        | some b =>
          simp only [Option.elim_some, Finset.mem_singleton] at ho
          exact b.2.2 (ho ▸ hcC n)
      obtain ⟨ψ, hψF, hψc⟩ := cbc_exists_separating hB hFB (hC (hcC n)) hcF
      apply Set.Infinite.mono _ (hφ ψ (insert (c n) F) (1 / 4)
        (by norm_num))
      intro j hj y hy
      obtain ⟨o, hot, hoy⟩ : ∃ o ∈ t, A n o = y := by
        refine ⟨pre ⟨y, hy⟩, Finset.mem_image.mpr
          ⟨⟨y, hy⟩, Finset.mem_univ _, rfl⟩, hpre ⟨y, hy⟩⟩
      rw [← hoy]
      constructor
      · intro b hb
        have hbF : b.1 ∈ F := by
          simp only [hF, Finset.mem_biUnion]
          exact ⟨o, hot, by rw [hb]; simp⟩
        have h1 := hj b.1 (Finset.mem_insert_of_mem hbF)
        rwa [hψF b.1 hbF, sub_zero] at h1
      · exact hre_of_close j n (by
          have h1 := hj (c n) (Finset.mem_insert_self _ _)
          rwa [hψc] at h1)
    have hcardA : ∀ n, #(Set.range (A n)) < pCard := by
      intro n
      refine lt_of_le_of_lt Cardinal.mk_range_le ?_
      rw [Cardinal.mk_option]
      calc #↥(B \ C) + 1 ≤ #B + ℵ₀ :=
            add_le_add (Cardinal.mk_le_of_injective
              (f := fun b : ↥(B \ C) => (⟨b.1, b.2.1⟩ : B))
              (fun a b hab => Subtype.ext
                (congrArg (fun y : B => (y : X)) hab))) (by simp)
        _ < pCard := Cardinal.add_lt_of_lt aleph0_lt_pCard.le hcard
            aleph0_lt_pCard
    -- 伪交并删去 A_{n,*} 外有限部分，递增枚举。
    have hpseudo : ∀ n, ∃ P : Set ℕ, P.Infinite ∧ P ⊆ A n none
        ∧ ∀ b : ↥(B \ C), (P \ A n (some b)).Finite := by
      intro n
      obtain ⟨P, hPinf, hPsub⟩ :=
        hasPseudo_of_card_lt_pCard (hFIP n) (hcardA n)
      refine ⟨P ∩ A n none, ?_, Set.inter_subset_right, fun b => ?_⟩
      · have hfin : (P \ A n none).Finite :=
          hPsub _ ⟨none, rfl⟩
        have h := hPinf.diff hfin
        rwa [Set.diff_diff_right_self] at h
      · exact (hPsub _ ⟨some b, rfl⟩).subset
          (Set.diff_subset_diff_left Set.inter_subset_left)
    choose P hPinf hPsubA hPfin using hpseudo
    have hexseq : ∀ n, ∃ f : ℕ → ℕ, StrictMono f ∧ ∀ k, f k ∈ P n := by
      intro n
      obtain ⟨f, hfmono, hfP⟩ := exists_seq_strictMono_bound id
        (P := fun _ x => x ∈ P n) (fun _ prev => by
          obtain ⟨y, hyP, hy⟩ := (hPinf n).exists_notMem_finite
            (Set.finite_Iic prev)
          exact ⟨y, by simpa using hy, hyP⟩)
      exact ⟨f, by simpa using hfmono, hfP⟩
    choose jseq hjmono hjP using hexseq
    set ψseq : ℕ → ℕ → StrongDual 𝕜 X := fun n k => φ (jseq n k) with hψseq
    have hψre : ∀ n k, 3 / 4 < RCLike.re (ψseq n k (c n)) := by
      intro n k
      exact (hPsubA n (hjP n k)).2
    have hψsmall : ∀ (b : ↥(B \ C)) (n : ℕ), ∃ h, ∀ k ≥ h,
        ‖ψseq n k b.1‖ < 1 / 4 := by
      intro b n
      obtain ⟨M, hM⟩ := (hPfin n b).bddAbove
      refine ⟨M + 1, fun k hk => ?_⟩
      have hid : k ≤ jseq n k := (hjmono n).id_le k
      have hjk : M < jseq n k := by omega
      have hmem : jseq n k ∈ A n (some b) := by
        by_contra hnot
        exact absurd (hM ⟨hjP n k, hnot⟩) (by omega)
      exact hmem.1 b rfl
    choose hfun hhfun using hψsmall
    -- §3：支配函数与分组。
    obtain ⟨g, hg⟩ := bounded_of_card_lt_pCard
      (G := Set.range hfun)
      (lt_of_le_of_lt Cardinal.mk_range_le hcardBC)
    set ι := Σ N : ℕ, Fin N → ℕ with hι
    set bound : ι → ℕ → ℕ := fun ⟨N, s⟩ n =>
      if h : n < N then s ⟨n, h⟩ else g n with hbound
    set D : ι → Set X := fun t => {x | ∃ hx : x ∈ B \ C,
      ∀ n, hfun ⟨x, hx⟩ n ≤ bound t n} with hD
    -- 半空间分离：闭凸包不交 C。
    have hdisj : ∀ t i, Disjoint
        (closure (convexHull ℝ (D t ∩ Kc i))) C := by
      intro t i
      rw [Set.disjoint_left]
      intro x hx hxC
      obtain ⟨m, hm⟩ := hCrange hxC
      -- 第 m 个半空间。
      set Ψ := ψseq m (bound t m) with hΨ
      set L : X →ₗ[ℝ] ℝ :=
        (RCLike.reLm (K := 𝕜)).comp (Ψ.toLinearMap.restrictScalars ℝ) with hL
      have hLapply : ∀ y, L y = RCLike.re (Ψ y) := fun y => by simp [hL]
      have hDsub : D t ⊆ L ⁻¹' Set.Iic (1 / 4) := by
        rintro y ⟨hy, hboundy⟩
        have hlt := hhfun ⟨y, hy⟩ m (bound t m) (hboundy m)
        show L y ≤ 1 / 4
        rw [hLapply]
        exact le_trans (RCLike.re_le_norm _) (le_of_lt hlt)
      have hsub : closure (convexHull ℝ (D t ∩ Kc i))
          ⊆ L ⁻¹' Set.Iic (1 / 4) :=
        closure_minimal (convexHull_min
          (Set.Subset.trans Set.inter_subset_left hDsub)
          ((convex_Iic (1 / 4 : ℝ)).linear_preimage L))
          (isClosed_Iic.preimage (by
            have : Continuous fun y => RCLike.re (Ψ y) :=
              RCLike.continuous_re.comp Ψ.continuous
            exact this))
      have hxm := hsub hx
      rw [← hm] at hxm
      have hxm' : L (c m) ≤ 1 / 4 := hxm
      rw [hLapply] at hxm'
      have := hψre m (bound t m)
      linarith [hxm']
    -- 覆盖与指标转换。
    have hcover : B \ C ⊆ ⋃ (t : ι) (i : ℕ),
        closure (convexHull ℝ (D t ∩ Kc i)) := by
      intro x hx
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
        (hg (hfun ⟨x, hx⟩) ⟨⟨x, hx⟩, rfl⟩)
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hKcover hx)
      refine Set.mem_iUnion.mpr ⟨⟨N, fun j => hfun ⟨x, hx⟩ j⟩,
        Set.mem_iUnion.mpr ⟨i, subset_closure (subset_convexHull ℝ _
          ⟨⟨hx, fun n => ?_⟩, hi⟩)⟩⟩
      simp only [hbound]
      by_cases hn : n < N
      · rw [dif_pos hn]
      · rw [dif_neg hn]
        exact hN n (Nat.le_of_not_lt hn)
    haveI : Nonempty (ι × ℕ) := ⟨⟨0, fun i => 0⟩, 0⟩
    haveI : Countable ι := by rw [hι]; infer_instance
    haveI : Countable (ι × ℕ) := inferInstance
    obtain ⟨e, he⟩ := exists_surjective_nat (ι × ℕ)
    refine ⟨fun j => closure (convexHull ℝ (D (e j).1 ∩ Kc (e j).2)),
      fun j => ⟨hmazur _ _ Set.inter_subset_right,
        (convex_convexHull ℝ _).closure, hdisj _ _⟩, fun x hx => ?_⟩
    obtain ⟨t, i, hti⟩ : ∃ t i, x ∈ closure
        (convexHull ℝ (D t ∩ Kc i)) := by
      simpa only [Set.mem_iUnion] using hcover hx
    obtain ⟨j, hj⟩ := he (t, i)
    exact Set.mem_iUnion.mpr ⟨j, by rw [hj]; exact hti⟩

end Cbc
