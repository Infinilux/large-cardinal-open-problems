import KiharaNgSummableP

/-! 超出量引理：经典 Katětov 归约的推前纤维质量 μ 满足
μ(l) ≤ C·c(l) + ε(l)，其中超出 ε 可和。原文借 He–Li–Zhang 判据 (*)
得到定理 B；这里直接对角线证明，绕开外部判据。
关键：c(l)→0 迫使 μ(l)→0（否则取稀疏子列使 c 质量有限而 μ 质量无穷），
再若每个 C 的超出都不可和，选互不交有限块使 μ 质量 ≥1 而 c 质量 ≤2^{-j}。 -/
namespace KiharaNg
open Set Filter Topology
open scoped ENNReal BigOperators


/-- 几何级数有限。 -/
theorem tsum_half_pow_lt_top : ∑' j : ℕ, (1 / 2 : ℝ≥0∞) ^ j < ⊤ := by
  have hgeom : ∀ N : ℕ, ∑ j ∈ Finset.range N, (1 / 2 : ℝ≥0∞) ^ j ≤ 2 := by
    have key : ∀ N : ℕ, ∑ j ∈ Finset.range N, (1 / 2 : ℝ≥0∞) ^ j
        + 2 * (1 / 2) ^ N = 2 := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ]
        have h1 : (2 : ℝ≥0∞) * (1 / 2) ^ (N + 1) = (1 / 2) ^ N := by
          rw [pow_succ', ← mul_assoc,
            show (2 : ℝ≥0∞) * (1 / 2) = 1 by
              rw [div_eq_mul_inv, one_mul]
              exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
        calc ∑ j ∈ Finset.range N, (1 / 2 : ℝ≥0∞) ^ j + (1 / 2) ^ N
              + 2 * (1 / 2) ^ (N + 1)
            = (∑ j ∈ Finset.range N, (1 / 2 : ℝ≥0∞) ^ j + 2 * (1 / 2) ^ N) := by
              rw [h1, add_assoc, ← two_mul]
          _ = 2 := ih
    intro N
    exact le_trans le_self_add (le_of_eq (key N))
  rw [tsum_eq_iSup_sum]
  refine lt_of_le_of_lt (iSup_le fun s => ?_) (show (2 : ℝ≥0∞) < ⊤ by norm_num)
  obtain ⟨N, hN⟩ := Finset.exists_nat_subset_range s
  exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hN (fun x _ _ => bot_le))
    (hgeom N)

/-- 注入序列像集的质量。 -/
theorem mass_range_injective {w : ℕ → ℝ≥0∞} {f : ℕ → ℕ} (hf : Function.Injective f) :
    Mass w (range f) = ∑' j, w (f j) := by
  rw [Mass]
  exact (tsum_comp_eq_tsum_of_equiv (Equiv.ofInjective f hf) (fun x : range f => w x.val)).symm

/-- 有限集修剪：质量 ≥1 的有限集有子集质量落在 [1, 1+M]（单点质量 ≤M）。 -/
theorem exists_trim {μ : ℕ → ℝ≥0∞} {M : ℝ≥0∞} (hM : ∀ l, μ l ≤ M)
    {F : Finset ℕ} (hF : 1 ≤ ∑ l ∈ F, μ l) :
    ∃ G ⊆ F, 1 ≤ ∑ l ∈ G, μ l ∧ ∑ l ∈ G, μ l ≤ 1 + M := by
  induction F using Finset.induction with
  | empty => simp at hF
  | insert a F ha ih =>
    by_cases h1 : 1 ≤ ∑ l ∈ F, μ l
    · obtain ⟨G, hG, hG1, hG2⟩ := ih h1
      exact ⟨G, hG.trans (Finset.subset_insert a F), hG1, hG2⟩
    · refine ⟨insert a F, Finset.Subset.refl _, hF, ?_⟩
      rw [Finset.sum_insert ha]
      have : ∑ l ∈ F, μ l ≤ 1 := le_of_not_ge h1
      calc μ a + ∑ l ∈ F, μ l ≤ M + 1 := add_le_add (hM a) this
        _ = 1 + M := add_comm _ _

/-- 超出量引理。`s` 为源权重、`c` 为目标权重（处处正、有限、趋于零），
`g` 见证经典归约的质量形式，则纤维质量超出某个常数倍 `c` 的部分可和。 -/
theorem exists_excess {s c : ℕ → ℝ≥0∞} (hcpos : ∀ l, 0 < c l) (hcfin : ∀ l, c l < ⊤)
    (hc0 : Tendsto c atTop (𝓝 0)) {g : ℕ → ℕ}
    (hkat : ∀ A : Set ℕ, Mass c A < ⊤ → Mass s (g ⁻¹' A) < ⊤) :
    ∃ C : ℕ, ∑' l, (Mass s (g ⁻¹' {l}) - C * c l) < ⊤ := by
  classical
  set μ : ℕ → ℝ≥0∞ := fun l => Mass s (g ⁻¹' {l}) with hμ
  have hμfin : ∀ l, μ l < ⊤ := fun l =>
    hkat {l} (by rw [show ({l} : Set ℕ) = ↑({l} : Finset ℕ) by simp, mass_finset]; simp [hcfin l])
  -- μ → 0
  have hμ0 : Tendsto μ atTop (𝓝 0) := by
    by_contra hcon
    rw [ENNReal.tendsto_nhds_zero] at hcon
    push_neg at hcon
    obtain ⟨ε, hε, hfreq⟩ := hcon
    rw [Filter.frequently_atTop] at hfreq
    -- 选严格递增子列，μ ≥ ε 且 c ≤ 2^{-j}
    have hstep : ∀ (N : ℕ) (j : ℕ), ∃ l ≥ N, ε ≤ μ l ∧ c l ≤ (1 / 2 : ℝ≥0∞) ^ j := by
      intro N j
      have hev := hc0.eventually (gt_mem_nhds (ENNReal.pow_pos (show (0 : ℝ≥0∞) < 1 / 2 by rw [div_eq_mul_inv, one_mul]; exact ENNReal.inv_pos.mpr (by norm_num)) j))
      obtain ⟨N', hN'⟩ := eventually_atTop.mp hev
      obtain ⟨l, hlN, hlε⟩ := hfreq (max N N')
      exact ⟨l, le_trans (le_max_left _ _) hlN, hlε.le,
        (hN' l (le_trans (le_max_right _ _) hlN)).le⟩
    choose! l hlN hlε hlc using hstep
    -- 递归取子列
    let f : ℕ → ℕ := fun j => Nat.rec (motive := fun _ => ℕ) (l 0 0)
      (fun j prev => l (prev + 1) (j + 1)) j
    have hfstep : ∀ j, f (j + 1) = l (f j + 1) (j + 1) := fun j => rfl
    have hfmono : StrictMono f := by
      apply strictMono_nat_of_lt_succ
      intro j
      rw [hfstep]
      exact Nat.lt_of_succ_le (hlN _ _)
    have hfε : ∀ j, ε ≤ μ (f j) := by
      intro j
      cases j with
      | zero => exact hlε 0 0
      | succ j => rw [hfstep]; exact hlε _ _
    have hfc : ∀ j, c (f j) ≤ (1 / 2 : ℝ≥0∞) ^ j := by
      intro j
      cases j with
      | zero =>
        have h := hlc 0 0
        simpa [f] using h
      | succ j => rw [hfstep]; exact hlc _ _
    have hAfin : Mass c (range f) < ⊤ := by
      rw [mass_range_injective hfmono.injective]
      exact (tsum_le_tsum hfc).trans_lt tsum_half_pow_lt_top
    have hAinf : Mass s (g ⁻¹' range f) = ⊤ := by
      rw [← mass_pushforward, mass_range_injective hfmono.injective]
      refine top_unique ?_
      calc (⊤ : ℝ≥0∞) = ∑' _j : ℕ, ε := by simp [ENNReal.tsum_const, hε.ne']
        _ ≤ ∑' j, μ (f j) := tsum_le_tsum hfε
    exact (hkat _ hAfin).ne hAinf
  -- μ 有界
  obtain ⟨M, hMfin, hM⟩ : ∃ M : ℝ≥0∞, M < ⊤ ∧ ∀ l, μ l ≤ M := by
    have hev := hμ0.eventually (gt_mem_nhds one_pos)
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev
    refine ⟨∑ i ∈ Finset.range N, μ i + 1, ?_, fun l => ?_⟩
    · exact ENNReal.add_lt_top.mpr ⟨ENNReal.sum_lt_top.mpr (fun i _ => hμfin i), ENNReal.one_lt_top⟩
    · by_cases hl : l < N
      · exact le_trans (Finset.single_le_sum (fun i _ => bot_le) (Finset.mem_range.mpr hl)) le_self_add
      · exact le_trans (hN l (le_of_not_gt hl)).le le_add_self
  -- 反设每个 C 的超出都不可和，选互不交块
  by_contra hcon
  push_neg at hcon
  -- 单步：给定已用有限集 U 与 j，选与 U 不交的块 B，μ 质量 ∈[1,1+M]，c 质量 ≤2^{-j}
  have hblock : ∀ (U : Finset ℕ) (j : ℕ), ∃ B : Finset ℕ, Disjoint B U ∧
      1 ≤ ∑ l ∈ B, μ l ∧ ∑ l ∈ B, c l ≤ (1 / 2 : ℝ≥0∞) ^ j := by
    intro U j
    obtain ⟨C, hC⟩ : ∃ C : ℕ, (1 + M) ≤ C * (1 / 2 : ℝ≥0∞) ^ j := by
      obtain ⟨C, hC⟩ := ENNReal.exists_nat_gt (ENNReal.div_ne_top (ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, hMfin⟩).ne (ENNReal.pow_pos (show (0 : ℝ≥0∞) < 1 / 2 by rw [div_eq_mul_inv, one_mul]; exact ENNReal.inv_pos.mpr (by norm_num)) j).ne')
      refine ⟨C, ?_⟩
      rw [ENNReal.div_lt_iff (Or.inl (ENNReal.pow_pos (show (0 : ℝ≥0∞) < 1 / 2 by rw [div_eq_mul_inv, one_mul]; exact ENNReal.inv_pos.mpr (by norm_num)) j).ne') (Or.inl (ENNReal.pow_lt_top (by norm_num)).ne)] at hC
      exact hC.le
    set e : ℕ → ℝ≥0∞ := fun l => μ l - C * c l with he
    have hsum : ∑' l, e l = ⊤ := top_unique (by simpa [he] using hcon C)
    have hUfin : ∑ l ∈ U, e l < ⊤ :=
      ENNReal.sum_lt_top.mpr (fun l _ => tsub_le_self.trans_lt (hμfin l))
    obtain ⟨F, hF⟩ : ∃ F : Finset ℕ, 1 + ∑ l ∈ U, e l < ∑ l ∈ F, e l := by
      by_contra hno
      push_neg at hno
      have hle : ∑' l, e l ≤ 1 + ∑ l ∈ U, e l := by
        rw [tsum_eq_iSup_sum]
        exact iSup_le hno
      rw [hsum] at hle
      exact (ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, hUfin⟩).not_ge hle
    -- 去掉 U 部分
    have hFU : 1 < ∑ l ∈ F \ U, e l := by
      have hsplit : ∑ l ∈ F, e l ≤ ∑ l ∈ F \ U, e l + ∑ l ∈ U, e l := by
        calc ∑ l ∈ F, e l ≤ ∑ l ∈ (F \ U) ∪ U, e l :=
              Finset.sum_le_sum_of_subset_of_nonneg
                (fun x hx => by by_cases hxU : x ∈ U <;> simp [hx, hxU])
                (fun x _ _ => bot_le)
          _ = ∑ l ∈ F \ U, e l + ∑ l ∈ U, e l := Finset.sum_union Finset.disjoint_sdiff.symm
      have := lt_of_lt_of_le hF hsplit
      exact (ENNReal.add_lt_add_iff_right hUfin.ne).mp this
    -- 只保留正超出项
    set G : Finset ℕ := (F \ U).filter (fun l => C * c l < μ l) with hG
    have hGe : 1 ≤ ∑ l ∈ G, e l := by
      refine le_trans hFU.le ?_
      rw [Finset.sum_filter]
      apply Finset.sum_le_sum
      intro l _
      by_cases h : C * c l < μ l
      · rw [if_pos h]
      · rw [if_neg h]
        simp [he, tsub_eq_zero_of_le (le_of_not_gt h)]
    have hGμ : 1 ≤ ∑ l ∈ G, μ l :=
      le_trans hGe (Finset.sum_le_sum fun l _ => tsub_le_self)
    obtain ⟨B, hBG, hB1, hB2⟩ := exists_trim hM hGμ
    refine ⟨B, ?_, hB1, ?_⟩
    · exact Finset.disjoint_left.mpr (fun l hlB hlU =>
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hBG hlB)).1).2 hlU)
    · have hCle : C * ∑ l ∈ B, c l ≤ ∑ l ∈ B, μ l := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum (fun l hl =>
          (Finset.mem_filter.mp (hBG hl)).2.le)
      have hCpos : (0 : ℝ≥0∞) < C := by
        by_contra h0
        simp only [not_lt, nonpos_iff_eq_zero] at h0
        rw [h0] at hC
        simp at hC
      calc ∑ l ∈ B, c l = (C : ℝ≥0∞)⁻¹ * (C * ∑ l ∈ B, c l) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel hCpos.ne' (by simp), one_mul]
        _ ≤ (C : ℝ≥0∞)⁻¹ * (1 + M) := by
            exact mul_le_mul le_rfl (le_trans hCle hB2) bot_le bot_le
        _ ≤ (1 / 2 : ℝ≥0∞) ^ j := by
            rw [mul_comm ((C : ℝ≥0∞)⁻¹)]
            exact (ENNReal.div_le_iff hCpos.ne' (by simp)).mpr
              (hC.trans_eq (mul_comm _ _))
  -- 递归选块
  choose! B hBdisj hBμ hBc using hblock
  let U : ℕ → Finset ℕ := fun j => Nat.rec (motive := fun _ => Finset ℕ) ∅
    (fun j Uj => Uj ∪ B Uj j) j
  have hUstep : ∀ j, U (j + 1) = U j ∪ B (U j) j := fun j => rfl
  set blk : ℕ → Finset ℕ := fun j => B (U j) j with hblk
  have hblkdisj : ∀ j, Disjoint (blk j) (U j) := fun j => hBdisj _ _
  have hUmono : ∀ {i j}, i ≤ j → U i ⊆ U j := by
    intro i j hij
    induction j with
    | zero => simp [Nat.le_zero.mp hij]
    | succ j ih =>
      by_cases h : i ≤ j
      · exact (ih h).trans (by rw [hUstep]; exact Finset.subset_union_left)
      · have : i = j + 1 := by omega
        rw [this]
  have hpair : Pairwise (fun i j => Disjoint (blk i) (blk j)) := by
    intro i j hij
    wlog hlt : i < j generalizing i j
    · exact (this (Ne.symm hij) (lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hij))).symm
    · refine Finset.disjoint_left.mpr (fun l hl hl' => ?_)
      have hsub : blk i ⊆ U j := by
        have h1 : blk i ⊆ U (i + 1) := by
          rw [hUstep]; exact Finset.subset_union_right
        exact h1.trans (hUmono hlt)
      exact Finset.disjoint_left.mp (hblkdisj j) hl' (hsub hl)
  set A : Set ℕ := ⋃ j, blk j with hA
  have hAfin : Mass c A < ⊤ := by
    refine (mass_iUnion_le c _).trans_lt ?_
    exact (tsum_le_tsum (fun j => by
      rw [mass_finset]; exact hBc (U j) j)).trans_lt tsum_half_pow_lt_top
  have hAinf : Mass s (g ⁻¹' A) = ⊤ := by
    rw [← mass_pushforward]
    have hdecomp : Mass μ A = ∑' j, ∑ l ∈ blk j, μ l := by
      rw [Mass, tsum_subtype]
      have hblk_eq : ∀ j, ∑ l ∈ blk j, μ l = ∑' l, ((blk j : Set ℕ)).indicator μ l :=
        fun j => by rw [← mass_finset, Mass, tsum_subtype]
      simp_rw [hblk_eq]
      rw [tsum_comm]
      apply tsum_congr
      intro l
      by_cases hl : l ∈ A
      · obtain ⟨j, hj⟩ := mem_iUnion.mp hl
        rw [indicator_of_mem hl]
        rw [tsum_eq_single j]
        · rw [indicator_of_mem hj]
        · intro i hi
          rw [indicator_of_notMem]
          intro hli
          exact Finset.disjoint_left.mp (hpair (Ne.symm hi)) hj hli
      · rw [indicator_of_notMem hl]
        symm
        apply tsum_eq_zero_iff.mpr
        intro j
        exact indicator_of_notMem (f := μ) (fun h => hl (mem_iUnion.mpr ⟨j, h⟩))
    rw [hdecomp]
    refine top_unique ?_
    calc (⊤ : ℝ≥0∞) = ∑' _j : ℕ, 1 := by simp [ENNReal.tsum_const]
      _ ≤ ∑' j, ∑ l ∈ blk j, μ l := tsum_le_tsum (fun j => hBμ (U j) j)
  exact (hkat A hAfin).ne hAinf

end KiharaNg
