import KiharaNgExamples

/-! 原文 §6.2 判据 (3)：固定参数时存在余无限 S 使 Sum_h ≤° Sum_S
当且仅当 d_n r_n / b_n 的下极限有限（形式化为经常有界）。 -/
namespace KiharaNg
open Set Filter
open scoped ENNReal BigOperators

namespace BlockData
variable (D : BlockData)

/-- b_n = 1 + log(1/r_n)。 -/
noncomputable def b (n : ℕ) : ℝ := 1 + Real.log (1 / D.r n)

theorem b_ge_one (n : ℕ) : 1 ≤ D.b n := by
  unfold b
  have h : (0:ℝ) ≤ Real.log (1 / D.r n) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ (D.hrpos n)]
    simpa using D.r_le_one n
  linarith

theorem b_mono : Monotone D.b := by
  intro i j hij
  unfold b
  have h1 : D.r j ≤ D.r i := D.hranti hij
  have h2 : (1:ℝ) / D.r i ≤ 1 / D.r j :=
    one_div_le_one_div_of_le (D.hrpos j) h1
  have h3 := Real.log_le_log (by positivity) h2
  linarith

theorem b_tendsto_atTop : Tendsto D.b atTop atTop := by
  rw [tendsto_atTop]
  intro A
  have hev : ∀ᶠ n in atTop, D.r n < Real.exp (-A) :=
    D.r_tendsto_zero.eventually (gt_mem_nhds (Real.exp_pos _))
  filter_upwards [hev] with n hn
  unfold b
  have h1 : Real.exp A < 1 / D.r n := by
    rw [lt_div_iff₀ (D.hrpos n)]
    have h2 : Real.exp A * D.r n < Real.exp A * Real.exp (-A) :=
      mul_lt_mul_of_pos_left hn (Real.exp_pos _)
    rw [← Real.exp_add] at h2
    simp at h2
    linarith [h2]
  have h3 : A < Real.log (1 / D.r n) := by
    have h := Real.log_lt_log (Real.exp_pos A) h1
    rwa [Real.log_exp] at h
  linarith

/-- 判据 (3)。 -/
theorem construction_criterion₃ :
    (∃ S : Set ℕ, ∃ hS : Sᶜ.Infinite,
      GameReduce (sumIdeal harmW harmW_nonneg harmW_not_summable)
        (sumIdeal (D.wgt S) (fun k => (D.wgt_pos S k).le)
          (D.wgt_not_summable hS)))
    ↔ ∃ C, ∀ N, ∃ n ≥ N, D.d n * D.r n ≤ C * D.b n := by
  constructor
  · rintro ⟨S, hS, hred⟩
    obtain ⟨C, hC⟩ := (D.construction_criterion₁ hS).mp hred
    refine ⟨C, fun N => ?_⟩
    obtain ⟨n, hnS, hnN⟩ := hS.exists_gt N
    refine ⟨n, hnN.le, ?_⟩
    have h1 := hC n
    have hbw : D.bw S n = D.r n := by
      unfold bw
      rw [if_neg hnS]
    have ha : D.a S n = D.b n := by
      unfold a b
      rw [hbw]
    have hM : 0 ≤ D.M S n :=
      Finset.sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (D.bw_pos S j).le
    rw [hbw, ha] at h1
    have h2 : (D.d n : ℝ) * D.r n ≤ D.M S n + D.d n * D.r n := by linarith
    exact le_trans h2 h1
  · rintro ⟨C, hfreq⟩
    -- WLOG C ≥ 1
    set C' : ℝ := max C 1 with hC'
    have hC'1 : 1 ≤ C' := le_max_right _ _
    have hfreq' : ∀ N, ∃ n ≥ N, D.d n * D.r n ≤ C' * D.b n := by
      intro N
      obtain ⟨n, hnN, hn⟩ := hfreq N
      refine ⟨n, hnN, hn.trans ?_⟩
      apply mul_le_mul_of_nonneg_right (le_max_left _ _)
      linarith [D.b_ge_one n]
    classical
    -- 选择步：给定下界 prev 与累计 A，选重块指标
    have hstep : ∀ (prev : ℕ) (A : ℝ), ∃ n, prev < n ∧
        D.d n * D.r n ≤ C' * D.b n ∧ A ≤ D.b n := by
      intro prev A
      obtain ⟨N, hN⟩ := eventually_atTop.mp
        (D.b_tendsto_atTop.eventually_ge_atTop A)
      obtain ⟨n, hnN, hn⟩ := hfreq' (max (prev + 1) N)
      exact ⟨n, by omega, hn, hN n (le_trans (le_max_right _ _) hnN)⟩
    choose! nxt hnxt_gt hnxt_E hnxt_b using hstep
    -- 递归序列 (n_j, A_j)，A_0 = 1
    set seq : ℕ → ℕ × ℝ := fun j => Nat.rec (motive := fun _ => ℕ × ℝ)
      (nxt 0 1, 1)
      (fun j sj => (nxt sj.1 (sj.2 + D.d sj.1 * D.r sj.1),
        sj.2 + D.d sj.1 * D.r sj.1)) j with hseq
    set nseq : ℕ → ℕ := fun j => (seq j).1 with hnseq
    set Aseq : ℕ → ℝ := fun j => (seq j).2 with hAseq
    have hseq_succ : ∀ j, seq (j + 1)
        = (nxt (nseq j) (Aseq j + D.d (nseq j) * D.r (nseq j)),
          Aseq j + D.d (nseq j) * D.r (nseq j)) := fun j => rfl
    have hn_succ : ∀ j, nseq (j + 1)
        = nxt (nseq j) (Aseq j + D.d (nseq j) * D.r (nseq j)) := fun j => by
      rw [hnseq, hseq_succ]
    have hA_succ : ∀ j, Aseq (j + 1) = Aseq j + D.d (nseq j) * D.r (nseq j) :=
      fun j => by rw [hAseq, hseq_succ]
    have hA0 : Aseq 0 = 1 := rfl
    have hn0 : nseq 0 = nxt 0 1 := rfl
    have hmono : StrictMono nseq := by
      apply strictMono_nat_of_lt_succ
      intro j
      rw [hn_succ]
      exact hnxt_gt _ _
    have hE : ∀ j, D.d (nseq j) * D.r (nseq j) ≤ C' * D.b (nseq j) := by
      intro j
      cases j with
      | zero => rw [hn0]; exact hnxt_E 0 1
      | succ j => rw [hn_succ]; exact hnxt_E _ _
    have hAb : ∀ j, Aseq j ≤ D.b (nseq j) := by
      intro j
      cases j with
      | zero => rw [hA0, hn0]; exact hnxt_b 0 1
      | succ j =>
        rw [hA_succ, hn_succ]
        exact hnxt_b _ _
    have hA_eq : ∀ j, Aseq j = 1 + ∑ i ∈ Finset.range j,
        D.d (nseq i) * D.r (nseq i) := by
      intro j
      induction j with
      | zero => simp [hA0]
      | succ j ih => rw [hA_succ, ih, Finset.sum_range_succ]; ring
    -- S = 重块集的余集
    set S : Set ℕ := (range nseq)ᶜ with hSdef
    have hS : Sᶜ.Infinite := by
      rw [hSdef, compl_compl]
      exact infinite_range_of_injective hmono.injective
    refine ⟨S, hS, (D.construction_criterion₁ hS).mpr ⟨C' + 2, fun m => ?_⟩⟩
    -- 记 I = #{i : n_i < m}
    set If : Finset ℕ := (Finset.range m).filter (fun i => nseq i < m) with hIf
    set I : ℕ := If.card with hI
    have hIf_eq : If = Finset.range I := by
      apply Finset.eq_of_subset_of_card_le
      · intro i hi
        simp only [Finset.mem_range]
        by_contra hcon
        push Not at hcon
        have hsub : If ⊆ Finset.range i := by
          intro j hj
          simp only [hIf, Finset.mem_filter, Finset.mem_range] at hj ⊢
          by_contra hjj
          push Not at hjj
          have h1 : nseq i ≤ nseq j := hmono.monotone hjj
          have h2 : nseq i < m := by
            have hi' : i ∈ If := hi
            simp only [hIf, Finset.mem_filter] at hi'
            exact hi'.2
          omega
        have hcard := Finset.card_le_card hsub
        simp only [Finset.card_range] at hcard
        omega
      · simp [hI]
    have hmem_If : ∀ i, i ∈ If ↔ nseq i < m := by
      intro i
      constructor
      · intro hi
        simp only [hIf, Finset.mem_filter] at hi
        exact hi.2
      · intro hi
        simp only [hIf, Finset.mem_filter, Finset.mem_range]
        refine ⟨?_, hi⟩
        have h1 : i ≤ nseq i := hmono.id_le i
        omega
    -- M m 的上界：重块部分 + 轻块部分 ≤ (A_I - 1) + 1
    have hM_le : D.M S m ≤ Aseq I := by
      have hsplit : D.M S m
          = (∑ j ∈ (Finset.range m).filter (· ∈ range nseq), D.d j * D.bw S j)
            + ∑ j ∈ (Finset.range m).filter (· ∉ range nseq), D.d j * D.bw S j := by
        unfold M
        rw [Finset.sum_filter_add_sum_filter_not]
      rw [hsplit]
      have hheavy_sum : ∑ j ∈ (Finset.range m).filter (· ∈ range nseq),
            D.d j * D.bw S j
          = ∑ i ∈ Finset.range I, D.d (nseq i) * D.r (nseq i) := by
        have himg : (Finset.range m).filter (· ∈ range nseq)
            = If.image nseq := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image,
            mem_range]
          constructor
          · rintro ⟨hjm, i, rfl⟩
            exact ⟨i, (hmem_If i).mpr hjm, rfl⟩
          · rintro ⟨i, hi, rfl⟩
            exact ⟨(hmem_If i).mp hi, i, rfl⟩
        rw [himg, Finset.sum_image (fun x _ y _ h => hmono.injective h), hIf_eq]
        apply Finset.sum_congr rfl
        intro i _
        have hbw : D.bw S (nseq i) = D.r (nseq i) := by
          unfold bw
          rw [if_neg]
          simp [hSdef]
        rw [hbw]
      have hlight_sum : ∑ j ∈ (Finset.range m).filter (· ∉ range nseq),
            D.d j * D.bw S j ≤ 1 := by
        calc ∑ j ∈ (Finset.range m).filter (· ∉ range nseq), D.d j * D.bw S j
            ≤ ∑ j ∈ Finset.range m, (1 / 2 : ℝ) ^ (j + 1) := by
              refine le_trans (Finset.sum_le_sum fun j hj => ?_)
                (Finset.sum_le_sum_of_subset_of_nonneg
                  Finset.filter_subset (fun j _ _ => by positivity))
              have hjS : j ∈ S := by
                simp only [Finset.mem_filter] at hj
                exact hj.2
              have hbw : D.bw S j = D.r (j + 1) := by
                unfold bw
                rw [if_pos hjS]
              rw [hbw]
              exact D.htail j
          _ ≤ 1 := by
              have h : ∑ j ∈ Finset.range m, (1 / 2 : ℝ) ^ (j + 1)
                  = 1 - (1 / 2) ^ m := by
                induction m with
                | zero => simp
                | succ m ih =>
                  rw [Finset.sum_range_succ, ih, pow_succ]
                  ring
              rw [h]
              have : (0:ℝ) ≤ (1 / 2) ^ m := by positivity
              linarith
      rw [hheavy_sum]
      have hA := hA_eq I
      linarith [hlight_sum, hA]
    -- A_I 的界
    have hA_bound : Aseq I ≤ (C' + 1) * D.b m ∨ I = 0 := by
      by_cases hI0 : I = 0
      · exact Or.inr hI0
      · left
        obtain ⟨j, rfl⟩ : ∃ j, I = j + 1 := ⟨I - 1, by omega⟩
        have hj : nseq j < m := (hmem_If j).mp (by rw [hIf_eq]; simp)
        calc Aseq (j + 1) = Aseq j + D.d (nseq j) * D.r (nseq j) := hA_succ j
          _ ≤ D.b (nseq j) + C' * D.b (nseq j) :=
              add_le_add (hAb j) (hE j)
          _ = (C' + 1) * D.b (nseq j) := by ring
          _ ≤ (C' + 1) * D.b m :=
              mul_le_mul_of_nonneg_left (D.b_mono hj.le) (by linarith)
    by_cases hmS : m ∈ S
    · -- 轻块
      have ha : D.a S m = D.b (m + 1) := by
        unfold a b bw
        rw [if_pos hmS]
      have hdbw : D.d m * D.bw S m ≤ 1 := by
        have hbw : D.bw S m = D.r (m + 1) := by
          unfold bw
          rw [if_pos hmS]
        rw [hbw]
        refine le_trans (D.htail m) ?_
        calc (1 / 2 : ℝ) ^ (m + 1) ≤ (1 / 2) ^ 0 :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.zero_le _)
          _ = 1 := pow_zero _
      have ha1 : 1 ≤ D.a S m := D.a_ge_one S m
      rcases hA_bound with hA | hI0
      · have hbm : D.b m ≤ D.a S m := by
          rw [ha]
          exact D.b_mono (Nat.le_succ m)
        nlinarith [hM_le, hdbw, hA, hbm, ha1, hC'1]
      · have hA : Aseq I = 1 := by rw [hI0]; exact hA0
        nlinarith [hM_le, hdbw, hA, ha1, hC'1]
    · -- 重块 m = n_I
      obtain ⟨i, hi⟩ : ∃ i, nseq i = m := by
        have : m ∈ range nseq := by
          by_contra h
          exact hmS h
        exact this
      have hiI : i = I := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with h | h
        · have : nseq i < m := by
            have h1 : i ∈ If := by rw [hIf_eq]; exact Finset.mem_range.mpr h
            exact (hmem_If i).mp h1
          omega
        · have h1 : nseq I < m := by
            have h2 : nseq I < nseq i := hmono h
            omega
          have h3 : I ∈ If := (hmem_If I).mpr h1
          rw [hIf_eq] at h3
          simp at h3
      have ha : D.a S m = D.b m := by
        unfold a b bw
        rw [if_neg hmS]
      have hbw : D.bw S m = D.r m := by
        unfold bw
        rw [if_neg hmS]
      have hA : Aseq I ≤ D.b m := by
        have h := hAb I
        rwa [← hi, hiI] at h
      have hdbw : D.d m * D.bw S m ≤ C' * D.b m := by
        rw [hbw, ← hi, ← hiI]
        exact hE I
      have ha1 : 1 ≤ D.a S m := D.a_ge_one S m
      nlinarith [hM_le, hdbw, hA, ha1, hC'1, ha.le, ha.ge]

end BlockData

/-- 例 B 参数下没有任何余无限 S 给出中间归约（原文 §6.2 末段）。 -/
theorem exampleB_no_intermediate :
    ∃ D : BlockData, ∀ S : Set ℕ, ∀ hS : Sᶜ.Infinite,
      ¬ GameReduce (sumIdeal harmW harmW_nonneg harmW_not_summable)
        (sumIdeal (D.wgt S) (fun k => (D.wgt_pos S k).le)
          (D.wgt_not_summable hS)) := by
  obtain ⟨D, hr_eq, hd_eq⟩ := exists_blockData_exact
  refine ⟨D, fun S hS hred => ?_⟩
  obtain ⟨C, hfreq⟩ := (D.construction_criterion₃).mp ⟨S, hS, hred⟩
  -- b n ≤ 2 + 3 log (B n)（n ≥ 2），d n r n ≥ B n，矛盾
  have hBexp : ∀ m, 1 ≤ m → (2:ℝ) ^ (m - 1) ≤ D.B m := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0
        simp [BlockData.B, D.hd0]
      · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
        have ih' := ih hm1
        have hd_ge : (D.B m : ℝ) ≤ D.d m := by
          have h1 : (D.B m : ℝ) / D.r m ≤ D.d m := by
            rw [hd_eq m hm1]
            exact Nat.le_ceil _
          have h2 : (D.B m : ℝ) ≤ D.B m / D.r m := by
            rw [le_div_iff₀ (D.hrpos m)]
            have hr1 : D.r m ≤ 1 := D.r_le_one m
            have hBnn : (0:ℝ) ≤ D.B m := by positivity
            nlinarith [hr1, hBnn]
          exact le_trans h2 h1
        have hBsucc : (D.B (m + 1) : ℝ) = D.B m + D.d m := by
          rw [D.B_succ]
          push_cast
          ring
        have hexp : (2:ℝ) ^ (m + 1 - 1) = 2 * 2 ^ (m - 1) := by
          have hidx : m + 1 - 1 = (m - 1) + 1 := by omega
          rw [hidx, pow_succ]
          ring
        rw [hexp, hBsucc]
        linarith [ih', hd_ge]
  by_cases hC0 : C ≤ 0
  · obtain ⟨n, -, hn⟩ := hfreq 2
    have h1 : (0:ℝ) < D.d n * D.r n :=
      mul_pos (by exact_mod_cast D.hdpos n) (D.hrpos n)
    have h2 : C * D.b n ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hC0 (le_trans zero_le_one (D.b_ge_one n))
    linarith
  · have hCpos : 0 < C := lt_of_not_ge hC0
    have hlog_small : ∀ᶠ x : ℝ in atTop, Real.log x ≤ x / (6 * C) := by
      have h := (Asymptotics.isLittleO_iff.mp Real.isLittleO_log_id_atTop)
        (show (0:ℝ) < 1 / (6 * C) by positivity)
      filter_upwards [h, eventually_ge_atTop (1:ℝ)] with x hx hx1
      simp only [id_eq, Real.norm_eq_abs] at hx
      have hlognn : 0 ≤ Real.log x := Real.log_nonneg hx1
      rw [abs_of_nonneg hlognn, abs_of_nonneg (by linarith)] at hx
      calc Real.log x ≤ 1 / (6 * C) * x := hx
        _ = x / (6 * C) := by ring
    obtain ⟨X, hX⟩ := eventually_atTop.mp hlog_small
    obtain ⟨N, hN⟩ := exists_nat_gt (max X (8 * C + 2))
    obtain ⟨n, hnN, hn⟩ := hfreq (max N 2)
    have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hnN
    have hnN' : N ≤ n := le_trans (le_max_left _ _) hnN
    have hBn_big : max X (8 * C + 2) < D.B n := by
      have h1 : n ≤ D.B n := D.B_ge n
      have h2 : (N : ℝ) ≤ D.B n := by exact_mod_cast le_trans hnN' h1
      linarith [hN, h2]
    have hBnX : X ≤ D.B n := le_trans (le_max_left _ _) hBn_big.le
    have hBnC : 8 * C + 2 < D.B n :=
      lt_of_le_of_lt (le_max_right X (8 * C + 2)) hBn_big
    -- b n = 1 + n log 2 + log (d (n-1)) ≤ 2 + 3 log (B n)
    have hb_eq : D.b n = 1 + n * Real.log 2 + Real.log (D.d (n - 1)) := by
      unfold BlockData.b
      rw [hr_eq n (by omega)]
      have hdpos : (0:ℝ) < D.d (n - 1) := by exact_mod_cast D.hdpos _
      have h1 : (1:ℝ) / ((1 / 2) ^ n / D.d (n - 1)) = 2 ^ n * D.d (n - 1) := by
        field_simp
        rw [div_pow]
        field_simp
      rw [h1, Real.log_mul (by positivity) (ne_of_gt hdpos), Real.log_pow]
      ring
    have hd_le_B : (D.d (n - 1) : ℝ) ≤ D.B n := by
      unfold BlockData.B
      rw [Nat.cast_sum]
      exact Finset.single_le_sum (fun j _ => Nat.cast_nonneg _)
        (Finset.mem_range.mpr (by omega))
    have hn_log : (n : ℝ) ≤ 2 * Real.log (D.B n) + 1 := by
      have h1 := hBexp n (by omega)
      have h2 : Real.log ((2:ℝ) ^ (n - 1)) ≤ Real.log (D.B n) :=
        Real.log_le_log (by positivity) h1
      rw [Real.log_pow] at h2
      have hlog2 : (1:ℝ) / 2 ≤ Real.log 2 := by
        have h := Real.log_two_gt_d9
        norm_num at h ⊢
        linarith
      have hidx : ((n - 1 : ℕ) : ℝ) = n - 1 := by
        rw [Nat.cast_sub (by omega)]; simp
      rw [hidx] at h2
      have hB1 : (1:ℝ) ≤ D.B n := by
        have h3 : n ≤ D.B n := D.B_ge n
        have h4 : 1 ≤ D.B n := le_trans (by omega) h3
        exact_mod_cast h4
      nlinarith [h2, hlog2, Real.log_nonneg hB1]
    have hb_le : D.b n ≤ 2 + 3 * Real.log (D.B n) := by
      rw [hb_eq]
      have hlogd : Real.log (D.d (n - 1)) ≤ Real.log (D.B n) :=
        Real.log_le_log (by exact_mod_cast D.hdpos _) hd_le_B
      have hlog2 : Real.log 2 ≤ 1 := by
        have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
        linarith
      have hn0 : (0:ℝ) ≤ n := by positivity
      have hB1 : (1:ℝ) ≤ D.B n := by
        have h3 : n ≤ D.B n := D.B_ge n
        have h4 : 1 ≤ D.B n := le_trans (by omega) h3
        exact_mod_cast h4
      nlinarith [hn_log, hlogd, hlog2, mul_le_mul_of_nonneg_left hlog2 hn0,
        Real.log_nonneg hB1]
    have hdr_ge : (D.B n : ℝ) ≤ D.d n * D.r n := by
      have h := D.hB n (by omega)
      unfold BlockData.B at h ⊢
      push_cast at h ⊢
      linarith [h]
    have hlogB := hX (D.B n) hBnX
    have hchain : (D.B n : ℝ) ≤ C * (2 + 3 * Real.log (D.B n)) :=
      le_trans hdr_ge (le_trans hn (mul_le_mul_of_nonneg_left hb_le hCpos.le))
    have h1 : C * (3 * Real.log (D.B n)) ≤ D.B n / 2 := by
      have h2 := mul_le_mul_of_nonneg_left hlogB (by positivity : (0:ℝ) ≤ 3 * C)
      have h3 : 3 * C * (D.B n / (6 * C)) = D.B n / 2 := by
        field_simp
        ring
      linarith [h2, h3.le]
    linarith [hchain, h1, hBnC, hCpos]

end KiharaNg
