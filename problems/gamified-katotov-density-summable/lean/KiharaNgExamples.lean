import KiharaNgConstruction

/-! 原文 §6.1：参数依赖是本质的。统一递归构造：d_n=⌈B_n/r_n⌉，
r_n 按额外要求选取（例 A 极小、例 B 精确 2^{-n}/d_{n-1}、
例 C 偶数步极小、奇数步精确），三种比较方向均可实现。 -/
namespace KiharaNg
open Set Filter
open scoped ENNReal BigOperators

/-- 通用递归构造：给定每步对 r_n 的额外要求（在约束
0<r_n≤r_{n-1}/2、d_{n-1}r_n≤2^{-n} 下可满足），得到块数据。 -/
theorem exists_blockData (extra : ℕ → ℕ → ℕ → ℝ → Prop)
    (hextra : ∀ n B dprev rprev, 1 ≤ n → 1 ≤ B → 1 ≤ dprev → 0 < rprev →
      1 / rprev ≤ dprev →
      ∃ r, 0 < r ∧ r ≤ rprev / 2 ∧ dprev * r ≤ (1 / 2 : ℝ) ^ n ∧ extra n B dprev r) :
    ∃ D : BlockData, (∀ n, 1 ≤ n → extra n (D.B n) (D.d (n - 1)) (D.r n)) ∧
      ∀ n, 1 ≤ n → D.d n = Nat.ceil (D.B n / D.r n) := by
  classical
  -- 选择函数
  set F : ℕ → ℕ → ℕ → ℝ → ℝ := fun n B dprev rprev =>
    if h : 1 ≤ n ∧ 1 ≤ B ∧ 1 ≤ dprev ∧ 0 < rprev ∧ 1 / rprev ≤ dprev then
      Classical.choose (hextra n B dprev rprev h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2)
    else 1 with hF
  have hFspec : ∀ n B dprev rprev, 1 ≤ n → 1 ≤ B → 1 ≤ dprev → 0 < rprev →
      1 / rprev ≤ dprev →
      0 < F n B dprev rprev ∧ F n B dprev rprev ≤ rprev / 2 ∧
      dprev * F n B dprev rprev ≤ (1 / 2 : ℝ) ^ n ∧ extra n B dprev (F n B dprev rprev) := by
    intro n B dprev rprev h1 h2 h3 h4 h5
    have h : 1 ≤ n ∧ 1 ≤ B ∧ 1 ≤ dprev ∧ 0 < rprev ∧ 1 / rprev ≤ dprev :=
      ⟨h1, h2, h3, h4, h5⟩
    simp only [hF, dif_pos h]
    exact Classical.choose_spec (hextra n B dprev rprev h1 h2 h3 h4 h5)
  -- 三元组递归 (B n, r n, d n)
  set T : ℕ → ℕ × ℝ × ℕ := fun n => Nat.rec (motive := fun _ => ℕ × ℝ × ℕ)
    (0, 1, 1)
    (fun n Tn =>
      let B' := Tn.1 + Tn.2.2
      let r' := F (n + 1) B' Tn.2.2 Tn.2.1
      (B', r', Nat.ceil (B' / r'))) n with hT
  set Bseq : ℕ → ℕ := fun n => (T n).1 with hBseq
  set rseq : ℕ → ℝ := fun n => (T n).2.1 with hrseq
  set dseq : ℕ → ℕ := fun n => (T n).2.2 with hdseq
  have hTstep : ∀ n, T (n + 1) = (Bseq n + dseq n,
      F (n + 1) (Bseq n + dseq n) (dseq n) (rseq n),
      Nat.ceil ((Bseq n + dseq n) / F (n + 1) (Bseq n + dseq n) (dseq n) (rseq n))) :=
    fun n => rfl
  have hBstep : ∀ n, Bseq (n + 1) = Bseq n + dseq n := fun n => by
    rw [hBseq]; simp [hTstep]
  have hrstep : ∀ n, rseq (n + 1) = F (n + 1) (Bseq n + dseq n) (dseq n) (rseq n) :=
    fun n => by rw [hrseq]; simp [hTstep]
  have hdstep : ∀ n, dseq (n + 1)
      = Nat.ceil ((Bseq n + dseq n) / F (n + 1) (Bseq n + dseq n) (dseq n) (rseq n)) :=
    fun n => by rw [hdseq]; simp [hTstep]
  -- 不变式
  have hinv : ∀ n, 1 ≤ dseq n ∧ 0 < rseq n ∧ 1 / rseq n ≤ dseq n ∧
      Bseq n = ∑ j ∈ Finset.range n, dseq j := by
    intro n
    induction n with
    | zero => refine ⟨le_rfl, one_pos, by simp, rfl⟩
    | succ n ih =>
      obtain ⟨hd1, hrpos, hle, hBsum⟩ := ih
      have hB' : 1 ≤ Bseq n + dseq n := by omega
      obtain ⟨hr'pos, -, -, -⟩ := hFspec (n + 1) (Bseq n + dseq n) (dseq n) (rseq n)
        (Nat.succ_pos n) hB' hd1 hrpos hle
      have hd' : dseq (n + 1) = Nat.ceil (Bseq (n + 1) / rseq (n + 1)) := by
        rw [hdstep, hrstep, hBstep]
      refine ⟨?_, by rwa [hrstep], ?_, ?_⟩
      · rw [hd']
        rw [Nat.one_le_ceil_iff]
        positivity
      · rw [hd']
        have h1 : (Bseq (n + 1) : ℝ) / rseq (n + 1) ≤ Nat.ceil (Bseq (n + 1) / rseq (n + 1)) :=
          Nat.le_ceil _
        have h2 : (1 : ℝ) ≤ Bseq (n + 1) := by
          rw [hBstep]; exact_mod_cast hB'
        rw [hrstep] at hr'pos ⊢
        have h3 : 1 / F (n + 1) (Bseq n + dseq n) (dseq n) (rseq n)
            ≤ Bseq (n + 1) / F (n + 1) (Bseq n + dseq n) (dseq n) (rseq n) :=
          (div_le_div_right hr'pos).mpr h2
        exact le_trans h3 (by exact_mod_cast h1)
      · rw [hBstep, hBsum, Finset.sum_range_succ]
  -- 组装 BlockData
  have hspec : ∀ n, 0 < rseq (n + 1) ∧ rseq (n + 1) ≤ rseq n / 2 ∧
      dseq n * rseq (n + 1) ≤ (1 / 2 : ℝ) ^ (n + 1) ∧
      extra (n + 1) (Bseq (n + 1)) (dseq n) (rseq (n + 1)) := by
    intro n
    obtain ⟨hd1, hrpos, hle, -⟩ := hinv n
    have hB' : 1 ≤ Bseq n + dseq n := by omega
    obtain ⟨h1, h2, h3, h4⟩ := hFspec (n + 1) (Bseq n + dseq n) (dseq n) (rseq n)
      (Nat.succ_pos n) hB' hd1 hrpos hle
    rw [hrstep, hBstep]
    exact ⟨h1, h2, h3, h4⟩
  refine ⟨{
    d := dseq
    r := rseq
    hd0 := rfl
    hr0 := rfl
    hdpos := fun n => (hinv n).1
    hrpos := fun n => (hinv n).2.1
    hranti := by
      apply antitone_nat_of_succ_le
      intro n
      have h := (hspec n).2.1
      have hpos := (hinv n).2.1
      linarith
    hB := by
      intro n hn
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have hd' : dseq (m + 1) = Nat.ceil (Bseq (m + 1) / rseq (m + 1)) := by
        rw [hdstep, hrstep, hBstep]
      have h1 : (Bseq (m + 1) : ℝ) / rseq (m + 1) ≤ dseq (m + 1) := by
        rw [hd']; exact Nat.le_ceil _
      have h2 : (Bseq (m + 1) : ℝ) ≤ rseq (m + 1) * dseq (m + 1) := by
        rw [div_le_iff₀ (hspec m).1] at h1
        linarith [h1]
      have hBsum : Bseq (m + 1) = ∑ j ∈ Finset.range (m + 1), dseq j := (hinv _).2.2.2
      rw [← hBsum]
      exact_mod_cast h2
    htail := fun n => (hspec n).2.2.1
  }, ?_, ?_⟩
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have h := (hspec m).2.2.2
    have hBsum : Bseq (m + 1) = ∑ j ∈ Finset.range (m + 1), dseq j := (hinv _).2.2.2
    simpa [BlockData.B, hBsum] using h
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hd' : dseq (m + 1) = Nat.ceil (Bseq (m + 1) / rseq (m + 1)) := by
      rw [hdstep, hrstep, hBstep]
    have hBsum : Bseq (m + 1) = ∑ j ∈ Finset.range (m + 1), dseq j := (hinv _).2.2.2
    simpa [BlockData.B, hBsum] using hd'


/-- 例 A：r_n 极小（log(1/r_n)≥3B_n），任意余无限 S 都有 Sum_h <° Sum_S。 -/
theorem exampleA : ∃ D : BlockData, ∀ S : Set ℕ, Sᶜ.Infinite →
    GameReduce (sumIdeal harmW harmW_nonneg harmW_not_summable)
      (sumIdeal (D.wgt S) (fun k => (D.wgt_pos S k).le) (D.wgt_not_summable ‹_›)) ∧
    ¬ GameReduce (sumIdeal (D.wgt S) (fun k => (D.wgt_pos S k).le)
        (D.wgt_not_summable ‹_›))
      (sumIdeal harmW harmW_nonneg harmW_not_summable) := by
  obtain ⟨D, hD, hd_eq⟩ := exists_blockData (fun n B _ r => 3 * B ≤ Real.log (1 / r)) (by
    intro n B dprev rprev hn hB hd hr hle
    refine ⟨min (rprev / 2) (min ((1 / 2 : ℝ) ^ n / dprev) (Real.exp (-(3 * B)))),
      by positivity, min_le_left _ _, ?_, ?_⟩
    · refine (mul_le_mul_of_nonneg_left (min_le_right _ _ |>.trans (min_le_left _ _))
        (Nat.cast_nonneg _)).trans ?_
      rw [mul_div_cancel₀]
      exact ne_of_gt (by exact_mod_cast hd)
    · have h1 : min (rprev / 2) (min ((1 / 2 : ℝ) ^ n / dprev) (Real.exp (-(3 * B))))
          ≤ Real.exp (-(3 * B)) := (min_le_right _ _).trans (min_le_right _ _)
      have hpos : 0 < min (rprev / 2) (min ((1 / 2 : ℝ) ^ n / dprev)
          (Real.exp (-(3 * B)))) := by positivity
      have h2 : Real.log (1 / min (rprev / 2)
            (min ((1 / 2 : ℝ) ^ n / dprev) (Real.exp (-(3 * B)))))
          ≥ Real.log (1 / Real.exp (-(3 * B))) := by
        apply Real.log_le_log (by positivity)
        exact one_div_le_one_div_of_le (Real.exp_pos _) h1
      rw [one_div, Real.log_inv, Real.log_exp] at h2
      linarith)
  refine ⟨D, fun S hS => ?_⟩
  have hcrit1 : ∃ C, ∀ n, D.M S n + D.d n * D.bw S n ≤ C * D.a S n := by
    refine ⟨1, fun n => ?_⟩
    rw [one_mul]
    by_cases hn : n = 0
    · subst hn
      simp [BlockData.M, BlockData.a, BlockData.bw, D.hr0, D.hd0]
    · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
      have hBn : (1 : ℝ) ≤ D.B n := by
        have h1 : n ≤ D.B n := D.B_ge n
        have h2 : 1 ≤ D.B n := le_trans hn1 h1
        exact_mod_cast h2
      have hM : D.M S n ≤ D.B n := by
        unfold BlockData.M BlockData.B
        rw [Nat.cast_sum]
        apply Finset.sum_le_sum
        intro j _
        calc (D.d j : ℝ) * D.bw S j ≤ D.d j * 1 :=
              mul_le_mul_of_nonneg_left (D.bw_le_one S j) (Nat.cast_nonneg _)
          _ = D.d j := mul_one _
      have hdr : D.d n * D.bw S n ≤ D.B n + 1 := by
        have h1 : (D.d n : ℝ) ≤ D.B n / D.r n + 1 := by
          rw [hd_eq n hn1]
          exact le_of_lt (Nat.ceil_lt_add_one (by positivity))
        have h2 : D.d n * D.r n ≤ D.B n + 1 := by
          have h3 := mul_le_mul_of_nonneg_right h1 (D.hrpos n).le
          rw [add_mul, div_mul_cancel₀ _ (D.hrpos n).ne', one_mul] at h3
          have hr1 : D.r n ≤ 1 := D.r_le_one n
          linarith
        exact le_trans (mul_le_mul_of_nonneg_left (D.bw_le_r S n) (Nat.cast_nonneg _)) h2
      have hlog : 3 * D.B n ≤ Real.log (1 / D.bw S n) := by
        refine le_trans (hD n hn1) ?_
        apply Real.log_le_log (by positivity)
        exact one_div_le_one_div_of_le (D.bw_pos S n) (D.bw_le_r S n)
      have ha : Real.log (1 / D.bw S n) ≤ D.a S n := by
        unfold BlockData.a
        have : (0:ℝ) ≤ 1 := zero_le_one
        linarith [Real.log_nonneg (by
          rw [le_div_iff₀ (D.bw_pos S n)]
          simpa using D.bw_le_one S n : (1:ℝ) ≤ 1 / D.bw S n)]
      linarith [hM, hdr, hlog, ha, hBn]
  constructor
  · exact (D.construction_criterion₁ hS).mpr hcrit1
  · intro hred
    exact D.construction_not_equiv hS ⟨hcrit1, (D.construction_criterion₂ hS).mp hred⟩

/-- 例 B 的 r 选取：r_n=2^{-n}/d_{n-1} 精确成立时可选。 -/
theorem exists_blockData_exact :
    ∃ D : BlockData, (∀ n, 1 ≤ n → D.r n = (1 / 2 : ℝ) ^ n / D.d (n - 1)) ∧
      ∀ n, 1 ≤ n → D.d n = Nat.ceil (D.B n / D.r n) := by
  obtain ⟨D, hD, hd⟩ := exists_blockData (fun n _ dprev r => r = (1 / 2 : ℝ) ^ n / dprev) (by
    intro n B dprev rprev hn hB hd hr hle
    refine ⟨(1 / 2 : ℝ) ^ n / dprev, by positivity, ?_, by
      rw [mul_div_cancel₀]; exact ne_of_gt (by exact_mod_cast hd), rfl⟩
    rw [div_le_iff₀ (by exact_mod_cast hd : (0:ℝ) < dprev)]
    have h1 : (1:ℝ) ≤ rprev * dprev := by
      rw [div_le_iff₀ hr] at hle
      linarith [hle]
    have h2 : (1 / 2 : ℝ) ^ n ≤ 1 / 2 := by
      calc (1 / 2 : ℝ) ^ n ≤ (1 / 2) ^ 1 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
        _ = 1 / 2 := pow_one _
    have h3 : rprev / 2 * dprev = (rprev * dprev) / 2 := by ring
    rw [h3]
    linarith [h1, h2])
  exact ⟨D, hD, hd⟩

/-- 例 B：S=∅、r_n=2^{-n}/d_{n-1} 时 Sum_S <° Sum_h。 -/
theorem exampleB : ∃ D : BlockData,
    GameReduce (sumIdeal (D.wgt ∅) (fun k => (D.wgt_pos ∅ k).le)
        (D.wgt_not_summable (by simp)))
      (sumIdeal harmW harmW_nonneg harmW_not_summable) ∧
    ¬ GameReduce (sumIdeal harmW harmW_nonneg harmW_not_summable)
      (sumIdeal (D.wgt ∅) (fun k => (D.wgt_pos ∅ k).le)
        (D.wgt_not_summable (by simp))) := by
  obtain ⟨D, hr_eq, hd_eq⟩ := exists_blockData_exact
  have hS : (∅ : Set ℕ)ᶜ.Infinite := by simp
  have hbw : ∀ n, D.bw ∅ n = D.r n := by
    intro n
    unfold BlockData.bw
    rw [if_neg (by simp)]
  have hcrit2 : ∃ C, ∀ n, D.a ∅ n ≤ C * (D.M ∅ n + D.bw ∅ n) := by
    refine ⟨max 8 (D.a ∅ 1), fun n => ?_⟩
    have hC8 : (8:ℝ) ≤ max 8 (D.a ∅ 1) := le_max_left _ _
    have hMnn : 0 ≤ D.M ∅ n :=
      Finset.sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (D.bw_pos ∅ j).le
    have hsum_pos : 0 < D.M ∅ n + D.bw ∅ n := by linarith [D.bw_pos ∅ n]
    by_cases hn : n ≤ 1
    · interval_cases n
      · simp [BlockData.M, BlockData.a, hbw, D.hr0]
        linarith [hC8]
      · have hM1 : D.M ∅ 1 = 1 := by
          unfold BlockData.M
          simp [hbw, D.hr0, D.hd0]
        rw [hM1]
        have h1 : D.a ∅ 1 ≤ max 8 (D.a ∅ 1) * (1 + D.bw ∅ 1) := by
          calc D.a ∅ 1 ≤ max 8 (D.a ∅ 1) := le_max_right _ _
            _ ≤ max 8 (D.a ∅ 1) * (1 + D.bw ∅ 1) := by
                apply le_mul_of_one_le_right (le_trans (by norm_num) hC8)
                linarith [D.bw_pos ∅ 1]
        exact h1
    · have hn2 : 2 ≤ n := by omega
      -- M n ≥ B (n-1)
      have hMB : (D.B (n - 1) : ℝ) ≤ D.M ∅ n := by
        have hterm : D.d (n - 1) * D.bw ∅ (n - 1) ≤ D.M ∅ n := by
          unfold BlockData.M
          exact Finset.single_le_sum (fun j _ =>
            mul_nonneg (Nat.cast_nonneg _) (D.bw_pos ∅ j).le)
            (Finset.mem_range.mpr (by omega))
        have hheavy : (D.B (n - 1) : ℝ) ≤ D.d (n - 1) * D.bw ∅ (n - 1) := by
          rw [hbw]
          have h := D.hB (n - 1) (by omega)
          unfold BlockData.B at h ⊢
          push_cast at h ⊢
          linarith [h]
        exact le_trans hheavy hterm
      have hB1 : (1:ℝ) ≤ D.B (n - 1) := by
        have h1 : n - 1 ≤ D.B (n - 1) := D.B_ge _
        have h2 : 1 ≤ D.B (n - 1) := le_trans (by omega) h1
        exact_mod_cast h2
      have hnB : (n : ℝ) ≤ D.B (n - 1) + 1 := by
        have h1 : n - 1 ≤ D.B (n - 1) := D.B_ge _
        have h2 : (n - 1 : ℝ) ≤ D.B (n - 1) := by exact_mod_cast h1
        have h3 : ((n - 1 : ℕ) : ℝ) = n - 1 := by
          rw [Nat.cast_sub (by omega)]; simp
        linarith
      -- a n = 1 + n log 2 + log (d (n-1))
      have ha_eq : D.a ∅ n = 1 + n * Real.log 2 + Real.log (D.d (n - 1)) := by
        unfold BlockData.a
        rw [hbw, hr_eq n (by omega)]
        have hdpos : (0:ℝ) < D.d (n - 1) := by exact_mod_cast D.hdpos _
        have h1 : (1:ℝ) / ((1 / 2) ^ n / D.d (n - 1)) = 2 ^ n * D.d (n - 1) := by
          field_simp
          rw [div_pow]
          field_simp
        rw [h1, Real.log_mul (by positivity) (ne_of_gt hdpos), Real.log_pow]
        ring
      -- d (n-1) ≤ 2^(n-1) * B(n-1)^2 + 1
      have hd_le : (D.d (n - 1) : ℝ) ≤ 2 ^ (n - 1) * (D.B (n - 1)) ^ 2 + 1 := by
        have h1 : (D.d (n - 1) : ℝ) ≤ D.B (n - 1) / D.r (n - 1) + 1 := by
          rw [hd_eq (n - 1) (by omega)]
          exact le_of_lt (Nat.ceil_lt_add_one (by positivity))
        have hd2 : (D.d (n - 2) : ℝ) ≤ D.B (n - 1) := by
          unfold BlockData.B
          rw [Nat.cast_sum]
          exact Finset.single_le_sum (fun j _ => Nat.cast_nonneg _)
            (Finset.mem_range.mpr (by omega))
        have h2 : D.B (n - 1) / D.r (n - 1)
            = D.B (n - 1) * (2 ^ (n - 1) * D.d (n - 2)) := by
          rw [hr_eq (n - 1) (by omega)]
          have hidx : n - 1 - 1 = n - 2 := by omega
          rw [hidx]
          field_simp
          rw [div_pow]
          field_simp
          ring
        rw [h2] at h1
        have h3 : D.B (n - 1) * (2 ^ (n - 1) * D.d (n - 2))
            ≤ 2 ^ (n - 1) * (D.B (n - 1)) ^ 2 := by
          have hBnn : (0:ℝ) ≤ D.B (n - 1) := by positivity
          nlinarith [hd2, hBnn, pow_pos (show (0:ℝ) < 2 by norm_num) (n - 1),
            mul_le_mul_of_nonneg_left hd2 (mul_nonneg hBnn
              (pow_pos (show (0:ℝ) < 2 by norm_num) (n - 1)).le)]
        linarith [h1, h3]
      have hlogd : Real.log (D.d (n - 1)) ≤ n * Real.log 2 + 2 * D.B (n - 1) := by
        have hBpos : (0:ℝ) < D.B (n - 1) := by linarith
        have hpow : (1:ℝ) ≤ 2 ^ (n - 1) * (D.B (n - 1)) ^ 2 := by
          calc (1:ℝ) ≤ (D.B (n - 1)) ^ 2 := by nlinarith [hB1]
            _ ≤ 2 ^ (n - 1) * (D.B (n - 1)) ^ 2 := by
                apply le_mul_of_one_le_left (by positivity)
                exact one_le_pow₀ (by norm_num)
        calc Real.log (D.d (n - 1))
            ≤ Real.log (2 ^ (n - 1) * (D.B (n - 1)) ^ 2 + 1) :=
              Real.log_le_log (by exact_mod_cast D.hdpos _) hd_le
          _ ≤ Real.log (2 * (2 ^ (n - 1) * (D.B (n - 1)) ^ 2)) :=
              Real.log_le_log (by positivity) (by linarith [hpow])
          _ = n * Real.log 2 + 2 * Real.log (D.B (n - 1)) := by
              rw [Real.log_mul (by norm_num) (by positivity),
                Real.log_mul (by positivity) (by positivity),
                Real.log_pow, Real.log_pow]
              push_cast
              have : ((n - 1 : ℕ) : ℝ) = n - 1 := by
                rw [Nat.cast_sub (by omega)]; simp
              rw [this]
              ring
          _ ≤ n * Real.log 2 + 2 * D.B (n - 1) := by
              have h := Real.log_le_sub_one_of_pos hBpos
              linarith
      have hlog2 : Real.log 2 ≤ 1 := by
        have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
        linarith
      have ha_le : D.a ∅ n ≤ 8 * (D.M ∅ n + D.bw ∅ n) := by
        rw [ha_eq]
        have hn0 : (0:ℝ) ≤ n := by positivity
        nlinarith [hlogd, hMB, hB1, hnB, hlog2, D.bw_pos ∅ n,
          mul_le_mul_of_nonneg_left hlog2 hn0]
      exact le_trans ha_le (mul_le_mul_of_nonneg_right hC8 hsum_pos.le)
  refine ⟨D, ?_, ?_⟩
  · exact (D.construction_criterion₂ hS).mpr hcrit2
  · intro hred
    exact D.construction_not_equiv hS ⟨(D.construction_criterion₁ hS).mp hred, hcrit2⟩

/-- 例 C：偶数步 r_n 极小、奇数步精确，S=∅ 时两方向都不成立（不可比）。 -/
theorem exampleC : ∃ D : BlockData,
    ¬ GameReduce (sumIdeal harmW harmW_nonneg harmW_not_summable)
      (sumIdeal (D.wgt ∅) (fun k => (D.wgt_pos ∅ k).le)
        (D.wgt_not_summable (by simp))) ∧
    ¬ GameReduce (sumIdeal (D.wgt ∅) (fun k => (D.wgt_pos ∅ k).le)
        (D.wgt_not_summable (by simp)))
      (sumIdeal harmW harmW_nonneg harmW_not_summable) := by
  obtain ⟨D, hD, hd_eq⟩ := exists_blockData
    (fun n B dprev r => if Even n then n * B ≤ Real.log (1 / r)
      else r = (1 / 2 : ℝ) ^ n / dprev) (by
    intro n B dprev rprev hn hB hd hr hle
    by_cases hev : Even n
    · refine ⟨min (rprev / 2) (min ((1 / 2 : ℝ) ^ n / dprev) (Real.exp (-(n * B)))),
        by positivity, min_le_left _ _, ?_, ?_⟩
      · refine (mul_le_mul_of_nonneg_left
          ((min_le_right _ _).trans (min_le_left _ _)) (Nat.cast_nonneg _)).trans ?_
        rw [mul_div_cancel₀]
        exact ne_of_gt (by exact_mod_cast hd)
      · rw [if_pos hev]
        have h1 : min (rprev / 2) (min ((1 / 2 : ℝ) ^ n / dprev) (Real.exp (-(n * B))))
            ≤ Real.exp (-(n * B)) := (min_le_right _ _).trans (min_le_right _ _)
        have h2 : Real.log (1 / Real.exp (-(n * B) : ℝ))
            ≤ Real.log (1 / min (rprev / 2)
              (min ((1 / 2 : ℝ) ^ n / dprev) (Real.exp (-(n * B))))) :=
          Real.log_le_log (by positivity)
            (one_div_le_one_div_of_le (by positivity) h1)
        rw [one_div, Real.log_inv, Real.log_exp] at h2
        push_cast
        linarith [h2]
    · refine ⟨(1 / 2 : ℝ) ^ n / dprev, by positivity, ?_, by
        rw [mul_div_cancel₀]; exact ne_of_gt (by exact_mod_cast hd), by
        rw [if_neg hev]⟩
      rw [div_le_iff₀ (by exact_mod_cast hd : (0:ℝ) < dprev)]
      have h1 : (1:ℝ) ≤ rprev * dprev := by
        rw [div_le_iff₀ hr] at hle
        linarith [hle]
      have h2 : (1 / 2 : ℝ) ^ n ≤ 1 / 2 := by
        calc (1 / 2 : ℝ) ^ n ≤ (1 / 2) ^ 1 :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
          _ = 1 / 2 := pow_one _
      have h3 : rprev / 2 * dprev = (rprev * dprev) / 2 := by ring
      rw [h3]
      linarith [h1, h2])
  have hS : (∅ : Set ℕ)ᶜ.Infinite := by simp
  have hbw : ∀ n, D.bw ∅ n = D.r n := by
    intro n
    unfold BlockData.bw
    rw [if_neg (by simp)]
  have hM_le_B : ∀ n, D.M ∅ n ≤ D.B n := by
    intro n
    unfold BlockData.M BlockData.B
    rw [Nat.cast_sum]
    apply Finset.sum_le_sum
    intro j _
    calc (D.d j : ℝ) * D.bw ∅ j ≤ D.d j * 1 :=
          mul_le_mul_of_nonneg_left (D.bw_le_one ∅ j) (Nat.cast_nonneg _)
      _ = D.d j := mul_one _
  have hBpos : ∀ n, 1 ≤ n → (1:ℝ) ≤ D.B n := by
    intro n hn
    have h1 : n ≤ D.B n := D.B_ge n
    have h2 : 1 ≤ D.B n := le_trans hn h1
    exact_mod_cast h2
  refine ⟨D, ?_, ?_⟩
  · -- ¬ Sum_h ≤° Sum_S：奇数步 M+d·r ≥ B 而 a = O(log B)
    intro hred
    obtain ⟨C, hC⟩ := (D.construction_criterion₁ hS).mp hred
    have hCpos : 0 < C := by
      by_contra h0
      have h1 := hC 1
      have h2 : D.M ∅ 1 + D.d 1 * D.bw ∅ 1 > 0 := by
        have hM : 0 ≤ D.M ∅ 1 :=
          Finset.sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (D.bw_pos ∅ j).le
        have : 0 < D.d 1 * D.bw ∅ 1 :=
          mul_pos (by exact_mod_cast D.hdpos 1) (D.bw_pos ∅ 1)
        linarith
      have h3 : C * D.a ∅ 1 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt h0)
          (le_trans zero_le_one (D.a_ge_one ∅ 1))
      linarith
    -- log x ≤ x/(6C) 于 x 大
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
    obtain ⟨N, hN⟩ := exists_nat_gt (max X (6 * C + 1))
    -- 取奇数 n ≥ max N 2
    obtain ⟨n, hn_odd, hn_ge⟩ : ∃ n, ¬ Even n ∧ max N 2 ≤ n :=
      ⟨2 * max N 2 + 1, by simp [Nat.even_add_one], by omega⟩
    have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn_ge
    have hnN : N ≤ n := le_trans (le_max_left _ _) hn_ge
    have hBn_big : max X (6 * C + 1) < D.B n := by
      have h1 : n ≤ D.B n := D.B_ge n
      have h2 : (N : ℝ) ≤ D.B n := by exact_mod_cast le_trans hnN h1
      linarith [hN, h2]
    have hBnX : X ≤ D.B n := le_trans (le_max_left _ _) hBn_big.le
    have hBnC : 6 * C < D.B n := by
      have := le_trans (le_max_right X (6 * C + 1)) hBn_big.le
      linarith
    -- B n ≥ 2^(n-1)，故 n ≤ 2 log (B n) + 1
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
      nlinarith [h2, hlog2, Real.log_nonneg (hBpos n (by omega))]
    -- a n = 1 + n log 2 + log (d (n-1)) ≤ 2 + 3 log (B n)
    have ha_eq : D.a ∅ n = 1 + n * Real.log 2 + Real.log (D.d (n - 1)) := by
      unfold BlockData.a
      rw [hbw]
      have hr_eq : D.r n = (1 / 2 : ℝ) ^ n / D.d (n - 1) := by
        have h := hD n (by omega)
        rwa [if_neg hn_odd] at h
      rw [hr_eq]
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
    have ha_le : D.a ∅ n ≤ 2 + 3 * Real.log (D.B n) := by
      rw [ha_eq]
      have hlogd : Real.log (D.d (n - 1)) ≤ Real.log (D.B n) :=
        Real.log_le_log (by exact_mod_cast D.hdpos _) hd_le_B
      have hlog2 : Real.log 2 ≤ 1 := by
        have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
        linarith
      have hn0 : (0:ℝ) ≤ n := by positivity
      nlinarith [hn_log, hlogd, hlog2, mul_le_mul_of_nonneg_left hlog2 hn0,
        Real.log_nonneg (hBpos n (by omega))]
    have hBn_le : (D.B n : ℝ) ≤ D.M ∅ n + D.d n * D.bw ∅ n := by
      have hM : 0 ≤ D.M ∅ n :=
        Finset.sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (D.bw_pos ∅ j).le
      have hheavy : (D.B n : ℝ) ≤ D.d n * D.bw ∅ n := by
        rw [hbw]
        have h := D.hB n (by omega)
        unfold BlockData.B at h ⊢
        push_cast at h ⊢
        linarith [h]
      linarith
    have hchain : (D.B n : ℝ) ≤ C * (2 + 3 * Real.log (D.B n)) :=
      le_trans hBn_le (le_trans (hC n)
        (mul_le_mul_of_nonneg_left ha_le hCpos.le))
    have hlogB := hX (D.B n) hBnX
    have hfinal : (D.B n : ℝ) ≤ 2 * C + D.B n / 2 := by
      have h1 : C * (3 * Real.log (D.B n)) ≤ D.B n / 2 := by
        have h2 := mul_le_mul_of_nonneg_left hlogB (by positivity : (0:ℝ) ≤ 3 * C)
        have h3 : 3 * C * (D.B n / (6 * C)) = D.B n / 2 := by
          field_simp
          ring
        linarith [h2, h3.le]
      linarith [hchain, h1]
    linarith [hfinal, hBnC, hCpos]
  · -- ¬ Sum_S ≤° Sum_h：偶数步 a ≥ n·B 而 M+bw ≤ 2B
    intro hred
    obtain ⟨C, hC⟩ := (D.construction_criterion₂ hS).mp hred
    obtain ⟨N, hN⟩ := exists_nat_gt (max (2 * C) 2)
    obtain ⟨n, hn_even, hn_ge⟩ : ∃ n, Even n ∧ N ≤ n :=
      ⟨2 * N, even_two_mul N, by omega⟩
    have hn2 : 2 ≤ n := by
      have h1 : (2:ℝ) < N := lt_of_le_of_lt (le_max_right _ _) hN
      have h2 : 2 < N := by exact_mod_cast h1
      omega
    have hnC : 2 * C < n := by
      have h1 : max (2 * C) 2 < N := hN
      have h2 : (N : ℝ) ≤ n := by exact_mod_cast hn_ge
      have h3 : 2 * C ≤ max (2 * C) 2 := le_max_left _ _
      linarith
    have ha_ge : n * D.B n ≤ D.a ∅ n := by
      have h := hD n (by omega)
      rw [if_pos hn_even] at h
      unfold BlockData.a
      rw [hbw]
      have h1 : (0:ℝ) ≤ 1 := zero_le_one
      push_cast at h
      linarith [h]
    have hupper : D.M ∅ n + D.bw ∅ n ≤ 2 * D.B n := by
      have h1 := hM_le_B n
      have h2 : D.bw ∅ n ≤ D.B n := le_trans (D.bw_le_one ∅ n) (hBpos n (by omega))
      linarith
    have hBn : (0:ℝ) < D.B n := by
      have := hBpos n (by omega)
      linarith
    by_cases hC0 : 0 ≤ C
    · have hchain : (n : ℝ) * D.B n ≤ C * (2 * D.B n) :=
        le_trans ha_ge (le_trans (hC n) (mul_le_mul_of_nonneg_left hupper hC0))
      have h2 : (n : ℝ) ≤ 2 * C := by
        have h3 : (n : ℝ) * D.B n ≤ (2 * C) * D.B n := by
          have := hchain
          ring_nf at this ⊢
          linarith [this]
        exact le_of_mul_le_mul_right h3 hBn
      linarith [hnC, h2]
    · have h1 : D.a ∅ n ≤ 0 := by
        refine le_trans (hC n) ?_
        apply mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hC0)
        have hM : 0 ≤ D.M ∅ n :=
          Finset.sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (D.bw_pos ∅ j).le
        linarith [D.bw_pos ∅ n]
      have h2 := D.a_ge_one ∅ n
      linarith

end KiharaNg
