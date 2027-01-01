import KiharaNgTheoremB

/-! 原文 §6：Construction 2.1 块权重的完整比较规则。
块数据 (d_n, r_n) 满足 d_0=r_0=1、B_n=Σ_{j<n}d_j≤r_n d_n (n≥1)、
d_n r_{n+1}≤2^{-n-1}；S 余集无限，块权重 w_n = r_n (n∉S) 或 r_{n+1} (n∈S)。
判据 (2) 由定理 B 代入块端点得到；两方向不能同时成立。 -/
namespace KiharaNg
open Set Filter
open scoped ENNReal BigOperators

/-- Construction 2.1 的块数据。 -/
structure BlockData where
  d : ℕ → ℕ
  r : ℕ → ℝ
  hd0 : d 0 = 1
  hr0 : r 0 = 1
  hdpos : ∀ n, 0 < d n
  hrpos : ∀ n, 0 < r n
  hranti : Antitone r
  hB : ∀ n, 1 ≤ n → (∑ j ∈ Finset.range n, d j : ℕ) ≤ r n * d n
  htail : ∀ n, d n * r (n + 1) ≤ (1 / 2 : ℝ) ^ (n + 1)

namespace BlockData

variable (D : BlockData)

/-- B_n = Σ_{j<n} d_j。 -/
def B (n : ℕ) : ℕ := ∑ j ∈ Finset.range n, D.d j

theorem B_zero : D.B 0 = 0 := rfl

theorem B_succ (n : ℕ) : D.B (n + 1) = D.B n + D.d n := by
  simp [B, Finset.sum_range_succ]

theorem B_ge (n : ℕ) : n ≤ D.B n := by
  induction n with
  | zero => simp [B]
  | succ n ih =>
    rw [B_succ]
    have := D.hdpos n
    omega

theorem B_mono : Monotone D.B := by
  apply monotone_nat_of_le_succ
  intro n
  rw [B_succ]
  omega

theorem B_strictMono : StrictMono D.B := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [B_succ]
  have := D.hdpos n
  omega

theorem r_le_one (n : ℕ) : D.r n ≤ 1 := by
  have h := D.hranti (Nat.zero_le n)
  rwa [D.hr0] at h

theorem r_tendsto_zero : Tendsto D.r atTop (𝓝 0) := by
  apply squeeze_zero (fun n => (D.hrpos n).le) (g := fun n => (1 / 2 : ℝ) ^ n)
  · intro n
    cases n with
    | zero => simp [D.hr0]
    | succ n =>
      have h := D.htail n
      have hd : (1 : ℝ) ≤ D.d n := by exact_mod_cast D.hdpos n
      nlinarith [h, hd, D.hrpos (n + 1)]
  · exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

/-- 块权重 w_n。 -/
def bw (S : Set ℕ) (n : ℕ) : ℝ := if n ∈ S then D.r (n + 1) else D.r n

theorem bw_pos (S : Set ℕ) (n : ℕ) : 0 < D.bw S n := by
  unfold bw
  split <;> exact D.hrpos _

theorem bw_le_r (S : Set ℕ) (n : ℕ) : D.bw S n ≤ D.r n := by
  unfold bw
  split
  · exact D.hranti (Nat.le_succ n)
  · exact le_rfl

theorem bw_le_one (S : Set ℕ) (n : ℕ) : D.bw S n ≤ 1 :=
  le_trans (D.bw_le_r S n) (D.r_le_one n)

theorem bw_anti (S : Set ℕ) : Antitone (D.bw S) := by
  apply antitone_nat_of_succ_le
  intro n
  unfold bw
  by_cases hn : n ∈ S <;> by_cases hn1 : n + 1 ∈ S <;> simp [hn, hn1]
  · exact D.hranti (by omega)
  · exact D.hranti (by omega)
  · exact le_rfl
  · exact D.hranti (Nat.le_succ n)

/-- M_n = Σ_{j<n} d_j w_j。 -/
def M (S : Set ℕ) (n : ℕ) : ℝ := ∑ j ∈ Finset.range n, D.d j * D.bw S j

/-- a_n = 1 + log(1/w_n)。 -/
def a (S : Set ℕ) (n : ℕ) : ℝ := 1 + Real.log (1 / D.bw S n)

theorem a_ge_one (S : Set ℕ) (n : ℕ) : 1 ≤ D.a S n := by
  unfold a
  have h : 0 ≤ Real.log (1 / D.bw S n) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ (D.bw_pos S n)]
    simpa using D.bw_le_one S n
  linarith

/-- k 所在块的编号：满足 B_n ≤ k 的最大 n。 -/
noncomputable def blockOf (k : ℕ) : ℕ :=
  Nat.findGreatest (fun n => D.B n ≤ k) k

theorem blockOf_spec (k : ℕ) : D.B (D.blockOf k) ≤ k ∧ k < D.B (D.blockOf k + 1) := by
  constructor
  · unfold blockOf
    apply Nat.findGreatest_spec (m := 0) (Nat.zero_le k)
    simp [B]
  · by_contra h
    push_neg at h
    have hle : D.blockOf k + 1 ≤ k := by
      have h1 : D.blockOf k + 1 ≤ D.B (D.blockOf k + 1) := D.B_ge _
      omega
    have h2 := Nat.le_findGreatest hle h
    omega

theorem blockOf_eq {k n : ℕ} (h1 : D.B n ≤ k) (h2 : k < D.B (n + 1)) :
    D.blockOf k = n := by
  obtain ⟨h3, h4⟩ := D.blockOf_spec k
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have : D.B (D.blockOf k + 1) ≤ D.B n := D.B_mono h
    omega
  · have : D.B (n + 1) ≤ D.B (D.blockOf k) := D.B_mono h
    omega

theorem blockOf_mono : Monotone D.blockOf := by
  intro k k' hk
  obtain ⟨h1, h2⟩ := D.blockOf_spec k
  obtain ⟨h3, h4⟩ := D.blockOf_spec k'
  by_contra h
  push_neg at h
  have : D.B (D.blockOf k) ≥ D.B (D.blockOf k' + 1) := D.B_mono h
  omega

theorem blockOf_tendsto : Tendsto D.blockOf atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro n
  refine ⟨D.B n, fun k hk => ?_⟩
  obtain ⟨h1, h2⟩ := D.blockOf_spec k
  by_contra h
  push_neg at h
  have : D.B (D.blockOf k + 1) ≤ D.B n := D.B_mono h
  omega

/-- 块权重函数 w(k) = w_{blockOf k}。 -/
def wgt (S : Set ℕ) (k : ℕ) : ℝ := D.bw S (D.blockOf k)

theorem wgt_pos (S : Set ℕ) (k : ℕ) : 0 < D.wgt S k := D.bw_pos S _

theorem wgt_le_one (S : Set ℕ) (k : ℕ) : D.wgt S k ≤ 1 := D.bw_le_one S _

theorem wgt_anti (S : Set ℕ) : Antitone (D.wgt S) :=
  fun _ _ hk => D.bw_anti S (D.blockOf_mono hk)

theorem wgt_tendsto_zero (S : Set ℕ) : Tendsto (D.wgt S) atTop (𝓝 0) := by
  apply squeeze_zero (fun k => (D.wgt_pos S k).le) (g := fun k => D.r (D.blockOf k))
  · intro k
    exact D.bw_le_r S _
  · exact D.r_tendsto_zero.comp D.blockOf_tendsto

/-- 块内前缀：prefSum wgt (B n) = M_n。 -/
theorem prefSum_wgt_B (S : Set ℕ) (n : ℕ) : prefSum (D.wgt S) (D.B n) = D.M S n := by
  induction n with
  | zero => simp [prefSum, M, B]
  | succ n ih =>
    have hsplit : prefSum (D.wgt S) (D.B (n + 1))
        = prefSum (D.wgt S) (D.B n) + ∑ k ∈ Finset.Ico (D.B n) (D.B (n + 1)), D.wgt S k := by
      unfold prefSum
      rw [← Finset.sum_range_add_sum_Ico _ (D.B_mono (Nat.le_succ n))]
    rw [hsplit, ih]
    have hconst : ∀ k ∈ Finset.Ico (D.B n) (D.B (n + 1)), D.wgt S k = D.bw S n := by
      intro k hk
      simp only [Finset.mem_Ico] at hk
      unfold wgt
      rw [D.blockOf_eq hk.1 hk.2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Nat.card_Ico]
    have hcard : D.B (n + 1) - D.B n = D.d n := by rw [B_succ]; omega
    rw [hcard, nsmul_eq_mul]
    unfold M
    rw [Finset.sum_range_succ]

/-- 权重不可和：重块质量 d_n r_n ≥ B_n ≥ 1，余集无限。 -/
theorem wgt_not_summable {S : Set ℕ} (hS : Sᶜ.Infinite) : ¬ Summable (D.wgt S) := by
  intro hsum
  have hbound : ∀ N, (∑ n ∈ Finset.range N, if n ∈ S then 0 else 1 : ℝ)
      ≤ prefSum (D.wgt S) (D.B N) := by
    intro N
    rw [prefSum_wgt_B]
    unfold M
    apply Finset.sum_le_sum
    intro n _
    by_cases hn : n ∈ S
    · simp [hn, mul_nonneg (Nat.cast_nonneg _) (D.bw_pos S n).le]
    · simp only [hn, if_false]
      unfold bw
      rw [if_neg hn]
      by_cases hn0 : n = 0
      · simp [hn0, D.hd0, D.hr0]
      · have h := D.hB n (Nat.pos_of_ne_zero hn0)
        have hBn : (1 : ℝ) ≤ D.B n := by
          have : 1 ≤ D.B n := le_trans (Nat.pos_of_ne_zero hn0) (D.B_ge n)
          exact_mod_cast this
        unfold B at h
        push_cast at h
        nlinarith [h, hBn]
  have hlim : Tendsto (prefSum (D.wgt S)) atTop (𝓝 (∑' k, D.wgt S k)) :=
    hsum.hasSum.tendsto_sum_nat
  have hBdd : ∃ C, ∀ N, (∑ n ∈ Finset.range N, if n ∈ S then 0 else 1 : ℝ) ≤ C := by
    refine ⟨∑' k, D.wgt S k, fun N => ?_⟩
    refine le_trans (hbound N) ?_
    unfold prefSum
    exact hsum.sum_le_tsum _ (fun i _ => (D.wgt_pos S i).le)
  obtain ⟨C, hC⟩ := hBdd
  obtain ⟨N, hN⟩ := exists_nat_gt C
  obtain ⟨T, hTsub, hTcard⟩ := hS.exists_subset_card_eq N
  obtain ⟨T', hT'⟩ := T.Finite.exists_finset_coe
  set R : ℕ := (T'.sup id) + 1 with hR
  have hcount : (N : ℝ) ≤ ∑ n ∈ Finset.range R, if n ∈ S then 0 else 1 := by
    have h1 : ∑ n ∈ T', (1 : ℝ) ≤ ∑ n ∈ Finset.range R, if n ∈ S then 0 else 1 := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => by split <;> norm_num)
      intro x hx
      rw [Finset.mem_range]
      have hxT : x ∈ T := by rw [← hT']; exact hx
      have hle : x ≤ T'.sup id := Finset.le_sup hx
      omega
    have h2 : ∑ n ∈ T', (1 : ℝ) = N := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      have : T'.card = N := by
        rw [← hTcard, ← hT']
        simp
      exact_mod_cast this
    linarith [h1, h2.le]
  have h3 := hC R
  linarith [hcount, h3, hN]


namespace BlockData
variable (D : BlockData)

theorem blockOf_B (n : ℕ) : D.blockOf (D.B n) = n := by
  apply D.blockOf_eq le_rfl
  rw [B_succ]
  have := D.hdpos n
  omega

theorem Wsum_wgt_bounds (S : Set ℕ) (k : ℕ) :
    D.M S (D.blockOf k) + D.bw S (D.blockOf k) ≤ Wsum (D.wgt S) k ∧
    Wsum (D.wgt S) k ≤ D.M S (D.blockOf k) + D.d (D.blockOf k) * D.bw S (D.blockOf k) := by
  obtain ⟨h1, h2⟩ := D.blockOf_spec k
  set n := D.blockOf k with hn
  have hmono := prefSum_mono (fun i => (D.wgt_pos S i).le)
  constructor
  · have h3 : prefSum (D.wgt S) (D.B n + 1) ≤ prefSum (D.wgt S) (k + 1) :=
      hmono (by omega)
    rw [prefSum_succ, D.prefSum_wgt_B] at h3
    have h4 : D.wgt S (D.B n) = D.bw S n := by
      unfold wgt
      rw [D.blockOf_B]
    rw [h4] at h3
    exact h3
  · have h3 : prefSum (D.wgt S) (k + 1) ≤ prefSum (D.wgt S) (D.B (n + 1)) :=
      hmono (by omega)
    rw [D.prefSum_wgt_B] at h3
    unfold M at h3
    rw [Finset.sum_range_succ] at h3
    exact h3

theorem Lw_wgt (S : Set ℕ) (k : ℕ) : Lw (D.wgt S) k = D.a S (D.blockOf k) := rfl

/-- 判据 (2) 第一方向。 -/
theorem construction_criterion₁ {S : Set ℕ} (hS : Sᶜ.Infinite) :
    GameReduce (sumIdeal harmW harmW_nonneg harmW_not_summable)
        (sumIdeal (D.wgt S) (fun k => (D.wgt_pos S k).le) (D.wgt_not_summable hS))
      ↔ ∃ C, ∀ n, D.M S n + D.d n * D.bw S n ≤ C * D.a S n := by
  rw [theoremB_harm_le (D.wgt_pos S) (D.wgt_anti S) (D.wgt_le_one S)
    (D.wgt_tendsto_zero S) (D.wgt_not_summable hS)]
  constructor
  · intro hO
    obtain ⟨K, -, hK⟩ := forall_le_of_isBigO one_pos
      (fun k => Wsum_nonneg (D.wgt_pos S) k)
      (fun k => Lw_ge_one (D.wgt_pos S) (D.wgt_le_one S) k) hO
    refine ⟨K, fun n => ?_⟩
    have hk : D.blockOf (D.B (n + 1) - 1) = n := by
      apply D.blockOf_eq
      · rw [B_succ]
        have := D.hdpos n
        omega
      · have h1 : 1 ≤ D.B (n + 1) := le_trans (Nat.succ_pos n) (D.B_ge (n + 1))
        omega
    have h := hK (D.B (n + 1) - 1)
    rw [D.Lw_wgt, hk] at h
    have hW : Wsum (D.wgt S) (D.B (n + 1) - 1) = D.M S n + D.d n * D.bw S n := by
      unfold Wsum
      have h1 : D.B (n + 1) - 1 + 1 = D.B (n + 1) := by
        have : 1 ≤ D.B (n + 1) := le_trans (Nat.succ_pos n) (D.B_ge (n + 1))
        omega
      rw [h1, D.prefSum_wgt_B]
      unfold M
      rw [Finset.sum_range_succ]
    rwa [hW] at h
  · rintro ⟨C, hC⟩
    refine isBigO_of_forall_le (fun k => Wsum_nonneg (D.wgt_pos S) k)
      (fun k => le_trans zero_le_one (Lw_ge_one (D.wgt_pos S) (D.wgt_le_one S) k))
      ⟨C, fun k => ?_⟩
    rw [D.Lw_wgt]
    exact le_trans (D.Wsum_wgt_bounds S k).2 (hC _)

/-- 判据 (2) 第二方向。 -/
theorem construction_criterion₂ {S : Set ℕ} (hS : Sᶜ.Infinite) :
    GameReduce (sumIdeal (D.wgt S) (fun k => (D.wgt_pos S k).le)
        (D.wgt_not_summable hS))
        (sumIdeal harmW harmW_nonneg harmW_not_summable)
      ↔ ∃ C, ∀ n, D.a S n ≤ C * (D.M S n + D.bw S n) := by
  rw [theoremB_w_le (D.wgt_pos S) (D.wgt_anti S) (D.wgt_le_one S)
    (D.wgt_tendsto_zero S) (D.wgt_not_summable hS)]
  constructor
  · intro hO
    obtain ⟨K, -, hK⟩ := forall_le_of_isBigO (D.wgt_pos S 0)
      (fun k => le_trans zero_le_one (Lw_ge_one (D.wgt_pos S) (D.wgt_le_one S) k))
      (fun k => Wsum_ge (D.wgt_pos S) k) hO
    refine ⟨K, fun n => ?_⟩
    have h := hK (D.B n)
    rw [D.Lw_wgt, D.blockOf_B] at h
    have hW : Wsum (D.wgt S) (D.B n) = D.M S n + D.bw S n := by
      unfold Wsum
      rw [prefSum_succ, D.prefSum_wgt_B]
      congr 1
      unfold wgt
      rw [D.blockOf_B]
    rwa [hW] at h
  · rintro ⟨C, hC⟩
    refine isBigO_of_forall_le
      (fun k => le_trans zero_le_one (Lw_ge_one (D.wgt_pos S) (D.wgt_le_one S) k))
      (fun k => Wsum_nonneg (D.wgt_pos S) k) ⟨C, fun k => ?_⟩
    rw [D.Lw_wgt]
    refine le_trans (hC _) ?_
    by_cases hC0 : 0 ≤ C
    · exact mul_le_mul_of_nonneg_left (D.Wsum_wgt_bounds S k).1 hC0
    · have h1 : D.a S (D.blockOf k) ≤ C * (D.M S (D.blockOf k) + D.bw S (D.blockOf k)) :=
        hC _
      have h2 : 0 < D.M S (D.blockOf k) + D.bw S (D.blockOf k) := by
        have hM : 0 ≤ D.M S (D.blockOf k) :=
          Finset.sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (D.bw_pos S j).le
        linarith [D.bw_pos S (D.blockOf k)]
      have h3 : C * (D.M S (D.blockOf k) + D.bw S (D.blockOf k)) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hC0) h2.le
      have h4 := D.a_ge_one S (D.blockOf k)
      linarith [h1, h3, h4]

/-- M_n = o(B_n)：块权重趋于零的 Cesàro 估计。 -/
theorem M_le (S : Set ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ J, ∀ n ≥ J, D.M S n ≤ D.M S J + ε * D.B n := by
  obtain ⟨J, hJ⟩ := eventually_atTop.mp
    (D.r_tendsto_zero.eventually (gt_mem_nhds hε))
  refine ⟨J, fun n hn => ?_⟩
  have hsplit : D.M S n = D.M S J + ∑ j ∈ Finset.Ico J n, D.d j * D.bw S j := by
    unfold M
    rw [← Finset.sum_range_add_sum_Ico _ hn]
  rw [hsplit]
  apply add_le_add_left
  calc ∑ j ∈ Finset.Ico J n, D.d j * D.bw S j
      ≤ ∑ j ∈ Finset.Ico J n, D.d j * ε := by
        apply Finset.sum_le_sum
        intro j hj
        have hjJ : J ≤ j := (Finset.mem_Ico.mp hj).1
        have h1 : D.bw S j ≤ ε := le_trans (D.bw_le_r S j) (hJ j hjJ).le
        exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
    _ = ε * ∑ j ∈ Finset.Ico J n, D.d j := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
    _ ≤ ε * D.B n := by
        apply mul_le_mul_of_nonneg_left _ hε.le
        unfold B
        push_cast
        exact_mod_cast Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.Ico_subset_range_right) (fun i _ _ => Nat.zero_le _)

/-- 不可能等价：两方向判据不能同时成立。 -/
theorem construction_not_equiv {S : Set ℕ} (hS : Sᶜ.Infinite) :
    ¬ ((∃ C, ∀ n, D.M S n + D.d n * D.bw S n ≤ C * D.a S n) ∧
       (∃ C, ∀ n, D.a S n ≤ C * (D.M S n + D.bw S n))) := by
  rintro ⟨⟨C1, hC1⟩, ⟨C2, hC2⟩⟩
  set C1' : ℝ := max C1 1 with hC1'
  set C2' : ℝ := max C2 1 with hC2'
  have hC1'1 : 1 ≤ C1' := le_max_right _ _
  have hC2'1 : 1 ≤ C2' := le_max_right _ _
  have hC1'' : ∀ n, D.M S n + D.d n * D.bw S n ≤ C1' * D.a S n := by
    intro n
    refine (hC1 n).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (le_trans zero_le_one (D.a_ge_one S n)))
  have hC2'' : ∀ n, D.a S n ≤ C2' * (D.M S n + D.bw S n) := by
    intro n
    refine (hC2 n).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ?_)
    have hM : 0 ≤ D.M S n :=
      Finset.sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (D.bw_pos S j).le
    linarith [D.bw_pos S n]
  obtain ⟨J, hJ⟩ := D.M_le S (ε := 1 / (2 * C1' * C2')) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * C1' * C2' * (D.M S J + 1))
  have hex : ∃ n ∈ Sᶜ, max J (max 1 N) ≤ n := by
    by_contra h
    push_neg at h
    apply hS
    refine Set.Finite.subset (Set.finite_Iio (max J (max 1 N))) (fun x hx => ?_)
    have := h x hx
    simp only [Set.mem_Iio]
    omega
  obtain ⟨n, hnS, hn⟩ := hex
  have hnJ : J ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : 1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hnN : N ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hheavy : (D.B n : ℝ) ≤ D.d n * D.bw S n := by
    have h := D.hB n hn1
    unfold bw
    rw [if_neg (by simpa using hnS)]
    unfold B at h ⊢
    push_cast at h ⊢
    linarith [h]
  have hBn : (N : ℝ) ≤ D.B n := by
    have h1 : n ≤ D.B n := D.B_ge n
    have h2 : N ≤ D.B n := le_trans hnN h1
    exact_mod_cast h2
  have hMbound := hJ n hnJ
  have hchain : (D.B n : ℝ) ≤ C1' * C2' * (D.M S J + 1) + D.B n / 2 := by
    calc (D.B n : ℝ) ≤ D.M S n + D.d n * D.bw S n := by
          have hM : 0 ≤ D.M S n :=
            Finset.sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (D.bw_pos S j).le
          linarith [hheavy, hM]
      _ ≤ C1' * D.a S n := hC1'' n
      _ ≤ C1' * (C2' * (D.M S n + D.bw S n)) :=
          mul_le_mul_of_nonneg_left (hC2'' n) (by linarith)
      _ ≤ C1' * C2' * (D.M S J + 1) + D.B n / 2 := by
          have hbw : D.bw S n ≤ 1 := D.bw_le_one S n
          have hε : C1' * C2' * (1 / (2 * C1' * C2') * D.B n) = D.B n / 2 := by
            field_simp
            ring
          nlinarith [hMbound, hbw, hC1'1, hC2'1, hε.le,
            mul_pos (show (0:ℝ) < C1' by linarith) (show (0:ℝ) < C2' by linarith)]
  have hBn2 : (D.B n : ℝ) ≤ 2 * C1' * C2' * (D.M S J + 1) := by linarith [hchain]
  linarith [hBn, hBn2, hN]

end BlockData
end KiharaNg
