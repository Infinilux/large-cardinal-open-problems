/-
整题覆盖（第二篇 §1）：固定置信集 O={(z₁,z₂): min(|z₁|,|z₂|)≤1}（及开版 <1），
无顽固 agent，n≥4 固定时终止时间随初值无界：四角 (±3^m,±3^m) 精确在
m+2 步终止，其余 agent 放在远处静止点不参与。信任谓词 P 抽象为满足
P 0、P (2/3)、r>1 时 ¬P r 的最弱条件，闭版与开版均为其实例。
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

namespace Sbo

/-- 四角符号。 -/
def sbo_sgn : ℕ → ℝ × ℝ
  | 0 => (1, 1)
  | 1 => (1, -1)
  | 2 => (-1, 1)
  | _ => (-1, -1)

/-- 半边长 a_t = 3^m / 3^t。 -/
noncomputable def sbo_scale (m t : ℕ) : ℝ := (3 : ℝ) ^ m / 3 ^ t

/-- 状态：前四个 agent 为四角（t>m+1 后为零），其余在静止点 (10·3^m, 10·3^m)。 -/
noncomputable def sbo_state (m t i : ℕ) : ℝ × ℝ :=
  if i < 4 then
    (if t ≤ m + 1 then
      ((sbo_sgn i).1 * sbo_scale m t, (sbo_sgn i).2 * sbo_scale m t) else 0)
  else (10 * (3 : ℝ) ^ m, 10 * (3 : ℝ) ^ m)

/-- 置信过滤算术平均更新（信任差的 min 坐标绝对值满足 P）。 -/
noncomputable def sbo_upd (P : ℝ → Prop) [DecidablePred P] (n : ℕ) (x : ℕ → ℝ × ℝ) (i : ℕ) :
    ℝ × ℝ :=
  let s := ∑ j ∈ Finset.range n,
    if P (min |(x j - x i).1| |(x j - x i).2|) then x j else 0
  let c := ∑ j ∈ Finset.range n,
    if P (min |(x j - x i).1| |(x j - x i).2|) then (1 : ℝ) else 0
  (s.1 / c, s.2 / c)

/-- 对角对。 -/
def sbo_diag (i j : ℕ) : Prop :=
  (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)

instance (i j : ℕ) : Decidable (sbo_diag i j) := by
  unfold sbo_diag; infer_instance

theorem sbo_scale_pos (m t : ℕ) : 0 < sbo_scale m t := by
  unfold sbo_scale; positivity

theorem sbo_scale_le (m t : ℕ) : sbo_scale m t ≤ (3 : ℝ) ^ m := by
  unfold sbo_scale
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 3 ^ t)]
  have h : (1 : ℝ) ≤ 3 ^ t := one_le_pow₀ (by norm_num)
  nlinarith [pow_pos (by norm_num : (0 : ℝ) < 3) m]

theorem sbo_scale_ge_one {m t : ℕ} (h : t ≤ m) : 1 ≤ sbo_scale m t := by
  unfold sbo_scale
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < 3 ^ t)]
  simp only [one_mul]
  exact pow_le_pow_right₀ (by norm_num) h

theorem sbo_scale_succ (m t : ℕ) : sbo_scale m (t + 1) = sbo_scale m t / 3 := by
  unfold sbo_scale; rw [pow_succ]; ring

theorem sbo_scale_last (m : ℕ) : sbo_scale m (m + 1) = 1 / 3 := by
  unfold sbo_scale; rw [pow_succ]; field_simp

/-- 角-角差的 min 坐标绝对值：对角时 2a，否则 0。 -/
theorem sbo_corner_min {m t i j : ℕ} (hi : i < 4) (hj : j < 4) (ht : t ≤ m + 1) :
    min |(sbo_state m t j - sbo_state m t i).1|
        |(sbo_state m t j - sbo_state m t i).2|
      = if sbo_diag i j then 2 * sbo_scale m t else 0 := by
  have ha := sbo_scale_pos m t
  have h2a : (0 : ℝ) ≤ 2 * sbo_scale m t := by linarith
  interval_cases i <;> interval_cases j <;>
    simp [sbo_state, sbo_sgn, sbo_diag, ht,
      min_eq_left h2a, min_eq_right h2a,
      abs_of_nonneg (show (0:ℝ) ≤ sbo_scale m t + sbo_scale m t by linarith),
      abs_of_nonpos (show -sbo_scale m t - sbo_scale m t ≤ 0 by linarith)] <;>
    first | exact ha.le | (rw [min_self]; ring) | ring

/-- 角-远点差的 min 坐标绝对值 > 1（双向）。 -/
theorem sbo_corner_far_min {m t i j : ℕ} (hi : i < 4) (hj : 4 ≤ j) :
    1 < min |(sbo_state m t j - sbo_state m t i).1|
            |(sbo_state m t j - sbo_state m t i).2| ∧
    1 < min |(sbo_state m t i - sbo_state m t j).1|
            |(sbo_state m t i - sbo_state m t j).2| := by
  have h3 : (1 : ℝ) ≤ 3 ^ m := one_le_pow₀ (by norm_num)
  have hfar : ∀ u : ℝ, |u| ≤ (3 : ℝ) ^ m →
      1 < |10 * (3 : ℝ) ^ m - u| ∧ 1 < |u - 10 * (3 : ℝ) ^ m| := by
    intro u hu
    have h1 : (9 : ℝ) * 3 ^ m ≤ 10 * 3 ^ m - u := by linarith [le_abs_self u]
    have h2 : u - 10 * (3 : ℝ) ^ m ≤ -9 * 3 ^ m := by linarith [neg_abs_le u]
    constructor
    · rw [abs_of_pos (by linarith : (0:ℝ) < 10 * 3 ^ m - u)]; linarith
    · rw [abs_of_neg (by linarith : u - 10 * (3:ℝ) ^ m < 0)]; linarith
  have hcoord : ∀ k : ℕ, k < 4 →
      |(sbo_state m t k).1| ≤ (3 : ℝ) ^ m ∧ |(sbo_state m t k).2| ≤ (3 : ℝ) ^ m := by
    intro k hk
    by_cases ht : t ≤ m + 1
    · interval_cases k <;> simp [sbo_state, sbo_sgn, ht, abs_of_pos (sbo_scale_pos m t),
        sbo_scale_le]
    · simp [sbo_state, hk, ht, h3]
  have hstj : sbo_state m t j = (10 * (3 : ℝ) ^ m, 10 * (3 : ℝ) ^ m) := by
    simp [sbo_state, Nat.not_lt.mpr hj]
  obtain ⟨h1, h2⟩ := hcoord i hi
  rw [hstj]
  simp only [Prod.fst_sub, Prod.snd_sub]
  exact ⟨lt_min (hfar _ h1).1 (hfar _ h2).1, lt_min (hfar _ h1).2 (hfar _ h2).2⟩

/-- 远点-远点差为零。 -/
theorem sbo_far_min {m t i j : ℕ} (hi : 4 ≤ i) (hj : 4 ≤ j) :
    min |(sbo_state m t j - sbo_state m t i).1|
        |(sbo_state m t j - sbo_state m t i).2| = 0 := by
  simp [sbo_state, Nat.not_lt.mpr hi, Nat.not_lt.mpr hj]

section Step

variable {P : ℝ → Prop} [DecidablePred P]
  (hP0 : P 0) (hP23 : P (2 / 3)) (hPbig : ∀ r : ℝ, 1 < r → ¬ P r)
include hP0 hP23 hPbig

/-- 角 agent 在 t≤m 时恰信任自身与两邻角。 -/
theorem sbo_trust_corner {m t i j : ℕ} (hi : i < 4) (hj : j < 4) (ht : t ≤ m) :
    P (min |(sbo_state m t j - sbo_state m t i).1|
           |(sbo_state m t j - sbo_state m t i).2|) ↔ ¬ sbo_diag i j := by
  rw [sbo_corner_min hi hj (by omega : t ≤ m + 1)]
  by_cases hd : sbo_diag i j
  · rw [if_pos hd]
    exact ⟨fun h => absurd h (hPbig _ (by
      have := sbo_scale_ge_one ht; linarith)), fun h => absurd hd h⟩
  · simp [hd, hP0]

/-- 角 agent 在 t=m+1 时信任全部四角。 -/
theorem sbo_trust_corner_last {m i j : ℕ} (hi : i < 4) (hj : j < 4) :
    P (min |(sbo_state m (m + 1) j - sbo_state m (m + 1) i).1|
           |(sbo_state m (m + 1) j - sbo_state m (m + 1) i).2|) := by
  rw [sbo_corner_min hi hj le_rfl, sbo_scale_last]
  by_cases hd : sbo_diag i j
  · rw [if_pos hd]
    have h : (2 : ℝ) * (1 / 3) = 2 / 3 := by norm_num
    rw [h]; exact hP23
  · simp [hd, hP0]

/-- 角 agent 在 t≥m+2（四角皆零）时信任全部四角。 -/
theorem sbo_trust_corner_zero {m t i j : ℕ} (hi : i < 4) (hj : j < 4)
    (ht : m + 2 ≤ t) :
    P (min |(sbo_state m t j - sbo_state m t i).1|
           |(sbo_state m t j - sbo_state m t i).2|) := by
  have : sbo_state m t i = 0 ∧ sbo_state m t j = 0 := by
    constructor <;> simp [sbo_state, hi, hj, show ¬ t ≤ m + 1 by omega]
  rw [this.1, this.2]; simpa using hP0

theorem sbo_not_trust_far {m t i j : ℕ} (hi : i < 4) (hj : 4 ≤ j) :
    ¬ P (min |(sbo_state m t j - sbo_state m t i).1|
             |(sbo_state m t j - sbo_state m t i).2|) ∧
    ¬ P (min |(sbo_state m t i - sbo_state m t j).1|
             |(sbo_state m t i - sbo_state m t j).2|) :=
  ⟨hPbig _ (sbo_corner_far_min hi hj).1, hPbig _ (sbo_corner_far_min hi hj).2⟩

theorem sbo_trust_far {m t i j : ℕ} (hi : 4 ≤ i) (hj : 4 ≤ j) :
    P (min |(sbo_state m t j - sbo_state m t i).1|
           |(sbo_state m t j - sbo_state m t i).2|) := by
  rw [sbo_far_min hi hj]; exact hP0

/-- 一步更新恰为下一状态（所有 t）。 -/
theorem sbo_step {n m t i : ℕ} (hn : 4 ≤ n) (hi : i < n) :
    sbo_upd P n (sbo_state m t) i = sbo_state m (t + 1) i := by
  classical
  have hsplit : ∀ f : ℕ → ℝ × ℝ,
      ∑ j ∈ Finset.range n, f j
        = (∑ j ∈ Finset.range 4, f j) + ∑ j ∈ Finset.Ico 4 n, f j :=
    fun f => (Finset.sum_range_add_sum_Ico f hn).symm
  have hsplitR : ∀ f : ℕ → ℝ,
      ∑ j ∈ Finset.range n, f j
        = (∑ j ∈ Finset.range 4, f j) + ∑ j ∈ Finset.Ico 4 n, f j :=
    fun f => (Finset.sum_range_add_sum_Ico f hn).symm
  by_cases hic : i < 4
  · have hfar0 : ∀ j ∈ Finset.Ico 4 n,
        (if P (min |(sbo_state m t j - sbo_state m t i).1|
                   |(sbo_state m t j - sbo_state m t i).2|)
          then sbo_state m t j else 0) = 0 := by
      intro j hj; rw [Finset.mem_Ico] at hj
      exact if_neg (sbo_not_trust_far hP0 hP23 hPbig hic hj.1).1
    have hfar0R : ∀ j ∈ Finset.Ico 4 n,
        (if P (min |(sbo_state m t j - sbo_state m t i).1|
                   |(sbo_state m t j - sbo_state m t i).2|)
          then (1 : ℝ) else 0) = 0 := by
      intro j hj; rw [Finset.mem_Ico] at hj
      exact if_neg (sbo_not_trust_far hP0 hP23 hPbig hic hj.1).1
    unfold sbo_upd
    rw [hsplit, hsplitR, Finset.sum_congr rfl hfar0, Finset.sum_congr rfl hfar0R]
    simp only [Finset.sum_const_zero, add_zero]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    by_cases ht : t ≤ m
    · have hif : ∀ j : ℕ, j < 4 →
          (if P (min |(sbo_state m t j - sbo_state m t i).1|
                     |(sbo_state m t j - sbo_state m t i).2|)
            then sbo_state m t j else 0)
            = if sbo_diag i j then 0 else sbo_state m t j := by
        intro j hj
        by_cases hd : sbo_diag i j
        · rw [if_neg (fun h =>
            ((sbo_trust_corner hP0 hP23 hPbig hic hj ht).mp h) hd), if_pos hd]
        · rw [if_pos ((sbo_trust_corner hP0 hP23 hPbig hic hj ht).mpr hd),
            if_neg hd]
      have hifR : ∀ j : ℕ, j < 4 →
          (if P (min |(sbo_state m t j - sbo_state m t i).1|
                     |(sbo_state m t j - sbo_state m t i).2|)
            then (1 : ℝ) else 0)
            = if sbo_diag i j then 0 else 1 := by
        intro j hj
        by_cases hd : sbo_diag i j
        · rw [if_neg (fun h =>
            ((sbo_trust_corner hP0 hP23 hPbig hic hj ht).mp h) hd), if_pos hd]
        · rw [if_pos ((sbo_trust_corner hP0 hP23 hPbig hic hj ht).mpr hd),
            if_neg hd]
      rw [hif 0 (by norm_num), hif 1 (by norm_num), hif 2 (by norm_num),
        hif 3 (by norm_num), hifR 0 (by norm_num), hifR 1 (by norm_num),
        hifR 2 (by norm_num), hifR 3 (by norm_num)]
      have hstate : ∀ j : ℕ, j < 4 → sbo_state m t j
          = ((sbo_sgn j).1 * sbo_scale m t, (sbo_sgn j).2 * sbo_scale m t) := by
        intro j hj
        simp [sbo_state, hj, show t ≤ m + 1 by omega]
      have hnext : sbo_state m (t + 1) i
          = ((sbo_sgn i).1 * (sbo_scale m t / 3),
             (sbo_sgn i).2 * (sbo_scale m t / 3)) := by
        simp [sbo_state, hic, show t + 1 ≤ m + 1 by omega, sbo_scale_succ]
      rw [hstate 0 (by norm_num), hstate 1 (by norm_num),
        hstate 2 (by norm_num), hstate 3 (by norm_num), hnext]
      interval_cases i <;> simp [sbo_sgn, sbo_diag] <;> ring_nf <;> trivial
    · have htr : ∀ j : ℕ, j < 4 →
          P (min |(sbo_state m t j - sbo_state m t i).1|
                 |(sbo_state m t j - sbo_state m t i).2|) := by
        intro j hj
        by_cases ht1 : t = m + 1
        · subst ht1; exact sbo_trust_corner_last hP0 hP23 hPbig hic hj
        · exact sbo_trust_corner_zero hP0 hP23 hPbig hic hj (by omega)
      have hif : ∀ j : ℕ, j < 4 →
          (if P (min |(sbo_state m t j - sbo_state m t i).1|
                     |(sbo_state m t j - sbo_state m t i).2|)
            then sbo_state m t j else 0) = sbo_state m t j :=
        fun j hj => if_pos (htr j hj)
      have hifR : ∀ j : ℕ, j < 4 →
          (if P (min |(sbo_state m t j - sbo_state m t i).1|
                     |(sbo_state m t j - sbo_state m t i).2|)
            then (1 : ℝ) else 0) = 1 :=
        fun j hj => if_pos (htr j hj)
      rw [hif 0 (by norm_num), hif 1 (by norm_num), hif 2 (by norm_num),
        hif 3 (by norm_num), hifR 0 (by norm_num), hifR 1 (by norm_num),
        hifR 2 (by norm_num), hifR 3 (by norm_num)]
      by_cases ht1 : t = m + 1
      · subst ht1
        interval_cases i <;>
          simp [sbo_state, sbo_sgn, sbo_scale_last,
            show ¬ (m + 1 + 1 ≤ m + 1) by omega]
      · have hzero : ∀ j : ℕ, j < 4 → sbo_state m t j = 0 := by
          intro j hj; simp [sbo_state, hj, show ¬ t ≤ m + 1 by omega]
        rw [hzero 0 (by norm_num), hzero 1 (by norm_num),
          hzero 2 (by norm_num), hzero 3 (by norm_num)]
        simp [sbo_state, hic, show ¬ (t + 1 ≤ m + 1) by omega]
  · have hi4 : 4 ≤ i := Nat.le_of_not_lt hic
    have hcorner0 : ∀ j ∈ Finset.range 4,
        (if P (min |(sbo_state m t j - sbo_state m t i).1|
                   |(sbo_state m t j - sbo_state m t i).2|)
          then sbo_state m t j else 0) = 0 := by
      intro j hj; rw [Finset.mem_range] at hj
      exact if_neg (sbo_not_trust_far hP0 hP23 hPbig hj hi4).2
    have hcorner0R : ∀ j ∈ Finset.range 4,
        (if P (min |(sbo_state m t j - sbo_state m t i).1|
                   |(sbo_state m t j - sbo_state m t i).2|)
          then (1 : ℝ) else 0) = 0 := by
      intro j hj; rw [Finset.mem_range] at hj
      exact if_neg (sbo_not_trust_far hP0 hP23 hPbig hj hi4).2
    have hfar : ∀ j ∈ Finset.Ico 4 n,
        (if P (min |(sbo_state m t j - sbo_state m t i).1|
                   |(sbo_state m t j - sbo_state m t i).2|)
          then sbo_state m t j else 0)
          = (10 * (3 : ℝ) ^ m, 10 * (3 : ℝ) ^ m) := by
      intro j hj; rw [Finset.mem_Ico] at hj
      rw [if_pos (sbo_trust_far hP0 hP23 hPbig hi4 hj.1)]
      simp [sbo_state, Nat.not_lt.mpr hj.1]
    have hfarR : ∀ j ∈ Finset.Ico 4 n,
        (if P (min |(sbo_state m t j - sbo_state m t i).1|
                   |(sbo_state m t j - sbo_state m t i).2|)
          then (1 : ℝ) else 0) = 1 := by
      intro j hj; rw [Finset.mem_Ico] at hj
      exact if_pos (sbo_trust_far hP0 hP23 hPbig hi4 hj.1)
    unfold sbo_upd
    rw [hsplit, hsplitR, Finset.sum_congr rfl hcorner0,
      Finset.sum_congr rfl hcorner0R, Finset.sum_congr rfl hfar,
      Finset.sum_congr rfl hfarR]
    simp only [Finset.sum_const_zero, zero_add, Finset.sum_const, Nat.card_Ico,
      nsmul_eq_mul]
    have hcard : ((n - 4 : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (show n - 4 ≠ 0 by omega)
    simp [sbo_state, hic, hcard]

/-- §1 主结论：终止时间恰为 m+2。 -/
theorem sbo_termination_exact {n m : ℕ} (hn : 4 ≤ n) :
    (∀ t i, i < n → sbo_upd P n (sbo_state m t) i = sbo_state m (t + 1) i) ∧
    (∀ t, m + 2 ≤ t → ∀ i, i < n → sbo_state m (t + 1) i = sbo_state m t i) ∧
    (∀ t, t < m + 2 → ∃ i, i < n ∧ sbo_state m (t + 1) i ≠ sbo_state m t i) := by
  refine ⟨fun t i hi => sbo_step hP0 hP23 hPbig hn hi, ?_, ?_⟩
  · intro t ht i hi
    by_cases hic : i < 4
    · simp [sbo_state, hic, show ¬ (t + 1 ≤ m + 1) by omega,
        show ¬ (t ≤ m + 1) by omega]
    · simp [sbo_state, hic]
  · intro t ht
    refine ⟨0, by omega, ?_⟩
    have ha := sbo_scale_pos m t
    by_cases ht1 : t ≤ m
    · have h1 : sbo_state m (t + 1) 0
          = (sbo_scale m t / 3, sbo_scale m t / 3) := by
        simp [sbo_state, sbo_sgn, show t + 1 ≤ m + 1 by omega, sbo_scale_succ]
      have h2 : sbo_state m t 0 = (sbo_scale m t, sbo_scale m t) := by
        simp [sbo_state, sbo_sgn, show t ≤ m + 1 by omega]
      rw [h1, h2]
      intro h
      have := congrArg Prod.fst h
      simp only at this
      linarith
    · have : t = m + 1 := by omega
      subst this
      have h1 : sbo_state m (m + 1 + 1) 0 = 0 := by
        simp [sbo_state, show ¬ (m + 1 + 1 ≤ m + 1) by omega]
      have h2 : sbo_state m (m + 1) 0 = (1 / 3, 1 / 3) := by
        simp [sbo_state, sbo_sgn, sbo_scale_last]
      rw [h1, h2]
      intro h
      have := congrArg Prod.fst h
      norm_num at this

end Step

/-- 闭版置信集。 -/
def sbo_Oclosed : Set (ℝ × ℝ) := {z | min |z.1| |z.2| ≤ 1}

/-- 开版置信集。 -/
def sbo_Oopen : Set (ℝ × ℝ) := {z | min |z.1| |z.2| < 1}

theorem sbo_Oclosed_spec : IsClosed sbo_Oclosed ∧
    (∀ z, -z ∈ sbo_Oclosed ↔ z ∈ sbo_Oclosed) ∧
    ∃ ε > 0, ∀ z : ℝ × ℝ, ‖z‖ < ε → z ∈ sbo_Oclosed := by
  refine ⟨?_, ?_, 1, one_pos, ?_⟩
  · exact isClosed_le (continuous_fst.abs.min continuous_snd.abs) continuous_const
  · intro z; simp [sbo_Oclosed]
  · intro z hz
    have h1 : |z.1| ≤ ‖z‖ := by
      rw [Prod.norm_def]; exact le_max_left _ _
    simp only [sbo_Oclosed, Set.mem_setOf_eq]
    exact le_trans (min_le_left _ _) (le_trans h1 hz.le)

theorem sbo_Oopen_spec : IsOpen sbo_Oopen ∧
    (∀ z, -z ∈ sbo_Oopen ↔ z ∈ sbo_Oopen) ∧
    ∃ ε > 0, ∀ z : ℝ × ℝ, ‖z‖ < ε → z ∈ sbo_Oopen := by
  refine ⟨?_, ?_, 1, one_pos, ?_⟩
  · exact isOpen_lt (continuous_fst.abs.min continuous_snd.abs) continuous_const
  · intro z; simp [sbo_Oopen]
  · intro z hz
    have h1 : |z.1| ≤ ‖z‖ := by
      rw [Prod.norm_def]; exact le_max_left _ _
    simp only [sbo_Oopen, Set.mem_setOf_eq]
    exact lt_of_le_of_lt (min_le_left _ _) (lt_of_le_of_lt h1 hz)

/-- §1 推论：固定 n≥4 与固定 O（闭/开），终止时间无界。 -/
theorem sbo_no_uniform_bound {n : ℕ} (hn : 4 ≤ n) (B : ℕ) :
    ∃ m, B < m + 2 ∧
      (∀ t i, i < n →
        sbo_upd (· ≤ 1) n (sbo_state m t) i = sbo_state m (t + 1) i) ∧
      (∀ t, t < m + 2 → ∃ i, i < n ∧ sbo_state m (t + 1) i ≠ sbo_state m t i) ∧
      (∀ t i, i < n →
        sbo_upd (· < 1) n (sbo_state m t) i = sbo_state m (t + 1) i) := by
  refine ⟨B, by omega, ?_, ?_, ?_⟩
  · exact (sbo_termination_exact (P := (· ≤ 1)) (by norm_num) (by norm_num)
      (fun r hr => by linarith) hn).1
  · exact (sbo_termination_exact (P := (· ≤ 1)) (by norm_num) (by norm_num)
      (fun r hr => by linarith) hn).2.2
  · exact (sbo_termination_exact (P := (· < 1)) (by norm_num) (by norm_num)
      (fun r hr => by linarith) hn).1

end Sbo
