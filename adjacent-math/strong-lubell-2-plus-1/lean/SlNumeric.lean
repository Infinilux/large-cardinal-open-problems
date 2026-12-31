import Mathlib.Combinatorics.SetFamily.LYM
import Mathlib.Tactic

/-!
# 强 Lubell 界：二项式数值界

原文 `adjacent-math/strong-lubell-2-plus-1/paper/StrongLubell2Plus1.md`
§2 的数值估计：端点段比值 `≤ m/n`（`j ≥ 2` 时严格）、中间段
比值 `≤ m/(2n)`（`n ≥ 5`）、边界权 `1/C(n,r)` 的界与等号条件。
-/

namespace Sl

open Finset

/-- 二项式系数在左半段单调：`x ≤ y`、`2y ≤ n` 时 `C(n,x) ≤ C(n,y)`。 -/
theorem sl_choose_mono_half {n x y : ℕ} (h : x ≤ y) (hy : 2 * y ≤ n) :
    n.choose x ≤ n.choose y := by
  induction h with
  | refl => exact le_rfl
  | step _ ih =>
    rename_i k _
    exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

/-- `s ≤ r`、`s ≤ n - r`、`2s ≤ n` 时 `C(n,s) ≤ C(n,r)`（最小值在两端）。 -/
theorem sl_choose_ge_of_min {n s r : ℕ} (h1 : s ≤ r) (h2 : s ≤ n - r)
    (hs : 2 * s ≤ n) (hrn : r ≤ n) : n.choose s ≤ n.choose r := by
  rcases le_or_gt (2 * r) n with hr | hr
  · exact sl_choose_mono_half h1 hr
  · rw [← Nat.choose_symm hrn]
    refine sl_choose_mono_half h2 ?_
    have hle : n ≤ 2 * r := le_of_lt hr
    omega

/-- 顶参数严格单调：`1 ≤ k ≤ a < b` 时 `C(a,k) < C(b,k)`。 -/
theorem sl_choose_strict_top {a b k : ℕ} (hk : 1 ≤ k) (hka : k ≤ a)
    (hab : a < b) : a.choose k < b.choose k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hab
  induction d with
  | zero =>
    -- `C(a+1,k) = C(a,k) + C(a,k-1)`，第二项为正
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [Nat.choose_succ_succ]
    have : 0 < a.choose k := Nat.choose_pos (by omega)
    omega
  | succ d ih =>
    exact (ih (by omega)).trans_le (Nat.choose_le_choose k (by omega))

/-- `2 * C(n,2) = n * (n-1)`。 -/
theorem sl_two_mul_choose_two (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  rw [Nat.choose_two_right]
  obtain ⟨t, ht⟩ := Nat.even_mul_pred_self n
  omega

/-- 边界权界：`1 ≤ r ≤ n-1` 时 `n ≤ C(n,r)`。 -/
theorem sl_le_choose_of_mem {n r : ℕ} (h1 : 1 ≤ r) (h2 : r ≤ n - 1) :
    n ≤ n.choose r := by
  have hn : 2 ≤ n := by omega
  have hrlt : r < n := (Nat.le_pred_iff_lt (by omega)).mp h2
  have := sl_choose_ge_of_min (s := 1) h1 (Nat.sub_pos_of_lt hrlt) (by omega) (le_of_lt hrlt)
  rwa [Nat.choose_one_right] at this

/-- `2 ≤ r ≤ n-2` 时 `C(n,2) ≤ C(n,r)`。 -/
theorem sl_choose_two_le {n r : ℕ} (h1 : 2 ≤ r) (h2 : r ≤ n - 2) :
    n.choose 2 ≤ n.choose r :=
  sl_choose_ge_of_min h1 (by omega) (by omega) (by omega)

/-- `n ≥ 4`、`2 ≤ r ≤ n-2` 时 `n < C(n,r)`。 -/
theorem sl_lt_choose_of_mem {n r : ℕ} (hn : 4 ≤ n) (h1 : 2 ≤ r)
    (h2 : r ≤ n - 2) : n < n.choose r := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h := sl_two_mul_choose_two (k + 4)
  have h2' := sl_choose_two_le h1 h2
  rw [show k + 4 - 1 = k + 3 by omega] at h
  nlinarith [h, h2']

/-- `3 ≤ r ≤ n-3` 时 `C(n,2) < C(n,r)`（此时 `n ≥ 6`）。 -/
theorem sl_choose_two_lt {n r : ℕ} (h1 : 3 ≤ r) (h2 : r ≤ n - 3) :
    n.choose 2 < n.choose r := by
  have h3 : n.choose 3 ≤ n.choose r :=
    sl_choose_ge_of_min h1 (by omega) (by omega) (by omega)
  -- `3 * C(n,3) = (n-2) * C(n,2)` 且 `n - 2 > 3`
  have h := Nat.choose_succ_right_eq n 2
  have hpos : 0 < n.choose 2 := Nat.choose_pos (by omega)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 6 ≤ n)
  rw [show k + 6 - 2 = k + 4 by omega] at h
  nlinarith [h, h3, hpos]

/-- 端点比值的交叉乘法形式：`j * C(m,j) = m * C(m-1,j-1)` 等给出
`n * C(m,j) ≤ m * C(n,j)`（`m ≤ n`，`1 ≤ j ≤ m`）。 -/
theorem sl_endpoint_cross {m n j : ℕ} (hmn : m ≤ n) (hj : 1 ≤ j)
    (hjm : j ≤ m) : n * m.choose j ≤ m * n.choose j := by
  have h1 := Nat.add_one_mul_choose_eq (m - 1) (j - 1)
  have h2 := Nat.add_one_mul_choose_eq (n - 1) (j - 1)
  have hm : 1 ≤ m := by omega
  have hn : 1 ≤ n := by omega
  rw [Nat.sub_add_cancel hm, Nat.sub_add_cancel hj] at h1
  rw [Nat.sub_add_cancel hn, Nat.sub_add_cancel hj] at h2
  have hle : (m - 1).choose (j - 1) ≤ (n - 1).choose (j - 1) :=
    Nat.choose_le_choose (j - 1) (Nat.sub_le_sub_right hmn 1)
  -- 两边乘 `j` 后比较，再消去 `j`
  refine Nat.le_of_mul_le_mul_left (c := j) ?_ hj
  calc j * (n * m.choose j) = n * (m.choose j * j) := by ring
    _ = n * (m * (m - 1).choose (j - 1)) := by rw [← h1]
    _ ≤ m * (n * (n - 1).choose (j - 1)) := by
        have := Nat.mul_le_mul_left (m * n) hle
        nlinarith [this]
    _ = n.choose j * j * m := by rw [← h2]; ring
    _ = j * (m * n.choose j) := by ring

/-- 端点比值严格版：`j ≥ 2`、`m < n` 时 `n * C(m,j) < m * C(n,j)`。 -/
theorem sl_endpoint_cross_strict {m n j : ℕ} (hmn : m < n) (hj : 2 ≤ j)
    (hjm : j ≤ m) : n * m.choose j < m * n.choose j := by
  have h1 := Nat.add_one_mul_choose_eq (m - 1) (j - 1)
  have h2 := Nat.add_one_mul_choose_eq (n - 1) (j - 1)
  have hm : 1 ≤ m := by omega
  have hn : 1 ≤ n := by omega
  rw [Nat.sub_add_cancel hm, Nat.sub_add_cancel (by omega : 1 ≤ j)] at h1
  rw [Nat.sub_add_cancel hn, Nat.sub_add_cancel (by omega : 1 ≤ j)] at h2
  have hlt : (m - 1).choose (j - 1) < (n - 1).choose (j - 1) :=
    sl_choose_strict_top (by omega) (Nat.sub_le_sub_right hjm 1) (by omega)
  refine Nat.lt_of_mul_lt_mul_left (a := j) ?_
  calc j * (n * m.choose j) = n * (m.choose j * j) := by ring
    _ = n * (m * (m - 1).choose (j - 1)) := by rw [← h1]
    _ < m * (n * (n - 1).choose (j - 1)) := by
        have := Nat.mul_lt_mul_of_pos_left hlt (by positivity : 0 < m * n)
        nlinarith [this]
    _ = n.choose j * j * m := by rw [← h2]; ring
    _ = j * (m * n.choose j) := by ring

/-- 端点段比值界（ℚ 版）：`C(m,j)/C(n,j) ≤ m/n`。 -/
theorem sl_ratio_endpoint_le {m n j : ℕ} (hmn : m ≤ n) (hj : 1 ≤ j)
    (hjm : j ≤ m) (hn : 0 < n) :
    (m.choose j : ℚ) / n.choose j ≤ m / n := by
  rw [div_le_div_iff₀ (by exact_mod_cast Nat.choose_pos (by omega : j ≤ n))
    (by exact_mod_cast hn)]
  have h := sl_endpoint_cross hmn hj hjm
  have h' : (n : ℚ) * m.choose j ≤ m * n.choose j := by exact_mod_cast h
  linarith [h']

/-- 中间段比值的核心估计：`m + 2 ≤ n`、`n ≥ 5`、`1 ≤ j ≤ m - 1` 时
`C(m,j)/C(n,j+1) ≤ m/(2n)`。 -/
theorem sl_ratio_core_le {m n j : ℕ} (hn : 5 ≤ n) (hmn : m + 2 ≤ n)
    (hj : 1 ≤ j) (hjm : j ≤ m - 1) :
    (m.choose j : ℚ) / n.choose (j + 1) ≤ m / (2 * n) := by
  have hm : 2 ≤ m := by omega
  rcases (by omega : m = 2 ∨ 3 ≤ m) with rfl | hm3
  · -- `m = 2`，`j = 1`：`2 / C(n,2) ≤ 1/n`
    have hj1 : j = 1 := by omega
    subst hj1
    have h' : (2 : ℚ) * n.choose 2 = n * (n - 1) := by
      have h := congrArg (Nat.cast (R := ℚ)) (sl_two_mul_choose_two n)
      push_cast at h
      rw [Nat.cast_sub (by omega : 1 ≤ n)] at h
      push_cast at h
      linarith [h]
    rw [show ((2 : ℕ).choose 1 : ℚ) = 2 by norm_num,
      show (1 + 1 : ℕ) = 2 from rfl,
      div_le_div_iff₀ (by exact_mod_cast Nat.choose_pos (by omega : 2 ≤ n))
        (by positivity : (0 : ℚ) < 2 * n)]
    have hn' : (5 : ℚ) ≤ n := by exact_mod_cast hn
    push_cast
    nlinarith [h', hn', mul_nonneg (sub_nonneg.mpr hn') (by positivity : (0:ℚ) ≤ n)]
  · -- `m ≥ 3`：`C(m,j)/C(n,j+1) = ((j+1)/n) * C(m,j)/C(n-1,j)`
    -- 且 `C(m,j)/C(n-1,j) ≤ (m+1-j)/(m+1)`
    have hId1 : (j + 1 : ℚ) * n.choose (j + 1) = n * (n - 1).choose j := by
      have h := Nat.add_one_mul_choose_eq (n - 1) j
      rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at h
      have h' := congrArg (Nat.cast (R := ℚ)) h
      push_cast at h'
      linarith [h']
    have hId2 : (m + 1 : ℚ) * m.choose j = (m + 1 - j) * (m + 1).choose j := by
      have h1 := Nat.add_one_mul_choose_eq m j
      have h2 := Nat.choose_succ_right_eq (m + 1) j
      have h : (m + 1) * m.choose j = (m + 1 - j) * (m + 1).choose j := by
        rw [h1, h2, Nat.mul_comm]
      have h' := congrArg (Nat.cast (R := ℚ)) h
      push_cast at h'
      rw [Nat.cast_sub (by omega : j ≤ m + 1)] at h'
      push_cast at h'
      linarith [h']
    have hle : (m + 1).choose j ≤ (n - 1).choose j :=
      Nat.choose_le_choose j (by omega)
    have hpos1 : (0 : ℚ) < n.choose (j + 1) := by
      exact_mod_cast Nat.choose_pos (by omega)
    have hpos2 : (0 : ℚ) < (n - 1).choose j := by
      exact_mod_cast Nat.choose_pos (by omega)
    have hA : (m.choose j : ℚ) / (n - 1).choose j ≤ (m + 1 - j) / (m + 1) := by
      rw [div_le_div_iff₀ hpos2 (by positivity)]
      have hle' : ((m + 1).choose j : ℚ) ≤ (n - 1).choose j := by
        exact_mod_cast hle
      have hnn : (0 : ℚ) ≤ m + 1 - j := by
        have hj' : (j : ℚ) ≤ m := by exact_mod_cast (by omega : j ≤ m)
        linarith
      have := mul_le_mul_of_nonneg_left hle' hnn
      push_cast
      push_cast at hId2 this
      linarith [hId2, this]
    have hB : (m.choose j : ℚ) / n.choose (j + 1)
        = ((j + 1) / n) * (m.choose j / (n - 1).choose j) := by
      field_simp
      linear_combination -(m.choose j : ℚ) * hId1
    rw [hB]
    have hC : ((j + 1 : ℚ) / n) * (m.choose j / (n - 1).choose j)
        ≤ ((j + 1) / n) * ((m + 1 - j) / (m + 1)) := by
      gcongr
    refine hC.trans ?_
    rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    -- `2 (j+1)(m+1-j) ≤ m (m+1)`（`m ≥ 3`，`1 ≤ j ≤ m-1`）
    have hjj : (1 : ℚ) ≤ j := by exact_mod_cast hj
    have hjm' : (j : ℚ) ≤ m - 1 := by
      have hle : ((j : ℕ) : ℚ) ≤ ((m - 1 : ℕ) : ℚ) := by exact_mod_cast hjm
      rw [Nat.cast_sub (by omega)] at hle
      push_cast at hle
      linarith
    have hm' : (3 : ℚ) ≤ m := by exact_mod_cast hm3
    have hcore : 2 * ((j : ℚ) + 1) * (m + 1 - j) ≤ m * (m + 1) := by
      rcases (by omega : m = 3 ∨ 4 ≤ m) with rfl | hm4
      · interval_cases j <;> norm_num
      · have hm4' : (4 : ℚ) ≤ m := by exact_mod_cast hm4
        nlinarith [sq_nonneg ((j : ℚ) - 1), sq_nonneg ((m : ℚ) - 1 - j)]
    have hn' : (0 : ℚ) ≤ n := by positivity
    push_cast
    ring_nf
    nlinarith [hcore]

/-- 中间段比值界：`1 ≤ a`、`a + m ≤ n - 1`、`n ≥ 5`、`1 ≤ j ≤ m - 1` 时
`C(m,j)/C(n,a+j) ≤ m/(2n)`。分母在区间上最小值在端点（单峰性）。 -/
theorem sl_ratio_mid_le {m n a j : ℕ} (hn : 5 ≤ n) (ha : 1 ≤ a)
    (ham : a + m ≤ n - 1) (hj : 1 ≤ j) (hjm : j ≤ m - 1) :
    (m.choose j : ℚ) / n.choose (a + j) ≤ m / (2 * n) := by
  have hm : 2 ≤ m := by omega
  have hmn : m + 2 ≤ n := by omega
  have hpos : (0 : ℚ) < m.choose j := by
    exact_mod_cast Nat.choose_pos (by omega)
  -- 分母下界：`C(n,j+1) ≤ C(n,a+j)` 或 `C(n,m+1-j) ≤ C(n,a+j)`
  have hden : n.choose (j + 1) ≤ n.choose (a + j)
      ∨ n.choose (m + 1 - j) ≤ n.choose (a + j) := by
    rcases le_or_gt (2 * (a + j)) n with h | h
    · exact Or.inl (sl_choose_mono_half (by omega) h)
    · right
      have haj : a + j ≤ n := by omega
      rw [← Nat.choose_symm haj]
      apply sl_choose_mono_half _ (by omega)
      omega
  rcases hden with hden | hden
  · refine (div_le_div_of_nonneg_left hpos.le
      (by exact_mod_cast Nat.choose_pos (by omega : j + 1 ≤ n))
      (by exact_mod_cast hden)).trans (sl_ratio_core_le hn hmn hj hjm)
  · -- 用 `j' = m - j` 化到核心估计：`C(m,j) = C(m,m-j)`，
    -- `m + 1 - j = (m - j) + 1`
    have h1 : (m.choose j : ℚ) / n.choose (a + j)
        ≤ (m.choose (m - j) : ℚ) / n.choose ((m - j) + 1) := by
      rw [Nat.choose_symm (by omega : j ≤ m)]
      have : m + 1 - j = (m - j) + 1 := by omega
      rw [← this]
      exact div_le_div_of_nonneg_left hpos.le
        (by exact_mod_cast Nat.choose_pos (by omega : m + 1 - j ≤ n))
        (by exact_mod_cast hden)
    refine h1.trans (sl_ratio_core_le hn hmn (by omega) (by omega))

end Sl
