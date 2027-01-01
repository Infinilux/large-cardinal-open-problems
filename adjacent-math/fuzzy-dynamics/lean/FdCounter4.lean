import FdCounter3

/-! Problem 6.1(b) 反例续：匹配估计与主定理（原文 §3）。 -/
namespace FdCounter
open Set Metric
open EndographStrongSensitivity
noncomputable section

theorem grade_le_of_ge {m k : ℕ} (hm : 0 < m) (hk : m - 1 ≤ k) :
    grade m k ≤ 1 / (m : ℝ) := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hk' : (m : ℝ) - 1 ≤ k := by
    have : ((m - 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast hk
    rwa [Nat.cast_sub hm] at this
  have h2 : ((m : ℝ) - 1) / m ≤ k / m := by gcongr
  have h3 : ((m : ℝ) - 1) / m = 1 - 1 / m := by field_simp
  unfold grade
  linarith

/-- 同行代表点邻域内原点的行坐标。 -/
theorem row_of_close {q0 : Pt} {k : ℕ} {b : Bool} {δ : ℝ}
    (hδ : δ ≤ 1 / 4) (h : dist q0 (ptOf k b) < δ) :
    q0.i = k ∧ q0.b = b ∧ q0.t = 0 := by
  have hrow : sameRow (ptOf k b) q0 := by
    apply dist_sameRow
    have ha : a (ptOf k b).t = 1 / 4 := by unfold a ptOf; norm_num
    rw [ha, dist_comm]; linarith
  exact ⟨hrow.1.symm, hrow.2.1.symm, hrow.2.2.symm⟩

/-- 供给点降高并估计乘积距离（符号相同、时间同为 n）。 -/
theorem match_point {w2 : Fuzzy Pt} {n : ℕ} {p : Pt × ℝ} {q0 : Pt} {g B : ℝ}
    (hq : (f^[n] q0, g) ∈ ((zadeh f f_continuous)^[n] w2).E)
    (hsym : sym p.1 = sym (f^[n] q0)) (ht : p.1.t = n)
    (hB1 : 2 * a n ≤ B) (hg0 : 0 ≤ g) (hheight : |p.2 - min p.2 g| ≤ B)
    (hp2 : 0 ≤ p.2) :
    ∃ q ∈ ((zadeh f f_continuous)^[n] w2).E, dist p q ≤ B := by
  refine ⟨(f^[n] q0, min p.2 g),
    ((zadeh f f_continuous)^[n] w2).down hq (le_min hp2 hg0) (min_le_right _ _), ?_⟩
  rw [Prod.dist_eq]
  apply max_le _ _
  · have hbase : dist p.1 (f^[n] q0) ≤ 2 * a n := by
      rw [dist_eq]; unfold fdDist
      rw [if_pos hsym, zero_add]
      have h := rho_le_add p.1 (f^[n] q0)
      have ht2 : (f^[n] q0).t = q0.t + n := by rw [f_iter]
      rw [ht, ht2] at h
      have hanti : a (q0.t + n) ≤ a n := a_anti (Nat.le_add_left n q0.t)
      linarith
    linarith
  · rw [Real.dist_eq]; exact hheight

theorem height_le {p2 g B : ℝ} (hB : 0 ≤ B) (h : p2 - g ≤ B) :
    |p2 - min p2 g| ≤ B := by
  rcases le_total p2 g with hle | hle
  · rw [min_eq_left hle, sub_self, abs_zero]; exact hB
  · rw [min_eq_right hle, abs_of_nonneg (by linarith)]; exact h

/-- 原文 §3 大 n 匹配：界 max(2a_n, 1/m+2δ)。 -/
theorem match_large {w1 w2 : Fuzzy Pt} {n m : ℕ} {δ B : ℝ}
    (hm : 2 ≤ m) (hδ : 0 < δ) (hδm : δ < 1 / (2 * m))
    (hO : Origin w1 n m δ) (hS : Supply w2 n m δ)
    (hB1 : 2 * a n ≤ B) (hB2 : 1 / (m : ℝ) + 2 * δ ≤ B) :
    ∀ p ∈ ((zadeh f f_continuous)^[n] w1).E,
      ∃ q ∈ ((zadeh f f_continuous)^[n] w2).E, dist p q ≤ B := by
  intro p hp
  have hp2 : 0 ≤ p.2 := (((zadeh f f_continuous)^[n] w1).bound p hp).1
  have hB0 : 0 ≤ B := le_trans (mul_nonneg (by norm_num) (a_pos n).le) hB1
  have hδ14 : δ ≤ 1 / 4 := by
    have h1 : (1:ℝ) / (2 * m) ≤ 1 / 4 := by
      apply one_div_le_one_div_of_le (by norm_num)
      have : (4:ℝ) ≤ 2 * m := by exact_mod_cast (by omega : 4 ≤ 2 * m)
      linarith
    linarith
  have hδm' : δ < 1 / (m : ℝ) := by
    have h1 : (1:ℝ) / (2 * m) < 1 / m := by
      apply one_div_lt_one_div_of_lt (by
        have : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
        linarith)
      have : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
      linarith
    linarith
  by_cases hpB : p.2 ≤ B
  · exact ⟨(p.1, 0), ((zadeh f f_continuous)^[n] w2).zero _, by
      rw [Prod.dist_eq]
      simp only [dist_self, Real.dist_eq, sub_zero, abs_of_nonneg hp2,
        max_eq_right hp2]
      exact hpB⟩
  · push_neg at hpB
    have hδp : δ < p.2 := by
      have : (0:ℝ) < 1 / m := by positivity
      linarith
    obtain ⟨k, hk, b, q0, hp1, hq0dist, hpgrade⟩ := hO p hp hδp
    obtain ⟨hq0i, -, hq0t⟩ := row_of_close hδ14 hq0dist
    have hp1i : p.1.i = k := by rw [hp1, f_iter]; exact hq0i
    have hp1t : p.1.t = n := by rw [hp1, f_iter, hq0t]; simp
    by_cases hsym0 : sym p.1 = 0
    · -- 符号 0：r=1 时类型 2 的 b=0 行，r>1 时类型 1 行供给
      by_cases hr1 : r n = 1
      · obtain ⟨q0', hq0'dist, hq'⟩ := hS 1 (by omega) false
        obtain ⟨hq0'i, hq0'b, hq0't⟩ := row_of_close hδ14 hq0'dist
        have hsym' : sym p.1 = sym (f^[n] q0') := by
          rw [hsym0, f_iter, hq0'i, hq0'b, hq0't]
          simp only [zero_add]
          rw [sym_r_lt (by simp [hr1])]; simp
        apply match_point hq' hsym' hp1t hB1 _ _ hp2
        · have h1 : grade m 1 = 1 - 1 / (m : ℝ) := by unfold grade; simp
          rw [h1]
          have h2 : (1:ℝ) / m ≤ 1 / 2 := by
            apply one_div_le_one_div_of_le (by norm_num)
            exact_mod_cast hm
          linarith
        · apply height_le hB0
          have h1 : grade m 1 = 1 - 1 / (m : ℝ) := by unfold grade; simp
          have h2 := grade_le_one m k
          rw [h1]; linarith
      · have hr : 1 < r n := by have := r_pos n; omega
        obtain ⟨q0', hq0'dist, hq'⟩ := hS 0 (by omega) false
        obtain ⟨hq0'i, hq0'b, hq0't⟩ := row_of_close hδ14 hq0'dist
        have hsym' : sym p.1 = sym (f^[n] q0') := by
          rw [hsym0, f_iter, hq0'i, hq0'b, hq0't]
          simp only [zero_add]
          exact (sym_r_gt (by simp [hr])).symm
        apply match_point hq' hsym' hp1t hB1 _ _ hp2
        · have h1 : grade m 0 = 1 := by unfold grade; simp
          rw [h1]
          have h2 : (1:ℝ) / m ≤ 1 / 2 := by
            apply one_div_le_one_div_of_le (by norm_num)
            exact_mod_cast hm
          linarith
        · apply height_le hB0
          have h1 : grade m 0 = 1 := by unfold grade; simp
          have h2 := grade_le_one m k
          have h3 : (0:ℝ) ≤ 1 / m := by positivity
          rw [h1]; linarith
    · -- 符号 σ>0：σ=r(n)≤k+1，类型 r+1 的 b=1 行供给
      obtain ⟨hsymr, hrle⟩ := sym_pos (Nat.pos_of_ne_zero hsym0)
      rw [hp1t] at hsymr hrle
      rw [hp1i] at hrle
      have hrn : r n < m := by
        by_contra hc
        push_neg at hc
        have hkge : m - 1 ≤ k := by omega
        have hgle := grade_le_of_ge (by omega) hkge
        linarith
      obtain ⟨q0', hq0'dist, hq'⟩ := hS (r n) hrn true
      obtain ⟨hq0'i, hq0'b, hq0't⟩ := row_of_close hδ14 hq0'dist
      have hsym' : sym p.1 = sym (f^[n] q0') := by
        rw [hsymr, f_iter, hq0'i, hq0'b, hq0't]
        simp only [zero_add]
        rw [sym_r_lt (p := ⟨r n, true, n, q0'.x⟩) (show r n < r n + 1 by omega)]; simp
      apply match_point hq' hsym' hp1t hB1 _ _ hp2
      · have h1 := grade_ge hrn
        linarith
      · apply height_le hB0
        have hdiff : grade m k - grade m (r n) ≤ 1 / (m : ℝ) := by
          unfold grade
          have hm' : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
          have hle : ((r n : ℝ) - k) ≤ 1 := by
            have : r n ≤ k + 1 := hrle
            have hcast : (r n : ℝ) ≤ k + 1 := by exact_mod_cast this
            linarith
          have : (1 - k / m) - (1 - r n / m) = ((r n : ℝ) - k) / m := by
            field_simp; ring
          rw [this]
          gcongr
        linarith

/-- 原文 §3 小 n 匹配：有限时间连续性，界 max(ε/2, 2δ)。 -/
theorem match_small {w1 w2 : Fuzzy Pt} {n m : ℕ} {δ ε : ℝ}
    (hδ : 0 < δ) (hδm : δ < 1 / (2 * m))
    (hO : Origin w1 n m δ) (hS : Supply w2 n m δ)
    (hcont : ∀ k < m, ∀ b, ∀ q : Pt, dist q (ptOf k b) < δ →
      dist (f^[n] q) (f^[n] (ptOf k b)) < ε / 4) :
    ∀ p ∈ ((zadeh f f_continuous)^[n] w1).E,
      ∃ q ∈ ((zadeh f f_continuous)^[n] w2).E,
        dist p q ≤ max (ε / 2) (2 * δ) := by
  intro p hp
  have hp2 : 0 ≤ p.2 := (((zadeh f f_continuous)^[n] w1).bound p hp).1
  by_cases hpδ : p.2 ≤ δ
  · refine ⟨(p.1, 0), ((zadeh f f_continuous)^[n] w2).zero _, ?_⟩
    rw [Prod.dist_eq]
    simp only [dist_self, Real.dist_eq, sub_zero, abs_of_nonneg hp2,
      max_eq_right hp2]
    exact le_trans hpδ (le_trans (by linarith) (le_max_right _ _))
  · push_neg at hpδ
    obtain ⟨k, hk, b, q0, hp1, hq0dist, hpgrade⟩ := hO p hp hpδ
    obtain ⟨q0', hq0'dist, hq'⟩ := hS k hk b
    have hg0 : 0 ≤ grade m k - δ := by
      have h1 := grade_ge hk
      have h2 : (1:ℝ) / (2 * m) ≤ 1 / m := by
        apply one_div_le_one_div_of_le (by
          have : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
          linarith)
        have : (0:ℝ) ≤ m := by positivity
        linarith
      linarith
    refine ⟨(f^[n] q0', min p.2 (grade m k - δ)),
      ((zadeh f f_continuous)^[n] w2).down hq' (le_min hp2 hg0)
        (min_le_right _ _), ?_⟩
    rw [Prod.dist_eq]
    apply max_le _ _
    · have h1 := hcont k hk b q0 hq0dist
      have h2 := hcont k hk b q0' hq0'dist
      have htri := dist_triangle (f^[n] q0) (f^[n] (ptOf k b)) (f^[n] q0')
      rw [dist_comm (f^[n] (ptOf k b)) (f^[n] q0')] at htri
      have : dist p.1 (f^[n] q0') < ε / 2 := by
        rw [hp1]; linarith
      exact le_trans this.le (le_max_left _ _)
    · rw [Real.dist_eq]
      exact le_trans (height_le (by linarith) (by linarith)) (le_max_right _ _)

end
end FdCounter
