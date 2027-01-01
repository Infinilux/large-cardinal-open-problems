import FdCounter4

/-! Problem 6.1(b) 主定理：超空间敏感而 endograph 不敏感。 -/
namespace FdCounter
open Set Metric
open EndographStrongSensitivity
noncomputable section

/-- 有限个正数下界的公共 δ（单调谓词）。 -/
theorem exists_delta_finite {ι : Type*} [Finite ι] {P : ι → ℝ → Prop}
    (h : ∀ i, ∃ δ > 0, P i δ)
    (mono : ∀ i δ δ', 0 < δ' → δ' ≤ δ → P i δ → P i δ') :
    ∃ δ > 0, ∀ i, P i δ := by
  classical
  cases nonempty_fintype ι
  choose δ hδpos hP using h
  by_cases hι : Nonempty ι
  · obtain ⟨i0⟩ := hι
    set s := Finset.univ.image δ with hsdef
    have hsne : s.Nonempty := ⟨δ i0, Finset.mem_image.mpr ⟨i0, Finset.mem_univ i0, rfl⟩⟩
    refine ⟨s.min' hsne, ?_, ?_⟩
    · obtain ⟨i, -, hi⟩ := Finset.mem_image.mp (Finset.min'_mem s hsne)
      rw [← hi]; exact hδpos i
    · intro i
      apply mono i (δ i) _ (by
        obtain ⟨j, -, hj⟩ := Finset.mem_image.mp (Finset.min'_mem s hsne)
        rw [← hj]; exact hδpos j) _ (hP i)
      exact Finset.min'_le s (δ i) (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
  · exact ⟨1, one_pos, fun i => absurd ⟨i⟩ hι⟩

/-- 原文 §3 核心：任给 ε，存在 u 与 δ-球，球内轨道恒在 ε 内。 -/
theorem fuzzy_stable_ball : ∀ ε > 0, ∃ u : Fuzzy Pt, ∃ δ > 0,
    ∀ v : Fuzzy Pt, dE v u < δ → ∀ n : ℕ,
      dE ((zadeh f f_continuous)^[n] u) ((zadeh f f_continuous)^[n] v) < ε := by
  intro ε hε
  wlog hε1 : ε ≤ 1 generalizing ε
  · obtain ⟨u, δ, hδ, h⟩ := this (min ε 1) (lt_min hε one_pos) (min_le_right _ _)
    exact ⟨u, δ, hδ, fun v hv n => (h v hv n).trans_le (min_le_left _ _)⟩
  obtain ⟨m0, hm0⟩ := exists_nat_gt (4 / ε)
  set m := m0 + 2 with hmdef
  have hm2 : 2 ≤ m := by omega
  have hmpos : 0 < m := by omega
  have h1m : 1 / (m : ℝ) < ε / 4 := by
    have hgt : 4 / ε < m := by
      have : (m0 : ℝ) < m := by exact_mod_cast (by omega : m0 < m)
      linarith
    rw [div_lt_iff₀ hε] at hgt
    rw [one_div, inv_lt_iff_one_lt_mul₀ (by exact_mod_cast hmpos)]
    linarith
  obtain ⟨N0, hN0⟩ := exists_pow_lt_of_lt_one (show (0:ℝ) < ε / 4 by linarith)
    (show (1/2 : ℝ) < 1 by norm_num)
  set N := N0 + 1 with hNdef
  obtain ⟨δ, hδ, hδprop⟩ := exists_delta_finite
    (ι := Fin m × Bool × Fin N)
    (P := fun i δ => δ < 1 / (2 * m) ∧ δ < ε / 8 ∧
      ∀ q : Pt, dist q (ptOf i.1 i.2.1) < δ →
        dist (f^[i.2.2] q) (f^[i.2.2] (ptOf i.1 i.2.1)) < ε / 4)
    (by
      rintro ⟨k, b, n⟩
      have hcont := (f_continuous.iterate n.1).continuousAt (x := ptOf k.1 b)
      rw [Metric.continuousAt_iff] at hcont
      obtain ⟨δ0, hδ0, hδ0'⟩ := hcont (ε / 4) (by linarith)
      refine ⟨min δ0 (min (1 / (2 * m)) (ε / 8)) / 2, by positivity, ?_, ?_, ?_⟩
      · have h1 : min δ0 (min (1 / (2 * m)) (ε / 8)) ≤ 1 / (2 * m) :=
          le_trans (min_le_right _ _) (min_le_left _ _)
        have h2 : (0:ℝ) < 1 / (2 * m) := by positivity
        linarith
      · have h1 : min δ0 (min (1 / (2 * m)) (ε / 8)) ≤ ε / 8 :=
          le_trans (min_le_right _ _) (min_le_right _ _)
        linarith
      · intro q hq
        apply hδ0'
        have : min δ0 (min (1 / (2 * m)) (ε / 8)) / 2 ≤ δ0 := by
          have h1 := min_le_left δ0 (min (1 / (2 * m)) (ε / 8))
          linarith
        linarith)
    (by
      rintro i δ δ' hδ' hle ⟨h1, h2, h3⟩
      exact ⟨lt_of_le_of_lt hle h1, lt_of_le_of_lt hle h2,
        fun q hq => h3 q (hq.trans_le hle)⟩)
  have hδm : δ < 1 / (2 * m) := (hδprop (⟨0, hmpos⟩, false, ⟨0, by omega⟩)).1
  have hδε : δ < ε / 8 := (hδprop (⟨0, hmpos⟩, false, ⟨0, by omega⟩)).2.1
  refine ⟨uOf m hmpos, δ, hδ, ?_⟩
  intro v hv n
  have hOu := origin_uOf hmpos hδ n
  have hSu := supply_uOf hmpos hδ hδm n
  have hOv := origin_of_close hmpos hv n
  have hSv := supply_of_close hmpos hδm hv n
  by_cases hn : N ≤ n
  · have h2a : 2 * a n < ε / 4 := by
      have h1 : 2 * a n = (1/2 : ℝ) ^ (n + 1) := by
        unfold a
        rw [show n + 2 = (n + 1) + 1 by ring, pow_succ]
        ring
      have h2 : (1/2 : ℝ) ^ (n + 1) ≤ (1/2) ^ N0 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      linarith
    have hB : max (2 * a n) (1 / (m : ℝ) + 2 * δ) < ε := by
      apply max_lt _ _ <;> linarith
    refine lt_of_le_of_lt ?_ hB
    unfold dE
    apply hausdorffDist_le_of_mem_dist
      (le_trans (mul_nonneg (by norm_num) (a_pos n).le) (le_max_left _ _))
    · exact match_large hm2 hδ hδm hOu hSv (le_max_left _ _) (le_max_right _ _)
    · exact match_large hm2 hδ hδm hOv hSu (le_max_left _ _) (le_max_right _ _)
  · push_neg at hn
    have hB : max (ε / 2) (2 * δ) < ε := by
      apply max_lt _ _ <;> linarith
    refine lt_of_le_of_lt ?_ hB
    unfold dE
    apply hausdorffDist_le_of_mem_dist (le_trans (by linarith) (le_max_left _ _))
    · apply match_small hδ hδm hOu hSv
      intro k hk b q hq
      exact (hδprop (⟨k, hk⟩, b, ⟨n, hn⟩)).2.2 q hq
    · apply match_small hδ hδm hOv hSu
      intro k hk b q hq
      exact (hδprop (⟨k, hk⟩, b, ⟨n, hn⟩)).2.2 q hq

/-- endograph 模糊系统不敏感。 -/
theorem fuzzy_not_sensitive :
    ¬ ∃ η : ℝ, 0 < η ∧ ∀ u : Fuzzy Pt, ∀ δ > 0, ∃ v : Fuzzy Pt,
      dE u v < δ ∧ ∃ n : ℕ,
        η < dE ((zadeh f f_continuous)^[n] u) ((zadeh f f_continuous)^[n] v) := by
  rintro ⟨η, hη, h⟩
  obtain ⟨u, δ, hδ, hstable⟩ := fuzzy_stable_ball η hη
  obtain ⟨v, hv, n, hfar⟩ := h u δ hδ
  have hv' : dE v u < δ := by rw [dE_symm]; exact hv
  exact absurd (hstable v hv' n) (not_lt.mpr hfar.le)

/-- 原文函数版陈述：正规上半连续紧支撑模糊集、Zadeh 扩张、d_E 不敏感。 -/
theorem fuzzy_not_sensitive_literal :
    ¬ ∃ η : ℝ, 0 < η ∧ ∀ u : Pt → ℝ, IsSourceFuzzy u → ∀ δ > 0,
      ∃ v : Pt → ℝ, IsSourceFuzzy v ∧ sourceDE u v < δ ∧ ∃ n : ℕ,
        η < sourceDE ((sourceZadeh f)^[n] u) ((sourceZadeh f)^[n] v) := by
  rintro ⟨η, hη, h⟩
  obtain ⟨u, δ, hδ, hstable⟩ := fuzzy_stable_ball η hη
  obtain ⟨v, hv, hd, n, hfar⟩ := h (value u) (value_is_source u) δ hδ
  set V := fromFunction v hv with hVdef
  have hvalueV : value V = v := fromFunction_value v hv
  have hd' : dE V u < δ := by
    have h1 : sourceDE (value V) (value u) = dE V u := sourceDE_value V u
    rw [hvalueV] at h1
    have h2 : sourceDE v (value u) = sourceDE (value u) v := by
      unfold sourceDE; exact hausdorffDist_comm
    linarith
  have hclose := hstable V hd' n
  have hconv : sourceDE ((sourceZadeh f)^[n] (value u)) ((sourceZadeh f)^[n] v)
      = dE ((zadeh f f_continuous)^[n] u) ((zadeh f f_continuous)^[n] V) := by
    have h1 := sourceDE_value ((zadeh f f_continuous)^[n] u)
      ((zadeh f f_continuous)^[n] V)
    rw [iterate_source_value, iterate_source_value, hvalueV] at h1
    exact h1
  rw [hconv] at hfar
  exact absurd hclose (not_lt.mpr hfar.le)

/-- Problem 6.1(b) 否定回答：紧集超空间敏感（常数 1/4），
Zadeh 模糊扩张在 endograph 度量下不敏感。空间不声称完全。 -/
theorem problem_6_1b :
    (∃ η : ℝ, 0 < η ∧ ∀ K : Set Pt, K.Nonempty → IsCompact K → ∀ δ > 0,
      ∃ L : Set Pt, L.Nonempty ∧ IsCompact L ∧ hausdorffDist K L < δ ∧
        ∃ n : ℕ, η < hausdorffDist (f^[n] '' K) (f^[n] '' L)) ∧
    ¬ ∃ η : ℝ, 0 < η ∧ ∀ u : Pt → ℝ, IsSourceFuzzy u → ∀ δ > 0,
      ∃ v : Pt → ℝ, IsSourceFuzzy v ∧ sourceDE u v < δ ∧ ∃ n : ℕ,
        η < sourceDE ((sourceZadeh f)^[n] u) ((sourceZadeh f)^[n] v) :=
  ⟨hyperspace_sensitive, fuzzy_not_sensitive_literal⟩

#print axioms problem_6_1b

end
end FdCounter
