/-
整题形式化（§4）：原文 adjacent-math/left-hausdorff/paper/IsometriesAndDirectedGeodesics.md §4。

覆盖：实赋范空间中紧凸集 A、B 的 Minkowski 段 M_t=(1-t)A+tB，
两向精确距离 h(M_s,M_t)=(t-s)h(A,B)、h(M_t,M_s)=(t-s)h(B,A)
与 H(M_s,M_t)=(t-s)H(A,B)（mt_directed，s≤t）。
-/
import LhInterp
import Mathlib.Analysis.Convex.Basic

namespace LeftHausdorff
open Set Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- §4 Minkowski 段 M_t = (1−t)A + tB 的集合。 -/
def mtSet (A B : K E) (t : ℝ) : Set E :=
  (fun p : E × E => (1 - t) • p.1 + t • p.2) '' ((A : Set E) ×ˢ (B : Set E))

theorem mtSet_compact (A B : K E) (t : ℝ) : IsCompact (mtSet A B t) :=
  (A.isCompact.prod B.isCompact).image
    ((continuous_const.sub continuous_const).smul continuous_fst |>.add
      (continuous_const.smul continuous_snd))

theorem mtSet_nonempty (A B : K E) (t : ℝ) : (mtSet A B t).Nonempty := by
  obtain ⟨u, hu⟩ := A.nonempty
  obtain ⟨v, hv⟩ := B.nonempty
  exact ⟨(1 - t) • u + t • v, ⟨u, v⟩, ⟨hu, hv⟩, rfl⟩

/-- M_t 作为非空紧集。 -/
noncomputable def mt (A B : K E) (t : ℝ) : K E :=
  ⟨mtSet A B t, mtSet_compact A B t, mtSet_nonempty A B t⟩

theorem mt_zero (A B : K E) : mt A B 0 = A := by
  apply K.ext; ext x
  constructor
  · rintro ⟨⟨u, v⟩, ⟨hu, -⟩, rfl⟩; simpa using hu
  · intro hx
    obtain ⟨v, hv⟩ := B.nonempty
    exact ⟨⟨x, v⟩, ⟨hx, hv⟩, by simp⟩

theorem mt_one (A B : K E) : mt A B 1 = B := by
  apply K.ext; ext x
  constructor
  · rintro ⟨⟨u, v⟩, ⟨-, hv⟩, rfl⟩; simpa using hv
  · intro hx
    obtain ⟨u, hu⟩ := A.nonempty
    exact ⟨⟨u, x⟩, ⟨hu, hx⟩, by simp⟩

theorem mt_estimate_fwd (A B : K E) (hB : Convex ℝ (B : Set E))
    {s t : ℝ} (hs : s ∈ Icc 0 1) (ht : t ∈ Icc 0 1) (hst : s ≤ t) :
    directedDist (mt A B s) (mt A B t) ≤ (t - s) * directedDist A B := by
  apply directed_le_of_exists
  rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
  by_cases ht0 : t = 0
  · have hs0 : s = 0 := le_antisymm (ht0 ▸ hst) hs.1
    refine ⟨(1 - s) • u + s • v, ⟨⟨u, v⟩, ⟨hu, hv⟩, by simp [hs0, ht0]⟩, ?_⟩
    rw [hs0, ht0]; simp [directedDist_nonneg]
  · obtain ⟨v', hv', hvd⟩ := B.isCompact.exists_infDist_eq_dist B.nonempty u
    -- y = (1-t)u + t·w，w 为 v,v' 的凸组合
    set w := (s / t) • v + ((t - s) / t) • v' with hw
    have hwB : w ∈ B := by
      apply hB hv hv'
      · exact div_nonneg hs.1 ht.1
      · exact div_nonneg (by linarith) ht.1
      · rw [← add_div, show s + (t - s) = t by ring, div_self ht0]
    refine ⟨(1 - t) • u + t • w, ⟨⟨u, w⟩, ⟨hu, hwB⟩, rfl⟩, ?_⟩
    have htw : t • w = s • v + (t - s) • v' := by
      rw [hw, smul_add, smul_smul, smul_smul, mul_div_cancel₀ s ht0,
        mul_div_cancel₀ (t - s) ht0]
    have hdiff : (1 - s) • u + s • v - ((1 - t) • u + t • w) = (t - s) • (u - v') := by
      rw [htw]; module
    rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by linarith : (0:ℝ) ≤ t - s), ← dist_eq_norm]
    calc (t - s) * dist u v' = (t - s) * infDist u (B : Set E) := by rw [hvd]
      _ ≤ (t - s) * directedDist A B :=
          mul_le_mul_of_nonneg_left (infDist_le_directed hu) (by linarith)

theorem mt_estimate_rev (A B : K E) (hA : Convex ℝ (A : Set E))
    {s t : ℝ} (hs : s ∈ Icc 0 1) (ht : t ∈ Icc 0 1) (hst : s ≤ t) :
    directedDist (mt A B t) (mt A B s) ≤ (t - s) * directedDist B A := by
  apply directed_le_of_exists
  rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
  by_cases hs1 : s = 1
  · have ht1 : t = 1 := le_antisymm ht.2 (hs1 ▸ hst)
    refine ⟨(1 - t) • u + t • v, ⟨⟨u, v⟩, ⟨hu, hv⟩, by simp [hs1, ht1]⟩, ?_⟩
    rw [hs1, ht1]; simp [directedDist_nonneg]
  · have h1s : (0:ℝ) < 1 - s := by
      have : s < 1 := lt_of_le_of_ne hs.2 hs1
      linarith
    obtain ⟨u', hu', hud⟩ := A.isCompact.exists_infDist_eq_dist A.nonempty v
    set w := ((1 - t) / (1 - s)) • u + ((t - s) / (1 - s)) • u' with hw
    have hwA : w ∈ A := by
      apply hA hu hu'
      · exact div_nonneg (by linarith [ht.2]) h1s.le
      · exact div_nonneg (by linarith) h1s.le
      · rw [← add_div, show (1 - t) + (t - s) = 1 - s by ring,
          div_self (ne_of_gt h1s)]
    refine ⟨(1 - s) • w + s • v, ⟨⟨w, v⟩, ⟨hwA, hv⟩, rfl⟩, ?_⟩
    have hsw : (1 - s) • w = (1 - t) • u + (t - s) • u' := by
      rw [hw, smul_add, smul_smul, smul_smul,
        mul_div_cancel₀ (1 - t) (ne_of_gt h1s),
        mul_div_cancel₀ (t - s) (ne_of_gt h1s)]
    have hdiff : (1 - t) • u + t • v - ((1 - s) • w + s • v) =
        (t - s) • (v - u') := by
      rw [hsw]; module
    rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by linarith : (0:ℝ) ≤ t - s), ← dist_eq_norm]
    calc (t - s) * dist v u' = (t - s) * infDist v (A : Set E) := by rw [hud]
      _ ≤ (t - s) * directedDist B A :=
          mul_le_mul_of_nonneg_left (infDist_le_directed hv) (by linarith)

/-- §4 主公式：两向精确距离与 H(M_s,M_t) = |t−s|·H(A,B)（s≤t）。 -/
theorem mt_directed (A B : K E) (hA : Convex ℝ (A : Set E))
    (hB : Convex ℝ (B : Set E)) {s t : ℝ} (hs : s ∈ Icc 0 1) (ht : t ∈ Icc 0 1)
    (hst : s ≤ t) :
    directedDist (mt A B s) (mt A B t) = (t - s) * directedDist A B ∧
    directedDist (mt A B t) (mt A B s) = (t - s) * directedDist B A ∧
    symmDist (mt A B s) (mt A B t) = (t - s) * symmDist A B := by
  have h0 : (0:ℝ) ∈ Icc 0 1 := by norm_num
  have h1 : (1:ℝ) ∈ Icc 0 1 := by norm_num
  -- 前向
  have ef1 := mt_estimate_fwd A B hB h0 hs hs.1
  have ef2 := mt_estimate_fwd A B hB ht h1 ht.2
  rw [mt_zero] at ef1; rw [mt_one] at ef2
  simp only [sub_zero, sub_self] at ef1 ef2
  have tf1 := directed_triangle A (mt A B s) B
  have tf2 := directed_triangle (mt A B s) (mt A B t) B
  have hfwd : directedDist (mt A B s) (mt A B t) = (t - s) * directedDist A B :=
    le_antisymm (mt_estimate_fwd A B hB hs ht hst) (by linarith)
  -- 反向
  have er1 := mt_estimate_rev A B hA h0 hs hs.1
  have er2 := mt_estimate_rev A B hA ht h1 ht.2
  rw [mt_zero] at er1; rw [mt_one] at er2
  simp only [sub_zero, sub_self] at er1 er2
  have tr1 := directed_triangle B (mt A B t) A
  have tr2 := directed_triangle (mt A B t) (mt A B s) A
  have hrev : directedDist (mt A B t) (mt A B s) = (t - s) * directedDist B A :=
    le_antisymm (mt_estimate_rev A B hA hs ht hst) (by linarith)
  refine ⟨hfwd, hrev, ?_⟩
  unfold symmDist
  rw [hfwd, hrev, mul_max_of_nonneg _ _ (by linarith : (0:ℝ) ≤ t - s)]

end LeftHausdorff
