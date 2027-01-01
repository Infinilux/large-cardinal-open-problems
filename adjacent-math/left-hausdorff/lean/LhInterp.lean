/-
整题形式化（§3）：原文 adjacent-math/left-hausdorff/paper/IsometriesAndDirectedGeodesics.md §3。

覆盖：ProperSpace + 测地空间（Mathlib 无测地类，自建最弱类 LhGeodesic：
任意两点有常速最短段；实赋范空间为实例）中，
- K_t = N_{tD}(A) ∩ N_{(1-t)a}(B) 紧非空、端点 A/B、
  h(K_s,K_t) = (t-s)·h(A,B)（kt_directed）；
- a=0 时嵌套 A ⊆ K_t ⊆ B（kt_nested_of_zero）；
- a ≥ h(B,A) 时测地族 C_t（紧性经 Arzelà–Ascoli）端点 A/B、
  前向等速且 H(C_s,C_t) = (t-s)·a（ct_directed），即 H 连续。
原文「对称 Hausdorff 下 K_t 可跳变」的两点集例子是说明性注记，
其数值核心（零速插值必嵌套）即 kt_nested_of_zero。
-/
import LeftHausdorffGroup
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic.Module
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

namespace LeftHausdorff
open Set Metric
open scoped BoundedContinuousFunction

variable {X : Type*} [MetricSpace X]

/-- 对称化距离 H = max(h(A,B), h(B,A))。 -/
noncomputable def symmDist (A B : K X) : ℝ := max (directedDist A B) (directedDist B A)

theorem directedDist_nonneg (A B : K X) : 0 ≤ directedDist A B := by
  obtain ⟨a, ha, h, -⟩ := directed_maximum A B
  rw [h]; exact infDist_nonneg

theorem infDist_le_directed {A B : K X} {x : X} (hx : x ∈ A) :
    infDist x (B : Set X) ≤ directedDist A B := by
  obtain ⟨a, -, h, hm⟩ := directed_maximum A B
  rw [h]; exact hm x hx

theorem directed_le_of_forall {A B : K X} {r : ℝ}
    (h : ∀ x ∈ A, infDist x (B : Set X) ≤ r) : directedDist A B ≤ r := by
  obtain ⟨a, ha, he, -⟩ := directed_maximum A B
  rw [he]; exact h a ha

theorem directed_le_of_exists {A B : K X} {r : ℝ}
    (h : ∀ x ∈ A, ∃ y ∈ B, dist x y ≤ r) : directedDist A B ≤ r :=
  directed_le_of_forall fun x hx => by
    obtain ⟨y, hy, hd⟩ := h x hx
    exact le_trans (infDist_le_dist_of_mem hy) hd

theorem directed_triangle (A B C : K X) :
    directedDist A C ≤ directedDist A B + directedDist B C := by
  apply directed_le_of_forall
  intro x hx
  obtain ⟨b, hb, hbd⟩ := B.isCompact.exists_infDist_eq_dist B.nonempty x
  obtain ⟨c, hc, hcd⟩ := C.isCompact.exists_infDist_eq_dist C.nonempty b
  calc infDist x (C : Set X) ≤ dist x c := infDist_le_dist_of_mem hc
    _ ≤ dist x b + dist b c := dist_triangle _ _ _
    _ = infDist x (B : Set X) + infDist b (C : Set X) := by rw [hbd, hcd]
    _ ≤ directedDist A B + directedDist B C :=
        add_le_add (infDist_le_directed hx) (infDist_le_directed hb)

/-- 测地空间（Mathlib 无此类，自建最弱形式）：任意两点间有常速最短段。
实赋范空间是实例（见下），故参数有真实实现。 -/
class LhGeodesic (X : Type*) [MetricSpace X] : Prop where
  exists_seg : ∀ x y : X, ∃ γ : ℝ → X, γ 0 = x ∧ γ 1 = y ∧
    ∀ s t : ℝ, s ∈ Icc 0 1 → t ∈ Icc 0 1 → dist (γ s) (γ t) = |s - t| * dist x y

instance {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] : LhGeodesic E where
  exists_seg x y := ⟨fun t => (1 - t) • x + t • y, by simp, by simp, by
    intro s t _ _
    have : (1 - s) • x + s • y - ((1 - t) • x + t • y) = (t - s) • (x - y) := by
      module
    rw [dist_eq_norm, dist_eq_norm, this, norm_smul, Real.norm_eq_abs, abs_sub_comm t s]⟩

variable [ProperSpace X] [LhGeodesic X]

/-- 闭 r 邻域 N_r(A)。 -/
def nbhd (A : K X) (r : ℝ) : Set X := {x | infDist x (A : Set X) ≤ r}

theorem nbhd_closed (A : K X) (r : ℝ) : IsClosed (nbhd A r) :=
  isClosed_le (continuous_infDist_pt _) continuous_const

theorem nbhd_compact (A : K X) (r : ℝ) : IsCompact (nbhd A r) := by
  apply IsCompact.of_isClosed_subset (A.isCompact.cthickening (r := |r|)) (nbhd_closed A r)
  intro x hx
  rw [Metric.mem_cthickening_iff]
  exact (ENNReal.le_ofReal_iff_toReal_le (Metric.infEDist_ne_top A.nonempty)
    (abs_nonneg r)).mpr (le_trans hx (le_abs_self r))


/-- 原文 §3 的 K_t 集合（t∈[0,1] 时为紧集，见 kt）。 -/
noncomputable def ktSet (A B : K X) (t : ℝ) : Set X :=
  nbhd A (t * max (directedDist A B) (directedDist B A)) ∩
    nbhd B ((1 - t) * directedDist A B)

theorem ktSet_compact (A B : K X) (t : ℝ) : IsCompact (ktSet A B t) :=
  (nbhd_compact A _).inter_right (nbhd_closed B _)

theorem ktSet_nonempty (A B : K X) {t : ℝ} (ht : t ∈ Icc 0 1) :
    (ktSet A B t).Nonempty := by
  obtain ⟨x, hx⟩ := A.nonempty
  obtain ⟨b, hb, hbd⟩ := B.isCompact.exists_infDist_eq_dist B.nonempty x
  obtain ⟨γ, hγ0, hγ1, hγ⟩ := LhGeodesic.exists_seg x b
  refine ⟨γ t, ?_, ?_⟩
  · have h1 : dist (γ t) x = t * dist x b := by
      have := hγ t 0 ht (by norm_num)
      rwa [hγ0, sub_zero, abs_of_nonneg ht.1] at this
    calc infDist (γ t) (A : Set X) ≤ dist (γ t) x := infDist_le_dist_of_mem hx
      _ = t * infDist x (B : Set X) := by rw [h1, hbd]
      _ ≤ t * directedDist A B :=
          mul_le_mul_of_nonneg_left (infDist_le_directed hx) ht.1
      _ ≤ t * max (directedDist A B) (directedDist B A) :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) ht.1
  · have h1 : dist (γ t) b = (1 - t) * dist x b := by
      have := hγ t 1 ht (by norm_num)
      rw [hγ1] at this
      have habs : |t - 1| = 1 - t := by
        rw [abs_of_nonpos (by linarith [ht.2])]; ring
      rwa [habs] at this
    calc infDist (γ t) (B : Set X) ≤ dist (γ t) b := infDist_le_dist_of_mem hb
      _ = (1 - t) * infDist x (B : Set X) := by rw [h1, hbd]
      _ ≤ (1 - t) * directedDist A B :=
          mul_le_mul_of_nonneg_left (infDist_le_directed hx) (by linarith [ht.2])

/-- K_t 作为非空紧集。 -/
noncomputable def kt (A B : K X) {t : ℝ} (ht : t ∈ Icc 0 1) : K X :=
  ⟨ktSet A B t, ktSet_compact A B t, ktSet_nonempty A B ht⟩

theorem mem_ktSet {A B : K X} {t : ℝ} {x : X} :
    x ∈ ktSet A B t ↔ infDist x (A : Set X) ≤
      t * max (directedDist A B) (directedDist B A) ∧
      infDist x (B : Set X) ≤ (1 - t) * directedDist A B := Iff.rfl

theorem kt_zero (A B : K X) : kt A B (by norm_num : (0:ℝ) ∈ Icc 0 1) = A := by
  apply K.ext; ext x
  constructor
  · intro hx
    have h := (mem_ktSet.mp hx).1
    simp only [zero_mul] at h
    have : x ∈ closure (A : Set X) := (mem_closure_iff_infDist_zero A.nonempty).mpr
      (le_antisymm h infDist_nonneg)
    rwa [A.isCompact.isClosed.closure_eq] at this
  · intro hx
    refine mem_ktSet.mpr ⟨?_, ?_⟩
    · simp [infDist_zero_of_mem hx]
    · simp only [sub_zero, one_mul]
      exact infDist_le_directed hx

theorem kt_one (A B : K X) : kt A B (by norm_num : (1:ℝ) ∈ Icc 0 1) = B := by
  apply K.ext; ext x
  constructor
  · intro hx
    have h := (mem_ktSet.mp hx).2
    simp only [sub_self, zero_mul] at h
    have : x ∈ closure (B : Set X) := (mem_closure_iff_infDist_zero B.nonempty).mpr
      (le_antisymm h infDist_nonneg)
    rwa [B.isCompact.isClosed.closure_eq] at this
  · intro hx
    refine mem_ktSet.mpr ⟨?_, ?_⟩
    · simp only [one_mul]
      exact le_trans (infDist_le_directed hx) (le_max_right _ _)
    · simp [infDist_zero_of_mem hx]

theorem kt_estimate (A B : K X) {s t : ℝ} (hs : s ∈ Icc 0 1) (ht : t ∈ Icc 0 1)
    (hst : s ≤ t) :
    directedDist (kt A B hs) (kt A B ht) ≤ (t - s) * directedDist A B := by
  set a := directedDist A B with ha
  set D := max a (directedDist B A) with hD
  have ha0 : 0 ≤ a := directedDist_nonneg A B
  apply directed_le_of_exists
  intro x hx
  obtain ⟨hxA, hxB⟩ := mem_ktSet.mp hx
  obtain ⟨b, hb, hbd⟩ := B.isCompact.exists_infDist_eq_dist B.nonempty x
  obtain ⟨γ, hγ0, hγ1, hγ⟩ := LhGeodesic.exists_seg x b
  -- 沿测地向 b 移动 min((t-s)a, d(x,b))
  by_cases hd : dist x b = 0
  · refine ⟨x, ?_, by rw [dist_self]; exact mul_nonneg (by linarith) ha0⟩
    constructor
    · exact le_trans hxA (mul_le_mul_of_nonneg_right hst
        (le_trans ha0 (le_max_left _ _)))
    · show infDist x (B : Set X) ≤ (1 - t) * directedDist A B
      have h0 : infDist x (B : Set X) = 0 := by rw [hbd, hd]
      rw [h0]; exact mul_nonneg (by linarith [ht.2]) ha0
  · have hdpos : 0 < dist x b := lt_of_le_of_ne dist_nonneg (Ne.symm hd)
    set u := min ((t - s) * a) (dist x b) / dist x b with hu
    have hu0 : 0 ≤ u := div_nonneg (le_min (by positivity) dist_nonneg) dist_nonneg
    have hu1 : u ≤ 1 := by
      rw [hu, div_le_one hdpos]; exact min_le_right _ _
    have hdist : dist x (γ u) = min ((t - s) * a) (dist x b) := by
      have h := hγ 0 u (by norm_num) ⟨hu0, hu1⟩
      rw [hγ0, zero_sub, abs_neg, abs_of_nonneg hu0, hu,
        div_mul_cancel₀ _ (ne_of_gt hdpos)] at h
      exact h
    refine ⟨γ u, ⟨?_, ?_⟩, le_trans (le_of_eq hdist) (min_le_left _ _)⟩
    · -- d(y,A) ≤ sD + (t-s)a ≤ tD
      obtain ⟨y₀, hy₀, hyd⟩ := A.isCompact.exists_infDist_eq_dist A.nonempty x
      calc infDist (γ u) (A : Set X) ≤ dist (γ u) y₀ := infDist_le_dist_of_mem hy₀
        _ ≤ dist (γ u) x + dist x y₀ := dist_triangle _ _ _
        _ = dist x (γ u) + infDist x (A : Set X) := by rw [dist_comm (γ u) x, hyd]
        _ ≤ (t - s) * a + s * D :=
            add_le_add (le_trans (le_of_eq hdist) (min_le_left _ _)) hxA
        _ ≤ t * D := by
            have h1 : (t - s) * a ≤ (t - s) * D :=
              mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith)
            linarith
    · -- d(y,B) ≤ (1-t)a
      have hdistb : dist (γ u) b = dist x b - min ((t - s) * a) (dist x b) := by
        have h := hγ u 1 ⟨hu0, hu1⟩ (by norm_num)
        rw [hγ1] at h
        have habs : |u - 1| = 1 - u := by
          rw [abs_of_nonpos (by linarith)]; ring
        rw [habs, hu] at h
        rw [h]; field_simp
      calc infDist (γ u) (B : Set X) ≤ dist (γ u) b := infDist_le_dist_of_mem hb
        _ ≤ (1 - t) * a := by
            rw [hdistb]
            have h1 : dist x b ≤ (1 - s) * a := by rw [← hbd]; exact hxB
            rcases le_total ((t - s) * a) (dist x b) with h2 | h2
            · rw [min_eq_left h2]; linarith
            · rw [min_eq_right h2]
              have : (0:ℝ) ≤ (1 - t) * a := mul_nonneg (by linarith [ht.2]) ha0
              linarith

/-- §3 主公式：h(K_s,K_t) = (t−s)·h(A,B)（s≤t）。 -/
theorem kt_directed (A B : K X) {s t : ℝ} (hs : s ∈ Icc 0 1) (ht : t ∈ Icc 0 1)
    (hst : s ≤ t) :
    directedDist (kt A B hs) (kt A B ht) = (t - s) * directedDist A B := by
  apply le_antisymm (kt_estimate A B hs ht hst)
  have h0 : (0:ℝ) ∈ Icc 0 1 := by norm_num
  have h1 : (1:ℝ) ∈ Icc 0 1 := by norm_num
  have e1 := kt_estimate A B h0 hs hs.1
  have e2 := kt_estimate A B ht h1 ht.2
  rw [kt_zero] at e1
  rw [kt_one] at e2
  simp only [sub_zero, sub_self] at e1 e2
  have tri1 := directed_triangle A (kt A B hs) B
  have tri2 := directed_triangle (kt A B hs) (kt A B ht) B
  linarith

/-- a=0 时插值嵌套：A ⊆ K_t ⊆ B。 -/
theorem kt_nested_of_zero (A B : K X) {t : ℝ} (ht : t ∈ Icc 0 1)
    (h : directedDist A B = 0) :
    (A : Set X) ⊆ ktSet A B t ∧ ktSet A B t ⊆ (B : Set X) := by
  constructor
  · intro x hx
    refine mem_ktSet.mpr ⟨?_, ?_⟩
    · rw [infDist_zero_of_mem hx]
      exact mul_nonneg ht.1 (le_max_of_le_left (directedDist_nonneg A B))
    · rw [h, mul_zero]
      exact le_trans (infDist_le_directed hx) (le_of_eq h)
  · intro x hx
    have h2 := (mem_ktSet.mp hx).2
    rw [h, mul_zero] at h2
    have : x ∈ closure (B : Set X) := (mem_closure_iff_infDist_zero B.nonempty).mpr
      (le_antisymm h2 infDist_nonneg)
    rwa [B.isCompact.isClosed.closure_eq] at this


/-- §3 后半：常速测地族。γ 为 [0,1] 上常速段，端点在 A、B，长度 ≤ h(A,B)。 -/
def segSet (A B : K X) : Set ((Icc (0:ℝ) 1) →ᵇ X) :=
  {γ | γ ⟨0, by norm_num⟩ ∈ A ∧ γ ⟨1, by norm_num⟩ ∈ B ∧
    dist (γ ⟨0, by norm_num⟩) (γ ⟨1, by norm_num⟩) ≤ directedDist A B ∧
    ∀ s t : Icc (0:ℝ) 1, dist (γ s) (γ t) =
      |(s:ℝ) - t| * dist (γ ⟨0, by norm_num⟩) (γ ⟨1, by norm_num⟩)}

/-- 由测地段造 segSet 成员（端点指定）。 -/
theorem exists_segSet (A B : K X) {x : X} (hx : x ∈ A)
    {y : X} (hy : y ∈ B) (hxy : dist x y ≤ directedDist A B) :
    ∃ γ ∈ segSet A B, γ ⟨0, by norm_num⟩ = x ∧ γ ⟨1, by norm_num⟩ = y := by
  obtain ⟨γ, hγ0, hγ1, hγ⟩ := LhGeodesic.exists_seg x y
  have hcont : Continuous (fun s : Icc (0:ℝ) 1 => γ (s:ℝ)) := by
    apply LipschitzWith.continuous (K := ⟨dist x y, dist_nonneg⟩)
    apply LipschitzWith.of_dist_le_mul
    intro s t
    rw [hγ s t s.2 t.2, Subtype.dist_eq, Real.dist_eq]
    show |(s:ℝ) - t| * dist x y ≤ dist x y * |(s:ℝ) - t|
    rw [mul_comm]
  refine ⟨BoundedContinuousFunction.mkOfCompact ⟨fun s => γ (s:ℝ), hcont⟩,
    ⟨?_, ?_, ?_, ?_⟩, hγ0, hγ1⟩
  · show γ 0 ∈ A; rw [hγ0]; exact hx
  · show γ 1 ∈ B; rw [hγ1]; exact hy
  · show dist (γ 0) (γ 1) ≤ directedDist A B
    rw [hγ0, hγ1]; exact hxy
  · intro s t
    show dist (γ s) (γ t) = |(s:ℝ) - t| * dist (γ 0) (γ 1)
    rw [hγ0, hγ1]; exact hγ s t s.2 t.2

theorem segSet_closed (A B : K X) : IsClosed (segSet A B) := by
  have heval : ∀ s : Icc (0:ℝ) 1,
      Continuous (fun γ : (Icc (0:ℝ) 1) →ᵇ X => γ s) := fun s =>
    LipschitzWith.continuous (K := 1) (fun γ δ => by
      rw [edist_dist, edist_dist]
      simpa using ENNReal.ofReal_le_ofReal
        (BoundedContinuousFunction.dist_coe_le_dist s (f := γ) (g := δ)))
  have h1 : IsClosed {γ : (Icc (0:ℝ) 1) →ᵇ X | γ ⟨0, by norm_num⟩ ∈ A} :=
    A.isCompact.isClosed.preimage (heval _)
  have h2 : IsClosed {γ : (Icc (0:ℝ) 1) →ᵇ X | γ ⟨1, by norm_num⟩ ∈ B} :=
    B.isCompact.isClosed.preimage (heval _)
  have h3 : IsClosed {γ : (Icc (0:ℝ) 1) →ᵇ X |
      dist (γ ⟨0, by norm_num⟩) (γ ⟨1, by norm_num⟩) ≤ directedDist A B} :=
    isClosed_le ((heval _).dist (heval _)) continuous_const
  have h4 : ∀ s t : Icc (0:ℝ) 1, IsClosed {γ : (Icc (0:ℝ) 1) →ᵇ X |
      dist (γ s) (γ t) = |(s:ℝ) - t| *
        dist (γ ⟨0, by norm_num⟩) (γ ⟨1, by norm_num⟩)} := fun s t =>
    isClosed_eq ((heval s).dist (heval t))
      (continuous_const.mul ((heval _).dist (heval _)))
  have : segSet A B = {γ | γ ⟨0, by norm_num⟩ ∈ A} ∩
      {γ | γ ⟨1, by norm_num⟩ ∈ B} ∩
      {γ | dist (γ ⟨0, by norm_num⟩) (γ ⟨1, by norm_num⟩) ≤ directedDist A B} ∩
      ⋂ s : Icc (0:ℝ) 1, ⋂ t : Icc (0:ℝ) 1, {γ | dist (γ s) (γ t) = |(s:ℝ) - t| *
        dist (γ ⟨0, by norm_num⟩) (γ ⟨1, by norm_num⟩)} := by
    ext γ; simp only [segSet, mem_setOf_eq, mem_inter_iff, mem_iInter]; tauto
  rw [this]
  exact ((h1.inter h2).inter h3).inter
    (isClosed_iInter fun s => isClosed_iInter fun t => h4 s t)

theorem segSet_compact (A B : K X) : IsCompact (segSet A B) := by
  obtain ⟨x₀, hx₀⟩ := A.nonempty
  set a := directedDist A B with ha
  have ha0 : 0 ≤ a := directedDist_nonneg A B
  -- 值域落在紧球内：γ s 离 γ 0 ≤ a，γ 0 ∈ A
  apply BoundedContinuousFunction.arzela_ascoli₂
    (closedBall x₀ (Metric.diam (A : Set X) + a + 1))
    (isCompact_closedBall _ _) (segSet A B) (segSet_closed A B)
  · intro γ s hγ
    obtain ⟨hγA, -, hγlen, hγseg⟩ := hγ
    rw [mem_closedBall]
    calc dist (γ s) x₀ ≤ dist (γ s) (γ ⟨0, by norm_num⟩) +
          dist (γ ⟨0, by norm_num⟩) x₀ := dist_triangle _ _ _
      _ ≤ a + Metric.diam (A : Set X) := by
          apply add_le_add
          · rw [hγseg s ⟨0, by norm_num⟩]
            have h1 : |(s:ℝ) - 0| ≤ 1 := by
              rw [sub_zero, abs_of_nonneg s.2.1]; exact s.2.2
            calc |(s:ℝ) - 0| * dist (γ ⟨0, by norm_num⟩) (γ ⟨1, by norm_num⟩)
                ≤ 1 * a := by
                  apply mul_le_mul h1 hγlen dist_nonneg zero_le_one
              _ = a := one_mul a
          · exact Metric.dist_le_diam_of_mem A.isCompact.isBounded hγA hx₀
      _ ≤ Metric.diam (A : Set X) + a + 1 := by linarith
  · -- 等度连续：共同 modulus a·r
    apply Metric.equicontinuous_of_continuity_modulus (fun r => a * r)
    · simpa using (continuous_id.const_mul a).tendsto 0
    · intro s t γ
      obtain ⟨-, -, hγlen, hγseg⟩ := γ.2
      rw [hγseg s t]
      have hdist : dist s t = |(s:ℝ) - t| := by
        rw [Subtype.dist_eq, Real.dist_eq]
      rw [hdist, mul_comm a]
      exact mul_le_mul_of_nonneg_left hγlen (abs_nonneg _)


/-- C_t 集合：测地族在 t 处的值。 -/
def ctSet (A B : K X) {t : ℝ} (ht : t ∈ Icc 0 1) : Set X :=
  (fun γ : (Icc (0:ℝ) 1) →ᵇ X => γ ⟨t, ht⟩) '' segSet A B

theorem ctSet_compact (A B : K X) {t : ℝ} (ht : t ∈ Icc 0 1) :
    IsCompact (ctSet A B ht) := by
  apply IsCompact.image (segSet_compact A B)
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro γ δ
  simpa using BoundedContinuousFunction.dist_coe_le_dist ⟨t, ht⟩ (f := γ) (g := δ)

theorem ctSet_nonempty (A B : K X) {t : ℝ} (ht : t ∈ Icc 0 1) :
    (ctSet A B ht).Nonempty := by
  obtain ⟨x, hx⟩ := A.nonempty
  obtain ⟨b, hb, hbd⟩ := B.isCompact.exists_infDist_eq_dist B.nonempty x
  obtain ⟨γ, hγ, -, -⟩ := exists_segSet A B hx hb (by
    rw [← hbd]; exact infDist_le_directed hx)
  exact ⟨γ ⟨t, ht⟩, γ, hγ, rfl⟩

/-- C_t 作为非空紧集（a ≥ h(B,A) 时端点正确，见 ct_zero/ct_one）。 -/
noncomputable def ct (A B : K X) {t : ℝ} (ht : t ∈ Icc 0 1) : K X :=
  ⟨ctSet A B ht, ctSet_compact A B ht, ctSet_nonempty A B ht⟩

theorem ct_zero (A B : K X) : ct A B (by norm_num : (0:ℝ) ∈ Icc 0 1) = A := by
  apply K.ext; ext x
  constructor
  · rintro ⟨γ, hγ, rfl⟩; exact hγ.1
  · intro hx
    obtain ⟨b, hb, hbd⟩ := B.isCompact.exists_infDist_eq_dist B.nonempty x
    obtain ⟨γ, hγ, hγ0, -⟩ := exists_segSet A B hx hb (by
      rw [← hbd]; exact infDist_le_directed hx)
    exact ⟨γ, hγ, hγ0⟩

theorem ct_one (A B : K X) (h : directedDist B A ≤ directedDist A B) :
    ct A B (by norm_num : (1:ℝ) ∈ Icc 0 1) = B := by
  apply K.ext; ext x
  constructor
  · rintro ⟨γ, hγ, rfl⟩; exact hγ.2.1
  · intro hx
    obtain ⟨y, hy, hyd⟩ := A.isCompact.exists_infDist_eq_dist A.nonempty x
    obtain ⟨γ, hγ, -, hγ1⟩ := exists_segSet A B hy hx (by
      rw [dist_comm, ← hyd]
      exact le_trans (infDist_le_directed hx) h)
    exact ⟨γ, hγ, hγ1⟩

theorem ct_estimate (A B : K X) {s t : ℝ} (hs : s ∈ Icc 0 1) (ht : t ∈ Icc 0 1) :
    directedDist (ct A B hs) (ct A B ht) ≤ |t - s| * directedDist A B := by
  apply directed_le_of_exists
  rintro _ ⟨γ, hγ, rfl⟩
  refine ⟨γ ⟨t, ht⟩, ⟨γ, hγ, rfl⟩, ?_⟩
  rw [hγ.2.2.2 ⟨s, hs⟩ ⟨t, ht⟩]
  have : |(s:ℝ) - t| = |t - s| := abs_sub_comm _ _
  rw [this]
  exact mul_le_mul_of_nonneg_left hγ.2.2.1 (abs_nonneg _)

/-- §3 后半主结论：a ≥ h(B,A) 时 C_t 前向等速且 H 连续
（H(C_s,C_t) = |t−s|·a）。 -/
theorem ct_directed (A B : K X) (h : directedDist B A ≤ directedDist A B)
    {s t : ℝ} (hs : s ∈ Icc 0 1) (ht : t ∈ Icc 0 1) (hst : s ≤ t) :
    directedDist (ct A B hs) (ct A B ht) = (t - s) * directedDist A B ∧
    symmDist (ct A B hs) (ct A B ht) = (t - s) * directedDist A B := by
  have h0 : (0:ℝ) ∈ Icc 0 1 := by norm_num
  have h1 : (1:ℝ) ∈ Icc 0 1 := by norm_num
  have e1 := ct_estimate A B h0 hs
  have e2 := ct_estimate A B ht h1
  rw [ct_zero] at e1
  rw [ct_one A B h] at e2
  have tri1 := directed_triangle A (ct A B hs) B
  have tri2 := directed_triangle (ct A B hs) (ct A B ht) B
  have habs1 : |(s:ℝ) - 0| = s := by rw [sub_zero, abs_of_nonneg hs.1]
  have habs2 : |(1:ℝ) - t| = 1 - t := by
    rw [abs_of_nonneg (by linarith [ht.2])]
  rw [habs1] at e1
  rw [habs2] at e2
  have hle := ct_estimate A B hs ht
  rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ t - s)] at hle
  have hge : (t - s) * directedDist A B ≤ directedDist (ct A B hs) (ct A B ht) := by
    linarith
  refine ⟨le_antisymm hle hge, ?_⟩
  unfold symmDist
  have hrev := ct_estimate A B ht hs
  rw [abs_sub_comm] at hrev
  rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ t - s)] at hrev
  rw [le_antisymm hle hge]
  exact max_eq_left hrev

end LeftHausdorff
