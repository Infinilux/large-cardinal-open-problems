/-
  C₄ 障碍的 Dowker 面结构（原文 CycleObstructionAndPersistenceBound.md §1）。

  原文路线：G = C₄、边长 1，顶点集即度量空间，landmark 与见证都取全体顶点。
  r < 1 时无两不同 landmark 有公共见证；1 ≤ r < 2 时每个半径 r 球恰三顶点、
  每条三元组都是这样的球，Dowker 复形为四面体边界；r ≥ 2 时为全单形。
  本文件形式化这三段的面结构，并把 1 ≤ r < 2 的几何实现（支撑为单形的
  重心坐标点集）经自重心出发的径向投影同胚到球面
  {y : ∑ y = 0, ∑ y² = 1}，即同伦等价于 S²。

  未做：H₁ = 0 与持续同调条形码的结论（原文由面结构引用标准同调）、
  Rips 复形的条形、§2 的环基界、另一篇的同伦判据与权重稳定性。
-/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Homotopy.Equiv
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.Lattice
import Mathlib.Tactic

open Finset

namespace Mgd

/-- C₄ 顶点集 ZMod 4 上的最短路距离：自身 0、相邻 1、对径点 2。 -/
def mgd_d (x y : ZMod 4) : ℕ :=
  if x = y then 0 else if x + 1 = y ∨ y + 1 = x then 1 else 2

/-- Dowker 单形：存在公共见证 w 使每点 l ∈ σ 有 d(w, l) ≤ r。 -/
def mgd_simp (r : ℝ) (σ : Finset (ZMod 4)) : Prop :=
  ∃ w, ∀ l ∈ σ, (mgd_d w l : ℝ) ≤ r

/-- 距离为 2 当且仅当对径。 -/
theorem mgd_d_eq_two {x y : ZMod 4} : mgd_d x y = 2 ↔ y = x + 2 := by
  revert x y; decide

/-- 非对径点距离至多 1。 -/
theorem mgd_d_le_one {x y : ZMod 4} (h : y ≠ x + 2) : mgd_d x y ≤ 1 := by
  revert x y; decide +kernel

/-- 不同点距离至少 1。 -/
theorem mgd_d_pos {x y : ZMod 4} (h : x ≠ y) : 1 ≤ mgd_d x y := by
  revert x y; decide +kernel

/-- 距离至多 2。 -/
theorem mgd_d_le_two (x y : ZMod 4) : mgd_d x y ≤ 2 := by
  revert x y; decide

/-- r < 1（且 r ≥ 0）：单形至多一个顶点。 -/
theorem mgd_simp_card_le_one {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) {σ : Finset (ZMod 4)} :
    mgd_simp r σ ↔ σ.card ≤ 1 := by
  constructor
  · rintro ⟨w, hw⟩
    by_contra h
    push Not at h
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h
    have e1 : a = w := by
      by_contra hne
      have hd := mgd_d_pos (x := w) (y := a) (Ne.symm hne)
      have hw' := hw a ha
      have h1 : (1 : ℝ) ≤ mgd_d w a := by exact_mod_cast hd
      linarith
    have e2 : b = w := by
      by_contra hne
      have hd := mgd_d_pos (x := w) (y := b) (Ne.symm hne)
      have hw' := hw b hb
      have h1 : (1 : ℝ) ≤ mgd_d w b := by exact_mod_cast hd
      linarith
    exact hab (e1.trans e2.symm)
  · intro h
    have h' := Finset.card_le_one.mp h
    rcases Finset.eq_empty_or_nonempty σ with rfl | ⟨a, ha⟩
    · exact ⟨0, by simp⟩
    · refine ⟨a, fun l hl => ?_⟩
      have e : l = a := h' l hl a ha
      subst e
      simp [mgd_d, hr0]

/-- 1 ≤ r < 2：单形恰为非全集的面，即四面体边界的面。 -/
theorem mgd_simp_iff_ne_univ {r : ℝ} (hr1 : 1 ≤ r) (hr2 : r < 2) {σ : Finset (ZMod 4)} :
    mgd_simp r σ ↔ σ ≠ Finset.univ := by
  constructor
  · rintro ⟨w, hw⟩ rfl
    have h := hw (w + 2) (Finset.mem_univ _)
    rw [mgd_d_eq_two.mpr rfl] at h
    norm_num at h; linarith
  · intro h
    obtain ⟨a, ha⟩ : ∃ a, a ∉ σ := by
      by_contra hc
      push Not at hc
      exact h (Finset.eq_univ_of_forall hc)
    refine ⟨a + 2, fun l hl => ?_⟩
    have hne : l ≠ a + 2 + 2 := by
      have : a + 2 + 2 = a := by decide +revert
      rw [this]; exact fun e => ha (e ▸ hl)
    have := mgd_d_le_one hne
    have : (mgd_d (a + 2) l : ℝ) ≤ 1 := by exact_mod_cast this
    linarith

/-- 三元单形恰为四条循环三元组：全集删一点，即半径 1 球 {a+1, a+2, a+3}。 -/
theorem mgd_triple {σ : Finset (ZMod 4)} (h : σ.card = 3) :
    ∃ a, σ = Finset.univ \ {a} ∧ σ = {a + 1, a + 2, a + 3} := by
  obtain ⟨a, ha⟩ : ∃ a, a ∉ σ := by
    by_contra hc
    push Not at hc
    have : σ = Finset.univ := Finset.eq_univ_of_forall hc
    rw [this] at h; simp at h
  refine ⟨a, ?_, ?_⟩
  · apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton, true_and]
      exact fun e => ha (e ▸ hx)
    · rw [h, Finset.card_sdiff]; simp
  · ext x
    have hσ : σ = Finset.univ \ {a} := by
      apply Finset.eq_of_subset_of_card_le
      · intro y hy
        simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton, true_and]
        exact fun e => ha (e ▸ hy)
      · rw [h, Finset.card_sdiff]; simp
    rw [hσ]
    clear hσ h ha σ
    revert a x; decide

/-- 每条循环三元组都是 1 ≤ r < 2 的单形，且是极大面。 -/
theorem mgd_triple_simp {r : ℝ} (hr1 : 1 ≤ r) (hr2 : r < 2) (a : ZMod 4) :
    mgd_simp r {a + 1, a + 2, a + 3} ∧
      ∀ τ, mgd_simp r τ → {a + 1, a + 2, a + 3} ⊆ τ → τ = {a + 1, a + 2, a + 3} := by
  have hcard : ({a + 1, a + 2, a + 3} : Finset (ZMod 4)).card = 3 := by
    revert a; decide
  have hne : ({a + 1, a + 2, a + 3} : Finset (ZMod 4)) ≠ Finset.univ := by
    intro e; rw [e] at hcard; simp at hcard
  refine ⟨(mgd_simp_iff_ne_univ hr1 hr2).mpr hne, fun τ hτ hsub => ?_⟩
  have hτne := (mgd_simp_iff_ne_univ hr1 hr2).mp hτ
  by_contra hne'
  have : τ.card = 4 := by
    have h1 := Finset.card_le_card hsub
    have h2 : τ.card ≤ 4 := by
      have := Finset.card_le_card (Finset.subset_univ τ)
      simpa using this
    have h3 : τ.card ≠ 3 := fun hc =>
      hne' (Finset.eq_of_subset_of_card_le hsub (by rw [hcard, hc])).symm
    omega
  exact hτne (Finset.eq_univ_of_card τ (by simpa using this))

/-- r ≥ 2：全集是单形（4 点单形存在），一切面皆单形。 -/
theorem mgd_simp_univ {r : ℝ} (hr : 2 ≤ r) (σ : Finset (ZMod 4)) : mgd_simp r σ := by
  refine ⟨0, fun l _ => ?_⟩
  have := mgd_d_le_two 0 l
  have : (mgd_d 0 l : ℝ) ≤ 2 := by exact_mod_cast this
  linarith

/-! ## 几何实现与球面同胚 -/

/-- 1 ≤ r < 2 时 Dowker 复形的几何实现：重心坐标非负、和为 1、
    支撑为单形的点。 -/
abbrev mgd_real : Type :=
  {x : ZMod 4 → ℝ // (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 ∧
    mgd_simp 1 {i | x i ≠ 0}.toFinset}

/-- 超平面 ∑ y = 0 内的单位球面，即 S² 的模型。 -/
abbrev mgd_sphere : Type :=
  {y : ZMod 4 → ℝ // ∑ i, y i = 0 ∧ ∑ i, (y i) ^ 2 = 1}


/-- 实现中的点必有某坐标为 0：支撑不是全集。 -/
theorem mgd_real_exists_zero (x : mgd_real) : ∃ a, x.1 a = 0 := by
  have hne := (mgd_simp_iff_ne_univ le_rfl (by norm_num)).mp x.2.2.2
  by_contra hc
  push Not at hc
  exact hne (Finset.eq_univ_of_forall fun a => by
    simp [hc a])

/-- 几何实现同胚于球面 {∑ y = 0, ∑ y² = 1}：自重心径向投影，
    逆映射沿方向走到四面体边界。映射为显式公式，作局部定义给出。 -/
theorem mgd_exists_homeomorph : Nonempty (mgd_real ≃ₜ mgd_sphere) := by
  -- 到重心距离平方
  let N : (ZMod 4 → ℝ) → ℝ := fun x => ∑ i, (x i - 1 / 4) ^ 2
  have hN_pos : ∀ x : mgd_real, 0 < N x.1 := by
    intro x
    obtain ⟨a, ha⟩ := mgd_real_exists_zero x
    apply Finset.sum_pos' (fun i _ => sq_nonneg _)
    exact ⟨a, Finset.mem_univ a, by rw [ha]; norm_num⟩
  -- 负坐标最大值，决定逆映射缩放
  let M : (ZMod 4 → ℝ) → ℝ := fun y =>
    Finset.univ.sup' ⟨0, Finset.mem_univ 0⟩ (fun i => -y i)
  have hM_pos : ∀ y : mgd_sphere, 0 < M y.1 := by
    intro y
    by_contra hc
    push Not at hc
    have hnn : ∀ i, 0 ≤ y.1 i := by
      intro i
      have h := Finset.le_sup' (fun i => -y.1 i) (Finset.mem_univ i)
      simp only [M] at hc
      linarith
    have hz : ∀ i, y.1 i = 0 := by
      have h := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hnn i)).mp y.2.1
      exact fun i => h i (Finset.mem_univ i)
    have h2 := y.2.2
    simp [hz] at h2
  -- 径向投影
  let F : mgd_real → mgd_sphere := fun x =>
    ⟨fun i => (x.1 i - 1 / 4) / Real.sqrt (N x.1), by
      have hs : Real.sqrt (N x.1) ≠ 0 :=
        Real.sqrt_ne_zero'.mpr (hN_pos x)
      constructor
      · rw [← Finset.sum_div]
        have h : ∑ i, (x.1 i - 1 / 4) = 0 := by
          rw [Finset.sum_sub_distrib, x.2.2.1]; simp
        rw [h]; simp
      · have h : ∑ i, ((x.1 i - 1 / 4) / Real.sqrt (N x.1)) ^ 2
            = N x.1 / (Real.sqrt (N x.1)) ^ 2 := by
          rw [Finset.sum_congr rfl (fun i _ => div_pow (x.1 i - 1 / 4)
            (Real.sqrt (N x.1)) 2), ← Finset.sum_div]
        rw [h, Real.sq_sqrt (le_of_lt (hN_pos x))]
        exact div_self (ne_of_gt (hN_pos x))⟩
  -- 逆映射：沿 y 自重心走到边界
  let G : mgd_sphere → mgd_real := fun y =>
    ⟨fun i => 1 / 4 + (1 / (4 * M y.1)) * y.1 i, by
      have hm := hM_pos y
      refine ⟨fun i => ?_, ?_, ?_⟩
      · have hle : -y.1 i ≤ M y.1 :=
          Finset.le_sup' (fun i => -y.1 i) (Finset.mem_univ i)
        have hmul : (1 / (4 * M y.1)) * (-y.1 i) ≤ 1 / 4 := by
          rw [div_mul_eq_mul_div, one_mul,
            div_le_iff₀ (by positivity : (0:ℝ) < 4 * M y.1)]
          nlinarith
        linarith
      · rw [Finset.sum_add_distrib, ← Finset.mul_sum, y.2.1]; simp
      · obtain ⟨a, -, ha⟩ :=
          Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => -y.1 i)
        have hzero : 1 / 4 + (1 / (4 * M y.1)) * y.1 a = 0 := by
          have hMa : M y.1 = -y.1 a := ha
          field_simp
          linarith [hMa]
        rw [mgd_simp_iff_ne_univ le_rfl (by norm_num)]
        intro huniv
        have hmem : a ∈ {i | 1 / 4 + (1 / (4 * M y.1)) * y.1 i ≠ 0}.toFinset := by
          rw [huniv]; exact Finset.mem_univ a
        rw [Set.mem_toFinset] at hmem
        exact hmem hzero⟩
  -- 正向像的负坐标最大值
  have hMF : ∀ x : mgd_real, M (F x).1 = (1 / 4) / Real.sqrt (N x.1) := by
    intro x
    obtain ⟨a, ha⟩ := mgd_real_exists_zero x
    have hs : 0 < Real.sqrt (N x.1) := Real.sqrt_pos.mpr (hN_pos x)
    apply le_antisymm
    · apply Finset.sup'_le
      intro i _
      show -((x.1 i - 1 / 4) / Real.sqrt (N x.1))
          ≤ (1 / 4) / Real.sqrt (N x.1)
      rw [← neg_div, div_le_div_iff_of_pos_right hs]
      have := x.2.1 i; linarith
    · have h := Finset.le_sup' (fun i => -(F x).1 i) (Finset.mem_univ a)
      have e : -(F x).1 a = (1 / 4) / Real.sqrt (N x.1) := by
        show -((x.1 a - 1 / 4) / Real.sqrt (N x.1)) = _
        rw [ha]; ring
      rw [e] at h
      exact h
  have hGF : ∀ x : mgd_real, G (F x) = x := by
    intro x
    have hs : Real.sqrt (N x.1) ≠ 0 :=
      Real.sqrt_ne_zero'.mpr (hN_pos x)
    apply Subtype.ext
    funext i
    show 1 / 4 + (1 / (4 * M (F x).1)) * ((x.1 i - 1 / 4) / Real.sqrt (N x.1))
        = x.1 i
    rw [hMF]
    field_simp
    ring
  have hFG : ∀ y : mgd_sphere, F (G y) = y := by
    intro y
    have hm := hM_pos y
    have ht : (0:ℝ) < 1 / (4 * M y.1) := by positivity
    have hnorm : N (G y).1 = (1 / (4 * M y.1)) ^ 2 := by
      show ∑ i, (1 / 4 + (1 / (4 * M y.1)) * y.1 i - 1 / 4) ^ 2 = _
      have e : ∀ i : ZMod 4, (1 / 4 + (1 / (4 * M y.1)) * y.1 i - 1 / 4) ^ 2
          = (1 / (4 * M y.1)) ^ 2 * (y.1 i) ^ 2 := fun i => by ring
      rw [Finset.sum_congr rfl (fun i _ => e i), ← Finset.mul_sum, y.2.2, mul_one]
    apply Subtype.ext
    funext i
    show (1 / 4 + (1 / (4 * M y.1)) * y.1 i - 1 / 4)
        / Real.sqrt (N (G y).1) = y.1 i
    rw [hnorm, Real.sqrt_sq (le_of_lt ht)]
    field_simp
    ring
  have hFc : Continuous F := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    apply Continuous.div
    · exact ((continuous_apply i).comp continuous_subtype_val).sub continuous_const
    · apply Real.continuous_sqrt.comp
      show Continuous fun a : mgd_real => ∑ i, (a.1 i - 1 / 4) ^ 2
      exact continuous_finsetSum Finset.univ (fun j _ =>
        (((continuous_apply j).comp continuous_subtype_val).sub continuous_const).pow 2)
    · intro x
      exact Real.sqrt_ne_zero'.mpr (hN_pos x)
  have hGc : Continuous G := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    apply Continuous.add continuous_const
    apply Continuous.mul _ ((continuous_apply i).comp continuous_subtype_val)
    apply Continuous.div continuous_const
    · apply Continuous.mul continuous_const
      exact Continuous.finset_sup'_apply (s := Finset.univ)
        (f := fun j (y : mgd_sphere) => -y.1 j) ⟨0, Finset.mem_univ 0⟩ (fun j _ =>
        ((continuous_apply j).comp continuous_subtype_val).neg)
    · intro y
      exact mul_ne_zero four_ne_zero (ne_of_gt (hM_pos y))
  exact ⟨{ toEquiv := ⟨F, G, hGF, hFG⟩, continuous_toFun := hFc, continuous_invFun := hGc }⟩

/-- 特别地，1 ≤ r < 2 的 Dowker 复形同伦等价于 S²。 -/
theorem mgd_homotopy_equiv :
    Nonempty (ContinuousMap.HomotopyEquiv mgd_real mgd_sphere) :=
  mgd_exists_homeomorph.map Homeomorph.toHomotopyEquiv

end Mgd
