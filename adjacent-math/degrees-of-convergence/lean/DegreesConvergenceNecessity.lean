/-
形式化范围：原文定理必要性方向的前两条（正支撑可分除外）。
设 (uₙ) 为度量空间 X 中的序列，D⁺、D⁻ 为原文的上、下渐近密度
（对半径取下确界的 limsup / liminf 频率）。完全按原文路线证明：
有限个互不交邻域的频率和 ≤ 1，给出 Σg ≤ 1（有限和形式）与
f(x) + Σ_{y≠x} g(y) ≤ 1（有限和形式），由此 h = f − g 满足
0 ≤ h(x) ≤ 1 − Σ_{y∈F} g(y)（x ∈ F 有限，即 h ≤ T 的有限形式）；
再按原文用 B(x,r) 内两个不交小邻域证 h 上半连续。
原文用互不交小球，此处用 Voronoi 胞腔（两两不交且各含一个小球），
论证结构与原文一致。
未做：正支撑可分、可数紧情形的第三条、充分性全部
（逃逸序列、容量分配、源文 Lemma 2.1 经验测度实现）、单点空间情形。
-/
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Field

open Filter Metric Finset
open scoped BigOperators
open scoped Classical

namespace Dc

variable {X : Type*} {u : ℕ → X}

/-- 前 N 项落入集合 A 的频率。 -/
noncomputable def dc_freq (u : ℕ → X) (A : Set X) (N : ℕ) : ℝ :=
  ((Finset.range N).filter (fun n => u n ∈ A)).card / N

/-! ## 有界序列的界（供 limsup/liminf 加法引理使用） -/

theorem dc_bdd_le {a : ℕ → ℝ} {c : ℝ} (h : ∀ n, a n ≤ c) :
    IsBoundedUnder (· ≤ ·) atTop a :=
  ⟨c, eventually_map.mpr (Eventually.of_forall h)⟩

theorem dc_bdd_ge {a : ℕ → ℝ} {c : ℝ} (h : ∀ n, c ≤ a n) :
    IsBoundedUnder (· ≥ ·) atTop a :=
  ⟨c, eventually_map.mpr (Eventually.of_forall h)⟩

theorem dc_cobdd_le {a : ℕ → ℝ} {c : ℝ} (h : ∀ n, c ≤ a n) :
    IsCoboundedUnder (· ≤ ·) atTop a :=
  isCoboundedUnder_le_of_le atTop h

theorem dc_cobdd_ge {a : ℕ → ℝ} {c : ℝ} (h : ∀ n, a n ≤ c) :
    IsCoboundedUnder (· ≥ ·) atTop a :=
  isCoboundedUnder_ge_of_le atTop h

/-! ## 频率的基本估计 -/

theorem dc_freq_nonneg {A : Set X} {N : ℕ} : 0 ≤ dc_freq u A N :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem dc_freq_le_one {A : Set X} {N : ℕ} : dc_freq u A N ≤ 1 := by
  rcases Nat.eq_zero_or_pos N with h | h
  · simp [dc_freq, h]
  · unfold dc_freq
    rw [div_le_one (by exact_mod_cast h)]
    exact_mod_cast le_trans (Finset.card_filter_le _ _) (le_of_eq (Finset.card_range N))

theorem dc_freq_mono {A B : Set X} (h : A ⊆ B) (N : ℕ) :
    dc_freq u A N ≤ dc_freq u B N := by
  unfold dc_freq
  gcongr

/-- 两两不交集合族的频率和 ≤ 1（原文有限不交球论证的核心计数）。 -/
theorem dc_freq_sum_le_one {ι : Type*} (F : Finset ι) (A : ι → Set X)
    (hA : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → Disjoint (A i) (A j)) (N : ℕ) :
    ∑ i ∈ F, dc_freq u (A i) N ≤ 1 := by
  have hdisj : ∀ i ∈ F, ∀ j ∈ F, i ≠ j →
      Disjoint ((Finset.range N).filter (fun n => u n ∈ A i))
        ((Finset.range N).filter (fun n => u n ∈ A j)) := by
    intro i hi j hj hij
    rw [Finset.disjoint_left]
    intro n hn1 hn2
    rw [Finset.mem_filter] at hn1 hn2
    exact Set.disjoint_left.mp (hA i hi j hj hij)
      hn1.2 hn2.2
  have hcard : ∑ i ∈ F, ((Finset.range N).filter (fun n => u n ∈ A i)).card ≤ N := by
    rw [← Finset.card_biUnion hdisj]
    exact le_trans (Finset.card_le_card (Finset.biUnion_subset.mpr
      fun i _ => Finset.filter_subset _ _)) (le_of_eq (Finset.card_range N))
  rcases Nat.eq_zero_or_pos N with h | h
  · simp [dc_freq, h]
  · have : ∑ i ∈ F, dc_freq u (A i) N
        = (∑ i ∈ F, ((Finset.range N).filter (fun n => u n ∈ A i)).card : ℝ) / N := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => rfl
    rw [this, div_le_one (by exact_mod_cast h)]
    exact_mod_cast hcard

/-- 两个不交子集的频率和不超过包含它们的集合的频率。 -/
theorem dc_freq_add_le_of_disjoint {A B C : Set X} (hdisj : Disjoint A B)
    (hC : A ∪ B ⊆ C) (N : ℕ) :
    dc_freq u A N + dc_freq u B N ≤ dc_freq u C N := by
  have hfd : Disjoint ((Finset.range N).filter (fun n => u n ∈ A))
      ((Finset.range N).filter (fun n => u n ∈ B)) := by
    rw [Finset.disjoint_left]
    intro n hn1 hn2
    rw [Finset.mem_filter] at hn1 hn2
    exact Set.disjoint_left.mp hdisj hn1.2 hn2.2
  have hcard : ((Finset.range N).filter (fun n => u n ∈ A)).card
      + ((Finset.range N).filter (fun n => u n ∈ B)).card
      ≤ ((Finset.range N).filter (fun n => u n ∈ C)).card := by
    rw [← Finset.card_union_of_disjoint hfd]
    have hunion : (Finset.range N).filter (fun n => u n ∈ A)
        ∪ (Finset.range N).filter (fun n => u n ∈ B)
        = (Finset.range N).filter (fun n => u n ∈ A ∪ B) := by
      ext n
      simp only [Finset.mem_union, Finset.mem_filter, Set.mem_union]
      tauto
    rw [hunion]
    exact Finset.card_le_card (fun n hn => by
      rw [Finset.mem_filter] at hn ⊢
      exact ⟨hn.1, hC hn.2⟩)
  unfold dc_freq
  rw [← add_div]
  gcongr
  exact_mod_cast hcard

/-! ## 频率序列的 limsup / liminf 界 -/

theorem dc_limsup_freq_nonneg {A : Set X} :
    0 ≤ limsup (fun N => dc_freq u A N) atTop := by
  refine le_limsup_of_le (dc_bdd_le fun _ => dc_freq_le_one) fun b hb => ?_
  obtain ⟨N, h1, h2⟩ :=
    (hb.and (Eventually.of_forall fun _ => dc_freq_nonneg (u := u) (A := A))).exists
  linarith

theorem dc_liminf_freq_nonneg {A : Set X} :
    0 ≤ liminf (fun N => dc_freq u A N) atTop :=
  le_liminf_of_le (dc_cobdd_ge fun _ => dc_freq_le_one)
    (Eventually.of_forall fun _ => dc_freq_nonneg)

theorem dc_limsup_freq_le_one {A : Set X} :
    limsup (fun N => dc_freq u A N) atTop ≤ 1 :=
  limsup_le_of_le (dc_cobdd_le fun _ => dc_freq_nonneg)
    (Eventually.of_forall fun _ => dc_freq_le_one)

theorem dc_liminf_freq_le_one {A : Set X} :
    liminf (fun N => dc_freq u A N) atTop ≤ 1 := by
  refine liminf_le_of_le (dc_bdd_ge fun _ => dc_freq_nonneg) fun b hb => ?_
  obtain ⟨N, h1, h2⟩ :=
    (hb.and (Eventually.of_forall fun _ => dc_freq_le_one (u := u) (A := A))).exists
  linarith

/-- limsup 加有限个 liminf 不超过和的 limsup
（原文「limsup 加 liminf」不等式的有限形式）。 -/
theorem dc_limsup_add_sum {ι : Type*} (F : Finset ι) {a : ℕ → ℝ} {b : ι → ℕ → ℝ}
    (ha : ∀ n, 0 ≤ a n ∧ a n ≤ 1) (hb : ∀ i n, 0 ≤ b i n ∧ b i n ≤ 1) :
    limsup a atTop + ∑ i ∈ F, liminf (b i) atTop
      ≤ limsup (fun n => a n + ∑ i ∈ F, b i n) atTop := by
  induction F using Finset.induction with
  | empty => simp
  | insert i F hi ih =>
    rw [Finset.sum_insert hi]
    have hfun : (fun n => a n + ∑ j ∈ insert i F, b j n)
        = (fun n => a n + ∑ j ∈ F, b j n) + b i := by
      funext n
      rw [Finset.sum_insert hi]
      simp [Pi.add_apply]; ring
    rw [hfun]
    have hsum_nonneg : ∀ n, 0 ≤ a n + ∑ j ∈ F, b j n := fun n =>
      add_nonneg (ha n).1 (Finset.sum_nonneg fun j _ => (hb j n).1)
    have hsum_le : ∀ n, a n + ∑ j ∈ F, b j n ≤ 1 + F.card := by
      intro n
      have h1 : ∑ j ∈ F, b j n ≤ F.card := by
        have := Finset.sum_le_card_nsmul F (fun j => b j n) 1 fun j _ => (hb j n).2
        simpa using this
      linarith [(ha n).2]
    calc limsup a atTop + (liminf (b i) atTop + ∑ j ∈ F, liminf (b j) atTop)
        = (limsup a atTop + ∑ j ∈ F, liminf (b j) atTop) + liminf (b i) atTop := by ring
      _ ≤ limsup (fun n => a n + ∑ j ∈ F, b j n) atTop + liminf (b i) atTop :=
          add_le_add ih (le_refl _)
      _ ≤ limsup ((fun n => a n + ∑ j ∈ F, b j n) + b i) atTop :=
          le_limsup_add (dc_bdd_le hsum_le) (dc_cobdd_le hsum_nonneg)
            (dc_bdd_le fun n => (hb i n).2) (dc_bdd_ge fun n => (hb i n).1)

variable [MetricSpace X]

instance : Nonempty {r : ℝ // 0 < r} := ⟨⟨1, one_pos⟩⟩

/-- 上渐近密度 D⁺(x) = inf_{r>0} limsup_N 频率(B(x,r))。 -/
noncomputable def dc_upper (u : ℕ → X) (x : X) : ℝ :=
  ⨅ r : {r : ℝ // 0 < r}, limsup (fun N => dc_freq u (Metric.ball x r) N) atTop

/-- 下渐近密度 D⁻(x) = inf_{r>0} liminf_N 频率(B(x,r))。 -/
noncomputable def dc_lower (u : ℕ → X) (x : X) : ℝ :=
  ⨅ r : {r : ℝ // 0 < r}, liminf (fun N => dc_freq u (Metric.ball x r) N) atTop

/-! ## D⁺、D⁻ 与单个集合频率的关系 -/

theorem dc_upper_le_limsup_ball {x : X} {r : ℝ} (hr : 0 < r) :
    dc_upper u x ≤ limsup (fun N => dc_freq u (Metric.ball x r) N) atTop := by
  unfold dc_upper
  have hbdd : BddBelow (Set.range fun s : {r : ℝ // 0 < r} =>
      limsup (fun N => dc_freq u (Metric.ball x s) N) atTop) :=
    ⟨0, by rintro _ ⟨s, rfl⟩; exact dc_limsup_freq_nonneg⟩
  exact ciInf_le hbdd ⟨r, hr⟩

theorem dc_lower_le_liminf_ball {x : X} {r : ℝ} (hr : 0 < r) :
    dc_lower u x ≤ liminf (fun N => dc_freq u (Metric.ball x r) N) atTop := by
  unfold dc_lower
  have hbdd : BddBelow (Set.range fun s : {r : ℝ // 0 < r} =>
      liminf (fun N => dc_freq u (Metric.ball x s) N) atTop) :=
    ⟨0, by rintro _ ⟨s, rfl⟩; exact dc_liminf_freq_nonneg⟩
  exact ciInf_le hbdd ⟨r, hr⟩

theorem dc_upper_nonneg {x : X} : 0 ≤ dc_upper u x := by
  unfold dc_upper
  exact le_ciInf fun _ => dc_limsup_freq_nonneg

theorem dc_lower_nonneg {x : X} : 0 ≤ dc_lower u x := by
  unfold dc_lower
  exact le_ciInf fun _ => dc_liminf_freq_nonneg

theorem dc_upper_le_one {x : X} : dc_upper u x ≤ 1 :=
  le_trans (dc_upper_le_limsup_ball one_pos) dc_limsup_freq_le_one

theorem dc_lower_le_one {x : X} : dc_lower u x ≤ 1 :=
  le_trans (dc_lower_le_liminf_ball one_pos) dc_liminf_freq_le_one

/-- f ≥ g：原文由定义直接得到。 -/
theorem dc_lower_le_upper {x : X} : dc_lower u x ≤ dc_upper u x := by
  unfold dc_upper
  refine le_ciInf fun ⟨r, hr⟩ => le_trans (dc_lower_le_liminf_ball hr) ?_
  exact liminf_le_limsup (dc_bdd_le fun _ => dc_freq_le_one)
    (dc_bdd_ge fun _ => dc_freq_nonneg)

/-- 含 x 的小球的集合 A：D⁺(x) ≤ limsup 频率(A)。 -/
theorem dc_upper_le_limsup_of_ball_subset {x : X} {A : Set X} {ρ : ℝ}
    (hρ : 0 < ρ) (hA : Metric.ball x ρ ⊆ A) :
    dc_upper u x ≤ limsup (fun N => dc_freq u A N) atTop :=
  le_trans (dc_upper_le_limsup_ball hρ)
    (limsup_le_limsup (Eventually.of_forall fun N => dc_freq_mono hA N)
      (dc_cobdd_le fun _ => dc_freq_nonneg) (dc_bdd_le fun _ => dc_freq_le_one))

/-- 含 x 的小球的集合 A：D⁻(x) ≤ liminf 频率(A)。 -/
theorem dc_lower_le_liminf_of_ball_subset {x : X} {A : Set X} {ρ : ℝ}
    (hρ : 0 < ρ) (hA : Metric.ball x ρ ⊆ A) :
    dc_lower u x ≤ liminf (fun N => dc_freq u A N) atTop :=
  le_trans (dc_lower_le_liminf_ball hρ)
    (liminf_le_liminf (Eventually.of_forall fun N => dc_freq_mono hA N)
      (dc_bdd_ge fun _ => dc_freq_nonneg) (dc_cobdd_ge fun _ => dc_freq_le_one))

/-! ## 有限个点的两两不交邻域（Voronoi 胞腔） -/

/-- 有限集 F 的每点有一个邻域，邻域两两不交
（原文取充分小的互不交球；此处取 Voronoi 胞腔，各含一个小球）。 -/
theorem dc_exists_disjoint_nhds (F : Finset X) :
    ∃ A : X → Set X, (∀ y ∈ F, ∃ ρ > 0, Metric.ball y ρ ⊆ A y)
      ∧ ∀ y ∈ F, ∀ w ∈ F, y ≠ w → Disjoint (A y) (A w) := by
  refine ⟨fun y => {z | ∀ w ∈ F, w ≠ y → dist z y < dist z w}, ?_, ?_⟩
  · intro y hy
    have hopen : IsOpen {z : X | ∀ w ∈ F, w ≠ y → dist z y < dist z w} := by
      have heq : {z : X | ∀ w ∈ F, w ≠ y → dist z y < dist z w}
          = ⋂ w ∈ F \ {y}, {z : X | dist z y < dist z w} := by
        ext z
        simp only [Set.mem_iInter, Finset.mem_sdiff, Finset.mem_singleton]
        constructor
        · intro h w hw
          exact h w hw.1 hw.2
        · intro h w hw hwy
          exact h w ⟨hw, hwy⟩
      rw [heq]
      exact isOpen_biInter_finset fun w _ =>
        isOpen_lt (continuous_id.dist continuous_const) (continuous_id.dist continuous_const)
    have hymem : y ∈ {z : X | ∀ w ∈ F, w ≠ y → dist z y < dist z w} := by
      intro w _ hwy
      rw [dist_self]
      exact dist_pos.mpr (Ne.symm hwy)
    exact Metric.isOpen_iff.mp hopen y hymem
  · intro y hy w hw hyw
    show Disjoint _ _
    rw [Set.disjoint_left]
    intro z hz1 hz2
    exact absurd (hz1 w hw (Ne.symm hyw))
      (not_lt.mpr (hz2 y hy hyw).le)

/-! ## 必要性：有限和不等式 -/

/-- 原文：一个上密度加其余下密度 ≤ 1（有限和形式）。 -/
theorem dc_upper_add_sum_lower_le_one (x : X) (F : Finset X) (hx : x ∉ F) :
    dc_upper u x + ∑ y ∈ F, dc_lower u y ≤ 1 := by
  obtain ⟨A, hAball, hAdisj⟩ := dc_exists_disjoint_nhds (insert x F)
  obtain ⟨ρ, hρ, hρA⟩ := hAball x (Finset.mem_insert_self x F)
  have h1 : dc_upper u x ≤ limsup (fun N => dc_freq u (A x) N) atTop :=
    dc_upper_le_limsup_of_ball_subset hρ hρA
  have h2 : ∀ y ∈ F, dc_lower u y ≤ liminf (fun N => dc_freq u (A y) N) atTop := by
    intro y hy
    obtain ⟨ρ, hρ, hρA⟩ := hAball y (Finset.mem_insert_of_mem hy)
    exact dc_lower_le_liminf_of_ball_subset hρ hρA
  calc dc_upper u x + ∑ y ∈ F, dc_lower u y
      ≤ limsup (fun N => dc_freq u (A x) N) atTop
          + ∑ y ∈ F, liminf (fun N => dc_freq u (A y) N) atTop :=
        add_le_add h1 (Finset.sum_le_sum h2)
    _ ≤ limsup (fun N => dc_freq u (A x) N + ∑ y ∈ F, dc_freq u (A y) N) atTop :=
        dc_limsup_add_sum F (fun _ => ⟨dc_freq_nonneg, dc_freq_le_one⟩)
          (fun _ _ => ⟨dc_freq_nonneg, dc_freq_le_one⟩)
    _ ≤ 1 := by
        refine limsup_le_of_le (dc_cobdd_le fun N => add_nonneg dc_freq_nonneg
          (Finset.sum_nonneg fun _ _ => dc_freq_nonneg)) (Eventually.of_forall fun N => ?_)
        have hsum : dc_freq u (A x) N + ∑ y ∈ F, dc_freq u (A y) N
            = ∑ y ∈ insert x F, dc_freq u (A y) N := (Finset.sum_insert hx).symm
        rw [hsum]
        exact dc_freq_sum_le_one (insert x F) A hAdisj N

/-- 原文：Σg ≤ 1（有限和形式）。 -/
theorem dc_sum_lower_le_one (F : Finset X) :
    ∑ y ∈ F, dc_lower u y ≤ 1 := by
  obtain ⟨A, hAball, hAdisj⟩ := dc_exists_disjoint_nhds F
  have h2 : ∀ y ∈ F, dc_lower u y ≤ liminf (fun N => dc_freq u (A y) N) atTop := by
    intro y hy
    obtain ⟨ρ, hρ, hρA⟩ := hAball y hy
    exact dc_lower_le_liminf_of_ball_subset hρ hρA
  calc ∑ y ∈ F, dc_lower u y
      ≤ ∑ y ∈ F, liminf (fun N => dc_freq u (A y) N) atTop := Finset.sum_le_sum h2
    _ = limsup (fun _ : ℕ => (0 : ℝ)) atTop
          + ∑ y ∈ F, liminf (fun N => dc_freq u (A y) N) atTop := by
        rw [Filter.limsup_const]; simp
    _ ≤ limsup (fun N => (0 : ℝ) + ∑ y ∈ F, dc_freq u (A y) N) atTop :=
        dc_limsup_add_sum F (fun _ => ⟨le_refl 0, zero_le_one⟩)
          (fun _ _ => ⟨dc_freq_nonneg, dc_freq_le_one⟩)
    _ ≤ 1 := by
        refine limsup_le_of_le (dc_cobdd_le (c := (0 : ℝ)) fun N => by
          rw [zero_add]
          exact Finset.sum_nonneg fun _ _ => dc_freq_nonneg) (Eventually.of_forall fun N => ?_)
        simp only [zero_add]
        exact dc_freq_sum_le_one F A hAdisj N

/-- h(x) ≤ T 的有限形式：x ∈ F 时 h(x) ≤ 1 − Σ_{y∈F} g(y)。 -/
theorem dc_sub_le_one_sub_sum {x : X} {F : Finset X} (hx : x ∈ F) :
    dc_upper u x - dc_lower u x ≤ 1 - ∑ y ∈ F, dc_lower u y := by
  have h := dc_upper_add_sum_lower_le_one (u := u) x (F.erase x) (Finset.notMem_erase x F)
  rw [← Finset.sum_erase_add _ _ hx] at *
  linarith

/-! ## 必要性：h 上半连续 -/

/-- 原文：h = D⁺ − D⁻ 上半连续。用 B(x,r) 内两个不交邻域：
g(x) + f(y) ≤ B(x,r) 的上密度 ≤ f(x) + ε。 -/
theorem dc_upperSemicontinuous_sub :
    UpperSemicontinuous (fun x => dc_upper u x - dc_lower u x) := by
  intro x a ha
  set ε := a - (dc_upper u x - dc_lower u x) with hεdef
  have hε : 0 < ε := sub_pos.mpr ha
  obtain ⟨r, hr, hrlim⟩ : ∃ r > 0,
      limsup (fun N => dc_freq u (Metric.ball x r) N) atTop < dc_upper u x + ε := by
    by_contra h
    simp only [not_exists, not_and, not_lt] at h
    have hle : dc_upper u x + ε ≤ dc_upper u x := by
      unfold dc_upper
      exact le_ciInf fun ⟨s, hs⟩ => h s hs
    linarith
  rw [Metric.eventually_nhds_iff]
  refine ⟨r / 2, by positivity, fun y hy => ?_⟩
  rcases eq_or_ne y x with rfl | hyx
  · exact ha
  · -- B(x,r) 内的两个不交邻域：离 x 更近者与离 y 更近者
    set A₁ : Set X := {z ∈ Metric.ball x r | dist z x < dist z y} with hA₁
    set A₂ : Set X := {z ∈ Metric.ball x r | dist z y < dist z x} with hA₂
    have hd : 0 < dist x y := dist_pos.mpr (Ne.symm hyx)
    set ρ := min (r / 2) (dist x y / 2) with hρdef
    have hρ : 0 < ρ := lt_min (by positivity) (by positivity)
    have hball₁ : Metric.ball x ρ ⊆ A₁ := by
      intro z hz
      rw [Metric.mem_ball] at hz
      have hz1 : dist z x < r / 2 := lt_of_lt_of_le hz (min_le_left _ _)
      have hz2 : dist z x < dist x y / 2 := lt_of_lt_of_le hz (min_le_right _ _)
      refine ⟨by rw [Metric.mem_ball]; linarith, ?_⟩
      have htri : dist x y ≤ dist x z + dist z y := dist_triangle x z y
      rw [dist_comm x z] at htri
      linarith
    have hball₂ : Metric.ball y ρ ⊆ A₂ := by
      intro z hz
      rw [Metric.mem_ball] at hz
      have hz1 : dist z y < r / 2 := lt_of_lt_of_le hz (min_le_left _ _)
      have hz2 : dist z y < dist x y / 2 := lt_of_lt_of_le hz (min_le_right _ _)
      have hyx' : dist y x < r / 2 := hy
      refine ⟨by
        rw [Metric.mem_ball]
        have htri : dist z x ≤ dist z y + dist y x := dist_triangle z y x
        linarith, ?_⟩
      have htri : dist x y ≤ dist x z + dist z y := dist_triangle x z y
      rw [dist_comm x z] at htri
      linarith
    have hdisj : Disjoint A₁ A₂ := by
      rw [Set.disjoint_left]
      rintro z ⟨-, hz1⟩ ⟨-, hz2⟩
      exact absurd hz1 (not_lt.mpr hz2.le)
    have hsub : A₂ ∪ A₁ ⊆ Metric.ball x r := by
      rintro z (⟨hz, -⟩ | ⟨hz, -⟩) <;> exact hz
    have hkey : dc_upper u y + dc_lower u x
        ≤ limsup (fun N => dc_freq u (Metric.ball x r) N) atTop := by
      calc dc_upper u y + dc_lower u x
          ≤ limsup (fun N => dc_freq u A₂ N) atTop
              + liminf (fun N => dc_freq u A₁ N) atTop :=
            add_le_add (dc_upper_le_limsup_of_ball_subset hρ hball₂)
              (dc_lower_le_liminf_of_ball_subset hρ hball₁)
        _ ≤ limsup ((fun N => dc_freq u A₂ N) + (fun N => dc_freq u A₁ N)) atTop :=
            le_limsup_add (dc_bdd_le fun _ => dc_freq_le_one)
              (dc_cobdd_le fun _ => dc_freq_nonneg)
              (dc_bdd_le fun _ => dc_freq_le_one)
              (dc_bdd_ge fun _ => dc_freq_nonneg)
        _ ≤ limsup (fun N => dc_freq u (Metric.ball x r) N) atTop :=
            limsup_le_limsup
              (Eventually.of_forall fun N => dc_freq_add_le_of_disjoint hdisj.symm hsub N)
              (dc_cobdd_le fun N => add_nonneg dc_freq_nonneg dc_freq_nonneg)
              (dc_bdd_le fun _ => dc_freq_le_one)
    have hgy : 0 ≤ dc_lower u y := dc_lower_nonneg
    simp only [hεdef] at hrlim
    linarith

/-! ## 组装：必要性前两条（正支撑可分除外） -/

/-- 原文定理必要性方向：任一序列的 D⁺ = f、D⁻ = g 满足
f, g ∈ [0,1]、g ≤ f、Σg ≤ 1 与 f(x) + Σ_{y≠x} g(y) ≤ 1（有限和形式，
即 s ≤ 1 与 0 ≤ h ≤ T），且 h = f − g 上半连续。 -/
theorem dc_necessity :
    (∀ x, 0 ≤ dc_lower u x ∧ dc_lower u x ≤ dc_upper u x ∧ dc_upper u x ≤ 1)
      ∧ (∀ F : Finset X, ∑ y ∈ F, dc_lower u y ≤ 1)
      ∧ (∀ (x : X) (F : Finset X), x ∉ F →
          dc_upper u x + ∑ y ∈ F, dc_lower u y ≤ 1)
      ∧ UpperSemicontinuous (fun x => dc_upper u x - dc_lower u x) :=
  ⟨fun _ => ⟨dc_lower_nonneg, dc_lower_le_upper, dc_upper_le_one⟩,
    dc_sum_lower_le_one, dc_upper_add_sum_lower_le_one, dc_upperSemicontinuous_sub⟩

end Dc
