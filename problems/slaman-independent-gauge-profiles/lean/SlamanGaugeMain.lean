/-
整题形式化（下）：Slaman 独立规范函数族
（problems/slaman-independent-gauge-profiles），接 SlamanGauge.lean（上）。
覆盖原文全部结论的后半：Hausdorff 规范测度 H^h 定义、1/4≤H^{h_x}(K_x)≤1、
H^{h_x}(K∖K_x)=0、迹等式 (2)、|ran I|=2^𝔠、K 零测、同胚、Borel S 时 A_S Borel，
主定理 sig_main 打包全部结论。路线按原文：质量分布下界、整块计数上界。
noncomputable 仅因 Nat.find、tsum、实数运算本身不可计算，无 noncomputable 实例构造
（公平硬币乘积测度为 Mathlib 的 Measure.infinitePi）。
-/
import MathlibEnv.SlamanGauge
import Mathlib.Probability.ProductMeasure
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.Instances.ENNReal.Lemmas

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Sig

/-! ## 4. Hausdorff 规范测度 -/

open Classical in
/-- 直径（无界集记为 2，避免 Mathlib 中无界集直径为 0 的约定）。 -/
noncomputable def sig_diam (s : Set ℝ) : ℝ :=
  if Bornology.IsBounded s then Metric.diam s else 2

lemma sig_diam_nonneg (s : Set ℝ) : 0 ≤ sig_diam s := by
  unfold sig_diam
  split_ifs with hs
  · exact Metric.diam_nonneg
  · norm_num

lemma sig_diam_of_bounded {s : Set ℝ} (hs : Bornology.IsBounded s) :
    sig_diam s = Metric.diam s := by
  unfold sig_diam
  exact if_pos hs

lemma sig_bounded_of_diam_le_one {s : Set ℝ} (h : sig_diam s ≤ 1) :
    Bornology.IsBounded s ∧ Metric.diam s ≤ 1 := by
  by_cases hb : Bornology.IsBounded s
  · exact ⟨hb, by rwa [sig_diam_of_bounded hb] at h⟩
  · unfold sig_diam at h
    rw [if_neg hb] at h
    norm_num at h

lemma sig_diam_empty : sig_diam (∅ : Set ℝ) = 0 := by
  rw [sig_diam_of_bounded Bornology.isBounded_empty, Metric.diam_empty]

/-- δ-截断规范测度。 -/
noncomputable def sig_Hhδ (h : ℝ → ℝ) (δ : ℝ) (A : Set ℝ) : ℝ≥0∞ :=
  ⨅ (U : ℕ → Set ℝ) (_ : A ⊆ ⋃ i, U i) (_ : ∀ i, sig_diam (U i) ≤ δ),
    ∑' i, ENNReal.ofReal (h (sig_diam (U i)))

/-- Hausdorff 规范测度 H^h。 -/
noncomputable def sig_Hh (h : ℝ → ℝ) (A : Set ℝ) : ℝ≥0∞ :=
  ⨆ δ > 0, sig_Hhδ h δ A

lemma sig_Hhδ_le_of_cover {h : ℝ → ℝ} {δ : ℝ} {A : Set ℝ}
    {U : ℕ → Set ℝ} (hA : A ⊆ ⋃ i, U i) (hd : ∀ i, sig_diam (U i) ≤ δ) :
    sig_Hhδ h δ A ≤ ∑' i, ENNReal.ofReal (h (sig_diam (U i))) :=
  le_trans (iInf_le _ U) (le_trans (iInf_le _ hA) (iInf_le _ hd))

lemma sig_Hhδ_le_Hh {h : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ) (A : Set ℝ) :
    sig_Hhδ h δ A ≤ sig_Hh h A :=
  le_iSup_of_le δ (le_iSup_of_le hδ le_rfl)

lemma sig_ennreal_le_of_forall_pos_le_add {a b : ℝ≥0∞}
    (h : ∀ ε : ℝ≥0∞, 0 < ε → ε ≠ ∞ → a ≤ b + ε) : a ≤ b := by
  by_contra hlt
  push Not at hlt
  obtain ⟨d, hbd, hda⟩ := exists_between hlt
  obtain ⟨ε, hε⟩ := exists_add_of_le hbd.le
  have hεpos : 0 < ε := by
    rcases eq_or_ne ε 0 with rfl | hne
    · simp at hε
      exact absurd hε (ne_of_gt hbd)
    · exact pos_iff_ne_zero.mpr hne
  have hεfin : ε ≠ ∞ := by
    intro htop
    rw [htop] at hε
    simp at hε
    rw [hε] at hda
    exact not_top_lt hda
  have := h ε hεpos hεfin
  rw [← hε] at this
  exact not_le_of_gt hda this

lemma sig_Hh_le_of_forall {h : ℝ → ℝ} {A : Set ℝ} {C : ℝ≥0∞}
    (hC : ∀ δ > 0, ∀ ε : ℝ≥0∞, 0 < ε → ε ≠ ∞ →
      ∃ U : ℕ → Set ℝ, A ⊆ ⋃ i, U i ∧ (∀ i, sig_diam (U i) ≤ δ) ∧
        (∑' i, ENNReal.ofReal (h (sig_diam (U i)))) ≤ C + ε) :
    sig_Hh h A ≤ C := by
  apply iSup_le
  intro δ
  apply iSup_le
  intro hδ
  apply sig_ennreal_le_of_forall_pos_le_add
  intro ε hε hε'
  obtain ⟨U, hA, hd, hcost⟩ := hC δ hδ ε hε hε'
  exact le_trans (sig_Hhδ_le_of_cover hA hd) hcost

lemma sig_Hh_mono {h : ℝ → ℝ} {A B : Set ℝ} (hAB : A ⊆ B) :
    sig_Hh h A ≤ sig_Hh h B := by
  apply iSup_le
  intro δ
  apply iSup_le
  intro hδ
  refine le_trans ?_ (sig_Hhδ_le_Hh hδ B)
  apply le_iInf
  intro U
  apply le_iInf
  intro hB
  apply le_iInf
  intro hd
  exact sig_Hhδ_le_of_cover (le_trans hAB hB) hd

lemma sig_exists_cover (δ : ℝ) (hδ : 0 < δ) :
    ∃ U : ℕ → Set ℝ, (∀ A : Set ℝ, A ⊆ ⋃ i, U i) ∧
      ∀ i, sig_diam (U i) ≤ δ := by
  obtain ⟨g, hg⟩ := Set.Countable.exists_surjective
    (s := (Set.univ : Set ℚ)) ⟨0, Set.mem_univ 0⟩ Set.countable_univ
  set f : ℕ → ℚ := fun i => (g i : ℚ) with hf_def
  have hf : Function.Surjective f := by
    intro q
    obtain ⟨i, hi⟩ := hg ⟨q, Set.mem_univ q⟩
    exact ⟨i, congrArg Subtype.val hi⟩
  refine ⟨fun i => Metric.ball (f i : ℝ) (δ / 2), ?_, ?_⟩
  · intro A a _
    obtain ⟨q, hq⟩ := exists_rat_btwn (show a - δ / 2 < a + δ / 2 by linarith)
    obtain ⟨i, hi⟩ := hf q
    refine Set.mem_iUnion.mpr ⟨i, ?_⟩
    rw [hi]
    simp only [Metric.mem_ball, Real.dist_eq]
    rw [abs_sub_lt_iff]
    constructor <;> linarith [hq.1, hq.2]
  · intro i
    rw [sig_diam_of_bounded Metric.isBounded_ball]
    calc Metric.diam (Metric.ball (f i : ℝ) (δ / 2)) ≤ 2 * (δ / 2) :=
          Metric.diam_ball (by linarith)
      _ = δ := by ring

lemma sig_Hhδ_exists_cover_approx {h : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (A : Set ℝ) {ε : ℝ≥0∞} (hε : 0 < ε) (hε' : ε ≠ ∞) :
    ∃ U : ℕ → Set ℝ, A ⊆ ⋃ i, U i ∧ (∀ i, sig_diam (U i) ≤ δ) ∧
      (∑' i, ENNReal.ofReal (h (sig_diam (U i)))) ≤ sig_Hhδ h δ A + ε := by
  by_cases hfin : sig_Hhδ h δ A = ∞
  · obtain ⟨U, hU, hd⟩ := sig_exists_cover δ hδ
    exact ⟨U, hU A, hd, by rw [hfin]; exact le_top⟩
  · by_contra hcon
    push Not at hcon
    have hle : sig_Hhδ h δ A + ε ≤ sig_Hhδ h δ A := by
      apply le_iInf
      intro U
      apply le_iInf
      intro hA
      apply le_iInf
      intro hd
      exact (hcon U hA hd).le
    have hlt : sig_Hhδ h δ A < sig_Hhδ h δ A + ε :=
      ENNReal.lt_add_right hfin (ne_of_gt hε)
    exact not_le_of_gt hlt hle

lemma sig_tsum_eps_half_le (ε : ℝ≥0∞) :
    ∑' i, ε * (1 / 2 : ℝ≥0∞) ^ (i + 1) ≤ ε := by
  apply ENNReal.tsum_le_of_sum_range_le
  intro n
  have key : ∀ n, (∑ i ∈ Finset.range n, ε * (1 / 2 : ℝ≥0∞) ^ (i + 1)) +
      ε * (1 / 2 : ℝ≥0∞) ^ n = ε := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        rw [Finset.sum_range_succ]
        have hhalf : ε * (1 / 2 : ℝ≥0∞) ^ (n + 1) +
            ε * (1 / 2 : ℝ≥0∞) ^ (n + 1) = ε * (1 / 2 : ℝ≥0∞) ^ n := by
          calc ε * (1 / 2 : ℝ≥0∞) ^ (n + 1) + ε * (1 / 2 : ℝ≥0∞) ^ (n + 1)
              = (2 * ε) * (1 / 2 : ℝ≥0∞) ^ (n + 1) := by ring
            _ = ε * ((2 * (1 / 2 : ℝ≥0∞)) * (1 / 2 : ℝ≥0∞) ^ n) := by
                rw [pow_succ]; ring
            _ = ε * (1 / 2 : ℝ≥0∞) ^ n := by
                have h2 : (2 : ℝ≥0∞) * (1 / 2) = 1 := by
                  rw [one_div]
                  exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
                calc ε * (2 * (1 / 2 : ℝ≥0∞) * (1 / 2) ^ n)
                    = ε * ((2 * (1 / 2 : ℝ≥0∞)) * (1 / 2) ^ n) := by ring
                  _ = ε * (1 / 2 : ℝ≥0∞) ^ n := by rw [h2, one_mul]
        calc (∑ i ∈ Finset.range n, ε * (1 / 2 : ℝ≥0∞) ^ (i + 1)) +
              ε * (1 / 2 : ℝ≥0∞) ^ (n + 1) + ε * (1 / 2 : ℝ≥0∞) ^ (n + 1)
            = ((∑ i ∈ Finset.range n, ε * (1 / 2 : ℝ≥0∞) ^ (i + 1)) +
              ε * (1 / 2 : ℝ≥0∞) ^ n) := by
              rw [add_assoc, hhalf]
          _ = ε := ih
  exact le_trans le_self_add (le_of_eq (key n))

lemma sig_Hh_iUnion_le {h : ℝ → ℝ} {A : ℕ → Set ℝ} :
    sig_Hh h (⋃ i, A i) ≤ ∑' i, sig_Hh h (A i) := by
  apply iSup_le
  intro δ
  apply iSup_le
  intro hδ
  apply sig_ennreal_le_of_forall_pos_le_add
  intro ε hε hε'
  have hchoice : ∀ i, ∃ U : ℕ → Set ℝ, A i ⊆ ⋃ j, U j ∧
      (∀ j, sig_diam (U j) ≤ δ) ∧
      (∑' j, ENNReal.ofReal (h (sig_diam (U j)))) ≤
        sig_Hhδ h δ (A i) + ε * (1 / 2 : ℝ≥0∞) ^ (i + 1) := by
    intro i
    apply sig_Hhδ_exists_cover_approx hδ
    · exact ENNReal.mul_pos (ne_of_gt hε) (pow_ne_zero _ (by norm_num))
    · exact ENNReal.mul_ne_top hε' (by simp)
  choose U hA hd hcost using hchoice
  refine le_trans (sig_Hhδ_le_of_cover (U :=
    fun n => U (Nat.pairEquiv.symm n).1 (Nat.pairEquiv.symm n).2) ?_ ?_) ?_
  · intro a ha
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ha
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hA i hi)
    refine Set.mem_iUnion.mpr ⟨Nat.pairEquiv (i, j), ?_⟩
    simp only [Equiv.symm_apply_apply]
    exact hj
  · intro n
    exact hd _ _
  · calc ∑' n, ENNReal.ofReal
          (h (sig_diam (U (Nat.pairEquiv.symm n).1 (Nat.pairEquiv.symm n).2)))
        = (∑' i, ∑' j, ENNReal.ofReal (h (sig_diam (U i j))) : ℝ≥0∞) :=
          (Equiv.tsum_eq Nat.pairEquiv.symm
            (fun p : ℕ × ℕ =>
              ENNReal.ofReal (h (sig_diam (U p.1 p.2))))).trans
            (tsum_prod (f := fun i j =>
              ENNReal.ofReal (h (sig_diam (U i j)))))
      _ ≤ ∑' i, (sig_Hhδ h δ (A i) + ε * (1 / 2 : ℝ≥0∞) ^ (i + 1)) :=
          by exact tsum_le_tsum (fun i => hcost i)
      _ = (∑' i, sig_Hhδ h δ (A i)) +
            ∑' i, ε * (1 / 2 : ℝ≥0∞) ^ (i + 1) := ENNReal.tsum_add
      _ ≤ (∑' i, sig_Hh h (A i)) + ε :=
          add_le_add (tsum_le_tsum fun i => sig_Hhδ_le_Hh hδ (A i))
            (sig_tsum_eps_half_le ε)

lemma sig_le_Hh_of_cover_bound {h : ℝ → ℝ} {A : Set ℝ} {c : ℝ≥0∞}
    (hc : ∀ U : ℕ → Set ℝ, A ⊆ ⋃ i, U i →
      (∀ i, sig_diam (U i) ≤ 1) →
      c ≤ ∑' i, ENNReal.ofReal (h (sig_diam (U i)))) :
    c ≤ sig_Hh h A := by
  refine le_trans ?_ (sig_Hhδ_le_Hh one_pos A)
  apply le_iInf
  intro U
  apply le_iInf
  intro hA
  apply le_iInf
  intro hd
  exact hc U hA hd


/-! ## 5. 纤维与补集的测度估计 -/

/-- 前缀 σ 的零延拓。 -/
def sig_ext (k : ℕ) (σ : Fin k → Bool) (i : ℕ) : Bool :=
  if h : i < k then σ ⟨i, h⟩ else false

/-- 长度 k 的 Cantor 区间。 -/
noncomputable def sig_interval (k : ℕ) (σ : Fin k → Bool) : Set ℝ :=
  Set.Icc (sig_c (sig_ext k σ)) (sig_c (sig_ext k σ) + (1 / 3 : ℝ) ^ k)

lemma sig_c_mem_interval {k : ℕ} {z : ℕ → Bool} :
    sig_c z ∈ sig_interval k (fun i => z i) := by
  have hle : sig_c (sig_ext k (fun i => z i)) ≤ sig_c z := by
    apply Summable.tsum_le_tsum _ (sig_c_summable _) (sig_c_summable _)
    intro i
    by_cases hi : i < k
    · simp [sig_ext, hi]
    · have hfalse : sig_ext k (fun i => z i) i = false := by
        simp [sig_ext, hi]
      rw [hfalse]
      simp only [Bool.false_eq_true, ↓reduceIte, zero_div]
      exact sig_c_term_nonneg z i
  have h := sig_c_abs_sub_le (z := z) (w := sig_ext k (fun i => z i))
    (k := k) (by intro i hi; simp [sig_ext, hi])
  rw [abs_sub_le_iff] at h
  exact ⟨hle, by linarith [h.1]⟩

lemma sig_diam_interval_le (k : ℕ) (σ : Fin k → Bool) :
    sig_diam (sig_interval k σ) ≤ (1 / 3 : ℝ) ^ k := by
  unfold sig_interval
  rw [sig_diam_of_bounded (Metric.isBounded_Icc _ _), Real.diam_Icc (by
    have : (0 : ℝ) ≤ (1 / 3) ^ k := by positivity
    linarith)]
  simp

/-- 有限覆盖转 ℕ 指标覆盖（对 Finset 归纳）。 -/
lemma sig_finite_cover_nat {α : Type*} [DecidableEq α] {P : Finset α}
    {I : α → Set ℝ}
    {h : ℝ → ℝ} (h0 : h 0 = 0) :
    ∃ U : ℕ → Set ℝ, (⋃ σ ∈ P, I σ) ⊆ ⋃ i, U i ∧
      (∑' i, ENNReal.ofReal (h (sig_diam (U i)))) =
        ∑ σ ∈ P, ENNReal.ofReal (h (sig_diam (I σ))) ∧
      ∀ δ : ℝ, 0 ≤ δ → (∀ σ ∈ P, sig_diam (I σ) ≤ δ) →
        ∀ i, sig_diam (U i) ≤ δ := by
  induction P using Finset.induction with
  | empty =>
      refine ⟨fun _ => ∅, by simp, ?_, ?_⟩
      · simp [sig_diam_empty, h0]
      · intro δ hδ _ i
        rw [sig_diam_empty]
        exact hδ
  | insert σ P hσ ih =>
      obtain ⟨U, hcover, hcost, hdiam⟩ := ih
      refine ⟨fun i => if i = 0 then I σ else U (i - 1), ?_, ?_, ?_⟩
      · rw [Finset.set_biUnion_insert]
        apply Set.union_subset
        · exact Set.subset_iUnion_of_subset 0 (by simp)
        · exact le_trans hcover (Set.iUnion_subset fun i =>
            Set.subset_iUnion_of_subset (i + 1) (by simp))
      · show (∑' i, ENNReal.ofReal
              (h (sig_diam (if i = 0 then I σ else U (i - 1))))) = _
        have htsum := tsum_eq_zero_add'
          (f := fun i => ENNReal.ofReal
            (h (sig_diam (if i = 0 then I σ else U (i - 1)))))
          CompleteLattice.summable
        rw [htsum, Finset.sum_insert hσ]
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false,
          ↓reduceIte, Nat.add_one_sub_one]
        rw [hcost]
      · intro δ hδ hI i
        by_cases hi : i = 0
        · simp only [hi, ↓reduceIte]
          exact hI σ (Finset.mem_insert_self σ P)
        · simp only [hi, ↓reduceIte]
          exact hdiam δ hδ (fun τ hτ => hI τ (Finset.mem_insert_of_mem hτ))
            (i - 1)

/-- 区间覆盖代价估计：card 个长度 k 区间代价至多 card·h_x(3^{-k})。 -/
lemma sig_interval_cover_cost {x : ℕ → Bool} {k : ℕ}
    {P : Finset (Fin k → Bool)} :
    (∑ σ ∈ P, ENNReal.ofReal (sig_h x (sig_diam (sig_interval k σ)))) ≤
      P.card * ENNReal.ofReal (sig_h x ((1 / 3 : ℝ) ^ k)) := by
  calc (∑ σ ∈ P, ENNReal.ofReal (sig_h x (sig_diam (sig_interval k σ))))
      ≤ ∑ _σ ∈ P, ENNReal.ofReal (sig_h x ((1 / 3 : ℝ) ^ k)) := by
        apply Finset.sum_le_sum
        intro σ _
        apply ENNReal.ofReal_le_ofReal
        exact (sig_h_strictMonoOn x).monotoneOn
          (Set.mem_Ici.mpr (sig_diam_nonneg _))
          (Set.mem_Ici.mpr (by positivity)) (sig_diam_interval_le k σ)
    _ = P.card * ENNReal.ofReal (sig_h x ((1 / 3 : ℝ) ^ k)) := by
        rw [Finset.sum_const, nsmul_eq_mul]

lemma sig_h_grid (x : ℕ → Bool) (k : ℕ) :
    sig_h x ((1 / 3 : ℝ) ^ k) =
      (1 + (1 / 3 : ℝ) ^ k) * (1 / 2 : ℝ) ^ (sig_b x k) := by
  rw [sig_h_eq_of_le (by
    calc (1 / 3 : ℝ) ^ k ≤ (1 / 3) ^ 0 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.zero_le k)
      _ = 1 := by norm_num), sig_g_grid]

/-- K_x 上界：H^{h_x}(K_x) ≤ 1。 -/
lemma sig_Hh_Kx_le (x : ℕ → Bool) :
    sig_Hh (sig_h x) (sig_Kx x) ≤ 1 := by
  classical
  apply sig_Hh_le_of_forall
  intro δ hδ ε hε hεfin
  have hlim : Tendsto (fun k : ℕ => (1 / 3 : ℝ) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h1 : ∀ᶠ k in atTop, (1 / 3 : ℝ) ^ k < δ :=
    hlim.eventually (Iio_mem_nhds hδ)
  have h2 : ∀ᶠ k in atTop, ENNReal.ofReal ((1 / 3 : ℝ) ^ k) < ε := by
    have hc : Tendsto (fun k : ℕ => ENNReal.ofReal ((1 / 3 : ℝ) ^ k))
        atTop (𝓝 0) := by
      have := (ENNReal.continuous_ofReal.tendsto 0).comp hlim
      simpa only [ENNReal.ofReal_zero, Function.comp_def] using this
    exact hc.eventually (Iio_mem_nhds hε)
  obtain ⟨k, hkδ, hkε⟩ := (h1.and h2).exists
  set P := Finset.univ.filter
    (fun σ : Fin k → Bool => ∃ y, ∀ i (hi : i < k), sig_z x y i = σ ⟨i, hi⟩)
    with hP
  have hcard : P.card ≤ 2 ^ (sig_b x k) := by
    have hinj : Set.InjOn
        (fun σ : Fin k → Bool =>
          fun p : {p // p ∈ (Finset.range k).filter (sig_Free x)} =>
            σ ⟨p.1, Finset.mem_range.mp (Finset.mem_filter.mp p.2).1⟩) P := by
      intro σ hσ τ hτ heq
      rw [hP, Finset.mem_coe, Finset.mem_filter] at hσ hτ
      obtain ⟨y, hy⟩ := hσ.2
      obtain ⟨v, hv⟩ := hτ.2
      funext ⟨i, hi⟩
      by_cases hf : sig_Free x i
      · have := congrFun heq ⟨i, Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr hi, hf⟩⟩
        exact this
      · by_cases hm : i = sig_T (sig_stageOf i)
        · rw [← hy i hi, ← hv i hi]
          unfold sig_z
          rw [if_pos hm, if_pos hm]
        · rw [← hy i hi, ← hv i hi]
          unfold sig_z
          rw [if_neg hm, if_neg hm, if_neg hf, if_neg hf]
    calc P.card ≤ Fintype.card
            ({p // p ∈ (Finset.range k).filter (sig_Free x)} → Bool) :=
          Finset.card_le_card_of_injOn _ (fun σ _ => Finset.mem_univ _) hinj
      _ = 2 ^ (sig_b x k) := by
          simp [sig_b]
  obtain ⟨U, hcover, hcost, hdiam⟩ :=
    sig_finite_cover_nat (P := P) (I := sig_interval k) (sig_h_zero x)
  refine ⟨U, ?_, fun i => hdiam δ hδ.le (fun σ _ =>
    le_trans (sig_diam_interval_le k σ) hkδ.le) i, ?_⟩
  · intro r hr
    obtain ⟨y, -, rfl⟩ := hr
    apply hcover
    refine Set.mem_iUnion₂.mpr ⟨fun i => sig_z x y i, ?_,
      sig_c_mem_interval⟩
    rw [hP]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨y, fun i hi => rfl⟩⟩
  · rw [hcost]
    calc (∑ σ ∈ P, ENNReal.ofReal (sig_h x (sig_diam (sig_interval k σ))))
        ≤ P.card * ENNReal.ofReal (sig_h x ((1 / 3 : ℝ) ^ k)) :=
          sig_interval_cover_cost
      _ ≤ (2 ^ (sig_b x k) : ℝ≥0∞) *
            ENNReal.ofReal (sig_h x ((1 / 3 : ℝ) ^ k)) := by
          exact mul_le_mul (by exact_mod_cast hcard) le_rfl bot_le bot_le
      _ = ENNReal.ofReal (1 + (1 / 3 : ℝ) ^ k) := by
          have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by
            simp only [ENNReal.ofReal_ofNat]
          rw [sig_h_grid, h2, ← ENNReal.ofReal_pow (two_pos.le : (0 : ℝ) ≤ 2) _, ← ENNReal.ofReal_mul
            (pow_nonneg (two_pos.le : (0 : ℝ) ≤ 2) (sig_b x k))]
          congr 1
          rw [mul_comm ((2 : ℝ) ^ _), mul_assoc, ← mul_pow,
            show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_pow, mul_one]
      _ = 1 + ENNReal.ofReal ((1 / 3 : ℝ) ^ k) := by
          rw [ENNReal.ofReal_add (by norm_num) (by positivity),
            ENNReal.ofReal_one]
      _ ≤ 1 + ε := by gcongr

/-- E_{x,j}：与 x 在前 j 位已不同的纤维之并。 -/
noncomputable def sig_E (x : ℕ → Bool) (j : ℕ) : Set ℝ :=
  ⋃ u ∈ {u | ∃ i < j, u i ≠ x i}, sig_Kx u

/-- 补集消失：j ≥ 1 时 H^{h_x}(E_{x,j}) = 0。 -/
lemma sig_Hh_E (x : ℕ → Bool) {j : ℕ} (hj : 1 ≤ j) :
    sig_Hh (sig_h x) (sig_E x j) = 0 := by
  classical
  apply le_antisymm _ bot_le
  apply sig_Hh_le_of_forall
  intro δ hδ ε hε hεfin
  have hlim3 : Tendsto (fun m : ℕ => (1 / 3 : ℝ) ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hlim2 : Tendsto (fun m : ℕ => ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + 1)))
      atTop (𝓝 0) := by
    have h : Tendsto (fun m : ℕ => (1 / 2 : ℝ) ^ (m + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
        (by norm_num)).comp (tendsto_add_atTop_nat 1)
    have := (ENNReal.continuous_ofReal.tendsto 0).comp h
    simpa only [ENNReal.ofReal_zero, Function.comp_def] using this
  obtain ⟨m, hmδ, hmε, hmj⟩ := ((hlim3.eventually (Iio_mem_nhds hδ)).and
    ((hlim2.eventually (Iio_mem_nhds hε)).and
      (eventually_ge_atTop j))).exists
  set s := sig_code x (m + 1) with hs
  set L := sig_bs m s with hL
  set N := sig_bs m (s + 1) with hN
  have hNge : m ≤ N := by
    rw [hN]
    have h1 := sig_bs_ge m (s + 1)
    have h2 := sig_T_ge m
    omega
  set P := Finset.univ.filter (fun σ : Fin N → Bool =>
    ∃ u y, (∃ i < j, u i ≠ x i) ∧
      ∀ i (hi : i < N), sig_z u y i = σ ⟨i, hi⟩) with hP
  have hcard : P.card ≤ 2 ^ L := by
    have hinj : Set.InjOn
        (fun σ : Fin N → Bool => fun i : Fin L =>
          σ ⟨i.1, lt_of_lt_of_le i.2 (by
            rw [hN, sig_bs_succ]
            omega)⟩) P := by
      intro σ hσ τ hτ heq
      rw [hP, Finset.mem_coe, Finset.mem_filter] at hσ hτ
      obtain ⟨u, y, hu, hσ'⟩ := hσ.2
      obtain ⟨v, w, hv, hτ'⟩ := hτ.2
      funext ⟨i, hi⟩
      by_cases hiL : i < L
      · have := congrFun heq ⟨i, hiL⟩
        exact this
      · have hzero : ∀ u y, (∃ i < j, u i ≠ x i) → sig_z u y i = false := by
          intro u y hu
          apply sig_z_zero_block (m := m) (s := s)
          · intro hcode
            have hne : sig_code u (m + 1) ≠ sig_code x (m + 1) :=
              sig_code_ne_of_ne (j := j) (m := m + 1) (by omega) (by
                obtain ⟨i, hij, hne⟩ := hu
                exact ⟨i, hij, hne⟩)
            exact hne hcode.symm
          · rw [hs]; exact sig_code_lt x _
          · exact le_of_not_gt hiL
          · exact hi
        rw [← hσ' i hi, ← hτ' i hi, hzero u y hu, hzero v w hv]
    calc P.card ≤ Fintype.card (Fin L → Bool) :=
          Finset.card_le_card_of_injOn _ (fun σ _ => Finset.mem_univ _) hinj
      _ = 2 ^ L := by simp
  obtain ⟨U, hcover, hcost, hdiam⟩ :=
    sig_finite_cover_nat (P := P) (I := sig_interval N) (sig_h_zero x)
  refine ⟨U, ?_, fun i => hdiam δ hδ.le (fun σ _ =>
    le_trans (sig_diam_interval_le N σ)
      (le_trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) hNge)
        hmδ.le)) i, ?_⟩
  · intro r hr
    obtain ⟨u, hu, hr'⟩ := Set.mem_iUnion₂.mp hr
    obtain ⟨y, -, rfl⟩ := hr'
    apply hcover
    refine Set.mem_iUnion₂.mpr ⟨fun i => sig_z u y i, ?_,
      sig_c_mem_interval⟩
    rw [hP]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ⟨u, y, hu, fun i hi => rfl⟩⟩
  · rw [hcost]
    have hbN : sig_ell m s ≤ sig_b x N := sig_b_block_ge x m
    have hle : sig_h x ((1 / 3 : ℝ) ^ N) ≤
        2 * (1 / 2 : ℝ) ^ (sig_ell m s) := by
      rw [sig_h_grid]
      exact mul_le_mul
        (by
          have h1 : (1 / 3 : ℝ) ^ N ≤ 1 :=
            pow_le_one₀ (by norm_num) (by norm_num)
          linarith)
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) hbN)
        (pow_nonneg (div_nonneg zero_le_one two_pos.le) _) (by norm_num)
    calc (∑ σ ∈ P, ENNReal.ofReal (sig_h x (sig_diam (sig_interval N σ))))
        ≤ P.card * ENNReal.ofReal (sig_h x ((1 / 3 : ℝ) ^ N)) :=
          sig_interval_cover_cost
      _ ≤ (2 ^ L : ℝ≥0∞) *
            ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ (sig_ell m s)) := by
          exact mul_le_mul (by exact_mod_cast hcard)
            (ENNReal.ofReal_le_ofReal hle) bot_le bot_le
      _ = ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + 1)) := by
          have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by
            simp only [ENNReal.ofReal_ofNat]
          rw [h2, ← ENNReal.ofReal_pow (two_pos.le : (0 : ℝ) ≤ 2) _,
            ← ENNReal.ofReal_mul (pow_nonneg (two_pos.le : (0 : ℝ) ≤ 2) L)]
          congr 1
          have hell : sig_ell m s = L + m + 2 := rfl
          have hL : (2 : ℝ) ^ L * (1 / 2) ^ L = 1 := by
            rw [← mul_pow, show (2 : ℝ) * (1 / 2) = 1 by ring, one_pow]
          rw [hell, show L + m + 2 = L + (m + 2) by ring, pow_add]
          calc (2 : ℝ) ^ L * (2 * ((1 / 2) ^ L * (1 / 2) ^ (m + 2)))
              = ((2 : ℝ) ^ L * (1 / 2) ^ L) * (2 * (1 / 2) ^ (m + 2)) := by
                ring
            _ = (1 / 2) ^ (m + 1) := by
                rw [hL, one_mul, pow_succ]
                ring
      _ ≤ 0 + ε := by
          rw [zero_add]
          exact hmε.le

/-- H^{h_x}(K ∖ K_x) = 0。 -/
lemma sig_Hh_compl (x : ℕ → Bool) :
    sig_Hh (sig_h x) (sig_K \ sig_Kx x) = 0 := by
  apply le_antisymm _ bot_le
  have hsub : sig_K \ sig_Kx x ⊆ ⋃ j, sig_E x (j + 1) := by
    rintro r ⟨hrK, hrx⟩
    obtain ⟨⟨u, y⟩, rfl⟩ := hrK
    have hux : u ≠ x := by
      intro h
      apply hrx
      rw [← h]
      exact ⟨y, Set.mem_univ y, rfl⟩
    obtain ⟨i, hi⟩ : ∃ i, u i ≠ x i := by
      by_contra h
      push Not at h
      exact hux (funext h)
    refine Set.mem_iUnion.mpr ⟨i, ?_⟩
    exact Set.mem_iUnion₂.mpr ⟨u, ⟨i, by omega, hi⟩,
      ⟨y, Set.mem_univ y, rfl⟩⟩
  calc sig_Hh (sig_h x) (sig_K \ sig_Kx x)
      ≤ sig_Hh (sig_h x) (⋃ j, sig_E x (j + 1)) := sig_Hh_mono hsub
    _ ≤ ∑' j, sig_Hh (sig_h x) (sig_E x (j + 1)) := sig_Hh_iUnion_le
    _ = 0 := by
        simp [sig_Hh_E x (Nat.le_add_left 1 _)]


/-- 公平硬币测度（质量分布用）。 -/
noncomputable def sig_coin : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.count

instance : IsProbabilityMeasure sig_coin := by
  constructor
  show ((1 / 2 : ℝ≥0∞) • Measure.count) Set.univ = 1
  rw [Measure.smul_apply, smul_eq_mul, ← Finset.coe_univ,
    Measure.count_apply_finset]
  simp only [Finset.card_univ, Fintype.card_bool, Nat.cast_ofNat]
  rw [one_div, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]

/-- y 空间上的乘积测度。 -/
noncomputable def sig_μ : Measure (ℕ → Bool) :=
  Measure.infinitePi (fun _ => sig_coin)

instance : IsProbabilityMeasure sig_μ := by
  unfold sig_μ
  infer_instance

lemma sig_coin_singleton (a : Bool) : sig_coin {a} = 1 / 2 := by
  simp [sig_coin]

lemma sig_μ_cylinder (b : ℕ) (t : ℕ → Bool) :
    sig_μ {y | ∀ j < b, y j = t j} = (1 / 2 : ℝ≥0∞) ^ b := by
  have heq : {y : ℕ → Bool | ∀ j < b, y j = t j} =
      Set.pi (↑(Finset.range b)) (fun j => {t j}) := by
    ext y
    simp [Set.mem_pi]
  rw [heq]
  exact (Measure.infinitePi_pi (μ := fun _ => sig_coin)
    (s := Finset.range b) (t := fun j => {t j})
    (fun j _ => measurableSet_singleton _)).trans
    (by simp [sig_coin_singleton])

lemma sig_μ_singleton (y : ℕ → Bool) : sig_μ {y} = 0 := by
  apply le_antisymm _ bot_le
  apply sig_ennreal_le_of_forall_pos_le_add
  intro ε hε _
  have hlim : Tendsto (fun b : ℕ => (1 / 2 : ℝ≥0∞) ^ b) atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
  obtain ⟨b, hb⟩ := (hlim.eventually (Iio_mem_nhds hε)).exists
  calc sig_μ {y} ≤ sig_μ {w | ∀ j < b, w j = y j} :=
        measure_mono (fun w hw j _ => by
          rw [Set.mem_singleton_iff] at hw
          rw [hw])
    _ = (1 / 2 : ℝ≥0∞) ^ b := sig_μ_cylinder b y
    _ ≤ 0 + ε := by rw [zero_add]; exact hb.le

/-- 三个实数两两距离在 [d, d] 内不可能（d>0）。 -/
lemma sig_three_points {a b c d : ℝ} (hd : 0 < d)
    (hab : d ≤ |a - b|) (hbc : d ≤ |b - c|) (hac : d ≤ |a - c|)
    (hab' : |a - b| ≤ d) (hbc' : |b - c| ≤ d) (hac' : |a - c| ≤ d) :
    False := by
  rw [abs_le] at hab' hbc' hac'
  rcases le_abs.mp hab with h | h <;> rcases le_abs.mp hbc with h' | h' <;>
    rcases le_abs.mp hac with h'' | h'' <;> linarith

/-- K_x 下界：1/4 ≤ H^{h_x}(K_x)（质量分布）。 -/
lemma sig_Hh_Kx_lower (x : ℕ → Bool) :
    (1 / 4 : ℝ≥0∞) ≤ sig_Hh (sig_h x) (sig_Kx x) := by
  classical
  apply sig_le_Hh_of_cover_bound
  intro U hcover hdiam
  set k : ℕ → ℕ := fun i => sig_kOf (sig_diam (U i)) with hk
  set P : ∀ i, Finset (Fin (k i) → Bool) := fun i =>
    if sig_diam (U i) = 0 then ∅ else
      Finset.univ.filter (fun σ : Fin (k i) → Bool =>
        ∃ z, (∀ j (hj : j < k i), z j = σ ⟨j, hj⟩) ∧ sig_c z ∈ U i) with hP
  set D : ∀ i, (Fin (k i) → Bool) → Set (ℕ → Bool) := fun i σ =>
    {y | ∀ j (hj : j < k i), sig_z x y j = σ ⟨j, hj⟩} with hD
  have hcard : ∀ i, (P i).card ≤ 2 := by
    intro i
    by_cases hd0 : sig_diam (U i) = 0
    · simp [hP, hd0]
    · have hdpos : 0 < sig_diam (U i) :=
        lt_of_le_of_ne (sig_diam_nonneg _) (Ne.symm hd0)
      by_contra hcon
      push Not at hcon
      obtain ⟨T, hTsub, hTcard⟩ :=
        Finset.exists_subset_card_eq (show 3 ≤ (P i).card by omega)
      obtain ⟨σ, τ, ρ, hστ, hσρ, hτρ, rfl⟩ := Finset.card_eq_three.mp hTcard
      have hmem : ∀ θ ∈ ({σ, τ, ρ} : Finset (Fin (k i) → Bool)),
          ∃ z, (∀ j (hj : j < k i), z j = θ ⟨j, hj⟩) ∧ sig_c z ∈ U i := by
        intro θ hθ
        have := hTsub hθ
        simp only [hP, if_neg hd0, Finset.mem_filter, Finset.mem_univ,
          true_and] at this
        exact this
      obtain ⟨zσ, hzσ, hσU⟩ := hmem σ (by simp)
      obtain ⟨zτ, hzτ, hτU⟩ := hmem τ (by simp)
      obtain ⟨zρ, hzρ, hρU⟩ := hmem ρ (by simp)
      have hsep : ∀ θ φ : Fin (k i) → Bool, θ ≠ φ →
          ∀ z w : ℕ → Bool,
          (∀ j (hj : j < k i), z j = θ ⟨j, hj⟩) →
          (∀ j (hj : j < k i), w j = φ ⟨j, hj⟩) →
          (1 / 3 : ℝ) ^ (k i) ≤ |sig_c z - sig_c w| := by
        intro θ φ hθφ z w hz hw
        obtain ⟨j, hjk, hj⟩ :
            ∃ j, ∃ hjk : j < k i, θ ⟨j, hjk⟩ ≠ φ ⟨j, hjk⟩ := by
          by_contra h
          push Not at h
          exact hθφ (funext fun ⟨j, hjk⟩ => h j hjk)
        set j0 := Nat.find (p := fun j => ∃ hjk : j < k i,
          θ ⟨j, hjk⟩ ≠ φ ⟨j, hjk⟩) ⟨j, hjk, hj⟩ with hj0
        obtain ⟨hj0k, hj0ne⟩ := Nat.find_spec
          (p := fun j => ∃ hjk : j < k i, θ ⟨j, hjk⟩ ≠ φ ⟨j, hjk⟩)
          ⟨j, hjk, hj⟩
        have hbefore : ∀ t < j0, z t = w t := by
          intro t ht
          by_contra hne
          have htk : t < k i := lt_trans ht hj0k
          have : θ ⟨t, htk⟩ ≠ φ ⟨t, htk⟩ := by
            intro heq
            apply hne
            rw [hz t htk, hw t htk, heq]
          exact Nat.find_min ⟨j, hjk, hj⟩ ht ⟨htk, this⟩
        have hdiff : z j0 ≠ w j0 := by
          rw [hz j0 hj0k, hw j0 hj0k]
          exact hj0ne
        calc (1 / 3 : ℝ) ^ (k i) ≤ (1 / 3) ^ (j0 + 1) :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
          _ ≤ |sig_c z - sig_c w| := sig_c_separation hbefore hdiff
      have hub : ∀ z w : ℕ → Bool, sig_c z ∈ U i → sig_c w ∈ U i →
          |sig_c z - sig_c w| ≤ (1 / 3 : ℝ) ^ (k i) := by
        intro z w hz hw
        have hbdd := (sig_bounded_of_diam_le_one (hdiam i)).1
        have hdle : sig_diam (U i) ≤ (1 / 3 : ℝ) ^ (k i) :=
          sig_kOf_upper hdpos (hdiam i)
        calc |sig_c z - sig_c w| = dist (sig_c z) (sig_c w) := by
              rw [Real.dist_eq]
          _ ≤ Metric.diam (U i) := Metric.dist_le_diam_of_mem hbdd hz hw
          _ = sig_diam (U i) := (sig_diam_of_bounded hbdd).symm
          _ ≤ (1 / 3 : ℝ) ^ (k i) := hdle
      exact sig_three_points (by positivity)
        (hsep σ τ hστ zσ zτ hzσ hzτ) (hsep τ ρ hτρ zτ zρ hzτ hzρ)
        (hsep σ ρ hσρ zσ zρ hzσ hzρ)
        (hub zσ zτ hσU hτU) (hub zτ zρ hτU hρU) (hub zσ zρ hσU hρU)
  have hDμ : ∀ i σ, sig_μ (D i σ) ≤ (1 / 2 : ℝ≥0∞) ^ (sig_b x (k i)) := by
    intro i σ
    rcases (D i σ).eq_empty_or_nonempty with hempty | ⟨y0, hy0⟩
    · rw [hempty]
      simp
    · calc sig_μ (D i σ)
          ≤ sig_μ {y | ∀ j < sig_b x (k i), y j = y0 j} := by
            apply measure_mono
            intro y hy j hj
            obtain ⟨p, hpk, hfree, hbp⟩ := sig_exists_free_b_eq hj
            have hy' : sig_z x y p = σ ⟨p, hpk⟩ := hy p hpk
            have hy0' : sig_z x y0 p = σ ⟨p, hpk⟩ := hy0 p hpk
            rw [sig_z_free hfree] at hy' hy0'
            rw [← hbp]
            rw [hy', hy0']
        _ = (1 / 2 : ℝ≥0∞) ^ (sig_b x (k i)) := sig_μ_cylinder _ _
  have hμ1 : (1 : ℝ≥0∞) ≤
      ∑' i, (P i).card * (1 / 2 : ℝ≥0∞) ^ (sig_b x (k i)) := by
    have hcoverμ : (Set.univ : Set (ℕ → Bool)) ⊆
        (⋃ i, {y | sig_diam (U i) = 0 ∧ sig_F x y ∈ U i}) ∪
          ⋃ i, ⋃ σ ∈ P i, D i σ := by
      intro y _
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcover ⟨y, Set.mem_univ y, rfl⟩)
      by_cases hd0 : sig_diam (U i) = 0
      · exact Or.inl (Set.mem_iUnion.mpr ⟨i, hd0, hi⟩)
      · refine Or.inr (Set.mem_iUnion.mpr ⟨i, ?_⟩)
        refine Set.mem_iUnion₂.mpr ⟨fun j => sig_z x y j, ?_, ?_⟩
        · simp only [hP, if_neg hd0, Finset.mem_filter, Finset.mem_univ,
            true_and]
          exact ⟨sig_z x y, fun j _ => rfl, hi⟩
        · intro j _
          rfl
    have hE0 : sig_μ (⋃ i, {y | sig_diam (U i) = 0 ∧ sig_F x y ∈ U i}) = 0 := by
      apply le_antisymm _ bot_le
      calc sig_μ (⋃ i, {y | sig_diam (U i) = 0 ∧ sig_F x y ∈ U i})
          ≤ ∑' i, sig_μ {y | sig_diam (U i) = 0 ∧ sig_F x y ∈ U i} :=
            measure_iUnion_le _
        _ = 0 := by
            have hzero : ∀ i, sig_μ
                {y | sig_diam (U i) = 0 ∧ sig_F x y ∈ U i} = 0 := by
              intro i
              rcases {y | sig_diam (U i) = 0 ∧ sig_F x y ∈ U i}.eq_empty_or_nonempty
                with hempty | ⟨y0, hy0⟩
              · rw [hempty]; simp
              · apply le_antisymm _ bot_le
                calc sig_μ {y | sig_diam (U i) = 0 ∧ sig_F x y ∈ U i}
                    ≤ sig_μ {y0} := by
                      apply measure_mono
                      rintro y ⟨hd0, hyU⟩
                      have hbdd := (sig_bounded_of_diam_le_one (hdiam i)).1
                      have hdist : dist (sig_F x y) (sig_F x y0) ≤ 0 := by
                        calc dist (sig_F x y) (sig_F x y0)
                            ≤ Metric.diam (U i) :=
                              Metric.dist_le_diam_of_mem hbdd hyU hy0.2
                          _ = sig_diam (U i) := (sig_diam_of_bounded hbdd).symm
                          _ = 0 := hd0
                      have heq : sig_F x y = sig_F x y0 :=
                        dist_le_zero.mp hdist
                      exact Set.mem_singleton_iff.mpr (sig_F_injective heq).2
                  _ = 0 := sig_μ_singleton y0
            simp [hzero]
    calc (1 : ℝ≥0∞) = sig_μ Set.univ := by
          rw [measure_univ]
      _ ≤ sig_μ ((⋃ i, {y | sig_diam (U i) = 0 ∧ sig_F x y ∈ U i}) ∪
            ⋃ i, ⋃ σ ∈ P i, D i σ) := measure_mono hcoverμ
      _ ≤ sig_μ (⋃ i, {y | sig_diam (U i) = 0 ∧ sig_F x y ∈ U i}) +
            sig_μ (⋃ i, ⋃ σ ∈ P i, D i σ) := measure_union_le _ _
      _ = sig_μ (⋃ i, ⋃ σ ∈ P i, D i σ) := by rw [hE0, zero_add]
      _ ≤ ∑' i, sig_μ (⋃ σ ∈ P i, D i σ) := measure_iUnion_le _
      _ ≤ ∑' i, ∑ σ ∈ P i, sig_μ (D i σ) :=
          tsum_le_tsum fun i => measure_biUnion_finset_le _ _
      _ ≤ ∑' i, (P i).card * (1 / 2 : ℝ≥0∞) ^ (sig_b x (k i)) := by
          apply tsum_le_tsum
          intro i
          calc ∑ σ ∈ P i, sig_μ (D i σ)
              ≤ ∑ _σ ∈ P i, (1 / 2 : ℝ≥0∞) ^ (sig_b x (k i)) :=
                Finset.sum_le_sum fun σ _ => hDμ i σ
            _ = (P i).card * (1 / 2 : ℝ≥0∞) ^ (sig_b x (k i)) := by
                rw [Finset.sum_const, nsmul_eq_mul]
  calc (1 / 4 : ℝ≥0∞) = (1 / 4) * 1 := by ring
    _ ≤ (1 / 4) * ∑' i, (P i).card * (1 / 2 : ℝ≥0∞) ^ (sig_b x (k i)) := by
        gcongr
    _ = ∑' i, (1 / 4) * ((P i).card * (1 / 2 : ℝ≥0∞) ^ (sig_b x (k i))) :=
        ENNReal.tsum_mul_left.symm
    _ ≤ ∑' i, ENNReal.ofReal (sig_h x (sig_diam (U i))) := by
        apply tsum_le_tsum
        intro i
        by_cases hd0 : sig_diam (U i) = 0
        · simp [hP, hd0]
        · have hdpos : 0 < sig_diam (U i) :=
            lt_of_le_of_ne (sig_diam_nonneg _) (Ne.symm hd0)
          have hreal : (1 / 2 : ℝ) * (1 / 2) ^ (sig_b x (k i)) ≤
              sig_h x (sig_diam (U i)) := by
            calc (1 / 2 : ℝ) * (1 / 2) ^ (sig_b x (k i))
                = (1 / 2) ^ (sig_b x (k i) + 1) := by
                  rw [pow_succ']
              _ ≤ (1 / 2) ^ (sig_b x (k i + 1)) :=
                  pow_le_pow_of_le_one (by norm_num) (by norm_num)
                    (sig_b_le_b_add x (k i) 1)
              _ ≤ sig_g x (sig_diam (U i)) :=
                  (sig_g_bounds hdpos (hdiam i)).1
              _ ≤ sig_h x (sig_diam (U i)) := by
                  rw [sig_h_eq_of_le (hdiam i)]
                  have h1 : (0 : ℝ) ≤ sig_diam (U i) * sig_g x (sig_diam (U i)) :=
                    mul_nonneg (sig_diam_nonneg _)
                      (sig_g_nonneg (sig_diam_nonneg _))
                  linarith
          calc (1 / 4 : ℝ≥0∞) *
                ((P i).card * (1 / 2 : ℝ≥0∞) ^ (sig_b x (k i)))
              ≤ (1 / 4) * (2 * (1 / 2 : ℝ≥0∞) ^ (sig_b x (k i))) := by
                gcongr
                exact_mod_cast hcard i
            _ = (1 / 2 : ℝ≥0∞) * (1 / 2) ^ (sig_b x (k i)) := by
                have h14 : (1 / 4 : ℝ≥0∞) = ENNReal.ofReal (1 / 4) := by
                  norm_num [ENNReal.ofReal_div_of_pos]
                have h12 : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
                  norm_num [ENNReal.ofReal_div_of_pos]
                rw [← mul_assoc, h14, h12,
                  show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
                  ← ENNReal.ofReal_mul
                    (div_nonneg zero_le_one
                      (le_trans two_pos.le (by norm_num : (2 : ℝ) ≤ 4)))]
                congr 2
                ring
            _ = ENNReal.ofReal ((1 / 2 : ℝ) * (1 / 2) ^ (sig_b x (k i))) := by
                rw [ENNReal.ofReal_mul
                  (div_nonneg zero_le_one two_pos.le),
                  ENNReal.ofReal_pow (div_nonneg zero_le_one two_pos.le) _,
                  show (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) by
                    rw [ENNReal.ofReal_div_of_pos two_pos]
                    simp only [ENNReal.ofReal_one, ENNReal.ofReal_ofNat]]
            _ ≤ ENNReal.ofReal (sig_h x (sig_diam (U i))) :=
                ENNReal.ofReal_le_ofReal hreal


/-! ## 6. 迹等式、基数与 Borel 性 -/

/-- 规范函数（gauge）。 -/
def sig_IsGauge (h : ℝ → ℝ) : Prop :=
  Continuous h ∧ StrictMonoOn h (Set.Ici 0) ∧ h 0 = 0 ∧
    ∀ r > 0, 0 < h r

lemma sig_h_isGauge (x : ℕ → Bool) : sig_IsGauge (sig_h x) :=
  ⟨sig_h_continuous x, sig_h_strictMonoOn x, sig_h_zero x,
    fun _ hr => sig_h_pos hr⟩

/-- I(A) = {gauge h : H^h(A) > 0}。 -/
noncomputable def sig_I (A : Set ℝ) : Set (ℝ → ℝ) :=
  {h | sig_IsGauge h ∧ 0 < sig_Hh h A}

/-- A_S = ⋃_{x∈S} K_x。 -/
noncomputable def sig_A (S : Set (ℕ → Bool)) : Set ℝ :=
  ⋃ x ∈ S, sig_Kx x

lemma sig_Hh_congr {h h' : ℝ → ℝ} {A : Set ℝ}
    (hagree : ∀ r ≥ 0, h r = h' r) : sig_Hh h A = sig_Hh h' A := by
  have hδ : ∀ δ ≤ 1, sig_Hhδ h δ A = sig_Hhδ h' δ A := by
    intro δ hδ
    have hcost : ∀ U : ℕ → Set ℝ,
        (∑' i, ENNReal.ofReal (h (sig_diam (U i)))) =
          ∑' i, ENNReal.ofReal (h' (sig_diam (U i))) := by
      intro U
      apply tsum_congr
      intro i
      rw [hagree _ (sig_diam_nonneg _)]
    unfold sig_Hhδ
    congr 1
    funext U
    congr 1
    funext hA
    congr 1
    funext hd
    exact hcost U
  have hanti : ∀ {g : ℝ → ℝ} {δ₁ δ₂ : ℝ}, δ₁ ≤ δ₂ →
      sig_Hhδ g δ₂ A ≤ sig_Hhδ g δ₁ A := by
    intro g δ₁ δ₂ hle
    apply le_iInf; intro U; apply le_iInf; intro hA; apply le_iInf; intro hd
    exact sig_Hhδ_le_of_cover hA (fun i => le_trans (hd i) hle)
  apply le_antisymm
  · apply iSup_le; intro δ; apply iSup_le; intro hδpos
    by_cases hδle : δ ≤ 1
    · rw [hδ δ hδle]
      exact sig_Hhδ_le_Hh hδpos A
    · push Not at hδle
      calc sig_Hhδ h δ A ≤ sig_Hhδ h 1 A := hanti hδle.le
        _ = sig_Hhδ h' 1 A := hδ 1 le_rfl
        _ ≤ sig_Hh h' A := sig_Hhδ_le_Hh one_pos A
  · apply iSup_le; intro δ; apply iSup_le; intro hδpos
    by_cases hδle : δ ≤ 1
    · rw [← hδ δ hδle]
      exact sig_Hhδ_le_Hh hδpos A
    · push Not at hδle
      calc sig_Hhδ h' δ A ≤ sig_Hhδ h' 1 A := hanti hδle.le
        _ = sig_Hhδ h 1 A := (hδ 1 le_rfl).symm
        _ ≤ sig_Hh h A := sig_Hhδ_le_Hh one_pos A

/-- x ↦ h_x 单射。 -/
lemma sig_h_injective : Function.Injective sig_h := by
  intro x u heq
  by_contra hne
  have hpos : 0 < sig_Hh (sig_h x) (sig_Kx u) := by
    rw [heq]
    exact lt_of_lt_of_le (by norm_num) (sig_Hh_Kx_lower u)
  have hsub : sig_Kx u ⊆ sig_K \ sig_Kx x := by
    intro r hr
    exact ⟨sig_Kx_subset_K u hr, fun hrx =>
      Set.disjoint_left.mp (sig_Kx_disjoint hne) hrx hr⟩
  have hzero : sig_Hh (sig_h x) (sig_Kx u) = 0 :=
    le_antisymm (by
      calc sig_Hh (sig_h x) (sig_Kx u)
          ≤ sig_Hh (sig_h x) (sig_K \ sig_Kx x) := sig_Hh_mono hsub
        _ = 0 := sig_Hh_compl x) bot_le
  rw [hzero] at hpos
  exact lt_irrefl 0 hpos

/-- x ↦ h_x|_[0,1] 单射。 -/
lemma sig_gaugeMap_injective : Function.Injective sig_gaugeMap := by
  intro x u heq
  apply sig_h_injective
  funext r
  by_cases hr : r ≤ 1
  · by_cases hr0 : 0 ≤ r
    · have := congrFun (congrArg DFunLike.coe heq) ⟨r, hr0, hr⟩
      exact this
    · push Not at hr0
      have hz : ∀ z : ℕ → Bool, sig_h z r = 0 := by
        intro z
        rw [sig_h_eq_of_le hr]
        unfold sig_g
        rw [if_pos hr0.le]
        simp
      rw [hz x, hz u]
  · push Not at hr
    rw [sig_h_eq_of_ge hr.le, sig_h_eq_of_ge hr.le]

/-- 迹等式 (2)：I(A_S) ∩ {h_x} = {h_x : x ∈ S}。 -/
lemma sig_trace (S : Set (ℕ → Bool)) :
    sig_I (sig_A S) ∩ Set.range sig_h = sig_h '' S := by
  ext h
  constructor
  · rintro ⟨⟨-, hpos⟩, x, rfl⟩
    refine ⟨x, ?_, rfl⟩
    by_contra hxS
    have hsub : sig_A S ⊆ sig_K \ sig_Kx x := by
      intro r hr
      obtain ⟨u, huS, hru⟩ := Set.mem_iUnion₂.mp hr
      refine ⟨sig_Kx_subset_K u hru, fun hrx => ?_⟩
      have hux : u = x := by
        by_contra hne
        exact Set.disjoint_left.mp (sig_Kx_disjoint hne) hru hrx
      exact hxS (hux ▸ huS)
    have hzero : sig_Hh (sig_h x) (sig_A S) = 0 :=
      le_antisymm (by
        calc sig_Hh (sig_h x) (sig_A S)
            ≤ sig_Hh (sig_h x) (sig_K \ sig_Kx x) := sig_Hh_mono hsub
          _ = 0 := sig_Hh_compl x) bot_le
    rw [hzero] at hpos
    exact lt_irrefl 0 hpos
  · rintro ⟨x, hxS, rfl⟩
    refine ⟨⟨sig_h_isGauge x, ?_⟩, x, rfl⟩
    calc (0 : ℝ≥0∞) < 1 / 4 := by norm_num
      _ ≤ sig_Hh (sig_h x) (sig_Kx x) := sig_Hh_Kx_lower x
      _ ≤ sig_Hh (sig_h x) (sig_A S) :=
          sig_Hh_mono (fun r hr => Set.mem_iUnion₂.mpr ⟨x, hxS, hr⟩)

/-- S ↦ I(A_S) 单射。 -/
lemma sig_I_A_injective :
    Function.Injective (fun S : Set (ℕ → Bool) => sig_I (sig_A S)) := by
  intro S T heq
  have himg : sig_h '' S = sig_h '' T := by
    have heq' : sig_I (sig_A S) = sig_I (sig_A T) := heq
    rw [← sig_trace S, ← sig_trace T, heq']
  ext x
  constructor <;> intro hx
  · have : sig_h x ∈ sig_h '' T := himg ▸ ⟨x, hx, rfl⟩
    obtain ⟨u, huT, hu⟩ := this
    rwa [sig_h_injective hu] at huT
  · have : sig_h x ∈ sig_h '' S := himg.symm ▸ ⟨x, hx, rfl⟩
    obtain ⟨u, huS, hu⟩ := this
    rwa [sig_h_injective hu] at huS

open Cardinal in
/-- |ran I| = 2^𝔠。 -/
lemma sig_card_range_I : #(Set.range sig_I) = 2 ^ 𝔠 := by
  apply le_antisymm
  · -- 上界：I(A) 由 gauge 在 ℚ 上的限制决定
    have hupper : #(Set.range sig_I) ≤ #(Set (ℚ → ℝ)) := by
      apply Cardinal.mk_le_of_injective
        (f := fun J : Set.range sig_I =>
          (fun h : ℝ → ℝ => fun q : ℚ => h q) ''
            {h | h ∈ J.1 ∧ sig_IsGauge h})
      rintro ⟨J, A, rfl⟩ ⟨J', B, rfl⟩ heq
      have heq' : (fun h : ℝ → ℝ => fun q : ℚ => h q) ''
            {h | h ∈ sig_I A ∧ sig_IsGauge h} =
          (fun h : ℝ → ℝ => fun q : ℚ => h q) ''
            {h | h ∈ sig_I B ∧ sig_IsGauge h} := heq
      apply Subtype.ext
      ext h
      constructor <;> intro hh
      · have hmem : (fun q : ℚ => h q) ∈
            (fun h : ℝ → ℝ => fun q : ℚ => h q) ''
              {h | h ∈ sig_I B ∧ sig_IsGauge h} := by
          rw [← heq']
          exact ⟨h, ⟨hh, hh.1⟩, rfl⟩
        obtain ⟨h', ⟨hh', hgauge'⟩, hrestrict⟩ := hmem
        have heqhh : h' = h := by
          apply Continuous.ext_on Rat.denseRange_cast
            hgauge'.1 hh.1.1
          rintro r ⟨q, rfl⟩
          exact congrFun hrestrict q
        rwa [heqhh] at hh'
      · have hmem : (fun q : ℚ => h q) ∈
            (fun h : ℝ → ℝ => fun q : ℚ => h q) ''
              {h | h ∈ sig_I A ∧ sig_IsGauge h} := by
          rw [heq']
          exact ⟨h, ⟨hh, hh.1⟩, rfl⟩
        obtain ⟨h', ⟨hh', hgauge'⟩, hrestrict⟩ := hmem
        have heqhh : h' = h := by
          apply Continuous.ext_on Rat.denseRange_cast
            hgauge'.1 hh.1.1
          rintro r ⟨q, rfl⟩
          exact congrFun hrestrict q
        rwa [heqhh] at hh'
    calc #(Set.range sig_I) ≤ #(Set (ℚ → ℝ)) := hupper
      _ = 2 ^ 𝔠 := by
          rw [Cardinal.mk_set, Cardinal.mk_arrow, Cardinal.mk_real,
            Cardinal.mk_eq_aleph0 ℚ, Cardinal.lift_id, Cardinal.lift_id]
          show (2 : Cardinal) ^ (𝔠 ^ ℵ₀) = 2 ^ 𝔠
          unfold Cardinal.continuum
          rw [← Cardinal.power_mul, Cardinal.aleph0_mul_aleph0]
  · -- 下界：S ↦ I(A_S) 单射
    have hlower : #(Set (ℕ → Bool)) ≤ #(Set.range sig_I) := by
      apply Cardinal.mk_le_of_injective
        (f := fun S : Set (ℕ → Bool) =>
          (⟨sig_I (sig_A S), sig_A S, rfl⟩ : Set.range sig_I))
      intro S T heq
      apply sig_I_A_injective
      exact congrArg Subtype.val heq
    calc (2 : Cardinal) ^ 𝔠 = #(Set (ℕ → Bool)) := by
          rw [Cardinal.mk_set, Cardinal.mk_arrow, Cardinal.mk_bool,
            Cardinal.mk_nat, Cardinal.lift_id, Cardinal.lift_id]
          rfl
      _ ≤ #(Set.range sig_I) := hlower

/-- K 的 Lebesgue 测度为零。 -/
lemma sig_K_null : MeasureTheory.volume sig_K = 0 := by
  apply le_antisymm _ bot_le
  apply sig_ennreal_le_of_forall_pos_le_add
  intro ε hε _
  have hlim : Tendsto (fun k : ℕ => ENNReal.ofReal ((2 / 3 : ℝ) ^ k))
      atTop (𝓝 0) := by
    have h : Tendsto (fun k : ℕ => (2 / 3 : ℝ) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have := (ENNReal.continuous_ofReal.tendsto 0).comp h
    simpa only [ENNReal.ofReal_zero, Function.comp_def] using this
  obtain ⟨k, hk⟩ := (hlim.eventually (Iio_mem_nhds hε)).exists
  have hsub : sig_K ⊆ ⋃ σ ∈ (Finset.univ : Finset (Fin k → Bool)),
      sig_interval k σ := by
    rintro r ⟨⟨x, y⟩, rfl⟩
    exact Set.mem_iUnion₂.mpr ⟨fun i => sig_z x y i, Finset.mem_univ _,
      sig_c_mem_interval⟩
  calc MeasureTheory.volume sig_K
      ≤ MeasureTheory.volume
          (⋃ σ ∈ (Finset.univ : Finset (Fin k → Bool)), sig_interval k σ) :=
        measure_mono hsub
    _ ≤ ∑ σ ∈ (Finset.univ : Finset (Fin k → Bool)),
          MeasureTheory.volume (sig_interval k σ) :=
        measure_biUnion_finset_le _ _
    _ ≤ (2 ^ k : ℝ≥0∞) * ENNReal.ofReal ((1 / 3 : ℝ) ^ k) := by
        calc ∑ σ ∈ (Finset.univ : Finset (Fin k → Bool)),
              MeasureTheory.volume (sig_interval k σ)
            ≤ ∑ _σ ∈ (Finset.univ : Finset (Fin k → Bool)),
                ENNReal.ofReal ((1 / 3 : ℝ) ^ k) := by
              apply Finset.sum_le_sum
              intro σ _
              unfold sig_interval
              rw [Real.volume_Icc]
              apply ENNReal.ofReal_le_ofReal
              simp
          _ = (2 ^ k : ℝ≥0∞) * ENNReal.ofReal ((1 / 3 : ℝ) ^ k) := by
              rw [Finset.sum_const, nsmul_eq_mul]
              simp
    _ = ENNReal.ofReal ((2 / 3 : ℝ) ^ k) := by
        have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by
            simp only [ENNReal.ofReal_ofNat]
        rw [h2, ← ENNReal.ofReal_pow (two_pos.le : (0 : ℝ) ≤ 2) _,
          ← ENNReal.ofReal_mul (pow_nonneg (two_pos.le : (0 : ℝ) ≤ 2) k), ← mul_pow]
        congr 1
        ring
    _ ≤ 0 + ε := by rw [zero_add]; exact hk.le

/-- F 作为到 K 的同胚。 -/
noncomputable def sig_homeo : ((ℕ → Bool) × (ℕ → Bool)) ≃ₜ sig_K := by
  haveI : CompactSpace ((ℕ → Bool) × (ℕ → Bool)) := by
    infer_instance
  exact Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective
      (fun p : (ℕ → Bool) × (ℕ → Bool) =>
        (⟨sig_F p.1 p.2, ⟨p, rfl⟩⟩ : sig_K))
      ⟨fun p q hpq => by
        have hval : sig_F p.1 p.2 = sig_F q.1 q.2 :=
          congrArg Subtype.val hpq
        have := sig_F_injective hval
        exact Prod.ext this.1 this.2,
       fun ⟨r, ⟨p, hp⟩⟩ => ⟨p, by
        apply Subtype.ext
        exact hp⟩⟩)
    (by
      apply Continuous.subtype_mk
      exact sig_F_continuous)

lemma sig_homeo_apply (p : (ℕ → Bool) × (ℕ → Bool)) :
    (sig_homeo p : ℝ) = sig_F p.1 p.2 := rfl

/-- Borel S 时 A_S Borel。 -/
lemma sig_A_borel {S : Set (ℕ → Bool)} (hS : MeasurableSet S) :
    MeasurableSet (sig_A S) := by
  have heq : sig_A S = Subtype.val '' (sig_homeo '' (S ×ˢ Set.univ)) := by
    ext r
    constructor
    · intro hr
      obtain ⟨x, hxS, hr'⟩ := Set.mem_iUnion₂.mp hr
      obtain ⟨y, -, rfl⟩ := hr'
      exact ⟨sig_homeo (x, y), ⟨(x, y), ⟨hxS, Set.mem_univ y⟩, rfl⟩, rfl⟩
    · rintro ⟨⟨r, hrK⟩, ⟨⟨x, y⟩, ⟨hxS, -⟩, hhomeo⟩, hrfl⟩
      have hFr : sig_F x y = r := congrArg Subtype.val hhomeo
      have hrr : r = _ := hrfl
      subst hrr
      rw [← hFr]
      exact Set.mem_iUnion₂.mpr ⟨x, hxS, ⟨y, Set.mem_univ y, rfl⟩⟩
  rw [heq]
  apply (MeasurableEmbedding.measurableSet_image
    (MeasurableEmbedding.subtype_coe
      sig_K_compact.isClosed.measurableSet)).mpr
  apply (MeasurableEmbedding.measurableSet_image
    sig_homeo.measurableEmbedding).mpr
  exact hS.prod MeasurableSet.univ

/-- 主定理：Slaman Problem 1(1) 的肯定回答（原文全部结论）。 -/
theorem sig_main :
    ∃ K : Set ℝ, ∃ F : (ℕ → Bool) → (ℕ → Bool) → ℝ,
      ∃ h : (ℕ → Bool) → ℝ → ℝ,
      ∃ G : (ℕ → Bool) →
        BoundedContinuousFunction (Set.Icc (0 : ℝ) 1) ℝ,
      IsCompact K ∧ K ⊆ Set.Icc 0 1 ∧ MeasureTheory.volume K = 0 ∧
      (∃ e : ((ℕ → Bool) × (ℕ → Bool)) ≃ₜ K,
        ∀ p, (e p : ℝ) = F p.1 p.2) ∧
      Continuous G ∧ Function.Injective G ∧
      (∀ x r (hr : r ∈ Set.Icc (0 : ℝ) 1), G x ⟨r, hr⟩ = h x r) ∧
      (∀ x, sig_IsGauge (h x) ∧
        (∀ r, 0 < r → r ≤ 1 / 2 → h x (2 * r) ≤ 8 * h x r) ∧
        Tendsto (fun r => h x r / r) (𝓝[>] 0) atTop ∧
        0 < sig_Hh (h x) ((fun y => F x y) '' Set.univ) ∧
        sig_Hh (h x) ((fun y => F x y) '' Set.univ) < ∞ ∧
        sig_Hh (h x) (K \ (fun y => F x y) '' Set.univ) = 0) ∧
      (∀ S : Set (ℕ → Bool),
        sig_I (⋃ x ∈ S, (fun y => F x y) '' Set.univ) ∩ Set.range h =
          h '' S) ∧
      Cardinal.mk (Set.range sig_I) = 2 ^ Cardinal.continuum ∧
      (∀ S : Set (ℕ → Bool), MeasurableSet S →
        MeasurableSet (⋃ x ∈ S, (fun y => F x y) '' Set.univ)) := by
  refine ⟨sig_K, sig_F, sig_h, sig_gaugeMap, sig_K_compact, ?_, sig_K_null,
    ⟨sig_homeo, sig_homeo_apply⟩, sig_gaugeMap_continuous,
    sig_gaugeMap_injective, fun x r hr => rfl, fun x =>
      ⟨sig_h_isGauge x, fun r hr0 hr => sig_h_doubling hr0 hr,
        sig_h_div_tendsto x,
        lt_of_lt_of_le (by norm_num) (sig_Hh_Kx_lower x),
        lt_of_le_of_lt (sig_Hh_Kx_le x) (by norm_num),
        sig_Hh_compl x⟩, fun S => sig_trace S, sig_card_range_I,
    fun S hS => sig_A_borel hS⟩
  rintro r ⟨p, rfl⟩
  exact sig_F_mem p.1 p.2

end Sig
