import LocalToGlobalSubmeasureSeparation
import Mathlib.Basic.ENNReal.Inv
import Mathlib.Basic.NNReal.Defs
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Kwela–Leonetti, Density-like and generalized density ideals,
Journal of Symbolic Logic 87 (2022), §6, Question 5.
DOI: 10.1017/jsl.2021.95.

Every density-like lsc submeasure has a bounded strongly-density-like
lsc submeasure with the same exhaustive ideal; one uniform witnessing
constant is 1/4. We use the previously verified submeasure definition.

A simplified scaling function is the supremum of capped linear
functions: h(t) = sup_n min(q_n, (q_n/r_n)*t), q_n = 2^(-n).
This treats infinite submeasure values directly in ENNReal, avoids
piecewise interpolation, and preserves all required strict thresholds.
-/

open Set Filter Topology
open scoped ENNReal NNReal

namespace StrongDensityLike

open LocalToGlobalSubmeasureSeparation (Submeasure IsSetIdeal)

def Threshold (φ : Submeasure ℕ) (ε δ : ℝ≥0) : Prop :=
  ∀ F : ℕ → Set ℕ, (∀ n, (F n).Finite) →
    (∀ i j, i ≠ j → Disjoint (F i) (F j)) →
    (∀ n, φ (F n) < (δ : ℝ≥0∞)) →
    ∃ I : Set ℕ, I.Infinite ∧ φ (⋃ i ∈ I, F i) < (ε : ℝ≥0∞)

def DensityLike (φ : Submeasure ℕ) : Prop :=
  ∀ ε : ℝ≥0, 0 < ε → ∃ δ : ℝ≥0, 0 < δ ∧ Threshold φ ε δ

def StronglyDensityLike (φ : Submeasure ℕ) : Prop :=
  ∃ c : ℝ≥0, 0 < c ∧ ∀ ε : ℝ≥0, 0 < ε → Threshold φ ε (c * ε)

def LscIio (φ : Submeasure ℕ) : Prop :=
  ∀ A : Set ℕ, Tendsto (fun m : ℕ => φ (A ∩ Iio m)) atTop (𝓝 (φ A))

def Exh (φ : Submeasure ℕ) : Set (Set ℕ) :=
  {A | Tendsto (fun m : ℕ => φ (A \ Iio m)) atTop (𝓝 0)}

theorem lscFinite_iff_lscIio (φ : Submeasure ℕ) :
    φ.LscFinite ↔ LscIio φ := by
  have hs (A : Set ℕ) :
      (⨆ F : {F : Set ℕ // F.Finite ∧ F ⊆ A}, φ F.val) =
        ⨆ n : ℕ, φ (A ∩ Iio n) := by
    apply le_antisymm
    · apply iSup_le
      intro F
      obtain ⟨n, hn⟩ := F.property.1.bddAbove
      have hsub : F.val ⊆ A ∩ Iio (n + 1) :=
        fun x hx => ⟨F.property.2 hx, Nat.lt_succ_of_le (hn hx)⟩
      exact (φ.monotone hsub).trans (le_iSup (fun k : ℕ => φ (A ∩ Iio k)) (n + 1))
    · apply iSup_le
      intro n
      let F : {F : Set ℕ // F.Finite ∧ F ⊆ A} :=
        ⟨A ∩ Iio n, (finite_Iio n).subset inter_subset_right, inter_subset_left⟩
      exact le_iSup (fun G : {F : Set ℕ // F.Finite ∧ F ⊆ A} => φ G.val) F
  have ht (A : Set ℕ) :
      Tendsto (fun n : ℕ => φ (A ∩ Iio n)) atTop (𝓝 (⨆ n : ℕ, φ (A ∩ Iio n))) := by
    apply tendsto_atTop_iSup
    intro a b hab
    exact φ.monotone (inter_subset_inter_right A (Iio_subset_Iio hab))
  constructor
  · intro h A
    rw [h A, hs A]
    exact ht A
  · intro h A
    rw [hs A]
    exact tendsto_nhds_unique (h A) (ht A)

theorem threshold_mono {φ : Submeasure ℕ} {ε δ δ' : ℝ≥0}
    (h : Threshold φ ε δ) (hle : δ' ≤ δ) : Threshold φ ε δ' := by
  intro F hfin hdis hs
  exact h F hfin hdis (fun k => (hs k).trans_le (ENNReal.coe_le_coe.mpr hle))

/-- Positive dyadic target values. -/
noncomputable def q (n : ℕ) : ℝ≥0 := (1 / 2) ^ n

theorem q_zero : q 0 = 1 := by simp [q]
theorem q_pos (n : ℕ) : 0 < q n := pow_pos (by norm_num) _
theorem q_succ (n : ℕ) : q (n + 1) = q n / 2 := by
  simp [q, pow_succ, div_eq_mul_inv]
theorem q_succ_lt (n : ℕ) : q (n + 1) < q n := by
  rw [q_succ]
  exact div_lt_self (q_pos n) (by norm_num)
theorem q_antitone : Antitone q := antitone_nat_of_succ_le (fun n => (q_succ_lt n).le)
theorem q_le_one (n : ℕ) : q n ≤ 1 := by
  rw [← q_zero]
  exact q_antitone (Nat.zero_le _)
theorem q_small {ε : ℝ≥0} (hε : 0 < ε) : ∃ n : ℕ, q n < ε :=
  NNReal.exists_pow_lt_of_lt_one hε (by norm_num)

theorem q_small_enn {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ n : ℕ, (q n : ℝ≥0∞) < ε := by
  by_cases htop : ε = ⊤
  · exact ⟨0, by rw [htop]; exact ENNReal.coe_lt_top⟩
  · obtain ⟨n, hn⟩ := q_small (ENNReal.toNNReal_pos hε.ne' htop)
    exact ⟨n, by rw [← ENNReal.coe_toNNReal htop]; exact ENNReal.coe_lt_coe.mpr hn⟩

/-- Every finite positive ε≤1 lies between two consecutive
dyadic levels, with the lower endpoint included. -/
theorem dyadic_interval {ε : ℝ≥0} (hε : 0 < ε) (hle : ε ≤ 1) :
    ∃ n : ℕ, q n ≤ ε ∧ ε < 2 * q n := by
  classical
  have he : ∃ n : ℕ, q n ≤ ε := (q_small hε).imp (fun _ h => h.le)
  let n := Nat.find he
  refine ⟨n, Nat.find_spec he, ?_⟩
  cases hn : n with
  | zero =>
    rw [q_zero]
    exact hle.trans_lt (by norm_num)
  | succ k =>
    have hnot : ¬ q k ≤ ε := Nat.find_min he (by change k < n; rw [hn]; exact Nat.lt_succ_self k)
    have hk : ε < q k := lt_of_not_ge hnot
    rw [q_succ]
    calc
      ε < q k := hk
      _ = 2 * (q k / 2) := by ring

/-- Package all of the chosen thresholds (none is an additional
hypothesis). -/
structure ScaleData (φ : Submeasure ℕ) where
  r : ℕ → ℝ≥0
  pos : ∀ n, 0 < r n
  initial : r 0 = 1
  shrink : ∀ n, r (n + 1) ≤ r n / 4
  good : ∀ n, Threshold φ (r n) (r (n + 1))

noncomputable def radius (φ : Submeasure ℕ) (hd : DensityLike φ) :
    ℕ → {r : ℝ≥0 // 0 < r}
  | 0 => ⟨1, by norm_num⟩
  | n + 1 =>
    let a := radius φ hd n
    let d := Classical.choose (hd a.val a.property)
    let hd' := Classical.choose_spec (hd a.val a.property)
    ⟨min (a.val / 4) (d / 2), lt_min (div_pos a.property (by norm_num))
      (div_pos hd'.1 (by norm_num))⟩

noncomputable def chooseScale (φ : Submeasure ℕ) (hd : DensityLike φ) :
    ScaleData φ where
  r := fun n => (radius φ hd n).val
  pos := fun n => (radius φ hd n).property
  initial := rfl
  shrink := fun n => by
    rw [radius]
    exact min_le_left _ _
  good := fun n => by
    let a := radius φ hd n
    let d := Classical.choose (hd a.val a.property)
    have hd' := Classical.choose_spec (hd a.val a.property)
    apply threshold_mono hd'.2
    change min (a.val / 4) (d / 2) ≤ d
    exact (min_le_right _ _).trans (div_le_self (show 0 ≤ d from hd'.1.le) (by norm_num))

variable {φ : Submeasure ℕ}

theorem div4_le_div2 (a : ℝ≥0) : a / 4 ≤ a / 2 :=
  (div_le_div_iff₀ (by norm_num) (by norm_num)).mpr (by gcongr; norm_num)


theorem ScaleData.r_le_q (S : ScaleData φ) (n : ℕ) : S.r n ≤ q n := by
  induction n with
  | zero => rw [S.initial, q_zero]
  | succ n ih =>
    rw [q_succ]
    calc
      S.r (n + 1) ≤ S.r n / 4 := S.shrink n
      _ ≤ S.r n / 2 := div4_le_div2 _
      _ ≤ q n / 2 := by gcongr

theorem ScaleData.r_small_enn (S : ScaleData φ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ n, (S.r n : ℝ≥0∞) < ε := by
  obtain ⟨n, hn⟩ := q_small_enn hε
  exact ⟨n, (ENNReal.coe_le_coe.mpr (S.r_le_q n)).trans_lt hn⟩

noncomputable def slope (S : ScaleData φ) (n : ℕ) : ℝ≥0 := q n / S.r n

theorem slope_pos (S : ScaleData φ) (n : ℕ) : 0 < slope S n :=
  div_pos (q_pos n) (S.pos n)

theorem slope_mul_radius (S : ScaleData φ) (n : ℕ) :
    slope S n * S.r n = q n := div_mul_cancel₀ _ (S.pos n).ne'

theorem slope_mono (S : ScaleData φ) : Monotone (slope S) := by
  apply monotone_nat_of_le_succ
  intro n
  unfold slope
  apply (div_le_div_iff₀ (S.pos n) (S.pos (n + 1))).mpr
  rw [q_succ]
  calc
    q n * S.r (n + 1) ≤ q n * (S.r n / 4) :=
      mul_le_mul_right (S.shrink n) _
    _ ≤ q n * (S.r n / 2) := mul_le_mul_right (div4_le_div2 _) _
    _ = (q n / 2) * S.r n := by ring

/-- A bounded rescaling on the entire extended nonnegative reals. -/
noncomputable def h (S : ScaleData φ) (t : ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ n : ℕ, min (q n : ℝ≥0∞) ((slope S n : ℝ≥0∞) * t)

theorem h_zero (S : ScaleData φ) : h S 0 = 0 := by
  simp [h]

theorem h_mono (S : ScaleData φ) : Monotone (h S) := by
  intro a b hab
  apply iSup_mono
  intro n
  exact min_le_min_left _ (mul_le_mul_right hab _)

theorem h_bounded (S : ScaleData φ) (t : ℝ≥0∞) : h S t ≤ 1 := by
  apply iSup_le
  intro n
  exact (min_le_left _ _).trans (by exact_mod_cast q_le_one n)

theorem min_add_subadditive (c a b : ℝ≥0∞) :
    min c (a + b) ≤ min c a + min c b := by
  by_cases ha : c ≤ a
  · rw [min_eq_left ha]
    exact (min_le_left _ _).trans le_self_add
  · by_cases hb : c ≤ b
    · rw [min_eq_left hb]
      exact (min_le_left _ _).trans le_add_self
    · rw [min_eq_right (le_of_lt (lt_of_not_ge ha)),
        min_eq_right (le_of_lt (lt_of_not_ge hb))]
      exact min_le_right _ _

theorem h_subadditive (S : ScaleData φ) (a b : ℝ≥0∞) :
    h S (a + b) ≤ h S a + h S b := by
  apply iSup_le
  intro n
  calc
    min (q n : ℝ≥0∞) ((slope S n : ℝ≥0∞) * (a + b))
        ≤ min (q n : ℝ≥0∞) ((slope S n : ℝ≥0∞) * a) +
          min (q n : ℝ≥0∞) ((slope S n : ℝ≥0∞) * b) := by
      rw [mul_add]
      apply min_add_subadditive
    _ ≤ h S a + h S b := add_le_add
      (le_iSup (fun k : ℕ => min (q k : ℝ≥0∞) ((slope S k : ℝ≥0∞) * a)) n)
      (le_iSup (fun k : ℕ => min (q k : ℝ≥0∞) ((slope S k : ℝ≥0∞) * b)) n)

/-- Every component preserves arbitrary suprema, even at infinity;
the two indexed suprema commute. -/
theorem h_iSup (S : ScaleData φ) {ι : Type*} (f : ι → ℝ≥0∞) :
    h S (⨆ i, f i) = ⨆ i, h S (f i) := by
  change (⨆ n : ℕ, (q n : ℝ≥0∞) ⊓ ((slope S n : ℝ≥0∞) * ⨆ i, f i)) =
    ⨆ i, ⨆ n : ℕ, (q n : ℝ≥0∞) ⊓ ((slope S n : ℝ≥0∞) * f i)
  simp_rw [ENNReal.mul_iSup, inf_iSup_eq]
  exact iSup_comm

theorem slope_mul_radius_enn (S : ScaleData φ) (n : ℕ) :
    (slope S n : ℝ≥0∞) * (S.r n : ℝ≥0∞) = (q n : ℝ≥0∞) := by
  rw [← ENNReal.coe_mul, slope_mul_radius]

/-- A uniform upper bound around radius r_n: earlier caps have smaller
slope, later caps have height at most q_(n+1). -/
theorem h_le_max (S : ScaleData φ) (n : ℕ) (t : ℝ≥0∞) :
    h S t ≤ max ((slope S n : ℝ≥0∞) * t) (q (n + 1) : ℝ≥0∞) := by
  apply iSup_le
  intro k
  by_cases hkn : k ≤ n
  · exact (min_le_right _ _).trans ((mul_le_mul_left
      (ENNReal.coe_le_coe.mpr (slope_mono S hkn)) t).trans (le_max_left _ _))
  · have hk : n + 1 ≤ k := Nat.succ_le_of_lt (lt_of_not_ge hkn)
    exact (min_le_left _ _).trans ((ENNReal.coe_le_coe.mpr
      (q_antitone hk)).trans (le_max_right _ _))

theorem h_at_radius (S : ScaleData φ) (n : ℕ) :
    h S (S.r n : ℝ≥0∞) = (q n : ℝ≥0∞) := by
  apply le_antisymm
  · have hb := h_le_max S n (S.r n : ℝ≥0∞)
    rw [slope_mul_radius_enn, max_eq_left (ENNReal.coe_le_coe.mpr (q_succ_lt n).le)] at hb
    exact hb
  · have hl := le_iSup (fun k : ℕ => min (q k : ℝ≥0∞)
      ((slope S k : ℝ≥0∞) * (S.r n : ℝ≥0∞))) n
    rw [slope_mul_radius_enn, min_self] at hl
    exact hl

theorem h_lt_of_lt_radius (S : ScaleData φ) (n : ℕ) {t : ℝ≥0∞}
    (ht : t < (S.r n : ℝ≥0∞)) : h S t < (q n : ℝ≥0∞) := by
  apply (h_le_max S n t).trans_lt
  apply max_lt_iff.mpr
  constructor
  · have hm : t * (slope S n : ℝ≥0∞) <
        (S.r n : ℝ≥0∞) * (slope S n : ℝ≥0∞) :=
      ENNReal.mul_lt_mul_left (ENNReal.coe_pos.mpr (slope_pos S n)).ne'
        ENNReal.coe_ne_top ht
    rw [mul_comm t _, mul_comm (S.r n : ℝ≥0∞), slope_mul_radius_enn] at hm
    exact hm
  · exact ENNReal.coe_lt_coe.mpr (q_succ_lt n)

theorem lt_radius_of_h_lt (S : ScaleData φ) (n : ℕ) {t : ℝ≥0∞}
    (ht : h S t < (q n : ℝ≥0∞)) : t < (S.r n : ℝ≥0∞) := by
  apply lt_of_not_ge
  intro hge
  exact (not_le_of_gt ht) ((h_at_radius S n).symm.le.trans (h_mono S hge))

noncomputable def rescaled (S : ScaleData φ) : Submeasure ℕ where
  toFun := fun A => h S (φ A)
  empty := by rw [φ.empty, h_zero]
  singleton_lt_top := fun x => (h_bounded S (φ {x})).trans_lt ENNReal.one_lt_top
  monotone := fun _ _ hsub => h_mono S (φ.monotone hsub)
  union_le := fun A B => (h_mono S (φ.union_le A B)).trans (h_subadditive S _ _)

theorem rescaled_apply (S : ScaleData φ) (A : Set ℕ) :
    rescaled S A = h S (φ A) := rfl

theorem rescaled_lsc (S : ScaleData φ) (hl : φ.LscFinite) :
    (rescaled S).LscFinite := by
  intro A
  simp only [rescaled_apply]
  rw [hl A, h_iSup]

theorem rescaled_bounded (S : ScaleData φ) (A : Set ℕ) : rescaled S A ≤ 1 :=
  h_bounded S (φ A)

theorem h_top (S : ScaleData φ) : h S ⊤ = 1 := by
  apply le_antisymm (h_bounded S ⊤)
  have hw := h_mono S (show (S.r 0 : ℝ≥0∞) ≤ ⊤ from le_top)
  rw [h_at_radius, q_zero] at hw
  simpa using hw

/-- The scaling preserves convergence to zero in both directions.
The proof uses only explicit dyadic/radius thresholds, so it applies
to sequences that may take the value infinity. -/
theorem h_tendsto_zero_iff (S : ScaleData φ) (u : ℕ → ℝ≥0∞) :
    Tendsto (fun m => h S (u m)) atTop (𝓝 0) ↔ Tendsto u atTop (𝓝 0) := by
  constructor
  · intro hl
    apply ENNReal.tendsto_nhds_zero.mpr
    intro ε hε
    obtain ⟨n, hn⟩ := S.r_small_enn hε
    have hq : 0 < (q (n + 1) : ℝ≥0∞) := ENNReal.coe_pos.mpr (q_pos _)
    filter_upwards [ENNReal.tendsto_nhds_zero.mp hl _ hq] with m hm
    have hs : h S (u m) < (q n : ℝ≥0∞) :=
      hm.trans_lt (ENNReal.coe_lt_coe.mpr (q_succ_lt n))
    exact (lt_radius_of_h_lt S n hs).le.trans hn.le
  · intro hl
    apply ENNReal.tendsto_nhds_zero.mpr
    intro ε hε
    obtain ⟨n, hn⟩ := q_small_enn hε
    have hr : 0 < (S.r n : ℝ≥0∞) := ENNReal.coe_pos.mpr (S.pos n)
    filter_upwards [ENNReal.tendsto_nhds_zero.mp hl _ hr] with m hm
    have hh := h_mono S hm
    rw [h_at_radius] at hh
    exact hh.trans hn.le

theorem rescaled_exh (S : ScaleData φ) : Exh (rescaled S) = Exh φ := by
  ext A
  change Tendsto (fun m : ℕ => h S (φ (A \ Iio m))) atTop (𝓝 0) ↔
    Tendsto (fun m : ℕ => φ (A \ Iio m)) atTop (𝓝 0)
  exact h_tendsto_zero_iff S _

theorem quarter_below_next {ε : ℝ≥0} {n : ℕ} (hε : ε < 2 * q n) :
    (1 / 4 : ℝ≥0) * ε < q (n + 1) := by
  rw [q_succ]
  calc
    (1 / 4 : ℝ≥0) * ε = ε / 4 := by ring
    _ < (2 * q n) / 4 := div_lt_div_of_pos_right hε (by norm_num)
    _ = q n / 2 := by ring

/-- Uniform constant 1/4, with the strict inequalities on both input
and output required by Definition 4.4 of Kwela--Leonetti. -/
theorem rescaled_quarter (S : ScaleData φ) (ε : ℝ≥0) (hε : 0 < ε) :
    Threshold (rescaled S) ε ((1 / 4 : ℝ≥0) * ε) := by
  intro F hfin hdis hsmall
  by_cases hle : ε ≤ 1
  · obtain ⟨n, hnle, hnlt⟩ := dyadic_interval hε hle
    have ht : (↑((1 / 4 : ℝ≥0) * ε) : ℝ≥0∞) < (q (n + 1) : ℝ≥0∞) :=
      ENNReal.coe_lt_coe.mpr (quarter_below_next hnlt)
    have hF : ∀ k, φ (F k) < (S.r (n + 1) : ℝ≥0∞) := fun k =>
      lt_radius_of_h_lt S (n + 1) ((hsmall k).trans ht)
    obtain ⟨I, hI, hu⟩ := S.good n F hfin hdis hF
    refine ⟨I, hI, ?_⟩
    exact (h_lt_of_lt_radius S n hu).trans_le (ENNReal.coe_le_coe.mpr hnle)
  · refine ⟨univ, Set.infinite_univ, ?_⟩
    exact (rescaled_bounded S _).trans_lt (by exact_mod_cast lt_of_not_ge hle)

theorem rescaled_strong (S : ScaleData φ) : StronglyDensityLike (rescaled S) :=
  ⟨1 / 4, by norm_num, rescaled_quarter S⟩

/-- The complete normalization theorem in the source's exact
sequential lsc and exhaustive-ideal definitions. -/
theorem normalize (φ : Submeasure ℕ) (hl : LscIio φ) (hd : DensityLike φ) :
    ∃ ψ : Submeasure ℕ, LscIio ψ ∧ Exh ψ = Exh φ ∧
      (∀ A, ψ A ≤ 1) ∧
      (∀ ε : ℝ≥0, 0 < ε → Threshold ψ ε ((1 / 4 : ℝ≥0) * ε)) := by
  let S := chooseScale φ hd
  exact ⟨rescaled S, (lscFinite_iff_lscIio _).mp
    (rescaled_lsc S ((lscFinite_iff_lscIio _).mpr hl)), rescaled_exh S,
    rescaled_bounded S, rescaled_quarter S⟩

theorem strong_implies_density {φ : Submeasure ℕ} (hφ : StronglyDensityLike φ) :
    DensityLike φ := by
  obtain ⟨c, hc, h⟩ := hφ
  intro ε hε
  exact ⟨c * ε, mul_pos hc hε, h ε hε⟩

def DensityLikeIdeal (I : Set (Set ℕ)) : Prop :=
  IsSetIdeal I ∧ ∃ φ : Submeasure ℕ, LscIio φ ∧ DensityLike φ ∧ Exh φ = I

def StrongRepresentation (I : Set (Set ℕ)) : Prop :=
  ∃ φ : Submeasure ℕ, LscIio φ ∧ StronglyDensityLike φ ∧ Exh φ = I

theorem every_density_like_has_strong_representation {I : Set (Set ℕ)}
    (hI : DensityLikeIdeal I) : StrongRepresentation I := by
  obtain ⟨_, φ, hl, hd, he⟩ := hI
  obtain ⟨ψ, hls, hex, _, ht⟩ := normalize φ hl hd
  exact ⟨ψ, hls, ⟨1 / 4, by norm_num, ht⟩, hex.trans he⟩

theorem density_like_iff_strong (I : Set (Set ℕ)) (hI : IsSetIdeal I) :
    DensityLikeIdeal I ↔ StrongRepresentation I := by
  constructor
  · exact every_density_like_has_strong_representation
  · intro ⟨φ, hl, hs, he⟩
    exact ⟨hI, φ, hl, strong_implies_density hs, he⟩

/-- Negative answer to the exact existence question in §6 Q5:
there is no density-like ideal which has no strongly-density-like
lscsm representation on the original base ℕ. -/
theorem question_5 :
    ¬ ∃ I : Set (Set ℕ), DensityLikeIdeal I ∧ ¬ StrongRepresentation I := by
  rintro ⟨I, hd, hn⟩
  exact hn (every_density_like_has_strong_representation hd)

#print axioms question_5
#print axioms normalize
#print axioms rescaled_exh
#print axioms rescaled_lsc

end StrongDensityLike
