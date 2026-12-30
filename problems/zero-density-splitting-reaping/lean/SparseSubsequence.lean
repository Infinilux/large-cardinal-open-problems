import Mathlib.Tactic
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Nth

/-!
# Zero-density splitting via sparse subsequences (§3)

Formalization of §3 of
`problems/zero-density-splitting-reaping/paper/PaperProof.md` in
Infinilux/xiaoti-kuangzuo.  The paper itself notes (§5) that the
results were already answered by Valderrama (arXiv:2506.21059); this
is the paper's independent elementary argument, not a priority claim.

For infinite `R = {r₀ < r₁ < …} ⊆ ω` let `T(R) = {r_{j²} : j ≥ 1}`
(here `sparse R`, using `Nat.nth` for the increasing enumeration).
The key implication of §3 is formalized:

* if `X` is infinite and does not ordinarily split `R`, then `T(R)`
  has relative density zero in `X`
  (`sparse_relDensityZero_of_not_splits`), i.e. `T(R)` 0-splits `X`
  (`zeroSplits_sparse_of_not_splits`); contrapositively, if `T(R)`
  does not 0-split `X` then `X` ordinarily splits `R`
  (`splits_of_not_zeroSplits_sparse`).

Definitions follow §1 of the paper: `S` 0-splits `R` if `S` is
infinite coinfinite and `|S ∩ R ∩ n| / |R ∩ n| → 0`.  The cardinals
`𝔰`, `𝔯`, `𝔰₀`, `𝔯₀` are defined as infima of the cardinalities of
splitting / reaping / 0-splitting / 0-reaping families (families of
infinite sets; a reaping family is one no infinite coinfinite `X`
splits everywhere, a 0-reaping family one no `S` 0-splits
everywhere).  The two inequalities of §3 are proved:

* `𝔰₀ ≤ 𝔯` (`zeroSplittingNumber_le_reapingNumber`): thin every
  member of a reaping family by `T`;
* `𝔰 ≤ 𝔯₀` (`splittingNumber_le_zeroReapingNumber`): a 0-reaping
  family is already an ordinary splitting family, by the
  contrapositive applied to `T(R)`.

Not formalized: §2 (the null-ideal comparison
`Cov(𝒩) ≤_T Reap_ρ` via biased Bernoulli products and
Borel–Cantelli), the Borel/Tukey-map formulation
`Reap^⊥ ≤_T Reap₀` as such (only its two cardinal consequences
above), the Blass–Shelah model and the simultaneous strict
separation, §4 (Laver property), and the category bounds quoted
from the source.

No `sorry`, no custom axioms.
-/

namespace ZeroDensitySplitting

open Filter Cardinal Topology

/-- `X` ordinarily splits `R`: both `R ∩ X` and `R \ X` are
infinite. -/
def Splits (X R : Set ℕ) : Prop :=
  (R ∩ X).Infinite ∧ (R \ X).Infinite

/-- `S` has relative density zero in `R`:
`|S ∩ R ∩ n| / |R ∩ n| → 0` (the ratio is `0` when the denominator
is `0`, which happens only finitely often for infinite `R`). -/
def RelDensityZero (S R : Set ℕ) : Prop :=
  Tendsto (fun n => ((S ∩ R ∩ Set.Iio n).ncard : ℝ) /
    ((R ∩ Set.Iio n).ncard : ℝ)) atTop (𝓝 0)

/-- `S` 0-splits `R` (§1 of the paper, endpoint `ρ = 0`): `S` is
infinite coinfinite and has relative density zero in `R`. -/
def ZeroSplits (S R : Set ℕ) : Prop :=
  S.Infinite ∧ Sᶜ.Infinite ∧ RelDensityZero S R

/-- The sparse subsequence `T(R) = {r_{j²} : j ≥ 1}` of §3, where
`rₘ = Nat.nth (· ∈ R) m` is the increasing enumeration of `R`. -/
noncomputable def sparse (R : Set ℕ) : Set ℕ :=
  Set.range fun j => Nat.nth (· ∈ R) ((j + 1) ^ 2)

private lemma ofPred_mem_infinite {R : Set ℕ} (hR : R.Infinite) :
    (Set.ofPred (· ∈ R)).Infinite := by simpa using hR

lemma sparse_subset {R : Set ℕ} (hR : R.Infinite) : sparse R ⊆ R := by
  rintro _ ⟨j, rfl⟩
  exact Nat.nth_mem_of_infinite (ofPred_mem_infinite hR) _

private lemma sq_succ_injective :
    Function.Injective fun j : ℕ => (j + 1) ^ 2 := by
  intro a b h
  have h2 : (a + 1) ^ 2 = (b + 1) ^ 2 := h
  have h' := congrArg Nat.sqrt h2
  simp only [Nat.sqrt_eq'] at h'
  omega

lemma sparse_infinite {R : Set ℕ} (hR : R.Infinite) :
    (sparse R).Infinite := by
  unfold sparse
  exact Set.infinite_range_of_injective
    ((Nat.nth_injective (ofPred_mem_infinite hR)).comp sq_succ_injective)

lemma sparse_coinfinite {R : Set ℕ} (hR : R.Infinite) :
    (sparse R)ᶜ.Infinite := by
  apply Set.Infinite.mono _ (Set.infinite_range_of_injective
    (f := fun j => Nat.nth (· ∈ R) ((j + 1) ^ 2 + 1))
    ((Nat.nth_injective (ofPred_mem_infinite hR)).comp
      (by intro a b h
          apply sq_succ_injective
          show (a + 1) ^ 2 = (b + 1) ^ 2
          have h' : (a + 1) ^ 2 + 1 = (b + 1) ^ 2 + 1 := h
          omega)))
  rintro _ ⟨j, rfl⟩ ⟨i, hi⟩
  have hinj := Nat.nth_injective (ofPred_mem_infinite hR) hi
  by_cases h : i ≤ j
  · have : (i + 1) ^ 2 ≤ (j + 1) ^ 2 :=
      Nat.pow_le_pow_left (by omega) 2
    omega
  · have : (j + 2) ^ 2 ≤ (i + 1) ^ 2 :=
      Nat.pow_le_pow_left (by omega) 2
    nlinarith

/-- For infinite `X`, the counting function `|X ∩ n|` tends to
infinity. -/
lemma tendsto_ncard_inter_Iio {X : Set ℕ} (hX : X.Infinite) :
    Tendsto (fun n => (X ∩ Set.Iio n).ncard) atTop atTop := by
  rw [tendsto_atTop]
  intro m
  filter_upwards [eventually_ge_atTop (Nat.nth (· ∈ X) m + 1)] with n hn
  have hsub : Nat.nth (· ∈ X) '' ↑(Finset.range m) ⊆ X ∩ Set.Iio n := by
    rintro _ ⟨i, hi, rfl⟩
    simp only [Finset.coe_range, Set.mem_Iio] at hi
    refine ⟨Nat.nth_mem_of_infinite (ofPred_mem_infinite hX) i, ?_⟩
    have := (Nat.nth_strictMono (ofPred_mem_infinite hX)).monotone
      (le_of_lt hi)
    simp only [Set.mem_Iio]
    omega
  calc m = (Nat.nth (· ∈ X) '' ↑(Finset.range m)).ncard := by
        rw [Set.InjOn.ncard_image
          ((Nat.nth_injective (ofPred_mem_infinite hX)).injOn),
          Set.ncard_coe_finset, Finset.card_range]
    _ ≤ (X ∩ Set.Iio n).ncard :=
        Set.ncard_le_ncard hsub (Set.Finite.inter_of_right
          (Set.finite_Iio n) X)

/-- If the `m`-th element of `R` is below `n`, then `m < |R ∩ n|`. -/
lemma index_lt_ncard {R : Set ℕ} (hR : R.Infinite) {m n : ℕ}
    (h : Nat.nth (· ∈ R) m < n) : m < (R ∩ Set.Iio n).ncard := by
  have hsub : Nat.nth (· ∈ R) '' ↑(Finset.range (m + 1)) ⊆
      R ∩ Set.Iio n := by
    rintro _ ⟨i, hi, rfl⟩
    simp only [Finset.coe_range, Set.mem_Iio] at hi
    refine ⟨Nat.nth_mem_of_infinite (ofPred_mem_infinite hR) i, ?_⟩
    have := (Nat.nth_strictMono (ofPred_mem_infinite hR)).monotone
      (Nat.lt_succ_iff.mp hi)
    simp only [Set.mem_Iio]
    omega
  have := Set.ncard_le_ncard hsub (Set.Finite.inter_of_right
    (Set.finite_Iio n) R)
  rw [Set.InjOn.ncard_image
    ((Nat.nth_injective (ofPred_mem_infinite hR)).injOn),
    Set.ncard_coe_finset, Finset.card_range] at this
  omega

/-- Counting bound of §3: `|T(R) ∩ n| ≤ √|R ∩ n|`. -/
lemma ncard_sparse_inter_Iio_le {R : Set ℕ} (hR : R.Infinite) (n : ℕ) :
    (sparse R ∩ Set.Iio n).ncard ≤
      Nat.sqrt (R ∩ Set.Iio n).ncard := by
  have hsub : sparse R ∩ Set.Iio n ⊆
      (fun j => Nat.nth (· ∈ R) ((j + 1) ^ 2)) ''
        Set.Iio (Nat.sqrt (R ∩ Set.Iio n).ncard) := by
    rintro x ⟨⟨j, rfl⟩, hx⟩
    simp only [Set.mem_Iio] at hx ⊢
    refine ⟨j, ?_, rfl⟩
    have hlt := index_lt_ncard hR hx
    have hle : j + 1 ≤ Nat.sqrt (R ∩ Set.Iio n).ncard := by
      rw [Nat.le_sqrt]
      nlinarith [hlt]
    show j < Nat.sqrt (R ∩ Set.Iio n).ncard
    omega
  calc (sparse R ∩ Set.Iio n).ncard
      ≤ ((fun j => Nat.nth (· ∈ R) ((j + 1) ^ 2)) ''
          Set.Iio (Nat.sqrt (R ∩ Set.Iio n).ncard)).ncard :=
        Set.ncard_le_ncard hsub
          ((Set.finite_Iio _).image _)
    _ ≤ (Set.Iio (Nat.sqrt (R ∩ Set.Iio n).ncard)).ncard :=
        Set.ncard_image_le (Set.finite_Iio _)
    _ = Nat.sqrt (R ∩ Set.Iio n).ncard := by
        rw [← Finset.coe_range, Set.ncard_coe_finset, Finset.card_range]

/-- **Key implication of §3.** If `X` is infinite and does not
ordinarily split `R` (infinite), then `T(R)` has relative density
zero in `X`. -/
theorem sparse_relDensityZero_of_not_splits {R X : Set ℕ}
    (hR : R.Infinite) (hX : X.Infinite) (h : ¬ Splits X R) :
    RelDensityZero (sparse R) X := by
  have hden : Tendsto (fun n => ((X ∩ Set.Iio n).ncard : ℝ))
      atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_ncard_inter_Iio hX)
  have hnonneg : ∀ n, 0 ≤ ((sparse R ∩ X ∩ Set.Iio n).ncard : ℝ) /
      ((X ∩ Set.Iio n).ncard : ℝ) :=
    fun n => div_nonneg (by positivity) (by positivity)
  unfold RelDensityZero
  by_cases hfin : (R ∩ X).Finite
  · -- Case 1: `R ∩ X` finite, so the numerator is bounded.
    refine squeeze_zero' (g := fun n =>
        ((R ∩ X).ncard : ℝ) / ((X ∩ Set.Iio n).ncard : ℝ)) (Filter.Eventually.of_forall hnonneg) ?_
      ((tendsto_const_nhds (x := ((R ∩ X).ncard : ℝ))).div_atTop hden)
    filter_upwards [(tendsto_ncard_inter_Iio hX).eventually_ge_atTop 1]
      with n hn
    have hnum : (sparse R ∩ X ∩ Set.Iio n).ncard ≤ (R ∩ X).ncard :=
      Set.ncard_le_ncard
        (fun x hx => ⟨sparse_subset hR hx.1.1, hx.1.2⟩) hfin
    rw [div_le_div_iff_of_pos_right (by exact_mod_cast hn : (0:ℝ) <
      ((X ∩ Set.Iio n).ncard : ℝ))]
    exact_mod_cast hnum
  · -- Case 2: `R \ X` finite, of size `c`; bound by
    -- `√k / (k - c) ≤ 2 / √k` where `k = |R ∩ n| → ∞`.
    have hdiff : (R \ X).Finite := by
      by_contra hd
      exact h ⟨Set.not_finite.mp hfin, Set.not_finite.mp hd⟩
    set c := (R \ X).ncard with hc
    have hk : Tendsto (fun n => (R ∩ Set.Iio n).ncard) atTop atTop :=
      tendsto_ncard_inter_Iio hR
    have hsqrt : Tendsto
        (fun n => (Nat.sqrt (R ∩ Set.Iio n).ncard : ℝ)) atTop atTop := by
      apply tendsto_natCast_atTop_atTop.comp
      rw [tendsto_atTop]
      intro m
      filter_upwards [hk.eventually_ge_atTop (m * m)] with n hn
      exact Nat.le_sqrt.mpr hn
    refine squeeze_zero' (g := fun n =>
        2 / (Nat.sqrt (R ∩ Set.Iio n).ncard : ℝ)) (Filter.Eventually.of_forall hnonneg) ?_
      ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop hsqrt)
    filter_upwards [hk.eventually_ge_atTop (2 * c + 1),
      (tendsto_ncard_inter_Iio hX).eventually_ge_atTop 1] with n hn hnX
    -- Numerator bound.
    have hnum : (sparse R ∩ X ∩ Set.Iio n).ncard ≤
        Nat.sqrt (R ∩ Set.Iio n).ncard :=
      le_trans (Set.ncard_le_ncard
        (s := sparse R ∩ X ∩ Set.Iio n) (t := sparse R ∩ Set.Iio n)
        (fun x hx => ⟨hx.1.1, hx.2⟩)
        (Set.Finite.inter_of_right (Set.finite_Iio n) _))
        (ncard_sparse_inter_Iio_le hR n)
    -- Denominator bound: `|R ∩ n| ≤ |X ∩ n| + c`.
    have hden' : (R ∩ Set.Iio n).ncard ≤ (X ∩ Set.Iio n).ncard + c := by
      have hsub : R ∩ Set.Iio n ⊆ (X ∩ Set.Iio n) ∪ (R \ X) := by
        rintro x ⟨hxR, hxn⟩
        by_cases hxX : x ∈ X
        · exact Or.inl ⟨hxX, hxn⟩
        · exact Or.inr ⟨hxR, hxX⟩
      calc (R ∩ Set.Iio n).ncard
          ≤ ((X ∩ Set.Iio n) ∪ (R \ X)).ncard :=
            Set.ncard_le_ncard hsub
              ((Set.Finite.inter_of_right (Set.finite_Iio n) X).union
                hdiff)
        _ ≤ (X ∩ Set.Iio n).ncard + c := Set.ncard_union_le _ _
    -- Assemble in ℝ.
    set k := (R ∩ Set.Iio n).ncard with hk'
    set d := (X ∩ Set.Iio n).ncard with hd'
    set s : ℝ := (Nat.sqrt k : ℝ) with hs
    have hk1 : 1 ≤ k := by omega
    have hspos : 0 < s := by
      rw [hs]
      exact_mod_cast Nat.sqrt_pos.mpr hk1
    have hkc : (0:ℝ) < (k : ℝ) - c := by
      have hck : c < k := by omega
      have h1 : (c : ℝ) < (k : ℝ) := by exact_mod_cast hck
      linarith
    have hdge : (k : ℝ) - c ≤ d := by
      have : k - c ≤ d := by omega
      rw [← Nat.cast_sub (by omega : c ≤ k)]
      exact_mod_cast this
    have hss : s * s ≤ 2 * ((k : ℝ) - c) := by
      have h1 : Nat.sqrt k * Nat.sqrt k ≤ k := Nat.sqrt_le k
      have h2 : (s * s : ℝ) ≤ k := by
        rw [hs, ← Nat.cast_mul]
        exact_mod_cast h1
      have h3 : (k : ℝ) ≤ 2 * ((k : ℝ) - c) := by
        have : 2 * c ≤ k := by omega
        have : (2 * c : ℝ) ≤ k := by exact_mod_cast this
        linarith
      linarith
    have hdpos : (0 : ℝ) < d := by exact_mod_cast hnX
    calc ((sparse R ∩ X ∩ Set.Iio n).ncard : ℝ) / (d : ℝ)
        ≤ s / (d : ℝ) := by
          rw [div_le_div_iff_of_pos_right hdpos, hs]
          exact_mod_cast hnum
      _ ≤ s / ((k : ℝ) - c) :=
          div_le_div_of_nonneg_left hspos.le hkc hdge
      _ ≤ 2 / s := by
          rw [div_le_iff₀ hkc, div_mul_eq_mul_div, le_div_iff₀ hspos]
          linarith [hss]

/-- `T(R)` 0-splits every infinite `X` that does not ordinarily
split `R`. -/
theorem zeroSplits_sparse_of_not_splits {R X : Set ℕ}
    (hR : R.Infinite) (hX : X.Infinite) (h : ¬ Splits X R) :
    ZeroSplits (sparse R) X :=
  ⟨sparse_infinite hR, sparse_coinfinite hR,
    sparse_relDensityZero_of_not_splits hR hX h⟩

/-- Contrapositive of the key implication, as stated in §3: if
`T(R)` does not 0-split `X` (infinite), then `X` ordinarily splits
`R`. -/
theorem splits_of_not_zeroSplits_sparse {R X : Set ℕ}
    (hR : R.Infinite) (hX : X.Infinite)
    (h : ¬ ZeroSplits (sparse R) X) : Splits X R := by
  by_contra hns
  exact h (zeroSplits_sparse_of_not_splits hR hX hns)

/-- A splitting family: every infinite `R` is split by some member. -/
def IsSplittingFamily (ℱ : Set (Set ℕ)) : Prop :=
  ∀ R : Set ℕ, R.Infinite → ∃ S ∈ ℱ, Splits S R

/-- A reaping family of infinite sets: no infinite coinfinite `X`
splits every member. -/
def IsReapingFamily (ℛ : Set (Set ℕ)) : Prop :=
  (∀ R ∈ ℛ, R.Infinite) ∧
    ∀ X : Set ℕ, X.Infinite → Xᶜ.Infinite →
      ∃ R ∈ ℛ, ¬ Splits X R

/-- A 0-splitting family: every infinite `R` is 0-split by some
member. -/
def IsZeroSplittingFamily (ℱ : Set (Set ℕ)) : Prop :=
  ∀ R : Set ℕ, R.Infinite → ∃ S ∈ ℱ, ZeroSplits S R

/-- A 0-reaping family of infinite sets: no `S` 0-splits every
member. -/
def IsZeroReapingFamily (ℛ : Set (Set ℕ)) : Prop :=
  (∀ R ∈ ℛ, R.Infinite) ∧
    ∀ S : Set ℕ, ∃ R ∈ ℛ, ¬ ZeroSplits S R

/-- The splitting number `𝔰`: infimum of the cardinalities of
splitting families. -/
noncomputable def splittingNumber : Cardinal :=
  ⨅ ℱ : {ℱ // IsSplittingFamily ℱ}, #ℱ.1

/-- The reaping number `𝔯`. -/
noncomputable def reapingNumber : Cardinal :=
  ⨅ ℛ : {ℛ // IsReapingFamily ℛ}, #ℛ.1

/-- The zero-density splitting number `𝔰₀`. -/
noncomputable def zeroSplittingNumber : Cardinal :=
  ⨅ ℱ : {ℱ // IsZeroSplittingFamily ℱ}, #ℱ.1

/-- The zero-density reaping number `𝔯₀`. -/
noncomputable def zeroReapingNumber : Cardinal :=
  ⨅ ℛ : {ℛ // IsZeroReapingFamily ℛ}, #ℛ.1

private lemma bddBelow_range_cardinal {ι : Type*} (f : ι → Cardinal) :
    BddBelow (Set.range f) :=
  ⟨0, by rintro _ ⟨i, rfl⟩; exact zero_le⟩

/-- A reaping family exists: all infinite sets (given `X`, take
`R = Xᶜ`). -/
lemma nonempty_reapingFamily :
    Nonempty {ℛ // IsReapingFamily ℛ} :=
  ⟨⟨{R | R.Infinite}, fun _ hR => hR, fun X _ hXc =>
    ⟨Xᶜ, hXc, fun hsplit => by
      unfold Splits at hsplit
      rw [Set.compl_inter_self] at hsplit
      exact Set.finite_empty.not_infinite hsplit.1⟩⟩⟩

/-- A 0-reaping family exists: all infinite sets (given `S`
infinite, take `R = S`, whose relative density in itself is `1`;
given `S` finite, any `R` works). -/
lemma nonempty_zeroReapingFamily :
    Nonempty {ℛ // IsZeroReapingFamily ℛ} := by
  refine ⟨⟨{R | R.Infinite}, fun _ hR => hR, fun S => ?_⟩⟩
  by_cases hS : S.Infinite
  · refine ⟨S, hS, fun hzero => ?_⟩
    have hlim := hzero.2.2
    unfold RelDensityZero at hlim
    have hev : (fun n => ((S ∩ S ∩ Set.Iio n).ncard : ℝ) /
        ((S ∩ Set.Iio n).ncard : ℝ)) =ᶠ[atTop] fun _ => 1 := by
      filter_upwards [(tendsto_ncard_inter_Iio hS).eventually_ge_atTop 1]
        with n hn
      have hset : S ∩ S ∩ Set.Iio n = S ∩ Set.Iio n := by
        ext x
        simp
      rw [hset]
      exact div_self (Nat.cast_ne_zero.mpr (by omega))
    have h1 : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 0) :=
      hlim.congr' hev
    have := tendsto_nhds_unique h1 tendsto_const_nhds
    norm_num at this
  · exact ⟨Set.univ, Set.infinite_univ, fun hzero => hS hzero.1⟩

set_option linter.style.haveILetI false in
/-- `𝔰₀ ≤ 𝔯`: thinning a reaping family by `T` gives a 0-splitting
family (§3). -/
theorem zeroSplittingNumber_le_reapingNumber :
    zeroSplittingNumber ≤ reapingNumber := by
  haveI := nonempty_reapingFamily
  unfold reapingNumber
  apply le_ciInf
  rintro ⟨ℛ, hℛ⟩
  have hfam : IsZeroSplittingFamily (sparse '' ℛ) := by
    intro X hX
    obtain ⟨R, hRmem, hnot⟩ : ∃ R ∈ ℛ, ¬ Splits X R := by
      by_cases hXc : Xᶜ.Infinite
      · exact hℛ.2 X hX hXc
      · -- `X` cofinite: any member of `ℛ` works, and `ℛ` is
        -- nonempty since `T(ω)` is infinite coinfinite.
        obtain ⟨R, hRmem, -⟩ :=
          hℛ.2 (sparse Set.univ) (sparse_infinite Set.infinite_univ)
            (sparse_coinfinite Set.infinite_univ)
        refine ⟨R, hRmem, fun hsplit => ?_⟩
        exact hXc (Set.Infinite.mono
          (show R \ X ⊆ Xᶜ from fun x hx => hx.2) hsplit.2)
    exact ⟨sparse R, Set.mem_image_of_mem sparse hRmem,
      zeroSplits_sparse_of_not_splits (hℛ.1 R hRmem) hX hnot⟩
  calc zeroSplittingNumber ≤ #(sparse '' ℛ) := by
        unfold zeroSplittingNumber
        exact ciInf_le (bddBelow_range_cardinal _)
          (⟨sparse '' ℛ, hfam⟩ : {ℱ // IsZeroSplittingFamily ℱ})
    _ ≤ #ℛ := Cardinal.mk_image_le

set_option linter.style.haveILetI false in
/-- `𝔰 ≤ 𝔯₀`: a 0-reaping family is already an ordinary splitting
family, by the contrapositive of the key implication applied to
`T(R)` (§3). -/
theorem splittingNumber_le_zeroReapingNumber :
    splittingNumber ≤ zeroReapingNumber := by
  haveI := nonempty_zeroReapingFamily
  unfold zeroReapingNumber
  apply le_ciInf
  rintro ⟨ℛ, hℛ⟩
  have hfam : IsSplittingFamily ℛ := by
    intro R hR
    obtain ⟨X, hXmem, hnot⟩ := hℛ.2 (sparse R)
    exact ⟨X, hXmem,
      splits_of_not_zeroSplits_sparse hR (hℛ.1 X hXmem) hnot⟩
  unfold splittingNumber
  exact ciInf_le (bddBelow_range_cardinal _)
    (⟨ℛ, hfam⟩ : {ℱ // IsSplittingFamily ℱ})

end ZeroDensitySplitting
