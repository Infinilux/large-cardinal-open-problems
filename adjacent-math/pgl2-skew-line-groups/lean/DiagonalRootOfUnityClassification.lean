/-
Formalization of the elementary core of Section 1 of
`adjacent-math/pgl2-skew-line-groups/paper/DiagonalRootOfUnityClassification.md`
("Classification of diagonal skew-line configurations with root-of-unity
difference ratios", after Favacchio, arXiv:2512.19811, Question 3.8).

Scope.  We formalize the finite parameterization for a prescribed finite set
`R` of permitted difference ratios (in the paper `R = μ_N(K)`, the `N`-th
roots of unity; only finiteness of `R` is used, so `R` is abstracted to an
arbitrary finite subset of the field):

* a non-diagonal normalized coordinate `(a, d)` is determined by the two
  ratios `λ = a / d` and `μ = (a - 1) / (d - 1)` with `0` and `1`:
  `λ ≠ μ`, `d = (1 - μ) / (λ - μ)`, `a = λ * (1 - μ) / (λ - μ)`;
  hence there are only finitely many candidate non-diagonal coordinates,
  at most `|R| * (|R| - 1)` of them;
* given one non-diagonal anchor `(A, D)`, every diagonal coordinate `(x, x)`
  is determined by the ratio `ν = (A - x) / (D - x) ∈ R`, `ν ≠ 1`, via
  `x = (A - ν * D) / (1 - ν)`; hence at most `|R| - 1` candidate diagonal
  coordinates;
* consequently a normalized solution possessing a non-diagonal entry has
  only finitely many coordinates, at most `|R| * (|R| - 1) + (|R| - 1)`
  of them.  (The all-diagonal branch `a = d` is unconstrained, as in the
  paper, and is excluded by the anchor hypothesis.)

Not formalized: the clique reformulation of the solution set, the
positive-characteristic description (Section 2), and the characteristic-zero
reflection / sharp cardinality bounds via Ungar's direction theorem
(Section 3).
-/
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Finset.Prod
import Mathlib.SetTheory.Cardinal.Basic

open Finset
open scoped Classical

namespace PGL2SkewLine

variable {K : Type*} [Field K] {ι : Type*}

/-- A normalized pair of tuples with all difference ratios in a finite set
`R`: `a` and `d` are injective, normalized by `a i₀ = d i₀ = 0` and
`a i₁ = d i₁ = 1`, and `(a i - a j) / (d i - d j) ∈ R` for all `i ≠ j`.
In the paper `R = μ_N(K)`. -/
structure NormalizedSolution (R : Finset K) (ι : Type*) where
  a : ι → K
  d : ι → K
  i₀ : ι
  i₁ : ι
  ha_inj : Function.Injective a
  hd_inj : Function.Injective d
  ha₀ : a i₀ = 0
  hd₀ : d i₀ = 0
  ha₁ : a i₁ = 1
  hd₁ : d i₁ = 1
  hratio : ∀ i j : ι, i ≠ j → (a i - a j) / (d i - d j) ∈ R

namespace NormalizedSolution

variable {R : Finset K} (S : NormalizedSolution R ι)

/-- The two normalization indices are distinct. -/
lemma i₀_ne_i₁ : S.i₀ ≠ S.i₁ := by
  intro h
  have : (0 : K) = 1 := by rw [← S.ha₀, h, S.ha₁]
  exact zero_ne_one this

/-- A non-diagonal coordinate is determined by its two ratios with `0`
and `1`: the ratios `λ = a i / d i` and `μ = (a i - 1) / (d i - 1)` lie in
`R`, are distinct, and recover the coordinate by
`d i = (1 - μ) / (λ - μ)`, `a i = λ * (1 - μ) / (λ - μ)`. -/
theorem exists_ratios_of_ne {i : ι} (hi : S.a i ≠ S.d i) :
    ∃ lam mu : K, lam ∈ R ∧ mu ∈ R ∧ lam ≠ mu ∧
      S.d i = (1 - mu) / (lam - mu) ∧ S.a i = lam * (1 - mu) / (lam - mu) := by
  have hi₀ : i ≠ S.i₀ := by
    rintro rfl; exact hi (by rw [S.ha₀, S.hd₀])
  have hi₁ : i ≠ S.i₁ := by
    rintro rfl; exact hi (by rw [S.ha₁, S.hd₁])
  have hd0 : S.d i ≠ 0 := by
    intro h; exact hi₀ (S.hd_inj (by rw [h, S.hd₀]))
  have hd1 : S.d i ≠ 1 := by
    intro h; exact hi₁ (S.hd_inj (by rw [h, S.hd₁]))
  have hd1' : S.d i - 1 ≠ 0 := sub_ne_zero.mpr hd1
  have hne : S.a i / S.d i ≠ (S.a i - 1) / (S.d i - 1) := by
    intro h
    apply hi
    rw [div_eq_div_iff hd0 hd1'] at h
    -- h : a i * (d i - 1) = (a i - 1) * d i
    have h2 : S.a i * S.d i - S.a i = S.a i * S.d i - S.d i := by
      linear_combination h
    linear_combination -h2
  have hsub : S.a i / S.d i - (S.a i - 1) / (S.d i - 1) ≠ 0 := sub_ne_zero.mpr hne
  refine ⟨S.a i / S.d i, (S.a i - 1) / (S.d i - 1), ?_, ?_, hne, ?_, ?_⟩
  · have h := S.hratio i S.i₀ hi₀
    rwa [S.ha₀, S.hd₀, sub_zero, sub_zero] at h
  · have h := S.hratio i S.i₁ hi₁
    rwa [S.ha₁, S.hd₁] at h
  · rw [eq_div_iff hsub]
    field_simp
    ring
  · rw [eq_div_iff hsub]
    field_simp
    ring

/-- A diagonal coordinate is determined by its ratio with a non-diagonal
anchor `(a k, d k)`: the ratio `ν = (a k - x) / (d k - x)` lies in `R`,
differs from `1`, and recovers `x = (a k - ν * d k) / (1 - ν)`. -/
theorem exists_ratio_of_eq {k i : ι} (hk : S.a k ≠ S.d k) (hi : S.a i = S.d i) :
    ∃ nu : K, nu ∈ R ∧ nu ≠ 1 ∧ S.a i = (S.a k - nu * S.d k) / (1 - nu) := by
  have hki : k ≠ i := by
    rintro rfl; exact hk hi
  have hdx : S.d k ≠ S.d i := fun h => hki (S.hd_inj h)
  have hden : S.d k - S.d i ≠ 0 := sub_ne_zero.mpr hdx
  have hnu1 : (S.a k - S.a i) / (S.d k - S.d i) ≠ 1 := by
    intro h
    apply hk
    rw [div_eq_one_iff_eq hden] at h
    rw [hi] at h
    linear_combination h
  have h1nu : (1 : K) - (S.a k - S.a i) / (S.d k - S.d i) ≠ 0 :=
    sub_ne_zero.mpr (Ne.symm hnu1)
  refine ⟨(S.a k - S.a i) / (S.d k - S.d i), S.hratio k i hki, hnu1, ?_⟩
  rw [eq_div_iff h1nu]
  field_simp
  rw [hi]
  ring

/-- The finite candidate set of non-diagonal coordinates, parameterized by
ordered pairs of distinct elements of `R`. -/
noncomputable def nondiagCandidates (R : Finset K) : Finset (K × K) :=
  ((R ×ˢ R).filter (fun p => p.1 ≠ p.2)).image
    (fun p => (p.1 * (1 - p.2) / (p.1 - p.2), (1 - p.2) / (p.1 - p.2)))

/-- The finite candidate set of diagonal coordinates determined by an
anchor `(A, D)`, parameterized by `ν ∈ R`, `ν ≠ 1`. -/
noncomputable def diagCandidates (R : Finset K) (A D : K) : Finset (K × K) :=
  (R.filter (fun nu => nu ≠ 1)).image
    (fun nu => ((A - nu * D) / (1 - nu), (A - nu * D) / (1 - nu)))

lemma card_nondiagCandidates_le (R : Finset K) :
    (nondiagCandidates R).card ≤ R.card * (R.card - 1) := by
  unfold nondiagCandidates
  refine le_trans (card_image_le) ?_
  have hdiag : ((R ×ˢ R).filter (fun p => ¬ p.1 ≠ p.2)).card = R.card := by
    have : (R ×ˢ R).filter (fun p => ¬ p.1 ≠ p.2) = R.image (fun x => (x, x)) := by
      ext ⟨x, y⟩
      simp only [mem_filter, mem_product, mem_image, not_not]
      constructor
      · rintro ⟨⟨hx, -⟩, rfl⟩; exact ⟨x, hx, rfl⟩
      · rintro ⟨z, hz, h⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. |>.mp h
        exact ⟨⟨hz, hz⟩, rfl⟩
    rw [this, card_image_of_injective _ (fun x y h => (Prod.mk.injEq ..).mp h |>.1)]
  have h := Finset.card_filter_add_card_filter_not (s := R ×ˢ R)
    (p := fun p => p.1 ≠ p.2)
  rw [card_product, hdiag] at h
  have hmul : R.card * (R.card - 1) = R.card * R.card - R.card := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_one]
  omega

lemma card_diagCandidates_le (R : Finset K) (h1 : (1 : K) ∈ R) (A D : K) :
    (diagCandidates R A D).card ≤ R.card - 1 := by
  unfold diagCandidates
  refine le_trans card_image_le ?_
  have : R.filter (fun nu => nu ≠ 1) = R.erase 1 := by
    ext x; simp [and_comm]
  rw [this, card_erase_of_mem h1]

/-- Every coordinate of a solution with a non-diagonal anchor `(a k, d k)`
lies in the union of the two finite candidate sets. -/
theorem mem_candidates {k : ι} (hk : S.a k ≠ S.d k) (i : ι) :
    (S.a i, S.d i) ∈ nondiagCandidates R ∪ diagCandidates R (S.a k) (S.d k) := by
  by_cases hi : S.a i = S.d i
  · obtain ⟨nu, hnuR, hnu1, hx⟩ := S.exists_ratio_of_eq hk hi
    refine mem_union_right _ ?_
    simp only [diagCandidates, mem_image, mem_filter]
    exact ⟨nu, ⟨hnuR, hnu1⟩, by rw [← hx, ← hi]⟩
  · obtain ⟨lam, mu, hlamR, hmuR, hne, hd, ha⟩ := S.exists_ratios_of_ne hi
    refine mem_union_left _ ?_
    simp only [nondiagCandidates, mem_image, mem_filter, mem_product]
    exact ⟨(lam, mu), ⟨⟨hlamR, hmuR⟩, hne⟩, by simp [← ha, ← hd]⟩

/-- **Finite classification (Section 1 core).**  A normalized solution with
all difference ratios in the finite set `R` and possessing a non-diagonal
entry has only finitely many coordinates, at most
`|R| * (|R| - 1) + (|R| - 1)` of them. -/
theorem finite_and_card_le (h1 : (1 : K) ∈ R) {k : ι} (hk : S.a k ≠ S.d k) :
    Finite ι ∧ Nat.card ι ≤ R.card * (R.card - 1) + (R.card - 1) := by
  classical
  set T := nondiagCandidates R ∪ diagCandidates R (S.a k) (S.d k) with hT
  have hinj : Function.Injective
      (fun i : ι => (⟨(S.a i, S.d i), S.mem_candidates hk i⟩ : T)) := by
    intro i j h
    apply S.ha_inj
    have := congrArg (fun p : T => (p : K × K).1) h
    simpa using this
  have hfin : Finite ι := Finite.of_injective _ hinj
  refine ⟨hfin, ?_⟩
  calc Nat.card ι ≤ Nat.card T := Nat.card_le_card_of_injective _ hinj
    _ = T.card := by simp
    _ ≤ (nondiagCandidates R).card + (diagCandidates R (S.a k) (S.d k)).card :=
        card_union_le _ _
    _ ≤ R.card * (R.card - 1) + (R.card - 1) :=
        Nat.add_le_add (card_nondiagCandidates_le R)
          (card_diagCandidates_le R h1 _ _)

end NormalizedSolution

end PGL2SkewLine
