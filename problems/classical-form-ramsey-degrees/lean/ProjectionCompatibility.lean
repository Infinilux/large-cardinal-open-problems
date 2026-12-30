/-
Formalization of §1 (the elementary compatibility lemma) of
`problems/classical-form-ramsey-degrees/paper/ProjectionRamseyTheorem.md`
in Infinilux/xiaoti-kuangzuo.

Scope and equivalent formulation.  The paper fixes ordered standard
coordinates on a finite ambient space `E` over a finite field `F`, and for a
subspace `S` of dimension at least `n` defines `L_S : S → F^n` as evaluation
at the first `n` pivot columns of the reduced row echelon basis of `S`.
Here the ambient space is `ι → F` for a finite linearly ordered coordinate
set `ι` and an arbitrary field `F` (finiteness of `F` is not needed).
Instead of constructing the reduced row echelon basis, the pivot columns of
a subspace `T` are defined directly as the leading coordinates of its
nonzero elements:

  `pivots T = {j | ∃ t ∈ T, t` vanishes before `j` and `t j ≠ 0}`.

These are exactly the pivot columns of the reduced row echelon basis, and
`L_T` below is evaluation at the first `n` of them, in increasing order.
The dimension hypothesis `dim T ≥ n` is encoded as `n ≤ (pivots T).card`
(the standard fact that the number of pivot columns equals the dimension is
not formalized here).

Main theorem (`pivotSeq_eq_of_surjective`, `proj_eq_of_surjective`):
if `S ≤ H`, both have at least `n` pivot columns, and `L_H` restricted to
`S` is surjective onto `F^n`, then the first `n` pivot columns of `S` and
`H` coincide, and `L_S = L_H|_S`.

Not formalized: §§2–4 of the paper (the Ramsey statements for parallel
affine tuples and subspaces projecting onto a fixed space, the exact
classification for Question B, and the Graham–Leeb–Rothschild theorem they
rely on).
-/
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Order.Interval.Finset.Fin

namespace ClassicalFormRamsey

open Finset

attribute [local instance] Classical.propDecidable

variable {F ι : Type*} [Field F] [LinearOrder ι] [Fintype ι]

/-- The pivot columns of a subspace `T ⊆ (ι → F)`: leading coordinates of
nonzero elements of `T`. -/
noncomputable def pivots (T : Submodule F (ι → F)) : Finset ι :=
  Finset.univ.filter (fun j => ∃ t ∈ T, (∀ k < j, t k = 0) ∧ t j ≠ 0)

theorem mem_pivots {T : Submodule F (ι → F)} {j : ι} :
    j ∈ pivots T ↔ ∃ t ∈ T, (∀ k < j, t k = 0) ∧ t j ≠ 0 := by
  simp [pivots]

/-- Pivot columns are monotone in the subspace. -/
theorem pivots_mono {S H : Submodule F (ι → F)} (hSH : S ≤ H) :
    pivots S ⊆ pivots H := by
  intro j hj
  rw [mem_pivots] at hj ⊢
  obtain ⟨t, ht, hvan, hne⟩ := hj
  exact ⟨t, hSH ht, hvan, hne⟩

/-- The first `n` pivot columns of `T`, in increasing order. -/
noncomputable abbrev pivotSeq (T : Submodule F (ι → F)) (n : ℕ)
    (h : n ≤ (pivots T).card) : Fin n → ι :=
  (pivots T).orderEmbOfCardLe h

theorem pivotSeq_mem (T : Submodule F (ι → F)) (n : ℕ)
    (h : n ≤ (pivots T).card) (i : Fin n) : pivotSeq T n h i ∈ pivots T :=
  Finset.orderEmbOfCardLe_mem _ _ _

theorem pivotSeq_strictMono (T : Submodule F (ι → F)) (n : ℕ)
    (h : n ≤ (pivots T).card) : StrictMono (pivotSeq T n h) :=
  ((pivots T).orderEmbOfCardLe h).strictMono

/-- `L_T : T → F^n`, evaluation at the first `n` pivot columns of `T`. -/
noncomputable def proj (T : Submodule F (ι → F)) (n : ℕ)
    (h : n ≤ (pivots T).card) : T →ₗ[F] (Fin n → F) where
  toFun s i := s.1 (pivotSeq T n h i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem proj_apply (T : Submodule F (ι → F)) (n : ℕ)
    (h : n ≤ (pivots T).card) (s : T) (i : Fin n) :
    proj T n h s i = s.1 (pivotSeq T n h i) :=
  rfl

/-- The `i`-th element of the initial segment of a finset has exactly `i`
elements of the finset below it. -/
theorem card_filter_lt_orderEmbOfCardLe (s : Finset ι) {n : ℕ}
    (h : n ≤ s.card) (i : Fin n) :
    (s.filter (· < s.orderEmbOfCardLe h i)).card = i.val := by
  set e := s.orderIsoOfFin rfl with he
  set y : Fin s.card := ⟨i.val, lt_of_lt_of_le i.2 h⟩ with hy
  have hval : s.orderEmbOfCardLe h i = (e y : ι) := rfl
  rw [hval]
  have hbij : (s.filter (· < (e y : ι))).card = (Finset.Iio y).card := by
    apply Finset.card_bij (fun x hx => e.symm ⟨x, (Finset.mem_filter.mp hx).1⟩)
    · intro x hx
      rw [Finset.mem_Iio]
      have hxlt : x < (e y : ι) := (Finset.mem_filter.mp hx).2
      have : (⟨x, (Finset.mem_filter.mp hx).1⟩ : s) < e y := hxlt
      simpa using e.symm.lt_iff_lt.mpr this
    · intro x₁ hx₁ x₂ hx₂ hEq
      have := congrArg e hEq
      simp only [OrderIso.apply_symm_apply] at this
      exact Subtype.ext_iff.mp this
    · intro j hj
      rw [Finset.mem_Iio] at hj
      refine ⟨(e j : ι), ?_, ?_⟩
      · rw [Finset.mem_filter]
        exact ⟨(e j).2, by exact_mod_cast e.lt_iff_lt.mpr hj⟩
      · simp
  rw [hbij, Fin.card_Iio]

/-- If an injective sequence `f : Fin n → ι` has its first `i + 1` values
inside `s.filter (· < a)`, then that filter has at least `i + 1` elements. -/
theorem succ_le_card_filter_of_injective {s : Finset ι} {n : ℕ}
    {f : Fin n → ι} (hf : Function.Injective f) {a : ι} {i : Fin n}
    (h : ∀ j ≤ i, f j ∈ s.filter (· < a)) :
    i.val + 1 ≤ (s.filter (· < a)).card := by
  have hsub : (Finset.Iic i).image f ⊆ s.filter (· < a) := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    exact h j (Finset.mem_Iic.mp hj)
  calc i.val + 1 = (Finset.Iic i).card := (Fin.card_Iic i).symm
    _ = ((Finset.Iic i).image f).card :=
        (Finset.card_image_of_injective _ hf).symm
    _ ≤ (s.filter (· < a)).card := Finset.card_le_card hsub

/-- Key step of the paper's proof: surjectivity of `L_H|_S` forces every one
of the first `n` pivot columns of `H` to already be a pivot column of `S`.
Indeed, an element of `S` mapping to the `i`-th unit vector vanishes at the
earlier pivot columns of `H`, hence (its leading coordinate being a pivot
column of `H`) vanishes before the `i`-th pivot column, where it is `1`. -/
theorem pivotSeq_mem_pivots_of_surjective {S H : Submodule F (ι → F)}
    (hSH : S ≤ H) {n : ℕ} (hnH : n ≤ (pivots H).card)
    (hsurj : Function.Surjective
      (fun s : S => proj H n hnH ⟨s.1, hSH s.2⟩)) (i : Fin n) :
    pivotSeq H n hnH i ∈ pivots S := by
  obtain ⟨s, hs⟩ := hsurj (Function.update (0 : Fin n → F) i 1)
  -- The values of `s` at the first `n` pivot columns of `H`.
  have hval : ∀ j : Fin n, s.1 (pivotSeq H n hnH j)
      = Function.update (0 : Fin n → F) i 1 j := by
    intro j
    have := congrFun hs j
    simpa [proj_apply] using this
  have hi : s.1 (pivotSeq H n hnH i) = 1 := by
    rw [hval i]; simp
  -- The leading coordinate `m` of `s`.
  set A : Finset ι := Finset.univ.filter (fun k => s.1 k ≠ 0) with hA
  have hAne : A.Nonempty :=
    ⟨pivotSeq H n hnH i, by
      rw [hA, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by rw [hi]; exact one_ne_zero⟩⟩
  set m := A.min' hAne with hm
  have hmA : m ∈ A := A.min'_mem hAne
  have hmne : s.1 m ≠ 0 := (Finset.mem_filter.mp hmA).2
  have hmvan : ∀ k < m, s.1 k = 0 := by
    intro k hk
    by_contra hne
    have hkA : k ∈ A := by
      rw [hA, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hne⟩
    exact absurd (A.min'_le k hkA) (not_le.mpr hk)
  have hmpivS : m ∈ pivots S := by
    rw [mem_pivots]
    exact ⟨s.1, s.2, hmvan, hmne⟩
  have hmpivH : m ∈ pivots H := pivots_mono hSH hmpivS
  have hmle : m ≤ pivotSeq H n hnH i :=
    A.min'_le _ (by
      rw [hA, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by rw [hi]; exact one_ne_zero⟩)
  -- Show `m` is not strictly before the `i`-th pivot column of `H`.
  have hmeq : m = pivotSeq H n hnH i := by
    rcases eq_or_lt_of_le hmle with h | h
    · exact h
    · exfalso
      -- `m` is some pivot column of `H`, say the `j`-th in the full list.
      obtain ⟨j, hj⟩ : ∃ j : Fin (pivots H).card,
          (pivots H).orderEmbOfFin rfl j = m := by
        have : m ∈ Set.range ((pivots H).orderEmbOfFin rfl) := by
          rw [Finset.range_orderEmbOfFin]
          exact hmpivH
        exact this
      -- Since `m < pivotSeq H n hnH i`, we have `j.val < i.val`.
      have hji : j.val < i.val := by
        by_contra hcon
        push_neg at hcon
        have hle : pivotSeq H n hnH i
            ≤ (pivots H).orderEmbOfFin rfl j := by
          have hmono := ((pivots H).orderEmbOfFin rfl).strictMono.monotone
          have := hmono (show (⟨i.val, lt_of_lt_of_le i.2 hnH⟩ :
              Fin (pivots H).card) ≤ j from hcon)
          exact this
        rw [hj] at hle
        exact absurd hle (not_le.mpr h)
      -- But then `s` vanishes at `m`, contradicting `s.1 m ≠ 0`.
      have hsm : s.1 m = Function.update (0 : Fin n → F) i 1 ⟨j.val, lt_of_lt_of_le
          (lt_trans hji i.2) (le_refl n)⟩ := by
        have := hval ⟨j.val, lt_of_lt_of_le (lt_trans hji i.2) (le_refl n)⟩
        rwa [show pivotSeq H n hnH ⟨j.val, _⟩ = m from hj] at this
      rw [Function.update_apply, if_neg (fun hEq =>
        absurd (congrArg Fin.val hEq) (ne_of_lt hji))] at hsm
      exact hmne (by simpa using hsm)
  rw [← hmeq]
  exact hmpivS

/-- The compatibility lemma, pivot-column form: if `S ≤ H`, both have at
least `n` pivot columns, and `L_H` restricted to `S` is onto `F^n`, then
the first `n` pivot columns of `S` and `H` coincide. -/
theorem pivotSeq_eq_of_surjective {S H : Submodule F (ι → F)}
    (hSH : S ≤ H) {n : ℕ} (hnS : n ≤ (pivots S).card)
    (hnH : n ≤ (pivots H).card)
    (hsurj : Function.Surjective
      (fun s : S => proj H n hnH ⟨s.1, hSH s.2⟩)) :
    pivotSeq S n hnS = pivotSeq H n hnH := by
  funext i
  apply le_antisymm
  · -- `pivotSeq S n hnS i ≤ pivotSeq H n hnH i`: otherwise the first
    -- `i + 1` pivot columns of `H`, all pivot columns of `S`, would lie
    -- strictly below the `i`-th pivot column of `S`.
    by_contra hcon
    push_neg at hcon
    have hcard : ((pivots S).filter (· < pivotSeq S n hnS i)).card = i.val :=
        card_filter_lt_orderEmbOfCardLe (pivots S) hnS i
    have hge : i.val + 1
        ≤ ((pivots S).filter (· < pivotSeq S n hnS i)).card := by
      apply succ_le_card_filter_of_injective
        (pivotSeq_strictMono H n hnH).injective
      intro j hji
      rw [Finset.mem_filter]
      refine ⟨pivotSeq_mem_pivots_of_surjective hSH hnH hsurj j, ?_⟩
      exact lt_of_le_of_lt
        ((pivotSeq_strictMono H n hnH).monotone hji) hcon
    omega
  · -- `pivotSeq H n hnH i ≤ pivotSeq S n hnS i`: otherwise the first
    -- `i + 1` pivot columns of `S`, all pivot columns of `H`, would lie
    -- strictly below the `i`-th pivot column of `H`.
    by_contra hcon
    push_neg at hcon
    have hcard : ((pivots H).filter (· < pivotSeq H n hnH i)).card = i.val :=
        card_filter_lt_orderEmbOfCardLe (pivots H) hnH i
    have hge : i.val + 1
        ≤ ((pivots H).filter (· < pivotSeq H n hnH i)).card := by
      apply succ_le_card_filter_of_injective
        (pivotSeq_strictMono S n hnS).injective
      intro j hji
      rw [Finset.mem_filter]
      refine ⟨pivots_mono hSH (pivotSeq_mem S n hnS j), ?_⟩
      exact lt_of_le_of_lt
        ((pivotSeq_strictMono S n hnS).monotone hji) hcon
    omega

/-- The compatibility lemma as stated in the paper: under the same
hypotheses, `L_S = L_H|_S`. -/
theorem proj_eq_of_surjective {S H : Submodule F (ι → F)}
    (hSH : S ≤ H) {n : ℕ} (hnS : n ≤ (pivots S).card)
    (hnH : n ≤ (pivots H).card)
    (hsurj : Function.Surjective
      (fun s : S => proj H n hnH ⟨s.1, hSH s.2⟩)) (s : S) :
    proj S n hnS s = proj H n hnH ⟨s.1, hSH s.2⟩ := by
  funext i
  rw [proj_apply, proj_apply, pivotSeq_eq_of_surjective hSH hnS hnH hsurj]

end ClassicalFormRamsey
