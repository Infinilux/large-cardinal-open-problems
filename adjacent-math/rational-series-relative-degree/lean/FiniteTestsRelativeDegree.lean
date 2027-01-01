/-
Formalization of the elementary, self-contained part of
`adjacent-math/rational-series-relative-degree/paper/PolynomialDecisionProcedure.md`
(relative degree of a rational series).

Scope.  A rational series is given abstractly by a linear representation:
endomorphisms `A B` of a `K`-vector space `V` (the transition maps for the
letters `a` and `b`, encoded as `false` and `true`), an initial vector `γ`
and an output functional `lam`, so the value on a word `w` is
`lam (applyWord A B w γ)`, matching `f(w) = λ A_w γ` with products taken in
word order.  We formalize:

* `supportIn_iff_finiteTests`: the support condition
  `supp f ⊆ a^r Σ*` is equivalent to the finite collection of tests from the
  paper: for every `k < r`, `λ A^k γ = 0` and `λ A^k B` annihilates the
  reachable subspace `W = span {A_w γ : w ∈ Σ*}`.
* `IsRelativeDegree.unique`: a relative degree (support condition plus
  `f(a^r b) ≠ 0`) is unique if it exists.
* `hSeq_eq_zero_of_first_eq_zero` and `IsRelativeDegree.lt_finrank`: by
  Cayley–Hamilton, `h(k) = λ A^k B γ` satisfies a recurrence of order at most
  `d = finrank K V`; if its first `d` terms vanish then all terms vanish, so
  any relative degree in positive dimension satisfies `r < d`, and the first
  nonzero term of `h` (the only possible candidate) occurs before `d`
  (`exists_first_nonzero_lt_finrank`).

The stabilization of `W`, testing on a basis of `W`, and the decision
assembly are in the companion file `DecisionAssembly.lean`.  Not
formalized: the polynomial bit-complexity analysis and conversion of a
rational expression into a linear representation.  The paper works over `ℚ`;
here `K` is an arbitrary field, which only strengthens the statements.
-/

import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.Linarith

namespace RationalSeriesRelativeDegree

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable (A B : Module.End K V) (γ : V) (lam : V →ₗ[K] K)

/-- Apply a word to a vector: letters act in word order, so the first letter
is the outermost map, matching `A_w γ` for `w` read left to right.
`false` is the letter `a`, `true` is the letter `b`. -/
def applyWord : List Bool → V → V
  | [], v => v
  | false :: w, v => A (applyWord w v)
  | true :: w, v => B (applyWord w v)

/-- The value of the rational series on a word, `f(w) = λ A_w γ`. -/
def seriesValue (w : List Bool) : K := lam (applyWord A B w γ)

/-- `h(k) = λ A^k B γ = f(a^k b)` from the paper. -/
def hSeq (k : ℕ) : K := lam ((A ^ k) (B γ))

/-- The reachable subspace `W = span {A_w γ : w ∈ Σ*}`. -/
def reachable : Submodule K V :=
  Submodule.span K (Set.range fun w : List Bool => applyWord A B w γ)

/-- The support condition `supp f ⊆ a^r Σ*`: every word not beginning with
`a^r` has value zero. -/
def SupportIn (r : ℕ) : Prop :=
  ∀ w : List Bool, (∀ u : List Bool, w ≠ List.replicate r false ++ u) →
    seriesValue A B γ lam w = 0

/-- The finite collection of tests from the paper: for all `k < r`,
`λ A^k γ = 0` and `λ A^k B` annihilates `W`. -/
def FiniteTests (r : ℕ) : Prop :=
  ∀ k < r, lam ((A ^ k) γ) = 0 ∧
    ∀ v ∈ reachable A B γ, lam ((A ^ k) (B v)) = 0

/-- `r` is a relative degree: support inside `a^r Σ*` and `f(a^r b) ≠ 0`. -/
def IsRelativeDegree (r : ℕ) : Prop :=
  SupportIn A B γ lam r ∧ hSeq A B γ lam r ≠ 0

theorem applyWord_replicate_append (k : ℕ) (w : List Bool) (v : V) :
    applyWord A B (List.replicate k false ++ w) v = (A ^ k) (applyWord A B w v) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append]
    show A (applyWord A B (List.replicate k false ++ w) v) = _
    rw [ih, pow_succ', mul_apply_eq_comp]

theorem seriesValue_replicate (k : ℕ) :
    seriesValue A B γ lam (List.replicate k false) = lam ((A ^ k) γ) := by
  have h := applyWord_replicate_append A B k [] γ
  simpa [seriesValue, applyWord] using congrArg lam h

theorem hSeq_eq_seriesValue (k : ℕ) :
    hSeq A B γ lam k = seriesValue A B γ lam (List.replicate k false ++ [true]) := by
  have h := applyWord_replicate_append A B k [true] γ
  simp only [applyWord] at h
  rw [hSeq, seriesValue, h]

/-- A word `a^k b w` with `k < r` does not begin with `a^r`. -/
theorem replicate_append_true_ne {k r : ℕ} (hkr : k < r) (w u : List Bool) :
    List.replicate k false ++ true :: w ≠ List.replicate r false ++ u := by
  intro h
  obtain ⟨m, rfl⟩ : ∃ m, r = k + (m + 1) := ⟨r - k - 1, by omega⟩
  rw [List.replicate_add, List.append_assoc] at h
  have h' := List.append_cancel_left h
  rw [List.replicate_succ, List.cons_append] at h'
  simp at h'

/-- Classification of words not beginning with `a^r`: they are `a^k` or
`a^k b w` for some `k < r`. -/
theorem eq_replicate_or_replicate_append_true {r : ℕ} {w : List Bool}
    (hw : ∀ u : List Bool, w ≠ List.replicate r false ++ u) :
    (∃ k < r, w = List.replicate k false) ∨
      ∃ k < r, ∃ u : List Bool, w = List.replicate k false ++ true :: u := by
  induction r generalizing w with
  | zero => exact absurd rfl (hw w)
  | succ r ih =>
    cases w with
    | nil => exact Or.inl ⟨0, Nat.succ_pos r, rfl⟩
    | cons c w =>
      cases c with
      | true => exact Or.inr ⟨0, Nat.succ_pos r, w, rfl⟩
      | false =>
        have hw' : ∀ u : List Bool, w ≠ List.replicate r false ++ u := by
          intro u hu
          apply hw u
          rw [hu, List.replicate_succ, List.cons_append]
        rcases ih hw' with ⟨k, hk, rfl⟩ | ⟨k, hk, u, rfl⟩
        · exact Or.inl ⟨k + 1, by omega, by rw [List.replicate_succ]⟩
        · refine Or.inr ⟨k + 1, by omega, u, ?_⟩
          rw [List.replicate_succ, List.cons_append]

/-- **Finite test equivalence.** The support condition `supp f ⊆ a^r Σ*`
holds if and only if the finitely many tests of the paper pass: for every
`k < r`, `λ A^k γ = 0` and `λ A^k B` annihilates the reachable subspace `W`
(it suffices to check the second on a basis of `W`). -/
theorem supportIn_iff_finiteTests (r : ℕ) :
    SupportIn A B γ lam r ↔ FiniteTests A B γ lam r := by
  constructor
  · intro hsupp k hk
    constructor
    · rw [← seriesValue_replicate]
      apply hsupp
      intro u hu
      have := congrArg List.length hu
      simp at this
      omega
    · -- `λ ∘ A^k ∘ B` vanishes on the generators of `W`, hence on `W`.
      have hgen : Set.range (fun w : List Bool => applyWord A B w γ) ⊆
          LinearMap.ker (lam.comp ((A ^ k).comp B)) := by
        rintro _ ⟨w, rfl⟩
        show lam ((A ^ k) (B (applyWord A B w γ))) = 0
        have hval := hsupp (List.replicate k false ++ true :: w)
          (fun u => replicate_append_true_ne hk w u)
        rw [seriesValue, applyWord_replicate_append] at hval
        simpa [applyWord] using hval
      intro v hv
      have hv' : v ∈ LinearMap.ker (lam.comp ((A ^ k).comp B)) :=
        Submodule.span_le.mpr hgen hv
      simpa using hv'
  · intro htests w hw
    rcases eq_replicate_or_replicate_append_true hw with ⟨k, hk, rfl⟩ | ⟨k, hk, u, rfl⟩
    · rw [seriesValue_replicate]
      exact (htests k hk).1
    · rw [seriesValue, applyWord_replicate_append]
      simp only [applyWord]
      exact (htests k hk).2 _ (Submodule.subset_span ⟨u, rfl⟩)

/-- A relative degree is unique: any two relative degrees are equal. -/
theorem IsRelativeDegree.unique {r s : ℕ}
    (hr : IsRelativeDegree A B γ lam r) (hs : IsRelativeDegree A B γ lam s) :
    r = s := by
  rcases lt_trichotomy r s with h | h | h
  · exfalso
    apply hr.2
    rw [hSeq_eq_seriesValue]
    exact hs.1 _ (fun u => replicate_append_true_ne h [] u)
  · exact h
  · exfalso
    apply hs.2
    rw [hSeq_eq_seriesValue]
    exact hr.1 _ (fun u => replicate_append_true_ne h [] u)

section CayleyHamilton

variable [FiniteDimensional K V]

/-- Cayley–Hamilton recurrence for `h(k) = λ A^k B γ`: if the first
`d = finrank K V` terms vanish (and `d > 0`), then every term vanishes. -/
theorem hSeq_eq_zero_of_first_eq_zero (hd : 0 < Module.finrank K V)
    (hfirst : ∀ k < Module.finrank K V, hSeq A B γ lam k = 0) (k : ℕ) :
    hSeq A B γ lam k = 0 := by
  set d := Module.finrank K V with hd_def
  set q := Polynomial.X ^ k %ₘ A.charpoly with hq_def
  have hdeg_char : A.charpoly.natDegree = d := LinearMap.charpoly_natDegree A
  have hchar_ne_one : A.charpoly ≠ 1 := by
    intro h
    rw [h] at hdeg_char
    simp at hdeg_char
    omega
  have hdeg_q : q.natDegree < d := by
    have := Polynomial.natDegree_modByMonic_lt (Polynomial.X ^ k)
      (LinearMap.charpoly_monic A) hchar_ne_one
    rwa [hdeg_char] at this
  have hpow : (A ^ k) (B γ) =
      ∑ i ∈ Finset.range d, q.coeff i • ((A ^ i) (B γ)) := by
    rw [LinearMap.pow_eq_aeval_mod_charpoly, Polynomial.aeval_eq_sum_range' hdeg_q]
    simp [LinearMap.sum_apply, LinearMap.smul_apply]
  rw [hSeq, hpow, map_sum]
  apply Finset.sum_eq_zero
  intro i hi
  rw [Finset.mem_range] at hi
  have hi0 := hfirst i hi
  rw [hSeq] at hi0
  simp [map_smul, hi0]

/-- If `h` has any nonzero term, its first nonzero term — the only possible
relative-degree candidate — occurs at some `r < d = finrank K V`. -/
theorem exists_first_nonzero_lt_finrank (hd : 0 < Module.finrank K V)
    (hex : ∃ k, hSeq A B γ lam k ≠ 0) :
    ∃ r < Module.finrank K V, hSeq A B γ lam r ≠ 0 ∧
      ∀ k < r, hSeq A B γ lam k = 0 := by
  have hex' : ∃ r < Module.finrank K V, hSeq A B γ lam r ≠ 0 := by
    by_contra hcon
    obtain ⟨k, hk⟩ := hex
    apply hk
    apply hSeq_eq_zero_of_first_eq_zero A B γ lam hd _ k
    intro i hi
    by_contra hi'
    exact hcon ⟨i, hi, hi'⟩
  obtain ⟨r, hr, hr0⟩ := hex'
  -- Take the least such `r` via well-ordering on the candidate set.
  classical
  set S : Set ℕ := {r | r < Module.finrank K V ∧ hSeq A B γ lam r ≠ 0} with hS
  have hSne : S.Nonempty := ⟨r, hr, hr0⟩
  refine ⟨Nat.find hSne, (Nat.find_spec hSne).1, (Nat.find_spec hSne).2, ?_⟩
  intro k hk
  by_contra hk0
  have hle := Nat.find_min' hSne ⟨lt_trans hk (Nat.find_spec hSne).1, hk0⟩
  omega

/-- **Bound.** In positive dimension, any relative degree satisfies
`r < d = finrank K V`. -/
theorem IsRelativeDegree.lt_finrank (hd : 0 < Module.finrank K V) {r : ℕ}
    (hr : IsRelativeDegree A B γ lam r) : r < Module.finrank K V := by
  obtain ⟨r₀, hr₀d, hr₀ne, hr₀min⟩ :=
    exists_first_nonzero_lt_finrank A B γ lam hd ⟨r, hr.2⟩
  suffices r = r₀ by omega
  rcases lt_trichotomy r r₀ with h | h | h
  · exact absurd hr.2 (not_not_intro (hr₀min r h))
  · exact h
  · exfalso
    apply hr₀ne
    rw [hSeq_eq_seriesValue]
    exact hr.1 _ (fun u => replicate_append_true_ne h [] u)

end CayleyHamilton

end RationalSeriesRelativeDegree
