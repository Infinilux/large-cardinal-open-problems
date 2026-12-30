/-
Formalization of the branch analysis in §1 of
`adjacent-math/differential-algebra-open-questions/paper/ProlongationDegreeExample.md`
(the example p = (x')² + x² − 1 from Pogudin's differential-algebra problem note).

What is formalized here: the three elementary forcing arguments of §1, stated
abstractly over a commutative ring.  Write `x j` for the j-th derivative
coordinate (so `x 0 = x`, `x 1 = y`), and `h j = x (j+2) + x j` for `D^j g`
where `g = x₂ + x₀`.  The prolongation equations `D^k (y g) = 0`, expanded by
the Leibniz rule, are

    ∑ i ∈ range (k+1), (k.choose i : R) * x (i+1) * h (k - i) = 0    (k < m).

From these equations alone we prove:
  1. `h_eq_zero_of_isUnit_x_one` — if `x 1` is a unit (the `y ≠ 0` conic
     branch), then `h k = 0` for all `k < m`.
  2. `x_eq_zero_of_stationary` — if `x 1 = 0`, `x 2 = 0` and `x 0` is a unit
     (the stationary line branch, where `x 0 = s = ±1` and `g = s`), then
     `x j = 0` for `2 ≤ j ≤ m`.
  3. `h_eq_zero_of_oscillatory` — if `x 1 = 0`, `h 0 = 0`, `x 2` is a unit
     (the oscillatory line branch, where `x 2 = -s`) and the integers
     `2 ≤ k < m` are units in `R` (automatic in characteristic zero, e.g.
     over ℂ as in the paper), then `h j = 0` for `j + 1 < m`.

What is NOT formalized: the derivation `D`, the identity `Dp = 2 y g`, the
Leibniz expansion itself (taken as the hypothesis `heq`), the conic equation
`x₀² + y² = 1`, irreducibility/component exhaustion, generic multiplicities
(§2, including the order-of-vanishing claim), and the Hilbert-degree
computation `deg X_m = 2m + 4` (§3).
-/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

open Finset

namespace DifferentialAlgebraOpenQuestions

variable {R : Type*} [CommRing R] (x : ℕ → R) (m : ℕ)

/-- `h j = x (j+2) + x j`, i.e. `D^j g` for `g = x₂ + x₀` in the paper. -/
def h (j : ℕ) : R := x (j + 2) + x j

/-- The Leibniz-expanded prolongation equations `D^k (y g) = 0` for `k < m`. -/
def ProlongationEqs : Prop :=
  ∀ k < m, ∑ i ∈ range (k + 1), (k.choose i : R) * x (i + 1) * h x (k - i) = 0

/-- §1, conic branch: on `y ≠ 0` the successive Leibniz equations force
`h₀ = h₁ = … = h_{m-1} = 0`. -/
theorem h_eq_zero_of_isUnit_x_one (heq : ProlongationEqs x m)
    (hy : IsUnit (x 1)) : ∀ k < m, h x k = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    have hsum := heq k hk
    rw [sum_range_succ'] at hsum
    -- the `i = 0` term is `x 1 * h k`; every other term contains `h (k - (i+1))`
    -- with `k - (i+1) < k`, hence vanishes by the induction hypothesis
    have hrest : ∑ i ∈ range k, (k.choose (i + 1) : R) * x (i + 1 + 1) * h x (k - (i + 1)) = 0 := by
      apply sum_eq_zero
      intro i hi
      rw [mem_range] at hi
      have : h x (k - (i + 1)) = 0 := ih (k - (i + 1)) (by omega) (by omega)
      rw [this, mul_zero]
    rw [hrest, zero_add] at hsum
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero] at hsum
    -- hsum : x 1 * h x k = 0
    exact (IsUnit.mul_right_eq_zero hy).mp hsum

/-- §1, stationary branch: `y = 0`, `x₂ = 0`, `x₀ = s = ±1` a unit; successively
`D^k (y g) = 0` gives `x_{k+1} = 0`, so `x₂ = … = x_m = 0`. -/
theorem x_eq_zero_of_stationary (heq : ProlongationEqs x m)
    (hx1 : x 1 = 0) (hx2 : x 2 = 0) (hx0 : IsUnit (x 0)) :
    ∀ j, 2 ≤ j → j ≤ m → x j = 0 := by
  -- first prove `x (k+1) = 0` for `2 ≤ k < m` by strong induction on `k`
  have key : ∀ k, 2 ≤ k → k < m → x (k + 1) = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk2 hkm
      have hsum := heq k hkm
      rw [sum_range_succ] at hsum
      -- all terms with `i < k` contain `x (i+1)` with `i + 1 ≤ k`, which is
      -- zero: `x 1`, `x 2` by hypothesis, `x j` for `3 ≤ j ≤ k` by `ih`
      have hrest : ∑ i ∈ range k, (k.choose i : R) * x (i + 1) * h x (k - i) = 0 := by
        apply sum_eq_zero
        intro i hi
        rw [mem_range] at hi
        have hxi : x (i + 1) = 0 := by
          rcases Nat.lt_or_ge i 2 with hi2 | hi2
          · interval_cases i
            · simpa using hx1
            · simpa using hx2
          · have := ih i (by omega) (by omega) (by omega)
            -- this : x (i + 1) = 0, directly
            exact this
        rw [hxi, mul_zero, zero_mul]
      rw [hrest, zero_add] at hsum
      simp only [Nat.choose_self, Nat.cast_one, one_mul] at hsum
      -- hsum : x (k + 1) * h x (k - k) = 0, and `h x 0 = x 2 + x 0 = x 0`
      rw [Nat.sub_self] at hsum
      have hh0 : h x 0 = x 0 := by simp [h, hx2]
      rw [hh0] at hsum
      exact (IsUnit.mul_left_eq_zero hx0).mp hsum
  intro j hj2 hjm
  rcases Nat.lt_or_ge j 3 with hj3 | hj3
  · interval_cases j
    exact hx2
  · have := key (j - 1) (by omega) (by omega)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ j)] at this

/-- §1, oscillatory branch: `y = 0`, `h₀ = 0`, `x₂ = -s` a unit; at stage
`k ≥ 2` the first possibly nonzero coefficient is `k * x₂` multiplying
`h_{k-1}`, so `h₁ = … = h_{m-2} = 0`.  The hypothesis `hkunit` (the integers
`2 ≤ k < m` are units) holds in characteristic zero, as over ℂ in the paper. -/
theorem h_eq_zero_of_oscillatory (heq : ProlongationEqs x m)
    (hx1 : x 1 = 0) (hh0 : h x 0 = 0) (hx2 : IsUnit (x 2))
    (hkunit : ∀ k, 2 ≤ k → k < m → IsUnit (k : R)) :
    ∀ j, j + 1 < m → h x j = 0 := by
  -- prove `h (k - 1) = 0` for `2 ≤ k < m` by strong induction on `k`
  have key : ∀ k, 2 ≤ k → k < m → h x (k - 1) = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk2 hkm
      have hsum := heq k hkm
      -- isolate the `i = 1` term: every other term vanishes
      have hsingle : ∑ i ∈ range (k + 1), (k.choose i : R) * x (i + 1) * h x (k - i)
          = (k.choose 1 : R) * x (1 + 1) * h x (k - 1) := by
        apply sum_eq_single 1
        · intro i hi hi1
          rw [mem_range] at hi
          rcases Nat.eq_zero_or_pos i with rfl | hi0
          · simp [hx1]
          · -- `i ≥ 2`, so `h (k - i)` has index `≤ k - 2`: either `h 0 = 0`
            -- or covered by `ih` at stage `k - i + 1 < k`
            have hhi : h x (k - i) = 0 := by
              rcases Nat.eq_zero_or_pos (k - i) with h0 | hpos
              · rw [h0]; exact hh0
              · have := ih (k - i + 1) (by omega) (by omega) (by omega)
                rwa [Nat.add_sub_cancel] at this
            rw [hhi, mul_zero]
        · intro hmem
          rw [mem_range] at hmem
          omega
      rw [hsingle] at hsum
      simp only [Nat.choose_one_right, show (1 + 1 : ℕ) = 2 from rfl] at hsum
      -- hsum : ((k : R) * x 2) * h x (k - 1) = 0
      have hprod : IsUnit ((k : R) * x 2) := (hkunit k hk2 hkm).mul hx2
      have : ((k : R) * x 2) * h x (k - 1) = 0 := hsum
      exact (IsUnit.mul_right_eq_zero hprod).mp this
  intro j hj
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · exact hh0
  · have := key (j + 1) (by omega) (by omega)
    rwa [Nat.add_sub_cancel] at this

end DifferentialAlgebraOpenQuestions
