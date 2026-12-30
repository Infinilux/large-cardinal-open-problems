/-
Formalization of §1 (the interpolation step) of
`adjacent-math/probabilistic-words/paper/ReversalAndShamirHardness.md`
in Infinilux/xiaoti-kuangzuo.

Scope: only the polynomial-interpolation uniqueness used in §1 of the paper.
There, with `0 < q < 1` and `N_s` the number of assignments satisfying
exactly `s` of `m` clauses, querying the exact probabilities for
`t = 1, …, m + 1` evaluates `Σ_s N_s ((1 - q)^t)^s`; since `0 < q < 1`
the points `(1 - q)^t` are `m + 1` distinct rationals, so the values
determine all coefficients `N_s` (in particular `N₀`, which the paper
recovers by rational interpolation).  This file proves exactly that
uniqueness: two coefficient families `N, N' : Fin (m + 1) → ℚ` agreeing
at all `t = 1, …, m + 1` are equal.

Not formalized: the probabilistic construction of §1, the reversal-matching
realization of §2, Shamir's factor language of §3, and all complexity
claims (#P-hardness, FP^#P membership, bit-length bounds).
-/
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Tactic.Linarith

open Polynomial Finset

namespace ProbabilisticWords

/-- The degree-`≤ m` polynomial with coefficients `N`. -/
noncomputable def coeffPoly {m : ℕ} (N : Fin (m + 1) → ℚ) : ℚ[X] :=
  ∑ s : Fin (m + 1), monomial s.val (N s)

theorem natDegree_coeffPoly_le {m : ℕ} (N : Fin (m + 1) → ℚ) :
    (coeffPoly N).natDegree ≤ m := by
  unfold coeffPoly
  refine natDegree_sum_le_of_forall_le _ _ fun s _ => ?_
  exact (natDegree_monomial_le (N s)).trans (Nat.le_of_lt_succ s.isLt)

theorem eval_coeffPoly {m : ℕ} (N : Fin (m + 1) → ℚ) (x : ℚ) :
    (coeffPoly N).eval x = ∑ s : Fin (m + 1), N s * x ^ s.val := by
  unfold coeffPoly
  rw [← coe_evalRingHom, map_sum]
  exact Finset.sum_congr rfl fun s _ => by simp [eval_monomial]

theorem coeff_coeffPoly {m : ℕ} (N : Fin (m + 1) → ℚ) (s : Fin (m + 1)) :
    (coeffPoly N).coeff s.val = N s := by
  unfold coeffPoly
  rw [← lcoeff_apply, map_sum,
    Finset.sum_eq_single s (fun s' _ hs' => ?_) (fun h => absurd (Finset.mem_univ s) h)]
  · simp [lcoeff_apply, coeff_monomial]
  · rw [lcoeff_apply, coeff_monomial]
    exact Finsupp.single_eq_of_ne (fun h => hs' (Fin.ext h.symm))

/-- §1 interpolation uniqueness: if `0 < q < 1` and the sums
`Σ_s N_s ((1 - q)^t)^s` and `Σ_s N'_s ((1 - q)^t)^s` agree for every
`t = 1, …, m + 1`, then `N = N'`.  Here `t` ranges over `Fin (m + 1)`
via `t ↦ t.val + 1`. -/
theorem eq_of_eval_eq {m : ℕ} {q : ℚ} (hq0 : 0 < q) (hq1 : q < 1)
    {N N' : Fin (m + 1) → ℚ}
    (h : ∀ t : Fin (m + 1),
      ∑ s : Fin (m + 1), N s * ((1 - q) ^ (t.val + 1)) ^ s.val
        = ∑ s : Fin (m + 1), N' s * ((1 - q) ^ (t.val + 1)) ^ s.val) :
    N = N' := by
  have hbase0 : (0 : ℚ) < 1 - q := by linarith
  have hbase1 : (1 : ℚ) - q ≠ 1 := by
    intro hcon
    linarith
  -- The evaluation points `(1 - q)^(t+1)`, `t = 0, …, m`, are distinct.
  have hinj : Function.Injective (fun t : Fin (m + 1) => (1 - q) ^ (t.val + 1)) := by
    intro a b hab
    have := pow_right_injective₀ hbase0 hbase1 hab
    exact Fin.ext (Nat.add_right_cancel this)
  -- The two coefficient polynomials agree at these `m + 1` points and
  -- both have degree at most `m`, hence are equal.
  have hpoly : coeffPoly N = coeffPoly N' := by
    refine Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _ hinj (fun t => ?_) ?_
    · rw [eval_coeffPoly, eval_coeffPoly]
      exact h t
    · rw [Fintype.card_fin]
      exact lt_of_le_of_lt (max_le (natDegree_coeffPoly_le N)
        (natDegree_coeffPoly_le N')) (Nat.lt_succ_self m)
  funext s
  have := congrArg (fun p : ℚ[X] => p.coeff s.val) hpoly
  rwa [coeff_coeffPoly, coeff_coeffPoly] at this

end ProbabilisticWords
