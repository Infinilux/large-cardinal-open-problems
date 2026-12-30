/-
Formalization of one elementary sub-result from
`adjacent-math/probabilistic-resolving-variance/paper/ResolvingVarianceCounterexamples.md`
(Counterexamples to the proposed maximum variance of probabilistic metric dimension).

What is formalized: the numerical bound in display (9) of §4.  There the
normalized variance of the resolving time for both the complete graph `K_n`
and the star `K_{1,n-1}` is computed to equal
`∑_{j=2}^{n-1} (1/j^2 - 1/(n*j))`, and this sum is bounded above by `3/4`
(via `∑_{j=2}^∞ 1/j^2 < 1/4 + ∫_2^∞ dx/x^2 = 3/4`).  We prove the finite
bound directly, with the slightly stronger quantitative form
`∑_{j=2}^{n-1} 1/j^2 ≤ 3/4 - 1/(n-1)` for `n ≥ 3`, proved by induction
(the induction step is `1/n^2 ≤ 1/(n-1) - 1/n = 1/(n*(n-1))`).

What is NOT formalized: the graph construction `F_d`, `G_d`, all
distinguishing-set counts, the Poisson-clock model, the variance identity
(4), the estimates (6)–(8), the identification of the sum with
`Var(M(K_n))/n^2 = Var(M(K_{1,n-1}))/n^2`, and the main theorem.
Only the final numerical inequality of (9) is proved here.
-/

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

open Finset

namespace ProbabilisticResolvingVariance

/-- Auxiliary quantitative bound: for `n ≥ 3`,
`∑_{j=2}^{n-1} 1/j^2 ≤ 3/4 - 1/(n-1)`. -/
theorem sum_inv_sq_le (n : ℕ) (hn : 3 ≤ n) :
    ∑ j ∈ Ico 2 n, (1 : ℝ) / (j : ℝ) ^ 2 ≤ 3 / 4 - 1 / ((n : ℝ) - 1) := by
  induction n, hn using Nat.le_induction with
  | base =>
    norm_num [Finset.sum_Ico_succ_top]
  | succ n hn ih =>
    have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have hnpos : (0 : ℝ) < n := by linarith
    have hnm1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    rw [Finset.sum_Ico_succ_top (by omega : 2 ≤ n)]
    simp only [Nat.cast_add, Nat.cast_one]
    -- It suffices that `1/n^2 ≤ 1/(n-1) - 1/n`.
    have hstep : (1 : ℝ) / (n : ℝ) ^ 2 ≤ 1 / ((n : ℝ) - 1) - 1 / (n : ℝ) := by
      rw [div_sub_div _ _ (ne_of_gt hnm1) (ne_of_gt hnpos)]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [hn3]
    have hcast : ((n : ℝ) + 1) - 1 = (n : ℝ) := add_sub_cancel_right _ _
    rw [hcast]
    linarith [ih, hstep]

/-- The numerical bound in display (9) of §4 of the paper: for `n ≥ 3`,
`∑_{j=2}^{n-1} (1/j^2 - 1/(n*j)) < 3/4`.  In the paper this sum is the
normalized variance `Var(M(K_n))/n^2 = Var(M(K_{1,n-1}))/n^2`; that
identification is not formalized here. -/
theorem variance_sum_lt_three_quarters (n : ℕ) (hn : 3 ≤ n) :
    ∑ j ∈ Ico 2 n, ((1 : ℝ) / (j : ℝ) ^ 2 - 1 / ((n : ℝ) * j)) < 3 / 4 := by
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hle : ∑ j ∈ Ico 2 n, ((1 : ℝ) / (j : ℝ) ^ 2 - 1 / ((n : ℝ) * j))
      ≤ ∑ j ∈ Ico 2 n, (1 : ℝ) / (j : ℝ) ^ 2 := by
    apply Finset.sum_le_sum
    intro j hj
    rw [Finset.mem_Ico] at hj
    have hjpos : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
    have : (0 : ℝ) ≤ 1 / ((n : ℝ) * j) := by positivity
    linarith
  have h := sum_inv_sq_le n hn
  have hpos : (0 : ℝ) < 1 / ((n : ℝ) - 1) := one_div_pos.mpr (by linarith)
  linarith

end ProbabilisticResolvingVariance
