import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Group.Unbundled.Int

/-!
# Signed-radix uniqueness (§2 coefficient recovery)

Formalizes the digit-extraction step of §2 of
`adjacent-math/probabilistic-word-membership/paper/UniformSpacedSeedHardness.md`:
the coefficients in the signed-radix expansion all have absolute value
`< Q / 2`, so they are recovered exactly by taking the residue modulo `Q`
centered in `(-Q/2, Q/2)`, subtracting, dividing by `Q`, and repeating.
The mathematical content of that extraction is the uniqueness statement
proved here: two digit sequences with `2 * |c i| < Q` representing the same
integer in base `Q` are identical.

Scope: only this §2 signed-radix uniqueness. The B₃-sequence construction,
the distance-graph clique lemma (§1), the seed-support encoding, the
inclusion–exclusion probability formula, and the #P-completeness conclusion
are not formalized.
-/

namespace ProbabilisticWordMembership

/-- **Signed-radix uniqueness.** For `Q ≥ 2`, digit sequences
`c, c' : Fin N → ℤ` with `2 * |c i| < Q` and `2 * |c' i| < Q` for all `i`
that represent the same integer `∑ i, c i * Q ^ (i : ℕ)` in base `Q`
are equal. This is what makes the centered-residue digit extraction of §2
recover every coefficient exactly. -/
theorem eq_of_sum_eq {Q : ℤ} (hQ : 2 ≤ Q) :
    ∀ {N : ℕ} (c c' : Fin N → ℤ),
      (∀ i, 2 * |c i| < Q) → (∀ i, 2 * |c' i| < Q) →
      (∑ i, c i * Q ^ (i : ℕ)) = ∑ i, c' i * Q ^ (i : ℕ) → c = c' := by
  intro N
  induction N with
  | zero =>
      intro c c' _ _ _
      funext i
      exact i.elim0
  | succ N ih =>
      intro c c' hc hc' hsum
      -- Split off the constant digit; the rest is divisible by `Q`.
      have htail : ∀ d : Fin (N + 1) → ℤ,
          (∑ i, d i * Q ^ (i : ℕ))
            = d 0 + Q * ∑ i : Fin N, d i.succ * Q ^ (i : ℕ) := by
        intro d
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, pow_zero, mul_one]
        congr 1
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [Fin.val_succ, pow_succ, ← mul_assoc,
          mul_comm (d i.succ * Q ^ (i : ℕ)) Q]
      rw [htail c, htail c'] at hsum
      -- Constant digits are congruent mod `Q` and both lie in `(-Q/2, Q/2)`,
      -- hence equal: this is the centered-residue extraction step.
      have hdvd : Q ∣ c 0 - c' 0 := by
        use (∑ i : Fin N, c' i.succ * Q ^ (i : ℕ))
          - ∑ i : Fin N, c i.succ * Q ^ (i : ℕ)
        rw [mul_sub]
        omega
      have hbound : |c 0 - c' 0| < Q := by
        have h1 := hc 0
        have h2 := hc' 0
        have h3 : |c 0 - c' 0| ≤ |c 0| + |c' 0| := by
          calc |c 0 - c' 0| = |c 0 + (-c' 0)| := by rw [sub_eq_add_neg]
            _ ≤ |c 0| + |-c' 0| := abs_add_le _ _
            _ = |c 0| + |c' 0| := by rw [abs_neg]
        omega
      have h0 : c 0 = c' 0 := by
        have := Int.eq_zero_of_abs_lt_dvd hdvd hbound
        omega
      -- Cancel the constant digit and divide by `Q`; apply the induction
      -- hypothesis to the shifted digit sequences.
      have hQne : Q ≠ 0 := by omega
      have htail_eq :
          (∑ i : Fin N, c i.succ * Q ^ (i : ℕ))
            = ∑ i : Fin N, c' i.succ * Q ^ (i : ℕ) := by
        apply mul_left_cancel₀ hQne
        omega
      have hsucc : (fun i : Fin N => c i.succ) = fun i : Fin N => c' i.succ :=
        ih _ _ (fun i => hc i.succ) (fun i => hc' i.succ) htail_eq
      funext i
      refine Fin.cases ?_ ?_ i
      · simpa using h0
      · intro j
        have := congrFun hsucc j
        simpa using this

end ProbabilisticWordMembership
