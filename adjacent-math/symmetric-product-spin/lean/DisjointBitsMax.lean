/-
Formalization of the elementary disjoint-bits maximization used in
`adjacent-math/symmetric-product-spin/paper/SequentialTopologicalComplexityBounds.md`
("Exact ordinary mod-two cup-length" section): for `n ≥ 1` and
`L = 2 ^ (⌊log₂ n⌋ + 1) - 1`,

  max {k + ℓ : 0 ≤ k, ℓ ≤ n, k & ℓ = 0} = L,

attained e.g. at `k = 2 ^ ⌊log₂ n⌋`, `ℓ = 2 ^ ⌊log₂ n⌋ - 1`
(the paper reaches `L` with `k = n`, `ℓ = L - n` instead).
In the paper this is the step "disjoint binary digits of `k` and `ℓ ≤ n`
imply `E = k + ℓ ≤ L`", feeding the formula
`zcl_{2,2}(X) = 2L + min(g, 2n - L)`.

Scope: only this arithmetic maximization. The cohomology ring computation,
the Lucas-parity analysis of the monomials, and all topological conclusions
(zero-divisor cup-length, sequential TC bounds) are NOT formalized here.
-/
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Log
import Mathlib.Order.Bounds.Basic

namespace SymmetricProductSpin

/-- If `k, ℓ < 2 ^ m` have no common one-bit, then `k + ℓ < 2 ^ m`:
the sum is the bitwise or, which still fits in `m` bits.
Proof by induction on `m`, splitting off the least significant bit. -/
private lemma add_lt_two_pow_of_and_eq_zero :
    ∀ (m k ℓ : ℕ), k < 2 ^ m → ℓ < 2 ^ m → k &&& ℓ = 0 → k + ℓ < 2 ^ m
  | 0, k, ℓ, hk, hℓ, _ => by
      simp only [pow_zero] at hk hℓ
      omega
  | m + 1, k, ℓ, hk, hℓ, h => by
      have hland : Nat.bit (Nat.bodd k && Nat.bodd ℓ)
          (Nat.div2 k &&& Nat.div2 ℓ) = 0 := by
        rw [← Nat.land_bit, Nat.bit_bodd_div2, Nat.bit_bodd_div2]
        exact h
      rw [Nat.bit_val] at hland
      have hdiv : Nat.div2 k &&& Nat.div2 ℓ = 0 := by omega
      have hbodd : (Nat.bodd k && Nat.bodd ℓ) = false := by
        cases hb : Nat.bodd k && Nat.bodd ℓ with
        | false => rfl
        | true => simp [hb] at hland
      have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by
        rw [pow_succ]; omega
      have hk2 : Nat.div2 k < 2 ^ m := by
        rw [Nat.div2_val]; omega
      have hℓ2 : Nat.div2 ℓ < 2 ^ m := by
        rw [Nat.div2_val]; omega
      have ih := add_lt_two_pow_of_and_eq_zero m _ _ hk2 hℓ2 hdiv
      have hsum : (Nat.bodd k).toNat + (Nat.bodd ℓ).toNat ≤ 1 := by
        cases hbk : Nat.bodd k <;> cases hbℓ : Nat.bodd ℓ <;> simp_all
      have hk' := Nat.bodd_add_div2 k
      have hℓ' := Nat.bodd_add_div2 ℓ
      omega

/-- Upper bound: `k, ℓ ≤ n` with `k &&& ℓ = 0` give
`k + ℓ ≤ 2 ^ (⌊log₂ n⌋ + 1) - 1`. -/
theorem add_le_of_le_of_and_eq_zero {n k ℓ : ℕ} (hk : k ≤ n) (hℓ : ℓ ≤ n)
    (h : k &&& ℓ = 0) : k + ℓ ≤ 2 ^ (Nat.log2 n + 1) - 1 := by
  have hn : n < 2 ^ (Nat.log2 n + 1) := by
    rw [Nat.log2_eq_log_two]
    simpa [Nat.succ_eq_add_one] using Nat.lt_pow_succ_log_self (b := 2) (by decide) n
  have hlt := add_lt_two_pow_of_and_eq_zero (Nat.log2 n + 1) k ℓ
    (lt_of_le_of_lt hk hn) (lt_of_le_of_lt hℓ hn) h
  omega

/-- Attainment: for `n ≥ 1`, the pair `k = 2 ^ ⌊log₂ n⌋`,
`ℓ = 2 ^ ⌊log₂ n⌋ - 1` satisfies `k, ℓ ≤ n`, `k &&& ℓ = 0` and
`k + ℓ = 2 ^ (⌊log₂ n⌋ + 1) - 1`. -/
theorem exists_add_eq {n : ℕ} (hn : 1 ≤ n) :
    ∃ k ℓ, k ≤ n ∧ ℓ ≤ n ∧ k &&& ℓ = 0 ∧
      k + ℓ = 2 ^ (Nat.log2 n + 1) - 1 := by
  have hpow_le : 2 ^ Nat.log2 n ≤ n := by
    rw [Nat.log2_eq_log_two]
    exact Nat.pow_log_le_self 2 (by omega)
  have hpow_pos : 0 < 2 ^ Nat.log2 n := Nat.two_pow_pos _
  refine ⟨2 ^ Nat.log2 n, 2 ^ Nat.log2 n - 1, hpow_le, by omega, ?_, ?_⟩
  · apply Nat.zero_of_testBit_eq_false
    intro i
    rw [Nat.testBit_land]
    by_cases hi : i = Nat.log2 n
    · subst hi
      have h1 : (2 ^ Nat.log2 n - 1).testBit (Nat.log2 n) = false :=
        Nat.testBit_eq_false_of_lt (by omega)
      simp [h1]
    · have h1 : (2 ^ Nat.log2 n).testBit i = false :=
        Nat.testBit_two_pow_of_ne (Ne.symm hi)
      simp [h1]
  · have hpow : 2 ^ (Nat.log2 n + 1) = 2 * 2 ^ Nat.log2 n := by
      rw [pow_succ]; omega
    omega

/-- Main statement: for `n ≥ 1`,
`max {k + ℓ : 0 ≤ k, ℓ ≤ n, k & ℓ = 0} = 2 ^ (⌊log₂ n⌋ + 1) - 1`. -/
theorem isGreatest_add_of_and_eq_zero {n : ℕ} (hn : 1 ≤ n) :
    IsGreatest {s | ∃ k ℓ, k ≤ n ∧ ℓ ≤ n ∧ k &&& ℓ = 0 ∧ s = k + ℓ}
      (2 ^ (Nat.log2 n + 1) - 1) := by
  constructor
  · obtain ⟨k, ℓ, hk, hℓ, h, hsum⟩ := exists_add_eq hn
    exact ⟨k, ℓ, hk, hℓ, h, hsum.symm⟩
  · intro s hs
    obtain ⟨k, ℓ, hk, hℓ, h, rfl⟩ := hs
    exact add_le_of_le_of_and_eq_zero hk hℓ h

end SymmetricProductSpin
