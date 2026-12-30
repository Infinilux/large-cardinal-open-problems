/-
Formalization scope: only the label pair-sum uniqueness claim in §1 of
`adjacent-math/degree-set-mst/paper/WeightedVertexCoverHardness.md`
("All unordered pair sums of labels uniquely determine their unordered pair").

The assignment gadget, degree conditions, spanning-tree construction, and the
W[1]-hardness reduction itself are NOT formalized here.

Following the paper, the `m` vertices are numbered `1` to `m`, the vertex with
index `a` gets label `B * a + a ^ 2`, and `B > 2 * m ^ 2`.  Equality of two
label pair sums then forces equality of the index sums and of the
index-square sums (quotient and remainder on division by `B`, since
`a ^ 2 + b ^ 2 ≤ 2 * m ^ 2 < B`), and those two equalities determine the
unordered pair of indices.
-/

import Mathlib.Data.Multiset.ZeroCons

namespace DegreeSetMst

/-- The label of the vertex with index `a`, as in §1 of the paper. -/
def label (B a : ℕ) : ℕ := B * a + a ^ 2

/-- Quotient/remainder uniqueness: if `X, Y < B` and `B * S + X = B * T + Y`,
then `S = T` and `X = Y`. -/
theorem eq_of_mul_add_eq_mul_add {B S T X Y : ℕ} (hX : X < B) (hY : Y < B)
    (h : B * S + X = B * T + Y) : S = T ∧ X = Y := by
  have hST : S = T := by
    by_cases hlt : S < T
    · have hle : B * (S + 1) ≤ B * T := Nat.mul_le_mul_left B (by omega)
      have hexp : B * (S + 1) = B * S + B := by rw [Nat.mul_add, Nat.mul_one]
      omega
    · by_cases hgt : T < S
      · have hle : B * (T + 1) ≤ B * S := Nat.mul_le_mul_left B (by omega)
        have hexp : B * (T + 1) = B * T + B := by rw [Nat.mul_add, Nat.mul_one]
        omega
      · omega
  refine ⟨hST, ?_⟩
  subst hST
  omega

/-- **Label pair-sum uniqueness** (§1 of the paper).

If `B > 2 * m ^ 2` and `a, b, c, d` are vertex indices in `1, …, m` with
`(B * a + a ^ 2) + (B * b + b ^ 2) = (B * c + c ^ 2) + (B * d + d ^ 2)`,
then the two pairs agree in one of the two orders. -/
theorem label_pair_unique' {m B a b c d : ℕ} (hB : 2 * m ^ 2 < B)
    (ha : 1 ≤ a) (ha' : a ≤ m) (hb : 1 ≤ b) (hb' : b ≤ m)
    (hc : 1 ≤ c) (hc' : c ≤ m) (hd : 1 ≤ d) (hd' : d ≤ m)
    (h : label B a + label B b = label B c + label B d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  -- Rewrite both pair sums as `B * (index sum) + (index-square sum)`.
  have hsum : B * (a + b) + (a ^ 2 + b ^ 2) = B * (c + d) + (c ^ 2 + d ^ 2) := by
    have h' := h
    simp only [label] at h'
    rw [Nat.left_distrib, Nat.left_distrib]
    omega
  -- The remainders are `< B`, so quotient and remainder are unique.
  have hlt₁ : a ^ 2 + b ^ 2 < B := by
    have h1 : a ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left ha' 2
    have h2 : b ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hb' 2
    omega
  have hlt₂ : c ^ 2 + d ^ 2 < B := by
    have h1 : c ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hc' 2
    have h2 : d ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hd' 2
    omega
  obtain ⟨hs, hq⟩ := eq_of_mul_add_eq_mul_add hlt₁ hlt₂ hsum
  -- Equal index sums and equal index-square sums determine the unordered pair:
  -- `(a - c) * (a - d) = 0` over the integers.
  have hs' : (a : ℤ) + b = c + d := by omega
  have hq' : (a : ℤ) ^ 2 + b ^ 2 = c ^ 2 + d ^ 2 := by grind
  have hab : (a : ℤ) * b = c * d := by
    have e1 : ((a : ℤ) + b) ^ 2 = a ^ 2 + 2 * (a * b) + b ^ 2 := by grind
    have e2 : ((c : ℤ) + d) ^ 2 = c ^ 2 + 2 * (c * d) + d ^ 2 := by grind
    have hsq := congrArg (· ^ 2) hs'
    omega
  have hfactor : ((a : ℤ) - c) * (a - d) = 0 := by
    have hexp : ((a : ℤ) - c) * (a - d) = a ^ 2 - a * (c + d) + c * d := by grind
    rw [hexp, ← hs', ← hab]
    grind
  rcases Int.mul_eq_zero.mp hfactor with h' | h'
  · -- `a = c`, hence `b = d` from the index-sum equality.
    have hac : a = c := by
      have : (a : ℤ) = c := by omega
      omega
    have hbd : b = d := by omega
    exact Or.inl ⟨hac, hbd⟩
  · -- `a = d`, hence `b = c` from the index-sum equality.
    have had : a = d := by
      have : (a : ℤ) = d := by omega
      omega
    have hbc : b = c := by omega
    exact Or.inr ⟨had, hbc⟩

/-- Multiset form of `label_pair_unique'`: the unordered pairs agree,
`{a, b} = {c, d}`. -/
theorem label_pair_unique {m B a b c d : ℕ} (hB : 2 * m ^ 2 < B)
    (ha : 1 ≤ a) (ha' : a ≤ m) (hb : 1 ≤ b) (hb' : b ≤ m)
    (hc : 1 ≤ c) (hc' : c ≤ m) (hd : 1 ≤ d) (hd' : d ≤ m)
    (h : label B a + label B b = label B c + label B d) :
    ({a, b} : Multiset ℕ) = {c, d} := by
  rcases label_pair_unique' hB ha ha' hb hb' hc hc' hd hd' h with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact Multiset.pair_comm _ _

end DegreeSetMst
