import Std

/-! # Pairing natural numbers -/
namespace NatCode
def pair (a b : Nat) := (a+b)*(a+b)+a
theorem pair_lt {a b c d} (h : a+b < c+d) : pair a b < pair c d := by
  have e := Nat.mul_le_mul h h
  rw [Nat.succ_mul,Nat.mul_succ] at e
  unfold pair; omega
theorem pair_inj {a b c d} (h : pair a b = pair c d) : a = c ∧ b = d := by
  rcases Nat.lt_trichotomy (a+b) (c+d) with lt|eq|gt
  · have := pair_lt lt; omega
  · unfold pair at h; rw [eq] at h; omega
  · have := pair_lt gt; omega

end NatCode
