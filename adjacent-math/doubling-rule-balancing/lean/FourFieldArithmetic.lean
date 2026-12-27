import Std

namespace DoublingRule

private theorem pow2_mod3 (e : Nat) : 2^e % 3 = 1 ∨ 2^e % 3 = 2 := by
  induction e with
  | zero => exact Or.inl rfl
  | succ e ih =>
    rw [Nat.pow_succ, Nat.mul_mod]
    rcases ih with h | h <;> rw [h] <;> decide

private theorem pow2_mod5 (e : Nat) :
    2^e % 5 = 1 ∨ 2^e % 5 = 2 ∨ 2^e % 5 = 3 ∨ 2^e % 5 = 4 := by
  induction e with
  | zero => exact Or.inl rfl
  | succ e ih =>
    rw [Nat.pow_succ, Nat.mul_mod]
    rcases ih with h | h | h | h <;> rw [h] <;> decide

private theorem no3 {n e : Nat} (hn : n = 2^e) : 2*n % 3 ≠ 0 := by
  have h := pow2_mod3 (e+1)
  rw [Nat.pow_succ, ← hn, Nat.mul_comm n] at h
  omega

private theorem no5 {n e : Nat} (hn : n = 2^e) : 2*n % 5 ≠ 0 := by
  have h := pow2_mod5 (e+1)
  rw [Nat.pow_succ, ← hn, Nat.mul_comm n] at h
  omega

private theorem descriptorOdd {x y n : Nat} (h : x < y) :
    2*x = y-x ∨ 2*x + (y-x) = 2*n ↔ y = 3*x ∨ x+y = 2*n := by omega

/-- Arithmetic case of a sorted all-odd four-field witness: if every move's
    even outputs are equal or complementary, the input was already paired. -/
theorem four_odds_paired {n e a b c d : Nat} (hn : n = 2^e)
    (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (hsum : a+b+c+d = 4*n)
    (h : ∀ x ∈ [a,b,c,d], ∀ y ∈ [a,b,c,d], x < y →
      2*x = y-x ∨ 2*x+(y-x) = 2*n) :
    a = b ∧ c = d := by
  have h3 := no3 hn
  have h5 := no5 hn
  have hpair (x) (hx : x ∈ [a,b,c,d]) (y) (hy : y ∈ [a,b,c,d]) :
      x = y ∨ y ≤ x ∨ y = 3*x ∨ x+y = 2*n := by
    by_cases hh : x < y
    · exact Or.inr (Or.inr ((descriptorOdd hh).mp (h x hx y hy hh)))
    · exact Or.inr (Or.inl (by omega))
  have hxab := hpair a (by simp) b (by simp)
  have hxac := hpair a (by simp) c (by simp)
  have hxad := hpair a (by simp) d (by simp)
  have hxbc := hpair b (by simp) c (by simp)
  have hxbd := hpair b (by simp) d (by simp)
  have hxcd := hpair c (by simp) d (by simp)
  omega

private theorem parity_min {a b x n : Nat}
    (ha : a % 2 = 0) (hx : x % 2 = 1) (hn : n % 2 = 0)
    (h : 2*min a x = b ∨ 2*min a x + b = 2*n) :
    (a ≤ x ∧ b % 4 = 0) ∨ (x < a ∧ b % 4 = 2) := by
  by_cases hc : a ≤ x
  · rw [Nat.min_eq_left hc] at h
    exact Or.inl ⟨hc, by omega⟩
  · have hm : x ≤ a := by omega
    rw [Nat.min_eq_right hm] at h
    exact Or.inr ⟨by omega, by omega⟩

private theorem odd_quarter {n e u : Nat} (hn : n = 2^e)
    (hx : n = 4*u) (ho : u % 2 = 1) : u = 1 := by
  have he : e < 3 := by
    apply Classical.byContradiction
    intro h
    have heq : e = (e-3)+3 := by omega
    have hh : 8 * 2^(e-3) = n := by
      calc
        8 * 2^(e-3) = 2^(e-3) * 8 := Nat.mul_comm ..
        _ = 2^((e-3)+3) := by rw [Nat.pow_add]
        _ = n := by rw [← heq, ← hn]
    omega
  have hs : e = 0 ∨ e = 1 ∨ e = 2 := by omega
  rcases hs with hh | hh | hh <;> subst e <;> simp at hn <;> omega

/-- Arithmetic case of a two-odd four-field witness. If each of the four
    odd-even moves has compatible even outputs, this is the exceptional
    (1,3,6,6) predecessor at target 4. -/
theorem two_odds_exception {n e u v a b : Nat} (hn : n = 2^e)
    (hEvenN : n % 2 = 0) (ha : 0 < a) (hu : 0 < u)
    (hab : a ≤ b) (huv : u ≤ v)
    (hau : a % 2 = 0) (hbu : b % 2 = 0)
    (huo : u % 2 = 1) (hvo : v % 2 = 1)
    (hsum : a+b+u+v = 4*n)
    (h₁ : 2*min a u = b ∨ 2*min a u+b = 2*n)
    (h₂ : 2*min a v = b ∨ 2*min a v+b = 2*n)
    (h₃ : 2*min b u = a ∨ 2*min b u+a = 2*n)
    (h₄ : 2*min b v = a ∨ 2*min b v+a = 2*n) :
    n = 4 ∧ u = 1 ∧ v = 3 ∧ a = 6 ∧ b = 6 := by
  have p₁ := parity_min hau huo hEvenN h₁
  have p₂ := parity_min hau hvo hEvenN h₂
  have p₃ := parity_min hbu huo hEvenN h₃
  have p₄ := parity_min hbu hvo hEvenN h₄
  rcases p₁ with ⟨p₁,q₁⟩ | ⟨p₁,q₁⟩ <;>
    rcases p₃ with ⟨p₃,q₃⟩ | ⟨p₃,q₃⟩
  · rw [Nat.min_eq_left p₁] at h₁
    rw [Nat.min_eq_left p₃] at h₃
    have m₃ := no3 hn
    have m₅ := no5 hn
    clear h₂ h₄ p₂ p₄
    rcases h₁ with h₁ | h₁ <;> rcases h₃ with h₃ | h₃ <;> omega
  · have pp : a % 4 = 2 := q₃
    have p₅ : a ≤ v := by omega
    have p₆ : v ≤ b := by omega
    rw [Nat.min_eq_left p₁] at h₁
    rw [Nat.min_eq_right (by omega : u ≤ b)] at h₃
    rw [Nat.min_eq_right p₆] at h₄
    clear h₂ p₂ p₄
    rcases h₁ with h₁ | h₁ <;> rcases h₃ with h₃ | h₃ <;> rcases h₄ with h₄ | h₄ <;> omega
  · omega
  · have p₅ : v ≤ a := by omega
    have p₆ : v ≤ b := by omega
    rw [Nat.min_eq_right (by omega : u ≤ a)] at h₁
    rw [Nat.min_eq_right p₅] at h₂
    rw [Nat.min_eq_right (by omega : u ≤ b)] at h₃
    rw [Nat.min_eq_right p₆] at h₄
    clear p₂ p₄
    have cases_summary : n = 4*u ∧ v = 3*u ∧ a = 6*u ∧ b = 6*u := by
      rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;>
        rcases h₃ with h₃ | h₃ <;> rcases h₄ with h₄ | h₄ <;> omega
    have h1 := odd_quarter hn cases_summary.1 huo
    omega

#print axioms four_odds_paired
#print axioms two_odds_exception

end DoublingRule
