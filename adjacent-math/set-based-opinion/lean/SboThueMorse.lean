/-
整题覆盖（第一篇）：Thue–Morse 字的递推、无重叠/无立方、无平方前缀。仓库已有整题形式化，本次迁移核对。
-/

import Std

namespace FixedConfidence

/-- Parity of the number of 1s in the ordinary binary expansion. -/
def tm (n : Nat) : Bool :=
  if h : n = 0 then false else
    (tm (n / 2)) ^^ (n % 2 == 1)
termination_by n
decreasing_by omega

@[simp] theorem tm_zero : tm 0 = false := by rw [tm]; simp

@[simp] theorem tm_even (i : Nat) : tm (2*i) = tm i := by
  by_cases h : i = 0
  · simp [h]
  rw [tm]
  have h₁ : 2*i ≠ 0 := by omega
  have h₂ : (2*i)/2 = i := by omega
  have h₃ : (2*i)%2 = 0 := by omega
  simp [h₁,h₂,h₃]

@[simp] theorem tm_odd (i : Nat) : tm (2*i+1) = !tm i := by
  rw [tm]
  have h₂ : (2*i+1)/2 = i := by omega
  have h₃ : (2*i+1)%2 = 1 := by omega
  simp [h₂,h₃]

private theorem comp_at_even (a : Nat) (ha : a%2=0) :
    tm (a+1) = !tm a := by
  have he : a = 2*(a/2) := by omega
  calc
    tm (a+1) = tm (2*(a/2)+1) := congrArg (fun j => tm (j+1)) he
    _ = !tm (a/2) := tm_odd _
    _ = !tm a := by rw [← tm_even (a/2), ← he]

private theorem even_subsample {a i j : Nat}
    (h : tm (a+2*i) = tm (a+2*j)) :
    tm (a/2+i) = tm (a/2+j) := by
  rcases Nat.mod_two_eq_zero_or_one a with ha|ha
  · have hi : a+2*i = 2*(a/2+i) := by omega
    have hj : a+2*j = 2*(a/2+j) := by omega
    simpa only [hi,hj,tm_even] using h
  · have hi : a+2*i = 2*(a/2+i)+1 := by omega
    have hj : a+2*j = 2*(a/2+j)+1 := by omega
    have hh : (!tm (a/2+i)) = !tm (a/2+j) := by simpa only [hi,hj,tm_odd] using h
    simpa only [Bool.not_not] using congrArg Bool.not hh

private theorem alternating_endpoint (v : Nat → Bool) (p : Nat)
    (h : ∀ i < p, v (i+1) = !v i) :
    v p = if p%2=0 then v 0 else ! v 0 := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [h p (by omega),ih (fun i hi => h i (by omega))]
    by_cases hp : p%2=0
    · have hp' : (p+1)%2≠0 := by omega
      simp [hp,hp']
    · have hp' : (p+1)%2=0 := by omega
      simp [hp,hp']

/-- No length-(2p+1) consecutive Thue--Morse segment has period p. -/
theorem tm_overlap_free (p : Nat) (hp : 0<p) (s : Nat) :
    ¬ (∀ i ≤ p, tm (s+i) = tm (s+i+p)) := by
  induction p using Nat.strongRecOn generalizing s with
  | ind p ih =>
    intro h
    by_cases hep : p%2=0
    · let q := p/2
      have hq : 0<q := by dsimp [q]; omega
      have hql : q<p := by dsimp [q]; omega
      have hq2 : p=2*q := by dsimp [q]; omega
      apply ih q hql hq (s/2)
      intro i hi
      rw [Nat.add_assoc]
      apply even_subsample (a := s) (i := i) (j := i+q)
      have hh := h (2*i) (by omega)
      rwa [hq2, show s + 2*i + 2*q = s+2*(i+q) by omega] at hh
    · have ht : ∀ i<p, tm (s+(i+1)) = !tm (s+i) := by
        intro i hi
        by_cases hsi : (s+i)%2=0
        · simpa only [Nat.add_assoc] using comp_at_even (s+i) hsi
        · have he : (s+i+p)%2=0 := by omega
          have hh := comp_at_even (s+i+p) he
          have heq : s+i+p+1 = s+(i+1)+p := by omega
          rw [heq, ← h (i+1) (by omega), ← h i (by omega)] at hh
          exact hh
      have halt := alternating_endpoint (fun i => tm (s+i)) p ht
      simp only [hep,ite_false,Nat.add_zero] at halt
      have h0 := h 0 (by omega)
      simp only [Nat.add_zero] at h0
      have he := h0.trans halt
      cases hh : tm s <;> simp [hh] at he

/-- In particular, no length-(3p) consecutive segment is a cube. -/
theorem tm_cube_free (p : Nat) (hp : 0<p) (s : Nat) :
    ¬ (∀ i < 2*p, tm (s+i) = tm (s+i+p)) := by
  intro h
  exact tm_overlap_free p hp s (fun i hi => h i (by omega))

/-- A useful equivalent form: three consecutive digits cannot coincide. -/
theorem tm_no_three (i : Nat) : ¬ (tm i = tm (i+1) ∧ tm (i+1) = tm (i+2)) := by
  intro ⟨h1,h2⟩
  apply tm_overlap_free 1 (by decide) i
  intro j hj
  have h : j=0 ∨ j=1 := by omega
  rcases h with rfl|rfl <;> simpa using ‹_›

/-- No nonempty Thue--Morse prefix is a square. -/
theorem tm_prefix_not_square (k : Nat) (hk : 0<k) :
    ¬ (∀ i<k, tm i = tm (i+k)) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro h
    by_cases he : k%2=0
    · let q := k/2
      have hq : 0<q := by dsimp [q]; omega
      have hql : q<k := by dsimp [q]; omega
      have hq2 : k=2*q := by dsimp [q]; omega
      apply ih q hql hq
      intro i hi
      have hh := h (2*i) (by omega)
      rw [hq2, show 2*i+2*q = 2*(i+q) by omega, tm_even, tm_even] at hh
      exact hh
    · by_cases h1 : k=1
      · subst k
        have hh := h 0 (by decide)
        have hv : tm 1 = !tm 0 := tm_odd 0
        have hn : tm 0 ≠ tm 1 := by rw [hv,tm_zero]; decide
        exact hn (by simpa using hh)
      by_cases h3 : k=3
      · subst k
        have hh := h 2 (by decide)
        have hv : tm 5 = !tm 2 := tm_odd 2
        have hn : tm 2 ≠ tm 5 := by rw [hv]; cases tm 2 <;> decide
        exact hn (by simpa using hh)
      let q := k/2
      have hq2 : k=2*q+1 := by dsimp [q]; omega
      have haux (i : Nat) (hi : i<q) : tm (q+i) = tm (q+i+1) := by
        have hh₁ := h (2*i) (by omega)
        have hh₂ := h (2*i+1) (by omega)
        rw [hq2,show 2*i+(2*q+1) = 2*(q+i)+1 by omega,tm_even,tm_odd] at hh₁
        rw [hq2,show 2*i+1+(2*q+1) = 2*(q+i+1) by omega,tm_odd,tm_even] at hh₂
        rw [hh₁] at hh₂
        simpa using hh₂
      apply tm_no_three q
      exact ⟨by simpa using haux 0 (by omega),
        by simpa [Nat.add_assoc] using haux 1 (by omega)⟩

#print axioms tm_overlap_free
#print axioms tm_prefix_not_square

end FixedConfidence

