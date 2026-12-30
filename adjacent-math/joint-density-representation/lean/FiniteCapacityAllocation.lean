/-
Finite capacity allocation: the greedy distribution step of §3 of
`ArbitraryMetricJointRepresentation.md` (joint representation of upper and
lower degrees of convergence on arbitrary metric spaces), in its finite form.

Scope: only the allocation fact used in §3 ("one can distribute an arbitrary
prescribed amount m ∈ [0,1] among y ≠ x subject to capacity h(y): enumerate
those points and at each step allocate the minimum of the remaining amount
and capacity"), specialised to a finite set `s`.  The metric-space theorem,
the weak-limit / Portmanteau arguments, the compactification, and the
countable/infinite-capacity cases of the paper are not formalised here.

Main statement: if `s` is a finite set, `h ≥ 0`, and
`0 ≤ t ≤ ∑ y ∈ s \ {x}, h y`, then there is `p` with `0 ≤ p ≤ h` pointwise,
`p x = 0`, `p = 0` outside `s`, and `∑ y ∈ s, p y = t`.
-/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

open Finset

namespace JointDensityRepresentation

variable {α : Type*} [DecidableEq α]

/-- Greedy allocation on a finite set: any amount `t` between `0` and the
total capacity `∑ y ∈ s, h y` can be distributed over `s` within the
pointwise capacities `h`, vanishing outside `s`. -/
theorem exists_allocation (s : Finset α) (h : α → ℝ) (hh : ∀ y, 0 ≤ h y)
    (t : ℝ) (ht0 : 0 ≤ t) (ht : t ≤ ∑ y ∈ s, h y) :
    ∃ p : α → ℝ, (∀ y, 0 ≤ p y) ∧ (∀ y, p y ≤ h y) ∧
      (∀ y ∉ s, p y = 0) ∧ ∑ y ∈ s, p y = t := by
  induction s using Finset.induction_on generalizing t with
  | empty =>
    simp only [sum_empty] at ht
    exact ⟨0, fun _ => le_refl 0, fun y => hh y, fun _ _ => rfl,
      by simp [le_antisymm ht ht0]⟩
  | insert a s ha ih =>
    rw [sum_insert ha] at ht
    by_cases hcase : t ≤ h a
    · -- Put everything at `a`.
      refine ⟨Function.update 0 a t, ?_, ?_, ?_, ?_⟩
      · intro y
        by_cases hy : y = a
        · subst hy; simp [ht0]
        · simp [Function.update_of_ne hy]
      · intro y
        by_cases hy : y = a
        · subst hy; simp [hcase]
        · simp [Function.update_of_ne hy, hh y]
      · intro y hy
        have hya : y ≠ a := fun h => hy (by rw [h]; exact mem_insert_self a s)
        simp [Function.update_of_ne hya]
      · rw [sum_insert ha]
        simp [Function.update_self]
        exact sum_eq_zero (fun y hy => by
          have hya : y ≠ a := fun h => ha (by rw [← h]; exact hy)
          simp [Function.update_of_ne hya])
    · -- Fill `a` to capacity and distribute the remainder over `s`.
      push Not at hcase
      obtain ⟨p₀, hp₀_nonneg, hp₀_le, hp₀_out, hp₀_sum⟩ :=
        ih (t - h a) (by linarith) (by linarith)
      refine ⟨Function.update p₀ a (h a), ?_, ?_, ?_, ?_⟩
      · intro y
        by_cases hy : y = a
        · subst hy; simp [hh y]
        · rw [Function.update_of_ne hy]; exact hp₀_nonneg y
      · intro y
        by_cases hy : y = a
        · subst hy; simp
        · rw [Function.update_of_ne hy]; exact hp₀_le y
      · intro y hy
        have hya : y ≠ a := fun h => hy (by rw [h]; exact mem_insert_self a s)
        have hys : y ∉ s := fun h => hy (mem_insert_of_mem h)
        rw [Function.update_of_ne hya]; exact hp₀_out y hys
      · rw [sum_insert ha]
        have hsum : ∑ y ∈ s, Function.update p₀ a (h a) y = ∑ y ∈ s, p₀ y :=
          sum_congr rfl (fun y hy =>
            Function.update_of_ne (fun h => ha (by rw [← h]; exact hy)) _ _)
        rw [hsum, hp₀_sum]
        simp

/-- The finite form of the §3 allocation step: a prescribed amount `t`
within the total capacity of `s \ {x}` can be distributed over `s` within
capacity `h`, putting no mass at `x` and none outside `s`. -/
theorem exists_allocation_avoiding (s : Finset α) (x : α) (h : α → ℝ)
    (hh : ∀ y, 0 ≤ h y) (t : ℝ) (ht0 : 0 ≤ t)
    (ht : t ≤ ∑ y ∈ s.erase x, h y) :
    ∃ p : α → ℝ, (∀ y, 0 ≤ p y) ∧ (∀ y, p y ≤ h y) ∧ p x = 0 ∧
      (∀ y ∉ s, p y = 0) ∧ ∑ y ∈ s, p y = t := by
  obtain ⟨p, hp_nonneg, hp_le, hp_out, hp_sum⟩ :=
    exists_allocation (s.erase x) h hh t ht0 ht
  have hpx : p x = 0 := hp_out x (by simp)
  refine ⟨p, hp_nonneg, hp_le, hpx, fun y hy => hp_out y (fun h => hy (mem_of_mem_erase h)), ?_⟩
  by_cases hx : x ∈ s
  · rw [← hp_sum, ← sum_erase_add _ _ hx, hpx, add_zero]
  · rw [← hp_sum, erase_eq_of_notMem hx]

end JointDensityRepresentation
