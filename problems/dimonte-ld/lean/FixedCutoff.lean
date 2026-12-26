import Lean

set_option autoImplicit false

/-!
# Abstract cutoff-separation core

This file models the final contradiction in the paper. The image/cutoff
transport, unboundedness of the non-proper orbit, and fixed points of the
proper map are explicit hypotheses, not Lean axioms about set theory.
It does not formalize the construction of the Icarus inner models.
-/

namespace DimonteLD

universe u

def orbit {α : Type u} (f : α → α) (b : α) : Nat → α
  | 0 => b
  | n + 1 => f (orbit f b n)

theorem cutoff_separation {α : Type u} (lt : α → α → Prop)
    (irrefl : ∀ x, ¬ lt x x)
    (trans : ∀ {x y z}, lt x y → lt y z → lt x z)
    (j k jk kk : α → α) (b : α)
    (cutoff_transport : jk = kk → j b = k b)
    (jk_transport : ∀ x, jk (j x) = j (k x))
    (kk_transport : ∀ x, kk (k x) = k (k x))
    (j_strict : ∀ x y, lt x y → lt (j x) (j y))
    (j_fixed_cofinal : ∀ x, ∃ c, lt x c ∧ j c = c)
    (k_orbit_cofinal : ∀ c, ∃ n, lt c (orbit k b n)) :
    jk ≠ kk := by
  intro heq
  have agree : ∀ n, j (orbit k b n) = k (orbit k b n) := by
    intro n
    induction n with
    | zero =>
      exact cutoff_transport heq
    | succ n ih =>
      change j (k (orbit k b n)) = k (k (orbit k b n))
      calc
        j (k (orbit k b n)) = jk (j (orbit k b n)) :=
          (jk_transport (orbit k b n)).symm
        _ = kk (j (orbit k b n)) := congrFun heq _
        _ = kk (k (orbit k b n)) := congrArg kk ih
        _ = k (k (orbit k b n)) := kk_transport _
  have same_orbits : ∀ n, orbit j b n = orbit k b n := by
    intro n
    induction n with
    | zero =>
      rfl
    | succ n ih =>
      change j (orbit j b n) = k (orbit k b n)
      rw [ih]
      exact agree n
  obtain ⟨c, bc, fixed⟩ := j_fixed_cofinal b
  have bounded : ∀ n, lt (orbit j b n) c := by
    intro n
    induction n with
    | zero =>
      exact bc
    | succ n ih =>
      change lt (j (orbit j b n)) c
      simpa only [fixed] using j_strict (orbit j b n) c ih
  obtain ⟨n, hn⟩ := k_orbit_cofinal c
  have back : lt (orbit k b n) c := by
    rw [← same_orbits n]
    exact bounded n
  exact irrefl c (trans hn back)

#print axioms cutoff_separation

end DimonteLD
