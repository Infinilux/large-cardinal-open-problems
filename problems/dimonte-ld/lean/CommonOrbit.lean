import Lean

set_option autoImplicit false

/-!
Abstract core of the second LD inequality. The common prefix, proper
fixed point, and cofinal non-proper orbit are explicit inputs supplied
by the separate set-theoretic paper proof. No axioms or placeholders.
-/

namespace DimonteLDSecond

universe u

def orbit {α : Type u} (f : α → α) (b : α) : Nat → α
  | 0 => b
  | n + 1 => f (orbit f b n)

theorem common_orbit_separation {α : Type u} (lt : α → α → Prop)
    (irrefl : ∀ x, ¬ lt x x)
    (trans : ∀ {x y z}, lt x y → lt y z → lt x z)
    (j k jj kj : α → α) (b : α)
    (common : j b = k b)
    (jj_transport : ∀ x, jj (j x) = j (j x))
    (kj_transport : ∀ x, kj (k x) = k (j x))
    (j_strict : ∀ x y, lt x y → lt (j x) (j y))
    (j_fixed_above : ∃ c, lt b c ∧ j c = c)
    (k_orbit_cofinal : ∀ c, ∃ n, lt c (orbit k b n)) :
    jj ≠ kj := by
  intro heq
  have closed : ∀ x, j x = k x → j (j x) = k (j x) := by
    intro x hx
    calc
      j (j x) = jj (j x) := (jj_transport x).symm
      _ = kj (j x) := congrFun heq _
      _ = kj (k x) := congrArg kj hx
      _ = k (j x) := kj_transport x
  have agree : ∀ n, j (orbit j b n) = k (orbit j b n) := by
    intro n
    induction n with
    | zero => exact common
    | succ n ih => exact closed (orbit j b n) ih
  have same_orbits : ∀ n, orbit j b n = orbit k b n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      change j (orbit j b n) = k (orbit k b n)
      calc
        _ = k (orbit j b n) := agree n
        _ = _ := congrArg k ih
  obtain ⟨c, bc, fixed⟩ := j_fixed_above
  have bounded : ∀ n, lt (orbit j b n) c := by
    intro n
    induction n with
    | zero => exact bc
    | succ n ih =>
      change lt (j (orbit j b n)) c
      simpa only [fixed] using j_strict (orbit j b n) c ih
  obtain ⟨n, hn⟩ := k_orbit_cofinal c
  have back : lt (orbit k b n) c := by
    rw [← same_orbits n]
    exact bounded n
  exact irrefl c (trans hn back)

/-- A non-losing prefix chosen before the opponent selects either mode
is simultaneously a legal non-losing prefix for both modes. This only
formalizes the logical fork, not the existence of the set-theoretic
quasistrategy. -/
theorem fork_prefix {P : Type u}
    (safe : P → Prop) (safeAfter : P → Bool → Prop)
    (initial : ∃ p, safe p)
    (all_branches : ∀ p, safe p → ∀ mode, safeAfter p mode) :
    ∃ p, safe p ∧ safeAfter p false ∧ safeAfter p true := by
  obtain ⟨p, hp⟩ := initial
  exact ⟨p, hp, all_branches p hp false, all_branches p hp true⟩

#print axioms common_orbit_separation
#print axioms fork_prefix

end DimonteLDSecond
