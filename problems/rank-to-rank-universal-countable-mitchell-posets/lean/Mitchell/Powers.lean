import Mitchell.Limit

/-! # The starting hypothesis and the right powers -/

namespace Mitchell
universe u
variable {X : Type u} [Rank X] {f g j : X → X}

/-- A countably complete elementary self-map with the indicated critical
ladder. At the set-theoretic interpretation the levels are V_{κₙ}. -/
structure Start (j : X → X) : Prop extends Good j where
  fixed : Fixed j 0
  shift (n) : j L[n] = L[n+1]

theorem image_fixed (hf : Map f) (hg : Elementary g) (a : X)
    (h : ∀ x, x ∈ᵣ a → g x = x) : ∀ x, x ∈ᵣ f a → (f ⋆ g) x = x := by
  obtain ⟨F, hF⟩ := graph_on hg a
  have hp : FO (fun z : X => ∀ w, w ∈ᵣ π₁ z → π₂ z •ᵣ w = w) := by first_order
  have e := hf.transfer hp ⟪a, F⟫
  simp only [hf.pair, Rank.left_pair, Rank.right_pair] at e
  intro x hx
  rw [applies hf hg hF _ hx]
  exact e.mpr (fun w hw => (hF w hw).trans (h w hw)) x hx

/-- Right-nested powers. The zeroth power is j. -/
noncomputable def pow (j : X → X) : Nat → X → X
  | 0 => j
  | n+1 => j ⋆ pow j n

namespace Start
variable (hj : Start j)
include hj

theorem power (n : Nat) : Good (pow j n) := by
  induction n with
  | zero => exact hj.toGood
  | succ n ih => exact hj.toGood.application ih

theorem powerFix (n : Nat) : Fixed (pow j n) n := by
  induction n with
  | zero => exact hj.fixed
  | succ n ih =>
    have e := image_fixed hj.toMap (hj.power n).toElementary L[n] ih
    rw [hj.shift] at e
    exact e

theorem powerShift {a b : Nat} (h : a ≤ b) : pow j a L[b] = L[b+1] := by
  induction a generalizing b with
  | zero => exact hj.shift b
  | succ a ih =>
    cases b with
    | zero => omega
    | succ b =>
      rw [pow, ← hj.shift b, braid hj.toMap (hj.power a).toElementary,
          ih (by omega), hj.shift]

theorem powerExp (a : Nat) : Expands (pow j a) := by
  intro b x hx
  by_cases h : a ≤ b
  · rw [hj.powerShift h]
    exact grow (Nat.le_add_right b 1) hx
  · rw [hj.powerFix a _ (below (by omega : b < a))]
    exact hx

theorem powerMiss (a : Nat) (x : X) : pow j a x ≠ L[a] := by
  intro e
  have h : pow j a x ∈ᵣ pow j a L[a] := by
    rw [hj.powerShift (Nat.le_refl a), e]
    exact step a
  have hx := (hj.power a).mem.mp h
  rw [hj.powerFix a x hx] at e
  exact Rank.irr _ (e ▸ hx : (L[a] : X) ∈ᵣ L[a])

theorem pow_app {a b : Nat} (h : a ≤ b) : pow j a ⋆ pow j b = pow j (b+1) := by
  induction a generalizing b with
  | zero => rfl
  | succ a ih =>
    cases b with
    | zero => omega
    | succ b =>
      change (j ⋆ pow j a) ⋆ (j ⋆ pow j b) = j ⋆ pow j (b+1)
      rw [ld hj.toMap (hj.power a).toMap (hj.power b).toElementary, ih (by omega)]

theorem commute {a b : Nat} (h : a ≤ b) :
    pow j a ∘ pow j b = pow j (b+1) ∘ pow j a := by
  rw [← hj.pow_app h]
  exact funext fun x => (braid (hj.power a).toMap (hj.power b).toElementary x).symm

end Start

end Mitchell
