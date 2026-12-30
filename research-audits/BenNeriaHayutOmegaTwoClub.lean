import Std

/-! Ben-Neria–Hayut Q4.12, verification of the limit fusion in §4 and
the club-trace dichotomy in §5 of the research draft.

Source: BenNeriaHayutOmegaTwo.md, Question 4.12 of Ben-Neria–Hayut.
Reproduce: Lean 4.36.0; `lean --trust=0 -DwarningAsError=true BenNeriaHayutOmegaTwoClub.lean`.

This file checks the new structural implications, not the relative
consistency theorem. It does not formalize the measurable preparation,
Jensen RCS iteration, countably closed model selection or supply of common
old measure-one commitments, or the OD-to-ground argument. The decay of
commitments is encoded by end extension; `free` is cofinality omega-one,
and the stationarity test in the manuscript uses cofinality omega. -/
namespace OmegaTwoClub

universe u v

section Fusion
variable {O : Type u} [LT O]
variable {I : Type v}

/-- Closure at nonzero limit points below the ambient ordinal. -/
def Closed (c : O → Prop) : Prop :=
  ∀ x : O, (∃ w, w < x) →
    (∀ w, w < x → ∃ y, c y ∧ w < y ∧ y < x) → c x

structure Condition (O : Type u) [LT O] (U : (O → Prop) → Prop) where
  stem : O → Prop
  closed : Closed stem
  bounded : ∃ b, ∀ x, stem x → x = b ∨ x < b
  commitment : O → Prop
  measureOne : U commitment

/-- `free` is the predicate that records the automatically allowed cofinality. -/
def Extends {U : (O → Prop) → Prop} (free : O → Prop)
    (p q : Condition O U) : Prop :=
  (∀ x, q.stem x → p.stem x) ∧
  (∀ x y, p.stem x → ¬ q.stem x → q.stem y → y < x) ∧
  (∀ x, p.stem x → ¬ q.stem x → q.commitment x ∨ free x) ∧
  (∀ x, p.commitment x → q.commitment x)

/-- Eventual membership on the guiding sequence, including the countable end
point if it is on that sequence; at the final step the end point is free. -/
theorem endpoint_allowed
    {U : (O → Prop) → Prop} (free guiding : O → Prop)
    (p : I → Condition O U) (marker : I → O) (γ : O)
    (below : ∀ i, marker i < γ)
    (eventual : ∀ i x, guiding x → marker i < x → (p i).commitment x)
    (atEnd : guiding γ ∨ free γ) :
    ∀ i, (p i).commitment γ ∨ free γ := by
  intro i
  rcases atEnd with h | h
  · exact Or.inl (eventual i γ h (below i))
  · exact Or.inr h

variable [LT I]

/-- The union with the new maximum appended is closed and extends every
condition in the chain. The two real forcing inputs are stated explicitly:
cofinality of the interleaved maxima and a common old measure-one commitment. -/

theorem fusion
    (strictIrrefl : ∀ x : O, ¬ x < x)
    (trans : ∀ {x y z : O}, x < y → y < z → x < z)
    (tri : ∀ x y : O, x < y ∨ x = y ∨ y < x)
    (indexTotal : ∀ i j : I, i < j ∨ i = j ∨ j < i)
    {U : (O → Prop) → Prop} (free : O → Prop)
    (p : I → Condition O U) (top : I → O) (γ : O)
    (later : ∀ i j, i < j → Extends free (p j) (p i))
    (max_bound : ∀ i x, (p i).stem x → x = top i ∨ x < top i)
    (max_mem : ∀ i, (p i).stem (top i))
    (max_lt : ∀ i, top i < γ)
    (cofinal : ∀ x, x < γ → ∃ i, x < top i)
    (endAllowed : ∀ i, (p i).commitment γ ∨ free γ)
    (A : O → Prop) (hA : U A)
    (common : ∀ i x, A x → (p i).commitment x) :
    ∃ q : Condition O U, q.stem = (fun x => x = γ ∨ ∃ i, (p i).stem x) ∧
      q.commitment = A ∧ ∀ i, Extends free q (p i) := by
  have notself := strictIrrefl
  let c : O → Prop := fun x => x = γ ∨ ∃ i, (p i).stem x
  have old_below : ∀ i x, (p i).stem x → x < γ := by
    intro i x hx
    rcases max_bound i x hx with rfl | h
    · exact max_lt i
    · exact trans h (max_lt i)
  have agree : ∀ i j x, x < top i → (p j).stem x → (p i).stem x := by
    intro i j x hxt hx
    rcases indexTotal i j with h | h | h
    · by_cases hnot : (p i).stem x
      · exact hnot
      ·
        exact False.elim (notself x (trans hxt ((later i j h).2.1 x (top i) hx hnot (max_mem i))))
    · exact h.symm ▸ hx
    · exact (later j i h).1 x hx
  have hclosed : Closed c := by
    intro x nonzero hcof
    rcases tri x γ with hx | hx | hx
    · obtain ⟨i, hi⟩ := cofinal x hx
      right
      refine ⟨i, (p i).closed x nonzero ?_⟩
      intro w hw
      obtain ⟨y, hy, hwy, hyx⟩ := hcof w hw
      refine ⟨y, ?_, hwy, hyx⟩
      rcases hy with rfl | ⟨j, hj⟩
      · exact False.elim (notself x (trans hx hyx))
      · exact agree i j y (trans hyx hi) hj
    · exact Or.inl hx
    · obtain ⟨y, hy, hγy, _⟩ := hcof γ hx
      rcases hy with rfl | ⟨i, hi⟩
      · exact False.elim (notself y hγy)
      · exact False.elim (notself γ (trans hγy (old_below i y hi)))
  refine ⟨⟨c, hclosed, ⟨γ, ?_⟩, A, hA⟩, rfl, rfl, ?_⟩
  · intro x hx
    rcases hx with h | ⟨i, hi⟩
    · exact Or.inl h
    · exact Or.inr (old_below i x hi)
  · intro i
    refine ⟨fun x hx => Or.inr ⟨i, hx⟩, ?_, ?_, common i⟩
    · intro x y hx hnew hy
      rcases hx with rfl | ⟨j, hj⟩
      · exact old_below i y hy
      · rcases indexTotal i j with hij | hij | hij
        · exact (later i j hij).2.1 x y hj hnew hy
        · exact False.elim (hnew (hij.symm ▸ hj))
        · exact False.elim (hnew ((later j i hij).1 x hj))
    · intro x hx hnew
      rcases hx with rfl | ⟨j, hj⟩
      · exact endAllowed i
      · rcases indexTotal i j with hij | hij | hij
        · exact (later i j hij).2.2.1 x hj hnew
        · exact False.elim (hnew (hij.symm ▸ hj))
        · exact False.elim (hnew ((later j i hij).1 x hj))

end Fusion

section Trace
variable {O : Type u} [LT O]

def Club (C : O → Prop) : Prop := Closed C ∧ ∀ x, ∃ y, C y ∧ x < y

/-- In the final generic union a commitment is violated only below the
maximum of the condition at which the commitment was adopted. -/
theorem union_almost_contained
    (irrefl : ∀ x : O, ¬ x < x)
    (trans : ∀ {x y z : O}, x < y → y < z → x < z)
    {U : (O → Prop) → Prop} {free : O → Prop}
    (G : Condition O U → Prop) (C : O → Prop)
    (members : ∀ x, C x → ∃ p : Condition O U, G p ∧ p.stem x)
    (directed : ∀ p q, G p → G q → ∃ r, G r ∧ Extends free r p ∧ Extends free r q)
    (A : O → Prop) (q : Condition O U) (hq : G q)
    (adopted : ∀ x, q.commitment x → A x) :
    ∃ b, ∀ x, C x → b < x → ¬ free x → A x := by
  obtain ⟨b, hb⟩ := q.bounded
  refine ⟨b, ?_⟩
  intro x hx hbx hn
  obtain ⟨p, hGp, hp⟩ := members x hx
  obtain ⟨r, _, hrp, hrq⟩ := directed p q hGp hq
  have newPoint : ¬ q.stem x := by
    intro h
    rcases hb x h with rfl | hxb
    · exact irrefl x hbx
    · exact irrefl b (trans hbx hxb)
  rcases hrq.2.2.1 x (hrp.1 x hp) newPoint with h | h
  · exact adopted x h
  · exact False.elim (hn h)

/-- A directed generic family whose stems reach arbitrarily high ordinals
has a closed unbounded union. Directedness, not linearity, suffices. -/
theorem union_club
    (irrefl : ∀ x : O, ¬ x < x)
    (trans : ∀ {x y z : O}, x < y → y < z → x < z)
    {U : (O → Prop) → Prop} {free : O → Prop}
    (G : Condition O U → Prop)
    (directed : ∀ p q, G p → G q → ∃ r, G r ∧ Extends free r p ∧ Extends free r q)
    (unbounded : ∀ x, ∃ p y, G p ∧ p.stem y ∧ x < y) :
    Club (fun x => ∃ p : Condition O U, G p ∧ p.stem x) := by
  constructor
  · intro x hn cofinal
    obtain ⟨p, z, hp, hz, hxz⟩ := unbounded x
    refine ⟨p, hp, p.closed x hn ?_⟩
    intro w hw
    obtain ⟨y, ⟨q, hq, hqy⟩, hwy, hyx⟩ := cofinal w hw
    obtain ⟨r, _, hrp, hrq⟩ := directed p q hp hq
    refine ⟨y, ?_, hwy, hyx⟩
    by_cases hy : p.stem y
    · exact hy
    · exact False.elim (irrefl y (trans hyx (trans hxz (hrp.2.1 y z (hrq.1 y hqy) hy hz))))
  · intro x
    obtain ⟨p, y, hp, hy, hxy⟩ := unbounded x
    exact ⟨y, ⟨p, hp, hy⟩, hxy⟩

/-- Removing a bounded initial segment preserves being a club. -/
theorem club_tail
    (trans : ∀ {x y z : O}, x < y → y < z → x < z)
    (tri : ∀ x y : O, x < y ∨ x = y ∨ y < x)
    (C : O → Prop) (hC : Club C) (b : O) :
    Club (fun x => C x ∧ b < x) := by
  constructor
  · intro x hnon hcof
    obtain ⟨w, hw⟩ := hnon
    obtain ⟨y, hy, _, hyx⟩ := hcof w hw
    exact ⟨hC.1 x ⟨w, hw⟩ (fun w hw => by
      obtain ⟨z, hz, hwz, hzx⟩ := hcof w hw
      exact ⟨z, hz.1, hwz, hzx⟩), trans hy.2 hyx⟩
  · intro x
    rcases tri x b with h | rfl | h
    · obtain ⟨y, hy, hby⟩ := hC.2 b
      exact ⟨y, ⟨hy, hby⟩, trans h hby⟩
    · obtain ⟨y, hy, hby⟩ := hC.2 x
      exact ⟨y, ⟨hy, hby⟩, hby⟩
    · obtain ⟨y, hy, hxy⟩ := hC.2 x
      exact ⟨y, ⟨hy, trans h hxy⟩, hxy⟩

/-- If an old measure decides each set in the target algebra, the generic
club decides each set on the tested cofinality. The tested set is disjoint
from the automatically permitted cofinality, not necessarily its complement. -/
theorem club_trace_decides
    (trans : ∀ {x y z : O}, x < y → y < z → x < z)
    (tri : ∀ x y : O, x < y ∨ x = y ∨ y < x)
    (U : (O → Prop) → Prop) (C tested free : O → Prop) (hC : Club C)
    (separate : ∀ x, tested x → ¬ free x)
    (almost : ∀ A, U A → ∃ b, ∀ x, C x → b < x → ¬ free x → A x)
    (X : O → Prop) (oldDecision : U X ∨ U (fun x => ¬ X x)) :
    (∃ D, Club D ∧ ∀ x, D x → tested x → X x) ∨
    (∃ D, Club D ∧ ∀ x, D x → tested x → ¬ X x) := by
  have witness : ∀ A, U A → ∃ D, Club D ∧ ∀ x, D x → tested x → A x := by
    intro A hA
    obtain ⟨b, hb⟩ := almost A hA
    exact ⟨fun x => C x ∧ b < x, club_tail trans tri C hC b,
      fun x hx ht => hb x hx.1 hx.2 (separate x ht)⟩
  exact oldDecision.elim (fun h => Or.inl (witness X h))
    (fun h => Or.inr (witness (fun x => ¬ X x) h))

end Trace
end OmegaTwoClub

#print axioms OmegaTwoClub.endpoint_allowed
#print axioms OmegaTwoClub.fusion
#print axioms OmegaTwoClub.union_almost_contained
#print axioms OmegaTwoClub.union_club
#print axioms OmegaTwoClub.club_tail
#print axioms OmegaTwoClub.club_trace_decides
