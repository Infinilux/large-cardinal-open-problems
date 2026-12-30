/-
Formalization of §2 of `adjacent-math/cfon-planar/paper/TwoColorComplexity.md`
("Reduction to full CFON") in Infinilux/xiaoti-kuangzuo.

Scope: only the reduction equivalence. Given variables `V`, constraints `C`,
and for each constraint `c` a set `S c` of exactly five variables, form the
incidence graph with three kinds of vertices — variable vertices, constraint
vertices, and a private leaf attached to every variable vertex — with edges
variable–constraint (when the variable lies in the constraint) and
variable–its private leaf. The main theorem states:

  the graph has a full CFON 2-coloring
  ⟺ there is an assignment `a : V → Bool` such that every constraint
    contains exactly one `true` or exactly one `false`.

A full CFON 2-coloring (原文 definition) colors every vertex so that every
nonisolated vertex has a color occurring exactly once among its neighbors;
"occurring exactly once" is encoded as `∃ b, ∃! y, Adj x y ∧ col y = b`.

Not formalized: planarity, bipartiteness/maximum-degree bookkeeping, the
occurrence-splitting device, NP-completeness (§1, §3), and the planar CSP
dichotomy. The graph is encoded directly by its adjacency relation on the
three-sorted vertex type rather than via `SimpleGraph`, since only the
neighborhood structure is used.
-/
import Mathlib.Data.Finset.Card

namespace CfonPlanar

/-- The three kinds of vertices of the incidence graph of §2: variable
vertices, constraint vertices, and a private leaf for every variable. -/
inductive Vertex (V C : Type*)
  | var : V → Vertex V C
  | con : C → Vertex V C
  | leaf : V → Vertex V C
deriving DecidableEq

variable {V C : Type*} (S : C → Finset V)

/-- Adjacency in the variable–constraint incidence graph with private leaves:
a variable is adjacent to the constraints containing it and to its own
private leaf; there are no other edges. -/
def Adj : Vertex V C → Vertex V C → Prop
  | .var v, .con c => v ∈ S c
  | .con c, .var v => v ∈ S c
  | .var v, .leaf w => v = w
  | .leaf w, .var v => w = v
  | _, _ => False

/-- A full CFON 2-coloring: every nonisolated vertex has a color occurring
exactly once among its neighbors. -/
def IsCFON (col : Vertex V C → Bool) : Prop :=
  ∀ x, (∃ y, Adj S x y) → ∃ b, ∃! y, Adj S x y ∧ col y = b

/-- The constraint condition: every constraint contains exactly one `true`
or exactly one `false` under the assignment `a` (the relation `R₅` of §1,
stated for `|S c| = 5`). -/
def Satisfies (a : V → Bool) : Prop :=
  ∀ c, (∃! v, v ∈ S c ∧ a v = true) ∨ (∃! v, v ∈ S c ∧ a v = false)

/-- §2, forward direction: in a full CFON 2-coloring, the colors on the
variable vertices meet each constraint — a constraint vertex sees exactly
one occurrence of one color among its five variable neighbors. -/
theorem exists_satisfies_of_isCFON (hS : ∀ c, (S c).card = 5)
    (col : Vertex V C → Bool) (hcol : IsCFON S col) :
    Satisfies S (fun v => col (.var v)) := by
  intro c
  have hne : (S c).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    have hcard := hS c
    rw [h] at hcard
    simp at hcard
  obtain ⟨v₀, hv₀⟩ := hne
  obtain ⟨b, y, ⟨hadj, hcoly⟩, huniq⟩ :=
    hcol (.con c) ⟨.var v₀, hv₀⟩
  -- The unique neighbor `y` of the constraint vertex must be a variable.
  have hy : ∃ v, y = .var v ∧ v ∈ S c := by
    cases y with
    | var v => exact ⟨v, rfl, hadj⟩
    | con c' => exact absurd hadj (by simp [Adj])
    | leaf w => exact absurd hadj (by simp [Adj])
  obtain ⟨v, rfl, hv⟩ := hy
  have huniq' : ∃! v', v' ∈ S c ∧ col (.var v') = b := by
    refine ⟨v, ⟨hv, hcoly⟩, ?_⟩
    intro v' ⟨hv', hcolv'⟩
    have := huniq (.var v') ⟨hv', hcolv'⟩
    exact Vertex.var.inj this
  cases b with
  | true => exact Or.inl huniq'
  | false => exact Or.inr huniq'

/-- §2, backward direction: given a satisfying assignment, color variable
vertices by the assignment, all constraint vertices `false` (0), and all
private leaves `true` (1). Constraint vertices see a unique neighbor color
by the constraint condition; every variable vertex has exactly one neighbor
of color `true`, its private leaf; every leaf has a single neighbor. -/
theorem isCFON_of_satisfies (a : V → Bool) (ha : Satisfies S a) :
    IsCFON S (fun x => match x with
      | .var v => a v
      | .con _ => false
      | .leaf _ => true) := by
  intro x _
  cases x with
  | var v =>
    -- Color `true` occurs exactly once among the neighbors: at the leaf.
    refine ⟨true, .leaf v, ⟨rfl, rfl⟩, ?_⟩
    rintro y ⟨hadj, hcoly⟩
    cases y with
    | var w => exact absurd hadj (by simp [Adj])
    | con c => simp at hcoly
    | leaf w =>
      have : v = w := hadj
      subst this; rfl
  | con c =>
    obtain h | h := ha c
    · obtain ⟨v, ⟨hv, hav⟩, huniq⟩ := h
      refine ⟨true, .var v, ⟨hv, hav⟩, ?_⟩
      rintro y ⟨hadj, hcoly⟩
      cases y with
      | var w =>
        have hw : w ∈ S c := hadj
        have : w = v := huniq w ⟨hw, hcoly⟩
        subst this; rfl
      | con c' => exact absurd hadj (by simp [Adj])
      | leaf w => exact absurd hadj (by simp [Adj])
    · obtain ⟨v, ⟨hv, hav⟩, huniq⟩ := h
      refine ⟨false, .var v, ⟨hv, hav⟩, ?_⟩
      rintro y ⟨hadj, hcoly⟩
      cases y with
      | var w =>
        have hw : w ∈ S c := hadj
        have : w = v := huniq w ⟨hw, hcoly⟩
        subst this; rfl
      | con c' => exact absurd hadj (by simp [Adj])
      | leaf w => exact absurd hadj (by simp [Adj])
  | leaf v =>
    -- The leaf has a single neighbor, the variable vertex.
    refine ⟨a v, .var v, ⟨rfl, rfl⟩, ?_⟩
    rintro y ⟨hadj, -⟩
    cases y with
    | var w =>
      have : v = w := hadj
      subst this; rfl
    | con c => exact absurd hadj (by simp [Adj])
    | leaf w => exact absurd hadj (by simp [Adj])

/-- **Main theorem (§2).** For constraints of size five, the
variable–constraint incidence graph with a private leaf on every variable
has a full CFON 2-coloring if and only if there is an assignment under which
every constraint contains exactly one `true` or exactly one `false`. -/
theorem exists_isCFON_iff_exists_satisfies (hS : ∀ c, (S c).card = 5) :
    (∃ col, IsCFON S col) ↔ ∃ a, Satisfies S a := by
  constructor
  · rintro ⟨col, hcol⟩
    exact ⟨fun v => col (.var v), exists_satisfies_of_isCFON S hS col hcol⟩
  · rintro ⟨a, ha⟩
    exact ⟨_, isCFON_of_satisfies S a ha⟩

end CfonPlanar
