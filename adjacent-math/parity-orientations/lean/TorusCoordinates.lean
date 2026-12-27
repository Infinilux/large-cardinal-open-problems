import TorusInsertion

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace ParityOrientation
namespace TorusCoordinates
open Insertion

abbrev Vertex := Nat × Fin 3

def columnAdjacent (q i j : Nat) : Prop :=
  i+1=j ∨ j+1=i ∨ (i=0 ∧ j+1=q) ∨ (j=0 ∧ i+1=q)

instance (q i j : Nat) : Decidable (columnAdjacent q i j) := by
  unfold columnAdjacent
  infer_instance

/-- Adjacency in C₃ □ C_q on vertices whose column is below q. -/
def Adj (q : Nat) (v w : Vertex) : Bool :=
  decide ((v.1 = w.1 ∧ v.2 ≠ w.2) ∨ (v.2 = w.2 ∧ columnAdjacent q v.1 w.1))

def side (a : Nat) (v : Vertex) : Option Slot :=
  if v.1 = a then some (false,v.2) else if v.1 = a+1 then some (true,v.2) else none

def relocate (a : Nat) : Sum Vertex Slot → Vertex
  | .inl (i,r) => (if i ≤ a then i else i+2,r)
  | .inr (b,r) => (a + if b then 2 else 1,r)

def Bounded (q : Nat) : Sum Vertex Slot → Prop
  | .inl v => v.1 < q
  | .inr _ => True

theorem adjSymm (q : Nat) (v w : Vertex) : Adj q v w = Adj q w v := by
  simp [Adj, columnAdjacent, eq_comm, and_comm, or_comm, or_left_comm]

theorem cut_is_edge (q a : Nat) :
    ∀ v w, removed (side a) v w = true → Adj q v w = true := by
  rintro ⟨i,r⟩ ⟨j,s⟩ h
  by_cases hi : i = a <;> by_cases hi' : i = a+1 <;>
    by_cases hj : j = a <;> by_cases hj' : j = a+1 <;>
    simp [side, removed, Insertion.flip, Adj, columnAdjacent, hi, hi', hj, hj'] at h ⊢ <;>
    omega

/-- The tagged insertion is the literal two-column expansion of the torus,
not merely an abstract graph with parity-compatible counts. -/
theorem adjacency_relocate (q a : Nat) (hq : 3 ≤ q) (ha : a+1 < q)
    (v w : Sum Vertex Slot) (hv : Bounded q v) (hw : Bounded q w) :
    Adj (q+2) (relocate a v) (relocate a w) = stretched (Adj q) (side a) v w := by
  cases v with
  | inl v =>
    cases w with
    | inl w =>
      obtain ⟨i,r⟩ := v
      obtain ⟨j,s⟩ := w
      change i < q at hv
      change j < q at hw
      by_cases h₁ : i ≤ a <;> by_cases h₂ : j ≤ a <;>
        by_cases hi : i = a <;> by_cases hi' : i = a+1 <;>
        by_cases hj : j = a <;> by_cases hj' : j = a+1 <;> by_cases hrs : r = s <;>
        rw [Bool.eq_iff_iff] <;>
        simp [relocate, stretched, removed, Insertion.flip, side, Adj, columnAdjacent, Nat.not_succ_le_self, h₁, h₂,
          hi, hi', hj, hj', hrs] <;> omega
    | inr w =>
      obtain ⟨i,r⟩ := v
      obtain ⟨b,s⟩ := w
      change i < q at hv
      cases b <;> by_cases hi : i ≤ a <;> by_cases hi₁ : i = a <;>
        by_cases hi₂ : i = a+1 <;> by_cases hrs : r = s <;> rw [Bool.eq_iff_iff] <;>
        simp [relocate, stretched, side, Adj, columnAdjacent, Nat.not_succ_le_self, hi, hi₁, hi₂, hrs] <;> omega
  | inr v =>
    cases w with
    | inl w =>
      obtain ⟨b,r⟩ := v
      obtain ⟨j,s⟩ := w
      change j < q at hw
      cases b <;> by_cases hj : j ≤ a <;> by_cases hj₁ : j = a <;>
        by_cases hj₂ : j = a+1 <;> by_cases hrs : r = s <;> rw [Bool.eq_iff_iff] <;>
        simp [relocate, stretched, side, Adj, columnAdjacent, Nat.not_succ_le_self, hj, hj₁, hj₂, hrs] <;> omega
    | inr w =>
      obtain ⟨b,r⟩ := v
      obtain ⟨c,s⟩ := w
      cases b <;> cases c <;> by_cases hrs : r = s <;> rw [Bool.eq_iff_iff] <;>
        simp [relocate, stretched, internal, Adj, columnAdjacent, hrs] <;> omega

#print axioms adjacency_relocate
end TorusCoordinates
end ParityOrientation
