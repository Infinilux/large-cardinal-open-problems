import TorusClassification

set_option autoImplicit false
namespace ParityOrientation.TorusCoordinates

/-- On the positional copy of the vertex set, every edge goes from
its earlier endpoint to its later endpoint. -/
def Arc (q : Nat) (order : List Vertex) (i j : Fin order.length) : Prop :=
  i < j ∧ Adj q (order.get i) (order.get j) = true

theorem orients_edge {q : Nat} (hq : 4 ≤ q) (order : List Vertex) (i j : Fin order.length) :
    Adj q (order.get i) (order.get j) = true ↔ Arc q order i j ∨ Arc q order j i := by
  constructor
  · intro h
    have hij : i ≠ j := by
      intro he
      subst j
      rw [torus_loopless hq] at h
      contradiction
    by_cases hil : i < j
    · exact Or.inl ⟨hil,h⟩
    · have hjl : j < i := by omega
      exact Or.inr ⟨hjl,(adjSymm q _ _).symm.trans h⟩
  · rintro (h | h)
    · exact h.2
    · exact (adjSymm q _ _).trans h.2

inductive Path (q : Nat) (order : List Vertex) : Fin order.length → Fin order.length → Prop
  | one {a b} : Arc q order a b → Path q order a b
  | more {a b c} : Arc q order a b → Path q order b c → Path q order a c

theorem path_strict {q : Nat} {order : List Vertex} {i j : Fin order.length}
    (h : Path q order i j) : i < j := by
  induction h with
  | one h => exact h.1
  | more h _ ih => exact Fin.lt_trans h.1 ih

theorem no_cycle (q : Nat) (l : List Vertex) (i : Fin l.length) :
    ¬ Path q l i i := fun h => Fin.lt_irrefl i (path_strict h)

def incomingCount (q : Nat) (l : List Vertex) (i : Fin l.length) : Nat :=
  (List.finRange l.length).countP fun j =>
    decide (j < i) && Adj q (l.get i) (l.get j)

theorem incoming_means_arc (q : Nat) (l : List Vertex) (i j : Fin l.length) :
    (decide (j < i) && Adj q (l.get i) (l.get j)) = true ↔ Arc q l j i := by
  rw [Bool.and_eq_true, decide_eq_true_eq,adjSymm q (l.get i) (l.get j)]
  rfl

def prefixCount (q : Nat) (order : List Vertex) (i : Fin order.length) : Nat :=
  (order.take i.val).countP (Adj q (order.get i))

theorem incoming_eq_prefix (q : Nat) (l : List Vertex) (i : Fin l.length) :
    incomingCount q l i = prefixCount q l i := by
  induction l with
  | nil => exact Fin.elim0 i
  | cons a tail ih =>
    obtain ⟨i,hi⟩ := i
    cases i with
    | zero =>
      unfold incomingCount prefixCount
      simp
    | succ i =>
      have ht : i < tail.length := Nat.lt_of_succ_lt_succ hi
      have he := ih ⟨i,ht⟩
      unfold incomingCount prefixCount at he ⊢
      simp only [List.length_cons, List.finRange_succ, List.countP_cons, List.countP_map,
        List.take_succ_cons, Function.comp_def]
      have hx : (List.finRange tail.length).countP (fun j =>
          decide (j.succ < (⟨i+1,hi⟩ : Fin (a::tail).length)) &&
            Adj q ((a::tail).get ⟨i+1,hi⟩) ((a::tail).get j.succ))
          = (tail.take i).countP (Adj q (tail.get ⟨i,ht⟩)) := he
      rw [hx]
      rfl

theorem legal_positions {q : Nat} {p : Vertex → Bool} {prev l : List Vertex} :
    Legal (Adj q) p prev l ↔
      ∀ i : Fin l.length, (((l.take i.val).reverse ++ prev).countP
        (Adj q (l.get i)) % 2 == 1) = p (l.get i) := by
  induction l generalizing prev with
  | nil =>
    simp only [Legal, true_iff]
    exact fun i => Fin.elim0 i
  | cons a l ih =>
    constructor
    · intro h i
      obtain ⟨i,hi⟩ := i
      cases i with
      | zero => exact h.1
      | succ i =>
        simpa [List.take_succ_cons,List.reverse_cons,List.append_assoc] using
          (ih.mp h.2) ⟨i,Nat.lt_of_succ_lt_succ hi⟩
    · intro h
      refine ⟨h ⟨0,Nat.zero_lt_succ _⟩,ih.mpr ?_⟩
      intro i
      simpa [List.take_succ_cons,List.reverse_cons,List.append_assoc] using h i.succ

theorem legal_iff_incoming {q : Nat} {p : Vertex → Bool} {l : List Vertex} :
    Legal (Adj q) p [] l ↔
      ∀ i : Fin l.length, (incomingCount q l i % 2 == 1) = p (l.get i) := by
  simp only [legal_positions,incoming_eq_prefix,prefixCount,List.append_nil,List.countP_reverse]

/-- Actual acyclic orientation on C₃ □ C_q for every q≥4, presented
by a topological order as a certificate. Incoming edges are counted
from the explicit directed relation and acyclicity is verified. -/
theorem torus_orientation_classification (q : Nat) (hq : 4 ≤ q) (p : Vertex → Bool) :
    (∃ l, FullOrder q l ∧
      (∀ i : Fin l.length, ¬ Path q l i i) ∧
      (∀ i : Fin l.length, (incomingCount q l i % 2 == 1) = p (l.get i))) ↔
      (vertices q).countP p % 2 = 0 ∧ EvenPair q p := by
  rw [← torus_classification q hq p]
  constructor
  · rintro ⟨l,hf,_,hi⟩
    exact ⟨l,hf,legal_iff_incoming.mpr hi⟩
  · rintro ⟨l,hf,hl⟩
    exact ⟨l,hf,no_cycle q l,legal_iff_incoming.mp hl⟩

#print axioms torus_orientation_classification
end ParityOrientation.TorusCoordinates
