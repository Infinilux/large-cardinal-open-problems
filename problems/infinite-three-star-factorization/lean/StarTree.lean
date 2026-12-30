import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Basic.Countable.Basic
import Mathlib.Logic.Equiv.List

open SimpleGraph Set
open scoped Classical
namespace ThreeStarFactorization
noncomputable section

abbrev Token := ℕ × ℕ × Bool
abbrev Point := List Token
abbrev Row := Point × ℕ × ℕ
abbrev Vertex := Point ⊕ Row

def child (r : Row) (b : Bool) : Point := (r.2.1,r.2.2,b) :: r.1

def centres (r : Row) : Finset Point := {r.1, child r false, child r true}

theorem mem_centres {r : Row} {x : Point} : x ∈ centres r ↔ x=r.1 ∨ x=child r false ∨ x=child r true := by
  simp [centres]

theorem child_ne_base (r : Row) (b : Bool) : child r b ≠ r.1 := by
  intro h; have := congrArg List.length h; simp [child] at this

theorem children_ne (r : Row) : child r false ≠ child r true := by simp [child]

theorem three_centres (r : Row) : (centres r).card = 3 := by
  have h₁ := child_ne_base r false
  have h₂ := child_ne_base r true
  have h₃ := children_ne r
  simp [centres,h₁.symm,h₂.symm,h₃]

/-- The bipartite row/point incidence graph. -/
def T : SimpleGraph Vertex where
  Adj := fun u v => match u,v with
    | .inl x,.inr r => x ∈ centres r
    | .inr r,.inl x => x ∈ centres r
    | _,_ => False
  symm := ⟨by intro u v h; cases u <;> cases v <;> exact h⟩
  loopless := ⟨by intro u; cases u <;> intro h <;> exact h⟩

@[simp] theorem point_row_adj (x : Point) (r : Row) : T.Adj (.inl x) (.inr r) ↔ x ∈ centres r := Iff.rfl
@[simp] theorem row_point_adj (r : Row) (x : Point) : T.Adj (.inr r) (.inl x) ↔ x ∈ centres r := Iff.rfl
@[simp] theorem point_point_not_adj (x y : Point) : ¬T.Adj (.inl x) (.inl y) := id
@[simp] theorem row_row_not_adj (r s : Row) : ¬T.Adj (.inr r) (.inr s) := id

def depth : Vertex → ℕ
  | .inl x => 2*x.length
  | .inr r => 2*r.1.length+1

theorem adj_depth {u v : Vertex} (h : T.Adj u v) : depth u + 1 = depth v ∨ depth v + 1 = depth u := by
  cases u with
  | inl x =>
      cases v with
      | inl y => exact (point_point_not_adj x y h).elim
      | inr r =>
          rcases mem_centres.mp h with rfl | rfl | rfl <;> simp [depth,child] <;> omega
  | inr r =>
      cases v with
      | inl x => rcases mem_centres.mp h with rfl | rfl | rfl <;> simp [depth,child] <;> omega
      | inr s => exact (row_row_not_adj r s h).elim

/-- Every vertex has at most one incident vertex closer to the root. -/
theorem lower_neighbour_unique {u v w : Vertex} (hv : T.Adj u v) (hw : T.Adj u w)
    (hdv : depth v < depth u) (hdw : depth w < depth u) : v=w := by
  cases u with
  | inl x =>
      cases v with
      | inl y => exact (point_point_not_adj x y hv).elim
      | inr r =>
          cases w with
          | inl y => exact (point_point_not_adj x y hw).elim
          | inr s =>
              have h1 : x=child r false ∨ x=child r true := by
                rcases mem_centres.mp hv with h | h | h
                · subst x; simp [depth] at hdv
                · exact Or.inl h
                · exact Or.inr h
              have h2 : x=child s false ∨ x=child s true := by
                rcases mem_centres.mp hw with h | h | h
                · subst x; simp [depth] at hdw
                · exact Or.inl h
                · exact Or.inr h
              rcases h1 with h1|h1 <;> rcases h2 with h2|h2 <;>
                have h := h1.symm.trans h2 <;>
                simp [child] at h <;> exact congrArg Sum.inr (Prod.ext h.2 (Prod.ext h.1.1 h.1.2))
  | inr r =>
      cases v with
      | inr s => exact (row_row_not_adj r s hv).elim
      | inl x =>
          cases w with
          | inr s => exact (row_row_not_adj r s hw).elim
          | inl y =>
              have hx : x=r.1 := by
                rcases mem_centres.mp hv with h|h|h
                · exact h
                · subst x; simp [depth,child] at hdv
                · subst x; simp [depth,child] at hdv
              have hy : y=r.1 := by
                rcases mem_centres.mp hw with h|h|h
                · exact h
                · subst y; simp [depth,child] at hdw
                · subst y; simp [depth,child] at hdw
              rw [hx,hy]

theorem reaches_root_point (x : Point) : T.Reachable (.inl x) (.inl []) := by
  induction x with
  | nil => exact SimpleGraph.Reachable.refl _
  | cons t x ih =>
      rcases t with ⟨n,m,b⟩
      let r : Row := (x,n,m)
      have h1 : T.Adj (.inl ((n,m,b)::x)) (.inr r) := by
        apply (point_row_adj _ _).mpr
        cases b <;> simp [mem_centres,child,r]
      have h2 : T.Adj (.inr r) (.inl x) := by simp [mem_centres,r]
      exact h1.reachable.trans (h2.reachable.trans ih)

theorem reaches_root (v : Vertex) : T.Reachable v (.inl []) := by
  cases v with
  | inl x => exact reaches_root_point x
  | inr r =>
      have h : T.Adj (.inr r) (.inl r.1) := by simp [mem_centres]
      exact h.reachable.trans (reaches_root_point _)

theorem tree_connected : T.Connected := by
  rw [SimpleGraph.connected_iff]
  exact ⟨fun u v => (reaches_root u).trans (reaches_root v).symm,⟨.inl []⟩⟩

theorem tree_acyclic : T.IsAcyclic := by
  intro u c hc
  let F := c.support.toFinset
  have hF : F.Nonempty := ⟨u,by simp [F]⟩
  obtain ⟨v,hv,hmax⟩ := Finset.exists_max_image F depth hF
  have hv' : v ∈ c.support := by simpa [F] using hv
  let q := c.rotate v hv'
  have hq : q.IsCycle := hc.rotate hv'
  have hs := q.adj_snd hq.not_nil
  have hp := q.adj_penultimate hq.not_nil
  have hmem (w : Vertex) (hw : w ∈ q.support) : w ∈ F := by
    simpa [F,q] using hw
  have hds : depth q.snd < depth v := by
    have hl := hmax q.snd (hmem _ (q.getVert_mem_support 1))
    rcases adj_depth hs with hh|hh <;> omega
  have hdp : depth q.penultimate < depth v := by
    have hl := hmax q.penultimate (hmem _ (q.getVert_mem_support (q.length-1)))
    rcases adj_depth hp.symm with hh|hh <;> omega
  exact hq.snd_ne_penultimate (lower_neighbour_unique hs hp.symm hds hdp)

theorem incidence_tree : T.IsTree := ⟨tree_connected,tree_acyclic⟩

/-- Infinitely many child rows at a prescribed colour and point. -/
def rowAt (x : Point) (n m : ℕ) : Row := (x,n,m)

theorem rowAt_injective (x : Point) (n : ℕ) : Function.Injective (rowAt x n) := by
  intro m j h; exact congrArg (fun r : Row => r.2.2) h

theorem rowAt_incident (x : Point) (n m : ℕ) : x ∈ centres (rowAt x n m) := by simp [rowAt,centres]

#print axioms incidence_tree
end
end ThreeStarFactorization
