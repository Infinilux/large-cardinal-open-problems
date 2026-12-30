import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Order
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic

/-! A finite-tag regular graph encoding the two action successors.
The core consists of main vertices (tag 0), four kinds of ports (1--4),
and six pendant leaves (5--10). A seven-vertex cap is K7 with four
edges removed. Its one deficient vertex is attached to a deficient
core vertex; every vertex of the resulting pure graph has degree 5.
The paper proves the stronger cubic result; degree 5 already answers
its original regular-graph sufficiency question. -/
namespace GarciaRegular

abbrev Core := Fin 11

def IsPort (s : Core) : Prop := 1 ≤ s.val ∧ s.val ≤ 4
def IsLeaf (s : Core) : Prop := 5 ≤ s.val
instance (s : Core) : Decidable (IsPort s) := inferInstanceAs (Decidable (1 ≤ s.val ∧ s.val ≤ 4))
instance (s : Core) : Decidable (IsLeaf s) := inferInstanceAs (Decidable (5 ≤ s.val))

def leafParent (s : Core) : Core := if s.val=5 then 2 else if s.val≤7 then 3 else 4
def opposite (s : Core) : Core := if s=1 then 2 else if s=2 then 1 else if s=3 then 4 else 3

def coreDeg (s : Core) : ℕ := if s=0 then 4 else if IsPort s then s.val+1 else 1

def coreAdj (s t : Core) : Prop := (s=0 ∧ IsPort t) ∨ (t=0 ∧ IsPort s) ∨
  (IsPort s ∧ IsPort t ∧ t=opposite s) ∨
  (IsPort s ∧ IsLeaf t ∧ s=leafParent t) ∨ (IsLeaf s ∧ IsPort t ∧ t=leafParent s)
instance (s t : Core) : Decidable (coreAdj s t) := by unfold coreAdj; infer_instance

theorem core_symm : ∀ s t : Core, coreAdj s t → coreAdj t s := by decide
lemma core_no_loop : ∀ s : Core, ¬coreAdj s s := by decide
lemma core_degree_check : ∀ s : Core, (Finset.univ.filter (coreAdj s)).card = coreDeg s := by decide
lemma core_nonleaf_degree_check : ∀ s : Core, (Finset.univ.filter (fun t => coreAdj s t ∧ ¬IsLeaf t)).card =
    (if s=0 then 4 else if IsPort s then 2 else 1) := by decide
lemma core_leaf_degree_check : ∀ s : Core, (Finset.univ.filter (fun t => coreAdj s t ∧ IsLeaf t)).card =
    (if IsPort s then s.val-1 else 0) := by decide
lemma core_leaf_iff_degree : ∀ s : Core, IsLeaf s ↔ coreDeg s=1 := by decide

/-- A core triangle has exactly one main tag and two opposite port
labels, hence an actual group shift would have to fix a point. -/
lemma core_triangle_tags : ∀ s t u : Core, coreAdj s t → coreAdj t u → coreAdj u s →
    ((s=0 ∧ IsPort t ∧ u=opposite t) ∨
     (t=0 ∧ IsPort u ∧ s=opposite u) ∨
     (u=0 ∧ IsPort s ∧ t=opposite s)) := by decide

def capAdj (i j : Fin 7) : Prop := i≠j ∧ ¬(
    (i=0 ∧ j=1) ∨ (i=1 ∧ j=0) ∨ (i=0 ∧ j=2) ∨ (i=2 ∧ j=0) ∨
    (i=3 ∧ j=4) ∨ (i=4 ∧ j=3) ∨ (i=5 ∧ j=6) ∨ (i=6 ∧ j=5))
instance (i j : Fin 7) : Decidable (capAdj i j) := by unfold capAdj; infer_instance
lemma cap_symm : ∀ i j : Fin 7, capAdj i j → capAdj j i := by decide
lemma cap_degree_check : ∀ i : Fin 7, (Finset.univ.filter (capAdj i)).card = (if i=0 then 4 else 5) := by decide
lemma cap_triangle : ∀ i : Fin 7, ∃ j k : Fin 7, capAdj i j ∧ capAdj j k ∧ capAdj k i := by decide

abbrev CapTag := {p : Core × Fin 5 × Fin 7 // p.2.1.val < 5-coreDeg p.1}
abbrev Tag := Core ⊕ CapTag

def coreTag (c : Core) : Tag := .inl c
def mainTag : Tag := coreTag 0
def portTag (i : Fin 4) : Tag := coreTag ⟨i.val+1,by omega⟩
def tagAdj : Tag → Tag → Prop
  | .inl s,.inl t => coreAdj s t
  | .inl s,.inr t => s=t.val.1 ∧ t.val.2.2=0
  | .inr s,.inl t => s.val.1=t ∧ s.val.2.2=0
  | .inr s,.inr t => s.val.1=t.val.1 ∧ s.val.2.1=t.val.2.1 ∧ capAdj s.val.2.2 t.val.2.2
instance (s t : Tag) : Decidable (tagAdj s t) := by cases s <;> cases t <;> simp only [tagAdj] <;> infer_instance
lemma tag_adj_symm {s t : Tag} (h : tagAdj s t) : tagAdj t s := by
  cases s <;> cases t <;> simp only [tagAdj] at h ⊢
  · exact core_symm _ _ h
  · exact ⟨h.1.symm,h.2⟩
  · exact ⟨h.1.symm,h.2⟩
  · exact ⟨h.1.symm,h.2.1.symm,cap_symm _ _ h.2.2⟩
lemma tag_adj_irrefl (s : Tag) : ¬tagAdj s s := by
  cases s with
  | inl s => exact core_no_loop s
  | inr s => exact fun h => h.2.2.1 rfl

variable {G : Type*} [Group G]
def portMove (a t : G) (s : Core) : G := if s=1 then a else if s=2 then a⁻¹ else if s=3 then t else t⁻¹
def step (a t : G) : Tag → Tag → G
  | .inl s,.inl u => if IsPort s ∧ IsPort u then portMove a t s else 1
  | _,_ => 1
lemma step_inv (a t : G) {s u : Tag} (h : tagAdj s u) : step a t u s=(step a t s u)⁻¹ := by
  cases s <;> cases u <;> simp [step]
  rename_i s u
  have hh : coreAdj s u := h
  by_cases hs : IsPort s <;> by_cases hu : IsPort u
  · have opp : u=opposite s := by
      rcases hh with ⟨e,_⟩|⟨e,_⟩|⟨_,_,e⟩|⟨_,hl,_⟩|⟨hl,_,_⟩
      · subst s; exact (by decide : ¬IsPort (0:Core)) hs |>.elim
      · subst u; exact (by decide : ¬IsPort (0:Core)) hu |>.elim
      · exact e
      · exact False.elim (by unfold IsPort at hu; unfold IsLeaf at hl; omega)
      · exact False.elim (by unfold IsPort at hs; unfold IsLeaf at hl; omega)
    subst u
    have all : ∀ s : Core, IsPort s → s=1 ∨ s=2 ∨ s=3 ∨ s=4 := by decide
    have cases := all s hs
    rcases cases with rfl|rfl|rfl|rfl <;> simp [opposite,portMove,IsPort]
  · simp [hs,hu]
  · simp [hs,hu]
  · simp [hs,hu]

variable {J : Type*}
abbrev Vertex (G : Type*) (J : Type*) := (G × J) × Tag

def action (a : G) (x : G × J) := (a*x.1,x.2)
def graph (a t : G) : SimpleGraph (Vertex G J) where
  Adj x y := tagAdj x.2 y.2 ∧ y.1=action (step a t x.2 y.2) x.1
  symm := ⟨by
    intro x y h
    refine ⟨tag_adj_symm h.1,?_⟩
    rw [step_inv a t h.1,h.2]
    simp [action]⟩
  loopless := ⟨fun x h => tag_adj_irrefl x.2 h.1⟩


/- Every tag has five distinct neighboring tags. This is a finite
check on the concrete tag construction, with no native-decide axiom. -/
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma tag_degree_check : ∀ s : Tag, (Finset.univ.filter (tagAdj s)).card = 5 := by decide

noncomputable def neighborTagEquiv (a t : G) (x : Vertex G J) :
    {y : Vertex G J // (graph a t).Adj x y} ≃ {u : Tag // tagAdj x.2 u} where
  toFun y := ⟨y.val.2,y.property.1⟩
  invFun u := ⟨(action (step a t x.2 u.val) x.1,u.val),u.property,rfl⟩
  left_inv y := by
    apply Subtype.ext
    exact Prod.ext y.property.2.symm rfl
  right_inv u := rfl

theorem graph_degree (a t : G) (x : Vertex G J) : Nat.card {y : Vertex G J // (graph a t).Adj x y}=5 := by
  rw [Nat.card_congr (neighborTagEquiv a t x),Nat.card_eq_fintype_card,Fintype.card_subtype]
  exact tag_degree_check x.2

#print axioms graph_degree
#print axioms core_triangle_tags
#print axioms cap_triangle
end GarciaRegular
