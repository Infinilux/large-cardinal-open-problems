import CographDecomposition
import Mathlib.Logic.Equiv.Set
import Mathlib.Logic.Equiv.Sum

open Set Function SimpleGraph
open scoped Classical
namespace CographJump
noncomputable section

/-- The two usual graph operations on a disjoint sum. -/
def sumGraph {A B : Type} (b : Bool) (G : SimpleGraph A) (H : SimpleGraph B) : SimpleGraph (A⊕B) where
  Adj x y := match x,y with
    | .inl a,.inl a' => G.Adj a a'
    | .inr c,.inr c' => H.Adj c c'
    | .inl _,.inr _ | .inr _,.inl _ => b=true
  symm := ⟨by intro x y h; cases x <;> cases y <;> first | exact h | exact h.symm⟩
  loopless := ⟨by intro x h; cases x <;> exact (SimpleGraph.irrefl _ h)⟩

@[simp] theorem sumGraph_inl {A B : Type} (b : Bool) (G : SimpleGraph A) (H : SimpleGraph B) (x y : A) :
    (sumGraph b G H).Adj (.inl x) (.inl y) ↔ G.Adj x y := Iff.rfl
@[simp] theorem sumGraph_inr {A B : Type} (b : Bool) (G : SimpleGraph A) (H : SimpleGraph B) (x y : B) :
    (sumGraph b G H).Adj (.inr x) (.inr y) ↔ H.Adj x y := Iff.rfl
@[simp] theorem sumGraph_lr {A B : Type} (b : Bool) (G : SimpleGraph A) (H : SimpleGraph B) (x : A) (y : B) :
    (sumGraph b G H).Adj (.inl x) (.inr y) ↔ b=true := Iff.rfl
@[simp] theorem sumGraph_rl {A B : Type} (b : Bool) (G : SimpleGraph A) (H : SimpleGraph B) (x : B) (y : A) :
    (sumGraph b G H).Adj (.inr x) (.inl y) ↔ b=true := Iff.rfl

theorem P4Free.sumGraph {A B : Type} (b : Bool) {G : SimpleGraph A} {H : SimpleGraph B}
    (hg : P4Free G) (hh : P4Free H) : P4Free (sumGraph b G H) := by
  cases b <;> intro a b c d hab hac had hbc hbd hcd ab bc cd ac ad bd
  all_goals
    cases a <;> cases b <;> cases c <;> cases d <;> simp_all
    all_goals
      first
      | exact hg _ _ _ _ hab hac had hbc hbd hcd ab bc cd ac ad bd
      | exact hh _ _ _ _ hab hac had hbc hbd hcd ab bc cd ac ad bd

namespace CT
variable {C : Type}

/-- The actual leaves and original graph relation of a cotree. -/
def V : CT C → Type
  | .leaf _ => Unit
  | .node _ l r => l.V ⊕ r.V

def graph : (t : CT C) → SimpleGraph t.V
  | .leaf _ => ⊥
  | .node b l r => sumGraph b l.graph r.graph

def color : (t : CT C) → t.V → C
  | .leaf c => fun _ => c
  | .node _ l r => Sum.elim l.color r.color

instance finite (t : CT C) : Finite t.V := by
  induction t with
  | leaf c => exact inferInstanceAs (Finite Unit)
  | node _ l r il ir =>
    let _ : Fintype l.V := Fintype.ofFinite _
    let _ : Fintype r.V := Fintype.ofFinite _
    exact inferInstanceAs (Finite (l.V⊕r.V))

instance nonempty (t : CT C) : Nonempty t.V := by
  induction t with
  | leaf _ => exact ⟨()⟩
  | node _ _ _ hl _ => exact ⟨Sum.inl hl.some⟩

theorem p4free (t : CT C) : P4Free t.graph := by
  induction t with
  | leaf _ => intro a b c d hab hac had hbc hbd hcd ab bc cd ac ad bd; exact ab
  | node b l r hl hr => exact P4Free.sumGraph b hl hr

/-- A true colored induced embedding. -/
structure ColorEmb {A B : Type} (G : SimpleGraph A) (H : SimpleGraph B) (c : A→C) (d : B→C) where
  f : A ↪ B
  adj : ∀ x y, H.Adj (f x) (f y) ↔ G.Adj x y
  col : ∀ x, d (f x)=c x

theorem emb_color {s t : CT C} (h : Emb s t) : Nonempty (ColorEmb s.graph t.graph s.color t.color) := by
  induction h with
  | leaf c =>
    exact ⟨⟨Function.Embedding.refl _,fun _ _ => Iff.rfl,fun _ => rfl⟩⟩
  | left h ih =>
    obtain ⟨e⟩ := ih
    exact ⟨⟨e.f.trans Function.Embedding.inl,e.adj,e.col⟩⟩
  | right h ih =>
    obtain ⟨e⟩ := ih
    exact ⟨⟨e.f.trans Function.Embedding.inr,e.adj,e.col⟩⟩
  | node hl hr il ir =>
    obtain ⟨e⟩ := il
    obtain ⟨f⟩ := ir
    refine ⟨⟨e.f.sumMap f.f,?_,?_⟩⟩
    · intro x y; cases x <;> cases y <;> first | exact e.adj _ _ | exact f.adj _ _ | rfl
    · intro x; cases x <;> first | exact e.col _ | exact f.col _

/-- All genuinely P4-free nonempty finite colored graphs are obtained
from labeled cotrees. Both the edge and color equivalences are exact. -/
theorem repr_aux (n : ℕ) : ∀ (A : Type) [Finite A] [Nonempty A], Nat.card A≤n →
    (G : SimpleGraph A) → P4Free G → (col : A→C) →
    ∃ t : CT C, ∃ e : t.V ≃ A,
      (∀ x y, G.Adj (e x) (e y) ↔ t.graph.Adj x y) ∧ ∀ x, col (e x)=t.color x := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro A _ _ hc G hp col
    by_cases hn : Subsingleton A
    · let a : A := Classical.choice inferInstance
      let e : (CT.leaf (col a)).V ≃ A := {
        toFun := fun _ => a
        invFun := fun _ => ()
        left_inv := fun x => by cases x; rfl
        right_inv := fun _ => Subsingleton.elim _ _ }
      exact ⟨.leaf (col a),e,fun _ _ => iff_false_intro (G.loopless.irrefl a),fun _ => rfl⟩
    · have : Nontrivial A := not_subsingleton_iff_nontrivial.mp hn
      have hs : ∃ b : Bool, ∃ S : Set A, S.Nonempty ∧ Sᶜ.Nonempty ∧
          ∀ x∈S, ∀ y∈Sᶜ, (G.Adj x y ↔ b=true) := by
        rcases disconnected_or_compl G hp with h|h
        · obtain ⟨S,hS,hSc,hcross⟩ := disconnected_partition G h
          exact ⟨false,S,hS,hSc,fun x hx y hy => by simp [hcross x hx y hy]⟩
        · obtain ⟨S,hS,hSc,hcross⟩ := disconnected_partition Gᶜ h
          refine ⟨true,S,hS,hSc,fun x hx y hy => ?_⟩
          have hne : x≠y := fun he => hy (he ▸ hx)
          simp only [SimpleGraph.compl_adj] at hcross
          have hh := hcross x hx y hy
          simp [hne] at hh
          simpa using hh
      obtain ⟨b,S,hS,hSc,hcross⟩ := hs
      let _ : Nonempty S := hS.to_subtype
      let _ : Nonempty (↥(Sᶜ : Set A)) := hSc.to_subtype
      have hl : Nat.card S < Nat.card A := Finite.card_subtype_lt (p:=fun x=>x∈S) hSc.some_mem
      have hr : Nat.card (↥(Sᶜ : Set A)) < Nat.card A := Finite.card_subtype_lt (p:=fun x=>x∈Sᶜ) (x:=hS.some) (by simpa using hS.some_mem)
      obtain ⟨l,el,hel,hcl⟩ := ih _ (lt_of_lt_of_le hl hc) S le_rfl (G.induce S) (hp.induce S) (col ∘ Subtype.val)
      obtain ⟨r,er,her,hcr⟩ := ih _ (lt_of_lt_of_le hr hc) (↥(Sᶜ : Set A)) le_rfl (G.induce Sᶜ) (hp.induce Sᶜ) (col ∘ Subtype.val)
      let e : (CT.node b l r).V ≃ A := (el.sumCongr er).trans (Equiv.Set.sumCompl S)
      refine ⟨.node b l r,e,?_,?_⟩
      · intro x y
        cases x <;> cases y
        · exact hel _ _
        · exact hcross _ (el _).property _ (er _).property
        · exact (G.adj_comm _ _).trans (hcross _ (el _).property _ (er _).property)
        · exact her _ _
      · intro x; cases x
        · exact hcl _
        · exact hcr _

theorem representation (A : Type) [Finite A] [Nonempty A] (G : SimpleGraph A)
    (hp : P4Free G) (col : A→C) :
    ∃ t : CT C, ∃ e : t.V ≃ A,
      (∀ x y, G.Adj (e x) (e y) ↔ t.graph.Adj x y) ∧ ∀ x, col (e x)=t.color x :=
  repr_aux (Nat.card A) A le_rfl G hp col

#print axioms representation
#print axioms emb_color
end CT
end
end CographJump
