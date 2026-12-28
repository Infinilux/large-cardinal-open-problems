import RegularActionLogic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Finite.Basic

/-! In a model with infinitely many copies of the regular action, the
maximal-dimensional types of a quantifier-free definable set admit a
finite atomic description. This is the intrinsic leading-coefficient
version of the counting invariant in the paper. -/
namespace GarciaRegular
open ActTerm
open scoped Classical
universe u v
variable {G : Type u} [Group G] {P : Type v} [Fintype P]

abbrev Point (G : Type u) := G × ℕ

def paramLabels (ρ : P → Point G) : Finset ℕ := Finset.univ.image fun p => (ρ p).2
def varLabels (x : Fin n → Point G) : Finset ℕ := Finset.univ.image fun i => (x i).2
def freeLabels (ρ : P → Point G) (x : Fin n → Point G) : Finset ℕ := varLabels x \ paramLabels ρ
def dim (ρ : P → Point G) (x : Fin n → Point G) : ℕ := (freeLabels ρ x).card

def MaxDim (ρ : P → Point G) (q : ActionQF G P n) (x : Fin n → Point G) : Prop :=
  q.eval ρ x ∧ ∀ y, q.eval ρ y → dim ρ y ≤ dim ρ x

def positiveEdge (ρ : P → Point G) (x : Fin n → Point G) (q : ActionQF G P n) (u v : Fin n ⊕ P) : Prop :=
  (∃ a b : ActTerm G P n, (a,b) ∈ q.atoms ∧ a.name=u ∧ b.name=v ∧ a.eval ρ x=b.eval ρ x) ∨
  ∃ p p', u=Sum.inr p ∧ v=Sum.inr p' ∧ (ρ p).2=(ρ p').2

def Connected (ρ : P → Point G) (x : Fin n → Point G) (q : ActionQF G P n) :=
  Relation.EqvGen (positiveEdge ρ x q)

omit [Fintype P] in
lemma connected_refl (ρ : P → Point G) (x : Fin n → Point G) (q : ActionQF G P n) (u : Fin n ⊕ P) :
    Connected ρ x q u u := Relation.EqvGen.refl u
omit [Fintype P] in
lemma Connected.symm {ρ : P → Point G} {x : Fin n → Point G} {q : ActionQF G P n} {u v : Fin n ⊕ P}
    (h : Connected ρ x q u v) : Connected ρ x q v u := Relation.EqvGen.symm _ _ h
omit [Fintype P] in
lemma Connected.trans {ρ : P → Point G} {x : Fin n → Point G} {q : ActionQF G P n} {u v w : Fin n ⊕ P}
    (h : Connected ρ x q u v) (h' : Connected ρ x q v w) : Connected ρ x q u w :=
  Relation.EqvGen.trans _ _ _ h h'
omit [Fintype P] in
lemma connected_edge {ρ : P → Point G} {x : Fin n → Point G} {q : ActionQF G P n} {u v : Fin n ⊕ P}
    (h : positiveEdge ρ x q u v) : Connected ρ x q u v := Relation.EqvGen.rel _ _ h

omit [Fintype P] in
lemma Connected.sameLabel {ρ : P → Point G} {x : Fin n → Point G} {q : ActionQF G P n} {u v : Fin n ⊕ P}
    (h : Connected ρ x q u v) : (value ρ x u).2=(value ρ x v).2 := by
  induction h with
  | rel u v h =>
    rcases h with ⟨a,b,_,rfl,rfl,h⟩|⟨p,p',rfl,rfl,h⟩
    · have hh : (a.eval ρ x).2 = (b.eval ρ x).2 := congrArg (fun z : Point G => z.2) h
      exact hh
    · exact h
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

noncomputable def moveComponent (ρ : P → Point G) (x : Fin n → Point G) (q : ActionQF G P n)
    (i : Fin n) (fresh : ℕ) (j : Fin n) : Point G := by
  classical
  exact if Connected ρ x q (.inl i) (.inl j) then ((x j).1,fresh) else x j

omit [Fintype P] in
lemma moved_value (ρ : P → Point G) (x : Fin n → Point G) (q : ActionQF G P n) (i : Fin n) (fresh : ℕ)
    (hn : ∀ p, ¬Connected ρ x q (.inl i) (.inr p)) (u : Fin n ⊕ P) :
    value ρ (moveComponent ρ x q i fresh) u =
    if Connected ρ x q (.inl i) u then ((value ρ x u).1,fresh) else value ρ x u := by
  classical
  cases u with
  | inl j => rfl
  | inr p => simp [value,hn p]

lemma move_preserves (ρ : P → Point G) (x : Fin n → Point G) (q : ActionQF G P n) (i : Fin n) (fresh : ℕ)
    (hn : ∀ p, ¬Connected ρ x q (.inl i) (.inr p))
    (hf : fresh ∉ varLabels x ∪ paramLabels ρ) : q.eval ρ (moveComponent ρ x q i fresh) ↔ q.eval ρ x := by
  classical
  symm
  apply q.eval_agree ρ
  intro a b hab
  have hf' (u : Fin n ⊕ P) : (value ρ x u).2≠fresh := by
    intro e
    apply hf
    cases u with
    | inl j => exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,e⟩)
    | inr p => exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p,Finset.mem_univ _,e⟩)
  simp only [eval,act,Prod.mk.injEq,moved_value ρ x q i fresh hn]
  by_cases ha : Connected ρ x q (.inl i) a.name <;> by_cases hb : Connected ρ x q (.inl i) b.name
  · have eq := (ha.symm.trans hb).sameLabel
    simp [ha,hb,eq]
  · simp only [ha,hb,ite_true,ite_false]
    constructor
    · intro h
      have he : a.eval ρ x=b.eval ρ x := Prod.ext h.1 h.2
      exact (hb (ha.trans (connected_edge (Or.inl ⟨a,b,hab,rfl,rfl,he⟩)))).elim
    · intro h
      exact (hf' b.name h.2.symm).elim
  · simp only [ha,hb,ite_true,ite_false]
    constructor
    · intro h
      have he : a.eval ρ x=b.eval ρ x := Prod.ext h.1 h.2
      exact (ha (hb.trans (connected_edge (Or.inl ⟨a,b,hab,rfl,rfl,he⟩)).symm)).elim
    · intro h
      exact (hf' a.name h.2).elim
  · simp [ha,hb]

/-- Moving an unanchored component to a genuinely unused copy strictly
increases dimension if its old copy is still occupied elsewhere or is
one of the parameter copies. -/
lemma move_dim_lt (ρ : P → Point G) (x : Fin n → Point G) (q : ActionQF G P n) (i : Fin n) (fresh : ℕ)
    (hf : fresh ∉ varLabels x ∪ paramLabels ρ)
    (other : ∃ v : Fin n ⊕ P, ¬Connected ρ x q (.inl i) v ∧ (x i).2=(value ρ x v).2) :
    dim ρ x < dim ρ (moveComponent ρ x q i fresh) := by
  classical
  apply Finset.card_lt_card
  have sub : freeLabels ρ x ⊆ freeLabels ρ (moveComponent ρ x q i fresh) := by
    intro l hl
    obtain ⟨hl,hp⟩ := Finset.mem_sdiff.mp hl
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hl
    refine Finset.mem_sdiff.mpr ⟨?_,hp⟩
    by_cases h : Connected ρ x q (.inl i) (.inl j)
    · have he : (x i).2=(x j).2 := h.sameLabel
      obtain ⟨v,hv,he'⟩ := other
      cases v with
      | inl k =>
        exact Finset.mem_image.mpr ⟨k,Finset.mem_univ _,by simp only [moveComponent,hv,ite_false]; exact he'.symm.trans he⟩
      | inr p =>
        exact False.elim (hp (Finset.mem_image.mpr ⟨p,Finset.mem_univ _,he'.symm.trans he⟩))
    · exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,by simp [moveComponent,h]⟩
  have hfnew : fresh ∈ freeLabels ρ (moveComponent ρ x q i fresh) := by
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨i,Finset.mem_univ _,by simp [moveComponent,connected_refl]⟩,
      fun h => hf (Finset.mem_union_right _ h)⟩
  have hfnot : fresh ∉ freeLabels ρ x := fun h => hf (Finset.mem_union_left _ (Finset.mem_sdiff.mp h).1)
  exact Finset.ssubset_iff_subset_ne.mpr ⟨sub,fun he => hfnot (he.symm ▸ hfnew)⟩

/-- At maximal dimension the true positive atomic equalities recover
all relationships of sharing a copy (including parameter copies). -/
theorem top_connected (ρ : P → Point G) (q : ActionQF G P n) (x : Fin n → Point G) (maximal : MaxDim ρ q x)
    (u v : Fin n ⊕ P) (h : (value ρ x u).2=(value ρ x v).2) : Connected ρ x q u v := by
  classical
  by_contra hn
  have noBoth : ¬((∃ p, Connected ρ x q u (.inr p)) ∧ ∃ p, Connected ρ x q v (.inr p)) := by
    rintro ⟨⟨p,hp⟩,⟨p',hp'⟩⟩
    have hpp : Connected ρ x q (.inr p) (.inr p') := connected_edge
      (Or.inr ⟨p,p',rfl,rfl,hp.sameLabel.symm.trans (h.trans hp'.sameLabel)⟩)
    exact hn (hp.trans (hpp.trans hp'.symm))
  have bad (u v : Fin n ⊕ P) (h : (value ρ x u).2=(value ρ x v).2) (hne : ¬Connected ρ x q u v)
      (ha : ¬∃ p, Connected ρ x q u (.inr p)) : False := by
    cases u with
    | inr p => exact ha ⟨p,connected_refl ρ x q _⟩
    | inl i =>
      obtain ⟨fresh,hf⟩ := Infinite.exists_notMem_finset (varLabels x ∪ paramLabels ρ)
      have moved := (move_preserves ρ x q i fresh (fun p hp => ha ⟨p,hp⟩) hf).mpr maximal.1
      exact (not_lt_of_ge (maximal.2 _ moved)) (move_dim_lt ρ x q i fresh hf ⟨v,hne,h⟩)
  by_cases hu : ∃ p, Connected ρ x q u (.inr p)
  · exact bad v u h.symm (fun he => hn he.symm) (fun hv => noBoth ⟨hu,hv⟩)
  · exact bad u v h hn hu

#print axioms top_connected
end GarciaRegular
