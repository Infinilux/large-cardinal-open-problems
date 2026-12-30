import FiveRegularGadget
import GroupObstruction

/-! The gadget is decoded intrinsically by graph-theoretic predicates,
not by tagging predicates in the language. -/
namespace GarciaRegular
open scoped Classical
variable {H J : Type*} [Group H]
set_option linter.unusedSectionVars false

def IsCoreTag : Tag → Prop
  | .inl _ => True
  | .inr _ => False

def IsLeafTag : Tag → Prop
  | .inl s => IsLeaf s
  | .inr _ => False

lemma mixed_triangle_impossible (s t u : Tag) (hs : IsCoreTag s)
    (h1 : tagAdj s t) (h2 : tagAdj t u) (h3 : tagAdj u s) :
    IsCoreTag t ∧ IsCoreTag u := by
  cases s with
  | inr s => exact hs.elim
  | inl s =>
    cases t with
    | inl t =>
      cases u with
      | inl u => exact ⟨trivial,trivial⟩
      | inr u =>
        change t=u.val.1 ∧ u.val.2.2=0 at h2
        change u.val.1=s ∧ u.val.2.2=0 at h3
        exact (core_no_loop s (h2.1.trans h3.1 ▸ h1)).elim
    | inr t =>
      cases u with
      | inl u =>
        change s=t.val.1 ∧ t.val.2.2=0 at h1
        change t.val.1=u ∧ t.val.2.2=0 at h2
        exact (core_no_loop s ((h1.1.trans h2.1).symm ▸ h3)).elim
      | inr u =>
        change s=t.val.1 ∧ t.val.2.2=0 at h1
        change u.val.1=s ∧ u.val.2.2=0 at h3
        exact (h2.2.2.1 (h1.2.trans h3.2.symm)).elim

lemma portMove_ne_one (a t : H) (ha : a≠1) (ht : t≠1) {s : Core} (hs : IsPort s) :
    portMove a t s ≠ 1 := by
  have all : ∀ s : Core, IsPort s → s=1 ∨ s=2 ∨ s=3 ∨ s=4 := by decide
  rcases all s hs with rfl|rfl|rfl|rfl <;> simp [portMove,ha,ht]

lemma no_triangle_main (a t : H) (ha : a≠1) (ht : t≠1) {x y z : Vertex H J}
    (hx : x.2=mainTag) (hy : ∃ s : Core, IsPort s ∧ y.2=coreTag s)
    (hz : ∃ s : Core, IsPort s ∧ z.2=coreTag s)
    (h1 : (graph a t).Adj x y) (h2 : (graph a t).Adj y z) (h3 : (graph a t).Adj z x) : False := by
  obtain ⟨s,hs,hys⟩ := hy
  obtain ⟨u,hu,hzu⟩ := hz
  have e1 := h1.2
  have e2 := h2.2
  have e3 := h3.2
  rw [hx,hys] at e1
  rw [hys,hzu] at e2
  rw [hzu,hx] at e3
  simp [mainTag,coreTag,step,action,IsPort] at e1 e3
  simp [coreTag,step,hs,hu] at e2
  have he : action (portMove a t s) y.1=y.1 := e2.symm.trans (e3.symm.trans e1.symm)
  have hh := congrArg Prod.fst he
  change portMove a t s * y.1.1=y.1.1 at hh
  exact portMove_ne_one a t ha ht hs (mul_right_cancel (hh.trans (one_mul _).symm))

def NoTriangle {D : Type*} (E : SimpleGraph D) (x : D) : Prop :=
  ¬∃ y z,E.Adj x y ∧ E.Adj y z ∧ E.Adj z x

theorem core_intrinsic (a t : H) (ha : a≠1) (ht : t≠1) (x : Vertex H J) :
    NoTriangle (graph a t) x ↔ IsCoreTag x.2 := by
  constructor
  · intro h
    cases hx : x.2 with
    | inl s => trivial
    | inr s =>
      exfalso
      obtain ⟨j,k,hj,hjk,hk⟩ := cap_triangle s.val.2.2
      let q (i : Fin 7) : CapTag := ⟨(s.val.1,s.val.2.1,i),s.property⟩
      let y : Vertex H J := (x.1,.inr (q j))
      let z : Vertex H J := (x.1,.inr (q k))
      apply h
      refine ⟨y,z,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
      · rw [hx]; exact ⟨rfl,rfl,hj⟩
      · rw [hx]; simp [y,step,action]
      · exact ⟨rfl,rfl,hjk⟩
      · simp [y,z,step,action]
      · rw [hx]; exact ⟨rfl,rfl,hk⟩
      · rw [hx]; simp [z,step,action]
  · intro hx
    rintro ⟨y,z,h1,h2,h3⟩
    obtain ⟨hy,hz⟩ := mixed_triangle_impossible x.2 y.2 z.2 hx h1.1 h2.1 h3.1
    cases ex : x.2 with
    | inr s => rw [ex] at hx; exact hx.elim
    | inl s =>
      cases ey : y.2 with
      | inr r => rw [ey] at hy; exact hy.elim
      | inl r =>
        cases ez : z.2 with
        | inr q => rw [ez] at hz; exact hz.elim
        | inl q =>
          have hsr := h1.1; rw [ex,ey] at hsr
          have hrq := h2.1; rw [ey,ez] at hrq
          have hqs := h3.1; rw [ez,ex] at hqs
          rcases core_triangle_tags s r q hsr hrq hqs with ⟨hs,hr,hq⟩|⟨hr,hq,hs⟩|⟨hq,hs,hr⟩
          · exact no_triangle_main a t ha ht (ex.trans (congrArg coreTag hs))
              ⟨r,hr,ey⟩ ⟨q,by rw [hq]; exact (by decide : ∀ p : Core, IsPort p → IsPort (opposite p)) r hr,ez⟩ h1 h2 h3
          · exact no_triangle_main a t ha ht (ey.trans (congrArg coreTag hr))
              ⟨q,hq,ez⟩ ⟨s,by rw [hs]; exact (by decide : ∀ p : Core, IsPort p → IsPort (opposite p)) q hq,ex⟩ h2 h3 h1
          · exact no_triangle_main a t ha ht (ez.trans (congrArg coreTag hq))
              ⟨s,hs,ex⟩ ⟨r,by rw [hr]; exact (by decide : ∀ p : Core, IsPort p → IsPort (opposite p)) s hs,ey⟩ h3 h1 h2

-- Cardinalities of actual graph-neighbor fibers correspond to the
-- respective finite core-tag tests.
noncomputable def coreNeighborsEquiv (a t : H) (x : Vertex H J) (s : Core) (hx : x.2=coreTag s)
    (p : Core→Prop) :
    {y : Vertex H J // (graph a t).Adj x y ∧ ∃ u : Core,y.2=coreTag u ∧ p u} ≃
    {u : Core // coreAdj s u ∧ p u} := by
  classical
  let f (y : {y : Vertex H J // (graph a t).Adj x y ∧ ∃ u : Core,y.2=coreTag u ∧ p u}) :
      {u : Core // coreAdj s u ∧ p u} :=
    ⟨y.property.2.choose, by
      have e := y.property.2.choose_spec.1
      have h := y.property.1.1
      rw [hx,e] at h
      exact ⟨h,y.property.2.choose_spec.2⟩⟩
  apply Equiv.ofBijective f
  constructor
  · intro y z e
    have et := congrArg Subtype.val e
    change y.property.2.choose=z.property.2.choose at et
    have et' := y.property.2.choose_spec.1.trans ((congrArg coreTag et).trans z.property.2.choose_spec.1.symm)
    apply Subtype.ext
    apply Prod.ext
    rw [y.property.1.2,z.property.1.2,et']
    exact et'
  · intro u
    let y : Vertex H J := (action (step a t x.2 (coreTag u.val)) x.1,coreTag u.val)
    have ha : (graph a t).Adj x y := ⟨by rw [hx]; exact u.property.1,rfl⟩
    let yy : {y : Vertex H J // (graph a t).Adj x y ∧ ∃ u : Core,y.2=coreTag u ∧ p u} :=
      ⟨y,ha,u.val,rfl,u.property.2⟩
    refine ⟨yy,Subtype.ext ?_⟩
    exact Sum.inl.inj yy.property.2.choose_spec.1.symm

def Leaves {D : Type*} (E : SimpleGraph D) (x : D) : Prop :=
  NoTriangle E x ∧ Nat.card {y : D // E.Adj x y ∧ NoTriangle E y}=1

def Main {D : Type*} (E : SimpleGraph D) (x : D) : Prop :=
  NoTriangle E x ∧ Nat.card {y : D // E.Adj x y ∧ NoTriangle E y ∧ ¬Leaves E y}=4

def Port {D : Type*} (E : SimpleGraph D) (i : Fin 4) (x : D) : Prop :=
  NoTriangle E x ∧ Nat.card {y : D // E.Adj x y ∧ NoTriangle E y ∧ ¬Leaves E y}=2 ∧
    Nat.card {y : D // E.Adj x y ∧ Leaves E y}=i.val

lemma core_exists (s : Tag) : IsCoreTag s ↔ ∃ u : Core,s=coreTag u := by
  cases s <;> simp [IsCoreTag,coreTag]
lemma tag_leaf_exists (s : Tag) : IsLeafTag s ↔ ∃ u : Core,s=coreTag u ∧ IsLeaf u := by
  cases s <;> simp [IsLeafTag,coreTag]

lemma core_neighbor_card (a t : H) (ha : a≠1) (ht : t≠1) (x : Vertex H J) (s : Core) (hx : x.2=coreTag s) :
    Nat.card {y : Vertex H J // (graph a t).Adj x y ∧ NoTriangle (graph a t) y}=coreDeg s := by
  classical
  have eqv : {y : Vertex H J // (graph a t).Adj x y ∧ NoTriangle (graph a t) y} ≃
      {y : Vertex H J // (graph a t).Adj x y ∧ ∃ u : Core,y.2=coreTag u ∧ True} :=
    Equiv.subtypeEquivRight (fun y => by rw [core_intrinsic a t ha ht,core_exists]; simp)
  rw [Nat.card_congr (eqv.trans (coreNeighborsEquiv a t x s hx (fun _ => True))),Nat.card_eq_fintype_card,Fintype.card_subtype]
  simpa using core_degree_check s

lemma leaf_intrinsic (a t : H) (ha : a≠1) (ht : t≠1) (x : Vertex H J) :
    Leaves (graph a t) x ↔ IsLeafTag x.2 := by
  unfold Leaves
  rw [core_intrinsic a t ha ht]
  cases h : x.2 with
  | inr s => simp [IsCoreTag,IsLeafTag]
  | inl s =>
    rw [core_neighbor_card a t ha ht x s h]
    simpa [IsCoreTag,IsLeafTag] using (core_leaf_iff_degree s).symm

lemma core_nonleaf_neighbor_card (a t : H) (ha : a≠1) (ht : t≠1) (x : Vertex H J) (s : Core) (hx : x.2=coreTag s) :
    Nat.card {y : Vertex H J // (graph a t).Adj x y ∧ NoTriangle (graph a t) y ∧ ¬Leaves (graph a t) y}=
    (if s=0 then 4 else if IsPort s then 2 else 1) := by
  classical
  have eqv : {y : Vertex H J // (graph a t).Adj x y ∧ NoTriangle (graph a t) y ∧ ¬Leaves (graph a t) y} ≃
      {y : Vertex H J // (graph a t).Adj x y ∧ ∃ u : Core,y.2=coreTag u ∧ ¬IsLeaf u} :=
    Equiv.subtypeEquivRight (fun y => by
      rw [core_intrinsic a t ha ht,leaf_intrinsic a t ha ht]
      cases y.2 <;> simp [IsCoreTag,IsLeafTag,coreTag])
  rw [Nat.card_congr (eqv.trans (coreNeighborsEquiv a t x s hx (fun u => ¬IsLeaf u))),Nat.card_eq_fintype_card,Fintype.card_subtype]
  exact core_nonleaf_degree_check s

lemma core_leaf_neighbor_card (a t : H) (ha : a≠1) (ht : t≠1) (x : Vertex H J) (s : Core) (hx : x.2=coreTag s) :
    Nat.card {y : Vertex H J // (graph a t).Adj x y ∧ Leaves (graph a t) y}=
    (if IsPort s then s.val-1 else 0) := by
  classical
  have eqv : {y : Vertex H J // (graph a t).Adj x y ∧ Leaves (graph a t) y} ≃
      {y : Vertex H J // (graph a t).Adj x y ∧ ∃ u : Core,y.2=coreTag u ∧ IsLeaf u} :=
    Equiv.subtypeEquivRight (fun y => by rw [leaf_intrinsic a t ha ht,tag_leaf_exists])
  rw [Nat.card_congr (eqv.trans (coreNeighborsEquiv a t x s hx IsLeaf)),Nat.card_eq_fintype_card,Fintype.card_subtype]
  exact core_leaf_degree_check s

theorem main_intrinsic (a t : H) (ha : a≠1) (ht : t≠1) (x : Vertex H J) :
    Main (graph a t) x ↔ x.2=mainTag := by
  unfold Main
  rw [core_intrinsic a t ha ht]
  cases h : x.2 with
  | inr s => simp [IsCoreTag,mainTag,coreTag]
  | inl s =>
    rw [core_nonleaf_neighbor_card a t ha ht x s h]
    by_cases hs : s=0 <;> by_cases hp : IsPort s <;> simp [IsCoreTag,mainTag,coreTag,hs,hp]

theorem port_intrinsic (a t : H) (ha : a≠1) (ht : t≠1) (i : Fin 4) (x : Vertex H J) :
    Port (graph a t) i x ↔ x.2=portTag i := by
  unfold Port
  rw [core_intrinsic a t ha ht]
  cases h : x.2 with
  | inr s => simp [IsCoreTag,portTag,coreTag]
  | inl s =>
    rw [core_nonleaf_neighbor_card a t ha ht x s h,core_leaf_neighbor_card a t ha ht x s h]
    have check : ∀ (i : Fin 4) (s : Core),
        ((if s=0 then 4 else if IsPort s then 2 else 1) = 2 ∧
          (if IsPort s then s.val-1 else 0)=i.val) ↔ coreTag s=portTag i := by decide
    simpa [IsCoreTag,coreTag] using check i s

#print axioms core_intrinsic
#print axioms main_intrinsic
#print axioms port_intrinsic
end GarciaRegular
