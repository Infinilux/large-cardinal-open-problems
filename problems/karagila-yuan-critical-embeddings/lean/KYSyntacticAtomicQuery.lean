import KYSyntacticAtomicRows
import Mathlib.Tactic.FinCases

/-! Global overlap compatibility of internally certified atomic rows and
a pure membership query for the actual atom relation. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic
open InternalLos KYGroundModel GroundDischarge GroundHS ZFSyntax
open InternalZF InternalTables InternalFoundation
open scoped Classical

set_option Elab.async false
set_option maxHeartbeats 1500000

universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

theorem childClosed_union {Q d e : A}
    (hd : ChildClosed R M Q d) (he : ChildClosed R M Q e) :
    ChildClosed R M Q (union R M d e) := by
  intro a ha b hb
  rcases (mem_union R M _ _ _).1 ha with ha|ha
  · exact (mem_union R M _ _ _).2 (.inl (hd a ha b hb))
  · exact (mem_union R M _ _ _).2 (.inr (he a ha b hb))

theorem atomic_partial_good (Q d e : A) (Z : Tags (A:=A))
    (hs : sub R d e) (hc : ChildClosed R M Q d) {T : A}
    (ht : Good R M (atomicRule R M Q d Z) (product R M d d) T) :
    Good R M (atomicRule R M Q e Z) (product R M d d) T := by
  refine ⟨?_,ht.2.1,?_,ht.2.2.2⟩
  · intro z hz
    obtain ⟨a,b,ha,hb,rfl⟩ := (mem_product R M _ _ _).1 hz
    exact (pair_mem_product R M _ _ _ _).2 ⟨hs a ha,hs b hb⟩
  · intro p hp q _ hq
    obtain ⟨a,b,c,d',hq',hp',he⟩ := (atomic_lower R M Q e Z _ _).1 hq
    rw [hp'] at hp
    obtain ⟨hp₁,hp₂⟩ := (pair_mem_product R M _ _ _ _).1 hp
    rw [hq']
    rcases he with ⟨rfl,hac⟩|⟨rfl,hbd⟩
    · exact (pair_mem_product R M _ _ _ _).2 ⟨hc c hp₁ a hac,hp₂⟩
    · exact (pair_mem_product R M _ _ _ _).2 ⟨hp₁,hc d' hp₂ b hbd⟩

theorem atomic_overlap (Q d e : A) (Z : Tags (A:=A))
    (hd : ChildClosed R M Q d) (he : ChildClosed R M Q e) {T U a b p z : A}
    (ht : Good R M (atomicRule R M Q d Z) (product R M d d) T)
    (hu : Good R M (atomicRule R M Q e Z) (product R M e e) U)
    (ha : R a d) (hb : R b d) (ha' : R a e) (hb' : R b e) (hp : R p Q) (hz : R z (tagSet R M Z)) :
    Cell R M T a b p z ↔ Cell R M U a b p z := by
  let w := union R M d e
  let B := atomicRule R M Q w Z
  have wf : SetWF R B.nodes (lower R B) := by
    intro s hs hne
    obtain ⟨a,ha,hm⟩ := pair_setWF R M w w (child_setWF R M Q w) (child_setWF R M Q w) s hs hne
    exact ⟨a,ha,fun b hb hl => hm b hb ((atomic_lower R M Q w Z b a).1 hl)⟩
  exact good_agree R M B wf (atomic_local R M Q w Z (childClosed_union R M hd he))
    (atomic_partial_good R M Q d w Z (fun x hx => (mem_union R M _ _ _).2 (.inl hx)) hd ht)
    (atomic_partial_good R M Q e w Z (fun x hx => (mem_union R M _ _ _).2 (.inr hx)) he hu)
    (pair R M a b) ((pair_mem_product R M _ _ _ _).2 ⟨ha,hb⟩) ((pair_mem_product R M _ _ _ _).2 ⟨ha',hb'⟩)
    (pair R M p z) ((pair_mem_product R M _ _ _ _).2 ⟨hp,hz⟩)

def Atom (Q : A) (Z : Tags (A:=A)) (p a b tag : A) : Prop :=
  ∃ d T, ChildClosed R M Q d ∧ R a d ∧ R b d ∧
    Good R M (atomicRule R M Q d Z) (product R M d d) T ∧ Cell R M T a b p tag

theorem atom_read (Q d : A) (Z : Tags (A:=A)) (hd : ChildClosed R M Q d) {T a b p z : A}
    (ht : Good R M (atomicRule R M Q d Z) (product R M d d) T)
    (ha : R a d) (hb : R b d) (hp : R p Q) (hz : R z (tagSet R M Z)) :
    Atom R M Q Z p a b z ↔ Cell R M T a b p z := by
  constructor
  · rintro ⟨e,U,he,ha',hb',hu,h⟩
    exact (atomic_overlap R M Q e d Z he hd hu ht ha' hb' ha hb hp hz).1 h
  · exact fun h => ⟨d,T,hd,ha,hb,ht,h⟩

def closedAt {n} (Q d : Fin n) : Formula n :=
  Axioms.all (Axioms.imp (.mem 0 d.succ)
    (Axioms.all (Axioms.imp (GroundHS.childAt 1 0 Q.succ.succ) (.mem 0 d.succ.succ))))

theorem realize_closedAt {n} (Q d : Fin n) (ρ : Fin n → A) :
    realize R (closedAt Q d) ρ ↔ ChildClosed R M (ρ Q) (ρ d) := by
  simp only [closedAt,ChildClosed,realize,Axioms.realize_all,Axioms.realize_imp,realize_childAt_any R M]
  rfl

def productAt {n} (p a b : Fin n) : Formula n :=
  Axioms.all (Axioms.equiv (.mem 0 p.succ)
    (.ex (.ex ((Formula.mem 1 a.succ.succ.succ).and
      ((Formula.mem 0 b.succ.succ.succ).and (pairAt 2 1 0))))))

theorem realize_productAt {n} (p a b : Fin n) (ρ : Fin n → A) :
    realize R (productAt p a b) ρ ↔ ρ p=product R M (ρ a) (ρ b) := by
  simp only [productAt,realize,Axioms.realize_all,Axioms.realize_equiv,realize_pairAt_any R M]
  change (∀ z, R z (ρ p) ↔ ∃ x y, R x (ρ a) ∧ R y (ρ b) ∧ z=pair R M x y) ↔ _
  exact ⟨fun h => ext R M _ _ (fun z => (h z).trans (mem_product R M _ _ _).symm),
    fun h z => h.symm ▸ mem_product R M _ _ z⟩

def tagsAt {n} (t e m r : Fin n) : Formula n :=
  Axioms.all (Axioms.equiv (.mem 0 t.succ)
    (Axioms.disj (.eq 0 e.succ) (Axioms.disj (.eq 0 m.succ) (.eq 0 r.succ))))

theorem realize_tagsAt {n} (t e m r : Fin n) (ρ : Fin n → A) (Z : Tags (A:=A))
    (he : ρ e=Z.eq) (hm : ρ m=Z.mem) (hr : ρ r=Z.rev) :
    realize R (tagsAt t e m r) ρ ↔ ρ t=tagSet R M Z := by
  simp only [tagsAt,realize,Axioms.realize_all,Axioms.realize_equiv,Axioms.realize_disj]
  change (∀ z, R z (ρ t) ↔ z=ρ e ∨ z=ρ m ∨ z=ρ r) ↔ _
  rw [he,hm,hr]
  exact ⟨fun h => ext R M _ _ (fun z => (h z).trans (mem_tagSet R M Z _).symm),
    fun h z => h.symm ▸ mem_tagSet R M Z z⟩

private def staticRule : Rule (A:=Unit) 4 where
  nodes := ()
  keys := ()
  env := fun _ => ()
  lowerF := lowerAt 0 1 2
  bitF := atomicBitAt 0 1 2 3 4 5 6

def queryAt {n} (p a b Q e m r tag : Fin n) : Formula n :=
  let up (i : Fin n) := i.succ.succ.succ.succ.succ
  .ex (.ex (.ex (.ex (.ex ((closedAt (up Q) 4).and
    ((Formula.mem (up a) 4).and ((Formula.mem (up b) 4).and
    ((productAt 3 4 4).and ((tagsAt 2 (up e) (up m) (up r)).and
    ((productAt 1 (up Q) 2).and
      ((goodAt staticRule 3 0 3 1 ![up Q,up e,up m,up r]).and
        (cellAt 0 (up a) (up b) (up p) (up tag)))))))))))))

theorem realize_queryAt {n} (p a b Q e m r tag : Fin n) (ρ : Fin n → A) (Z : Tags (A:=A))
    (he : ρ e=Z.eq) (hm : ρ m=Z.mem) (hr : ρ r=Z.rev) :
    realize R (queryAt p a b Q e m r tag) ρ ↔ Atom R M (ρ Q) Z (ρ p) (ρ a) (ρ b) (ρ tag) := by
  simp only [queryAt,Atom,realize,realize_closedAt R M,realize_productAt R M,realize_cellAt_any R M]
  let η (d n t k T : A) := extend T (extend k (extend t (extend n (extend d ρ))))
  have read (d nodes tags keys table : A) :=
    realize_tagsAt R M (2 : Fin (n+5)) e.succ.succ.succ.succ.succ m.succ.succ.succ.succ.succ
      r.succ.succ.succ.succ.succ (η d nodes tags keys table) Z he hm hr
  have check (d table : A) :
      realize R (goodAt staticRule (3 : Fin (n+5)) 0 3 1
        ![Q.succ.succ.succ.succ.succ,e.succ.succ.succ.succ.succ,m.succ.succ.succ.succ.succ,r.succ.succ.succ.succ.succ])
        (η d (product R M d d) (tagSet R M Z) (product R M (ρ Q) (tagSet R M Z)) table) ↔
        Good R M (atomicRule R M (ρ Q) d Z) (product R M d d) table :=
    realize_goodAt R M (atomicRule R M (ρ Q) d Z) 3 0 3 1
      ![Q.succ.succ.succ.succ.succ,e.succ.succ.succ.succ.succ,m.succ.succ.succ.succ.succ,r.succ.succ.succ.succ.succ]
      _ rfl rfl (by funext i; fin_cases i <;> first | exact he | exact hm | exact hr | rfl)
  constructor
  · rintro ⟨d,nd,tg,ky,tab,hd,ha,hb,hnd,htg,hky,ht,hcell⟩
    have htag := (read d nd tg ky tab).1 htg
    change nd=product R M d d at hnd
    change tg=tagSet R M Z at htag
    change ky=product R M (ρ Q) tg at hky
    subst nd tg ky
    exact ⟨d,tab,hd,ha,hb,(check d tab).1 ht,hcell⟩
  · rintro ⟨d,T,hd,ha,hb,hT,hcell⟩
    exact ⟨d,product R M d d,tagSet R M Z,product R M (ρ Q) (tagSet R M Z),T,hd,ha,hb,rfl,
      (read d _ _ _ T).2 rfl,rfl,(check d T).2 hT,hcell⟩

#print axioms atomic_overlap
#print axioms atom_read
#print axioms realize_queryAt
end KaragilaYuan.SyntacticForcingModel.InternalAtomic

