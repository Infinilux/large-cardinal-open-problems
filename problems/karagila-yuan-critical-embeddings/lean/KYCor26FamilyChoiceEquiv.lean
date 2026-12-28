import KYCor26CountableFamily

/-! Relational choice and ordinary choice for coded indexed families
coincide already in arbitrary internal ZF. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF
open InternalLos KYGroundModel ZFSyntax GroundDischarge GroundHS
open KYGroundModel.PortableMeasure (Graph replace_range)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1150000
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

def FamilyChoiceOn (K : A) : Prop :=
  ∀ t F, Graph R M F K t →
    (∀ i s, ordEdge R M F i s → ∃ y, R y s) →
    ∃ c G, Graph R M G K c ∧
      ∀ i y s, ordEdge R M G i y → ordEdge R M F i s → R y s

def RelationFiber (C E i s : A) : Prop :=
  ∀ y, R y s ↔ R y C ∧ ordEdge R M E i y

def relationFiberAt {n} (C E i s : Fin n) : Formula n :=
  Axioms.all (Axioms.equiv (.mem 0 s.succ)
    ((Formula.mem 0 C.succ).and (pairMemAt E.succ i.succ 0)))

theorem realize_relationFiberAt {n} (C E i s : Fin n) (ρ : Fin n → A) :
    realize R (relationFiberAt C E i s) ρ ↔ RelationFiber R M (ρ C) (ρ E) (ρ i) (ρ s) := by
  simp only [relationFiberAt,RelationFiber,Axioms.realize_all,Axioms.realize_equiv,realize,
    realize_pairMemAt_any R M]
  rfl

theorem relationFiber_exists (C E i : A) : ∃ s, RelationFiber R M C E i s :=
  sepExists R M C ⟨2,pairMemAt 1 2 0,![E,i],fun y =>
    realize_pairMemAt_any R M 1 2 0 (extend y ![E,i])⟩

theorem familyChoiceOn_iff_choiceOn (K : A) : FamilyChoiceOn R M K ↔ ChoiceOn R M K := by
  constructor
  · intro ac E total
    let C := sUnion R M (sUnion R M E)
    have hc (i x : A) (h : ordEdge R M E i x) : R x C := by
      have hp : R (upair R M i x) (pair R M i x) :=
        (mem_upair R M _ _ _).2 (.inr rfl)
      exact (mem_sUnion R M _ _).2 ⟨upair R M i x,
        (mem_sUnion R M _ _).2 ⟨pair R M i x,h,hp⟩,(mem_upair R M _ _ _).2 (.inr rfl)⟩
    let φ : Formula 4 := .ex ((relationFiberAt 4 3 2 0).and (pairAt 1 2 0))
    let ν : Fin 2 → A := ![E,C]
    have hφ (i p : A) : realize R φ (extend p (extend i ν)) ↔
        ∃ s, RelationFiber R M C E i s ∧ p=pair R M i s := by
      simp only [φ,realize,realize_relationFiberAt R M,realize_pairAt_any R M]; rfl
    obtain ⟨F,hF⟩ := replace_range R M K φ ν (by
      intro i _
      obtain ⟨s,hs⟩ := relationFiber_exists R M C E i
      refine ⟨_,(hφ i _).2 ⟨s,hs,rfl⟩,?_⟩
      intro p hp
      obtain ⟨s',hs',rfl⟩ := (hφ i p).1 hp
      exact congrArg (pair R M i) (ext R M s' s (fun y => (hs' y).trans (hs y).symm)))
    have read (i s : A) : ordEdge R M F i s ↔ R i K ∧ RelationFiber R M C E i s := by
      constructor
      · intro he
        obtain ⟨i',hi',h⟩ := (hF _).1 he
        obtain ⟨s',hs',eq⟩ := (hφ i' _).1 h
        obtain ⟨rfl,rfl⟩ := pair_inj R M eq
        exact ⟨hi',hs'⟩
      · rintro ⟨hi,hs⟩
        exact (hF _).2 ⟨i,hi,(hφ i _).2 ⟨s,hs,rfl⟩⟩
    have fn : Graph R M F K (power R M C) := by
      refine ⟨?_,?_,?_⟩
      · intro i hi
        obtain ⟨s,hs⟩ := relationFiber_exists R M C E i
        exact ⟨s,(mem_power R M _ _).2 (fun x hx => ((hs x).1 hx).1),(read i s).2 ⟨hi,hs⟩⟩
      · intro p hp
        obtain ⟨i,hi,h⟩ := (hF _).1 hp
        obtain ⟨s,hs,eq⟩ := (hφ i p).1 h
        exact ⟨i,s,hi,(mem_power R M _ _).2 (fun x hx => ((hs x).1 hx).1),eq⟩
      · intro i s v hs hv
        exact ext R M s v (fun x => ((((read i s).1 hs).2 x).trans
          (((read i v).1 hv).2 x).symm))
    obtain ⟨t,G,hG,sel⟩ := ac (power R M C) F fn (by
      intro i s he
      obtain ⟨hi,hs⟩ := (read i s).1 he
      obtain ⟨x,hx⟩ := total i hi
      exact ⟨x,(hs x).2 ⟨hc i x hx,hx⟩⟩)
    refine ⟨t,G,hG,?_⟩
    intro p hp
    obtain ⟨i,x,hi,_,rfl⟩ := hG.entries p hp
    obtain ⟨s,_,hs⟩ := fn.total i hi
    exact ((((read i s).1 hs).2 x).1 (sel i x s hp hs)).2
  · intro ac t F hF nonempty
    let E i x := ∃ s, ordEdge R M F i s ∧ R x s
    let ψ : Def R (fun p => ∃ i x, p=pair R M i x ∧ E i x) :=
      ⟨1,.ex (.ex ((pairAt 2 1 0).and (.ex ((pairMemAt 4 2 0).and (.mem 1 0))))),![F],
        fun p => by simp only [E,realize,realize_pairAt_any R M,realize_pairMemAt_any R M]; rfl⟩
    obtain ⟨H,hH,_⟩ := owned_graph_trace R M K (sUnion R M t) E ψ
    obtain ⟨c,G,hG,sel⟩ := ac H (by
      intro i hi
      obtain ⟨s,hs,he⟩ := hF.total i hi
      obtain ⟨y,hy⟩ := nonempty i s he
      exact ⟨y,(hH _ _).2 ⟨hi,(mem_sUnion R M _ _).2 ⟨s,hs,hy⟩,s,he,hy⟩⟩)
    refine ⟨c,G,hG,?_⟩
    intro i y s hy hs
    obtain ⟨_,_,u,hu,hmem⟩ := (hH i y).1 (sel _ hy)
    exact hF.single i u s hu hs ▸ hmem

#print axioms familyChoiceOn_iff_choiceOn
end KaragilaYuan.SyntacticForcingModel.InternalZF
