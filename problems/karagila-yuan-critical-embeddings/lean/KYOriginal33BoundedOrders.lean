import KYOriginal33BoundedRestriction

/-! Well-orders on rank fragments are read with internally quantified
subsets. The ambient-to-fragment direction needs only transitivity; the
reverse uses subset closure of Vκ+1. -/
namespace KYGroundModel.FiniteRowTransfer
open KaragilaYuan.InternalLos KaragilaYuan.SyntacticForcingModel
open InternalZF ZFSyntax GroundHS
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1200000
noncomputable section
universe u
variable {A : Type u} (R : A → A → Prop)

def FragmentWO (a f : A) : Prop :=
  (∀ s, Subset R s a → (∃ x, R x s) → ∃ x, R x s ∧ ∀ y, R y s → ¬ Edge R f y x) ∧
  ∀ x y, R x a → R y a → x=y ∨ Edge R f x y ∨ Edge R f y x

def fragmentWOAt {n} (a f : Fin n) : Formula n :=
  (setOrderWFAt a f).and (orderLinearAt a f)

theorem realize_fragmentWOAt {n} (a f : Fin n) (ρ : Fin n → A) :
    realize R (fragmentWOAt a f) ρ ↔ FragmentWO R (ρ a) (ρ f) := by
  simp only [fragmentWOAt,FragmentWO,setOrderWFAt,orderLinearAt,
    UltrapowerSentence.boundedAll,UltrapowerSentence.boundedEx,
    Axioms.realize_all,Axioms.realize_imp,Axioms.realize_disj,realize,
    realize_subAt,realize_edge,Subset]
  constructor
  · rintro ⟨h,l⟩
    exact ⟨fun s hs hn => h s ⟨hs,hn⟩,fun x y hx hy => l x hx y hy⟩
  · rintro ⟨h,l⟩
    exact ⟨fun s hs => h s hs.1 hs.2,fun x hx y hy => l x y hx hy⟩

variable {D : A → Prop}

theorem fragmentWO_to_scope (tr : Transitive R D) (a f : Subtype D)
    (h : FragmentWO R a.val f.val) : FragmentWO (On R) a f := by
  constructor
  · intro s hs hn
    have sub : Subset R s.val a.val := fun x hx => hs ⟨x,tr hx s.property⟩ hx
    obtain ⟨x,hx,hMin⟩ := h.1 s.val sub ⟨hn.choose.val,hn.choose_spec⟩
    let x' : Subtype D := ⟨x,tr hx s.property⟩
    exact ⟨x',hx,fun y hy e => hMin y.val hy ((edge_subtype_iff tr f y x').1 e)⟩
  · intro x y hx hy
    rcases h.2 x.val y.val hx hy with hEq | hxy | hyx
    · exact .inl (Subtype.ext hEq)
    · exact .inr (.inl ((edge_subtype_iff tr f x y).2 hxy))
    · exact .inr (.inr ((edge_subtype_iff tr f y x).2 hyx))

theorem fragmentWO_from_scope (tr : Transitive R D)
    (closed : ∀ a b, D a → Subset R b a → D b) (a f : Subtype D)
    (h : FragmentWO (On R) a f) : FragmentWO R a.val f.val := by
  constructor
  · intro s hs hn
    let s' : Subtype D := ⟨s,closed a.val s a.property hs⟩
    obtain ⟨x,hx⟩ := hn
    obtain ⟨p,hp,hMin⟩ := h.1 s' (fun y hy => hs y.val hy) ⟨⟨x,tr hx s'.property⟩,hx⟩
    refine ⟨p.val,hp,fun y hy e => ?_⟩
    let y' : Subtype D := ⟨y,tr hy s'.property⟩
    exact hMin y' hy ((edge_subtype_iff tr f y' p).2 e)
  · intro x y hx hy
    let x' : Subtype D := ⟨x,tr hx a.property⟩
    let y' : Subtype D := ⟨y,tr hy a.property⟩
    rcases h.2 x' y' hx hy with hEq | hxy | hyx
    · exact .inl (congrArg Subtype.val hEq)
    · exact .inr (.inl ((edge_subtype_iff tr f x' y').1 hxy))
    · exact .inr (.inr ((edge_subtype_iff tr f y' x').1 hyx))

def FragmentIso (a f b g : A) : Prop :=
  FragmentBij R g a b ∧
    ∀ x y u v, Edge R g x u → Edge R g y v → (R u v ↔ Edge R f x y)

def fragmentIsoAt {n} (a f b g : Fin n) : Formula n :=
  (fragmentBijAt g a b).and (internalOrderAt f g)

theorem realize_fragmentIsoAt {n} (a f b g : Fin n) (ρ : Fin n → A) :
    realize R (fragmentIsoAt a f b g) ρ ↔ FragmentIso R (ρ a) (ρ f) (ρ b) (ρ g) := by
  simp only [fragmentIsoAt,FragmentIso,internalOrderAt,Axioms.realize_all,
    Axioms.realize_imp,Axioms.realize_equiv,realize,realize_edge,realize_fragmentBijAt,and_imp]
  rfl

theorem fragmentIso_scope (tr : Transitive R D) (a f b g : Subtype D) :
    FragmentIso (On R) a f b g ↔ FragmentIso R a.val f.val b.val g.val := by
  constructor
  · rintro ⟨hB,hO⟩
    refine ⟨(fragmentBij_restrict_iff R tr g a b).1 hB,?_⟩
    intro x y u v hx hy
    obtain ⟨hx',hu⟩ := edge_mem_coordinates tr g.property hx
    obtain ⟨hy',hv⟩ := edge_mem_coordinates tr g.property hy
    let x' : Subtype D := ⟨x,hx'⟩
    let y' : Subtype D := ⟨y,hy'⟩
    exact (hO x' y' ⟨u,hu⟩ ⟨v,hv⟩ ((edge_subtype_iff tr g x' ⟨u,hu⟩).2 hx)
      ((edge_subtype_iff tr g y' ⟨v,hv⟩).2 hy)).trans (edge_subtype_iff tr f x' y')
  · rintro ⟨hB,hO⟩
    refine ⟨(fragmentBij_restrict_iff R tr g a b).2 hB,?_⟩
    intro x y u v hx hy
    exact (hO x.val y.val u.val v.val ((edge_subtype_iff tr g x u).1 hx)
      ((edge_subtype_iff tr g y v).1 hy)).trans (edge_subtype_iff tr f x y).symm

variable (M : WModelOfZF R)

theorem fragmentEdge_iff_ordEdge (f a b : A) :
    Edge R f a b ↔ ordEdge R M f a b := by
  constructor
  · rintro ⟨p,hp,ep⟩
    have e := (InternalAtomic.PortableCheck.nativePair_iff_pair R M _ _ _).1 ep
    change R (pair R M a b) f
    exact e ▸ hp
  · intro h
    exact ⟨_,h,(InternalAtomic.PortableCheck.nativePair_iff_pair R M _ _ _).2 rfl⟩

theorem fragmentWO_iff_coded {a f : A} :
    FragmentWO R a f ↔ SetWF R a (ordEdge R M f) ∧ OrderLinear R M a f := by
  simp only [FragmentWO,SetWF,OrderLinear,Subset,sub,fragmentEdge_iff_ordEdge R M]

theorem fragmentIso_into_coded {a f b g : A} (ob : CodedOrdinal R b)
    (h : FragmentIso R a f b g) : InternalOrderIso R M a f b g := by
  have B := (fragmentBij_iff_coded R M _ _ _).1 h.1
  refine ⟨ob.1,B.total,B.entries,B.single,B.onto,?_⟩
  intro x y u v hx hy
  exact (h.2 _ _ _ _ ((fragmentEdge_iff_ordEdge R M _ _ _).2 hx)
    ((fragmentEdge_iff_ordEdge R M _ _ _).2 hy)).trans (fragmentEdge_iff_ordEdge R M _ _ _)

theorem internalOrderIso_fragment {a f b g : A} (lin : OrderLinear R M a f)
    (h : InternalOrderIso R M a f b g) : FragmentIso R a f b g := by
  have B : CodedBijection R M a b g := by
    refine ⟨⟨h.total,h.entries,h.single,?_⟩,h.onto⟩
    intro x y z hx hy
    obtain ⟨hxd,_⟩ := InternalOrderIso.edge_read R M h hx
    obtain ⟨hyd,_⟩ := InternalOrderIso.edge_read R M h hy
    rcases lin x y hxd hyd with eq|e|e
    · exact eq
    · exact (InternalOmega.not_self R M z ((h.order x y z z hx hy).2 e)).elim
    · exact (InternalOmega.not_self R M z ((h.order y x z z hy hx).2 e)).elim
  refine ⟨(fragmentBij_iff_coded R M _ _ _).2 B,?_⟩
  intro x y u v hx hy
  exact (h.order _ _ _ _ ((fragmentEdge_iff_ordEdge R M _ _ _).1 hx)
    ((fragmentEdge_iff_ordEdge R M _ _ _).1 hy)).trans (fragmentEdge_iff_ordEdge R M _ _ _).symm

#print axioms fragmentWO_from_scope
#print axioms fragmentIso_into_coded
#print axioms internalOrderIso_fragment
end
end KYGroundModel.FiniteRowTransfer
