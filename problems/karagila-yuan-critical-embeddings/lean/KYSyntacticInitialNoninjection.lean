import KYSyntacticSuccessorSmallness

/-! The initial-ordinal noninjection assertion needed for the
preparatory collapse. Prove it using the model-owned order type
of a subset of an ordinal, without external well-foundedness. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF
open InternalLos KYGroundModel GroundDischarge GroundHS ZFSyntax
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1150000

universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

theorem coded_inverse_bijection {d b F : A} (h : CodedBijection R M d b F) :
    ∃ G, CodedBijection R M b d G := by
  let φ : Formula 2 := .ex (.ex ((pairAt 2 1 0).and (pairMemAt 3 0 1)))
  have hφ : Def R (fun p => ∃ x y, p=pair R M x y ∧ ordEdge R M F y x) :=
    ⟨1,φ,![F],by
      intro p
      simp only [φ,ordEdge,realize,realize_pairAt_any R M,realize_pairMemAt_any R M]
      rfl⟩
  obtain ⟨G,hG,hEnt⟩ := owned_graph_trace R M b d _ hφ
  refine ⟨G,⟨CodedInjection.of_trace R M hG hEnt h.onto
    (fun _ _ _ _ _ _ e e' => h.one _ _ _ e e')
    (fun _ _ _ _ _ _ e e' => h.single _ _ _ e e'),?_⟩⟩
  intro y hy
  obtain ⟨x,hx,e⟩ := h.total y hy
  exact ⟨x,hx,(hG _ _).2 ⟨hx,hy,e⟩⟩

theorem coded_image_bijection {d b F : A} (h : CodedInjection R M d b F) :
    ∃ E, sub R E b ∧ CodedBijection R M d E F := by
  let φ : Formula 2 := .ex (pairMemAt 2 0 1)
  have hφ : Def R (fun y => ∃ x, ordEdge R M F x y) :=
    ⟨1,φ,![F],by
      intro y
      simp only [φ,ordEdge,realize,realize_pairMemAt_any R M]
      rfl⟩
  obtain ⟨E,hE⟩ := sepExists R M b hφ
  refine ⟨E,fun x hx => ((hE x).1 hx).1,⟨⟨?_,?_,h.single,h.one⟩,?_⟩⟩
  · intro x hx
    obtain ⟨y,hy,e⟩ := h.total x hx
    exact ⟨y,(hE y).2 ⟨hy,x,e⟩,e⟩
  · intro p hp
    obtain ⟨x,y,hx,hy,rfl⟩ := h.entries p hp
    exact ⟨x,y,hx,(hE y).2 ⟨hy,x,hp⟩,rfl⟩
  · intro y hy
    obtain ⟨_,x,e⟩ := (hE y).1 hy
    exact ⟨x,(h.read R M e).1,e⟩

theorem coded_orderType_of_ordinal_subset {E b : A}
    (hb : CodedOrdinal R b) (hE : sub R E b) :
    ∃ β F, CodedOrdinal R β ∧ sub R β b ∧ CodedBijection R M E β F := by
  let φ : Formula 1 := .ex (.ex ((pairAt 2 1 0).and (.mem 1 0)))
  have hφ : Def R (fun p => ∃ x y, p=pair R M x y ∧ R x y) :=
    ⟨0,φ,Fin.elim0,by intro p; simp only [φ,realize,realize_pairAt_any R M]; rfl⟩
  obtain ⟨rel,hrel,_⟩ := owned_graph_trace R M E E _ hφ
  have hLin : OrderLinear R M E rel := by
    intro x y hx hy
    rcases hb.2 x y (hE x hx) (hE y hy) with e|e|e
    · exact Or.inl e
    · exact Or.inr (Or.inl ((hrel _ _).2 ⟨hx,hy,e⟩))
    · exact Or.inr (Or.inr ((hrel _ _).2 ⟨hy,hx,e⟩))
  have hWF : SetWF R E (ordEdge R M rel) := by
    intro C hC hNon
    obtain ⟨x,hx,hMin⟩ := membership_setWF R M E C hC hNon
    exact ⟨x,hx,fun y hy e => hMin y hy ((hrel _ _).1 e).2.2⟩
  obtain ⟨β,F,h⟩ := internal_orderType_exists R M hWF hLin
  have hβ : CodedOrdinal R β := ⟨h.target_transitive,internal_orderType_target_linear R M hLin h⟩
  have hF : CodedBijection R M E β F := by
    refine ⟨⟨h.total,h.entries,h.single,fun x y z hx hy => ?_⟩,h.onto⟩
    obtain ⟨hxE,_⟩ := InternalOrderIso.edge_read R M h hx
    obtain ⟨hyE,_⟩ := InternalOrderIso.edge_read R M h hy
    rcases hLin x y hxE hyE with e|e|e
    · exact e
    · exact (InternalOmega.not_self R M z ((h.order x y z z hx hy).2 e)).elim
    · exact (InternalOmega.not_self R M z ((h.order y x z z hy hx).2 e)).elim
  let ψ : Formula 2 := .ex ((pairMemAt 2 1 0).and (.mem 1 0))
  have hψ : Def R (fun x => ∃ y, ordEdge R M F x y ∧ R x y) :=
    ⟨1,ψ,![F],by intro x; simp only [ψ,ordEdge,realize,realize_pairMemAt_any R M]; rfl⟩
  let C := sep R M E hψ
  have hC (x : A) : R x C ↔ R x E ∧ ∃ y, ordEdge R M F x y ∧ R x y := mem_sep R M _ _ _
  have noUp (x y : A) (e : ordEdge R M F x y) : ¬ R x y := by
    intro hxy
    obtain ⟨z,hz,hmin⟩ := membership_setWF R M E C (fun x hx => ((hC x).1 hx).1)
      ⟨x,(hC x).2 ⟨(hF.toCodedInjection.read R M e).1,y,e,hxy⟩⟩
    obtain ⟨hzE,w,ez,hzw⟩ := (hC z).1 hz
    have hwβ := (hF.toCodedInjection.read R M ez).2
    obtain ⟨t,ht,et⟩ := h.onto z (hβ.1 z w hzw hwβ)
    have htz := ((hrel _ _).1 ((h.order t z z w et ez).1 hzw)).2.2
    exact hmin t ((hC t).2 ⟨ht,z,et,htz⟩) htz
  refine ⟨β,F,hβ,fun y hy => ?_,hF⟩
  obtain ⟨x,hx,e⟩ := h.onto y hy
  have hxB := hE x hx
  have hYo := CodedOrdinal.member R M hβ hy
  have hXo := CodedOrdinal.member R M hb hxB
  have hSub := CodedOrdinal.sub_of_not_mem R M hYo hXo (noUp x y e)
  exact (CodedOrdinal.eq_or_mem_of_sub R M hYo hXo hSub).elim
    (fun eq => eq.symm ▸ hxB) (fun hmem => hb.1 y x hmem hxB)

theorem CodedInitial.no_injection_to_member {a b : A} (ha : CodedInitial R M a) (hb : R b a) :
    ¬ ∃ F, CodedInjection R M a b F := by
  rintro ⟨F,hF⟩
  obtain ⟨E,hE,hBij⟩ := coded_image_bijection R M hF
  have hbO := CodedOrdinal.member R M ha.1 hb
  obtain ⟨β,G,hβ,hSub,hG⟩ := coded_orderType_of_ordinal_subset R M hbO hE
  have hβa : R β a := (CodedOrdinal.eq_or_mem_of_sub R M hβ hbO hSub).elim
    (fun e => e.symm ▸ hb) (fun hmem => ha.1.1 β b hmem hb)
  obtain ⟨J,hJ⟩ := coded_compose_bij R M hBij hG
  exact ha.2 β hβa (coded_inverse_bijection R M hJ)

#print axioms coded_orderType_of_ordinal_subset
#print axioms CodedInitial.no_injection_to_member
end KaragilaYuan.SyntacticForcingModel.InternalZF
