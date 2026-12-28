import KYPortableBucketSequence
import KYPortableMeasureWF
import KYSyntacticInternalOrderType

/-! Ground Choice gives actual ordinal labels for each owned bucket,
without assuming an external well-order of name codes. The only
well-foundedness used is on subsets that belong to the source. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableBucket
open InternalLos InternalZF KYGroundModel ZFSyntax GroundDischarge GroundHS
open KYGroundModel.PortableMeasure (NamedChoice LeastNamed Graph)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 690000

universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

structure OrdinalLabels (D O E : A) : Prop where
  ordinal : CodedOrdinal R O
  graph : Graph R M E D O
  injective : ∀ x y i, ordEdge R M E x i → ordEdge R M E y i → x=y

private def strictAt : Formula 2 :=
  .ex (.ex ((pairAt 2 1 0).and ((Formula.mem 2 3).and (.not (.eq 1 0)))))

private theorem realize_strictAt (p W : A) :
    realize R strictAt (extend p (extend W Fin.elim0)) ↔
      ∃ x y, p=pair R M x y ∧ R p W ∧ x≠y := by
  simp only [strictAt,realize,realize_pairAt_any R M]
  rfl

theorem labels_from_named_choice (AC : NamedChoice R M) (D : A) :
    ∃ O E, OrdinalLabels R M D O E := by
  obtain ⟨W,hW⟩ := AC D
  let ψ : Def R (fun p => ∃ x y, p=pair R M x y ∧ R p W ∧ x≠y) :=
    ⟨1,strictAt,extend W Fin.elim0,fun p => realize_strictAt R M p W⟩
  let L := InternalZF.sep R M (product R M D D) ψ
  have read (x y : A) :
      ordEdge R M L x y ↔ R x D ∧ R y D ∧ ordEdge R M W x y ∧ x≠y := by
    change R (pair R M x y) L ↔ _
    rw [mem_sep R M,pair_mem_product R M]
    constructor
    · rintro ⟨⟨hx,hy⟩,a,b,e,hw,hne⟩
      obtain ⟨rfl,rfl⟩ := pair_inj R M e
      exact ⟨hx,hy,hw,hne⟩
    · rintro ⟨hx,hy,hw,hne⟩
      exact ⟨⟨hx,hy⟩,x,y,rfl,hw,hne⟩
  have pairBound (x y : A) (hx : R x D) (hy : R y D) :
      sub R (upair R M x y) D := fun v hv =>
    ((mem_upair R M x y v).1 hv).elim (fun h => h.symm ▸ hx) (fun h => h.symm ▸ hy)
  have leastPair (x y : A) (hxy : ordEdge R M W x y) :
      LeastNamed R M (upair R M x y) W x := by
    refine ⟨(mem_upair R M _ _ _).2 (.inl rfl),?_⟩
    intro v hv
    rcases (mem_upair R M x y v).1 hv with e|e
    · exact .inl e
    · exact .inr (e.symm ▸ hxy)
  have asym (x y : A) (hxy : ordEdge R M L x y) : ¬ ordEdge R M L y x := by
    intro hyx
    obtain ⟨hx,hy,hxy',hne⟩ := (read x y).1 hxy
    have hyx' := ((read y x).1 hyx).2.2.1
    obtain ⟨v,_,hu⟩ := hW (upair R M x y) (pairBound x y hx hy)
      ⟨x,(mem_upair R M _ _ _).2 (.inl rfl)⟩
    have e₁ := hu x (leastPair x y hxy')
    have e₂ := hu y (by
      refine ⟨(mem_upair R M _ _ _).2 (.inr rfl),?_⟩
      intro z hz
      rcases (mem_upair R M x y z).1 hz with e|e
      · exact .inr (e.symm ▸ hyx')
      · exact .inl e)
    exact hne (e₁.trans e₂.symm)
  have hwf : SetWF R D (ordEdge R M L) := by
    intro B subB hB
    obtain ⟨x,hx,_⟩ := hW B subB hB
    refine ⟨x,hx.1,?_⟩
    intro y hy hyx
    rcases hx.2 y hy with eq|hxy
    · exact ((read y x).1 hyx).2.2.2 eq
    · exact asym y x hyx ((read x y).2 ⟨subB x hx.1,subB y hy,hxy,
        (fun e => ((read y x).1 hyx).2.2.2 e.symm)⟩)
  have hlin : OrderLinear R M D L := by
    intro x y hx hy
    by_cases he : x=y
    · exact .inl he
    obtain ⟨v,hv,_⟩ := hW (upair R M x y) (pairBound x y hx hy)
      ⟨x,(mem_upair R M _ _ _).2 (.inl rfl)⟩
    rcases (mem_upair R M x y v).1 hv.1 with e|e
    · subst v
      rcases hv.2 y ((mem_upair R M _ _ _).2 (.inr rfl)) with h|h
      · exact False.elim (he h.symm)
      · exact .inr (.inl ((read x y).2 ⟨hx,hy,h,he⟩))
    · subst v
      rcases hv.2 x ((mem_upair R M _ _ _).2 (.inl rfl)) with h|h
      · exact False.elim (he h)
      · exact .inr (.inr ((read y x).2 ⟨hy,hx,h,(fun e => he e.symm)⟩))
  obtain ⟨O,E,h⟩ := internal_orderType_exists R M hwf hlin
  refine ⟨O,E,⟨h.target_transitive,internal_orderType_target_linear R M hlin h⟩,
    ⟨h.total,h.entries,h.single⟩,?_⟩
  intro x y i hx hy
  rcases hlin x y (h.edge_read R M hx).1 (h.edge_read R M hy).1 with e|e|e 
  · exact e
  · exact False.elim (InternalOmega.not_self R M i ((h.order x y i i hx hy).2 e))
  · exact False.elim (InternalOmega.not_self R M i ((h.order y x i i hy hx).2 e))

#print axioms labels_from_named_choice
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableBucket
