import KYSyntacticCollapseCardinalArithmetic

/-! The ordinary collapse's surjection onto P(κ) gives the exact local
GCH witness once the old successor is preserved. All range sets,
order types, and comparison graphs are internal. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF
open InternalLos KYGroundModel GroundDischarge GroundHS ZFSyntax
open KYGroundModel.PortableMeasure (Graph edge)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000

universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

theorem coded_bij_onto_range {d b f : A} (hF : CodedInjection R M d b f) :
    ∃ a, sub R a b ∧ CodedBijection R M d a f := by
  let P (y : A) := ∃ x, ordEdge R M f x y
  let φ : Formula 2 := .ex (pairMemAt 2 0 1)
  let hP : Def R P := ⟨1,φ,extend f Axioms.emptyEnv,by
    intro y; simp only [P,φ,ordEdge,realize,realize_pairMemAt_any R M]; rfl⟩
  let a := sep R M b hP
  have ha (y : A) : R y a ↔ R y b ∧ P y := mem_sep R M b hP y
  have ra (x y : A) (he : ordEdge R M f x y) : R y a := (ha y).2 ⟨(hF.read R M he).2,x,he⟩
  refine ⟨a,fun y hy => ((ha y).1 hy).1,⟨⟨?_,?_,hF.single,hF.one⟩,?_⟩⟩
  · intro x hx
    obtain ⟨y,_,he⟩ := hF.total x hx
    exact ⟨y,ra x y he,he⟩
  · intro z hz
    obtain ⟨x,y,hx,_,he⟩ := hF.entries z hz
    have hxy : ordEdge R M f x y := by
      change R (pair R M x y) f
      exact he ▸ hz
    exact ⟨x,y,hx,ra x y hxy,he⟩
  · intro y hy
    obtain ⟨_,x,he⟩ := (ha y).1 hy
    exact ⟨x,(hF.read R M he).1,he⟩

theorem coded_bij_inverse {a b f : A} (h : CodedBijection R M a b f) :
    ∃ g, CodedBijection R M b a g ∧ ∀ y x, ordEdge R M g y x ↔ ordEdge R M f x y := by
  let φ : Formula 2 := .ex (.ex ((pairAt 2 1 0).and (pairMemAt 3 0 1)))
  have hφ : Def R (fun p => ∃ y x, p=pair R M y x ∧ ordEdge R M f x y) :=
    ⟨1,φ,![f],by intro p; simp only [φ,ordEdge,realize,realize_pairAt_any R M,
      realize_pairMemAt_any R M]; rfl⟩
  obtain ⟨g,hg,hEnt⟩ := owned_graph_trace R M b a _ hφ
  have hex (y x : A) : ordEdge R M g y x ↔ ordEdge R M f x y := by
    refine ⟨fun e => ((hg _ _).1 e).2.2,fun e => (hg _ _).2 ?_⟩
    have hr := h.toCodedInjection.read R M e
    exact ⟨hr.2,hr.1,e⟩
  refine ⟨g,⟨CodedInjection.of_trace R M hg hEnt h.onto
    (fun _ _ _ _ _ _ e₁ e₂ => h.one _ _ _ e₁ e₂)
    (fun _ _ _ _ _ _ e₁ e₂ => h.single _ _ _ e₁ e₂),?_⟩,hex⟩
  intro x hx
  obtain ⟨y,hy,e⟩ := h.total x hx
  exact ⟨y,hy,(hex _ _).2 e⟩

theorem coded_bijection_power_of_successor_surjection
    {K theta bound f : A} (hCard : CodedSuccessorCard R M bound K theta)
    (hF : Graph R M f theta (power R M K))
    (onto : ∀ s, R s (power R M K) → ∃ y, R y theta ∧ edge R M f y s) :
    ∃ f', CodedBijection R M theta (power R M K) f' := by
  have hθ := hCard.2.1.1
  obtain ⟨g,hg⟩ := coded_injection_of_ordinal_surjection R M hθ hF onto
  obtain ⟨a,ha,hga⟩ := coded_bij_onto_range R M hg
  let φ : Formula 1 := .ex (.ex ((pairAt 2 1 0).and (.mem 1 0)))
  have hφ : Def R (fun p => ∃ x y, p=pair R M x y ∧ R x y) :=
    ⟨0,φ,Axioms.emptyEnv,by intro p; simp only [φ,realize,realize_pairAt_any R M]; rfl⟩
  obtain ⟨rel,hr,_⟩ := owned_graph_trace R M a a R hφ
  have hl : OrderLinear R M a rel := by
    intro x y hx hy
    rcases hθ.2 x y (ha x hx) (ha y hy) with h | h | h
    · exact .inl h
    · exact .inr (.inl ((hr _ _).2 ⟨hx,hy,h⟩))
    · exact .inr (.inr ((hr _ _).2 ⟨hy,hx,h⟩))
  have hw : SetWF R a (ordEdge R M rel) := by
    intro d hd hne
    obtain ⟨z,hz,hmin⟩ := membership_setWF R M a d hd hne
    exact ⟨z,hz,fun y hy he => hmin y hy ((hr _ _).1 he).2.2⟩
  obtain ⟨δ,J,hJ⟩ := internal_orderType_exists R M hw hl
  have hδ : CodedOrdinal R δ := ⟨hJ.target_transitive,internal_orderType_target_linear R M hl hJ⟩
  have hJbij : CodedBijection R M a δ J := by
    refine ⟨⟨hJ.total,hJ.entries,hJ.single,?_⟩,hJ.onto⟩
    intro x y z hx hy
    have hxy := hJ.entries _ hx
    have hyx := hJ.entries _ hy
    obtain ⟨x',z',hxa,_,he⟩ := hxy
    obtain ⟨y',z'',hya,_,hf'⟩ := hyx
    obtain ⟨rfl,rfl⟩ := pair_inj R M he
    obtain ⟨rfl,rfl⟩ := pair_inj R M hf'
    rcases hl _ _ hxa hya with eq | h | h
    · exact eq
    · exact (InternalOmega.not_self R M z ((hJ.order _ _ _ _ hx hy).2 h)).elim
    · exact (InternalOmega.not_self R M z ((hJ.order _ _ _ _ hy hx).2 h)).elim
  obtain ⟨H,hH,hHex⟩ := coded_bij_inverse R M hJbij
  have hHθ := hH.toCodedInjection.sub_codomain R M ha
  have hSub := ordinal_sub_of_coded_increasing R M hδ hθ hHθ (fun x y v w hx hy he hv hW => by
    have h := (hJ.order _ _ _ _ ((hHex _ _).1 hv) ((hHex _ _).1 hW)).1 he
    exact ((hr _ _).1 h).2.2)
  obtain ⟨G,hG⟩ := coded_compose_bij R M hga hJbij
  have hEq : δ=theta := by
    rcases CodedOrdinal.eq_or_mem_of_sub R M hδ hθ hSub with eq | hlt
    · exact eq
    · obtain ⟨T,hT⟩ := smallness_below_coded_successor R M hCard hlt
      obtain ⟨V,hV⟩ := coded_compose R M hG.toCodedInjection hT
      exact (no_injection_power_into_base R M K ⟨V,hV⟩).elim
  obtain ⟨U,hU,_⟩ := coded_bij_inverse R M hG
  exact ⟨U,hEq ▸ hU⟩

/-- The exact prepared sentence from the ordinary generic surjection.
The genericity, actual end extension, no-new-subsets proof and ground
Choice/ZF remain separate inputs of the Q4.2 construction. -/
theorem EndExtension.realize_normalGCH_of_noNewSubsets_and_onto
    {B : Type u} (S : B → B → Prop) (N : WModelOfZF S)
    (e : EndExtension R S) {bound K theta U : A} {F : B}
    (hOK : R (InternalOmega.omega R M) K)
    (hCard : CodedSuccessorCard R M bound K theta)
    (hMeas : KYGroundModel.PortableMeasure.CompleteMeasure R M K U)
    (hNorm : KYGroundModel.PortableMeasure.PressesDown R M K U)
    (hNew : NoNewSubsetsAt R S e K)
    (hF : Graph S N F (e.map theta) (power S N (e.map K)))
    (onto : ∀ s, S s (power S N (e.map K)) → ∃ y, S y (e.map theta) ∧ edge S N F y s) :
    realize S Q42Theory.normalGCHSentence Axioms.emptyEnv := by
  have hSucc := e.codedSuccessorCard_of_measured_noNewSubsets R M S N hCard hMeas hNew
  obtain ⟨G,hG⟩ := coded_bijection_power_of_successor_surjection S N hSucc hF onto
  exact e.realize_normalGCH_of_noNewSubsets_and_bij R S M N hOK hCard hMeas hNorm hNew (F:=G) hG

#print axioms coded_bij_inverse
#print axioms coded_bijection_power_of_successor_surjection
#print axioms EndExtension.realize_normalGCH_of_noNewSubsets_and_onto
end KaragilaYuan.SyntacticForcingModel.InternalZF
