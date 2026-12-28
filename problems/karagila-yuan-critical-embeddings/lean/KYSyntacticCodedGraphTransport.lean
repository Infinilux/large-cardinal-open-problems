import KYSyntacticInitialNoninjection
import KYSyntacticSuccessorPreservation
import KYSyntacticMeasurePreservation

/-! The old and inner κ⁺ are literally the same once the inner model
contains every old κ-small set of its own points. No assumption
that the inner model contains the old normal measure is used. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF
open InternalLos KYGroundModel GroundDischarge GroundHS ZFSyntax
open KYGroundModel.PortableMeasure (Graph)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 400000

universe u v
variable {A : Type u} {B : Type v} (R : A → A → Prop) (M : WModelOfZF R)
variable (S : B → B → Prop) (e : EndExtension R S) (N : WModelOfZF S)

theorem EndExtension.codedOrdinal_reflect {a : A} (h : CodedOrdinal S (e.map a)) :
    CodedOrdinal R a := by
  refine ⟨fun x y hxy hy => ?_,fun x y hx hy => ?_⟩
  · exact (e.mem_iff _ _).1 (h.1 _ _ ((e.mem_iff _ _).2 hxy) ((e.mem_iff _ _).2 hy))
  · rcases h.2 (e.map x) (e.map y) ((e.mem_iff _ _).2 hx) ((e.mem_iff _ _).2 hy) with h'|h'|h'
    · exact Or.inl (e.map.injective h')
    · exact Or.inr (Or.inl ((e.mem_iff _ _).1 h'))
    · exact Or.inr (Or.inr ((e.mem_iff _ _).1 h'))

theorem EndExtension.codedInjection_map {d a F : A} (hF : CodedInjection R M d a F) :
    CodedInjection S N (e.map d) (e.map a) (e.map F) := by
  obtain ⟨E,hE,hBij⟩ := coded_image_bijection R M hF
  exact (e.codedBijection_map R M S N hBij).toCodedInjection.sub_codomain S N
    ((e.sub_iff R S E a).2 hE)

theorem EndExtension.codedInjection_reflect {d a F : A}
    (hF : CodedInjection S N (e.map d) (e.map a) (e.map F)) :
    CodedInjection R M d a F := by
  have graph : Graph S N (e.map F) (e.map d) (e.map a) :=
    ⟨hF.total,hF.entries,hF.single⟩
  have hG := e.graph_reflect R S M N graph
  exact ⟨hG.total,hG.entries,hG.single,fun x y z hx hy =>
    e.map.injective (hF.one (e.map x) (e.map y) (e.map z)
      ((e.edge_iff R S M N F x z).2 hx) ((e.edge_iff R S M N F y z).2 hy))⟩

theorem coded_function_graph_injects_domain {d a F : A} (hF : Graph R M F d a) :
    ∃ H, CodedInjection R M F d H := by
  let P p x := ∃ y, p=pair R M x y
  let φ : Formula 1 := .ex (.ex ((pairAt 2 1 0).and (.ex (pairAt 2 1 0))))
  have hφ : Def R (fun q => ∃ p x, q=pair R M p x ∧ P p x) :=
    ⟨0,φ,Fin.elim0,by intro q; simp only [φ,P,realize,realize_pairAt_any R M]; rfl⟩
  obtain ⟨H,hH,hEnt⟩ := owned_graph_trace R M F d P hφ
  refine ⟨H,CodedInjection.of_trace R M hH hEnt ?_ ?_ ?_⟩
  · intro p hp
    obtain ⟨x,y,hx,_,e⟩ := hF.entries p hp
    exact ⟨x,hx,y,e⟩
  · rintro _ x y _ _ _ ⟨u,rfl⟩ ⟨v,e⟩
    exact (pair_inj R M e).1
  · rintro p q x hp hq _ ⟨u,rfl⟩ ⟨v,rfl⟩
    exact congrArg (pair R M x) (hF.single x u v hp hq)

/-- To reflect an old injection between two inner sets, its ordered
pairs are inner and its graph injects into the old index. The whole
graph is therefore inner by the genuine old-small-set closure. -/
theorem EndExtension.coded_injection_of_small_sets
    {k d a : A}
    (ownsSmall : ∀ X : B, (∀ p, S p X → ∃ z : A, e.map z=p) →
      (∃ F, CodedInjection S N X (e.map k) F) → ∃ z : A, e.map z=X)
    {F : B} (hF : CodedInjection S N (e.map d) (e.map a) F)
    (hd : ∃ I, CodedInjection S N (e.map d) (e.map k) I) :
    ∃ G, e.map G=F ∧ CodedInjection R M d a G := by
  have base : Graph S N F (e.map d) (e.map a) := ⟨hF.total,hF.entries,hF.single⟩
  obtain ⟨I,hI⟩ := hd
  obtain ⟨J,hJ⟩ := coded_function_graph_injects_domain S N base
  have pairOwned (p : B) (hp : S p F) : ∃ z : A, e.map z=p := by
    obtain ⟨u,v,hu,hv,eq⟩ := hF.entries p hp
    obtain ⟨x,_,rfl⟩ := e.lift_member d u hu
    obtain ⟨y,_,rfl⟩ := e.lift_member a v hv
    exact ⟨pair R M x y,(e.pair_map R S M N x y).trans eq.symm⟩
  obtain ⟨G,eG⟩ := ownsSmall F pairOwned (coded_compose S N hJ hI)
  exact ⟨G,eG,e.codedInjection_reflect R M S N (eG.symm ▸ hF)⟩

theorem EndExtension.codedBijection_reflect {d a F : A}
    (hF : CodedBijection S N (e.map d) (e.map a) (e.map F)) :
    CodedBijection R M d a F := by
  refine ⟨e.codedInjection_reflect R M S N hF.toCodedInjection,?_⟩
  intro y hy
  obtain ⟨x,hx,he⟩ := hF.onto (e.map y) ((e.mem_iff _ _).2 hy)
  obtain ⟨x₀,hx₀,rfl⟩ := e.lift_member d x hx
  exact ⟨x₀,hx₀,(e.edge_iff R S M N F x₀ y).1 he⟩

theorem EndExtension.codedInitial_reflect {a : A} (ha : CodedInitial S N (e.map a)) :
    CodedInitial R M a := by
  refine ⟨e.codedOrdinal_reflect R S ha.1,fun d hd => ?_⟩
  rintro ⟨F,hF⟩
  exact ha.2 (e.map d) ((e.mem_iff _ _).2 hd) ⟨e.map F,e.codedBijection_map R M S N hF⟩

theorem EndExtension.graph_map {d a F : A} (hF : Graph R M F d a) :
    Graph S N (e.map F) (e.map d) (e.map a) := by
  have entries (p : B) (hp : S p (e.map F)) :
      ∃ x y, S x (e.map d) ∧ S y (e.map a) ∧ p=pair S N x y := by
    obtain ⟨q,hq,rfl⟩ := e.lift_member F p hp
    obtain ⟨x,y,hx,hy,rfl⟩ := hF.entries q hq
    exact ⟨e.map x,e.map y,(e.mem_iff _ _).2 hx,(e.mem_iff _ _).2 hy,e.pair_map R S M N x y⟩
  have read (x y : B) (h : ordEdge S N (e.map F) x y) : S x (e.map d) ∧ S y (e.map a) := by
    obtain ⟨x',y',hx,hy,eq⟩ := entries _ h
    obtain ⟨rfl,rfl⟩ := pair_inj S N eq
    exact ⟨hx,hy⟩
  refine ⟨?_,entries,?_⟩
  · intro x hx
    obtain ⟨x₀,hx₀,rfl⟩ := e.lift_member d x hx
    obtain ⟨y,hy,he⟩ := hF.total x₀ hx₀
    exact ⟨e.map y,(e.mem_iff _ _).2 hy,(e.edge_iff R S M N F x₀ y).2 he⟩
  · intro x y z h h'
    obtain ⟨x₀,_,rfl⟩ := e.lift_member d x (read x y h).1
    obtain ⟨y₀,_,rfl⟩ := e.lift_member a y (read _ y h).2
    obtain ⟨z₀,_,rfl⟩ := e.lift_member a z (read _ z h').2
    exact congrArg e.map (hF.single x₀ y₀ z₀ ((e.edge_iff R S M N F _ _).1 h)
      ((e.edge_iff R S M N F _ _).1 h'))

#print axioms EndExtension.coded_injection_of_small_sets
#print axioms EndExtension.codedBijection_reflect
end KaragilaYuan.SyntacticForcingModel.InternalZF
