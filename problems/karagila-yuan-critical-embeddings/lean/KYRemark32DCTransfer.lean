import KYRemark32DC
import KYSyntacticCodedGraphTransport

/-! Transfer dependent choice from an outer ZF model along an end
extension which owns the indicated short function graphs. This is a
semantic transfer lemma, not a claim that forcing satisfies its premise. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF
open InternalLos InternalSeed KYGroundModel GroundDischarge GroundHS ZFSyntax
open KYGroundModel.PortableMeasure (Graph)
set_option Elab.async false
set_option maxHeartbeats 1200000
universe u v
variable {A : Type u} {B : Type v}
variable (R : A → A → Prop) (M : WModelOfZF R)
variable (S : B → B → Prop) (N : WModelOfZF S)
variable (e : EndExtension R S)

def EndExtension.OwnsFunctionOfLength (μ : A) : Prop :=
  ∀ X : A, ∀ F : B, FunctionCode S N F (e.map μ) (e.map X) → ∃ f : A, e.map f=F

theorem EndExtension.functionCode_iff {d X F : A} :
    FunctionCode S N (e.map F) (e.map d) (e.map X) ↔ FunctionCode R M F d X := by
  constructor
  · intro h
    have h' := e.graph_reflect R S M N (show Graph S N (e.map F) (e.map d) (e.map X)
      from ⟨h.total,h.entries,h.single⟩)
    exact ⟨h'.total,h'.entries,h'.single⟩
  · intro h
    have h' := e.graph_map R M S N (show Graph R M F d X from ⟨h.total,h.entries,h.single⟩)
    exact ⟨h'.total,h'.entries,h'.single⟩

theorem EndExtension.graph_restriction_map {d X F i H : A}
    (hF : FunctionCode R M F d X) (hH : RestrictsOrderGraph R M F i H) :
    RestrictsOrderGraph S N (e.map F) (e.map i) (e.map H) := by
  intro p
  constructor
  · intro hp
    obtain ⟨q,hq,rfl⟩ := e.lift_member H p hp
    obtain ⟨hf,x,y,hx,rfl⟩ := (hH q).1 hq
    exact ⟨(e.mem_iff _ _).2 hf,e.map x,e.map y,(e.mem_iff _ _).2 hx,
      e.pair_map R S M N _ _⟩
  · rintro ⟨hp,x,y,hxi,eq⟩
    obtain ⟨q,hq,rfl⟩ := e.lift_member F p hp
    obtain ⟨a,b,_,_,rfl⟩ := hF.entries q hq
    rw [e.pair_map R S M N] at eq
    obtain ⟨rfl,_⟩ := pair_inj S N eq
    exact (e.mem_iff _ _).2 ((hH _).2 ⟨hq,a,b,(e.mem_iff _ _).1 hxi,rfl⟩)

theorem EndExtension.dc_of_short_function_ownership {μ : A}
    (owns : ∀ i, (i=μ ∨ R i μ) → EndExtension.OwnsFunctionOfLength R S N e i)
    (outside : DependentChoice S N (e.map μ)) :
    DependentChoice R M μ := by
  intro X D hX hD
  have newX : ∃ x, S x (e.map X) := by
    obtain ⟨x,hx⟩ := hX
    exact ⟨e.map x,(e.mem_iff _ _).2 hx⟩
  have newD : DCTotal S N (e.map μ) (e.map X) (e.map D) := by
    intro i hi H hH
    obtain ⟨i,hiOld,rfl⟩ := e.lift_member μ i hi
    obtain ⟨h,rfl⟩ := owns i (Or.inr hiOld) X H hH
    obtain ⟨x,hx,hE⟩ := hD i hiOld h ((e.functionCode_iff R M S N).1 hH)
    exact ⟨e.map x,(e.mem_iff _ _).2 hx,(e.edge_iff R S M N D h x).2 hE⟩
  obtain ⟨F,hF⟩ := outside (e.map X) (e.map D) newX newD
  obtain ⟨f,rfl⟩ := owns μ (Or.inl rfl) X F hF.fn
  have hf := (e.functionCode_iff R M S N).1 hF.fn
  refine ⟨f,⟨hf,?_⟩⟩
  intro i x hi hx hEd
  obtain ⟨H,hH,he⟩ := hF.steps (e.map i) (e.map x) ((e.mem_iff _ _).2 hi)
    ((e.mem_iff _ _).2 hx) ((e.edge_iff R S M N f i x).2 hEd)
  obtain ⟨h,hh⟩ := exists_restrictOrderGraph R M f i
  have hMap := e.graph_restriction_map R M S N hf hh
  have eh : e.map h=H := ext S N _ _ (fun q => (hMap q).trans (hH q).symm)
  exact ⟨h,hh,(e.edge_iff R S M N D h x).1 (eh.symm ▸ he)⟩

theorem EndExtension.dcBelow_of_short_function_ownership {limit : A}
    (hLimit : CodedOrdinal R limit)
    (owns : ∀ i, R i limit → EndExtension.OwnsFunctionOfLength R S N e i)
    (outside : DependentChoiceBelow S N (e.map limit)) :
    DependentChoiceBelow R M limit := by
  intro μ hμ
  refine e.dc_of_short_function_ownership R M S N (fun i hi => ?_)
    (outside (e.map μ) ((e.mem_iff _ _).2 hμ))
  rcases hi with rfl | hi
  · exact owns i hμ
  · exact owns i (hLimit.1 _ _ hi hμ)

#print axioms EndExtension.dc_of_short_function_ownership
#print axioms EndExtension.dcBelow_of_short_function_ownership
end KaragilaYuan.SyntacticForcingModel.InternalZF
