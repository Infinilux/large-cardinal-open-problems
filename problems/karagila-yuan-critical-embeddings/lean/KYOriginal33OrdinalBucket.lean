import KYSyntacticOrdinaryChoiceOrder
import KYSyntacticInitialNoninjection
import KYSyntacticRankedCollection
import KYOriginal33TarskiEndRules
import KYOriginal33TarskiSyntaxFormation

/-! A literal support bucket is the range of an owned partial ordinal
enumeration. If it is infinite in the ordinary extension, it has an
actual ω-enumerable subset already in the symmetric model. This does not
postulate a countable choice sequence or external well-foundedness. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF

open InternalLos InternalSeed KYGroundModel GroundDischarge GroundHS ZFSyntax
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 550000
universe u v
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

theorem injection_of_partial_ordinal_cover {D F B : A}
    (hD : CodedOrdinal R D)
    (single : ∀ i x y, ordEdge R M F i x → ordEdge R M F i y → x=y)
    (onto : ∀ x, R x B → ∃ i, R i D ∧ ordEdge R M F i x) :
    ∃ G, CodedInjection R M B D G := by
  let ψ : Def R (fun p => ∃ x i, p=pair R M x i ∧ LeastIndex R M D F x i) :=
    ⟨2,.ex (.ex ((pairAt 2 1 0).and (leastIndexAt 3 4 1 0))),![D,F],fun p => by
      simp only [realize,realize_pairAt_any R M,realize_leastIndexAt R M]; rfl⟩
  obtain ⟨G,hG,hEnt⟩ := owned_graph_trace R M B D _ ψ
  exact ⟨G,CodedInjection.of_trace R M hG hEnt (fun x hx => by
    obtain ⟨i,hi⟩ := leastIndex_exists R M hD.2 (onto x hx)
    exact ⟨i,hi.1,hi⟩)
    (fun _ _ _ _ _ _ x y => leastIndex_unique R M x y)
    (fun _ _ _ _ _ _ x y => single _ _ _ x.2.1 y.2.1)⟩

theorem ordinal_bijection_of_partial_cover {D F B : A}
    (hD : CodedOrdinal R D)
    (single : ∀ i x y, ordEdge R M F i x → ordEdge R M F i y → x=y)
    (onto : ∀ x, R x B → ∃ i, R i D ∧ ordEdge R M F i x) :
    ∃ β G, CodedOrdinal R β ∧ sub R β D ∧ CodedBijection R M β B G := by
  obtain ⟨g,hg⟩ := injection_of_partial_ordinal_cover R M hD single onto
  obtain ⟨C,hC,hBC⟩ := coded_image_bijection R M hg
  obtain ⟨β,h,hβ,hsub,hCβ⟩ := coded_orderType_of_ordinal_subset R M hD hC
  obtain ⟨k,hk⟩ := coded_compose_bij R M hBC hCβ
  obtain ⟨l,hl⟩ := coded_inverse_bijection R M hk
  exact ⟨β,l,hβ,hsub,hl⟩

variable {A' : Type v} (S : A' → A' → Prop) (N : WModelOfZF S) (e : EndExtension R S)

theorem coded_injection_end_image {D B F : A} (h : CodedInjection R M D B F) :
    CodedInjection S N (e.map D) (e.map B) (e.map F) := by
  have hf : FunctionCode R M F D B := ⟨h.total,h.entries,h.single⟩
  have himg := NativeTarski.function_end_image R S M N e hf
  refine ⟨himg.total,himg.entries,himg.single,?_⟩
  intro x y z ex ey
  obtain ⟨a,c,ha,hc,hx⟩ := NativeTarski.edge_end_lifts R S M N e ex
  obtain ⟨b,k,hb,hk,hy⟩ := NativeTarski.edge_end_lifts R S M N e ey
  have hck := e.map.injective (hc.trans hk.symm)
  have hab := h.one a b c hx (hck.symm ▸ hy)
  exact ha.symm.trans ((congrArg e.map hab).trans hb)

theorem coded_bijection_end_image {D B F : A} (h : CodedBijection R M D B F) :
    CodedBijection S N (e.map D) (e.map B) (e.map F) := by
  refine ⟨coded_injection_end_image R M S N e h.toCodedInjection,?_⟩
  intro y hy
  obtain ⟨a,ha,rfl⟩ := e.lift_member B y hy
  obtain ⟨i,hi,he⟩ := h.onto a ha
  exact ⟨e.map i,(e.mem_iff _ _).2 hi,(e.edge_iff R S M N _ _ _).2 he⟩

/-- An infinite support bucket in the ordinary extension has an
internal countably infinite subset in the symmetric model, provided
that the latter owns a partial ordinal enumeration of the bucket.
"Not finite" is a statement about the ordinary model's own ω. -/
theorem ordinal_bucket_omega_injection {D F B : A}
    (hω : e.map (InternalOmega.omega R M)=InternalOmega.omega S N)
    (hD : CodedOrdinal R D)
    (single : ∀ i x y, ordEdge R M F i x → ordEdge R M F i y → x=y)
    (onto : ∀ x, R x B → ∃ i, R i D ∧ ordEdge R M F i x)
    (notFinite : ∀ k, S k (InternalOmega.omega S N) →
      ¬∃ G, CodedBijection S N k (e.map B) G) :
    ∃ f, CodedInjection R M (InternalOmega.omega R M) B f := by
  obtain ⟨β,G,hβ,_,hG⟩ := ordinal_bijection_of_partial_cover R M hD single onto
  have ne : ¬ R β (InternalOmega.omega R M) := by
    intro h
    have hm : S (e.map β) (InternalOmega.omega S N) := hω ▸ (e.mem_iff _ _).2 h
    exact notFinite _ hm ⟨e.map G,coded_bijection_end_image R M S N e hG⟩
  have subω : sub R (InternalOmega.omega R M) β :=
    CodedOrdinal.sub_of_not_mem R M (NativeTarski.coded_omega R M) hβ ne
  obtain ⟨F₀,hF₀⟩ := coded_inclusion R M subω
  exact coded_compose R M hF₀ hG.toCodedInjection

#print axioms ordinal_bucket_omega_injection
end KaragilaYuan.SyntacticForcingModel.InternalZF
