import KYActualSymmetricModels
import KYHeadGeneric
import KYGroundCheckNames
import KYGroundRank

/-! Ordinary forcing genericity over an actual proper prior ground.
Literal ground-coded dense sets, not all ambient subsets, are
transported through the precise order isomorphism. -/
namespace KYGroundModel.PriorGenericTransport

open Set
open GroundDischarge GroundHS GroundForcing ForcingTransfer GroundAtomic
open KaragilaYuan.InternalLos
open KaragilaYuan.HeadGeneric (ForcingCarrier TransitiveCarrier InternalDenseBelow decodeDense)
open KaragilaYuan.Tail (IsForcingFilter)
open KaragilaYuan.GroundUltrapower.Actual.PosetPresentation
open scoped Classical

universe u v w

section LiteralGraph
variable {P Q : Type u} [Preorder P] [Preorder Q]

/-- Slot order: source condition, target dense-set code, target
condition set, literal map graph. Bounds exclude any junk in the
dense-set trace code. -/
def pullbackDenseF : Formula 4 :=
  .ex ((Formula.mem 0 2).and ((Formula.mem 0 3).and (pairMemAt 4 1 0)))

/-- The pullback of an actual target trace along a ground-owned
literal map is itself a ground trace, by one genuine Separation.
Neither ground is assumed to contain all ambient subsets. -/
theorem ground_trace_preimage
    (C : CodedGround P) (D : CodedGround Q)
    (M : GroundModelZF C) (groundSub : D.ground ⊆ C.ground)
    (enc : P → ZFSet.{u}) (enc' : Q → ZFSet.{u})
    (pc : PosetCodes C enc) (qc : PosetCodes D enc')
    (e : P → Q) (g : GroundType C)
    (hg : ∀ p q, ZFSet.pair (enc p) (enc' q) ∈ g.val ↔ e p = q)
    {E : Set Q} (hE : E ∈ GroundConditionSets D enc') :
    e ⁻¹' E ∈ GroundConditionSets C enc := by
  obtain ⟨d,hd,codeE⟩ := hE
  let codeD : GroundType C := ⟨d,groundSub hd⟩
  let codeQ : GroundType C := ⟨qc.conditions.val,groundSub qc.conditions.property⟩
  refine groundConditionSets_of_formula C M enc pc _ pullbackDenseF ![codeD,codeQ,g] ?_
  intro p
  simp only [pullbackDenseF,realize,realize_pairMemAt C M]
  change (∃ y : GroundType C, y.val ∈ d ∧ y.val ∈ qc.conditions.val ∧
    ZFSet.pair (enc p) y.val ∈ g.val) ↔ e p ∈ E
  constructor
  · rintro ⟨y,hy,hQ,hG⟩
    obtain ⟨q,hq⟩ := qc.exactCode y.val hQ
    have he := (hg p q).mp (hq.symm ▸ hG)
    exact he.symm ▸ (codeE q).mp (hq.symm ▸ hy)
  · intro hp
    let q := e p
    have hq : enc' q ∈ qc.conditions.val := qc.complete q
    let y : GroundType C := ⟨enc' q,groundSub (D.transitive hq qc.conditions.property)⟩
    exact ⟨y,(codeE q).mpr hp,hq,(hg p q).mpr rfl⟩

end LiteralGraph

section Ordinary
variable {P Q : Type u} {G : Type v} {H : Type w}
    [Preorder P] [Preorder Q] [Group G] [Group H] [MulAction G P] [MulAction H Q]
    {A : Presentation P G} {B : Presentation Q H}

/-- Transport exact ordinary genericity when the literal order
isomorphism pulls target ground traces to source ground traces. -/
theorem ordinaryGeneric_image (e : P ≃o Q) {F : Set P}
    (hF : OrdinaryGeneric A F)
    (pull : ∀ E ∈ GroundConditionSets B.codeGround B.enc,
      e ⁻¹' E ∈ GroundConditionSets A.codeGround A.enc) :
    OrdinaryGeneric B (e '' F) where
  nonempty := hF.nonempty.image e
  up := by
    rintro _ q ⟨p,hp,rfl⟩ hq
    refine ⟨e.symm q,hF.up hp ?_,e.apply_symm_apply q⟩
    exact e.le_iff_le.mp ((e.apply_symm_apply q).symm ▸ hq)
  directed := by
    rintro _ _ ⟨p,hp,rfl⟩ ⟨q,hq,rfl⟩
    obtain ⟨r,hr,hrp,hrq⟩ := hF.directed hp hq
    exact ⟨e r,⟨r,hr,rfl⟩,e.le_iff_le.mpr hrp,e.le_iff_le.mpr hrq⟩
  meet := by
    intro E hE dense
    have hd (p : P) : ∃ r ≤ p, r ∈ e ⁻¹' E := by
      obtain ⟨q,hq,hE'⟩ := dense (e p)
      refine ⟨e.symm q,e.le_iff_le.mp ((e.apply_symm_apply q).symm ▸ hq),?_⟩
      change e (e.symm q) ∈ E
      simpa only [e.apply_symm_apply] using hE'
    obtain ⟨p,hp,hE'⟩ := hF.meet (e ⁻¹' E) (pull E hE) hd
    exact ⟨e p,⟨p,hp,rfl⟩,hE'⟩

/-- The abstract trace-pullback premise has a concrete ground-set
sufficient condition, useful when a product has a new literal code. -/
theorem ordinaryGeneric_image_of_ground_graph (e : P ≃o Q) {F : Set P}
    (hF : OrdinaryGeneric A F) (groundSub : B.carrier ⊆ A.carrier)
    (graph : A.Object)
    (exactGraph : ∀ p q, ZFSet.pair (A.enc p) (B.enc q) ∈ graph.val ↔ e p = q) :
    OrdinaryGeneric B (e '' F) :=
  ordinaryGeneric_image e hF (fun _ hE =>
    ground_trace_preimage A.codeGround B.codeGround A.model groundSub A.enc B.enc
      A.context.poset B.context.poset e graph exactGraph hE)

/-- If the order isomorphism preserves literal condition codes, the
same actual dense code works on both sides and no graph code is needed. -/
theorem ordinaryGeneric_image_of_literal (e : P ≃o Q) {F : Set P}
    (hF : OrdinaryGeneric A F) (groundSub : B.carrier ⊆ A.carrier)
    (literal : ∀ p, B.enc (e p) = A.enc p) : OrdinaryGeneric B (e '' F) := by
  refine ordinaryGeneric_image e hF (fun E hE => ?_)
  obtain ⟨d,hd,codeE⟩ := hE
  exact ⟨d,groundSub hd,fun p => (literal p) ▸ codeE (e p)⟩

end Ordinary

section Head
variable {P : Type u} {G : Type v} [Preorder P] [Group G] [MulAction G P]
    (A : Presentation P G)
variable {M Q : ZFSet.{u}} [Preorder (ForcingCarrier Q)]

/-- Consume a supplied filter over the actual set-coded transitive
ground and the *literal* head order. Its bounded internal dense
codes give all ordinary-generic obligations of the exact canonical
symmetric forcing presentation after reindexing. -/
theorem ordinaryGeneric_of_literal_head
    (e : ForcingCarrier Q ≃o P) (carrier : A.carrier = (M : Set ZFSet.{u}))
    (literal : ∀ p, A.enc (e p) = p.val)
    (hTrans : TransitiveCarrier M) (hQ : Q ∈ M)
    (p₀ : ForcingCarrier Q) (F : Set (ForcingCarrier Q))
    (hF : IsForcingFilter F) (hp₀ : p₀ ∈ F)
    (meet : ∀ d ∈ M, InternalDenseBelow M p₀ d → (F ∩ decodeDense d).Nonempty) :
    OrdinaryGeneric A (e '' F) where
  nonempty := ⟨e p₀,p₀,hp₀,rfl⟩
  up := by
    rintro _ q ⟨p,hp,rfl⟩ hq
    refine ⟨e.symm q,hF.upward hp ?_,e.apply_symm_apply q⟩
    exact e.le_iff_le.mp ((e.apply_symm_apply q).symm ▸ hq)
  directed := by
    rintro _ _ ⟨p,hp,rfl⟩ ⟨q,hq,rfl⟩
    obtain ⟨r,hr,hrp,hrq⟩ := hF.directed hp hq
    exact ⟨e r,⟨r,hr,rfl⟩,e.le_iff_le.mpr hrp,e.le_iff_le.mpr hrq⟩
  meet := by
    intro E hE dense
    obtain ⟨d,hd,codeE⟩ := hE
    have hdM : d ∈ M := by
      change d ∈ A.carrier at hd
      change d ∈ (M : Set ZFSet.{u})
      rw [← carrier]
      exact hd
    have dd : InternalDenseBelow M p₀ d := by
      intro p _ _
      obtain ⟨q,hq,he⟩ := dense (e p)
      let r := e.symm q
      have hEr : e r ∈ E := (e.apply_symm_apply q).symm ▸ he
      refine ⟨r,hTrans hQ r.property,(literal r) ▸ (codeE (e r)).mpr hEr,?_⟩
      exact e.le_iff_le.mp ((e.apply_symm_apply q).symm ▸ hq)
    obtain ⟨r,hr,hD⟩ := meet d hdM dd
    exact ⟨e r,⟨r,hr,rfl⟩,(codeE (e r)).mp ((literal r).symm ▸ hD)⟩

/-- A proper prior ground suffices for the exact symmetric W to model
ZF once its literal support/group conditions and head generic are
available. No ambient-ground identifications are used. -/
theorem prior_W_modelOfZF [Small.{u} G] {F : Set P} (gF : OrdinaryGeneric A F)
    (top : P) (hTop : ∀ p, p ≤ top)
    (hChain : Antitone A.chain) (hNormal : ∀ n, (A.chain n).Normal)
    (hOrder : ∀ (g : G) (p q : P), g • p ≤ g • q ↔ p ≤ q)
    (hFix : ∀ g : G, g • top = top) :
    ZFSyntax.WModelOfZF (WMem (V := A.codeGround.arena) (S := Generated A.chain) (F := F)) := by
  obtain ⟨p,hp⟩ := gF.nonempty
  exact fully_concrete_W_modelOfZF A.enc A.injective A.carrier A.transitive A.model
    A.chain A.context F top hChain hNormal hOrder hFix (gF.up hp (hTop p)) gF.up gF.directed gF.meet

/-- Every prior-ground set has its literal recursively coded check name
in the actual admitted HS pool and evaluates to that very set in W.
This is not blanket ambient check-name admission. -/
theorem prior_ground_subset_actualW {F : Set P} (gF : OrdinaryGeneric A F)
    (top : P) (hTop : ∀ p, p ≤ top) (hFix : ∀ g : G, g • top = top) :
    A.carrier ⊆ actualWSet A F := by
  obtain ⟨p,hp⟩ := gF.nonempty
  have htop := gF.up hp (hTop p)
  let D := A.context.poset
  let coding := CanonicalDecoder.rootCoding A.enc A.injective A.carrier A.transitive
    D.conditions.val D.conditions.property D.complete
  intro x hx
  have hCheck : A.codeGround.arena.admits (KYForcingNames.Name.check top x) :=
    GroundCheck.arbitrary_checkName_admitted A.codeGround A.model coding top hx
  exact of_admitted_check A.codeGround.arena A.chain F top hFix htop x hCheck

/-- The actual symmetric extension over a proper prior ground has
exactly the ordinals of that ground. No ambient ordinal admission is
postulated. -/
theorem prior_W_ordinal_iff {F : Set P} (gF : OrdinaryGeneric A F)
    (top : P) (hTop : ∀ p, p ≤ top) (hFix : ∀ g : G, g • top = top)
    {x : ZFSet.{u}} (ho : x.IsOrdinal) :
    x ∈ actualWSet A F ↔ x ∈ A.carrier :=
  ⟨fun hx => GroundRank.ordinal_in_ground_of_groundZF A.codeGround A.model (Generated A.chain) F x hx ho,
    fun hx => prior_ground_subset_actualW A gF top hTop hFix hx⟩

end Head

#print axioms ground_trace_preimage
#print axioms ordinaryGeneric_image_of_ground_graph
#print axioms ordinaryGeneric_of_literal_head
#print axioms prior_W_modelOfZF
#print axioms prior_W_ordinal_iff
end KYGroundModel.PriorGenericTransport
