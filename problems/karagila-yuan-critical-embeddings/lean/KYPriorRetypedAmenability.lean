import KYPriorOwnedAmenability
import KYPriorRetypedTransportTable

/-! Same-W amenability for existing paired transport over a retyped prior
membership carrier, without introducing a second ground ultrapower. -/
set_option quotPrecheck false
namespace KYGroundModel.ForcingTransfer.RelativeSeed

open Set GroundDischarge GroundHS GroundOrbit
open KYGroundModel.PriorImageGraph KYGroundModel.PriorTailSlice
open UniformSupportChoice.ActualNameBridge (acceptable)
open KaragilaYuan.GroundUltrapower.Actual.PosetPresentation (OrdinaryGeneric actualWSet)
open KYForcingNames.Atomic
open KYGroundModel.ActualPriorGroundCollapse
open KYGroundModel.PriorEastonPresentation (retype)
open KYGroundModel.PriorGroundUltrapower (GroundWellOrdering)
open KYGroundModel.UltrapowerSentence (NormalOn)
open KYForcingNames
open KaragilaYuan.InternalLos
open KYFinalRank (ωSet)
open scoped Classical
universe u v w
variable {P R Q : Type u} {G : Type v} {L : Type w}
variable [Preorder P] [Preorder R] [Group G] [Group L] [MulAction G P] [MulAction L (P × R)]
variable {A : Presentation P G} {B : Presentation (P × R) L}
variable {C : CodedGround Q} {M : GroundModelZF C} {K Ω m : GroundType C}
variable (AC : GroundWellOrdering C)
variable (hΩ : Ω.val = ωSet) (hΩK : Ω.val ∈ K.val) (hm : NormalOn C K m)
variable (T : Transport A B) (hA : A.carrier = C.ground)
variable (hMap : ∀ a : A.Object,
  (T.map a).val = (relativeJ (M:=M) AC hΩ hΩK hm (retype hA a)).val)

local notation "j₀" => relativeJ (M:=M) AC hΩ hΩK hm

include hMap in
set_option maxHeartbeats 1050000 in
/-- The source owns the single actual tail-sliced image graph name, plus
the exact sliced name-code witnesses for every source descendant. The only
tail-code input is the independently source-owned projection graph. -/
theorem prior_imageGraph_and_slicedCodes_retyped
    (H : Set R) (projection root : A.Object) (top : P)
    (projectionFunc : Functional projection.val)
    (projectionExact : ∀ q p, ZFSet.pair (B.enc q) p ∈ projection.val ↔
      q.2 ∈ H ∧ p = A.enc q.1)
    {τ : Name P} (hRoot : A.codeGround.decode root.val = some τ) :
    ∃ graph D S : A.Object,
      A.codeGround.decode graph.val = some (FirstOrder.imageGraphName top
        (fun x => Name.tailSlice H (T.nameImage x)) τ) ∧
      (∀ a : A.Object, a.val ∈ D.val ↔ CodeReach A.codeGround root.val a.val) ∧
      (∀ a : A.Object, a.val ∈ D.val → ∃! s : A.Object, ZFSet.pair a.val s.val ∈ S.val) ∧
      (∀ a s : A.Object, ∀ x : Name P, A.codeGround.decode a.val = some x →
        ZFSet.pair a.val s.val ∈ S.val →
        A.codeGround.decode s.val = some (Name.tailSlice H (T.nameImage x))) := by
  let C := A.codeGround
  let D₀ := Transport.checkRootCoding A
  have NJ : PowerNames.NoJunk C := CanonicalDecoder.codedGround_noJunk A.enc A.injective A.carrier A.transitive
  obtain ⟨D,J,hD,hJ,hCodes⟩ := prior_exactNameCodeImageTable_retyped AC hΩ hΩK hm T hA hMap root hRoot
  have Jtotal (a : A.Object) (ha : a.val ∈ D.val) :
      ∃ b : A.Object, ZFSet.pair a.val b.val ∈ J.val := by
    obtain ⟨b,_,_,_,hb,_⟩ := hCodes a ha
    exact ⟨b,hb⟩
  have Junique (a b b' : A.Object) (hb : ZFSet.pair a.val b.val ∈ J.val)
      (hb' : ZFSet.pair a.val b'.val ∈ J.val) : b = b' :=
    Subtype.ext (((hJ a b).1 hb).2.trans ((hJ a b').1 hb').2.symm)
  obtain ⟨S,hS,htot,huniq⟩ := composeSliceTable C A.model D J projection projectionFunc Jtotal Junique
  let lift (x : Name P) := Name.tailSlice H (T.nameImage x)
  have hproj (q : P × R) (p : ZFSet.{u}) :
      ZFSet.pair (B.enc q) p ∈ projection.val ↔ (id q).2 ∈ H ∧ p = C.condCode (id q).1 :=
    projectionExact q p
  have hdec (a s : A.Object) (x : Name P) (ha : C.decode a.val = some x)
      (hs : ZFSet.pair a.val s.val ∈ S.val) : C.decode s.val = some (lift x) := by
    obtain ⟨aD,b,hb,hvalue⟩ := (hS a s).1 hs
    obtain ⟨b',x',hx',_,hb',hdec'⟩ := hCodes a aD
    have eqb := Junique a b' b hb' hb
    have eqx : x'=x := Option.some.inj (hx'.symm.trans ha)
    subst b'
    subst x'
    have h := value_decode C B.enc B.injective id H D₀ hproj hdec' hvalue
    simpa only [conditional,Name.relabel_id,lift] using h
  have hSlice : SliceTable C D S lift := ⟨htot,huniq,hdec⟩
  have hInside (p : P) (a : A.Object) (ha : ZFSet.pair (C.condCode p) a.val ∈ root.val) :
      a.val ∈ D.val :=
    (hD a).2 (Relation.ReflTransGen.single ⟨p,ha⟩)
  obtain ⟨graph,hGraph,_⟩ := imageGraphName_owned C A.model D₀ NJ D S root τ hRoot top lift hSlice hInside
  refine ⟨graph,D,S,hGraph,hD,?_,hdec⟩
  intro a ha
  obtain ⟨s,hs⟩ := htot a ha
  exact ⟨s,hs,fun t ht => huniq a t s ht hs⟩


variable (ι : G →* L)
variable (r₁ : R)
variable (factorCode : ∀ p, (T.map (A.condition p)).val = B.enc (p,r₁))
variable (F : Set P) (J : Set R) (hr : r₁ ∈ J)
variable (gF : OrdinaryGeneric A F) (gFJ : OrdinaryGeneric B (F ×ˢ J))

include hMap in
set_option maxHeartbeats 1050000 in
theorem prior_amenable_from_owned_projection_retyped
    (projection : A.Object) (projectionFunc : Functional projection.val)
    (projectionExact : ∀ q p, ZFSet.pair (B.enc q) p ∈ projection.val ↔ q.2 ∈ J ∧ p = A.enc q.1)
    (top : P) (ht : top ∈ F) (hTop : ∀ g : G, g • top = top) (hChain : Antitone A.chain)
    (hCode : ∀ g : G, (T.map (A.context.supports.groupCode g)) = B.context.supports.groupCode (ι g))
    (hAct : ∀ g : G, ∀ a : P × R, ι g • a = (g • a.1,a.2))
    (hStage : ∀ n (g : G), g ∈ A.chain n → ι g ∈ B.chain n) :
    Amenable T r₁ factorCode F J hr gF gFJ := by
  intro a
  let d := pairedLiftData T r₁ factorCode F J hr gF gFJ
  obtain ⟨τ,hτ,hval⟩ := (inW_iff_image A.codeGround.arena (Generated A.chain) F a.val).1 a.property
  obtain ⟨code,hcode,hDec⟩ := hτ.1
  let root : A.Object := ⟨code,hcode⟩
  obtain ⟨graph,_,_,hgraph,_,_,_⟩ := prior_imageGraph_and_slicedCodes_retyped AC hΩ hΩK hm T hA hMap
    J projection root top projectionFunc projectionExact hDec
  let slice (x : Name P) := Name.tailSlice J (T.nameImage x)
  have hAdm : A.codeGround.arena.admits (FirstOrder.imageGraphName top slice τ) :=
    ⟨graph.val,graph.property,hgraph⟩
  obtain ⟨g,hg,hG⟩ := FirstOrder.amenableOnDomain d A.codeGround.arena A.chain
    hChain rfl top ht hTop slice (fun _ => rfl)
    (prior_slicedImage_smul T ι J hCode hAct)
    (fun x hx => prior_slicedImage_hs T ι J hAct hStage hx)
    τ hτ hAdm
  refine ⟨⟨g,hg⟩,fun z => (hG z).trans ?_⟩
  change (∃ x : FirstOrder.values A.Pool F, x.val ∈ Name.val F τ ∧
      z = ZFSet.pair x.val (d.elementaryLift x).val) ↔
    ∃ x : actualWSet A F, x.val ∈ a.val ∧ z = ZFSet.pair x.val
      (pairedLift T r₁ factorCode F J hr gF gFJ x).val
  rw [hval]
  constructor
  · rintro ⟨x,hx,he⟩
    let y : actualWSet A F := ⟨x.val,
      (inW_iff_image A.codeGround.arena (Generated A.chain) F x.val).2 x.property⟩
    exact ⟨y,hx,he⟩
  · rintro ⟨x,hx,he⟩
    let y : FirstOrder.values A.Pool F := ⟨x.val,
      (inW_iff_image A.codeGround.arena (Generated A.chain) F x.val).1 x.property⟩
    exact ⟨y,hx,he⟩


#print axioms prior_imageGraph_and_slicedCodes_retyped
#print axioms prior_amenable_from_owned_projection_retyped
end KYGroundModel.ForcingTransfer.RelativeSeed
