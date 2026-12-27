import KYPriorImageGraph
import KYPriorSliceValue
import KYPriorNameTransportTable

/-! Compose the actual prior-owned bounded name-image table with the
internal recursion query for tail slicing. One Replacement forms the
whole actual sliced-code table, not a family of external witnesses. -/
namespace KYGroundModel.PriorImageGraph
open KYForcingNames GroundDischarge GroundHS GroundOrbit PriorTailSlice
open KaragilaYuan.InternalLos
open scoped Classical
universe u
variable {P : Type u} (C : CodedGround P) (M : GroundModelZF C)
local notation "T" => GroundType C

/-- Output row, source code, image table, partial condition projection. -/
def composeOut : Formula 4 :=
  .ex (.ex ((pairMemAt 4 3 1).and ((valueAt 5 1 0).and (pairAt 2 3 0))))

include M in
theorem realize_composeOut (z a J L : T) :
    realize GroundMem composeOut (vec4 z a J L) ↔
      ∃ b s : T, ZFSet.pair a.val b.val ∈ J.val ∧
        Value C L b s ∧ z.val = ZFSet.pair a.val s.val := by
  simp only [composeOut,realize,realize_pairMemAt C M,realize_valueAt C M,ground_realize_pairAt C M]
  rfl

include M in
set_option maxHeartbeats 850000 in
theorem composeSliceTable (D J L : T) (hFunc : Functional L.val)
    (Jtotal : ∀ a : T, a.val ∈ D.val → ∃ b : T, ZFSet.pair a.val b.val ∈ J.val)
    (Junique : ∀ a b b' : T, ZFSet.pair a.val b.val ∈ J.val →
      ZFSet.pair a.val b'.val ∈ J.val → b = b') :
    ∃ S : T,
      (∀ a s : T, ZFSet.pair a.val s.val ∈ S.val ↔
        a.val ∈ D.val ∧ ∃ b : T, ZFSet.pair a.val b.val ∈ J.val ∧ Value C L b s) ∧
      (∀ a : T, a.val ∈ D.val → ∃ s : T, ZFSet.pair a.val s.val ∈ S.val) ∧
      (∀ a s t : T, ZFSet.pair a.val s.val ∈ S.val → ZFSet.pair a.val t.val ∈ S.val → s=t) := by
  let env := vec2 J L
  let row (a s : T) : T := ⟨_,rawPair_ground C M a.property s.property⟩
  have total (a : T) (ha : a.val ∈ D.val) :
      ∃ r : T, realize GroundMem composeOut (extend r (extend a env)) ∧
        ∀ r' : T, realize GroundMem composeOut (extend r' (extend a env)) → r'=r := by
    obtain ⟨b,hb⟩ := Jtotal a ha
    obtain ⟨s,hs,_⟩ := exists_unique_value C M L b hFunc
    refine ⟨row a s,(realize_composeOut C M _ _ _ _).2 ⟨b,s,hb,hs,rfl⟩,?_⟩
    intro r hr
    obtain ⟨b',s',hb',hs',he⟩ := (realize_composeOut C M r a J L).1 hr
    have eq := Junique a b' b hb' hb
    subst b'
    have es := value_unique C hs' hs
    subst s'
    exact Subtype.ext he
  obtain ⟨S,hS,hMem⟩ := replace_ground_range C M D composeOut env total
  let S' : T := ⟨S,hS⟩
  have exactS (a s : T) : ZFSet.pair a.val s.val ∈ S'.val ↔
      a.val ∈ D.val ∧ ∃ b : T, ZFSet.pair a.val b.val ∈ J.val ∧ Value C L b s := by
    constructor
    · intro h
      obtain ⟨a',ha',hr⟩ := (hMem (row a s)).1 h
      obtain ⟨b,s',hb,hs,he⟩ := (realize_composeOut C M _ _ _ _).1 hr
      obtain ⟨ha,hs'⟩ := ZFSet.pair_inj.1 he
      have ea : a=a' := Subtype.ext ha
      have es : s=s' := Subtype.ext hs'
      subst a'
      subst s'
      exact ⟨ha',b,hb,hs⟩
    · rintro ⟨ha,b,hb,hs⟩
      exact (hMem (row a s)).2 ⟨a,ha,(realize_composeOut C M _ _ _ _).2 ⟨b,s,hb,hs,rfl⟩⟩
  refine ⟨S',exactS,?_,?_⟩
  · intro a ha
    obtain ⟨b,hb⟩ := Jtotal a ha
    obtain ⟨s,hs,_⟩ := exists_unique_value C M L b hFunc
    exact ⟨s,(exactS a s).2 ⟨ha,b,hb,hs⟩⟩
  · intro a s t hs ht
    obtain ⟨_,b,hb,hvs⟩ := (exactS a s).1 hs
    obtain ⟨_,b',hb',hvt⟩ := (exactS a t).1 ht
    have he := Junique a b' b hb' hb
    subst b'
    exact value_unique C hvs hvt

#print axioms composeSliceTable
end KYGroundModel.PriorImageGraph

namespace KYGroundModel.ForcingTransfer.RelativeSeed
open Set GroundDischarge GroundHS GroundOrbit
open KYGroundModel.ActualPriorGroundCollapse
open KYGroundModel.PriorGroundUltrapower (GroundWellOrdering)
open KYGroundModel.UltrapowerSentence (NormalOn)
open KYForcingNames
open KYGroundModel.PriorImageGraph KYGroundModel.PriorTailSlice
open KaragilaYuan.InternalLos
open KYFinalRank (ωSet)
open scoped Classical
universe u v w
variable {P R : Type u} {G : Type v} {L : Type w}
variable [Preorder P] [Preorder R] [Group G] [Group L] [MulAction G P] [MulAction L (P × R)]
variable {A : Presentation P G} {B : Presentation (P × R) L}
variable {K Ω m : A.Object}
variable (AC : GroundWellOrdering A.codeGround)
variable (hΩ : Ω.val = ωSet) (hΩK : Ω.val ∈ K.val) (hm : NormalOn A.codeGround K m)
variable (targetCarrier : B.carrier = Set.range (collapse (M:=A.model) AC hΩ hΩK hm))
variable (params : ∀ i, (relativeJ (M:=A.model) AC hΩ hΩK hm (A.parameters i)).val = (B.parameters i).val)
local notation "T₀" => ofPriorCollapse AC hΩ hΩK hm targetCarrier params

set_option maxHeartbeats 1050000 in
/-- The source owns the single actual tail-sliced image graph name, plus
the exact sliced name-code witnesses for every source descendant. The only
tail-code input is the independently source-owned projection graph. -/
theorem prior_imageGraph_and_slicedCodes
    (H : Set R) (projection root : A.Object) (top : P)
    (projectionFunc : Functional projection.val)
    (projectionExact : ∀ q p, ZFSet.pair (B.enc q) p ∈ projection.val ↔
      q.2 ∈ H ∧ p = A.enc q.1)
    {τ : Name P} (hRoot : A.codeGround.decode root.val = some τ) :
    ∃ graph D S : A.Object,
      A.codeGround.decode graph.val = some (FirstOrder.imageGraphName top
        (fun x => Name.tailSlice H ((T₀).nameImage x)) τ) ∧
      (∀ a : A.Object, a.val ∈ D.val ↔ CodeReach A.codeGround root.val a.val) ∧
      (∀ a : A.Object, a.val ∈ D.val → ∃! s : A.Object, ZFSet.pair a.val s.val ∈ S.val) ∧
      (∀ a s : A.Object, ∀ x : Name P, A.codeGround.decode a.val = some x →
        ZFSet.pair a.val s.val ∈ S.val →
        A.codeGround.decode s.val = some (Name.tailSlice H ((T₀).nameImage x))) := by
  let C := A.codeGround
  let D₀ := Transport.checkRootCoding A
  have NJ : PowerNames.NoJunk C := CanonicalDecoder.codedGround_noJunk A.enc A.injective A.carrier A.transitive
  obtain ⟨D,J,hD,hJ,hCodes⟩ := prior_exactNameCodeImageTable AC hΩ hΩK hm targetCarrier params root hRoot
  have Jtotal (a : A.Object) (ha : a.val ∈ D.val) :
      ∃ b : A.Object, ZFSet.pair a.val b.val ∈ J.val := by
    obtain ⟨b,_,_,_,hb,_⟩ := hCodes a ha
    exact ⟨b,hb⟩
  have Junique (a b b' : A.Object) (hb : ZFSet.pair a.val b.val ∈ J.val)
      (hb' : ZFSet.pair a.val b'.val ∈ J.val) : b = b' :=
    Subtype.ext (((hJ a b).1 hb).2.trans ((hJ a b').1 hb').2.symm)
  obtain ⟨S,hS,htot,huniq⟩ := composeSliceTable C A.model D J projection projectionFunc Jtotal Junique
  let lift (x : Name P) := Name.tailSlice H ((T₀).nameImage x)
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

#print axioms prior_imageGraph_and_slicedCodes
end KYGroundModel.ForcingTransfer.RelativeSeed
