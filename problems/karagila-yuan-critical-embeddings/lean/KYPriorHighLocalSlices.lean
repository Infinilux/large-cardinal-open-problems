import KYPriorHighFamilySupport
import KYPriorInternalInjection

set_option maxHeartbeats 1300000
set_option Elab.async false

/-! Actual local slice graphs of the same internal high family; the only
remaining size assertion is that internally indexed unions of small sets
are small below the relevant successor cardinal. -/
namespace KYGroundModel.PriorHighFamily

open GroundDischarge GroundHS GroundOrbit
open KaragilaYuan.InternalLos
open KYGroundModel.UltrapowerSentence
open KYGroundModel.CriticalSentenceParts (GraphFunction)
open KYGroundModel.PriorEastonConditions
open KYGroundModel.PriorInternalInjection (Injection)
open KYGroundModel.PriorEastonTransport (exact_set_unique)
open KYGroundModel.WBaseClosure (modelSep)
open scoped Classical

universe u
variable {P : Type u} (C : CodedGround P) (M : GroundModelZF C)
local notation "T" => GroundType C

def Slice (a p D : T) : Prop :=
  ∀ z : T, z.val ∈ D.val ↔ z.val ∈ p.val ∧ ∃ t : T, z.val = ZFSet.pair a.val t.val

def stageEntry (a : T) (z : ZFSet.{u}) : Prop :=
  ∃ t : ZFSet.{u}, z = ZFSet.pair a.val t

private def sliceGraphEntryF : Formula 4 :=
  .ex (.ex ((pairAt 2 1 0).and
    (boundedEx 5 ((pairMemAt 4 2 0).and (coordSliceAt 0 5 1)))))

include M in
private theorem realize_sliceGraphEntryF (z F a Q i D : T)
    (hz : z.val = ZFSet.pair i.val D.val) :
    realize GroundMem sliceGraphEntryF (extend z ![F,a,Q]) ↔
      ∃ p : T, p.val ∈ Q.val ∧ ZFSet.pair i.val p.val ∈ F.val ∧ Slice C a p D := by
  simp only [sliceGraphEntryF,Slice,realize,ground_realize_pairAt C M,realize_boundedEx C,
    realize_pairMemAt C M,coordSliceAt,realize_traceAt C]
  change (∃ j D' : T, z.val = ZFSet.pair j.val D'.val ∧ ∃ p : T,
    p.val ∈ Q.val ∧ ZFSet.pair j.val p.val ∈ F.val ∧
      ∀ z : T, z.val ∈ D'.val ↔ z.val ∈ p.val ∧ ∃ t : T, z.val = ZFSet.pair a.val t.val) ↔ _
  constructor
  · rintro ⟨j,D',e,h⟩
    obtain ⟨hj,hD⟩ := ZFSet.pair_inj.1 (e.symm.trans hz)
    rwa [show j=i from Subtype.ext hj,show D'=D from Subtype.ext hD] at h
  · exact fun h => ⟨i,D,hz,h⟩

include M in
/-- The actual given sequence of conditions admits the literal graph of
its slices at a fixed ordinal stage. The ambient carrier used for
Separation is α × P_internal(⋃Q). -/
theorem actual_slice_graph (α F Q a : T) (hF : GraphFunction F.val α.val Q.val)
    (hSlice : ∀ p : T, p.val ∈ Q.val → ∃ D : T, Slice C a p D) :
    ∃ G B : T, GraphFunction G.val α.val B.val ∧
      ∀ i D : T, i.val ∈ α.val →
        (ZFSet.pair i.val D.val ∈ G.val ↔
          ∃ p : T, p.val ∈ Q.val ∧ ZFSet.pair i.val p.val ∈ F.val ∧ Slice C a p D) := by
  obtain ⟨v,hv,hV⟩ := internal_power_ground C M (sUnion_ground C M Q.property)
  let B : T := ⟨v,hv⟩
  let bound : T := ⟨ZFSet.prod α.val B.val,prod_ground C M α.property B.property⟩
  obtain ⟨G,hG⟩ := modelSep (n:=3) C M sliceGraphEntryF ![F,a,Q] bound
  have hSub : G.val ⊆ bound.val := fun _ hz => ((hG ⟨_,C.transitive hz G.property⟩).1 hz).1
  have hB (p D : T) (hp : p.val ∈ Q.val) (hD : Slice C a p D) : D.val ∈ B.val := by
    exact (hV D.val).2 ⟨D.property,fun z hz => ZFSet.mem_sUnion.2
      ⟨p.val,hp,((hD ⟨z,C.transitive hz D.property⟩).1 hz).1⟩⟩
  have hRead (i D : T) (hi : i.val ∈ α.val) :
      ZFSet.pair i.val D.val ∈ G.val ↔
        ∃ p : T, p.val ∈ Q.val ∧ ZFSet.pair i.val p.val ∈ F.val ∧ Slice C a p D := by
    constructor
    · intro h
      let z : T := ⟨_,C.transitive h G.property⟩
      exact (realize_sliceGraphEntryF C M z F a Q i D rfl).1 ((hG z).1 h).2
    · rintro ⟨p,hp,he,hD⟩
      have hB' : ZFSet.pair i.val D.val ∈ bound.val := ZFSet.pair_mem_prod.2 ⟨hi,hB p D hp hD⟩
      let z : T := ⟨_,C.transitive hB' bound.property⟩
      exact (hG z).2 ⟨hB',(realize_sliceGraphEntryF C M z F a Q i D rfl).2 ⟨p,hp,he,hD⟩⟩
  refine ⟨G,B,⟨?_,fun z hz => ZFSet.mem_prod.1 (hSub hz),?_⟩,hRead⟩
  · intro i hi
    let i' : T := ⟨i,C.transitive hi α.property⟩
    obtain ⟨p,hp,he⟩ := hF.total i hi
    let p' : T := ⟨p,C.transitive hp Q.property⟩
    obtain ⟨D,hD⟩ := hSlice p' hp
    exact ⟨D.val,hB p' D hp hD,(hRead i' D hi).2 ⟨p',hp,he,hD⟩⟩
  · intro i x y hx hy
    obtain ⟨hi,hxB⟩ := ZFSet.pair_mem_prod.1 (hSub hx)
    have hyB := (ZFSet.pair_mem_prod.1 (hSub hy)).2
    let i' : T := ⟨i,C.transitive hi α.property⟩
    let x' : T := ⟨x,C.transitive hxB B.property⟩
    let y' : T := ⟨y,C.transitive hyB B.property⟩
    obtain ⟨p,_,hxF,hxD⟩ := (hRead i' x' hi).1 hx
    obtain ⟨q,_,hyF,hyD⟩ := (hRead i' y' hi).1 hy
    have e : p=q := Subtype.ext (hF.single _ _ _ hxF hyF)
    have hyD' : Slice C a p y' := e.symm ▸ hyD
    have e' : x'=y' := exact_set_unique C (fun z => (hxD z).trans (hyD' z).symm)
    exact congrArg Subtype.val e'

def InternallySmall (D b : T) : Prop :=
  ∃ β I : T, β.val ∈ b.val ∧ Injection C I D β

/-- Pure internal cardinal obligation, separated from all forcing and
ambient cardinalities: actual α-indexed families with entries of
size below b have an actual union injection of size below b. -/
def InternalSmallUnion (α b : T) : Prop :=
  ∀ F B E : T, GraphFunction F.val α.val B.val →
    (∀ i D : T, i.val ∈ α.val → D.val ∈ B.val → ZFSet.pair i.val D.val ∈ F.val →
      InternallySmall C D b) →
    (∀ z : ZFSet.{u}, z ∈ E.val ↔ UnionRows C α F B z) →
    InternallySmall C E b

include M in
theorem actual_slice_union_small
    {α F Q r a b A W L Bit R K : T}
    (hF : GraphFunction F.val α.val Q.val)
    (hQ : ∀ p : T, p.val ∈ Q.val → Condition C p A W L Bit R)
    (hL : GraphFunction L.val A.val K.val)
    (hr : ∀ z : ZFSet.{u}, z ∈ r.val ↔ UnionRows C α F Q z)
    (ha : a.val ∈ A.val) (hb : ZFSet.pair a.val b.val ∈ L.val)
    (hSmall : InternalSmallUnion C α b) :
    ∃ D : T, Slice C a r D ∧ InternallySmall C D b := by
  obtain ⟨G,B,hG,hRead⟩ := actual_slice_graph C M α F Q a hF (by
    intro p hp
    obtain ⟨_,D,_,_,_,_,hD,_,_⟩ := (hQ p hp).size a ha
    exact ⟨D,hD⟩)
  obtain ⟨E,hE⟩ := actual_union C M α G B
  have hES : Slice C a r E := by
    intro z
    constructor
    · intro hze
      obtain ⟨i,D,hi,_,hg,hzD⟩ := (hE z.val).1 hze
      obtain ⟨p,hp,hpF,hs⟩ := (hRead i D hi).1 hg
      obtain ⟨hzp,hzStage⟩ := (hs z).1 hzD
      exact ⟨(hr z.val).2 ⟨i,p,hi,hp,hpF,hzp⟩,hzStage⟩
    · rintro ⟨hzr,hzStage⟩
      obtain ⟨i,p,hi,hp,hpF,hzp⟩ := (hr z.val).1 hzr
      obtain ⟨d,hd,hig⟩ := hG.total i.val hi
      let D : T := ⟨d,C.transitive hd B.property⟩
      obtain ⟨q,hq,hqF,hs⟩ := (hRead i D hi).1 hig
      have e : q=p := Subtype.ext (hF.single _ _ _ hqF hpF)
      have h : z.val ∈ q.val := e.symm ▸ hzp
      exact (hE z.val).2 ⟨i,D,hi,hd,hig,(hs z).2 ⟨h,hzStage⟩⟩
  refine ⟨E,hES,hSmall G B E hG ?_ hE⟩
  intro i D hi _ h
  obtain ⟨p,hp,_,hs⟩ := (hRead i D hi).1 h
  obtain ⟨b',D',I,β,hβ,hL',hD',hI,hInj⟩ := (hQ p hp).size a ha
  have e₁ : b'=b := Subtype.ext (hL.single _ _ _ hL' hb)
  have e₂ : D'=D := exact_set_unique C (fun z => (hD' z).trans (hs z).symm)
  exact ⟨β,I,e₁ ▸ hβ,e₂ ▸ ⟨hI,hInj⟩⟩

#print axioms actual_slice_graph
#print axioms actual_slice_union_small
end KYGroundModel.PriorHighFamily
