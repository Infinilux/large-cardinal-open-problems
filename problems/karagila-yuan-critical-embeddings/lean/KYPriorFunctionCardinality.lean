import KYPriorSequenceCover
import KYPriorEastonStages

/-! Native arithmetic coding: the actual prior function space K → P(Q)
injects into the actual prior P(K) when the positions K×Q have a
prior-owned injective code into K. The proof constructs its graph
inside the transitive prior model. -/
namespace KYGroundModel.PriorFunctionCardinality

open Set
open GroundDischarge GroundHS GroundOrbit
open KaragilaYuan.InternalLos
open PriorEastonStages (InternalPower)
open PriorEastonTransport (exact_set_unique)
open CriticalSentenceParts (GraphFunction)
open WBaseClosure (modelSep)
open scoped Classical

universe u
variable {P : Type u} {C : CodedGround P}

def GraphInjective (F : ZFSet.{u}) : Prop :=
  ∀ x y z : ZFSet.{u}, ZFSet.pair x z ∈ F → ZFSet.pair y z ∈ F → x = y

/-- The bit at x says: x codes (i,q) and q belongs to f(i). -/
def encodedBitAt {n : ℕ} (x f position : Fin n) : Formula n :=
  .ex <| .ex <| .ex <| .ex <|
    (pairAt 0 3 2).and ((pairMemAt position.succ.succ.succ.succ 0 x.succ.succ.succ.succ).and
      ((pairMemAt f.succ.succ.succ.succ 3 1).and (.mem 2 1)))

def EncodedBit (x f position : GroundType C) : Prop :=
  ∃ i q v : GroundType C,
    ZFSet.pair (ZFSet.pair i.val q.val) x.val ∈ position.val ∧
    ZFSet.pair i.val v.val ∈ f.val ∧ q.val ∈ v.val

theorem realize_encodedBitAt (M : GroundModelZF C) {n : ℕ} (x f position : Fin n)
    (ρ : Fin n → GroundType C) :
    realize GroundMem (encodedBitAt x f position) ρ ↔ EncodedBit (ρ x) (ρ f) (ρ position) := by
  simp only [encodedBitAt,EncodedBit,realize,ground_realize_pairAt C M,realize_pairMemAt C M]
  change (∃ i q v p : GroundType C, p.val = ZFSet.pair i.val q.val ∧
    ZFSet.pair p.val (ρ x).val ∈ (ρ position).val ∧
    ZFSet.pair i.val v.val ∈ (ρ f).val ∧ q.val ∈ v.val) ↔ _
  constructor
  · rintro ⟨i,q,v,p,he,hx,hf,hq⟩
    exact ⟨i,q,v,he ▸ hx,hf,hq⟩
  · rintro ⟨i,q,v,hx,hf,hq⟩
    exact ⟨i,q,v,⟨_,rawPair_ground C M i.property q.property⟩,rfl,hx,hf,hq⟩

def ExactBits (K f position b : GroundType C) : Prop :=
  ∀ x : GroundType C, x.val ∈ b.val ↔ x.val ∈ K.val ∧ EncodedBit x f position

def bitsAt {n : ℕ} (b K f position : Fin n) : Formula n :=
  Axioms.all (Axioms.equiv (.mem 0 b.succ)
    ((Formula.mem 0 K.succ).and (encodedBitAt 0 f.succ position.succ)))

theorem realize_bitsAt (M : GroundModelZF C) {n : ℕ} (b K f position : Fin n)
    (ρ : Fin n → GroundType C) :
    realize GroundMem (bitsAt b K f position) ρ ↔ ExactBits (ρ K) (ρ f) (ρ position) (ρ b) := by
  simp only [bitsAt,ExactBits,Axioms.realize_all,Axioms.realize_equiv,realize,
    realize_encodedBitAt M]
  rfl

def bitsPairF : Formula 3 :=
  .ex <| .ex <| (pairAt 2 1 0).and (bitsAt 0 3 1 4)

theorem realize_bitsPairF (M : GroundModelZF C) (v K position f b : GroundType C)
    (hv : v.val = ZFSet.pair f.val b.val) :
    realize GroundMem bitsPairF (vec3 v K position) ↔ ExactBits K f position b := by
  simp only [bitsPairF,realize,ground_realize_pairAt C M,realize_bitsAt M]
  change (∃ a d : GroundType C, v.val = ZFSet.pair a.val d.val ∧ ExactBits K a position d) ↔ _
  constructor
  · rintro ⟨a,d,he,h⟩
    obtain ⟨ea,ed⟩ := ZFSet.pair_inj.1 (hv.symm.trans he)
    exact (show a=f from Subtype.ext ea.symm) ▸ (show d=b from Subtype.ext ed.symm) ▸ h
  · intro h
    exact ⟨f,b,hv,h⟩

/-- If the positions are injectively coded, equality of bitsets
forces equality of the original literal functions, with no Choice
or cardinal arithmetic beyond the given actual position code. -/
theorem exact_bits_faithful (_M : GroundModelZF C)
    (K Q B position f g b : GroundType C)
    (hB : InternalPower C Q B)
    (hPosition : GraphFunction position.val (ZFSet.prod K.val Q.val) K.val)
    (inj : GraphInjective position.val)
    (hF : GraphFunction f.val K.val B.val) (hG : GraphFunction g.val K.val B.val)
    (hbF : ExactBits K f position b) (hbG : ExactBits K g position b) : f = g := by
  have oneWay (f₀ g₀ a c i : GroundType C)
      (hf₀ : ExactBits K f₀ position b) (hg₀ : ExactBits K g₀ position b)
      (gFn : GraphFunction g₀.val K.val B.val)
      (hi : i.val ∈ K.val) (haB : a.val ∈ B.val)
      (ha : ZFSet.pair i.val a.val ∈ f₀.val) (hc : ZFSet.pair i.val c.val ∈ g₀.val) :
      a.val ⊆ c.val := by
    intro q hq
    have hqQ := (hB a).mp haB hq
    let q' : GroundType C := ⟨q,C.transitive hqQ Q.property⟩
    obtain ⟨x,hx,hpos⟩ := hPosition.total (ZFSet.pair i.val q) (ZFSet.pair_mem_prod.mpr ⟨hi,hqQ⟩)
    let x' : GroundType C := ⟨x,C.transitive hx K.property⟩
    have hit := (hf₀ x').mpr ⟨hx,i,q',a,hpos,ha,hq⟩
    obtain ⟨_,i',q'',v,hpos',hv,hq'⟩ := (hg₀ x').mp hit
    have eq := inj _ _ _ hpos hpos'
    obtain ⟨ei,eq'⟩ := ZFSet.pair_inj.1 eq
    have ev : c.val = v.val := gFn.single i.val c.val v.val hc (ei.symm ▸ hv)
    exact eq'.symm ▸ (ev.symm ▸ hq')
  have same (i a c : GroundType C)
      (hi : i.val ∈ K.val) (haB : a.val ∈ B.val) (hcB : c.val ∈ B.val)
      (ha : ZFSet.pair i.val a.val ∈ f.val) (hc : ZFSet.pair i.val c.val ∈ g.val) :
      a.val = c.val :=
    le_antisymm (oneWay f g a c i hbF hbG hG hi haB ha hc) (oneWay g f c a i hbG hbF hF hi hcB hc ha)
  apply Subtype.ext
  ext z
  constructor
  · intro hz
    obtain ⟨i,hi,a,ha,rfl⟩ := hF.entries z hz
    obtain ⟨c,hc,ec⟩ := hG.total i hi
    have he := same ⟨i,C.transitive hi K.property⟩ ⟨a,C.transitive ha B.property⟩
      ⟨c,C.transitive hc B.property⟩ hi ha hc hz ec
    change a = c at he
    rw [he]
    exact ec
  · intro hz
    obtain ⟨i,hi,c,hc,rfl⟩ := hG.entries z hz
    obtain ⟨a,ha,ea⟩ := hF.total i hi
    have he := same ⟨i,C.transitive hi K.property⟩ ⟨a,C.transitive ha B.property⟩
      ⟨c,C.transitive hc B.property⟩ hi ha hc ea hz
    change a = c at he
    rw [← he]
    exact ea

set_option maxHeartbeats 900000 in
/-- The bit encoding of the entire native function pool is a single
prior-owned injective graph into the actual internal P(K). -/
theorem prior_functions_inject_power (M : GroundModelZF C)
    (K Q B E position Pow : GroundType C)
    (hB : InternalPower C Q B) (hPow : InternalPower C K Pow)
    (hE : ∀ f : GroundType C, f.val ∈ E.val ↔ GraphFunction f.val K.val B.val)
    (hPosition : GraphFunction position.val (ZFSet.prod K.val Q.val) K.val)
    (inj : GraphInjective position.val) :
    ∃ F : GroundType C, GraphFunction F.val E.val Pow.val ∧ GraphInjective F.val := by
  let bound : GroundType C := ⟨ZFSet.prod E.val Pow.val,prod_ground C M E.property Pow.property⟩
  obtain ⟨F,hF⟩ := modelSep (n:=2) C M bitsPairF (vec2 K position) bound
  have spec (f b : GroundType C) : ZFSet.pair f.val b.val ∈ F.val ↔
      (f.val ∈ E.val ∧ b.val ∈ Pow.val) ∧ ExactBits K f position b := by
    let p : GroundType C := ⟨_,rawPair_ground C M f.property b.property⟩
    exact (hF p).trans (ZFSet.pair_mem_prod.and (realize_bitsPairF M p K position f b rfl))
  have bits (f : GroundType C) : ∃ b : GroundType C, b.val ∈ Pow.val ∧ ExactBits K f position b := by
    obtain ⟨b,hb⟩ := modelSep (n:=2) C M (encodedBitAt 0 1 2) (vec2 f position) K
    have hx (x : GroundType C) : x.val ∈ b.val ↔ x.val ∈ K.val ∧ EncodedBit x f position :=
      (hb x).trans (Iff.rfl.and (realize_encodedBitAt M 0 1 2 (extend x (vec2 f position))))
    exact ⟨b,(hPow b).mpr (fun x ht => ((hx ⟨x,C.transitive ht b.property⟩).mp ht).1),hx⟩
  refine ⟨F,⟨?_,?_,?_⟩,?_⟩
  · intro f hf
    let f' : GroundType C := ⟨f,C.transitive hf E.property⟩
    obtain ⟨b,hb,hcode⟩ := bits f'
    exact ⟨b.val,hb,(spec f' b).mpr ⟨⟨hf,hb⟩,hcode⟩⟩
  · intro p hp
    exact ZFSet.mem_prod.mp ((hF ⟨p,C.transitive hp F.property⟩).mp hp).1
  · intro f b d hb hd
    have hfb := pair_components_ground C F.property hb
    have hfd := pair_components_ground C F.property hd
    let f' : GroundType C := ⟨f,hfb.1⟩
    let b' : GroundType C := ⟨b,hfb.2⟩
    let d' : GroundType C := ⟨d,hfd.2⟩
    have eb := ((spec f' b').mp hb).2
    have ed := ((spec f' d').mp hd).2
    exact congrArg Subtype.val (exact_set_unique C (fun x => (eb x).trans (ed x).symm))
  · intro f g x hf hg
    have hfx := pair_components_ground C F.property hf
    have hgx := pair_components_ground C F.property hg
    let f' : GroundType C := ⟨f,hfx.1⟩
    let g' : GroundType C := ⟨g,hgx.1⟩
    let x' : GroundType C := ⟨x,hfx.2⟩
    have sf := (spec f' x').mp hf
    have sg := (spec g' x').mp hg
    exact congrArg Subtype.val (exact_bits_faithful M K Q B position f' g' x' hB hPosition inj
      ((hE f').mp sf.1.1) ((hE g').mp sg.1.1) sf.2 sg.2)

#print axioms exact_bits_faithful
#print axioms prior_functions_inject_power
end KYGroundModel.PriorFunctionCardinality

