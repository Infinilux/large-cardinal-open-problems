import KYPriorInternalInjectionArithmetic
import KYPriorNativeSquare
import KYPriorEastonTransport

set_option maxHeartbeats 850000
set_option Elab.async false

/-! Preservation of literal short graphs from no new subsets of the
actual ordinal K. All encoding and reconstruction are Separation over
the two actual transitive ground classes. The argument works for any
prior-owned injective value coding by subsets of K, even values above K. -/
namespace KYGroundModel.PriorCollapseTransfer
open KYForcingNames GroundDischarge GroundHS GroundOrbit
open KaragilaYuan.InternalLos
open KYGroundModel.UltrapowerSentence (boundedAll boundedEx realize_boundedAll realize_boundedEx)
open KYGroundModel.PriorInternalInjection
open KYGroundModel.CriticalSentenceParts (GraphFunction)
open KYGroundModel.WBaseClosure (modelSep)
universe u
variable {P : Type u} {C : CodedGround P} (M : GroundModelZF C)
local notation "T" => GroundType C

def Product (A B : T) : T := ⟨ZFSet.prod A.val B.val,prod_ground C M A.property B.property⟩

def includeGround {P' : Type u} {E : CodedGround P'} (h : C.ground⊆E.ground) (x : T) : GroundType E :=
  ⟨x.val,h x.property⟩

def pairKeyAt {n : ℕ} (Sq i x c : Fin n) : Formula n :=
  .ex ((pairAt 0 i.succ x.succ).and (pairMemAt Sq.succ 0 c.succ))

def PairKey (Sq i x c : T) : Prop :=
  ZFSet.pair (ZFSet.pair i.val x.val) c.val∈Sq.val

include M in
theorem realize_pairKeyAt {n : ℕ} (Sq i x c : Fin n) (ρ : Fin n → T) :
    realize GroundMem (pairKeyAt Sq i x c) ρ ↔ PairKey (ρ Sq) (ρ i) (ρ x) (ρ c) := by
  simp only [pairKeyAt,PairKey,realize,ground_realize_pairAt C M,realize_pairMemAt C M]
  constructor
  · rintro ⟨p,he,hp⟩
    exact he ▸ hp
  · intro h
    let p : T := ⟨_,rawPair_ground C M (ρ i).property (ρ x).property⟩
    exact ⟨p,rfl,h⟩

def valueHasAt {n : ℕ} (F Enc i x : Fin n) : Formula n :=
  .ex (.ex ((pairMemAt F.succ.succ i.succ.succ 1).and
    ((pairMemAt Enc.succ.succ 1 0).and (.mem x.succ.succ 0))))

def ValueHas (F Enc i x : T) : Prop :=
  ∃ y s : T, ZFSet.pair i.val y.val∈F.val ∧ ZFSet.pair y.val s.val∈Enc.val ∧ x.val∈s.val

include M in
theorem realize_valueHasAt {n : ℕ} (F Enc i x : Fin n) (ρ : Fin n → T) :
    realize GroundMem (valueHasAt F Enc i x) ρ ↔ ValueHas (ρ F) (ρ Enc) (ρ i) (ρ x) := by
  simp only [valueHasAt,ValueHas,realize,realize_pairMemAt C M]
  rfl

def compressedAt {n : ℕ} (A K F Enc Sq c : Fin n) : Formula n :=
  boundedEx A (boundedEx K.succ
    ((pairKeyAt Sq.succ.succ 1 0 c.succ.succ).and
      (valueHasAt F.succ.succ Enc.succ.succ 1 0)))

def Compressed (A K F Enc Sq c : T) : Prop :=
  ∃ i : T, i.val∈A.val ∧ ∃ x : T, x.val∈K.val ∧
    PairKey Sq i x c ∧ ValueHas F Enc i x

include M in
theorem realize_compressedAt {n : ℕ} (A K F Enc Sq c : Fin n) (ρ : Fin n → T) :
    realize GroundMem (compressedAt A K F Enc Sq c) ρ ↔
      Compressed (ρ A) (ρ K) (ρ F) (ρ Enc) (ρ Sq) (ρ c) := by
  simp only [compressedAt,Compressed,realize_boundedEx C,realize,realize_pairKeyAt (M:=M),
    realize_valueHasAt (M:=M)]
  rfl

def decodedBitAt {n : ℕ} (Sq b i x : Fin n) : Formula n :=
  boundedEx b (pairKeyAt Sq.succ i.succ x.succ 0)

def DecodedBit (Sq b i x : T) : Prop :=
  ∃ c : T, c.val∈b.val ∧ PairKey Sq i x c

include M in
theorem realize_decodedBitAt {n : ℕ} (Sq b i x : Fin n) (ρ : Fin n → T) :
    realize GroundMem (decodedBitAt Sq b i x) ρ ↔ DecodedBit (ρ Sq) (ρ b) (ρ i) (ρ x) := by
  simp only [decodedBitAt,DecodedBit,realize_boundedEx C,realize_pairKeyAt (M:=M)]
  rfl

def decodeRowAt {n : ℕ} (K Sq Enc b i v : Fin n) : Formula n :=
  .ex ((pairMemAt Enc.succ v.succ 0).and
    (boundedAll K.succ (Axioms.equiv (.mem 0 1)
      (decodedBitAt Sq.succ.succ b.succ.succ i.succ.succ 0))))

def DecodeRow (K Sq Enc b i v : T) : Prop :=
  ∃ s : T, ZFSet.pair v.val s.val∈Enc.val ∧
    ∀ x : T, x.val∈K.val → (x.val∈s.val ↔ DecodedBit Sq b i x)

include M in
theorem realize_decodeRowAt {n : ℕ} (K Sq Enc b i v : Fin n) (ρ : Fin n → T) :
    realize GroundMem (decodeRowAt K Sq Enc b i v) ρ ↔
      DecodeRow (ρ K) (ρ Sq) (ρ Enc) (ρ b) (ρ i) (ρ v) := by
  simp only [decodeRowAt,DecodeRow,realize,realize_pairMemAt C M,realize_boundedAll C,
    Axioms.realize_equiv,realize_decodedBitAt (M:=M)]
  rfl

def decodePairF : Formula 5 :=
  .ex (.ex ((pairAt 2 1 0).and (decodeRowAt 3 4 5 6 1 0)))

include M in
theorem realize_decodePairF (z K Sq Enc b i v : T) (hz : z.val=ZFSet.pair i.val v.val) :
    realize GroundMem decodePairF (extend z ![K,Sq,Enc,b]) ↔ DecodeRow K Sq Enc b i v := by
  simp only [decodePairF,realize,ground_realize_pairAt C M,realize_decodeRowAt (M:=M)]
  change (∃ i' v' : T, z.val=ZFSet.pair i'.val v'.val ∧ DecodeRow K Sq Enc b i' v') ↔ _
  constructor
  · rintro ⟨i',v',he,h⟩
    obtain ⟨e₁,e₂⟩ := ZFSet.pair_inj.1 (he.symm.trans hz)
    rwa [show i'=i from Subtype.ext e₁,show v'=v from Subtype.ext e₂] at h
  · exact fun h => ⟨i,v,hz,h⟩

variable {P' : Type u} {E : CodedGround P'} (N : GroundModelZF E)
variable (sub : C.ground⊆E.ground)
local notation "v" => includeGround sub

include N sub in
theorem short_graph_owned {K A B Copies Sq Enc : T}
    (hA : A.val⊆K.val)
    (samePower : ∀ s : GroundType E, s.val⊆K.val → s.val∈C.ground)
    (hSq : Injection C Sq (Product M K K) K)
    (hEnc : Injection C Enc B Copies)
    (fits : ∀ a : T, a.val∈Copies.val → a.val⊆K.val)
    (f : GroundType E) (hf : GraphFunction f.val A.val B.val) :
    ∃ g : T, g.val=f.val := by
  obtain ⟨b₁,hb₁⟩ := modelSep (n:=5) E N (compressedAt 1 2 3 4 5 0)
    ![v A,v K,f,v Enc,v Sq] (v K)
  have hsub : b₁.val⊆K.val := fun z hz => ((hb₁ ⟨z,E.transitive hz b₁.property⟩).1 hz).1
  let b : T := ⟨b₁.val,samePower b₁ hsub⟩
  have code (c : GroundType E) : c.val∈b₁.val ↔ c.val∈K.val ∧ Compressed (v A) (v K) f (v Enc) (v Sq) c :=
    (hb₁ c).trans (and_congr Iff.rfl (realize_compressedAt (M:=N) 1 2 3 4 5 0
      (extend c ![v A,v K,f,v Enc,v Sq])))
  have data (i y : T) (hi : i.val∈A.val) (hy : y.val∈B.val)
      (hfy : ZFSet.pair i.val y.val∈f.val) :
      ∃ s : T, ZFSet.pair y.val s.val∈Enc.val ∧
        s.val ∈ Copies.val ∧ ∀ x : T, x.val∈K.val → (x.val∈s.val ↔ DecodedBit Sq b i x) := by
    obtain ⟨s',hs',hys⟩ := hEnc.1.total y.val hy
    let s : T := ⟨s',C.transitive hs' Copies.property⟩
    refine ⟨s,hys,hs',fun x hx => ?_⟩
    have bix : ZFSet.pair i.val x.val∈(Product M K K).val := ZFSet.pair_mem_prod.2 ⟨hA hi,hx⟩
    constructor
    · intro hxs
      obtain ⟨c,hc,he⟩ := hSq.1.total _ bix
      let c' : T := ⟨c,C.transitive hc K.property⟩
      exact ⟨c',(code (v c')).2 ⟨hc,v i,hi,v x,hx,he,v y,v s,hfy,hys,hxs⟩,he⟩
    · rintro ⟨c,hc,he⟩
      obtain ⟨_,i',hi',x',hx',he',y',s',hy',hys',hs⟩ := (code (v c)).1 hc
      let j : T := ⟨i'.val,C.transitive hi' A.property⟩
      let a : T := ⟨x'.val,C.transitive hx' K.property⟩
      let p : T := ⟨_,rawPair_ground C M i.property x.property⟩
      let q : T := ⟨_,rawPair_ground C M j.property a.property⟩
      have hq : q.val∈(Product M K K).val := ZFSet.pair_mem_prod.2 ⟨hA hi',hx'⟩
      have ep := hSq.2 p bix q hq c (hsub hc) ⟨he,he'⟩
      have ei : i.val=i'.val := (ZFSet.pair_inj.1 (congrArg Subtype.val ep)).1
      have ex : x.val=x'.val := (ZFSet.pair_inj.1 (congrArg Subtype.val ep)).2
      have ey : y.val=y'.val := hf.single _ _ _ hfy (ei.symm ▸ hy')
      have es : s.val=s'.val := hEnc.1.single _ _ _ hys (ey.symm ▸ hys')
      exact ex.symm ▸ es.symm ▸ hs
  let D := Product M A B
  obtain ⟨g,hg⟩ := modelSep (n:=4) C M decodePairF ![K,Sq,Enc,b] D
  refine ⟨g,?_⟩
  apply ZFSet.ext
  intro z
  constructor
  · intro hz
    let z' : T := ⟨z,C.transitive hz g.property⟩
    obtain ⟨hProd,hSem⟩ := (hg z').1 hz
    obtain ⟨i,hi,y,hy,he⟩ := ZFSet.mem_prod.1 hProd
    let i' : T := ⟨i,C.transitive hi A.property⟩
    let y' : T := ⟨y,C.transitive hy B.property⟩
    obtain ⟨s,hys,hs⟩ := (realize_decodePairF M z' K Sq Enc b i' y' he).1 hSem
    obtain ⟨y₀,hy₀,hfy₀⟩ := hf.total i hi
    let y₀' : T := ⟨y₀,C.transitive hy₀ B.property⟩
    obtain ⟨s₀,hys₀,hs₀,heq⟩ := data i' y₀' hi hy₀ hfy₀
    obtain ⟨a,_,w,hw,hq⟩ := hEnc.1.entries _ hys
    have hsIn : s.val∈Copies.val := (ZFSet.pair_inj.1 hq).2.symm ▸ hw
    have es : s=s₀ := PriorEastonTransport.exact_set_unique C (fun x => by
      constructor
      · intro hx
        have hKx := fits s hsIn hx
        exact (heq x hKx).2 ((hs x hKx).1 hx)
      · intro hx
        have hKx := fits s₀ hs₀ hx
        exact (hs x hKx).2 ((heq x hKx).1 hx))
    have ey : y'=y₀' := hEnc.2 y' hy y₀' hy₀ s hsIn ⟨hys,es.symm ▸ hys₀⟩
    change z'.val∈f.val
    rw [he]
    have e : y=y₀ := congrArg Subtype.val ey
    exact e.symm ▸ hfy₀
  · intro hz
    obtain ⟨i,hi,y,hy,he⟩ := hf.entries z hz
    let i' : T := ⟨i,C.transitive hi A.property⟩
    let y' : T := ⟨y,C.transitive hy B.property⟩
    have hD : z∈D.val := he.symm ▸ ZFSet.pair_mem_prod.2 ⟨hi,hy⟩
    let z' : T := ⟨z,C.transitive hD D.property⟩
    obtain ⟨s,hes,_,heq⟩ := data i' y' hi hy (he ▸ hz)
    exact (hg z').2 ⟨hD,(realize_decodePairF M z' K Sq Enc b i' y' he).2 ⟨s,hes,heq⟩⟩

#print axioms short_graph_owned

end KYGroundModel.PriorCollapseTransfer
