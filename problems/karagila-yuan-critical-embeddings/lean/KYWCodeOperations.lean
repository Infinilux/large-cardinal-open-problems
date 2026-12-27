import KYGroundCodeDischarge
import GroundLosChoice

/-! Ordinary internal set and graph operations are derived from the
verified ZF axioms of W, rather than assumed at the Łoś interface. -/
namespace KYGroundModel
open KYForcingNames
open KaragilaYuan InternalLos
open GroundDischarge
open UniformSupportChoice.ActualNameBridge
universe u v

variable {P I : Type u} {G : Type v} [Group G] [MulAction G P]

/-- Use the abstract transitive-set operation lemmas on the actual W.
The dummy decoder is discarded; no forcing names are admitted via it. -/
def evaluatedSetCarrier (V : GroundArena P) (H : ℕ → Subgroup G) (F : Set P) :
    CodedGround P where
  ground := {z | InW V (acceptable H) F z}
  transitive := fun h1 h2 => transitive h2 h1
  condCode := fun _ => ∅
  decode := fun _ => none
  decode_entries := by intro a n h; cases h

theorem WCodeOperations_of_modelOfZF
    (V : GroundArena P) (H : ℕ → Subgroup G) (F : Set P)
    (hZF : ZFSyntax.WModelOfZF (WMem (V:=V) (S:=acceptable H) (F:=F)))
    (idx : I → ZFSet.{u}) (index : WType V (acceptable H) F)
    (hidx : ∀ i, idx i ∈ index.val) :
    WCodeOperations V H F idx := by
  let C := evaluatedSetCarrier V H F
  have hG : GroundModelZF C := hZF
  have hIndex : index.val ∈ C.ground := index.2
  have cut (A : WType V (acceptable H) F) :
      ∃ B : WType V (acceptable H) F, ∀ z, z ∈ B.val ↔ z ∈ index.val ∧ z ∈ A.val := by
    have hb := GroundDischarge.sep_ground_of_definable C hG hIndex (R := fun z => z ∈ A.val)
      ⟨1,.mem 0 1,(fun _ => A),fun _ _ => Iff.rfl⟩
    exact ⟨⟨_,hb⟩,fun _ => ZFSet.mem_sep⟩
  constructor
  · refine ⟨index, ?_⟩
    funext i
    exact propext ⟨fun _ => hidx i,fun _ => trivial⟩
  · exact ⟨⟨∅,empty_ground C hG⟩,funext fun i => propext ⟨False.elim,ZFSet.notMem_empty _⟩⟩
  · intro S T hs ht
    obtain ⟨a,ha⟩ := hs
    obtain ⟨b,hb⟩ := ht
    have hc := GroundDischarge.sep_ground_of_definable C hG hIndex (R := fun z => z ∈ a.val ∧ z ∈ b.val)
      ⟨2,.and (.mem 0 1) (.mem 0 2),![a,b], fun _ _ => Iff.rfl⟩
    refine ⟨⟨_,hc⟩,?_⟩
    rw [ha,hb]
    funext i
    apply propext
    change (idx i ∈ a.val ∧ idx i ∈ b.val) ↔ idx i ∈ ZFSet.sep (fun z => z ∈ a.val ∧ z ∈ b.val) index.val
    rw [ZFSet.mem_sep]
    exact ⟨fun h => ⟨hidx i,h⟩,And.right⟩
  · intro S hs
    obtain ⟨a,ha⟩ := hs
    have hc := GroundDischarge.sep_ground_of_definable C hG hIndex (R := fun z => z ∉ a.val)
      ⟨1,.not (.mem 0 1),(fun _ => a),fun _ _ => Iff.rfl⟩
    refine ⟨⟨_,hc⟩,?_⟩
    rw [ha]
    funext i
    apply propext
    change (idx i ∉ a.val) ↔ idx i ∈ ZFSet.sep (fun z => z ∉ a.val) index.val
    rw [ZFSet.mem_sep]
    exact ⟨fun h => ⟨hidx i,h⟩,And.right⟩
  · intro S hs a
    obtain ⟨b,hb⟩ := hs
    obtain ⟨c,hc⟩ := cut b
    have hp : ZFSet.prod c.val ({a.val} : ZFSet.{u}) ∈ C.ground :=
      prod_ground C hG c.2 (singleton_ground C hG a.2)
    refine ⟨⟨_,hp⟩,?_⟩
    funext i x
    rw [hb]
    apply propext
    constructor
    · rintro ⟨hi,rfl⟩
      exact ZFSet.pair_mem_prod.2 ⟨(hc _).2 ⟨hidx i,hi⟩, ZFSet.mem_singleton.mpr rfl⟩
    · intro hz
      obtain ⟨i',hi',x',hx',he⟩ := ZFSet.mem_prod.mp hz
      obtain ⟨hii,hxx⟩ := ZFSet.pair_inj.mp he
      exact ⟨((hc _).1 (hii.symm ▸ hi')).2,Subtype.ext (hxx.trans (ZFSet.mem_singleton.mp hx'))⟩
  · intro R S hr hs
    obtain ⟨r,hr⟩ := hr
    obtain ⟨s,hs⟩ := hs
    have hU : ZFSet.sUnion ({r.val,s.val} : ZFSet.{u}) ∈ C.ground :=
      sUnion_ground C hG (pair_ground C hG r.2 s.2)
    refine ⟨⟨_,hU⟩,?_⟩
    funext i a
    rw [hr,hs]
    apply propext
    constructor
    · rintro (h|h)
      · exact ZFSet.mem_sUnion.mpr ⟨r.val,ZFSet.mem_pair.mpr (Or.inl rfl),h⟩
      · exact ZFSet.mem_sUnion.mpr ⟨s.val,ZFSet.mem_pair.mpr (Or.inr rfl),h⟩
    · rintro h
      obtain ⟨b,hb,hm⟩ := ZFSet.mem_sUnion.mp h
      rcases ZFSet.mem_pair.mp hb with h|h
      · exact Or.inl (h ▸ hm)
      · exact Or.inr (h ▸ hm)

#print axioms WCodeOperations_of_modelOfZF
end KYGroundModel
