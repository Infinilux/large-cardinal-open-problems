import KYWCodeOperations
import KYGroundOrbitReplacement
import InternalFactorCollapse

/-! Produce the family of all possible values by ordinary internal ZF
Separation/Replacement, rather than assume the WFamilyFormation interface. -/
namespace KYGroundModel
open KYForcingNames GroundDischarge GroundOrbit
open KaragilaYuan InternalLos
open UniformSupportChoice.ActualNameBridge
open scoped Classical
universe u v
variable {P I : Type u} {G : Type v} [Group G] [MulAction G P]

def hasGraphPair {n : ℕ} (f i y : Fin n) : Formula n :=
  .ex (.and (.mem 0 f.succ) (pairAt 0 i.succ y.succ))

theorem realize_hasGraphPair (C : CodedGround P) (M : GroundModelZF C)
    {n} (f i y : Fin n) (ρ : Fin n → GroundType C) :
    realize GroundMem (hasGraphPair f i y) ρ ↔ ZFSet.pair (ρ i).val (ρ y).val ∈ (ρ f).val := by
  simp only [hasGraphPair, realize, ground_realize_pairAt C M]
  constructor
  · rintro ⟨p,hp,he⟩
    change p.val ∈ (ρ f).val at hp
    change p.val = ZFSet.pair (ρ i).val (ρ y).val at he
    exact he ▸ hp
  · intro h
    refine ⟨⟨_,C.transitive h (ρ f).property⟩,h,rfl⟩

def fiberFormula {n : ℕ} (f i b : Fin n) : Formula n :=
  Formula.all ((Formula.mem 0 b.succ).iff (hasGraphPair f.succ i.succ 0))

theorem graphPair_val_bound {z i y : ZFSet.{u}} (h : ZFSet.pair i y ∈ z) :
    y ∈ ZFSet.sUnion (ZFSet.sUnion z) := by
  have hm : ({i,y} : ZFSet.{u}) ∈ ZFSet.pair i y := ZFSet.mem_pair.2 (.inr rfl)
  exact ZFSet.mem_sUnion.2 ⟨{i,y},ZFSet.mem_sUnion.2 ⟨_,h,hm⟩,ZFSet.mem_pair.2 (.inr rfl)⟩

theorem realize_fiberFormula (C : CodedGround P) (M : GroundModelZF C)
    {n} (f i b : Fin n) (ρ : Fin n → GroundType C) :
    realize GroundMem (fiberFormula f i b) ρ ↔
      ∀ y, y ∈ (ρ b).val ↔ ZFSet.pair (ρ i).val y ∈ (ρ f).val := by
  rw [fiberFormula,realize_all]
  simp only [realize_iff,realize_hasGraphPair C M,realize]
  change (∀ z : GroundType C, z.val ∈ (ρ b).val ↔ ZFSet.pair (ρ i).val z.val ∈ (ρ f).val) ↔ _
  constructor
  · intro h y
    constructor
    · intro hy
      exact (h ⟨y,C.transitive hy (ρ b).2⟩).1 hy
    · intro hy
      have hb := graphPair_val_bound hy
      have hg := C.transitive hb (sUnion_ground C M (sUnion_ground C M (ρ f).2))
      exact (h ⟨y,hg⟩).2 hy
  · intro h z
    exact h z.val

/-- Output one pair (i, exact graph fiber at i). The outer variable is
the proposed output, the next is the input coordinate. -/
def fiberPairOutput : Formula 3 :=
  .ex (.and (fiberFormula 3 2 0) (pairAt 1 2 0))

theorem realize_fiberPairOutput (C : CodedGround P) (M : GroundModelZF C)
    (y i f : GroundType C) :
    realize GroundMem fiberPairOutput (vec3 y i f) ↔
      ∃ b : GroundType C, (∀ t, t ∈ b.val ↔ ZFSet.pair i.val t ∈ f.val) ∧
        y.val = ZFSet.pair i.val b.val := by
  simp only [fiberPairOutput,realize,realize_fiberFormula C M,ground_realize_pairAt C M]
  rfl

def fiberSet (f i : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun y => ZFSet.pair i y ∈ f) (ZFSet.sUnion (ZFSet.sUnion f))

theorem mem_fiberSet (f i y : ZFSet.{u}) :
    y ∈ fiberSet f i ↔ ZFSet.pair i y ∈ f := by
  rw [fiberSet,ZFSet.mem_sep]
  exact ⟨And.right,fun h => ⟨graphPair_val_bound h,h⟩⟩

theorem ground_fiberSet (C : CodedGround P) (M : GroundModelZF C)
    (f i : GroundType C) : fiberSet f.val i.val ∈ C.ground := by
  apply GroundDischarge.sep_ground_of_definable C M (sUnion_ground C M (sUnion_ground C M f.2))
  exact ⟨2,hasGraphPair 2 1 0,vec2 i f,fun z _ =>
    (realize_hasGraphPair C M (2 : Fin 3) 1 0 (vec3 z i f)).symm⟩

noncomputable def groundFiberEntry (C : CodedGround P) (M : GroundModelZF C)
    (f i : GroundType C) : GroundType C :=
  ⟨ZFSet.pair i.val (fiberSet f.val i.val),
    pair_ground C M (singleton_ground C M i.2) (pair_ground C M i.2 (ground_fiberSet C M f i))⟩

theorem realize_fiberPair_eq (C : CodedGround P) (M : GroundModelZF C)
    (f i y : GroundType C) :
    realize GroundMem fiberPairOutput (vec3 y i f) ↔ y = groundFiberEntry C M f i := by
  rw [realize_fiberPairOutput C M]
  constructor
  · rintro ⟨b,hb,he⟩
    have eq : b.val = fiberSet f.val i.val := by
      apply ZFSet.ext
      intro t
      exact (hb t).trans (mem_fiberSet f.val i.val t).symm
    exact Subtype.ext (he.trans (congrArg (ZFSet.pair i.val) eq))
  · rintro rfl
    exact ⟨⟨fiberSet f.val i.val,ground_fiberSet C M f i⟩,mem_fiberSet f.val i.val,rfl⟩

theorem ground_fiberGraph (C : CodedGround P) (M : GroundModelZF C)
    (f index : GroundType C) :
    ∃ g ∈ C.ground, ∀ z, z ∈ g ↔
      ∃ i ∈ index.val, z = ZFSet.pair i (fiberSet f.val i) := by
  obtain ⟨g,hg,hs⟩ := replace_ground_range C M index fiberPairOutput (extend f emptyEnv) (by
    intro i _
    exact ⟨groundFiberEntry C M f i,(realize_fiberPair_eq C M f i _).2 rfl,
      fun z h => (realize_fiberPair_eq C M f i z).1 h⟩)
  refine ⟨g,hg,fun z => ⟨?_,?_⟩⟩
  · intro hz
    obtain ⟨i,hi,h⟩ := (hs ⟨z,C.transitive hz hg⟩).1 hz
    have he' := (realize_fiberPair_eq C M f i ⟨z,C.transitive hz hg⟩).1 h
    exact ⟨i.val,hi,congrArg Subtype.val he'⟩
  · rintro ⟨i,hi,rfl⟩
    let iG : GroundType C := ⟨i,C.transitive hi index.2⟩
    exact (hs (groundFiberEntry C M f iG)).2
      ⟨iG,hi,(realize_fiberPair_eq C M f iG _).2 rfl⟩

theorem wFamilyFormation_of_modelOfZF
    (V : GroundArena P) (H : ℕ → Subgroup G) (F : Set P)
    (hZF : ZFSyntax.WModelOfZF (WMem (V:=V) (S:=acceptable H) (F:=F)))
    (idx : I → ZFSet.{u}) (index : WType V (acceptable H) F)
    (hidx : ∀ i, idx i ∈ index.val) :
    WFamilyFormation V H F idx := by
  intro R hR _
  obtain ⟨f,hf⟩ := hR
  let C := evaluatedSetCarrier V H F
  let fG : GroundType C := ⟨f.val,f.2⟩
  let indexG : GroundType C := ⟨index.val,index.2⟩
  obtain ⟨g,hg,hs⟩ := ground_fiberGraph C hZF fG indexG
  obtain ⟨t,ht,hHS,hval⟩ := hg
  refine ⟨t,(fun i => fiberSet f.val (idx i)),ht,hHS,?_,?_,?_⟩
  · intro i
    rw [hval]
    exact (hs _).2 ⟨idx i,hidx i,rfl⟩
  · intro i z hp
    rw [hval] at hp
    obtain ⟨j,_,hej⟩ := (hs _).1 hp
    obtain ⟨he,hv⟩ := ZFSet.pair_inj.mp hej
    exact hv.trans (congrArg (fiberSet f.val) he).symm
  · intro i z
    rw [mem_fiberSet]
    constructor
    · intro hz
      have hBound := sUnion_ground C hZF (sUnion_ground C hZF f.2)
      have hW : InW V (acceptable H) F z := C.transitive (graphPair_val_bound hz) hBound
      exact ⟨⟨z,hW⟩,by rw [hf]; exact hz,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      rwa [hf] at hx

#print axioms ground_fiberGraph
#print axioms wFamilyFormation_of_modelOfZF
end KYGroundModel
