import KYWCodeOperations
import KYGroundHSFormula
import KYActualPositive
import KYFinalRankNoClosure

set_option maxHeartbeats 1500000
set_option Elab.async false

/-! Actual source graph codes, canonical evaluation, identity, and natural sequence inputs. -/
namespace KYGroundModel.WBaseClosure

open KaragilaYuan.InternalLos
open GroundDischarge GroundHS
open KYForcingNames UniformSupportChoice.ActualNameBridge
open scoped Classical

universe u v

section Identity

variable {P I : Type u} {G : Type v} [Group G] [MulAction G P]
variable {V : GroundArena P} {H : ℕ → Subgroup G} {F : Set P}

local notation "W₀" => WType V (acceptable H) F

variable (model : ZFSyntax.WModelOfZF (WMem (V:=V) (S:=acceptable H) (F:=F)))
variable {idx : I → ZFSet.{u}} {O : WCodeOperations V H F idx}

def diagonalPairF : Formula 1 := .ex (pairAt 1 0 0)

include model in
/-- The actual identity graph is just the diagonal separated from K × K. -/
theorem identityGraph_of_modelOfZF (K : W₀) (_mem : ∀ i, idx i ∈ K.val)
    (k : I → W₀) (_val : ∀ i, (k i).val = idx i) :
    (groundData O).GraphOK (fun i x => x = k i) := by
  let C := evaluatedSetCarrier V H F
  have hG : GroundModelZF C := model
  let bound : W₀ := ⟨ZFSet.prod K.val K.val,prod_ground C hG K.property K.property⟩
  have diag (z : W₀) :
      realize (GroundMem (C := C)) diagonalPairF (extend z emptyEnv) ↔
        ∃ a : W₀, z.val = ZFSet.pair a.val a.val := by
    simp only [diagonalPairF,realize,ground_realize_pairAt C hG]
    rfl
  have zf := (ZFSyntax.realize_allClose GroundMem _).1
    (hG _ (.separation diagonalPairF)) emptyEnv
  obtain ⟨d,hd⟩ := (ZFSyntax.realize_axSeparation GroundMem diagonalPairF emptyEnv).1 zf bound
  refine ⟨d,?_⟩
  funext i y
  apply propext
  constructor
  · rintro rfl
    have hp : ZFSet.pair (idx i) (k i).val ∈ bound.val :=
      ZFSet.pair_mem_prod.2 ⟨_mem i,(_val i).symm ▸ _mem i⟩
    let a : W₀ := ⟨_,transitive bound.property hp⟩
    exact (hd a).2 ⟨hp,(diag a).2 ⟨k i,congrArg (fun z => ZFSet.pair z (k i).val) (_val i).symm⟩⟩
  · intro hp
    let a : W₀ := ⟨_,transitive d.property hp⟩
    obtain ⟨b,hb⟩ := (diag a).1 ((hd a).1 hp).2
    have he := ZFSet.pair_inj.1 hb
    exact Subtype.ext (he.2.trans (he.1.symm.trans (_val i).symm))

def applicationF : Formula 3 := pairMemAt 2 1 0

include model in
theorem applicationF_correct (g a b : W₀) :
    applicationAt WMem applicationF g a b ↔ ZFSet.pair a.val b.val ∈ g.val :=
  realize_pairMemAt (evaluatedSetCarrier V H F) model 2 1 0 (vec3 b a g)

include model in
/-- Replace a lift's graph conventions by actual Kuratowski evaluation
without changing its embedding, target seed, indices or subset codes. -/
noncomputable def canonicalGraphLift {N : Ambient.Target.{u}}
    (J : LiftCoding (groundData O) WMem N) (indexVal : ∀ i, (J.indexCode i).val = idx i) :
    LiftCoding (groundData O) WMem N where
  j := J.j
  elementary := J.elementary
  indexSet := J.indexSet
  indexCode := J.indexCode
  indexes := J.indexes
  seed := J.seed
  seedIndex := J.seedIndex
  setCode := J.setCode
  setCode_mem := J.setCode_mem
  graphCode f := Classical.choose f.property
  application := applicationF
  application_correct f i y := by
    rw [applicationF_correct model,indexVal i]
    exact (Iff.of_eq (congrFun (congrFun (Classical.choose_spec f.property) i) y)).symm

/-- Exact ordinal/natural sequence graph application in the canonical
lift requires only injectivity of the input index enumeration. -/
theorem sequenceApplication {N : Ambient.Target.{u}}
    (J : LiftCoding (groundData O) WMem N) (indexVal : ∀ i, (J.indexCode i).val = idx i)
    (natIdx : ℕ → W₀) (_inj : Function.Injective natIdx)
    (seq : W₀) (a : ℕ → W₀)
    (rows : ∀ z, z ∈ seq.val ↔ ∃ n, ZFSet.pair (natIdx n).val (a n).val = z)
    (k : ℕ) (y : W₀) :
    applicationAt WMem (canonicalGraphLift model J indexVal).application seq (natIdx k) y ↔ y = a k := by
  change applicationAt WMem applicationF seq (natIdx k) y ↔ _
  rw [applicationF_correct model,rows]
  constructor
  · rintro ⟨n,he⟩
    obtain ⟨hm,hy⟩ := ZFSet.pair_inj.1 he
    have hnk : n = k := _inj (Subtype.ext hm)
    subst n
    exact Subtype.ext hy.symm
  · rintro rfl
    exact ⟨k,rfl⟩

end Identity

#print axioms identityGraph_of_modelOfZF
#print axioms canonicalGraphLift
#print axioms sequenceApplication


section Naturals

open KYFinalRank (ωSet natSet mem_ωSet natSet_inj)

variable {P I : Type u} {G : Type v} [Group G] [MulAction G P]
variable {V : GroundArena P} {H : ℕ → Subgroup G} {F : Set P}
variable {idx : I → ZFSet.{u}} {O : WCodeOperations V H F idx}

local notation "W₀" => WType V (acceptable H) F

noncomputable def omegaBelow (K : W₀) (hω : ωSet ∈ K.val) : W₀ :=
  ⟨ωSet,transitive K.property hω⟩

noncomputable def naturalBelow (K : W₀) (hω : ωSet ∈ K.val) (n : ℕ) : W₀ :=
  ⟨natSet n, transitive (omegaBelow K hω).property ((mem_ωSet _).2 ⟨n,rfl⟩)⟩

theorem naturalBelow_inj (K : W₀) (hω : ωSet ∈ K.val) :
    Function.Injective (naturalBelow K hω) := fun _ _ h => natSet_inj (congrArg Subtype.val h)

theorem sourceNaturals (K : W₀) (hω : ωSet ∈ K.val) (a : W₀) :
    WMem a (omegaBelow K hω) ↔ ∃ n, naturalBelow K hω n = a := by
  exact (mem_ωSet a.val).trans
    ⟨fun ⟨n,h⟩ => ⟨n,Subtype.ext h.symm⟩,fun ⟨n,h⟩ => ⟨n,(congrArg Subtype.val h).symm⟩⟩

theorem targetNaturals {N : Ambient.Target.{u}}
    (J : LiftCoding (groundData O) WMem N)
    (hω : ωSet ∈ J.indexSet.val) (_trans : J.indexSet.val.IsTransitive)
    (_fix : ∀ x : W₀, WMem x J.indexSet → Ambient.toZFSet (J.j x).val = x.val)
    (a : N.Carrier) (ha : N.rel a (J.j (omegaBelow J.indexSet hω))) :
    ∃ n, J.j (naturalBelow J.indexSet hω n) = a := by
  have hw := (Ambient.mem_toZFSet_iff _ _).2 ha
  have he : Ambient.toZFSet (J.j (omegaBelow J.indexSet hω)).val = ωSet :=
    _fix _ hω
  rw [he] at hw
  obtain ⟨n,hn⟩ := (mem_ωSet _).1 hw
  have hna : WMem (naturalBelow J.indexSet hω n) J.indexSet :=
    _trans ωSet hω ((mem_ωSet _).2 ⟨n,rfl⟩)
  exact ⟨n,Subtype.ext (Ambient.toZFSet_injective ((_fix _ hna).trans hn.symm))⟩

end Naturals


section CoreLift

variable {P I : Type u} {G : Type v} [Group G] [MulAction G P]
variable {V : GroundArena P} {H : ℕ → Subgroup G} {F : Set P}

local notation "W₀" => WType V (acceptable H) F

structure LiftCore (K : W₀) (N : Ambient.Target.{u}) where
  j : W₀ → N.Carrier
  elementary : ∀ {n} (φ : Formula n) (env : Fin n → W₀),
    realize N.rel φ (fun i => j (env i)) ↔ realize WMem φ env
  seed : N.Carrier
  seedIndex : N.rel seed (j K)

/-- The lift's values, elementarity and seed are genuine inputs. The
full source coding on traced sets and graphs is derived from W itself. -/
noncomputable def liftCodingFromCore
    (model : ZFSyntax.WModelOfZF (WMem (V:=V) (S:=acceptable H) (F:=F)))
    {idx : I → ZFSet.{u}} (O : WCodeOperations V H F idx)
    (K : W₀) (hidx : ∀ i, idx i ∈ K.val)
    (idxExact : ∀ a : W₀, WMem a K → ∃ i, idx i = a.val)
    {N : Ambient.Target.{u}} (J : LiftCore K N) :
    LiftCoding (groundData O) WMem N where
  j := J.j
  elementary := J.elementary
  indexSet := K
  indexCode := (fun i => ⟨idx i,transitive K.property (hidx i)⟩)
  indexes := by
    intro a
    constructor
    · intro ha
      obtain ⟨i,hi⟩ := idxExact a ha
      exact ⟨i,Subtype.ext hi⟩
    · rintro ⟨i,rfl⟩
      exact hidx i
  seed := J.seed
  seedIndex := J.seedIndex
  graphCode f := Classical.choose f.property
  application := applicationF
  application_correct f i b := by
    rw [applicationF_correct model]
    exact (Iff.of_eq (congrFun (congrFun (Classical.choose_spec f.property) i) b)).symm
  setCode _ h := Classical.choose h
  setCode_mem A h i := by
    change idx i ∈ (Classical.choose h : W₀).val ↔ A i
    exact (Iff.of_eq (congrFun (Classical.choose_spec h) i)).symm

end CoreLift

end KYGroundModel.WBaseClosure

#print axioms KYGroundModel.WBaseClosure.liftCodingFromCore
#print axioms KYGroundModel.WBaseClosure.targetNaturals
