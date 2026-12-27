import KYActualSupportRanges
import KYGroundBucketEnumeration
import KYConcreteGroundOmega
import KYWFamilyFormation

/-! The paper's support-ranges in the actual evaluated symmetric model,
with ground-coded ordinal enumerations for its individual rows. -/
namespace KYGroundModel.ActualBucketChoice

open KYForcingNames
open UniformSupportChoice (FixedAt)
open UniformSupportChoice.ActualNameBridge
open GroundDischarge GroundHS GroundOrbit GroundForcing
open ActualSupportRanges GroundBucketEnumeration SemanticBucketChoice
open KaragilaYuan.InternalLos
open KYFinalRank (ωSet natSet)
open scoped Classical

universe u v
variable {P I : Type u} {G : Type v} [Preorder P] [Group G] [MulAction G P]
variable (enc : P → ZFSet.{u}) (inj : Function.Injective enc)
variable (V : Set ZFSet.{u}) (hV : ∀ {a b}, a ∈ b → b ∈ V → a ∈ V)
local notation "C" => CanonicalDecoder.codedGround enc inj V hV
variable (M : GroundModelZF (CanonicalDecoder.codedGround enc inj V hV)) (H : ℕ → Subgroup G)
variable (D : Context (CanonicalDecoder.codedGround enc inj V hV) enc H)
variable {F : Set P}
local notation "W" => WType (CodedGround.arena (CanonicalDecoder.codedGround enc inj V hV)) (acceptable H) F
local notation "Cw" => evaluatedSetCarrier (CodedGround.arena (CanonicalDecoder.codedGround enc inj V hV)) H F

include M in
set_option maxHeartbeats 850000 in
theorem concrete_support_buckets
    (supportIndex : ∀ n, (D.supports.indexCode n).val = natSet n)
    (labels : GroundOrdinalLabellings C)
    (top : P) (ht : top ∈ F) (htop : ∀ g : G, g • top = top)
    (hH : Antitone H) (hnorm : ∀ n, (H n).Normal)
    (model : ZFSyntax.WModelOfZF (WMem (V := (C).arena) (S := acceptable H) (F := F)))
    (idx : I → ZFSet.{u}) (K : W) (inK : ∀ i, idx i ∈ K.val)
    (A : W) (ha : ∀ i, ∃ y : W, ZFSet.pair (idx i) y.val ∈ A.val) :
    ∃ S : BucketFamily Cw, ∀ i, ∃ n, hit Cw A (S.range n) (idx i) := by
  let RR := CanonicalDecoder.rootCoding enc inj V hV D.poset.conditions.val D.poset.conditions.property
    D.poset.complete
  have NJ : PowerNames.NoJunk C := CanonicalDecoder.codedGround_noJunk enc inj V hV
  have hω : ωSet ∈ V := omega_eq_ωSet ▸ actual_omega_in_ground C M
  obtain ⟨TT⟩ := derive_natCheckTable C M RR top hω
  let rel (i : I) (x : W) : Prop := ZFSet.pair (idx i) x.val ∈ A.val
  obtain ⟨family,X,hFam,hHS,hrows,_hfun,hVals⟩ :=
    wFamilyFormation_of_modelOfZF (C).arena H F model idx K inK rel ⟨A,rfl⟩ ha
  obtain ⟨c,hc,hdecode⟩ := hFam
  obtain ⟨b⟩ := bucketRoots_ground enc inj V hV M H D supportIndex top TT hω family ⟨c,hc⟩ hdecode
  obtain ⟨m,hm⟩ := ((Name.hs_iff _ _).1 hHS).1
  obtain ⟨lab⟩ := labels b.bound
  let ranges : ℕ → W := b.rangeObj hnorm htop hHS m hm
  let seq : W := b.seqObj hH hnorm htop hHS m hm
  let B : BucketFamily Cw :=
    { seq := seq
      range := ranges
      row := fun x n => b.rowObj_exact hH hnorm htop hHS m hm ht x n
      ordered := fun n =>
        actual_bucket_enumeration C M RR NJ top ht htop H hH n b.bound (b.row n) lab
          (bucketName H top family n) (bucketName_hs H top family hnorm htop hHS n m hm) (b.decode n)
          (fun p a he => ((entries_bucketName H top family n p a).1 he).1)
          (fun p a he => ((entries_bucketName H top family n p a).1 he).2.2) (b.inside n) }
  refine ⟨B,?_⟩
  intro i
  obtain ⟨x,hx⟩ := ha i
  have hu : x.val ∈ X i := (hVals i x.val).2 ⟨x,hx,rfl⟩
  obtain ⟨a,hdesc,heq⟩ := val_family_member_descendant F (hrows i) hu
  have hdesc' : a ∈ Name.descendants family := Relation.reflTransGen_swap.1 hdesc
  have has := Name.descendants_hs hHS hdesc'
  obtain ⟨n,hfixed⟩ := ((Name.hs_iff _ _).1 has).1
  refine ⟨n,x,?_,hx⟩
  change x.val ∈ Name.val F (bucketName H top family n)
  exact (val_bucketName H top ht family n x.val).2 ⟨a,⟨hdesc',hfixed⟩,heq⟩

include M in
set_option maxHeartbeats 850000 in
theorem uChoice_concrete_support_buckets
    (supportIndex : ∀ n, (D.supports.indexCode n).val = natSet n)
    (labels : GroundOrdinalLabellings C)
    (top : P) (ht : top ∈ F) (htop : ∀ g : G, g • top = top)
    (hH : Antitone H) (hnorm : ∀ n, (H n).Normal)
    (model : ZFSyntax.WModelOfZF (WMem (V := (C).arena) (S := acceptable H) (F := F)))
    {idx : I → ZFSet.{u}} (O : WCodeOperations (C).arena H F idx)
    (U K Ω : W) (hΩ : Ω.val = ωSet)
    (hk : ∀ z, z ∈ K.val ↔ ∃ i, idx i = z)
    (hU : WIndexedUltra (C).arena H F idx U)
    (hCC : WCountablyComplete (C).arena H F natSet U)
    (𝒰 : InternalU (groundData O))
    (same : ∀ a : W, WMem a U → 𝒰.Large (fun i => idx i ∈ a.val)) :
    UChoice 𝒰 := by
  exact uChoice_of_buckets model O U K Ω hΩ hk hU hCC 𝒰 same
    (concrete_support_buckets enc inj V hV M H D supportIndex labels top ht htop hH hnorm model idx K
      (fun i => (hk _).2 ⟨i,rfl⟩))

#print axioms concrete_support_buckets
#print axioms uChoice_concrete_support_buckets

end KYGroundModel.ActualBucketChoice
