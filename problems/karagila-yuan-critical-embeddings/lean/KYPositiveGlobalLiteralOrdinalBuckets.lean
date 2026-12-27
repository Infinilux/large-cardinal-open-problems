import KYActualBucketChoice
import KYSeedCountableZF
import KYPositiveFromLiftCore
import KYPositiveGlobalLiteralOrdinal
import KYGroundAbsoluteWellOrders

namespace KYGroundModel.Positive
open KYForcingNames
open KaragilaYuan.InternalLos
open UniformSupportChoice.ActualNameBridge
open KYGroundModel.BoundedUltrapower KYGroundModel.WBaseClosure
open GroundDischarge GroundForcing GroundBucketEnumeration ActualBucketChoice
open KYFinalRank
open scoped FirstOrder

universe u v
variable {P I : Type u} {G : Type v} [Preorder P] [Group G] [MulAction G P]
variable (enc : P → ZFSet.{u}) (inj : Function.Injective enc)
variable (V : Set ZFSet.{u}) (hV : ∀ {a b}, a ∈ b → b ∈ V → a ∈ V)
local notation "C" => CanonicalDecoder.codedGround enc inj V hV
variable (M : GroundModelZF (CanonicalDecoder.codedGround enc inj V hV))
variable {H : ℕ → Subgroup G} {F : Set P} {N : Ambient.Target.{u}}
variable (D : Context (CanonicalDecoder.codedGround enc inj V hV) enc H)
local notation "W" => WType (CodedGround.arena (CanonicalDecoder.codedGround enc inj V hV)) (acceptable H) F

include M in
set_option maxHeartbeats 1400000 in
theorem actual_mathlib_coded_global_from_liftCore_literalOrdinalBuckets
    (supportIndex : ∀ n, (D.supports.indexCode n).val = natSet n)
    (labels : GroundOrdinalLabellings C)
    (top : P) (ht : top ∈ F) (htop : ∀ g : G, g • top = top)
    (hH : Antitone H) (hnorm : ∀ n, (H n).Normal)
    (idx : I → ZFSet.{u}) (K : W)
    (idxExact : ∀ a : ZFSet.{u}, a ∈ K.val ↔ ∃ i, idx i = a)
    (J : LiftCore K N)
    (U : W)
    (derived : ∀ A : W, WMem A U ↔ A.val ⊆ K.val ∧ N.rel J.seed (J.j A))
    (indexOrdinal : K.val.IsOrdinal)
    (hω : ωSet ∈ K.val)
    (fixLift : ∀ x : W, WMem x K → Ambient.toZFSet (J.j x).val = x.val)
    (seedValue : Ambient.toZFSet J.seed.val = K.val)
    (model : ZFSyntax.WModelOfZF (WMem (V := (C).arena) (S := acceptable H) (F := F))) :
    ∃ T : Set ZFSet.{u}, TransitivePart T ∧ ZFSyntax.WModelOfZF (fun a b : T => a.val ∈ b.val) ∧
      ∃ e : actualW (C).arena H F ↪ₑ[memLanguage] T,
        (∀ x : W, WMem x K → (e x).val = x.val) ∧
        ((e K).val.IsOrdinal ∧ K.val ∈ (e K).val ∧ (e K).val ≠ K.val) ∧
        (∀ d : W, ∃ target graph : W, target.val = (e d).val ∧
          ∀ z, z ∈ graph.val ↔ ∃ a : W, WMem a d ∧ z = ZFSet.pair a.val (e a).val) ∧
        GlobalUltrapowerLineage idx K U T e ∧
        ActualInternalUltrafilter K U ∧ WCountablyComplete (C).arena H F natSet U := by
  let V₀ := (C).arena
  let X := actualW V₀ H F
  have hX : Tr X := by
    intro a b hab hb
    exact transitive hb hab
  have hModel : ZFSyntax.WModelOfZF (@Mem X) := model
  let empty : W := ⟨∅,GroundDischarge.empty_ground (evaluatedSetCarrier V₀ H F) model⟩
  obtain ⟨power,hPower⟩ := powers_of_zf hX hModel K
  have inK (i : I) : idx i ∈ K.val := (idxExact _).2 ⟨i,rfl⟩
  let O := WCodeOperations_of_modelOfZF V₀ H F model idx K inK
  let L := baseClosure_of_modelOfZF V₀ H F model idx K inK O
  let JJ := liftCodingFromCore model O K inK (fun a h => (idxExact a.val).1 h) J
  have idOK : (groundData O).GraphOK (fun i x => x = JJ.indexCode i) :=
    identityGraph_of_modelOfZF model K inK JJ.indexCode (fun _ => rfl)
  have htrans : K.val.IsTransitive := indexOrdinal.isTransitive
  let omega := omegaBelow K hω
  let nn := naturalBelow K hω
  have derived' (A : W) : WMem A U ↔ WMem A power ∧ N.rel JJ.seed (JJ.j A) :=
    (derived A).trans (((hPower A).symm).and Iff.rfl)
  let sep : WSeparation V₀ H F := fun φ env b => WBaseClosure.modelSep (evaluatedSetCarrier V₀ H F) model φ env b
  let J' := normalizedLift JJ sep
  let bounded : ∀ S hS, (J'.setCode S hS).val ⊆ J'.indexSet.val :=
    normalizedLift_setCode_subset JJ sep
  let U' := internalSeed J' bounded
  have idx_eq (x : W) : WMem x JJ.indexSet ↔ ∃ i, idx i = x.val := idxExact x.val
  have hU := derivedSeed_indexedUltra V₀ H F idx U JJ.indexSet empty rfl idx_eq
    N.rel JJ.j JJ.seed JJ.seedIndex JJ.elementary power hPower derived'
  have hCC := derivedSeed_countablyComplete_of_modelOfZF V₀ H F model U JJ.indexSet omega power nn
    (sourceNaturals K hω) N.rel JJ.j JJ.seed JJ.seedIndex (targetNaturals JJ hω htrans fixLift)
    JJ.elementary hPower derived' JJ.application
    (sequenceApplication model JJ (fun _ => rfl) nn (naturalBelow_inj K hω))
  have equivU := internalSeed_sameU J' bounded (fun _ => rfl) U power hPower derived'
  have sameU (A : W) (ha : WMem A U) : U'.Large (fun i => idx i ∈ A.val) :=
    ((equivU A).1 ha).1
  have uc : UChoice U' :=
    uChoice_concrete_support_buckets enc inj V hV M H D supportIndex labels top ht htop hH hnorm
      model O U K omega rfl idxExact hU hCC U' sameU
  obtain ⟨T,hT,hTZF,e,hFix,hMove,hCode,hLin⟩ :=
    actual_mathlib_coded_global_from_literal_ordinal_seed model U empty L U' J' (internalSeed_derived J' bounded)
      uc equivU (fun _ => rfl) indexOrdinal idOK fixLift seedValue
  exact ⟨T,hT,hTZF,e,hFix,hMove,hCode,hLin,
    actualInternalUltrafilter_of_same U' K U inK equivU,hCC⟩

#print axioms actual_mathlib_coded_global_from_liftCore_literalOrdinalBuckets
include M in
set_option maxHeartbeats 1400000 in
theorem actual_mathlib_coded_global_from_liftCore_literalOrdinalGroundChoice
    (supportIndex : ∀ n, (D.supports.indexCode n).val = natSet n)
    (groundChoice : PriorGroundUltrapower.GroundWellOrdering C)
    (top : P) (ht : top ∈ F) (htop : ∀ g : G, g • top = top)
    (hH : Antitone H) (hnorm : ∀ n, (H n).Normal)
    (idx : I → ZFSet.{u}) (K : W)
    (idxExact : ∀ a : ZFSet.{u}, a ∈ K.val ↔ ∃ i, idx i = a)
    (J : LiftCore K N)
    (U : W)
    (derived : ∀ A : W, WMem A U ↔ A.val ⊆ K.val ∧ N.rel J.seed (J.j A))
    (indexOrdinal : K.val.IsOrdinal)
    (hω : ωSet ∈ K.val)
    (fixLift : ∀ x : W, WMem x K → Ambient.toZFSet (J.j x).val = x.val)
    (seedValue : Ambient.toZFSet J.seed.val = K.val)
    (model : ZFSyntax.WModelOfZF (WMem (V := (C).arena) (S := acceptable H) (F := F))) :
    ∃ T : Set ZFSet.{u}, TransitivePart T ∧ ZFSyntax.WModelOfZF (fun a b : T => a.val ∈ b.val) ∧
      ∃ e : actualW (C).arena H F ↪ₑ[memLanguage] T,
        (∀ x : W, WMem x K → (e x).val = x.val) ∧
        ((e K).val.IsOrdinal ∧ K.val ∈ (e K).val ∧ (e K).val ≠ K.val) ∧
        (∀ d : W, ∃ target graph : W, target.val = (e d).val ∧
          ∀ z, z ∈ graph.val ↔ ∃ a : W, WMem a d ∧ z = ZFSet.pair a.val (e a).val) ∧
        GlobalUltrapowerLineage idx K U T e ∧
        ActualInternalUltrafilter K U ∧ WCountablyComplete (C).arena H F natSet U := by
  exact actual_mathlib_coded_global_from_liftCore_literalOrdinalBuckets enc inj V hV M D supportIndex
    (GroundAbsoluteWellOrders.ordinalLabellings_of_internalGroundChoice C M groundChoice)
    top ht htop hH hnorm idx K idxExact J U derived indexOrdinal hω fixLift seedValue model

#print axioms actual_mathlib_coded_global_from_liftCore_literalOrdinalGroundChoice

end KYGroundModel.Positive
