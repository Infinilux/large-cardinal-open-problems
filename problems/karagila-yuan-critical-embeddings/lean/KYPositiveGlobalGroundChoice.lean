import KYPositiveGlobalOrdinalBuckets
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
theorem actual_mathlib_coded_global_from_liftCore_groundChoice
    (supportIndex : ∀ n, (D.supports.indexCode n).val = natSet n)
    (groundChoice : PriorGroundUltrapower.GroundWellOrdering C)
    (top : P) (ht : top ∈ F) (htop : ∀ g : G, g • top = top)
    (hH : Antitone H) (hnorm : ∀ n, (H n).Normal)
    (idx : I → ZFSet.{u}) (K : W)
    (idxExact : ∀ a : ZFSet.{u}, a ∈ K.val ↔ ∃ i, idx i = a)
    (J : LiftCore K N)
    (U : W)
    (derived : ∀ A : W, WMem A U ↔ A.val ⊆ K.val ∧ N.rel J.seed (J.j A))
    {κ : Cardinal.{u}} (indexOrdinal : K.val = κ.ord.toZFSet)
    (indexInfinite : Ordinal.omega0 < κ.ord)
    (fixLift : ∀ x : W, WMem x K → Ambient.toZFSet (J.j x).val = x.val)
    (seedValue : Ambient.toZFSet J.seed.val = κ.ord.toZFSet)
    (model : ZFSyntax.WModelOfZF (WMem (V := (C).arena) (S := acceptable H) (F := F))) :
    ∃ T : Set ZFSet.{u}, TransitivePart T ∧ ZFSyntax.WModelOfZF (fun a b : T => a.val ∈ b.val) ∧
      ∃ e : actualW (C).arena H F ↪ₑ[memLanguage] T,
        (∀ x : W, WMem x K → (e x).val = x.val) ∧
        ((e K).val.IsOrdinal ∧ κ.ord.toZFSet ∈ (e K).val ∧ (e K).val ≠ K.val) ∧
        (∀ d : W, ∃ target graph : W, target.val = (e d).val ∧
          ∀ z, z ∈ graph.val ↔ ∃ a : W, WMem a d ∧ z = ZFSet.pair a.val (e a).val) ∧
        GlobalUltrapowerLineage idx K U T e ∧
        ActualInternalUltrafilter K U ∧ WCountablyComplete (C).arena H F natSet U := by
  exact actual_mathlib_coded_global_from_liftCore_ordinalBuckets enc inj V hV M D supportIndex
    (GroundAbsoluteWellOrders.ordinalLabellings_of_internalGroundChoice C M groundChoice)
    top ht htop hH hnorm idx K idxExact J U derived indexOrdinal indexInfinite fixLift seedValue model

#print axioms actual_mathlib_coded_global_from_liftCore_groundChoice
end KYGroundModel.Positive
