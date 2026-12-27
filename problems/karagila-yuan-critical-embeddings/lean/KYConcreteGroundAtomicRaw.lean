
import KYConcreteGroundAtomicCodes
import KYGroundSelectorRawBits

/-! The actual concrete section 5 no-closure theorem exposed at
the raw model-code boundary: no blanket ground check-name admission
or canonical-selector code graph is assumed. -/
namespace KYFinalRank

open FirstOrder KYForcingNames UniformSupportChoice UniformSupportChoice.ActualNameBridge
open KYGroundModel KYGroundModel.GroundDischarge KYGroundModel.GroundOrbit
open Cardinal KYEastonCohen KYCohenNames
open KYForcingNames.Atomic
open KYCohenNames.ChoiceTruth
open scoped FirstOrder Classical

universe u
variable {A : Type u} {I D : A → Type u} {ν : A → Cardinal.{u}}
variable {stage : A → Ordinal.{u}} {cutoffs : Set Ordinal.{u}}
local notation "ℙ" => EastonCondition I D ν stage cutoffs
theorem concrete_N_not_countablyClosed_from_rawGroundCodes
    (hν : ∀ a, ℵ₀ ≤ ν a) (hcut : ∀ δ∈cutoffs, ∃ β, β<δ)
    (enc : ℙ → ZFSet.{u}) (inj : Function.Injective enc)
    (Vg : Set ZFSet.{u}) (hVg : ∀ {a b}, a∈b → b∈Vg → a∈Vg)
    (M : GroundModelZF (CanonicalDecoder.codedGround enc inj Vg hVg))
    (conditions : ZFSet.{u}) (hc : conditions∈Vg) (hcond : ∀ q : ℙ, enc q∈conditions)
    (hωGround : ωSet∈Vg)
    (Γ : Set ℙ) {κ ζ : Ordinal.{u}}
    (hκGround : κ.toZFSet∈Vg) (hStageGround : coordinateSet stage∈Vg)
    (hκ : KYRankGraph.SuccClosed κ) (hStage : ∀ a, stage a<κ)
    (hι : Function.Injective stage) (hκcut : κ∈cutoffs)
    (hω : Ordinal.omega0<κ) (code : ∀ a, D a → ZFSet.{u}) (sel : ∀ a, I a)
    (hI : ∀ a, ν a ≤ #(I a)) (hD : ∀ a, ν a ≤ #(D a))
    (hinj : ∀ a, Function.Injective (code a)) :
    let C := CanonicalDecoder.codedGround enc inj Vg hVg
    let DC := CanonicalDecoder.rootCoding enc inj Vg hVg conditions hc hcond
    let V := C.arena
    let L := allowedRows I ν stage cutoffs hν hcut
    let H := blockFix I L
    let W := ConcreteW V L Γ
    let pool := concretePool hν hcut V
    let top : ℙ := topCondition hν hcut
    ∀ (r : CanonicalReady V L Γ κ top code sel)
      (_groundAction : ∀ (g : L) x, V.admits x → V.admits (g • x))
      (_admC : V.admits (globalFamily top code))
      (_generic : GenericOver (KYForcingNames.FirstOrder.obligations pool pool) Γ)
      (N : Set ZFSet.{u}) (_hN : TransitivePart N) (e : rankPart W κ ↪ₑ[memLanguage] N),
      (∀ (b : rankPart W κ) (β : Ordinal.{u}), β<κ → b.val=β.toZFSet → (e b).val=b.val) →
      ∀ (η : N), η.val ∈ (e (⟨coordinateSet stage,r.coord_mem⟩ : rankPart W κ)).val →
      η.val=ζ.toZFSet → κ≤ζ →
      ∀ (d : ZFSet.{u}), ZFSet.pair η.val d ∈ (e (⟨Name.val Γ (globalFamily top code),r.family_mem⟩ : rankPart W κ)).val →
      ∀ (m : ℕ) (p : ℙ), p∈Γ →
      ∀ (root : GroundType C) (E : Name ℙ), C.decode root.val=some E →
        η.val∈Vg →
        Name.HS (acceptable H) E →
        (∀ g ∈ H m, g • E=E) →
        RepresentsElementaryGraph e (Name.val Γ E) →
        GuardActionTables C DC (H m) root →
        SelectorRawBits C top code sel →
        ¬ RelativeCountablyClosed W N := by
  intro C DC V L H W pool top r groundAction admC generic N hN e hfix η hη hηOrd high
    d hd m p hp root E hroot hηGround hsE fixE graph S raw
  obtain ⟨F⟩ := canonicalSelectorCodes_fromRawBits C M DC raw hStageGround hωGround
  let q : GroundType C := ⟨C.condCode top,C.transitive (DC.conditionMem top) DC.conditionGround⟩
  let x : GroundType C := ⟨η.val,hηGround⟩
  let τ : GroundType C := ⟨GroundCheck.checkCode q.val x.val,GroundCheck.checkCode_ground C M q x⟩
  have hτ : C.decode τ.val=some (Name.check top η.val) := GroundCheck.checkCode_decodes C M DC top x
  have hcheck : ∀ β<κ, V.admits (Name.check top β.toZFSet) := by
    intro β hβ
    exact GroundCheck.arbitrary_checkName_admitted C M DC top
      (C.transitive (Ordinal.toZFSet_mem_toZFSet_iff.mpr hβ) hκGround)
  exact concrete_N_not_countablyClosed_from_groundAtomicCodes hν hcut enc inj Vg hVg M
    conditions hc hcond hωGround Γ hκ hStage hι hκcut hω code sel hI hD hinj r hcheck groundAction admC
    generic N hN e hfix η hη hηOrd high d hd m p hp root τ E hroot hτ hsE fixE graph S F

#print axioms KYFinalRank.concrete_N_not_countablyClosed_from_rawGroundCodes
end KYFinalRank
