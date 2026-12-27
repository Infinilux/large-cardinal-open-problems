
import KYConcreteGroundAtomic
import KYGroundAtomicRuleOrbit

/-! The concrete Section 5 no-closure argument over the canonical
ground decoder, with forcing lookup tables supplied by the actual
recursive ground construction. -/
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
theorem concrete_N_not_countablyClosed_from_groundAtomicCodes
    (hν : ∀ a, ℵ₀ ≤ ν a) (hcut : ∀ δ∈cutoffs, ∃ β, β<δ)
    (enc : ℙ → ZFSet.{u}) (inj : Function.Injective enc)
    (Vg : Set ZFSet.{u}) (hVg : ∀ {a b}, a∈b → b∈Vg → a∈Vg)
    (M : GroundModelZF (CanonicalDecoder.codedGround enc inj Vg hVg))
    (conditions : ZFSet.{u}) (hc : conditions∈Vg) (hcond : ∀ q : ℙ, enc q∈conditions)
    (hωGround : ωSet∈Vg)
    (Γ : Set ℙ) {κ ζ : Ordinal.{u}}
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
      (_checkOrd : ∀ β<κ, V.admits (Name.check top β.toZFSet))
      (_groundAction : ∀ (g : L) x, V.admits x → V.admits (g • x))
      (_admC : V.admits (globalFamily top code))
      (_generic : GenericOver (KYForcingNames.FirstOrder.obligations pool pool) Γ)
      (N : Set ZFSet.{u}) (_hN : TransitivePart N) (e : rankPart W κ ↪ₑ[memLanguage] N),
      (∀ (b : rankPart W κ) (β : Ordinal.{u}), β<κ → b.val=β.toZFSet → (e b).val=b.val) →
      ∀ (η : N), η.val ∈ (e (⟨coordinateSet stage,r.coord_mem⟩ : rankPart W κ)).val →
      η.val=ζ.toZFSet → κ≤ζ →
      ∀ (d : ZFSet.{u}), ZFSet.pair η.val d ∈ (e (⟨Name.val Γ (globalFamily top code),r.family_mem⟩ : rankPart W κ)).val →
      ∀ (m : ℕ) (p : ℙ), p∈Γ →
      ∀ (root τ : GroundType C) (E : Name ℙ), C.decode root.val=some E →
        C.decode τ.val=some (Name.check top η.val) →
        Name.HS (acceptable H) E →
        (∀ g ∈ H m, g • E=E) →
        RepresentsElementaryGraph e (Name.val Γ E) →
        GuardActionTables C DC (H m) root →
        FamilyCodeTable C (canonicalPick top code sel) →
        ¬ RelativeCountablyClosed W N := by
  intro C DC V L H W pool top r checkOrd groundAction admC generic N hN e hfix η hη hηOrd high
    d hd m p hp root τ E hroot hτ hsE fixE graph S F
  let pos : GroundAtomic.PosetCodes C enc :=
    ⟨⟨conditions,hc⟩,S.orderGraph,hcond,S.conditions_exact,S.ord⟩
  exact concrete_N_not_countablyClosed_from_groundAtomicTables hν hcut C M DC
    (CanonicalDecoder.codedGround_noJunk enc inj Vg hVg) hωGround Γ hκ hStage hι hκcut hω
    code sel hI hD hinj r checkOrd groundAction admC generic N hN e hfix η hη hηOrd high d hd m p hp
    root τ E hroot hτ hsE fixE graph S F (exactBoundedMemTables_of_codes enc inj Vg hVg M pos)

#print axioms KYFinalRank.concrete_N_not_countablyClosed_from_groundAtomicCodes
end KYFinalRank
