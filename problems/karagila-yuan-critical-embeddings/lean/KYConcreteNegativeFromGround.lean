import KYConcreteGroundAtomicIncidence
import KYGroundConcreteGuardAction
import KYConcreteGroundOmega

/-! Section 5 negative endpoint from actual ground codes. The admissible
group action, the support-specific root action graph, the canonical ω
used by selector coding, and all symmetric truth obligations are derived
here, not supplied separately. -/
namespace KYFinalRank

open FirstOrder KYForcingNames UniformSupportChoice UniformSupportChoice.ActualNameBridge
open KYGroundModel KYGroundModel.GroundDischarge KYGroundModel.GroundOrbit
open KYGroundModel.GroundForcing KYGroundModel.GroundNameAction
open Cardinal KYEastonCohen KYCohenNames
open KYForcingNames.Atomic
open KYCohenNames.ChoiceTruth
open scoped FirstOrder Classical

universe u
variable {A : Type u} {I D : A → Type u} {ν : A → Cardinal.{u}}
variable {stage : A → Ordinal.{u}} {cutoffs : Set Ordinal.{u}}
local notation "ℙ" => EastonCondition I D ν stage cutoffs

/-- Derives the actual rank-container obstruction without a supplied
GuardActionTables object, closure of ground-admitted names under
translation, or an abstract GenericOver truth interface. The genuine
coded ground/forcing data, selected value incidence and actual candidate
elementary extension are still explicit hypotheses. -/
theorem concrete_N_not_countablyClosed_from_actual_coded_ground
    (hν : ∀ a, ℵ₀ ≤ ν a) (hcut : ∀ δ∈cutoffs, ∃ β, β<δ)
    (enc : ℙ → ZFSet.{u}) (inj : Function.Injective enc)
    (Vg : Set ZFSet.{u}) (hVg : ∀ {a b}, a∈b → b∈Vg → a∈Vg)
    (M : GroundModelZF (CanonicalDecoder.codedGround enc inj Vg hVg))
    (K : Context (CanonicalDecoder.codedGround enc inj Vg hVg) enc
      (blockFix I (allowedRows I ν stage cutoffs hν hcut)))
    (groupInj : Function.Injective K.supports.groupCode)
    (Γ : Set ℙ) (hn : Γ.Nonempty)
    (up : ∀ {p q}, p ∈ Γ → p ≤ q → q ∈ Γ)
    (dir : ∀ {p q}, p ∈ Γ → q ∈ Γ → ∃ r ∈ Γ, r ≤ p ∧ r ≤ q)
    (meet : ∀ E ∈ GroundConditionSets (CanonicalDecoder.codedGround enc inj Vg hVg) enc,
      (∀ q : ℙ, ∃ r ≤ q, r ∈ E) → ∃ q ∈ Γ, q ∈ E)
    {κ ζ : Ordinal.{u}}
    (hκGround : κ.toZFSet∈Vg) (hStageGround : coordinateSet stage∈Vg)
    (hκ : KYRankGraph.SuccClosed κ) (hStage : ∀ a, stage a<κ)
    (hι : Function.Injective stage) (hκcut : κ∈cutoffs)
    (hω : Ordinal.omega0<κ) (code : ∀ a, D a → ZFSet.{u}) (sel : ∀ a, I a)
    (hI : ∀ a, ν a ≤ #(I a)) (hD : ∀ a, ν a ≤ #(D a))
    (hinj : ∀ a, Function.Injective (code a)) :
    let C := CanonicalDecoder.codedGround enc inj Vg hVg
    let V := C.arena
    let L := allowedRows I ν stage cutoffs hν hcut
    let H := blockFix I L
    let W := ConcreteW V L Γ
    let top : ℙ := topCondition hν hcut
    ∀ (r : CanonicalReady V L Γ κ top code sel)
      (_admC : V.admits (globalFamily top code))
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
        SelectedOneBits C code sel →
        ¬ RelativeCountablyClosed W N := by
  intro C V L H W top r admC N hN e hfix η hη hηOrd high
    d hd m p hp root E hroot hηGround hsE fixE graph raw
  have hωGround : ωSet ∈ Vg := by
    rw [← omega_eq_ωSet]
    exact actual_omega_in_ground C M
  have groundAction (g : L) (x : Name ℙ) (hx : V.admits x) : V.admits (g • x) :=
    canonicalGround_smul_admitted enc inj Vg hVg M g (K.actions.specialize C enc H K.supports g) x hx
  have generic := genericOver_of_ground_globalMeeting enc inj Vg hVg M H K Γ hn up dir meet
  obtain ⟨actions⟩ := guardActionTables_from_groundZF enc inj Vg hVg M H K groupInj m root
  exact concrete_N_not_countablyClosed_from_groundValueIncidence hν hcut enc inj Vg hVg M
    K.poset.conditions.1 K.poset.conditions.2 K.poset.complete hωGround Γ
    hκGround hStageGround hκ hStage hι hκcut hω code sel hI hD hinj r groundAction admC generic
    N hN e hfix η hη hηOrd high d hd m p hp root E hroot hηGround hsE fixE graph actions raw

#print axioms concrete_N_not_countablyClosed_from_actual_coded_ground

end KYFinalRank
