
import KYConcreteAtomicGraph
import KYGroundAtomicBounds

/-! Actual concrete no-closure theorem with the orbit-sequence name
constructed in the ground from bounded exact atomic membership tables.
The tables are the sole forcing-code input; their common bound is
constructed inside ordinary ground ZF. -/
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

theorem concrete_N_not_countablyClosed_from_groundAtomicTables
    (hν : ∀ a, ℵ₀ ≤ ν a) (hcut : ∀ δ∈cutoffs, ∃ β, β<δ)
    (C : CodedGround ℙ) (M : GroundModelZF C) (DC : RootCoding C)
    (nojunk : PowerNames.NoJunk C) (hωGround : ωSet∈C.ground)
    (Γ : Set ℙ) {κ ζ : Ordinal.{u}}
    (hκ : KYRankGraph.SuccClosed κ) (hStage : ∀ a, stage a<κ)
    (hι : Function.Injective stage) (hκcut : κ∈cutoffs)
    (hω : Ordinal.omega0<κ) (code : ∀ a, D a → ZFSet.{u}) (sel : ∀ a, I a)
    (hI : ∀ a, ν a ≤ #(I a)) (hD : ∀ a, ν a ≤ #(D a))
    (hinj : ∀ a, Function.Injective (code a)) :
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
        (∀ B : GroundType C, B.val.IsTransitive →
          ∃ T : GroundType C, ∀ a∈B.val, ∀ b∈B.val, ∀ q (x y : Name ℙ),
            C.decode a=some x → C.decode b=some y →
            (ZFSet.pair (ZFSet.pair a b) (ZFSet.pair (C.condCode q) (natSet 1))∈T.val ↔ MemForce q x y)) →
        ¬ RelativeCountablyClosed W N := by
  intro V L H W pool top r checkOrd groundAction admC generic N hN e hfix η hη hηOrd high
    d hd m p hp root τ E hroot hτ hsE fixE graph S F allTables
  have groundPair : ∀ x y, V.admits x → V.admits y → V.admits (pairSetName top x y) :=
    fun _ _ => pairSetName_admitted C M DC top
  have admF : ∀ n, V.admits (canonicalPick top code sel n) := by
    intro n
    obtain ⟨a,ha⟩ := F.defined n
    obtain ⟨j,hj,hdec⟩ := F.correct _ _ ha
    have hnj : n=j := natSet_inj hj
    exact ⟨a,(KYGroundModel.GroundHS.pair_components_ground C F.table.property ha).2,hnj.symm ▸ hdec⟩
  have admSeq := orbitSeq_ground_of_boundedMemTables C M DC nojunk p top S F hωGround
    hroot hτ (fun g => fixE g.val g.property) allTables
  exact concrete_N_not_countablyClosed_from_atomic_graph hν hcut V Γ hκ hStage hι hκcut hω
    code sel hI hD hinj r checkOrd groundPair groundAction admC admF generic N hN e hfix η hη
    hηOrd high d hd m p hp E ⟨root.val,root.property,hroot⟩ hsE fixE graph
    ⟨τ.val,τ.property,hτ⟩ admSeq

#print axioms KYFinalRank.concrete_N_not_countablyClosed_from_groundAtomicTables
end KYFinalRank
