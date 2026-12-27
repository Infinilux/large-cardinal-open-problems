import KYConcreteGuardedGraph
import KYHighRow
import KYOrdinalAdmission

/-! A moving κ now supplies the high coordinate and its row, and the
row index is a ground ordinal because it is in the internal embedding
graph. The remaining ground admission is for actual name constructors,
especially the entire countable glued sequence. -/
namespace KYFinalRank

open FirstOrder KYForcingNames UniformSupportChoice UniformSupportChoice.ActualNameBridge
open KYGroundModel Cardinal KYEastonCohen KYCohenNames
open KYForcingNames.Atomic
open KYCohenNames.ChoiceTruth
open scoped FirstOrder Classical

universe u
variable {A : Type u} {I D : A → Type u} {ν : A → Cardinal.{u}}
variable {stage : A → Ordinal.{u}} {cutoffs : Set Ordinal.{u}}
local notation "ℙ" => EastonCondition I D ν stage cutoffs

theorem concrete_critical_obstruction
    (hν : ∀ a, ℵ₀ ≤ ν a) (hcut : ∀ δ∈cutoffs, ∃ β, β<δ)
    (C : CodedGround ℙ) (Γ : Set ℙ) {κ : Ordinal.{u}}
    (hκ : KYRankGraph.SuccClosed κ) (hStage : ∀ a, stage a<κ)
    (hCof : ∀ β<κ, ∃ a, β<stage a)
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
    ∀ (_r : CanonicalReady V L Γ κ top code sel)
      (_ordCheck : ∀ β ≤ κ, V.admits (Name.check top β.toZFSet))
      (_groundPair : ∀ x y, V.admits x → V.admits y → V.admits (pairSetName top x y))
      (_groundAction : ∀ (g : L) x, V.admits x → V.admits (g • x))
      (_admC : V.admits (globalFamily top code))
      (_admF : ∀ n, V.admits (canonicalPick top code sel n))
      (_rankGround : ∀ c ∈ C.ground, c.rank.toZFSet ∈ C.ground)
      (_checkGround : ∀ a ∈ C.ground, V.admits (Name.check top a))
      (_generic : GenericOver (KYForcingNames.FirstOrder.obligations pool pool) Γ)
      (N : Set ZFSet.{u}) (_hN : TransitivePart N) (e : rankPart W κ ↪ₑ[memLanguage] N),
      (∀ (b : rankPart W κ) (β : Ordinal.{u}), β<κ →
          b.val=β.toZFSet → (e b).val=b.val) →
      (∀ b : rankPart W κ, b.val = κ.toZFSet → (e b).val ≠ b.val) →
      ∀ (m : ℕ) (p : ℙ), p∈Γ →
      ∀ E : Name ℙ, V.admits E → Name.HS (acceptable H) E →
        (∀ g ∈ H m, g • E=E) →
        RepresentsElementaryGraph e (Name.val Γ E) →
        (∀ η ∈ C.ground, η.IsOrdinal →
          V.admits (orbitSeqName H m p top
            (fun n => Name.nestedValueName pool E (canonicalPick top code sel n) (Name.check top η)))) →
        ¬ RelativeCountablyClosed W N := by
  intro V L H W pool top r ordCheck groundPair groundAction admC admF rankGround checkGround
    generic N hN e hfix hmove m p hp E admE hsE fixE hGraph admSeq
  have ht : top ∈ Γ := generic.up hp (top_greatest hν hcut p)
  have hTopAll (g : Rows I) : g • top = top := smul_top hν hcut g
  have hW : TransitivePart W := fun _ _ h hW => KYGroundModel.transitive hW h
  let K : rankPart W κ :=
    ⟨κ.toZFSet,ordinal_rankPart V L ht hTopAll le_rfl (ordCheck κ le_rfl)⟩
  let coord : rankPart W κ := ⟨coordinateSet stage,r.coord_mem⟩
  let family : rankPart W κ := ⟨Name.val Γ (globalFamily top code),r.family_mem⟩
  let f : rankPart W κ := ⟨Name.val Γ (canonicalPick top code sel 0),r.pick_mem 0⟩
  have hn : (0 : Ordinal.{u}) ≤ κ := bot_le
  let i : rankPart W κ := ⟨(0 : Ordinal.{u}).toZFSet,
    ordinal_rankPart V L ht hTopAll hn (ordCheck 0 hn)⟩
  have hSel : SelectsAtEveryCoord coord.val family.val f.val i.val := by
    change SelectsAtEveryCoord _ _ _ (0 : Ordinal.{u}).toZFSet
    rw [show (0 : Ordinal.{u}).toZFSet = natSet 0 from (by simp [natSet])]
    exact canonical_source_selects ht code sel 0
  obtain ⟨ζ,η,d,hη,hηOrd,hhigh,hd⟩ := high_row_from_critical hW hN e
    coord K family f i rfl (hmove K rfl) hfix (coordinateSet_subset stage hStage)
    (coordinateSet_unbounded stage hCof) hSel
  have hηO : η.val.IsOrdinal := hηOrd.symm ▸ ZFSet.isOrdinal_toZFSet ζ
  have hEq : ZFSet.pair coord.val (e coord).val ∈ Name.val Γ E :=
    (hGraph coord (e coord).val).2 rfl
  have hEW : Name.val Γ E ∈ W := ⟨E,admE,hsE,rfl⟩
  have hPairW := hW hEq hEW
  have hMinor : ({coord.val,(e coord).val} : ZFSet.{u}) ∈
    ZFSet.pair coord.val (e coord).val := ZFSet.mem_pair.2 (Or.inr rfl)
  have hMinorW := hW hMinor hPairW
  have hValueW := hW (ZFSet.mem_pair.2 (Or.inr rfl)) hMinorW
  have hηW : η.val ∈ W := hW hη hValueW
  have hηG := ordinal_in_ground C rankGround (acceptable H) Γ η.val hηW hηO
  exact concrete_N_not_countablyClosed_from_graph hν hcut V Γ hκ hStage hι hκcut
    hω code sel hI hD hinj r (fun β hβ => ordCheck β hβ.le) groundPair groundAction
    admC admF generic N hN e hfix η hη hηOrd hhigh d hd m p hp E admE hsE fixE hGraph
    (checkGround η.val hηG) (admSeq η.val hηG hηO)

#print axioms concrete_critical_obstruction

end KYFinalRank
