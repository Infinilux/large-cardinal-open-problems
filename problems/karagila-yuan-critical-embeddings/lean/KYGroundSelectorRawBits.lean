
import KYGroundSelectorCodes
import KYGroundStageChecks

/-! The stage check code graph is not an additional hypothesis for
the selector pipeline. Given actual stage ordinals and raw Cohen
one-bit tuples, both ground name-code graphs are constructed. -/
namespace KYGroundModel.GroundOrbit

open KYForcingNames GroundDischarge KYFinalRank KYEastonCohen
universe u
variable {A : Type u} {I D : A → Type u}
variable {ν : A → Cardinal.{u}} {stage : A → Ordinal.{u}} {cutoffs : Set Ordinal.{u}}
local notation "ℙ" => EastonCondition I D ν stage cutoffs

structure SelectorRawBits (C : CodedGround ℙ) (top : ℙ)
    (codes : ∀ a, D a → ZFSet.{u}) (sel : ∀ a, I a) where
  rowBound : GroundType C
  bits : GroundType C
  bitExact : ∀ n a z, z∈rowBound.val →
      ZFSet.pair (natSet n) (ZFSet.pair (stageCode stage a) z)∈bits.val →
    ∃ (p : ℙ) (b : ZFSet.{u}) (d : D a), z=ZFSet.pair (C.condCode p) b ∧
      (p.localCondition a).val (n,sel a,d)=some true ∧
      C.decode b=some (Name.check top (codes a d))
  bitSome : ∀ (n : ℕ) (a : A) (p : ℙ) (d : D a), (p.localCondition a).val (n,sel a,d)=some true →
    ∃ b, ZFSet.pair (C.condCode p) b∈rowBound.val ∧
      ZFSet.pair (natSet n) (ZFSet.pair (stageCode stage a) (ZFSet.pair (C.condCode p) b))∈bits.val ∧
      C.decode b=some (Name.check top (codes a d))

theorem canonicalSelectorCodes_fromRawBits
    (C : CodedGround ℙ) (M : GroundModelZF C) (DC : RootCoding C)
    {top : ℙ} {codes : ∀ a, D a → ZFSet.{u}} {sel : ∀ a, I a}
    (raw : SelectorRawBits C top codes sel)
    (hstage : coordinateSet stage∈C.ground) (hω : ωSet∈C.ground) :
    Nonempty (FamilyCodeTable C (canonicalPick top codes sel)) := by
  obtain ⟨T,hSome,hExact⟩ := stageChecks_of_groundStageSet C M DC top hstage
  exact canonicalSelectorCodeTable C M DC
    ⟨T,hSome,hExact,raw.rowBound,raw.bits,raw.bitExact,raw.bitSome⟩ hω

#print axioms KYGroundModel.GroundOrbit.canonicalSelectorCodes_fromRawBits
end KYGroundModel.GroundOrbit

