import KYRemark32OrdinaryEnd
import KYRemark32OwnershipBridge
import KYRemark32SelectFunction
import KYRemark32SelectDecisions
import KYRemark32OrdinaryZF
import KYSyntacticCollapseReady

/-! Short function graphs in the ordinary extension descend into
the native symmetric model, without changing its generic. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.Remark32
open InternalLos InternalZF InternalSeed InternalFoundation
open KYGroundModel ZFSyntax GroundDischarge GroundHS PortableMove PortableCheck PortableSlice PortableTrivial
open KYGroundModel.PortableMeasure (NamedChoice)
open KYForcingNames.Atomic (GenericOver)
set_option Elab.async false
set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
noncomputable section
universe u
variable {A : Type u} [hCount : Countable A] (R : A → A → Prop) (M : WModelOfZF R)
variable (Q G I Inc Act : A)
local notation "z" => InternalOmega.zero R M
local notation "d" => nativeValues R M Q G I Inc Act
local notation "do₁" => nativeValues R M Q (unitGroup R M) (unitIndex R M) (unitIncidence R M) (identityAction R M Q)
local notation "laws₁" => native_code_laws R M Q (unitGroup R M) (unitIndex R M) (unitIncidence R M) (identityAction R M Q)
local notation "P₀" => Cond R nativeLanguage d
local notation "P₁" => Cond R nativeLanguage do₁
local notation "A₀" => HSCode R nativeLanguage d
local notation "A₁" => HSCode R nativeLanguage do₁
local notation "B₀" => codeFrame R nativeLanguage d (native_code_laws R M Q G I Inc Act)
local notation "B₁" => codeFrame R nativeLanguage do₁ laws₁
local instance : Preorder P₀ := codePreorder R nativeLanguage d (native_code_laws R M Q G I Inc Act)

local instance : Preorder P₁ := codePreorder R nativeLanguage do₁ laws₁

include hCount in
theorem ordinary_ownership_through
    (ht : R z Q) (htop : ∀ p, R p Q → le R p z) (p : P₁) : ∃ E : Set P₁, p∈E ∧
      ∃ g : GenericOver (obligations B₁) E, WModelOfZF (genericMem B₁ E g) ∧
        ∀ y : A, (∀ p : P₁, ∃ q≤p, R q.val y) → ∃ q∈E, R q.val y := by
  obtain ⟨H,hp,hH,mH⟩ := exists_native_generic_meeting R M Q (unitGroup R M) (unitIndex R M)
      (unitIncidence R M) (identityAction R M Q) p
  exact ⟨H,hp,hH,ordinary_generic_ZF_of_top R M Q ht htop H hH,mH⟩

#print axioms ordinary_ownership_through
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.Remark32
