import KYPortableTrivialCollapseFrame

/-! An actual symmetric name is a proper ordinary name, with the same
raw code. In particular this transport leaves every checked ground name
literally unchanged. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.Remark32
open InternalLos InternalZF PortableMove KYGroundModel ZFSyntax GroundDischarge GroundHS
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 150000
noncomputable section
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R) (Q G I Inc Act : A)
local notation "z₀" => (InternalOmega.zero R M)
local notation "G₁" => (PortableTrivial.unitGroup R M)
local notation "I₁" => (PortableTrivial.unitIndex R M)
local notation "C₁" => (PortableTrivial.unitIncidence R M)
local notation "A₁" => (PortableTrivial.identityAction R M Q)
local notation "v" => (nativeValues R M Q G I Inc Act)
local notation "w" => (nativeValues R M Q G₁ I₁ C₁ A₁)
local notation "H₀" => (HSCode R nativeLanguage v)
local notation "H₁" => (HSCode R nativeLanguage w)

def ordinaryName (a : H₀) : H₁ := by
  have closed : ClosedHS R M a.val Q G I Inc Act z₀ :=
    (PortableSlice.native_iff_closedHS R M Q G I Inc Act a.val).1 a.property
  have hp : Proper R M Q a.val := proper_of_closedHS R M closed
  exact ⟨a.val,(PortableTrivial.ordinary_guard_exact R M Q a.val).2 hp⟩

theorem ordinaryName_literalCheck {top i : A} (ht : R top Q) (hi : R i I)
    (hg : ∀ g, R g G → CondMove R M Act g top top) (x : A) :
    ordinaryName R M Q G I Inc Act
      (PortableCheck.literalCheck R M Q G I Inc Act top ht i hi hg x) =
    PortableCheck.literalCheck R M Q G₁ I₁ C₁ A₁ top ht z₀
      (PortableTrivial.unitIndex_nonempty R M)
      (fun g h => PortableTrivial.identityAction_fixed R M Q g h top ht) x :=
  Subtype.ext rfl

#print axioms ordinaryName_literalCheck
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.Remark32
