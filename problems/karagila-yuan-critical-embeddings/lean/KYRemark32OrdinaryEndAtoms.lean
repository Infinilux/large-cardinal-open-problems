import KYRemark32RawAtomRetag
import KYRemark32OrdinaryEndGeneric
import KYRemark32OrdinaryEndNames

/-! The symmetric term quotient is an end submodel of the ordinary
proper-name quotient of the same generic. The atom table never depends
on the hereditary-name guard. Endness uses the surviving direct children
of an actual symmetric name. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.Remark32
open InternalLos InternalZF PortableMove
open KYGroundModel ZFSyntax GroundDischarge GroundHS
open KYForcingNames.Atomic (GenericOver)
open scoped Classical
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 150000
noncomputable section
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)
variable (Q G I Inc Act : A)
local notation "z₀" => InternalOmega.zero R M
local notation "G₁" => PortableTrivial.unitGroup R M
local notation "I₁" => PortableTrivial.unitIndex R M
local notation "C₁" => PortableTrivial.unitIncidence R M
local notation "A₁" => PortableTrivial.identityAction R M Q
local notation "v" => nativeValues R M Q G I Inc Act
local notation "w" => (nativeValues R M Q G₁ I₁ C₁ A₁)
local notation "P₀" => Cond R nativeLanguage v
local notation "P₁" => Cond R nativeLanguage w
local notation "H₀" => HSCode R nativeLanguage v
local notation "H₁" => HSCode R nativeLanguage w
theorem name_raw (a : H₀) :
    (ordinaryName R M Q G I Inc Act a).val = a.val := by
  unfold ordinaryName
  rfl

theorem ordinary_eqAtom (p : P₀) (a b : H₀) :
    EqAtom R nativeLanguage w (ordinaryConditionEquiv R M Q G I Inc Act p)
      (ordinaryName R M Q G I Inc Act a) (ordinaryName R M Q G I Inc Act b) ↔ EqAtom R nativeLanguage v p a b :=
  @raw_eq_retag A R M 5 nativeHSGuard Q (canonicalTags R M)
    ![G,I,Inc,Act,z₀] ![G₁,I₁,C₁,A₁,z₀] p a b
    (ordinaryConditionEquiv R M Q G I Inc Act p)
    (ordinaryName R M Q G I Inc Act a)
    (ordinaryName R M Q G I Inc Act b)
    (ordinaryConditionEquiv_val R M Q G I Inc Act p)
    (name_raw R M Q G I Inc Act a)
    (name_raw R M Q G I Inc Act b)

theorem ordinary_memAtom (p : P₀) (a b : H₀) :
    MemAtom R nativeLanguage w (ordinaryConditionEquiv R M Q G I Inc Act p)
      (ordinaryName R M Q G I Inc Act a) (ordinaryName R M Q G I Inc Act b) ↔ MemAtom R nativeLanguage v p a b :=
  @raw_mem_retag A R M 5 nativeHSGuard Q (canonicalTags R M)
    ![G,I,Inc,Act,z₀] ![G₁,I₁,C₁,A₁,z₀] p a b
    (ordinaryConditionEquiv R M Q G I Inc Act p)
    (ordinaryName R M Q G I Inc Act a)
    (ordinaryName R M Q G I Inc Act b)
    (ordinaryConditionEquiv_val R M Q G I Inc Act p)
    (name_raw R M Q G I Inc Act a)
    (name_raw R M Q G I Inc Act b)


#print axioms ordinary_eqAtom
#print axioms ordinary_memAtom
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.Remark32
