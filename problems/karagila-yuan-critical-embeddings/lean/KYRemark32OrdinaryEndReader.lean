import KYRemark32OrdinaryEventual
import KYPortableTailQuotient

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
set_option maxHeartbeats 330000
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
local notation "ls" => native_code_laws R M Q G I Inc Act
local notation "lt" => (native_code_laws R M Q G₁ I₁ C₁ A₁)
local notation "B₀" => codeFrame R nativeLanguage v ls
local notation "B₁" => codeFrame R nativeLanguage w lt
local instance : Preorder P₀ := codePreorder R nativeLanguage v ls
local instance : Preorder P₁ := codePreorder R nativeLanguage w lt

theorem readNative (F : Set P₀) (gF : GenericOver (obligations B₀) F)
    (meet : ∀ E : A, (∀ p : P₀, ∃ q≤p, R q.val E) → ∃ q∈F, R q.val E) :
    PortableTail.RootReader R M B₀ F gF Subtype.val Subtype.val := by
  constructor
  intro y a
  exact @root_eval_atomic_ground A R M 5 nativeHSGuard Q (canonicalTags R M)
    ![G,I,Inc,Act,z₀] ⟨ls⟩ a
    (fun p b hb => native_HSCode_child R M Q G I Inc Act a b ⟨p.val,p.property,hb⟩)
    F gF meet y

#print axioms readNative
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.Remark32
