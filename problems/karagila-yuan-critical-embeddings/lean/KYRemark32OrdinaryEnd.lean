import KYRemark32OrdinaryEndReader
import KYRemark32OrdinaryEndReindex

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
set_option autoImplicit false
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

local notation "emb" => ordinaryConditionEquiv R M Q G I Inc Act
local notation "nm" => ordinaryName R M Q G I Inc Act

private theorem ordinary_child_preimage (p : P₁) (a : H₀) (b : H₁)
    (h : R (pair R M p.val b.val) a.val) : ∃ c : H₀, nm c = b := by
  let c : H₀ := ⟨b.val,native_HSCode_child R M Q G I Inc Act a b.val
    ⟨p.val,p.property,h⟩⟩
  exact ⟨c,Subtype.ext (name_raw R M Q G I Inc Act c)⟩

def ordinaryEndExtension (F : Set P₀) (gF : GenericOver (obligations B₀) F)
    (gO : GenericOver (obligations B₁) (ordinaryFilter R M Q G I Inc Act F))
    (meet : ∀ E : A, (∀ p : P₀, ∃ q≤p, R q.val E) → ∃ q∈F, R q.val E) :
    EndExtension (genericMem B₀ F gF) (genericMem B₁ (ordinaryFilter R M Q G I Inc Act F) gO) := by
  let source := readNative R M Q G I Inc Act F gF meet
  let outside := readNative R M Q G₁ I₁ C₁ A₁ (ordinaryFilter R M Q G I Inc Act F) gO
    (ordinaryFilter_meet R M Q G I Inc Act meet)
  exact @EndCore.actualReindexedEnd A P₀ P₁ H₀ H₁
    (codePreorder R nativeLanguage v ls) (codePreorder R nativeLanguage w lt) R M B₀ B₁ F (ordinaryFilter R M Q G I Inc Act F) gF gO nm
    (ordinary_eventualEq R M Q G I Inc Act F)
    (ordinary_eventualMem R M Q G I Inc Act F)
    Subtype.val Subtype.val Subtype.val Subtype.val
    source outside (fun p hp => ⟨(emb).symm p,hp,ordinaryConditionEquiv_symm_val R M Q G I Inc Act p⟩) (name_raw R M Q G I Inc Act)
    (ordinary_child_preimage R M Q G I Inc Act)

theorem ordinaryEndExtension_class (F : Set P₀) (gF : GenericOver (obligations B₀) F)
    (gO : GenericOver (obligations B₁) (ordinaryFilter R M Q G I Inc Act F))
    (meet : ∀ E : A, (∀ p : P₀, ∃ q≤p, R q.val E) → ∃ q∈F, R q.val E) (a : H₀) :
    (ordinaryEndExtension R M Q G I Inc Act F gF gO meet).map (classOf B₀ F gF a)=
      classOf B₁ (ordinaryFilter R M Q G I Inc Act F) gO (nm a) := rfl

theorem ordinaryEndExtension_literalCheck (F : Set P₀) (gF : GenericOver (obligations B₀) F)
    (gO : GenericOver (obligations B₁) (ordinaryFilter R M Q G I Inc Act F))
    (meet : ∀ E : A, (∀ p : P₀, ∃ q≤p, R q.val E) → ∃ q∈F, R q.val E)
    {top i : A} (ht : R top Q) (hi : R i I)
    (hg : ∀ g, R g G → CondMove R M Act g top top) (x : A) :
    (ordinaryEndExtension R M Q G I Inc Act F gF gO meet).map
      (classOf B₀ F gF (PortableCheck.literalCheck R M Q G I Inc Act top ht i hi hg x)) =
    classOf B₁ (ordinaryFilter R M Q G I Inc Act F) gO (PortableCheck.literalCheck R M Q G₁ I₁ C₁ A₁ top ht z₀
      (PortableTrivial.unitIndex_nonempty R M)
      (fun g h => PortableTrivial.identityAction_fixed R M Q g h top ht) x) := by
  refine (ordinaryEndExtension_class R M Q G I Inc Act F gF gO meet
    (PortableCheck.literalCheck R M Q G I Inc Act top ht i hi hg x)).trans ?_
  exact congrArg (classOf B₁ (ordinaryFilter R M Q G I Inc Act F) gO) (ordinaryName_literalCheck R M Q G I Inc Act ht hi hg x)

#print axioms ordinaryEndExtension
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.Remark32
