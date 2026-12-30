import KYRemark32OwnershipTransport
import KYRemark32NativeOwnershipThrough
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
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
noncomputable section
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)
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

theorem prepare_short_selector_name
    (F : Set P₀) (hF : GenericOver (obligations B₀) F)
    (fo : GenericOver (obligations B₁) (ordinaryFilter R M Q G I Inc Act F))
    (N : WModelOfZF (genericMem B₁ (ordinaryFilter R M Q G I Inc Act F) fo))
    (meet : ∀ y : A, (∀ p : P₀, ∃ q≤p, R q.val y) → ∃ q∈F, R q.val y)
    (AC : NamedChoice R M) {i₀ μ : A}
    (ht : R z Q) (htop : ∀ p, R p Q → le R p z)
    (hAct : ∀ g, R g G → CondMove R M Act g z z)
    (hi₀ : R i₀ I)
    (X : GenericModel B₀ F hF)
    (f : GenericModel B₁ (ordinaryFilter R M Q G I Inc Act F) fo)
    (hf : FunctionCode (genericMem B₁ (ordinaryFilter R M Q G I Inc Act F) fo) N f
      ((ordinaryEndExtension R M Q G I Inc Act F hF fo meet).map
        (classOf B₀ F hF (literalCheck R M Q G I Inc Act z ht i₀ hi₀ hAct μ)))
      ((ordinaryEndExtension R M Q G I Inc Act F hF fo meet).map X)) :
    let Fo := ordinaryFilter R M Q G I Inc Act F
    let S := genericMem B₁ Fo fo
    let valO := classOf B₁ Fo fo
    let ckO := ordinaryCheckedCode R M Q z ht Fo fo
    let nm := ordinaryName R M Q G I Inc Act
    ∃ (a : A₀) (D : A) (J : GenericModel B₁ Fo fo) (jn : A₁),
      (∀ b, R b D ↔ child R M Q b (nm a).val) ∧ valO jn = J ∧
      FunctionCode S N (valO jn) (ckO μ) (ckO D) ∧
      ∀ i b, Edge S N J (ckO i) (ckO b) →
        ∃ n : A₁, n.val = b ∧ R b D ∧ Edge S N f (ckO i) (valO n) := by
  let Fo := ordinaryFilter R M Q G I Inc Act F
  let meetO := ordinaryFilter_meet R M Q G I Inc Act meet
  let S := genericMem B₁ Fo fo
  let valO := classOf B₁ Fo fo
  let val := classOf B₀ F hF
  let ck := literalCheck R M Q G I Inc Act z ht i₀ hi₀ hAct
  let ckO := ordinaryCheckedCode R M Q z ht Fo fo
  let e := ordinaryEndExtension R M Q G I Inc Act F hF fo meet
  let nm := ordinaryName R M Q G I Inc Act
  have chk (i : A) : e.map (val (ck i)) = ckO i :=
    ordinaryEndExtension_literalCheck R M Q G I Inc Act F hF fo meet ht hi₀ hAct i
  have incl (a : A₀) : e.map (val a) = valO (nm a) :=
    ordinaryEndExtension_class R M Q G I Inc Act F hF fo meet a
  have ACO : NamedChoice S N := ordinary_namedChoice_of_top R M Q ht htop Fo fo meetO N AC
  obtain ⟨a,ha⟩ : ∃ a : A₀, val a = X := Quotient.inductionOn X (fun x => ⟨x,rfl⟩)
  have f₁ : FunctionCode S N f (ckO μ) (valO (nm a)) := by
    have cμ : e.map (val (ck μ))=ckO μ := chk μ
    have ca : e.map X=valO (nm a) := (congrArg e.map ha.symm).trans (incl a)
    exact Eq.mp (congrArg₂ (FunctionCode S N f) cμ ca) hf
  obtain ⟨D,childPool,J,hJ,readJ⟩ := exists_ordinary_child_selector R M Q z ht htop Fo fo N meetO ACO
    (nm a) μ f f₁
  obtain ⟨jn,ejn⟩ : ∃ jn : A₁, valO jn=J := Quotient.inductionOn J (fun x => ⟨x,rfl⟩)
  have namedJ : FunctionCode S N (valO jn) (ckO μ) (ckO D) :=
    Eq.mpr (congrArg (fun f' => FunctionCode S N f' (ckO μ) (ckO D)) ejn) hJ
  exact ⟨a,D,J,jn,childPool,ejn,namedJ,readJ⟩

#print axioms prepare_short_selector_name
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.Remark32
