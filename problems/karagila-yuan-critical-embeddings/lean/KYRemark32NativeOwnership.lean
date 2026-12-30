import KYRemark32OwnershipSelector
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
set_option maxHeartbeats 1450000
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
theorem native_owns_short_functions
    (F : Set P₀) (hF : GenericOver (obligations B₀) F)
    (fo : GenericOver (obligations B₁) (ordinaryFilter R M Q G I Inc Act F))
    (W : WModelOfZF (genericMem B₀ F hF))
    (N : WModelOfZF (genericMem B₁ (ordinaryFilter R M Q G I Inc Act F) fo))
    (meet : ∀ y : A, (∀ p : P₀, ∃ q≤p, R q.val y) → ∃ q∈F, R q.val y)
    (AC : NamedChoice R M) {i₀ μ : A}
    (ht : R z Q) (htop : ∀ p, R p Q → le R p z)
    (hAct : ∀ g, R g G → CondMove R M Act g z z)
    (hm : MeetSupports R M G I Inc) (hi₀ : R i₀ I)
    (hμ : CodedOrdinal R μ) (closed : CodedClosedThrough R M μ Q)
    (short : CommonSupportOfLength R M μ G I Inc) :
    EndExtension.OwnsFunctionOfLength (genericMem B₀ F hF)
      (genericMem B₁ (ordinaryFilter R M Q G I Inc Act F) fo) N
      (ordinaryEndExtension R M Q G I Inc Act F hF fo meet)
      (classOf B₀ F hF (literalCheck R M Q G I Inc Act z ht i₀ hi₀ hAct μ)) := by
  intro X f hf
  obtain ⟨D,L,hL,hHS,hr⟩ :=
    ground_selector_for_short_function R M Q G I Inc Act F hF fo N meet AC ht htop hAct hi₀
      hμ closed X f hf
  refine owns_ordinary_graph_of_ground_selector R M Q G I Inc Act z F hF
    (genericMem B₁ (ordinaryFilter R M Q G I Inc Act F) fo) W N
    (ordinaryEndExtension R M Q G I Inc Act F hF fo meet) ht htop hAct hm i₀ hi₀
    meet AC short hL hHS hf (fun i b hb => ?_)
  have ci := ordinaryEndExtension_literalCheck R M Q G I Inc Act F hF fo meet ht hi₀ hAct i
  have cb := ordinaryEndExtension_class R M Q G I Inc Act F hF fo meet b
  exact Eq.mpr (congrArg₂ (Edge (genericMem B₁ (ordinaryFilter R M Q G I Inc Act F) fo) N f) ci cb)
    (hr i b hb)

#print axioms native_owns_short_functions
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.Remark32
