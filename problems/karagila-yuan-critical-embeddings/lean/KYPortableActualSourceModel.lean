import KYSyntacticLiteralEastonSystem
import KYPortableNativeActualZF

/-! The source symmetric model for the paper's actual Easton system:
all forcing axioms and one fixed ordinary head generic follow from
the constructed condition action, without a supplied ZF quotient. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston
open InternalLos InternalZF PortableMove KYGroundModel ZFSyntax
open KYForcingNames.Atomic (GenericOver)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1100000
noncomputable section
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)
variable {D C Cuts K : A} (X : ActualSource R M D C Cuts K)
local notation "ω" => InternalOmega.omega R M
local notation "zero" => InternalOmega.zero R M
local notation "d" => nativeValues R M X.Q X.G ω X.Inc X.Act
local notation "Laws" => native_code_laws R M X.Q X.G ω X.Inc X.Act
local notation "P" => Cond R nativeLanguage d
local notation "B" => codeFrame R nativeLanguage d Laws
local instance : Preorder P := codePreorder R nativeLanguage d Laws

theorem ActualSource.native_actions : NativeConditionActions R M X.Q X.G ω X.Inc X.Act := by
  let L := X.literalGroup R M
  refine ⟨⟨(X.orbitAction R M).supportsNonempty,incidence_meet R M X.supports X.geometry.omegaOrdinal⟩,?_⟩
  intro g hg
  obtain ⟨h,hh,hInv⟩ := L.inv g hg
  exact ⟨h,L.iso g hg,hInv,L.unique g hg,L.unique h hh,L.conjugates g hg,L.conjugates h hh⟩

theorem ActualSource.identity_action : IdentityConditionAction R M X.Q X.G X.Act :=
  ⟨zero,X.identity_mem R M,X.identity_acts R M⟩

theorem ActualSource.head_model_exists [Countable A] :
    ∃ (F : Set P) (hF : GenericOver (obligations B) F),
      (⟨zero,(X.orbitAction R M).topCondition⟩ : P)∈F ∧
      WModelOfZF (genericMem B F hF) ∧
      ∀ E : A, (∀ p : P, ∃ q≤p, R q.val E) → ∃ q∈F, R q.val E := by
  let p₀ : P := ⟨zero,(X.orbitAction R M).topCondition⟩
  obtain ⟨F,hp,hF,meet⟩ := PortableCheck.exists_native_generic_meeting R M X.Q X.G ω X.Inc X.Act p₀
  exact ⟨F,hF,hp,native_generic_model_ZF_of_source R M X.Q X.G ω X.Inc X.Act zero
    (X.native_actions R M) (X.orbitAction R M) (X.identity_action R M) p₀ F hF hp,meet⟩

#print axioms ActualSource.head_model_exists
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston
