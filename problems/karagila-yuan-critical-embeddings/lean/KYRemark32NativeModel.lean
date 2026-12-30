import KYRemark32NativeNegative
import KYOriginalSourceModel

/-! The generic ZF model of the actual short-support system exists
from the original countable internal ground. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston.Original
open InternalLos InternalZF KYGroundModel ZFSyntax PortableMove
open KYForcingNames.Atomic (GenericOver)
set_option Elab.async false
noncomputable section
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)
variable {D Cuts B I Inc lam : A} {X : OriginalAction R M D Cuts}
local notation "z" => InternalOmega.zero R M
local notation "ω" => InternalOmega.omega R M
local notation "d" => nativeValues R M X.Q X.G I Inc X.Act
local notation "P₀" => Cond R nativeLanguage d
local notation "B₀" => codeFrame R nativeLanguage d (native_code_laws R M X.Q X.G I Inc X.Act)
local instance : Preorder P₀ := codePreorder R nativeLanguage d (native_code_laws R M X.Q X.G I Inc X.Act)

theorem ShortSystem.head_model_exists [Countable A]
    (system : ShortSystem R M X B I Inc lam)
    (cut : ∀ δ, R δ Cuts → CodedOrdinal R δ) (cutPos : ∀ δ, R δ Cuts → R z δ)
    (active : ∀ a, R a D → R ω a ∧ CodedInitial R M a ∧ CodedStrongLimit R M a) :
    ∃ (F : Set P₀) (hF : GenericOver (obligations B₀) F),
      WModelOfZF (genericMem B₀ F hF) ∧
      (∃ p₀ : P₀, p₀.val = z ∧ p₀ ∈ F) ∧
      ∀ E : A, (∀ p : P₀, ∃ q≤p, R q.val E) → ∃ q∈F, R q.val E :=
  X.head_model_exists R M I Inc cut cutPos active
    ⟨⟨z,system.seed⟩,system.meet⟩ system.orbit.conjugate

#print axioms ShortSystem.head_model_exists
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston.Original
