import KYPortableExactQ42Target
import KYPortableNativeActualZF
import KYPortableQ42Prepared

/-! Final same-generic semantic splice for the existing Q4.2 theorem.
The source preparation is discharged.  No transitivity of a Henkin
model and no generic other than the one in the given certificate is used. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTarget
open InternalLos InternalZF PortableMove
open KYGroundModel ZFSyntax
open KYGroundModel.GlobalUltrapowerSentence
open KYGroundModel.Q42Theory Q42Composition Q42Deduction
open KYForcingNames.Atomic (GenericOver)
open scoped Classical
set_option Elab.async false

noncomputable section
variable {A : Type} [Countable A] (R : A → A → Prop) (M : WModelOfZF R)
variable (Q G I C Act top : A)
local notation "V" => nativeValues R M Q G I C Act
local notation "Laws" => native_code_laws R M Q G I C Act
local notation "P" => Cond R nativeLanguage V
local notation "H" => HSCode R nativeLanguage V
local notation "B" => codeFrame R nativeLanguage V Laws
local instance : Preorder P := codePreorder R nativeLanguage V Laws

theorem target_of_same_literal_generic
    (actions : NativeConditionActions R M Q G I C Act)
    (orbit : OrbitAction R M Q G I C Act top)
    (id : IdentityConditionAction R M Q G Act)
    (p : P) (F : Set P) (hF : GenericOver (obligations B) F) (hp : p∈F)
    (κ : GenericModel B F hF)
    (hcard : let W := native_generic_model_ZF_of_source R M Q G I C Act top actions orbit id p F hF hp
      realize (genericMem B F hF) (uncountableCardinalAt 1 0)
        (![InternalOmega.omega (genericMem B F hF) W,κ] : Fin 2 → GenericModel B F hF))
    (positive : let W := native_generic_model_ZF_of_source R M Q G I C Act top actions orbit id p F hF hp
      ∃ K U, realize (genericMem B F hF) (globalCriticalUltrapowerAt 3 1 0)
        (![U,K,InternalOmega.omega (genericMem B F hF) W,κ] : Fin 4 → GenericModel B F hF))
    (negative : let W := native_generic_model_ZF_of_source R M Q G I C Act top actions orbit id p F hF hp
      ∀ K U, realize (genericMem B F hF) (globalCriticalUltrapowerAt 3 1 0)
        (![U,K,InternalOmega.omega (genericMem B F hF) W,κ] : Fin 4 → GenericModel B F hF) →
      ¬ realize (genericMem B F hF) (successorClosedAt 3 1 0 2)
        (![U,K,InternalOmega.omega (genericMem B F hF) W,κ] : Fin 4 → GenericModel B F hF)) :
    Target.IsSatisfiable := by
  let W := native_generic_model_ZF_of_source R M Q G I C Act top actions orbit id p F hF hp
  let _ : Nonempty (GenericModel B F hF) := ⟨κ⟩
  exact target_satisfiable_of_relation _ W
    (realizes_exact_q42 (genericMem B F hF) W hcard positive negative)

#print axioms target_of_same_literal_generic
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTarget
