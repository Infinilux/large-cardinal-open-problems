import KYSyntacticNativeZF
import KYSyntacticInternalRankBounds

/-! Eliminate the name-rank-bound input from the actual symmetric-frame ZF
theorem using internal ZF, including in externally ill-founded models. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableMove
open InternalLos InternalZF KYGroundModel ZFSyntax
open KYForcingNames.Atomic (GenericOver)
open scoped Classical
set_option Elab.async false
noncomputable section
universe u
variable {A : Type u} [Countable A] (R : A → A → Prop) (M : WModelOfZF R)
variable (Q G I C Act top : A)
local notation "V" => (nativeValues R M Q G I C Act)
local notation "Laws" => (native_code_laws R M Q G I C Act)
local notation "P" => (Cond R nativeLanguage V)
local notation "B" => (codeFrame R nativeLanguage V Laws)
local instance : Preorder P := codePreorder R nativeLanguage V Laws

theorem native_forces_ZF_of_source
    (actions : NativeConditionActions R M Q G I C Act)
    (OAct : OrbitAction R M Q G I C Act top)
    (Id : IdentityConditionAction R M Q G Act)
    (p : P) {φ : Formula 0} (hf : IsZFAxiom φ) :
    Force B φ p Fin.elim0 :=
  native_forces_ZF R M Q G I C Act top (actual_internal_rank_bounds R M) actions OAct Id p hf

theorem native_generic_model_ZF_of_source
    (actions : NativeConditionActions R M Q G I C Act)
    (OAct : OrbitAction R M Q G I C Act top)
    (Id : IdentityConditionAction R M Q G Act)
    (p : P) (F : Set P) (hF : GenericOver (obligations B) F) (hp : p∈F) :
    WModelOfZF (genericMem B F hF) :=
  native_generic_model_ZF R M Q G I C Act top (actual_internal_rank_bounds R M) actions OAct Id p F hF hp

#print axioms native_forces_ZF_of_source
#print axioms native_generic_model_ZF_of_source
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableMove
