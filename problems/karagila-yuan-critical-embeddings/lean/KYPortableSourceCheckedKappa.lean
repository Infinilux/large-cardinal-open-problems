import KYPortableBucketNativeChoice

/-! The ordinal used by the original source is literally the checked
ground κ, and the source's internal ω is one of its genuine members. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston
open InternalLos InternalZF
open KYGroundModel ZFSyntax
open KYForcingNames.Atomic (GenericOver)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 700000
noncomputable section

universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)
variable {D C Cuts κ : A} (S : ActualSource R M D C Cuts κ)
local notation "Ω" => InternalOmega.omega R M
local notation "top" => InternalOmega.zero R M
local notation "V" => nativeValues R M S.Q S.G Ω S.Inc S.Act
local notation "P" => Cond R nativeLanguage V
local notation "B" => codeFrame R nativeLanguage V (native_code_laws R M S.Q S.G Ω S.Inc S.Act)
local instance : Preorder P := codePreorder R nativeLanguage V (native_code_laws R M S.Q S.G Ω S.Inc S.Act)

def ActualSource.checkName (a : A) : HSCode R nativeLanguage V :=
  PortableBucket.bucketCheck R M S.Q S.G Ω S.Inc S.Act top Ω (ActualSource.bucketActions R M S) a

theorem ActualSource.checkName_exact (a : A) :
    PortableCheck.Check R top (a : A) (ActualSource.checkName R M S a).val :=
  PortableCheck.literalCheck_exact R M S.Q S.G Ω S.Inc S.Act top
    (ActualSource.bucketActions R M S).topCondition (ActualSource.bucketActions R M S).nonempty.choose
    (ActualSource.bucketActions R M S).nonempty.choose_spec (ActualSource.bucketActions R M S).topFixed a

theorem ActualSource.checkValue_members (F : Set P) (hf : GenericOver (obligations B) F)
    (meet : PortableBucket.MeetsGround R M S.Q S.G Ω S.Inc S.Act F)
    (a : A) (x : GenericModel B F hf) :
    genericMem B F hf x (classOf B F hf (ActualSource.checkName R M S a)) ↔
      ∃ b, R b a ∧ x=classOf B F hf (ActualSource.checkName R M S b) :=
  PortableBucket.bucket_check_members R M S.Q S.G Ω S.Inc S.Act top Ω
    (ActualSource.bucketActions R M S) F hf meet a x

theorem ActualSource.checked_kappa_ordinal_omega (F : Set P)
    (hf : GenericOver (obligations B) F)
    (meet : PortableBucket.MeetsGround R M S.Q S.G Ω S.Inc S.Act F)
    (ZF : WModelOfZF (genericMem B F hf)) :
    CodedOrdinal (genericMem B F hf) (classOf B F hf (ActualSource.checkName R M S κ)) ∧
      genericMem B F hf (InternalOmega.omega (genericMem B F hf) ZF)
        (classOf B F hf (ActualSource.checkName R M S κ)) := by
  let S' := ActualSource.bucketActions R M S
  refine ⟨PortableBucket.bucket_check_ordinal R M S.Q S.G Ω S.Inc S.Act top Ω S' F hf meet
    S.geometry.kappaInitial.1,?_⟩
  have e : classOf B F hf (ActualSource.checkName R M S Ω) =
      InternalOmega.omega (genericMem B F hf) ZF :=
    PortableBucket.checked_omega_agrees R M S.Q S.G Ω S.Inc S.Act top Ω S' F hf meet ZF rfl
  exact e ▸ (ActualSource.checkValue_members R M S F hf meet κ _).2 ⟨Ω,S.geometry.omegaKappa,rfl⟩

#print axioms ActualSource.checkValue_members
#print axioms ActualSource.checked_kappa_ordinal_omega
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston

