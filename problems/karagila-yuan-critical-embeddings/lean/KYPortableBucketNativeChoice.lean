import KYPortableBucketRealizedEnumeration
import KYSyntacticActualSourceBuckets

/-! Actual literal Easton-support buckets give the first-order U-choice
clause in the symmetric source. The construction only chooses an ordinal
enumeration of one bucket at a time, in its corresponding support. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableBucket
open InternalLos InternalZF InternalFoundation
open KYGroundModel ZFSyntax GroundDischarge GroundHS
open PortableMove PortableCheck
open KYForcingNames.Atomic (GenericOver)
open KYGroundModel.PortableMeasure (edge NamedChoice CompleteMeasure)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1100000
noncomputable section

universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)
variable (Q G I Inc Act top Ω : A) (S : BucketActions R M Q G I Inc Act top Ω)
local notation "V" => nativeValues R M Q G I Inc Act
local notation "P" => Cond R nativeLanguage V
local notation "H" => HSCode R nativeLanguage V
local notation "Laws" => native_code_laws R M Q G I Inc Act
local notation "B" => codeFrame R nativeLanguage V Laws
local instance : Preorder P := codePreorder R nativeLanguage V Laws
local notation "ck" => bucketCheck R M Q G I Inc Act top Ω S
variable (F : Set (Cond R nativeLanguage (nativeValues R M Q G I Inc Act)))
variable (hF : GenericOver (obligations
  (codeFrame R nativeLanguage (nativeValues R M Q G I Inc Act)
    (native_code_laws R M Q G I Inc Act))) F)
local notation "mem" => genericMem B F hF
local notation "cl" => classOf B F hF
local notation "W" => GenericModel B F hF
variable (meet : MeetsGround R M Q G I Inc Act F)
variable (ZF : WModelOfZF (genericMem
  (codeFrame R nativeLanguage (nativeValues R M Q G I Inc Act)
    (native_code_laws R M Q G I Inc Act)) F hF))
local notation "ω" => InternalOmega.omega mem ZF

include S F hF meet ZF in
theorem native_relation_buckets (hΩ : Ω=InternalOmega.omega R M) (AC : NamedChoice R M)
    (K L : W) (total : ∀ i, mem i K → ∃ y, edge mem ZF L i y) :
    Nonempty (InternalZF.PortableBucket.RelationBuckets mem ZF K ω L) := by
  obtain ⟨a,ha⟩ := Quotient.exists_rep L
  change cl a = L at ha
  subst L
  obtain ⟨D⟩ := exists_native_bucket_sequence R M Q G I Inc Act top Ω S a
  refine ⟨⟨cl D.graph,?_,?_,?_⟩⟩
  · intro i hi
    obtain ⟨y,hy⟩ := total i hi
    obtain ⟨n,hEdge,hMember⟩ := bucket_sequence_covers_output R M Q G I Inc Act top Ω S F hF meet ZF D i y hy
    exact ⟨cl (ck n.val),checked_bucket_index R M Q G I Inc Act top Ω S F hF meet ZF hΩ n,
      cl (D.bucket n),hEdge,y,hMember,hy⟩
  · intro j hj
    have hj' : mem j (cl (ck Ω)) :=
      (checked_omega_agrees R M Q G I Inc Act top Ω S F hF meet ZF hΩ).symm ▸ hj
    obtain ⟨n,hn,rfl⟩ := (bucket_check_members R M Q G I Inc Act top Ω S F hF meet Ω j).1 hj'
    let k : {n : A // R n Ω} := ⟨n,hn⟩
    obtain ⟨E⟩ := exists_bucket_enumeration R M Q G I Inc Act top Ω S AC D k
    exact ⟨cl (D.bucket k), cl (ck E.ord),cl E.code,
      (bucket_sequence_eval R M Q G I Inc Act top Ω S F hF meet ZF D _ _).2 ⟨k,rfl,rfl⟩,
      bucket_enumeration_target R M Q G I Inc Act top Ω S F hF meet ZF E⟩
  · intro j X Y hX hY
    obtain ⟨n,hn,hX'⟩ := (bucket_sequence_eval R M Q G I Inc Act top Ω S F hF meet ZF D j X).1 hX
    obtain ⟨m,hm,hY'⟩ := (bucket_sequence_eval R M Q G I Inc Act top Ω S F hF meet ZF D j Y).1 hY
    have e := bucket_check_injective R M Q G I Inc Act top Ω S F hF (hn.symm.trans hm)
    exact hX'.trans ((congrArg (fun k => cl (D.bucket k)) (Subtype.ext e)).trans hY'.symm)

include S F hF meet ZF in
theorem native_UChoice (hΩ : Ω=InternalOmega.omega R M) (AC : NamedChoice R M)
    {K U : W} (measure : CompleteMeasure mem ZF K U) (hω : mem ω K) :
    realize mem (UltrapowerChoiceSentence.choiceAt 0 1) (![K,U] : Fin 2 → W) :=
  InternalZF.PortableBucket.realizable_choice_of_internal_buckets mem ZF measure hω
    (native_relation_buckets R M Q G I Inc Act top Ω S F hF meet ZF hΩ AC K)

#print axioms native_relation_buckets
#print axioms native_UChoice
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableBucket

