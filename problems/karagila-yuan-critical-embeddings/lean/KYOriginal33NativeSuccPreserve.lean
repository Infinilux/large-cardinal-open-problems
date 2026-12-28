import KYOriginal33PreserveCard
import KYOriginal33InverseTotal
import KYPortableNativeGeneric
import KYPortableNativeActualZF
import KYSyntacticCodedGraphTransport

namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableCheck
open InternalLos InternalZF InternalFoundation KYGroundModel ZFSyntax GroundDischarge GroundHS
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1100000
set_option quotPrecheck false
universe u
noncomputable section
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)
variable (Q G I Inc Act top : A)
local notation "z₀" => InternalOmega.zero R M
local notation "d" => nativeValues R M Q G I Inc Act
local notation "P₀" => Cond R nativeLanguage d
local notation "A₀" => HSCode R nativeLanguage d
local notation "Laws" => native_code_laws R M Q G I Inc Act
local notation "B₀" => codeFrame R nativeLanguage d Laws
local instance : Preorder P₀ := codePreorder R nativeLanguage d Laws
local instance : Fact (CodeLaws R (codeLanguage nativeHSGuard)
    (codeValues Q (canonicalTags R M) ![G,I,Inc,Act,z₀])) := ⟨Laws⟩
variable (ht : R top Q) (j₀ : A) (hj₀ : R j₀ I)
variable (fixedTop : ∀ g, R g G → PortableMove.CondMove R M Act g top top)
local notation "ck" => literalCheck R M Q G I Inc Act top ht j₀ hj₀ fixedTop
open KYForcingNames.Atomic (GenericOver)
open CriticalSentenceParts (arrowAt)
open PortableMove
variable [Countable A]

/-- Exact preservation of the checked successor cardinal, assuming only
a ground injection of the actual condition set into K, a ground square
coding on K, and the native forcing/action hypotheses that build ZF. -/
theorem native_small_forcing_check_successor
    (actions : NativeConditionActions R M Q G I Inc Act)
    (orbit : OrbitAction R M Q G I Inc Act top)
    (identity : IdentityConditionAction R M Q G Act)
    (F : Set P₀) (f : GenericOver (obligations B₀) F)
    (meet : GroundDenseMeeting R M Q G I Inc Act F)
    (N : WModelOfZF (genericMem B₀ F f))
    {K B bound J Sq : A}
    (hB : CodedSuccessorCard R M bound K B)
    (hQ : CodedInjection R M Q K J)
    (hSq : CodedInjection R M (product R M K K) K Sq)
    (htop' : ∀ p, R p Q → le R p top) :
    let j := classOf B₀ F f ∘ ck
    CodedSuccessorCard (genericMem B₀ F f) N (j bound) (j K) (j B) := by
  dsimp only
  let S := genericMem B₀ F f
  let e := literalCheck_endExtension R M Q G I Inc Act top ht htop' j₀ hj₀ fixedTop F f meet
  change CodedSuccessorCard S N (e.map bound) (e.map K) (e.map B)
  have small (a : A) (ha : R a B) : ∃ g, CodedInjection S N (e.map a) (e.map K) g := by
    obtain ⟨g,hg⟩ := smallness_below_coded_successor R M hB ha
    exact ⟨e.map g,e.codedInjection_map R M S N hg⟩
  have through (q : P₀) : ∃ F' : Set P₀, q∈F' ∧ ∃ f' : GenericOver (obligations B₀) F',
      WModelOfZF (genericMem B₀ F' f') := by
    obtain ⟨F',hq,f',_⟩ := exists_native_generic_meeting R M Q G I Inc Act q
    exact ⟨F',hq,f',native_generic_model_ZF_of_source R M Q G I Inc Act top
      actions orbit identity q F' f' hq⟩
  have hk := CodedOrdinal.member R M hB.2.1.1 hB.2.2.1
  have hKB := (e.mem_iff K B).2 hB.2.2.1
  refine ⟨(e.mem_iff B bound).2 hB.1,⟨e.codedOrdinal_map R S hB.2.1.1,?_⟩,hKB,?_⟩
  · rintro a ha ⟨g,hg⟩
    obtain ⟨d₀,hd,eD⟩ := e.lift_member B a ha
    obtain ⟨g₀,hg₀⟩ := small d₀ hd
    obtain ⟨i,hi⟩ := coded_inverse_bijection S N hg
    obtain ⟨h,hh⟩ := coded_compose S N hi.toCodedInjection (eD ▸ hg₀)
    obtain ⟨v,hv,hOnto⟩ := total_onto_inverse S N hKB hh
    rcases Quotient.exists_rep v with ⟨a,hva⟩
    change classOf B₀ F f a=v at hva
    exact no_small_native_check_surjection R M Q G I Inc Act top ht j₀ hj₀ fixedTop
      htop' through F f meet N hk hB.2.1 hB.2.2.1 hQ hSq a
      (hva.symm ▸ hv) (hva.symm ▸ hOnto)
  · intro a ha h
    obtain ⟨d₀,hd,eD⟩ := e.lift_member B a ha
    obtain ⟨g,hg⟩ := small d₀ hd
    exact CodedInitial.no_injection_to_member S N h.1 h.2 ⟨g,eD ▸ hg⟩

#print axioms native_small_forcing_check_successor
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableCheck
