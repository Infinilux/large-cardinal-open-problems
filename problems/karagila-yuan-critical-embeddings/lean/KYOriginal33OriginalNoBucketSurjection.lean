import KYOriginal33NoBucketSurjection
import KYOriginal33BoundedSupportCounting
import KYOriginal33NativeSuccPreserve
import KYOriginalSourceSize
import KYOriginalExactSystem
import KYOriginal33SourceSucc

namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston.Original
open InternalLos InternalZF KYGroundModel ZFSyntax PortableCheck
open KYForcingNames.Atomic (GenericOver)
open InternalZF.PortableGroundUltrapower (original_source_injects_into_measured_cut)
open scoped Classical
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 950000
universe u
noncomputable section
variable {A : Type u} [Countable A] (R : A → A → Prop) (M : WModelOfZF R)
variable {K U D CT Cuts : A} (Y : ExactSystem R M D Cuts)
local notation "z₀" => InternalOmega.zero R M
local notation "d" => nativeValues R M Y.action.Q Y.action.G Y.I Y.Inc Y.action.Act
local notation "P" => Cond R nativeLanguage d
local notation "BP" => codeFrame R nativeLanguage d
  (native_code_laws R M Y.action.Q Y.action.G Y.I Y.Inc Y.action.Act)
local instance : Preorder P := codePreorder R nativeLanguage d
  (native_code_laws R M Y.action.Q Y.action.G Y.I Y.Inc Y.action.Act)
local notation "orb" => Y.orbit R M
local notation "rs" => Y.emptySupport R M
local notation "ck" => literalCheck R M Y.action.Q Y.action.G Y.I Y.Inc Y.action.Act
  z₀ (Y.orbit R M).topCondition z₀ rs (Y.orbit R M).topFixed

local notation "Af" => HSCode R nativeLanguage d

/-- The actual symmetric model of the original forcing cannot map one
Dedekind-finite subset onto the checked κ⁺, or onto any larger initial
ordinal of the original ground. -/
theorem ExactSystem.actual_no_surjection_from_dedekind_finite
    (H : KYGroundModel.Q42Composition.ActualPrepared R M K U)
    (stage : ExactStageTables R M (InternalOmega.omega R M) K D CT Cuts)
    (F : Set P) (f : GenericOver (obligations BP) F)
    (meet : GroundDenseMeeting R M Y.action.Q Y.action.G Y.I Y.Inc Y.action.Act F)
    (N : WModelOfZF (genericMem BP F f)) {B : A}
    (hB : CodedInitial R M B) (hKB : R K B)
    (a g c : Af) :
    let S := genericMem BP F f
    let vm := classOf BP F f
    (¬ ∃ j, CodedInjection S N (InternalOmega.omega S N) (vm a) j) →
    InternalSeed.FunctionCode S N (vm g) (vm a) (vm c) →
    (∀ b, R b B → ∃ x, S x (vm a) ∧ InternalSeed.Edge S N (vm g) x (vm (ck b))) → False := by
  dsimp only
  intro noω hFn onto
  let orbit := Y.orbit R M
  let act := Y.action.native_actions R M Y.I Y.Inc (Y.directed R M) Y.laws.conjugates
  let id := Y.action.identity_action R M Y.cutPos Y.active
  have hκ := H.initial.1
  have hStrong := (inaccessible_initial R M stage.inaccessible).2.2
  have noempty : ∃ a, R a K := ⟨InternalOmega.omega R M,H.omega_mem⟩
  have hsuc (b : A) (hb : R b K) : R (InternalOmega.succ R M b) K :=
    InternalAtomic.PortableCohen.internal_initial_succ_closed R M H.initial H.omega_mem hb
  obtain ⟨Sq,hSq⟩ := coded_square_of_completeMeasure R M H.complete hκ
  obtain ⟨JI,hI⟩ := support_indices_small R M H.choice hκ noempty hsuc hStrong hSq
    (fun a ha => ((stage.stages a).1 ha).1) Y.keyRead (fun e he => (Y.supportRead e).1 he)
  obtain ⟨JQ,hQ⟩ := original_source_injects_into_measured_cut R M H stage Y.action
  obtain ⟨JO,hO⟩ := coded_inclusion R M (show sub R (InternalOmega.omega R M) K from
    fun x hx => hκ.1 x _ hx H.omega_mem)
  have through (q : P) : ∃ F' : Set P, q∈F' ∧ ∃ f' : GenericOver (obligations BP) F',
      GroundDenseMeeting R M Y.action.Q Y.action.G Y.I Y.Inc Y.action.Act F' ∧
        WModelOfZF (genericMem BP F' f') := by
    obtain ⟨F',hq,f',meet'⟩ := exists_native_generic_meeting R M Y.action.Q Y.action.G Y.I Y.Inc Y.action.Act q
    exact ⟨F',hq,f',meet',PortableMove.native_generic_model_ZF_of_source R M
      Y.action.Q Y.action.G Y.I Y.Inc Y.action.Act z₀ act orbit id q F' f' hq⟩
  exact no_large_surjection_from_dedekind_finite_row R M Y.action.Q Y.action.G Y.I Y.Inc Y.action.Act
    z₀ orbit.topCondition z₀ rs orbit.topFixed orbit.topLargest Y.commonSupport H.choice
    through F f meet N hκ hB hKB hI hQ hO hSq a g c noω hFn onto

theorem ExactSystem.actual_dedekind_image_cannot_cover
    (H : KYGroundModel.Q42Composition.ActualPrepared R M K U)
    (stage : ExactStageTables R M (InternalOmega.omega R M) K D CT Cuts)
    (F : Set P) (f : GenericOver (obligations BP) F)
    (meet : GroundDenseMeeting R M Y.action.Q Y.action.G Y.I Y.Inc Y.action.Act F)
    (N : WModelOfZF (genericMem BP F f)) {B : A}
    (hB : CodedInitial R M B) (hKB : R K B)
    (a g c : GenericModel BP F f)
    (noω : ¬ ∃ j, CodedInjection (genericMem BP F f) N
      (InternalOmega.omega (genericMem BP F f) N) a j)
    (hFn : KYGroundModel.PortableMeasure.Graph (genericMem BP F f) N g a c)
    (onto : ∀ b, R b B → ∃ x, genericMem BP F f x a ∧
      ordEdge (genericMem BP F f) N g x (classOf BP F f (ck b))) : False := by
  obtain ⟨aa,ea⟩ := Quotient.exists_rep a
  obtain ⟨gg,eg⟩ := Quotient.exists_rep g
  obtain ⟨cc,ec⟩ := Quotient.exists_rep c
  change classOf BP F f aa=a at ea
  change classOf BP F f gg=g at eg
  change classOf BP F f cc=c at ec
  subst a g c
  exact Y.actual_no_surjection_from_dedekind_finite R M H stage F f meet N hB hKB aa gg cc noω
    ⟨hFn.total,hFn.entries,hFn.single⟩ onto

#print axioms ExactSystem.actual_dedekind_image_cannot_cover
#print axioms ExactSystem.actual_no_surjection_from_dedekind_finite
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston.Original
