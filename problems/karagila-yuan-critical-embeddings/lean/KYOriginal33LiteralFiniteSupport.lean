import KYOriginal33FiniteSupportNumeric
import KYOriginalExactSystem
import KYPortableCollapsePrepared

namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston.Original
open InternalLos InternalZF KYGroundModel ZFSyntax PortableCheck
open KYForcingNames.Atomic (GenericOver)
open scoped Classical
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 950000
universe u
noncomputable section
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)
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

theorem ExactSystem.actual_finite_support_numericallyFinite
    (F : Set P) (f : GenericOver (obligations BP) F)
    (meet : ∀ y : A, (∀ p : P, ∃ q≤p, R q.val y) → ∃ q∈F, R q.val y)
    (N : WModelOfZF (genericMem BP F f)) {e : A} (he : R e Y.I) :
    let S := genericMem BP F f
    let vm := classOf BP F f
    vm (ck (InternalOmega.omega R M))=InternalOmega.omega S N ∧
    ∃ n J, S (vm (ck n)) (InternalOmega.omega S N) ∧
      CodedInjection S N (vm (ck e)) (vm (ck n)) (vm (ck J)) := by
  dsimp only
  let S := genericMem BP F f
  let E := literalCheck_endExtension R M Y.action.Q Y.action.G Y.I Y.Inc Y.action.Act
    z₀ (Y.orbit R M).topCondition (Y.orbit R M).topLargest z₀ rs (Y.orbit R M).topFixed F f meet
  have o := E.omega_map R S M N
  obtain ⟨n,hn,J,hJ⟩ := finite_support_numericallyFinite R M ((Y.supportRead e).1 he)
  refine ⟨o,n,J,?_,?_⟩
  · change S (E.map n) (InternalOmega.omega S N)
    exact o ▸ (E.mem_iff n (InternalOmega.omega R M)).2 hn
  · exact E.codedInjection_map R M S N hJ

#print axioms ExactSystem.actual_finite_support_numericallyFinite
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston.Original
