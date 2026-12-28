import KYPortableCollapseGenericUnion
import KYSyntacticCollapseCheckedPowerset
import KYSyntacticCollapseBijection

/-! The preparatory sentence in exactly the same ordinary generic
quotient of the literal collapse. The ordinary ZF construction and the
actual trivial-action frame/dense meeting still have to be supplied. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableCheck
open InternalLos InternalZF
open KYGroundModel ZFSyntax GroundDischarge GroundHS
open KYGroundModel.PortableMeasure (Graph edge CompleteMeasure PressesDown)
open KYForcingNames.Atomic (GenericOver)
open scoped Classical

set_option Elab.async false
set_option maxHeartbeats 1300000
noncomputable section

universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)
variable (Q G I Inc Act top : A)
local notation "d" => nativeValues R M Q G I Inc Act
local notation "Laws" => native_code_laws R M Q G I Inc Act
local notation "P₀" => Cond R nativeLanguage d
local notation "B₀" => codeFrame R nativeLanguage d Laws
local instance : Preorder P₀ := codePreorder R nativeLanguage d Laws
local instance : Fact (CodeLaws R nativeLanguage d) := ⟨Laws⟩

def literalCheck_endExtension
    (ht : R top Q) (htop : ∀ p, R p Q → le R p top)
    (i : A) (hi : R i I) (hg : ∀ g, R g G → PortableMove.CondMove R M Act g top top)
    (F : Set P₀) (hF : GenericOver (obligations B₀) F)
    (meet : ∀ D : A, (∀ p : P₀, ∃ q≤p, R q.val D) → ∃ q∈F, R q.val D) :
    EndExtension R (genericMem B₀ F hF) := by
  let j (a : A) := classOf B₀ F hF (literalCheck R M Q G I Inc Act top ht i hi hg a)
  have inj : Function.Injective j :=
    literalCheck_eval_injective R M Q G I Inc Act top ht htop i hi hg F hF
  have cover (x : A) (v : GenericModel B₀ F hF) : genericMem B₀ F hF v (j x) ↔
      ∃ b, R b x ∧ v=j b :=
    literalCheck_eval_members R M Q G I Inc Act top ht htop i hi hg F hF meet x v
  refine ⟨⟨j,inj⟩,?_,?_⟩
  · intro x y
    refine (cover y (j x)).trans ⟨?_,fun h => ⟨x,h,rfl⟩⟩
    rintro ⟨a,ha,he⟩
    exact (inj he).symm ▸ ha
  · intro y z h
    obtain ⟨a,ha,he⟩ := (cover y z).1 h
    exact ⟨a,ha,he.symm⟩

theorem literal_measured_collapse_realizes_normalGCH {K U D bound W : A}
    (pool : CodedCollapsePool R M K D (power R M K) Q)
    (hU : CompleteMeasure R M K U) (hNormal : PressesDown R M K U)
    (hD : CodedSuccessorCard R M bound K D) (hOK : R (InternalOmega.omega R M) K)
    (hW : SetWF R Q (ordEdge R M W)) (hLin : OrderLinear R M Q W)
    (closed : CodedClosedThrough R M K Q)
    (ht : R top Q) (htop : ∀ p, R p Q → le R p top) (i : A) (hi : R i I)
    (fixed : ∀ g, R g G → ∀ p, R p Q → PortableMove.CondMove R M Act g p p)
    (F : Set P₀) (hF : GenericOver (obligations B₀) F)
    (meet : ∀ E : A, (∀ p : P₀, ∃ q≤p, R q.val E) → ∃ q∈F, R q.val E)
    (N : WModelOfZF (genericMem B₀ F hF)) :
    realize (genericMem B₀ F hF) Q42Theory.normalGCHSentence Axioms.emptyEnv := by
  let fixedTop g hg := fixed g hg top ht
  let S := genericMem B₀ F hF
  let e := literalCheck_endExtension R M Q G I Inc Act top ht htop i hi fixedTop F hF meet
  have mapExact (a : A) : e.map a =
        classOf B₀ F hF (literalCheck R M Q G I Inc Act top ht i hi fixedTop a) := rfl
  have hK := CodedOrdinal.member R M hD.2.1.1 hD.2.2.1
  have hNew := literalCheck_noNewSubsetsAt R M Q G I Inc Act top hK hW hLin closed ht htop
    i hi fixedTop F hF meet N e mapExact
  obtain ⟨name,_,hG,hOnto⟩ := literal_measured_collapse_surjects_old_power
    R M Q G I Inc Act top pool hU hD ht i hi fixed F hF meet N e mapExact
  have hP := e.power_map R S M N hNew
  have hG' : Graph S N (classOf B₀ F hF name) (e.map D) (power S N (e.map K)) :=
    hP ▸ hG
  have hOnto' : ∀ b, S b (power S N (e.map K)) → ∃ a, S a (e.map D) ∧
      edge S N (classOf B₀ F hF name) a b := fun b hb =>
    hOnto b (hP.symm ▸ hb)
  exact e.realize_normalGCH_of_noNewSubsets_and_onto R M S N
    hOK hD hU hNormal hNew hG' hOnto'

#print axioms literalCheck_endExtension
#print axioms literal_measured_collapse_realizes_normalGCH
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableCheck
