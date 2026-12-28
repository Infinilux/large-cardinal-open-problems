import KYSyntacticCollapseNoNewSubsets
import KYPortableCheckEval
import KYSyntacticEndExtension

/-! Feed the actual checked generic trace directly into the preparatory
measure-transport interface. This adapter does not construct the end
extension or the collapse's closure a second time. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableCheck
open InternalLos InternalZF
open KYGroundModel ZFSyntax FiniteRowTransfer GroundHS GroundNameAction
open KYForcingNames.Atomic (GenericOver)
open scoped Classical

set_option Elab.async false
set_option maxHeartbeats 1100000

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

/-- Exact old K-subsets for the same actual check map and generic quotient
used by the portable preparatory measure-preservation theorem. -/
theorem literalCheck_noNewSubsetsAt {K W : A} (hK : CodedOrdinal R K)
    (hW : SetWF R Q (ordEdge R M W)) (hLin : OrderLinear R M Q W)
    (closed : CodedClosedThrough R M K Q)
    (ht : R top Q) (htop : ∀ p, R p Q → le R p top)
    (i : A) (hi : R i I) (hg : ∀ g, R g G → PortableMove.CondMove R M Act g top top)
    (F : Set P₀) (hF : GenericOver (obligations B₀) F)
    (meet : ∀ D : A, (∀ p : P₀, ∃ q≤p, R q.val D) → ∃ q∈F, R q.val D)
    (N : WModelOfZF (genericMem B₀ F hF))
    (e : EndExtension R (genericMem B₀ F hF))
    (mapExact : ∀ a, e.map a=
      classOf B₀ F hF (literalCheck R M Q G I Inc Act top ht i hi hg a)) :
    NoNewSubsetsAt R (genericMem B₀ F hF) e K := by
  let ck := literalCheck R M Q G I Inc Act top ht i hi hg
  have checks (x : A) : Check R top x (ck x).val :=
    literalCheck_exact R M Q G I Inc Act top ht i hi hg x
  have condExact (p : A) : R p Q ↔ realize R nativeLanguage.condition (extend p d) := Iff.rfl
  have belowExact (p q : P₀) : Extends R nativeLanguage d p q ↔ sub R q.val p.val :=
    code_below R nativeHSGuard Q (canonicalTags R M) ![G,I,Inc,Act,InternalOmega.zero R M] p q
  have eval := literalCheck_eval_members R M Q G I Inc Act top ht htop i hi hg F hF meet
  have extensional := (Axioms.realize_axExtensionality _).1 (N _ .extensionality)
  intro z
  refine Quotient.inductionOn z ?_
  intro x hx
  have hsub : ∀ v, genericMem B₀ F hF v (classOf B₀ F hF x) →
      genericMem B₀ F hF v (classOf B₀ F hF (ck K)) := by
    intro v hv
    rw [← mapExact K]
    exact hx v hv
  obtain ⟨a,_,ha⟩ := closed_generic_subset_is_check R M nativeLanguage d Q top ck checks
    condExact belowExact hK hW hLin closed F hF meet eval extensional x hsub
  exact ⟨a,(mapExact a).trans ha.symm⟩

#print axioms literalCheck_noNewSubsetsAt
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableCheck
