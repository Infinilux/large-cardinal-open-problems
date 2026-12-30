import KYPortableNativeGeneric
import KYQ42Composition

/-! Countability supplies the single generic for the literal preparation.
At the public prepared-theory interface the only quotient axioms still
to be discharged here are the forcing of standard ZF and Choice. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableCheck
open InternalLos InternalZF
open KYGroundModel ZFSyntax
open KYGroundModel.PortableMeasure (CompleteMeasure PressesDown)
open KYGroundModel.PriorGroundWellOrderTransfer (groundWellOrderingSentence)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1200000
noncomputable section

variable {A : Type} [Countable A] (R : A → A → Prop) (M : WModelOfZF R)
variable (Q G I Inc Act top : A)
local notation "d" => nativeValues R M Q G I Inc Act
local notation "Laws" => native_code_laws R M Q G I Inc Act
local notation "P₀" => Cond R nativeLanguage d
local notation "A₀" => HSCode R nativeLanguage d
local notation "B₀" => codeFrame R nativeLanguage d Laws
local instance : Preorder P₀ := codePreorder R nativeLanguage d Laws
local instance : Fact (CodeLaws R nativeLanguage d) := ⟨Laws⟩

theorem literalCollapse_preparedSatisfiable
    {K U D bound W : A}
    (pool : CodedCollapsePool R M K D (power R M K) Q)
    (hU : CompleteMeasure R M K U) (hNormal : PressesDown R M K U)
    (hD : CodedSuccessorCard R M bound K D) (hOK : R (InternalOmega.omega R M) K)
    (hW : SetWF R Q (ordEdge R M W)) (hLin : OrderLinear R M Q W)
    (closed : CodedClosedThrough R M K Q)
    (ht : R top Q) (htop : ∀ p, R p Q → le R p top) (i : A) (hi : R i I)
    (fixed : ∀ g, R g G → ∀ p, R p Q → PortableMove.CondMove R M Act g p p)
    (hZF : ∀ φ : Formula 0, IsZFAxiom φ → Force B₀ φ ⟨top,ht⟩ Axioms.emptyEnv)
    (hChoice : Force B₀ groundWellOrderingSentence ⟨top,ht⟩ Axioms.emptyEnv) :
    Q42Theory.Prepared.IsSatisfiable := by
  obtain ⟨F,hTop,hF,hMeet⟩ :=
    exists_native_generic_meeting R M Q G I Inc Act ⟨top,ht⟩
  let S := genericMem B₀ F hF
  have realize_at_top (φ : Formula 0) (hf : Force B₀ φ ⟨top,ht⟩ Axioms.emptyEnv) :
      realize S φ Axioms.emptyEnv := by
    have h := (truth B₀ F hF φ Axioms.emptyEnv).1 ⟨⟨top,ht⟩,hTop,hf⟩
    simpa only [show classOf B₀ F hF ∘ (Axioms.emptyEnv : Fin 0 → A₀) =
      Axioms.emptyEnv from funext (fun i => i.elim0)] using h
  have N : WModelOfZF S := fun φ hφ => realize_at_top φ (hZF φ hφ)
  have hLocal := literal_measured_collapse_realizes_normalGCH R M Q G I Inc Act top
    pool hU hNormal hD hOK hW hLin closed ht htop i hi fixed F hF hMeet N
  let hNE : Nonempty (GenericModel B₀ F hF) :=
    ⟨classOf B₀ F hF (literalCheck R M Q G I Inc Act top ht i hi
      (fun g hg => fixed g hg top ht) K)⟩
  exact @Q42Theory.theory_satisfiable_of_relation _ S hNE Q42Theory.preparedTheory
    ((Q42Theory.realizes_prepared_iff S).2
      ⟨N,realize_at_top _ hChoice,hLocal⟩)

#print axioms literalCollapse_preparedSatisfiable
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableCheck
