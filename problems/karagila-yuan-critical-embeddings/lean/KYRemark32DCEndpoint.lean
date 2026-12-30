import KYRemark32DCTransfer
import KYRemark32DCFromChoice
import KYRemark32DCImpliesChoice

/-! The model-theoretic half of Remark 3.2. It only assumes that all
short function graphs between old sets descend, not that the symmetric
model satisfies Choice or has a powerset agreement in general. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF
open InternalLos InternalOmega KYGroundModel ZFSyntax
open KYGroundModel.PortableMeasure (NamedChoice)
set_option Elab.async false
universe u v
variable {A : Type u} {B : Type v}
variable (R : A → A → Prop) (M : WModelOfZF R)
variable (S : B → B → Prop) (N : WModelOfZF S)
variable (e : EndExtension R S)

theorem EndExtension.dcBelow_of_short_function_ownership_and_choice {limit : A}
    (hLimit : CodedOrdinal R limit) (AC : NamedChoice S N)
    (owns : ∀ i, R i limit → EndExtension.OwnsFunctionOfLength R S N e i) :
    DependentChoiceBelow R M limit := by
  exact e.dcBelow_of_short_function_ownership R M S N hLimit owns
    (dependent_choice_below_of_named_choice S N AC (e.codedOrdinal_map R S hLimit))

theorem EndExtension.dcBelowAt_and_AComega_of_short_function_ownership {limit : A}
    (hLimit : CodedOrdinal R limit) (hω : R (omega R M) limit) (AC : NamedChoice S N)
    (owns : ∀ i, R i limit → EndExtension.OwnsFunctionOfLength R S N e i) :
    realize R (dcBelowAt (0 : Fin 1)) (fun _ => limit) ∧
      realize R countableChoiceSentence Fin.elim0 := by
  have dc := e.dcBelow_of_short_function_ownership_and_choice R M S N hLimit AC owns
  exact ⟨(realize_dcBelowAt R M _ _).2 dc,countable_choice_of_dependent_choice_below R M hω dc⟩

#print axioms EndExtension.dcBelow_of_short_function_ownership_and_choice
#print axioms EndExtension.dcBelowAt_and_AComega_of_short_function_ownership
end KaragilaYuan.SyntacticForcingModel.InternalZF
