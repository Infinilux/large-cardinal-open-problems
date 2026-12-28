import KYPortableSourcePreparation
import KYPortableOrdinarySeparation

/-! The ordinary preparation is now reduced to Power Set, Separation and
Replacement in the literal ordinary frame. All six other ZF clauses use
their own actual name and forcing constructions. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTrivial
open InternalLos InternalZF
open KYGroundModel ZFSyntax
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1000000
noncomputable section

variable {A : Type} [Countable A] (R : A → A → Prop) (M : WModelOfZF R) (Q : A)
local notation "z₀" => InternalOmega.zero R M
local notation "d" => ordinaryValues R M Q
local notation "Laws" => ordinaryLaws R M Q
local notation "P₀" => Cond R nativeLanguage d
local notation "B₀" => codeFrame R nativeLanguage d Laws
local instance : Preorder P₀ := codePreorder R nativeLanguage d Laws
local instance : Fact (CodeLaws R nativeLanguage d) := ⟨Laws⟩

def OrdinaryRemainingZF : Prop :=
  ∀ ht : R z₀ Q,
    Force B₀ PowerNames.Pure.axPower ⟨z₀,ht⟩ Axioms.emptyEnv ∧
    (∀ {n} (φ : Formula (n+1)), Force B₀ (allClose n (axSeparation φ))
      ⟨z₀,ht⟩ Axioms.emptyEnv) ∧
    (∀ {n} (φ : Formula (n+2)), Force B₀ (allClose n (axReplacement φ))
      ⟨z₀,ht⟩ Axioms.emptyEnv)

theorem ordinaryForcesZF_of_remaining
    {K D B : A} (pool : CodedCollapsePool R M K D B Q)
    (remain : OrdinaryRemainingZF R M Q) : OrdinaryForcesZF R M Q := by
  obtain ⟨_,htop⟩ := empty_condition_top R M pool
  intro ht φ hφ
  have hFixed : ∀ g, R g (unitGroup R M) → PortableMove.CondMove R M (identityAction R M Q) g z₀ z₀ :=
    fun g hg => identityAction_fixed R M Q g hg z₀ ht
  have hPair := PortableCheck.native_force_pairing R M Q (unitGroup R M) (unitIndex R M)
    (unitIncidence R M) (identityAction R M Q) z₀ ht htop hFixed (unit_meetSupports R M)
    ⟨z₀,ht⟩
  have ⟨hEmpty,hInf⟩ := PortableCheck.native_force_empty_infinity R M Q (unitGroup R M)
    (unitIndex R M) (unitIncidence R M) (identityAction R M Q) z₀ ht htop z₀
    (unitIndex_nonempty R M) hFixed ⟨z₀,ht⟩
  cases hφ with
  | extensionality =>
    exact native_force_extensionality R M Q (unitGroup R M) (unitIndex R M)
      (unitIncidence R M) (identityAction R M Q) ⟨z₀,ht⟩
  | foundation =>
    exact native_force_foundation R M Q (unitGroup R M) (unitIndex R M)
      (unitIncidence R M) (identityAction R M Q) ⟨z₀,ht⟩
  | empty => exact hEmpty
  | pairing => exact hPair
  | union => exact ordinary_force_union R M Q ⟨z₀,ht⟩
  | power => exact (remain ht).1
  | infinity => exact hInf
  | separation ψ => exact (remain ht).2.1 ψ
  | replacement ψ => exact (remain ht).2.2 ψ

omit [Countable A] in
theorem sourcePreparation_of_ordinary_remaining_ZF
    (remain : ∀ (T : Type) [Countable T] (rel : T → T → Prop) (N : WModelOfZF rel)
      (K D Q : T), CodedCollapsePool rel N K D (power rel N K) Q →
      OrdinaryRemainingZF rel N Q) : Q42Composition.SourcePreparation :=
  sourcePreparation_of_literal_collapse_ZF (fun T hCount rel N K D Q h =>
    @ordinaryForcesZF_of_remaining T hCount rel N Q K D (power rel N K) h
      (@remain T hCount rel N K D Q h))

def OrdinaryForcesReplacement : Prop :=
  ∀ (ht : R z₀ Q) {n} (φ : Formula (n+2)),
    Force B₀ (allClose n (axReplacement φ)) ⟨z₀,ht⟩ Axioms.emptyEnv

theorem ordinaryForcesZF_of_replacement {K D B : A}
    (pool : CodedCollapsePool R M K D B Q)
    (repl : OrdinaryForcesReplacement R M Q) : OrdinaryForcesZF R M Q := by
  apply ordinaryForcesZF_of_remaining R M Q pool
  intro ht
  have htop := (empty_condition_top R M pool).2
  exact ⟨ordinary_force_power R M Q ht htop ⟨z₀,ht⟩,
    fun φ => ordinary_force_separation R M Q φ ⟨z₀,ht⟩,fun φ => repl ht φ⟩

omit [Countable A] in
theorem sourcePreparation_of_ordinary_replacement
    (repl : ∀ (T : Type) [Countable T] (rel : T → T → Prop) (N : WModelOfZF rel)
      (K D Q : T), CodedCollapsePool rel N K D (power rel N K) Q →
      OrdinaryForcesReplacement rel N Q) : Q42Composition.SourcePreparation :=
  sourcePreparation_of_literal_collapse_ZF (fun T hCount rel N K D Q h =>
    @ordinaryForcesZF_of_replacement T hCount rel N Q K D (power rel N K) h
      (@repl T hCount rel N K D Q h))

#print axioms ordinaryForcesZF_of_replacement
#print axioms sourcePreparation_of_ordinary_replacement
#print axioms sourcePreparation_of_ordinary_remaining_ZF
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTrivial
