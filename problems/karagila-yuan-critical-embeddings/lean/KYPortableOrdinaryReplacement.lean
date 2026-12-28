import KYPortableOrdinaryZF
import KYSyntacticNativeReplacement

/-! Each standard Replacement instance in the actual trivial-action collapse.
The common native construction uses internal name-rank bounds, not an
assumption that the generic extension already satisfies Replacement. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTrivial
open InternalLos InternalZF InternalFoundation PortableMove
open KYGroundModel ZFSyntax GroundNameAction GroundDischarge GroundHS
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1500000
noncomputable section
universe u
variable {A : Type u} [Countable A] (R : A → A → Prop) (M : WModelOfZF R) (Q : A)
local notation "z₀" => InternalOmega.zero R M
local notation "G₀" => unitGroup R M
local notation "I₀" => unitIndex R M
local notation "C₀" => unitIncidence R M
local notation "Act₀" => identityAction R M Q
local notation "η" => (![G₀,I₀,C₀,Act₀,z₀])
local notation "Z" => canonicalTags R M
local notation "cov" => childCover_of_ZF R M Q
local notation "d" => ordinaryValues R M Q
local notation "Laws" => ordinaryLaws R M Q
local notation "P₀" => Cond R nativeLanguage d
local notation "A₀" => HSCode R nativeLanguage d
local notation "B₀" => codeFrame R nativeLanguage d Laws
local instance : Preorder P₀ := codePreorder R nativeLanguage d Laws
local instance : Fact (CodeLaws R nativeLanguage d) := ⟨Laws⟩

theorem ordinary_force_replacement_of_ranks {rank : Formula 2} (RB : RankBounds R rank)
    (ht : R z₀ Q) (htop : ∀ p, R p Q → le R p z₀)
    {n} (φ : Formula (n+2)) (p : P₀) :
    Force B₀ (allClose n (axReplacement φ)) p Axioms.emptyEnv := by
  apply PortableCheck.native_force_of_all_ground_meeting R M Q G₀ I₀ C₀ Act₀
    (allClose n (axReplacement φ)) p _
  intro F hF _ _
  change realize (genericMem B₀ F hF) (allClose n (axReplacement φ))
    (classOf B₀ F hF ∘ (Axioms.emptyEnv : Fin 0 → A₀))
  have he : classOf B₀ F hF ∘ (Axioms.emptyEnv : Fin 0 → A₀) = Axioms.emptyEnv :=
    Subsingleton.elim _ _
  rw [he]
  apply (realize_allClose _ _).2
  intro ρ
  have surj : Function.Surjective (classOf B₀ F hF) := by
    intro x
    exact Quotient.inductionOn x (fun a => ⟨a,rfl⟩)
  choose f hf using fun i => surj (ρ i)
  have hρ : classOf B₀ F hF ∘ f = ρ := funext hf
  rw [← hρ]
  apply generic_replacement_of_collected_covers R M nativeHSGuard Q Z η cov
    (native_HSCode_child R M Q G₀ I₀ C₀ Act₀) F hF φ f
  · intro a
    obtain ⟨Y,hY⟩ := exists_owned_replacement_pool R M nativeHSGuard Q Z η cov RB φ f a
    have hid : IdentityConditionAction R M Q G₀ Act₀ :=
      ⟨z₀,unitGroup_nonempty R M,identityAction_fixed R M Q z₀ (unitGroup_nonempty R M)⟩
    obtain ⟨O,hO⟩ := covering_orbit_root R M Q G₀ I₀ C₀ Act₀ z₀
      (ordinary_orbitAction R M Q z₀ ht htop) hid Y
    exact ⟨Y,O,hY,hO⟩
  · intro a
    exact generic_separation_of_admitted_roots R M nativeHSGuard Q Z η cov
      (native_HSCode_child R M Q G₀ I₀ C₀ Act₀)
      F hF (rangeFormula φ) (extend a f)
      (exists_ordinary_separation_name R M Q (rangeFormula φ) (extend a f))

end

section
variable {A : Type} [Countable A] (R : A → A → Prop) (M : WModelOfZF R) (Q : A)
theorem ordinaryForcesReplacement_of_ranks {rank : Formula 2} (RB : RankBounds R rank)
    {K D B : A} (pool : CodedCollapsePool R M K D B Q) :
    OrdinaryForcesReplacement R M Q := by
  intro ht n φ
  exact ordinary_force_replacement_of_ranks R M Q RB ht
    (empty_condition_top R M pool).2 φ ⟨InternalOmega.zero R M,ht⟩

#print axioms ordinary_force_replacement_of_ranks
#print axioms ordinaryForcesReplacement_of_ranks
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTrivial
