import KYPortableOrdinaryReplacement
import KYSyntacticInternalRankBounds

/-! The ordinary quotient of any of the native condition pools with an
empty weakest condition is a model of ZF, and inherits ordinary Choice
from the ground. No special assumptions about a collapse pool are used. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTrivial
open InternalLos InternalZF InternalFoundation PortableMove
open KYGroundModel ZFSyntax GroundHS GroundDischarge GroundNameAction
open KYGroundModel.PortableMeasure (NamedChoice realize_namedChoice)
open KYForcingNames.Atomic (GenericOver)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1300000
noncomputable section
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R) (Q : A)
local notation "z₀" => InternalOmega.zero R M
local notation "G₀" => unitGroup R M
local notation "I₀" => unitIndex R M
local notation "C₀" => unitIncidence R M
local notation "Act₀" => identityAction R M Q
local notation "d" => ordinaryValues R M Q
local notation "Laws" => ordinaryLaws R M Q
local notation "P₀" => Cond R nativeLanguage d
local notation "H₀" => HSCode R nativeLanguage d
local notation "B₀" => codeFrame R nativeLanguage d Laws
local instance : Preorder P₀ := codePreorder R nativeLanguage d Laws
local instance : Fact (CodeLaws R nativeLanguage d) := ⟨Laws⟩

theorem ordinary_forces_ZF_of_top [Countable A] (ht : R z₀ Q)
    (htop : ∀ p, R p Q → le R p z₀) {φ : Formula 0} (hφ : IsZFAxiom φ) :
    Force B₀ φ ⟨z₀,ht⟩ Axioms.emptyEnv := by
  have hFixed : ∀ g, R g G₀ → CondMove R M Act₀ g z₀ z₀ :=
    fun g hg => identityAction_fixed R M Q g hg z₀ ht
  have hPair := PortableCheck.native_force_pairing R M Q G₀ I₀ C₀ Act₀ z₀ ht htop
    hFixed (unit_meetSupports R M) ⟨z₀,ht⟩
  have ⟨hEmpty,hInf⟩ := PortableCheck.native_force_empty_infinity R M Q G₀ I₀ C₀ Act₀ z₀ ht
    htop z₀ (unitIndex_nonempty R M) hFixed ⟨z₀,ht⟩
  cases hφ with
  | extensionality => exact native_force_extensionality R M Q G₀ I₀ C₀ Act₀ ⟨z₀,ht⟩
  | foundation => exact native_force_foundation R M Q G₀ I₀ C₀ Act₀ ⟨z₀,ht⟩
  | empty => exact hEmpty
  | pairing => exact hPair
  | union => exact ordinary_force_union R M Q ⟨z₀,ht⟩
  | power => exact ordinary_force_power R M Q ht htop ⟨z₀,ht⟩
  | infinity => exact hInf
  | separation ψ => exact ordinary_force_separation R M Q ψ ⟨z₀,ht⟩
  | replacement ψ =>
    exact ordinary_force_replacement_of_ranks R M Q
      (actual_internal_rank_bounds R M) ht htop ψ ⟨z₀,ht⟩

theorem ordinary_generic_ZF_of_top [Countable A] (ht : R z₀ Q)
    (htop : ∀ p, R p Q → le R p z₀) (F : Set P₀) (gF : GenericOver (obligations B₀) F) :
    WModelOfZF (genericMem B₀ F gF) := by
  intro φ hφ
  obtain ⟨p,hp⟩ := gF.nonempty
  have hpTop : p ≤ (⟨z₀,ht⟩ : P₀) :=
    (code_below R nativeHSGuard Q (canonicalTags R M) ![G₀,I₀,C₀,Act₀,z₀] _ _).2
      (htop p.val p.property)
  have hasTop : (⟨z₀,ht⟩ : P₀)∈F := gF.up hp hpTop
  have e : classOf B₀ F gF ∘ (Fin.elim0 : Fin 0 → H₀) = Axioms.emptyEnv :=
    Subsingleton.elim _ _
  exact e ▸ (truth B₀ F gF φ Fin.elim0).1 ⟨_,hasTop,ordinary_forces_ZF_of_top R M Q ht htop hφ⟩

theorem ordinary_namedChoice_of_top (ht : R z₀ Q) (htop : ∀ p, R p Q → le R p z₀)
    (F : Set P₀) (gF : GenericOver (obligations B₀) F)
    (meet : ∀ E : A, (∀ p : P₀, ∃ q≤p, R q.val E) → ∃ q∈F, R q.val E)
    (N : WModelOfZF (genericMem B₀ F gF)) (AC : NamedChoice R M) :
    NamedChoice (genericMem B₀ F gF) N :=
  (realize_namedChoice _ N).1
    (PortableCheck.ordinary_quotient_realizes_choice R M Q G₀ I₀ C₀ Act₀ z₀ ht htop z₀
      (unitIndex_nonempty R M) (identityAction_fixed R M Q) (unit_meetSupports R M)
      F gF meet N ((realize_namedChoice R M).2 AC))

#print axioms ordinary_generic_ZF_of_top
#print axioms ordinary_namedChoice_of_top
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTrivial
