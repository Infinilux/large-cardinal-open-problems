import KYPortableOrdinaryPower

/-! Every standard Separation instance in the actual trivial-action
preparatory frame. Together with the verified basic ZF clauses and
Power Set, only Replacement remains on this side of Q4.2. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTrivial
open InternalLos InternalZF InternalFoundation
open KYGroundModel ZFSyntax GroundDischarge GroundHS
open KYForcingNames.Atomic (GenericOver)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1250000
noncomputable section
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R) (Q : A)
local notation "z₀" => InternalOmega.zero R M
local notation "η" => (![unitGroup R M,unitIndex R M,unitIncidence R M,identityAction R M Q,z₀])
local notation "Z" => canonicalTags R M
local notation "cov" => childCover_of_ZF R M Q
local notation "d" => ordinaryValues R M Q
local notation "Laws" => ordinaryLaws R M Q
local notation "P₀" => Cond R nativeLanguage d
local notation "A₀" => HSCode R nativeLanguage d
local notation "B₀" => codeFrame R nativeLanguage d Laws
local instance : Preorder P₀ := codePreorder R nativeLanguage d Laws
local instance : Fact (CodeLaws R nativeLanguage d) := ⟨Laws⟩

theorem exists_ordinary_separation_name {n} (φ : Formula (n+1)) (ρ : Fin n → A₀) (a : A₀) :
    ∃ t : A₀, ∀ u, R u t.val ↔ SeparationCell R M nativeHSGuard Q Z η cov φ ρ a u := by
  obtain ⟨t,ht⟩ := exists_separation_root R M nativeHSGuard Q Z η cov φ ρ a
  have rows (u : A) (hu : R u t) : ∃ q, R q Q ∧ ∃ y, u=pair R M q y := by
    obtain ⟨p,_,y,he,_⟩ := (ht u).1 hu
    exact ⟨p.val,p.property,y.val,he⟩
  have child (q y : A) (_ : R q Q) (hy : R (pair R M q y) t) :
      realize R nativeLanguage.hs (extend y d) := by
    obtain ⟨_,_,y₀,h,_⟩ := (ht _).1 hy
    exact ((pair_inj R M h).2).symm ▸ y₀.property
  exact ⟨⟨t,ordinary_admit_labelled_root R M Q t rows child⟩,ht⟩

theorem ordinary_force_separation [Countable A]
    {n} (φ : Formula (n+1)) (p : P₀) :
    Force B₀ (allClose n (axSeparation φ)) p Axioms.emptyEnv := by
  apply PortableCheck.native_force_of_all_ground_meeting R M Q (unitGroup R M)
    (unitIndex R M) (unitIncidence R M) (identityAction R M Q) (allClose n (axSeparation φ)) p _
  intro F hF _ _
  change realize (genericMem B₀ F hF) (allClose n (axSeparation φ))
    (classOf B₀ F hF ∘ (Axioms.emptyEnv : Fin 0 → A₀))
  have he : classOf B₀ F hF ∘ (Axioms.emptyEnv : Fin 0 → A₀) = Axioms.emptyEnv := Subsingleton.elim _ _
  rw [he]
  apply (realize_allClose _ _).2
  intro ρ
  have surj : Function.Surjective (classOf B₀ F hF) := by
    intro x
    refine Quotient.inductionOn x (fun a => ⟨a,rfl⟩)
  choose f hf using fun i => surj (ρ i)
  have hρ : classOf B₀ F hF ∘ f = ρ := funext hf
  rw [← hρ]
  exact generic_separation_of_admitted_roots R M nativeHSGuard Q Z η cov
    (native_HSCode_child R M Q (unitGroup R M) (unitIndex R M)
      (unitIncidence R M) (identityAction R M Q))
    F hF φ f (exists_ordinary_separation_name R M Q φ f)

#print axioms ordinary_force_separation
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTrivial
