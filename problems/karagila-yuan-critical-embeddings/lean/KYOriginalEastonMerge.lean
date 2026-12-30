import KYOriginalEastonPool
import KYSyntacticLiteralEastonStagePacks

/-! Compatibility in the original forcing needs packing strictly
below α, not merely into α below α⁺. Strong-limit bounding gives
the required internal smallness with no use of ambient cardinals. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston.Original
open InternalLos InternalZF
open KYGroundModel ZFSyntax FiniteRowTransfer GroundHS GroundDischarge
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 700000
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)
local notation "z₀" => InternalOmega.zero R M
local notation "z₁" => InternalOmega.succ R M z₀
local notation "z₂" => InternalOmega.succ R M z₁

theorem original_stage_packs {D L : A} (width : WidthIdentity R D L)
    (active : ∀ a, R a D → R (InternalOmega.omega R M) a ∧
      CodedInitial R M a ∧ CodedStrongLimit R M a) :
    StagePacks R M L := by
  intro a w hw β hβ
  obtain ⟨ha,e⟩ := (width a w).1 hw
  subst w
  obtain ⟨hΩ,hOrd,hStrong⟩ := active a ha
  have hNat := InternalOmega.omega_inductive R M
  have two : R z₂ a := hOrd.1.1 _ _ (hNat.2 z₁ (hNat.2 z₀ hNat.1)) hΩ
  obtain ⟨b,hb,hLeft,hRight⟩ : ∃ b, R b a ∧ sub R z₂ b ∧ sub R β b := by
    by_cases h : R z₂ β
    · exact ⟨β,hβ,fun c hc => (CodedOrdinal.member R M hOrd.1 hβ).1 c z₂ hc h,fun _ h => h⟩
    · exact ⟨z₂,two,fun _ h => h,
        CodedOrdinal.sub_of_not_mem R M (CodedOrdinal.member R M hOrd.1 hβ)
          (CodedOrdinal.member R M hOrd.1 two) h⟩
  obtain ⟨J,hJ⟩ := coded_inclusion R M hLeft
  obtain ⟨S,hS⟩ := coded_inclusion R M hRight
  obtain ⟨T,hT⟩ := coded_product R M hJ hS
  obtain ⟨K,hK⟩ := coded_inclusion_square_into_twice_power R M b
  obtain ⟨γ,V,hγ,hV⟩ := hStrong b hb
  obtain ⟨V',hV'⟩ := power_injection_of_coded R M hV
  obtain ⟨ξ,X,hξ,hX⟩ := hStrong γ hγ
  obtain ⟨P₁,p₁⟩ := coded_compose R M hT hK
  obtain ⟨P₂,p₂⟩ := coded_compose R M p₁ hV'
  obtain ⟨P₃,p₃⟩ := coded_compose R M p₂ hX
  exact ⟨ξ,P₃,hξ,p₃⟩

theorem original_add_compatible_merge {D Cuts L Q : A}
    (width : WidthIdentity R D L) (hL : GraphOn R D L)
    (pool : ∀ p, R p Q ↔ AddEastonCondition R M p D Cuts)
    (active : ∀ a, R a D → R (InternalOmega.omega R M) a ∧
      CodedInitial R M a ∧ CodedStrongLimit R M a)
    (cut : ∀ δ, R δ Cuts → CodedOrdinal R δ) :
    PortableCohen.CompatibleMerge R M Q := by
  have P : Pool R M Q D (single R M z₀) L (upair R M z₀ z₁) Cuts :=
    fun p => (pool p).trans (condition_iff_add R M p D L Cuts width).symm
  apply pool_compatible_merge R M P hL _ cut (original_stage_packs R M width active)
  intro a b h
  obtain ⟨ha,e⟩ := (width a b).1 h
  subst b
  exact (active a ha).2.1.1

#print axioms original_stage_packs
#print axioms original_add_compatible_merge
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston.Original
