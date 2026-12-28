import KYPortableLiteralRegularCutoffs
import KYSyntacticLiteralEastonSystem

/-! Geometry for the original Q4.2 forcing starts from the literal
active-stage definition and internally inaccessible κ. The stage
table and set of cuts are built, not passed in as abstract parameters. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston

open InternalLos InternalZF
open KYGroundModel GroundDischarge GroundHS ZFSyntax FiniteRowTransfer
open PriorEastonStages (activeAt inaccessibleAt cardAt strongLimitAt)
open scoped Classical

set_option Elab.async false
set_option maxHeartbeats 385000
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)
local notation "Ω" => InternalOmega.omega R M

/-- Consume the actual active-set equation, in the original standard
membership language, and the exact cofinality conclusion. -/
theorem exists_literal_source_geometry {D K : A}
    (hK : realize R (inaccessibleAt 0 1) (![Ω,K] : Fin 2 → A))
    (hD : ∀ a, R a D ↔ R a K ∧ realize R (activeAt 1 0) (![a,Ω] : Fin 2 → A))
    (hCo : Cofinal R D K) :
    ∃ C Cuts, SourceGeometry R M D C Cuts K ∧
      (∀ a L, Edge R C a L ↔ R a D ∧ CodedSuccessorCard R M K a L) ∧
      ExactRegularCutoffs R M Ω K Cuts := by
  have hΩ : R Ω K := hK.1
  have hKI : CodedInitial R M K :=
    (realize_cardAt_internal R M 1 (![Ω,K] : Fin 2 → A)).1 hK.2.1.1
  have subD (a : A) (ha : R a D) : R a K := ((hD a).1 ha).1
  have hStrong : CodedStrongLimit R M K := strongLimit_of_formula R M 1 (![Ω,K] : Fin 2 → A) hK.2.2
  have next (a : A) (ha : R a D) : ∃! b, CodedSuccessorCard R M K a b :=
    successor_below_coded_strongLimit R M hKI.1 hStrong (subD a ha)
  obtain ⟨C,hC,edge⟩ := exists_literal_successor_table R M D K next
  obtain ⟨Cuts,hCuts⟩ := exists_literal_regular_cutoffs R M Ω K
  refine ⟨C,Cuts,⟨hC,?_,CodedOrdinal.member R M hKI.1 hΩ,?_,?_,
    hCuts.contains_kappa R M hK,hKI,hΩ,subD,hCo⟩,edge,hCuts⟩
  · intro a L he
    obtain ⟨ha,hL⟩ := (edge a L).1 he
    have haI := literal_active_geometry R M ((hD a).1 ha).2
    exact ⟨K,haI.1,haI.2.1,haI.2.2,hL⟩
  · intro δ hδ
    exact hCuts.ordinal R M hδ
  · intro δ hδ
    exact hCuts.nonzero R M hδ

theorem exists_literal_source_from_active_cofinal {D K : A}
    (hK : realize R (inaccessibleAt 0 1) (![Ω,K] : Fin 2 → A))
    (hD : ∀ a, R a D ↔ R a K ∧ realize R (activeAt 1 0) (![a,Ω] : Fin 2 → A))
    (hCo : Cofinal R D K) :
    ∃ C Cuts, Nonempty (ActualSource R M D C Cuts K) ∧
      (∀ a L, Edge R C a L ↔ R a D ∧ CodedSuccessorCard R M K a L) ∧
      ExactRegularCutoffs R M Ω K Cuts := by
  obtain ⟨C,Cuts,hGeom,hC,hCuts⟩ := exists_literal_source_geometry R M hK hD hCo
  exact ⟨C,Cuts,exists_actualSource R M D C Cuts K hGeom,hC,hCuts⟩

#print axioms exists_literal_source_geometry
#print axioms exists_literal_source_from_active_cofinal
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston

