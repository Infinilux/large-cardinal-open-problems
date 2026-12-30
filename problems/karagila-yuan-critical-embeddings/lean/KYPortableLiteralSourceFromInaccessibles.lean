import KYPortableLiteralSourceGeometry
import KYPortableActiveStages

namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston
open InternalLos InternalZF
open KYGroundModel GroundDischarge GroundHS ZFSyntax FiniteRowTransfer
open PriorEastonStages (activeAt)
set_option Elab.async false
set_option maxHeartbeats 950000
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)
local notation "Ω" => InternalOmega.omega R M

/-- Assemble the exact geometry when inaccessibles are internally
unbounded below κ. The existing active-stage theorem gives strict
cofinality of the non-Mahlo stages, and no extra stage-set premise. -/
theorem exists_literal_source_from_unbounded_inaccessibles {K : A}
    (hK : IsInaccessible R Ω K)
    (unc : ∀ x, R x K → ∃ a, R a K ∧ R x a ∧ IsInaccessible R Ω a) :
    ∃ D C Cuts, Nonempty (ActualSource R M D C Cuts K) ∧
      (∀ a, R a D ↔ R a K ∧ realize R (activeAt 1 0) (![a,Ω] : Fin 2 → A)) ∧
      (∀ a L, Edge R C a L ↔ R a D ∧ CodedSuccessorCard R M K a L) ∧
      ExactRegularCutoffs R M Ω K Cuts := by
  have hKO := (inaccessible_initial R M hK).2.1.1
  obtain ⟨D,hD,hUnc⟩ := exists_actual_cofinal_active R M rfl hKO unc
  have hCo : Cofinal R D K := fun x hx => by
    obtain ⟨a,ha,hxa,_⟩ := hUnc x hx
    exact ⟨a,ha,.inl hxa⟩
  obtain ⟨C,Cuts,hActual,hC,hCuts⟩ := exists_literal_source_from_active_cofinal R M hK hD hCo
  exact ⟨D,C,Cuts,hActual,hD,hC,hCuts⟩


#print axioms exists_literal_source_from_unbounded_inaccessibles
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston

