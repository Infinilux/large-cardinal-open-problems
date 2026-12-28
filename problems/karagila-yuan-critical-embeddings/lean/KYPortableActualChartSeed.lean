import KYPortableGroundUltraIdentityValue
import KYPortableTailSeedRead

/-! The proved literal seed meets the concrete tail chart's input. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF.PortableGroundUltrapower
open InternalLos KYGroundModel GroundDischarge GroundHS ZFSyntax
open KYGroundModel.PortableMeasure (CompleteMeasure PressesDown)
open InternalSeed (FunctionCode Edge)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 425000

universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R) {K U : A}
variable (hU : CompleteMeasure R M K U) (C : PortableCandidate.Certificate R M K U)

include hU C in
theorem exists_actual_chart_identity_seed (hK : CodedInitial R M K)
    (hω : R (InternalOmega.omega R M) K) (hN : PressesDown R M K U) :
    ∃ F, ChartIdentitySeed R M (K:=K) (U:=U) F := by
  let f := actualIdentityRep R M K
  let F := PortableCandidate.repCode R M f
  have hRead (i : Index R K) (y : A) : Edge R M F i.val y ↔ y=i.val :=
    PortableCandidate.repCode_edge R M f i y
  have row (i : A) (hi : R i K) : Edge R M F i i :=
    (hRead ⟨i,hi⟩ i).2 rfl
  have entries (p : A) (hp : R p F) : ∃ i y, R i K ∧ R y K ∧ p=pair R M i y := by
    obtain ⟨i,he⟩ := (PortableCandidate.repCode_exact R M f p).1 hp
    exact ⟨i.val,i.val,i.property,i.property,he⟩
  have readEdge (i y : A) (h : Edge R M F i y) : ∃ hi : R i K, y=i := by
    obtain ⟨i',hi⟩ := (PortableCandidate.repCode_exact R M f (pair R M i y)).1 h
    obtain ⟨e₁,e₂⟩ := pair_inj R M hi
    exact ⟨e₁.symm ▸ i'.property,e₂.trans e₁.symm⟩
  have hG : FunctionCode R M F K K :=
    ⟨fun i hi => ⟨i,hi,row i hi⟩,entries,fun i y z e e' =>
      (readEdge i y e).choose_spec.trans (readEdge i z e').choose_spec.symm⟩
  exact ⟨F,hG,row,value_of_identity_literal R M hU C hK hω hN⟩

#print axioms exists_actual_chart_identity_seed
end KaragilaYuan.SyntacticForcingModel.InternalZF.PortableGroundUltrapower
