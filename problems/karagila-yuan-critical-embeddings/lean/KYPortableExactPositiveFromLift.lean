import KYPortableDerivedCertificate
import KYPortableDerivedNormalCritical
import KYSyntacticPreparedEndpoint

/-! Close the literal positive clause, including the critical
cardinal test, from the same amenable lift and exact seed cut. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF.PortableGroundUltrapower
open InternalLos InternalSeed KYGroundModel ZFSyntax
open KYGroundModel.PortableMeasure (CompleteMeasure edge)
open KYGroundModel.UltrapowerChoiceSentence (choiceAt)
open KYGroundModel.GlobalUltrapowerSentence
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1700000
universe u v
variable {A : Type u} {B : Type v} (R : A → A → Prop) (M : WModelOfZF R)
variable (S : B → B → Prop) (N : WModelOfZF S) (e : EndExtension S R) (j : A → B)

include N in
theorem exact_critical_witness_of_lift {K : A}
    (elem : Elementary R S j) (hK : CodedOrdinal R K)
    (hω : R (InternalOmega.omega R M) K) (σ : B) (inside : S σ (j K))
    (cut : ∀ y, S y σ ↔ ∃ a, R a K ∧ y=j a)
    (images : ∀ D : A, ∃ L, ∀ f g, edge R M L f g ↔ R f D ∧ g=e.map (j f))
    (choice : ∀ U, CompleteMeasure R M K U → realize R (choiceAt 0 1) (![K,U] : Fin 2 → A)) :
    realize R (uncountableCardinalAt 1 0) (![InternalOmega.omega R M,K] : Fin 2 → A) ∧
      ∃ U, realize R (globalCriticalUltrapowerAt 0 0 1) (![K,U] : Fin 2 → A) := by
  obtain ⟨L,hL⟩ := images (power R M K)
  have own : OwnedSeedTest R M S j K σ := by
    apply ownedSeedTest_of_exact_graph R M S j K σ e.map (fun y => (e.mem_iff σ (j y)).symm) L
    intro a y
    exact (hL a y).trans (and_congr (mem_power R M K a) Iff.rfl)
  obtain ⟨U,m,normal,read⟩ := exists_normal_measure_of_exact_seed_cut R M S N j elem hK inside cut own
  have hunc := uncountableCardinal_of_complete R M hK hω m
  have hInit : CodedInitial R M K := by
    refine ⟨hK,?_⟩
    rintro a ha ⟨F,hF⟩
    obtain ⟨G,hG⟩ := coded_inverse_bijection R M hF
    exact hunc.2.2 a ha ⟨G,hG.toCodedInjection⟩
  let C := candidate_of_amenable_seed_lift R M S N e j m elem σ inside read images (choice U m)
  refine ⟨(realize_uncountableCardinalAt_internal R M 1 0 ![InternalOmega.omega R M,K]).2 hunc,
    U,?_,choice U m,?_,?_,realizes_literal_critical R M C m hInit hω normal⟩
  · exact (PortableCandidate.realize_properMeasure R 0 1 ![K,U]).2 C.proper
  · exact (PortableCandidate.realize_charts R M 0 1 ![K,U]).2 C.charts
  · exact (PortableCandidate.realize_compatibility R M 0 1 ![K,U]).2 C.compatible

#print axioms exact_critical_witness_of_lift
end KaragilaYuan.SyntacticForcingModel.InternalZF.PortableGroundUltrapower
