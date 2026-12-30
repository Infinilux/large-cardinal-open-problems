import KYPortableMeasuredPowerLimit

/-! The literal inaccessible formula for the prepared measurable,
using a genuine ground well-order of each internal powerset. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston
open InternalLos InternalZF
open KYGroundModel PortableMeasure ZFSyntax GroundDischarge GroundHS
open PriorEastonStages (inaccessibleAt strongLimitAt cardAt bijAt internalPowerAt)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1700000
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

theorem measured_small_power_initial {K U a : A} (m : CompleteMeasure R M K U)
    (hK : CodedOrdinal R K) (choice : NamedChoice R M) (ha : R a K) :
    ∃ b F, R b K ∧ CodedInitial R M b ∧ CodedBijection R M (power R M a) b F := by
  let p := power R M a
  obtain ⟨L,hw,hlin⟩ := coded_wellOrder_of_namedChoice R M choice p
  obtain ⟨d,F,hF⟩ := internal_orderType_exists R M hw hlin
  have hd : CodedOrdinal R d :=
    ⟨hF.target_transitive,internal_orderType_target_linear R M hlin hF⟩
  have bij : CodedBijection R M p d F := by
    refine ⟨⟨hF.total,hF.entries,hF.single,?_⟩,hF.onto⟩
    intro x y v hx hy
    rcases hlin x y (hF.edge_read R M hx).1 (hF.edge_read R M hy).1 with h|h|h
    · exact h
    · exact (InternalOmega.not_self R M v ((hF.order x y v v hx hy).2 h)).elim
    · exact (InternalOmega.not_self R M v ((hF.order y x v v hy hx).2 h)).elim
  obtain ⟨J,hJ⟩ := coded_inverse_bijection R M bij
  have hdk : R d K := by
    by_contra h
    obtain ⟨I,hI⟩ := coded_inclusion R M (CodedOrdinal.sub_of_not_mem R M hK hd h)
    obtain ⟨N,hN⟩ := coded_compose R M hI hJ.toCodedInjection
    exact no_injection_measured_to_short_power R M m ha hN
  obtain ⟨b,H,hbd,hb,hHd⟩ := least_coded_initial_type R M hd
  obtain ⟨I,hI⟩ := coded_inverse_bijection R M hHd
  obtain ⟨G,hG⟩ := coded_compose_bij R M bij hI
  exact ⟨b,G,hbd.elim (fun e => e.symm ▸ hdk) (fun hm => hK.1 b d hm hdk),hb,hG⟩

theorem realizes_measured_strongLimit {K U : A} (m : CompleteMeasure R M K U)
    (hK : CodedOrdinal R K) (choice : NamedChoice R M) :
    realize R (strongLimitAt 0) (fun _ : Fin 1 => K) := by
  simp only [strongLimitAt,realize_model_boundedAll R,realize_model_boundedEx R,realize,
    realize_internal_power R M,realize_cardAt_internal R M,realize_bijAt_internal R M]
  intro a ha
  obtain ⟨b,F,hb,hb',hF⟩ := measured_small_power_initial R M m hK choice ha
  exact ⟨power R M a,b,hb,F,rfl,hb',hF⟩

theorem realizes_measured_inaccessible {K U : A} (m : CompleteMeasure R M K U)
    (hK : CodedInitial R M K) (choice : NamedChoice R M) (hω : R (InternalOmega.omega R M) K) :
    realize R (inaccessibleAt (0 : Fin 2) 1) (![InternalOmega.omega R M,K] : Fin 2 → A) := by
  exact ⟨hω,realizes_regular_of_measure R M m hK hω,
    realizes_measured_strongLimit R M m hK.1 choice⟩

#print axioms realizes_measured_inaccessible
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston
