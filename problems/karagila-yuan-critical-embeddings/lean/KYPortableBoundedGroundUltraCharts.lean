import KYPortableBoundedGroundUltraExtensional
import KYSyntacticMostowskiCollapse

/-! The actual bounded chart meets the original pure semantic
`chartAt` and `allChartsAt` predicates, including every member of the
literal quotient-relation code. No substitute predicates are assumed. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF.PortableGroundUltrapower

open InternalLos KYGroundModel GroundDischarge GroundHS ZFSyntax
open KYGroundModel.PortableMeasure (CompleteMeasure NamedChoice)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1150000
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)
variable {K U B : A} (C : QuotientChart R M K U B)

theorem QuotientChart.exact_candidate_classes (c : A) :
    R c C.classes ↔ ∃ f, R f C.raw ∧ PortableCandidate.Class R M K U C.raw c f := by
  refine (C.class_spec c).trans (exists_congr (fun f => and_congr_right (fun hf => ?_)))
  have h (g : A) : (R g C.raw ∧ ordEdge R M C.eqv g f) ↔
      R g C.raw ∧ PortableCandidate.Compare R M false K U g f := by
    exact ⟨fun h => ⟨h.1,((C.eqv_spec _ _).1 h.2).2⟩,fun h =>
      ⟨h.1,(C.eqv_spec _ _).2 ⟨⟨h.1,hf⟩,h.2⟩⟩⟩
  exact forall_congr' (fun g => iff_congr Iff.rfl (h g))

theorem QuotientChart.exact_candidate_relation :
    PortableCandidate.QuotientRelationFor R M K U C.classes C.membership := by
  intro p
  constructor
  · intro hp
    obtain ⟨c,d,hc,hd,rfl⟩ := C.member_entries p hp
    obtain ⟨_,f,g,hf,hg,he⟩ := (C.member_spec c d).1 hp
    exact ⟨c,d,hc,hd,rfl,f,g,hf,hg,((C.lower_spec _ _).1 he).2⟩
  · rintro ⟨c,d,hc,hd,rfl,f,g,hf,hg,h⟩
    exact (C.member_spec c d).2 ⟨⟨hc,hd⟩,f,g,hf,hg,
      (C.lower_spec f g).2 ⟨⟨C.class_member_raw R M hc hf,C.class_member_raw R M hd hg⟩,h⟩⟩

theorem QuotientChart.exact_candidate_chart {F T : A} (hB : InternalTransitive R B)
    (collapse : PortableCandidate.CollapseFor R M F C.classes T C.membership) :
    PortableCandidate.ChartFor R M K U B C.raw C.classes C.membership F T :=
  ⟨hB,C.pool,C.exact_candidate_classes R M,C.exact_candidate_relation R M,collapse⟩

theorem actual_portable_charts (hU : CompleteMeasure R M K U) (AC : NamedChoice R M)
    (hωK : R (InternalOmega.omega R M) K) : PortableCandidate.Charts R M K U := by
  intro B hB
  obtain ⟨C,hWF,hExt⟩ := exists_wellFounded_extensional_quotientChart R M hU AC hωK hB
  obtain ⟨F,T,hC⟩ := exists_coded_mostowskiCollapse R M hWF hExt
  exact ⟨C.raw,C.classes,C.membership,F,T,C.exact_candidate_chart R M hB hC⟩

theorem realize_actual_allCharts {n} (k u : Fin n) (ρ : Fin n → A)
    (hU : CompleteMeasure R M (ρ k) (ρ u)) (AC : NamedChoice R M)
    (hωK : R (InternalOmega.omega R M) (ρ k)) :
    realize R (GlobalUltrapowerSentence.allChartsAt k u) ρ :=
  (PortableCandidate.realize_charts R M k u ρ).2 (actual_portable_charts R M hU AC hωK)

#print axioms QuotientChart.exact_candidate_relation
#print axioms actual_portable_charts
#print axioms realize_actual_allCharts
end KaragilaYuan.SyntacticForcingModel.InternalZF.PortableGroundUltrapower

