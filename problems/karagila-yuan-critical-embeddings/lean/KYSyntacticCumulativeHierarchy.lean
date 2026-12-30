import KYSyntacticHierarchyStageSyntax

/-! The genuine cumulative hierarchy in any membership model of
standard ZF. Every stage graph is internally owned; this uses
Replacement, not Collection or external well-foundedness. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF
open InternalLos KYGroundModel GroundDischarge GroundHS ZFSyntax
open UltrapowerSentence (boundedEx)
open KYGroundModel.PortableMeasure (replace_range)
open InternalSeed (Edge)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 325000

universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

theorem hierarchy_stage_exists {α : A} (hα : CodedOrdinal R α) : ∃ X, HierarchyStage R M α X := by
  obtain ⟨F,hF⟩ := internal_hierarchy_history R M (CodedOrdinal.succ R M hα)
  obtain ⟨X,he⟩ := openRun_total R M hF ((InternalOmega.mem_succ R M α α).2 (Or.inl rfl))
  exact ⟨X,F,hF,he⟩

theorem hierarchy_stage_unique {α X Y : A} (hα : CodedOrdinal R α)
    (hX : HierarchyStage R M α X) (hY : HierarchyStage R M α Y) : X=Y := by
  obtain ⟨F,hF,hFX⟩ := hX
  obtain ⟨G,hG,hGY⟩ := hY
  have e := openRun_unique R M (CodedOrdinal.succ R M hα) hF hG (fun i H x y hx hy =>
    hierarchyStep_unique R M ((historyStep_hierarchy R M i H x).1 hx)
      ((historyStep_hierarchy R M i H y).1 hy))
  exact openRun_single R M hF hFX (e.symm ▸ hGY)

theorem hierarchy_stage_of_history {a i F X : A} (ha : CodedOrdinal R a) (hi : R i a)
    (hF : OpenRun R M (HistoryStep R hierarchyStepF Fin.elim0) a F)
    (hX : Edge R M F i X) : HierarchyStage R M i X := by
  have hiO := CodedOrdinal.member R M ha hi
  obtain ⟨G,hG⟩ := exists_restrictOrderGraph R M F (InternalOmega.succ R M i)
  have hCut := CodedOrdinal.eq_or_mem_of_sub R M (CodedOrdinal.succ R M hiO) ha
    (CodedOrdinal.succ_sub R M ha hi)
  refine ⟨G,openRun_restrict_closed_prefix R M ha hCut hF hG,?_⟩
  exact (restrictOrderGraph_edge R M hG i X).2
    ⟨(InternalOmega.mem_succ R M i i).2 (Or.inl rfl),hX⟩

theorem hierarchy_stage_equation {α X : A} (hα : CodedOrdinal R α)
    (hX : HierarchyStage R M α X) (x : A) :
    R x X ↔ ∃ j Y, R j α ∧ HierarchyStage R M j Y ∧ sub R x Y := by
  obtain ⟨F,hF,hFX⟩ := hX
  obtain ⟨B,hB⟩ := hF
  have hαCut := (InternalOmega.mem_succ R M α α).2 (Or.inl rfl)
  obtain ⟨X',hX'B,hFX'⟩ := hB.fn.total α hαCut
  have hXB : R X B := hB.fn.single α X' X hFX' hFX ▸ hX'B
  obtain ⟨H,hH,hRec⟩ := hB.steps α X hαCut hXB hFX
  have hCut := CodedOrdinal.succ R M hα
  have hRec' := (historyStep_hierarchy R M α H X).1 hRec
  constructor
  · intro h
    obtain ⟨j,Y,hj,hJY,hXY⟩ := (hRec' x).1 h
    have hj' := (InternalOmega.mem_succ R M α j).2 (Or.inr hj)
    have he := ((restrictOrderGraph_edge R M hH j Y).1 hJY).2
    exact ⟨j,Y,hj,hierarchy_stage_of_history R M hCut hj' ⟨B,hB⟩ he,hXY⟩
  · rintro ⟨j,Y,hj,hStage,hXY⟩
    have hj' := (InternalOmega.mem_succ R M α j).2 (Or.inr hj)
    obtain ⟨Y',_,hFY'⟩ := hB.fn.total j hj'
    have hStage' := hierarchy_stage_of_history R M hCut hj' ⟨B,hB⟩ hFY'
    have e := hierarchy_stage_unique R M (CodedOrdinal.member R M hα hj) hStage hStage'
    exact (hRec' x).2 ⟨j,Y,hj,(restrictOrderGraph_edge R M hH j Y).2 ⟨hj,e.symm ▸ hFY'⟩,hXY⟩

theorem hierarchy_stage_monotone {α β X Y : A} (hβ : CodedOrdinal R β)
    (hαβ : R α β) (hX : HierarchyStage R M α X) (hY : HierarchyStage R M β Y) : sub R X Y := by
  intro x hx
  obtain ⟨j,Z,hj,hZ,hSub⟩ := (hierarchy_stage_equation R M
    (CodedOrdinal.member R M hβ hαβ) hX x).1 hx
  exact (hierarchy_stage_equation R M hβ hY x).2 ⟨j,Z,hβ.1 j α hj hαβ,hZ,hSub⟩

theorem hierarchy_stage_succ_contains_subset {α X Y x : A} (hα : CodedOrdinal R α)
    (hX : HierarchyStage R M α X) (hY : HierarchyStage R M (InternalOmega.succ R M α) Y)
    (hx : sub R x X) : R x Y :=
  (hierarchy_stage_equation R M (CodedOrdinal.succ R M hα) hY x).2
    ⟨α,X,(InternalOmega.mem_succ R M α α).2 (Or.inl rfl),hX,hx⟩

#print axioms hierarchy_stage_exists
#print axioms hierarchy_stage_equation
#print axioms hierarchy_stage_monotone
end KaragilaYuan.SyntacticForcingModel.InternalZF
