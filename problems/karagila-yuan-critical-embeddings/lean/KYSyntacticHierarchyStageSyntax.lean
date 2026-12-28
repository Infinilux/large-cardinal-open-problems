import KYSyntacticHierarchyRecipe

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

def HierarchyStage (α X : A) : Prop :=
  ∃ F, OpenRun R M (HistoryStep R hierarchyStepF Fin.elim0)
    (InternalOmega.succ R M α) F ∧ Edge R M F α X

def hierarchyStageAt {n} (α X : Fin n) : Formula n :=
  .ex (.ex ((InternalOmega.successorAt α.succ.succ 1).and
    ((openRunAt hierarchyStepF 1 0 Fin.elim0).and (pairMemAt 0 α.succ.succ X.succ.succ))))

theorem realize_hierarchyStageAt {n} (α X : Fin n) (env : Fin n → A) :
    realize R (hierarchyStageAt α X) env ↔ HierarchyStage R M (env α) (env X) := by
  have read (a F : A) :
      realize R (openRunAt hierarchyStepF (1 : Fin (n+2)) 0 Fin.elim0)
          (extend F (extend a env)) ↔
        OpenRun R M (HistoryStep R hierarchyStepF Fin.elim0) a F := by
    have h := realize_openRunAt R M hierarchyStepF (1 : Fin (n+2)) 0 Fin.elim0
      (extend F (extend a env))
    have e : (extend F (extend a env)) ∘ (Fin.elim0 : Fin 0 → Fin (n+2)) =
        (Fin.elim0 : Fin 0 → A) := funext (fun j => j.elim0)
    rw [e] at h
    exact h
  change (∃ a F,
      realize R (InternalOmega.successorAt α.succ.succ 1) (extend F (extend a env)) ∧
      realize R (openRunAt hierarchyStepF 1 0 Fin.elim0) (extend F (extend a env)) ∧
      realize R (pairMemAt 0 α.succ.succ X.succ.succ) (extend F (extend a env))) ↔ _
  constructor
  · rintro ⟨a,F,ha,hF,hEdge⟩
    have e : a=InternalOmega.succ R M (env α) :=
      (InternalOmega.realize_successorAt R M α.succ.succ 1 (extend F (extend a env))).1 ha
    exact ⟨F,e ▸ (read a F).1 hF,
      (realize_pairMemAt_any R M 0 α.succ.succ X.succ.succ (extend F (extend a env))).1 hEdge⟩
  · rintro ⟨F,hF,hEdge⟩
    let a := InternalOmega.succ R M (env α)
    refine ⟨a,F,?_,(read a F).2 hF,?_⟩
    · exact (InternalOmega.realize_successorAt R M α.succ.succ 1
        (extend F (extend a env))).2 rfl
    · exact (realize_pairMemAt_any R M 0 α.succ.succ X.succ.succ (extend F (extend a env))).2 hEdge

#print axioms realize_hierarchyStageAt
end KaragilaYuan.SyntacticForcingModel.InternalZF
