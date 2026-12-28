import KYSyntacticOpenHistory
import KYInternalHierarchy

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

def HierarchyStep (i F Q : A) : Prop :=
  ∀ x, R x Q ↔ ∃ j v, R j i ∧ Edge R M F j v ∧ sub R x v

def hierarchyStepAt {n} (q i F : Fin n) : Formula n :=
  Axioms.all (Axioms.equiv (.mem 0 q.succ)
    (boundedEx i.succ (.ex ((pairMemAt F.succ.succ.succ 1 0).and (subAt 2 0)))))

theorem realize_hierarchyStepAt {n} (q i F : Fin n) (env : Fin n → A) :
    realize R (hierarchyStepAt q i F) env ↔ HierarchyStep R M (env i) (env F) (env q) := by
  simp only [hierarchyStepAt,HierarchyStep,Edge,Axioms.realize_all,Axioms.realize_equiv,
    realize_model_boundedEx R,realize,realize_pairMemAt_any R M,realize_subAt R]
  exact forall_congr' fun _ => iff_congr Iff.rfl ⟨
    fun ⟨j,hj,v,he,hs⟩ => ⟨j,v,hj,he,hs⟩,
    fun ⟨j,v,hj,he,hs⟩ => ⟨j,hj,v,he,hs⟩⟩

theorem hierarchyStep_exists (i F : A) : ∃ Q, HierarchyStep R M i F Q := by
  let φ : Formula 3 := boundedEx 1 (pairMemAt 3 0 1)
  have hφ : Def R (fun v => ∃ j, R j i ∧ Edge R M F j v) :=
    ⟨2,φ,![i,F],by
      intro v
      simp only [φ,realize_model_boundedEx R,realize_pairMemAt_any R M,Edge]
      rfl⟩
  obtain ⟨T,hT⟩ := sepExists R M (sUnion R M (sUnion R M F)) hφ
  have hRange (v : A) : R v T ↔ ∃ j, R j i ∧ Edge R M F j v :=
    (hT v).trans ⟨And.right,fun h => ⟨by
      obtain ⟨j,_,he⟩ := h
      exact coded_graph_value_in_double_union R M he,h⟩⟩
  let ψ : Formula 2 := InternalHierarchy.powersetAt 0 1
  have hψ (v p : A) : realize R ψ (extend p (extend v Fin.elim0)) ↔
      ∀ x, R x p ↔ sub R x v := by
    simp only [ψ,InternalHierarchy.powersetAt,InternalHierarchy.subsetAt,sub,
      Axioms.realize_all,Axioms.realize_equiv,Axioms.realize_imp,realize]
    rfl
  obtain ⟨C,hC⟩ := replace_range R M T ψ Fin.elim0 (by
    intro v _
    refine ⟨power R M v,(hψ v _).2 (mem_power R M v),fun t h => ?_⟩
    exact ext R M _ _ (fun x => ((hψ v t).1 h x).trans (mem_power R M v x).symm))
  refine ⟨sUnion R M C,fun x => (mem_sUnion R M _ _).trans ?_⟩
  constructor
  · rintro ⟨p,hp,hx⟩
    obtain ⟨v,hv,he⟩ := (hC p).1 hp
    obtain ⟨j,hj,hjv⟩ := (hRange v).1 hv
    exact ⟨j,v,hj,hjv,((hψ v p).1 he x).1 hx⟩
  · rintro ⟨j,v,hj,he,hx⟩
    exact ⟨power R M v,(hC _).2 ⟨v,(hRange v).2 ⟨j,hj,he⟩,
      (hψ v _).2 (mem_power R M v)⟩,(mem_power R M v x).2 hx⟩

theorem hierarchyStep_unique {i F q r : A}
    (hq : HierarchyStep R M i F q) (hr : HierarchyStep R M i F r) : q=r :=
  ext R M q r (fun x => (hq x).trans (hr x).symm)

def hierarchyStepF : Formula 3 := hierarchyStepAt 0 1 2

theorem historyStep_hierarchy (i F q : A) :
    HistoryStep R hierarchyStepF Fin.elim0 i F q ↔ HierarchyStep R M i F q :=
  realize_hierarchyStepAt R M 0 1 2 _

theorem internal_hierarchy_history {a : A} (ha : CodedOrdinal R a) :
    ∃ F, OpenRun R M (HistoryStep R hierarchyStepF Fin.elim0) a F := by
  apply internal_open_formula_recursion R M hierarchyStepF Fin.elim0 a ha
  · intro i H
    obtain ⟨q,hq⟩ := hierarchyStep_exists R M i H
    exact ⟨q,(historyStep_hierarchy R M i H q).2 hq⟩
  · intro i H q r hq hr
    exact hierarchyStep_unique R M ((historyStep_hierarchy R M i H q).1 hq)
      ((historyStep_hierarchy R M i H r).1 hr)

#print axioms hierarchyStep_exists
#print axioms internal_hierarchy_history
end KaragilaYuan.SyntacticForcingModel.InternalZF
