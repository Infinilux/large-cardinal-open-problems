import KYRemark32DC
import KYPortableMeasureWF

/-! In the ordinary extension, internal Choice suffices to obtain an
actual dependent-choice graph by the model's own ordinal recursion.
The next entry is the least permitted value in a chosen well-order. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF
open InternalLos InternalSeed KYGroundModel GroundDischarge GroundHS ZFSyntax
open KYGroundModel.PortableMeasure (NamedChoice LeastNamed)
open KYGroundModel.UltrapowerSentence (boundedAll)
set_option Elab.async false
set_option maxHeartbeats 1300000
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

private def leastStep : Formula 6 :=
  ((Formula.mem 0 3).and (pairMemAt 5 2 0)).and
    (boundedAll 3 (Axioms.imp (pairMemAt 6 3 0)
      (Axioms.disj (.eq 0 1) (pairMemAt 5 1 0))))

private theorem realize_leastStep (X W D i H x : A) :
    HistoryStep R leastStep ![X,W,D] i H x ↔
      (R x X ∧ Edge R M D H x) ∧
        (∀ y, R y X → Edge R M D H y → y=x ∨ Edge R M W x y) := by
  simp only [HistoryStep,leastStep,realize,realize_model_boundedAll R,
    Axioms.realize_imp,Axioms.realize_disj,realize_pairMemAt_any R M,Edge]
  rfl

theorem dependent_choice_of_named_choice (AC : NamedChoice R M) {μ : A}
    (hμ : CodedOrdinal R μ) : DependentChoice R M μ := by
  intro X D _ hD
  obtain ⟨W,hW⟩ := AC X
  let Step := HistoryStep R leastStep ![X,W,D]
  let φ (H : A) : Def R (fun x => Edge R M D H x) :=
    ⟨2,pairMemAt 1 2 0,![D,H],by
      intro x
      simp only [realize_pairMemAt_any R M,Edge]
      rfl⟩
  let Y (H : A) := sep R M X (φ H)
  have memY (H x : A) : R x (Y H) ↔ R x X ∧ Edge R M D H x :=
    mem_sep R M X (φ H) x
  have least (i H x : A) : Step i H x ↔ LeastNamed R M (Y H) W x := by
    change HistoryStep R leastStep ![X,W,D] i H x ↔ LeastNamed R M (Y H) W x
    rw [realize_leastStep R M X W D i H x,LeastNamed]
    refine and_congr (memY H x).symm ?_
    refine forall_congr' (fun y => ?_)
    rw [memY]
    exact ⟨fun h t => h t.1 t.2,fun h a b => h ⟨a,b⟩⟩
  have next (i H : A) (hi : R i μ) (hH : HistoryRun R M Step X i H) :
      ∃ x, R x X ∧ Step i H x := by
    obtain ⟨y,hy,hDy⟩ := hD i hi H hH.fn
    obtain ⟨x,hx,_⟩ := hW (Y H) (fun z hz => ((memY H z).1 hz).1)
      ⟨y,(memY H y).2 ⟨hy,hDy⟩⟩
    exact ⟨x,((memY H x).1 hx.1).1,(least i H x).2 hx⟩
  have one (i H x y : A) (hx : Step i H x) (hy : Step i H y) : x=y := by
    have hx' := (least i H x).1 hx
    obtain ⟨z,_,hz⟩ := hW (Y H) (fun w hw => ((memY H w).1 hw).1) ⟨x,hx'.1⟩
    exact (hz x hx').trans (hz y ((least i H y).1 hy)).symm
  obtain ⟨F,hF⟩ := internal_formula_history_recursion R M leastStep ![X,W,D] μ X hμ next one
  exact ⟨F,⟨hF.fn,fun i x hi hx he => by
    obtain ⟨H,hH,hs⟩ := hF.steps i x hi hx he
    exact ⟨H,hH,((realize_leastStep R M X W D i H x).1 hs).1.2⟩⟩⟩

theorem dependent_choice_below_of_named_choice (AC : NamedChoice R M) {limit : A}
    (hL : CodedOrdinal R limit) : DependentChoiceBelow R M limit :=
  fun _ hi => dependent_choice_of_named_choice R M AC (hL.member R M hi)

#print axioms dependent_choice_of_named_choice
#print axioms dependent_choice_below_of_named_choice
end KaragilaYuan.SyntacticForcingModel.InternalZF
