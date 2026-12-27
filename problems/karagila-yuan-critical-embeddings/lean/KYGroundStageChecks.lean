
import KYGroundCheckNames
import KYCanonicalGraphs

/-! Definably generate the stage check code table. The only input is
the actual ground set of coordinate ordinal codes. -/
namespace KYGroundModel.GroundOrbit

open KYForcingNames KYForcingNames.Name GroundDischarge GroundCheck
open KaragilaYuan.InternalLos KYFinalRank KYEastonCohen
open scoped Classical
universe u
variable {A : Type u} {I D : A → Type u}
variable {ν : A → Cardinal.{u}} {stage : A → Ordinal.{u}} {cutoffs : Set Ordinal.{u}}
local notation "ℙ" => EastonCondition I D ν stage cutoffs

private def checkedStageEntry : Formula 3 :=
  .ex (.and (relabel ![0,2,3] checkCodeFormula) (pairAt 1 2 0))

set_option maxHeartbeats 500000 in
private theorem realize_checkedStageEntry {P : Type u} (C : CodedGround P) (M : GroundModelZF C)
    (q a t : GroundType C) :
    realize GroundMem checkedStageEntry (extend t (extend a (extend q Fin.elim0))) ↔
      t.val=ZFSet.pair a.val (checkCode q.val a.val) := by
  have shape :
      realize GroundMem checkedStageEntry (extend t (extend a (extend q Fin.elim0))) ↔
      ∃ s : GroundType C,
        realize GroundMem checkCodeFormula (extend s (extend a (extend q Fin.elim0))) ∧
        t.val=ZFSet.pair a.val s.val := by
    simp only [checkedStageEntry,realize,realize_relabel,ground_realize_pairAt C M]
    apply exists_congr
    intro s
    have he : extend s (extend t (extend a (extend q Fin.elim0))) ∘
        (![0,2,3] : Fin 3 → Fin 4) = extend s (extend a (extend q Fin.elim0)) := by
      funext i
      refine Fin.cases ?_ ?_ i
      · rfl
      · intro j0
        refine Fin.cases ?_ ?_ j0
        · rfl
        · intro j1
          refine Fin.cases ?_ ?_ j1
          · rfl
          · intro j2
            exact Fin.elim0 j2
    rw [he]; rfl
  rw [shape]
  constructor
  · rintro ⟨s,hs,ht⟩
    have he := (realize_checkCodeFormula C M q a s).mp hs
    rwa [he] at ht
  · intro ht
    let s : GroundType C := ⟨checkCode q.val a.val,checkCode_ground C M q a⟩
    exact ⟨s,(realize_checkCodeFormula C M q a s).mpr rfl,ht⟩

/-- The ground table of actual checked stage codes is derived, not
postulated as an external map. -/
theorem stageChecks_of_groundStageSet (C : CodedGround ℙ) (M : GroundModelZF C)
    (DC : RootCoding C) (top : ℙ) (hstage : coordinateSet stage∈C.ground) :
    ∃ T : GroundType C,
      (∀ a : A, ∃ v, ZFSet.pair (stageCode stage a) v∈T.val ∧
        C.decode v=some (Name.check top (stageCode stage a))) ∧
      (∀ i∈T.val, ∃ (a : A) (v : ZFSet.{u}), i=ZFSet.pair (stageCode stage a) v ∧
        C.decode v=some (Name.check top (stageCode stage a))) := by
  let q : GroundType C := ⟨C.condCode top,C.transitive (DC.conditionMem top) DC.conditionGround⟩
  let B : GroundType C := ⟨coordinateSet stage,hstage⟩
  obtain ⟨T,hT,ht⟩ := replace_ground_range C M B checkedStageEntry (extend q Fin.elim0) (by
    intro a _
    let t : GroundType C := ⟨_,rawPair_ground C M a.property (checkCode_ground C M q a)⟩
    exact ⟨t,(realize_checkedStageEntry C M q a t).mpr rfl,
      fun z hz => Subtype.ext ((realize_checkedStageEntry C M q a z).mp hz)⟩)
  refine ⟨⟨T,hT⟩,?_,?_⟩
  · intro a
    have ha : stageCode stage a∈B.val := ZFSet.mem_range_self a
    let b : GroundType C := ⟨stageCode stage a,C.transitive ha B.property⟩
    let t : GroundType C := ⟨_,rawPair_ground C M b.property (checkCode_ground C M q b)⟩
    exact ⟨checkCode q.val b.val,(ht t).mpr ⟨b,ha,(realize_checkedStageEntry C M q b t).mpr rfl⟩,
      checkCode_decodes C M DC top b⟩
  · intro i hi
    let t : GroundType C := ⟨i,C.transitive hi hT⟩
    obtain ⟨b,hb,hφ⟩ := (ht t).mp hi
    obtain ⟨a,ha⟩ := ZFSet.mem_range.mp hb
    have hdec := checkCode_decodes C M DC top b
    exact ⟨a,checkCode q.val b.val,by rw [ha]; exact (realize_checkedStageEntry C M q b t).mp hφ,
      ha.symm ▸ hdec⟩

#print axioms KYGroundModel.GroundOrbit.stageChecks_of_groundStageSet
end KYGroundModel.GroundOrbit

