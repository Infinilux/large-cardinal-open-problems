
import KYGroundSelectorRows

/-! Uniform canonical selector codes are constructed from the stage
check-code data and the actual condition-bit incidence table by ground
Separation and two ground Replacement instances. The incidence table
stores condition bits, not canonical selector name codes. -/
namespace KYGroundModel.GroundOrbit

open KYForcingNames KYForcingNames.Name GroundDischarge GroundHS
open KaragilaYuan.InternalLos KYFinalRank KYEastonCohen KYCohenNames
open UniformSupportChoice.ActualNameBridge
open scoped Classical
set_option maxHeartbeats 780000
universe u
variable {A : Type u} {I D : A → Type u}
variable {ν : A → Cardinal.{u}} {stage : A → Ordinal.{u}} {cutoffs : Set Ordinal.{u}}
local notation "ℙ" => EastonCondition I D ν stage cutoffs

section
variable {P : Type u}
/-- Layout: output entry, stage-check pair, block number, label top,
candidate row bound, raw incidence bits. -/
private def selectorEntry : Formula 6 :=
  .ex (.ex (.ex (.and (pairAt 4 2 1)
    (.and (relabel ![0,5,2,8,7] rowCutFormula) (entryAt 3 6 1 0)))))

private def env3 (C : CodedGround P) (a b c : GroundType C) : Fin 3 → GroundType C := ![a,b,c]
private def env4 (C : CodedGround P) (a b c d : GroundType C) : Fin 4 → GroundType C := ![a,b,c,d]

private theorem realize_selectorEntry (C : CodedGround P) (M : GroundModelZF C)
    (top B T n i e : GroundType C) :
    realize GroundMem selectorEntry (extend e (extend i (extend n (env3 C top B T)))) ↔
      ∃ a c : GroundType C, i.val=ZFSet.pair a.val c.val ∧
        e.val=sequenceEntry top.val c.val (codedRow C B T a n) := by
  have shape :
      realize GroundMem selectorEntry (extend e (extend i (extend n (env3 C top B T)))) ↔
      ∃ a c b : GroundType C, i.val=ZFSet.pair a.val c.val ∧
        realize GroundMem rowCutFormula (extend b (extend n (rowParams C a T B))) ∧
        e.val=sequenceEntry top.val c.val b.val := by
    simp only [selectorEntry,realize,ground_realize_pairAt C M,realize_relabel,realize_entryAt C M]
    apply exists_congr; intro a
    apply exists_congr; intro c
    apply exists_congr; intro b
    have he : (extend b (extend c (extend a (extend e (extend i (extend n (env3 C top B T))))))) ∘
        (![0,5,2,8,7] : Fin 5 → Fin 9) = extend b (extend n (rowParams C a T B)) := by
      funext j
      refine Fin.cases ?_ ?_ j
      · rfl
      · intro j0
        refine Fin.cases ?_ ?_ j0
        · rfl
        · intro j1
          refine Fin.cases ?_ ?_ j1
          · rfl
          · intro j2
            refine Fin.cases ?_ ?_ j2
            · rfl
            · intro j3
              refine Fin.cases ?_ ?_ j3
              · rfl
              · intro j4
                exact Fin.elim0 j4
    rw [he]; rfl
  rw [shape]
  constructor
  · rintro ⟨a,c,b,hpair,hr,he⟩
    have hr' := (row_cut_exact C M a T B n b).mp hr
    exact ⟨a,c,hpair,hr' ▸ he⟩
  · rintro ⟨a,c,hpair,he⟩
    let b : GroundType C := ⟨codedRow C B T a n,codedRow_ground C M a T B n⟩
    exact ⟨a,c,b,hpair,(row_cut_exact C M a T B n b).mpr rfl,he⟩

/-- Layout: complete output name code, block number, top condition
code, candidate row bound, condition bits, and stage-check pairs. -/
private def selectorOutput : Formula 6 :=
  Axioms.all (Axioms.equiv (.mem 0 1)
    (.ex (.and (.mem 0 7) (relabel ![1,0,3,4,5,6] selectorEntry))))

private theorem realize_selectorOutput (C : CodedGround P) (M : GroundModelZF C)
    (top B T S n root : GroundType C) :
    realize GroundMem selectorOutput (extend root (extend n (env4 C top B T S))) ↔
      ∀ e : GroundType C, e.val∈root.val ↔ ∃ i : GroundType C, i.val∈S.val ∧
        ∃ a c : GroundType C, i.val=ZFSet.pair a.val c.val ∧
          e.val=sequenceEntry top.val c.val (codedRow C B T a n) := by
  simp only [selectorOutput,Axioms.realize_all,Axioms.realize_equiv,realize,realize_relabel]
  apply forall_congr'
  intro e
  apply Iff.rfl.iff
  apply exists_congr
  intro i
  have he : (extend i (extend e (extend root (extend n (env4 C top B T S))))) ∘
      (![1,0,3,4,5,6] : Fin 6 → Fin 8) = extend e (extend i (extend n (env3 C top B T))) := by
    funext j
    refine Fin.cases ?_ ?_ j
    · rfl
    · intro j0
      refine Fin.cases ?_ ?_ j0
      · rfl
      · intro j1
        refine Fin.cases ?_ ?_ j1
        · rfl
        · intro j2
          refine Fin.cases ?_ ?_ j2
          · rfl
          · intro j3
            refine Fin.cases ?_ ?_ j3
            · rfl
            · intro j4
              refine Fin.cases ?_ ?_ j4
              · rfl
              · intro j5
                exact Fin.elim0 j5
  rw [he]
  exact Iff.rfl.and (realize_selectorEntry C M top B T n i e)

private theorem subset_ground_ext (C : CodedGround P) (a b : GroundType C)
    (he : ∀ e : GroundType C, e.val∈a.val ↔ e.val∈b.val) : a=b := by
  apply Subtype.ext
  ext e
  exact ⟨fun h => (he ⟨e,C.transitive h a.property⟩).mp h,
    fun h => (he ⟨e,C.transitive h b.property⟩).mpr h⟩

private theorem selectorOut_unique (C : CodedGround P) (M : GroundModelZF C)
    (top B T S n x y : GroundType C)
    (hx : realize GroundMem selectorOutput (extend x (extend n (env4 C top B T S))))
    (hy : realize GroundMem selectorOutput (extend y (extend n (env4 C top B T S)))) :
    x=y :=
  subset_ground_ext C x y (fun e =>
    ((realize_selectorOutput C M top B T S n x).mp hx e).trans
      (((realize_selectorOutput C M top B T S n y).mp hy e).symm))

end

/-- The inner Replacement, on the actual stage-check code set. -/
private theorem selectorOut_exists (C : CodedGround ℙ) (M : GroundModelZF C)
    {top : ℙ} {codes : ∀ a, D a → ZFSet.{u}} {sel : ∀ a, I a}
    (data : SelectorData C top codes sel) (q n : GroundType C) :
    ∃ root : GroundType C, realize GroundMem selectorOutput
      (extend root (extend n (env4 C q data.rowBound data.bits data.stageChecks))) := by
  let ρ := extend n (env3 C q data.rowBound data.bits)
  obtain ⟨Q,hQ,hmem⟩ := replace_ground_range C M data.stageChecks selectorEntry ρ (by
    intro i hi
    obtain ⟨j,v,he,_⟩ := data.stageExact i.val hi
    have hpair := pair_components_ground C data.stageChecks.property (he ▸ hi)
    let a : GroundType C := ⟨stageCode stage j,hpair.1⟩
    let c : GroundType C := ⟨v,hpair.2⟩
    let b : GroundType C := ⟨codedRow C data.rowBound data.bits a n,
      codedRow_ground C M a data.bits data.rowBound n⟩
    let e : GroundType C := ⟨sequenceEntry q.val c.val b.val,
      rawPair_ground C M q.property (kpairRoot_ground C M q.property c.property b.property)⟩
    refine ⟨e,(realize_selectorEntry C M q data.rowBound data.bits n i e).mpr ⟨a,c,he,rfl⟩,?_⟩
    intro z hz
    obtain ⟨a',c',hi',he'⟩ := (realize_selectorEntry C M q data.rowBound data.bits n i z).mp hz
    obtain ⟨ha,hc⟩ := ZFSet.pair_injective (hi'.symm.trans he)
    have ea : a'=a := Subtype.ext ha
    have ec : c'=c := Subtype.ext hc
    exact Subtype.ext (by simpa only [ea,ec] using he'))
  let t : GroundType C := ⟨Q,hQ⟩
  refine ⟨t,(realize_selectorOutput C M q data.rowBound data.bits data.stageChecks n t).mpr ?_⟩
  intro e
  exact (hmem e).trans (exists_congr fun i => Iff.rfl.and
    (realize_selectorEntry C M q data.rowBound data.bits n i e))

private theorem selectorOut_decode (C : CodedGround ℙ) (M : GroundModelZF C) (DC : RootCoding C)
    {top : ℙ} {codes : ∀ a, D a → ZFSet.{u}} {sel : ∀ a, I a}
    (data : SelectorData C top codes sel) (q n t : GroundType C) (k : ℕ)
    (hq : q.val=C.condCode top) (hn : n.val=natSet k)
    (ht : realize GroundMem selectorOutput
      (extend t (extend n (env4 C q data.rowBound data.bits data.stageChecks)))) :
    C.decode t.val=some (canonicalPick top codes sel k) := by
  have hm := (realize_selectorOutput C M q data.rowBound data.bits data.stageChecks n t).mp ht
  have codeEntry (i a c : GroundType C) (hi : i.val∈data.stageChecks.val)
      (hac : i.val=ZFSet.pair a.val c.val) :
      ∃ j, C.decode (kpairRootCode (C.condCode top) c.val
        (codedRow C data.rowBound data.bits a n))=
        some (kpairName top (Name.check top (stageCode stage j))
          (rowName top j k (sel j) (codes j))) := by
    obtain ⟨j,s,hs,hdec⟩ := data.stageExact i.val hi
    obtain ⟨ha,hc⟩ := ZFSet.pair_injective (hac.symm.trans hs)
    exact ⟨j,decode_kpairRoot C M DC top c.property
      (codedRow_ground C M a data.bits data.rowBound n) (hc.symm ▸ hdec)
      (codedRow_decode C M DC data a n ha hn)⟩
  apply decode_literal_root C DC t.property
  · intro z hz
    obtain ⟨i,hi,a,c,hac,hz'⟩ := (hm ⟨z,C.transitive hz t.property⟩).mp hz
    obtain ⟨j,hdec⟩ := codeEntry i a c hi hac
    change z=sequenceEntry q.val c.val (codedRow C data.rowBound data.bits a n) at hz'
    exact ⟨top,_,_,by rw [hz',hq]; rfl,hdec⟩
  · intro p x
    change (p,x) ∈ (indexName top (stageCode stage)
      (fun j => rowName top j k (sel j) (codes j))).entries ↔ _
    rw [indexName,Name.entries_ofEntries,indexEntries]
    constructor
    · rintro ⟨j,hz⟩
      have hp : top=p := congrArg Prod.fst hz
      have hx : kpairName top (Name.check top (stageCode stage j))
          (rowName top j k (sel j) (codes j))=x := congrArg Prod.snd hz
      obtain ⟨v,hstage,hdec⟩ := data.stageSome j
      obtain ⟨ha,hv⟩ := pair_components_ground C data.stageChecks.property hstage
      let a : GroundType C := ⟨stageCode stage j,ha⟩
      let c : GroundType C := ⟨v,hv⟩
      let i : GroundType C := ⟨_,rawPair_ground C M a.property c.property⟩
      let b : GroundType C := ⟨codedRow C data.rowBound data.bits a n,
        codedRow_ground C M a data.bits data.rowBound n⟩
      let e : GroundType C := ⟨sequenceEntry q.val c.val b.val,
        rawPair_ground C M q.property (kpairRoot_ground C M q.property c.property b.property)⟩
      refine ⟨kpairRootCode (C.condCode top) c.val b.val, ?_, hx ▸
        decode_kpairRoot C M DC top c.property b.property hdec (codedRow_decode C M DC data a n rfl hn)⟩
      have he : e.val∈t.val := (hm e).mpr ⟨i,hstage,a,c,rfl,rfl⟩
      change sequenceEntry q.val c.val b.val∈t.val at he
      rw [hq, sequenceEntry] at he
      exact hp ▸ he
    · rintro ⟨b,hb,hdec⟩
      obtain ⟨i,hi,a,c,hac,he⟩ := (hm ⟨_,C.transitive hb t.property⟩).mp hb
      change ZFSet.pair (C.condCode p) b=sequenceEntry q.val c.val
        (codedRow C data.rowBound data.bits a n) at he
      rw [hq,sequenceEntry] at he
      obtain ⟨hp,hb'⟩ := ZFSet.pair_injective he
      obtain ⟨j,hdec'⟩ := codeEntry i a c hi hac
      have hp' := DC.conditionInjective hp
      have hx := Option.some.inj (hdec'.symm.trans (hb' ▸ hdec))
      exact ⟨j,Prod.ext hp'.symm hx⟩

/-- Uniform complete syntax code generation for the actual canonical
selectors, from raw stage check codes and incidence bits only. -/
theorem canonicalSelectorCodeTable (C : CodedGround ℙ) (M : GroundModelZF C) (DC : RootCoding C)
    {top : ℙ} {codes : ∀ a, D a → ZFSet.{u}} {sel : ∀ a, I a}
    (data : SelectorData C top codes sel) (hω : ωSet∈C.ground) :
    Nonempty (FamilyCodeTable C (canonicalPick top codes sel)) := by
  let q : GroundType C := ⟨C.condCode top,C.transitive (DC.conditionMem top) DC.conditionGround⟩
  apply familyCodeTable_of_uniformCode C M hω _ selectorOutput (env4 C q data.rowBound data.bits data.stageChecks)
  · intro _ n _
    obtain ⟨t,ht⟩ := selectorOut_exists C M data q n
    exact ⟨t,ht,fun z hz => selectorOut_unique C M q data.rowBound data.bits data.stageChecks n z t hz ht⟩
  · intro k n t hn ht
    exact selectorOut_decode C M DC data q n t k rfl hn ht

#print axioms KYGroundModel.GroundOrbit.canonicalSelectorCodeTable
end KYGroundModel.GroundOrbit

