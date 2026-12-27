
import KYLiteralGroundBlocks
import KYGroundPairedImages

/-! The actual §4 Cohen global family from literal condition codes.
Block formation, natural-number families, and the stage-indexed
family are all ordinary ground Replacement constructions. -/
namespace KYGroundModel.GroundOrbit
open KYForcingNames GroundDischarge GroundHS KaragilaYuan.InternalLos
open KYFinalRank (natSet stageCode coordinateSet ωSet mem_ωSet indexName indexEntries globalFamily natCode_eq_natSet)
open KYEastonCohen KYCohenNames
open UniformSupportChoice.ActualNameBridge
open KaragilaYuan.GroundUltrapower.Actual.GroundConditions
open Cardinal
open scoped Classical
universe u

def literalFamilyEnv {P : Type u} (C : CodedGround P)
    (a q one cols B forcing : GroundType C) : Fin 6 → GroundType C :=
  ![a,q,one,cols,B,forcing]

def literalFamilyChild : Formula 8 :=
  relabel ![0,5,2,1,3,4,5,6,7] literalBlockOut

set_option maxHeartbeats 850000 in
theorem realize_literalFamilyChild {P : Type u} (C : CodedGround P)
    (a k q one cols B forcing r : GroundType C) :
    realize GroundMem literalFamilyChild
      (extend r (extend k (literalFamilyEnv C a q one cols B forcing))) ↔
    realize GroundMem literalBlockOut
      (extend r (extend cols (literalBlockEnv C a k q one cols B forcing))) := by
  rw [literalFamilyChild,realize_relabel]
  have hρ : extend r (extend k (literalFamilyEnv C a q one cols B forcing)) ∘
      (![0,5,2,1,3,4,5,6,7] : Fin 9 → Fin 8) =
      extend r (extend cols (literalBlockEnv C a k q one cols B forcing)) := by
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
                refine Fin.cases ?_ ?_ j5
                · rfl
                · intro j6
                  refine Fin.cases ?_ ?_ j6
                  · rfl
                  · intro j7
                    refine Fin.cases ?_ ?_ j7
                    · rfl
                    · intro j8
                      exact Fin.elim0 j8
  rw [hρ]

def literalFamilyOut : Formula 8 :=
  imageOutput (pairedEntryOutput 1 literalFamilyChild)

theorem literalFamilyOut_exists {P : Type u} (C : CodedGround P) (M : GroundModelZF C)
    (ω a q one cols B forcing : GroundType C) :
    ∃ r : GroundType C, realize GroundMem literalFamilyOut
      (extend r (extend ω (literalFamilyEnv C a q one cols B forcing))) := by
  apply pairedImage_exists C M 1
  intro k _ r r' hr hr'
  exact literalBlockOut_unique C a k q one cols B forcing r r'
    ((realize_literalFamilyChild C a k q one cols B forcing r).mp hr)
    ((realize_literalFamilyChild C a k q one cols B forcing r').mp hr')

theorem literalFamilyOut_unique {P : Type u} (C : CodedGround P)
    (ω a q one cols B forcing r r' : GroundType C)
    (hr : realize GroundMem literalFamilyOut (extend r (extend ω (literalFamilyEnv C a q one cols B forcing))))
    (hr' : realize GroundMem literalFamilyOut (extend r' (extend ω (literalFamilyEnv C a q one cols B forcing)))) :
    r=r' := imageOutput_unique C _ _ _ _ _ hr hr'

variable {κ : Cardinal.{u}}

theorem literal_familyName_eq_indexName (top : GroundCondition κ) (a : Active κ) :
    familyName top a (ordinalColumn a) =
      indexName top (fun n : ULift.{u} ℕ => natSet n.down)
        (fun n : ULift.{u} ℕ => blockName top a n.down (ordinalColumn a)) := by
  apply Name.eq_iff_entries.mpr
  ext ⟨p,x⟩
  rw [entries_family_iff,indexName,Name.entries_ofEntries,indexEntries]
  constructor
  · rintro ⟨rfl,n,rfl⟩
    exact ⟨⟨n⟩,Prod.ext rfl (by simp only [blockPairName,natCode_eq_natSet])⟩
  · rintro ⟨n,h⟩
    exact ⟨(congrArg Prod.fst h).symm,n.down,by
      simpa only [blockPairName,natCode_eq_natSet] using (congrArg Prod.snd h).symm⟩

theorem literalFamilyOut_decodes
    (C : CodedGround (GroundCondition κ)) (M : GroundModelZF C) (DC : RootCoding C)
    {top : GroundCondition κ} (D : LiteralRowData C top)
    (ω a r : GroundType C) (a₀ : Active κ) (hω : ω.val=ωSet) (ha : a.val=stageCode literalStage a₀)
    (hr : realize GroundMem literalFamilyOut
      (extend r (extend ω (literalFamilyEnv C a D.q D.one D.cols D.bound D.forcing)))) :
    C.decode r.val=some (familyName top a₀ (ordinalColumn a₀)) := by
  rw [literal_familyName_eq_indexName]
  apply pairedImage_decodes C M DC top 1 literalFamilyChild
    (literalFamilyEnv C a D.q D.one D.cols D.bound D.forcing) D.q_eq ω r hr
  · intro z
    rw [hω,mem_ωSet]
    exact ⟨fun ⟨n,h⟩ => ⟨⟨n⟩,h⟩,fun ⟨n,h⟩ => ⟨n.down,h⟩⟩
  · intro k _
    obtain ⟨r,hr⟩ := literalBlockOut_exists C M a k D.q D.one D.cols D.bound D.forcing
    exact ⟨r,(realize_literalFamilyChild C a k D.q D.one D.cols D.bound D.forcing r).mpr hr⟩
  · intro n k r hk hr
    exact literalBlockOut_decodes C M DC D a k r a₀ n.down ha hk
      ((realize_literalFamilyChild C a k D.q D.one D.cols D.bound D.forcing r).mp hr)

def literalGlobalEnv {P : Type u} (C : CodedGround P)
    (ω q one cols B forcing : GroundType C) : Fin 6 → GroundType C :=
  ![ω,q,one,cols,B,forcing]

def literalGlobalChild : Formula 8 :=
  relabel ![0,2,1,3,4,5,6,7] literalFamilyOut

set_option maxHeartbeats 850000 in
theorem realize_literalGlobalChild {P : Type u} (C : CodedGround P)
    (ω a q one cols B forcing r : GroundType C) :
    realize GroundMem literalGlobalChild
      (extend r (extend a (literalGlobalEnv C ω q one cols B forcing))) ↔
    realize GroundMem literalFamilyOut
      (extend r (extend ω (literalFamilyEnv C a q one cols B forcing))) := by
  rw [literalGlobalChild,realize_relabel]
  have hρ : extend r (extend a (literalGlobalEnv C ω q one cols B forcing)) ∘
      (![0,2,1,3,4,5,6,7] : Fin 8 → Fin 8) =
      extend r (extend ω (literalFamilyEnv C a q one cols B forcing)) := by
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
                refine Fin.cases ?_ ?_ j5
                · rfl
                · intro j6
                  refine Fin.cases ?_ ?_ j6
                  · rfl
                  · intro j7
                    exact Fin.elim0 j7
  rw [hρ]

/-- The actual literal global family is ground-admitted. All stages,
blocks, rows and columns use their canonical codes, not any supplied
family of names. -/
theorem literalGlobalFamily_admitted
    (C : CodedGround (GroundCondition κ)) (M : GroundModelZF C) (DC : RootCoding C)
    (top : GroundCondition κ) (hEnc : C.condCode=conditionCode (κ := κ))
    (hP : forcingCode κ∈C.ground) (hκ : κ.ord.toZFSet∈C.ground) (hω : ωSet∈C.ground)
    (hstage : coordinateSet (literalStage (κ := κ))∈C.ground) :
    C.arena.admits (globalFamily top ordinalColumn) := by
  obtain ⟨D⟩ := literalRowData_of_ground C M top hEnc hP hκ hω
  let G : GroundType C := ⟨coordinateSet literalStage,hstage⟩
  let Ω : GroundType C := ⟨ωSet,hω⟩
  let env := literalGlobalEnv C Ω D.q D.one D.cols D.bound D.forcing
  obtain ⟨r,hr⟩ := pairedImage_exists C M 1 literalGlobalChild env G (by
    intro a _ r r' h h'
    exact literalFamilyOut_unique C Ω a D.q D.one D.cols D.bound D.forcing r r'
      ((realize_literalGlobalChild C Ω a D.q D.one D.cols D.bound D.forcing r).mp h)
      ((realize_literalGlobalChild C Ω a D.q D.one D.cols D.bound D.forcing r').mp h'))
  refine ⟨r.val,r.property,?_⟩
  change C.decode r.val=some (indexName top (stageCode literalStage)
    (fun a => familyName top a (ordinalColumn a)))
  apply pairedImage_decodes C M DC top 1 literalGlobalChild env D.q_eq G r hr
  · intro z
    exact ZFSet.mem_range.trans ⟨fun ⟨a,ha⟩ => ⟨a,ha.symm⟩,fun ⟨a,ha⟩ => ⟨a,ha.symm⟩⟩
  · intro a _
    obtain ⟨r,hr⟩ := literalFamilyOut_exists C M Ω a D.q D.one D.cols D.bound D.forcing
    exact ⟨r,(realize_literalGlobalChild C Ω a D.q D.one D.cols D.bound D.forcing r).mpr hr⟩
  · intro a₀ a r ha hr
    exact literalFamilyOut_decodes C M DC D Ω a r a₀ rfl ha
      ((realize_literalGlobalChild C Ω a D.q D.one D.cols D.bound D.forcing r).mp hr)

noncomputable def literalZeroSelector (a : Active κ) : LocalIx a :=
  Ordinal.ToType.mk ⟨0, by
    have hν : ℵ₀ ≤ Order.succ (stageCard a) :=
      (stageCard_mem a).2.1.aleph0_lt.le.trans (Order.le_succ _)
    have hw : (Ordinal.omega0 : Ordinal.{u}) ≤ (Order.succ (stageCard a)).ord := by
      rw [←Cardinal.ord_aleph0]
      exact Cardinal.ord_le_ord.mpr hν
    exact Ordinal.omega0_pos.trans_le hw⟩

/-- Both formerly assumed name/bit inputs of the actual negative
example are now derived from literal ground ordinal and condition
sets only. -/
theorem literalGlobalFamily_and_zeroSelectedBits
    (C : CodedGround (GroundCondition κ)) (M : GroundModelZF C) (DC : RootCoding C)
    (top : GroundCondition κ) (hEnc : C.condCode=conditionCode (κ := κ))
    (hP : forcingCode κ∈C.ground) (hκ : κ.ord.toZFSet∈C.ground) (hω : ωSet∈C.ground)
    (hstage : coordinateSet (literalStage (κ := κ))∈C.ground) :
    C.arena.admits (globalFamily top ordinalColumn) ∧
    Nonempty (SelectedOneBits C ordinalColumn (literalZeroSelector (κ := κ))) := by
  have hz : (0 : Ordinal.{u}).toZFSet∈C.ground := Ordinal.toZFSet_zero.symm ▸ empty_ground C M
  exact ⟨literalGlobalFamily_admitted C M DC top hEnc hP hκ hω hstage,
    selectedOneBits_of_literalConditionCodes C M hEnc hP hκ hω hstage literalZeroSelector ⟨_,hz⟩
      (fun a => by simp [ordinalColumn,literalZeroSelector])⟩

#print axioms KYGroundModel.GroundOrbit.literalGlobalFamily_admitted
#print axioms KYGroundModel.GroundOrbit.literalGlobalFamily_and_zeroSelectedBits

private def stageProjectFormula : Formula 2 :=
  .ex (.ex (.and (.mem 1 3) (pairMemAt 1 2 0)))

private def StageAppears (R x : ZFSet.{u}) : Prop :=
  ∃ p s, p∈R ∧ ZFSet.pair x s∈p

private theorem realize_stageProject {P : Type u} (C : CodedGround P) (M : GroundModelZF C)
    (R x : GroundType C) :
    realize GroundMem stageProjectFormula (extend x (extend R Fin.elim0)) ↔
      StageAppears R.val x.val := by
  simp only [stageProjectFormula,realize,realize_pairMemAt C M]
  change (∃ p s : GroundType C, p.val∈R.val ∧ ZFSet.pair x.val s.val∈p.val) ↔ _
  constructor
  · rintro ⟨p,s,hp,hs⟩
    exact ⟨p.val,s.val,hp,hs⟩
  · rintro ⟨p,s,hp,hs⟩
    let p' : GroundType C := ⟨p,C.transitive hp R.property⟩
    exact ⟨p',⟨s,(pair_components_ground C p'.property hs).2⟩,hp,hs⟩

/-- The actual stage set is recovered from the first coordinates of
tuples occurring in the literal forcing set. Every active stage
occurs because its one-bit condition exists. -/
theorem literalStageSet_ground_of_forcingCode
    (C : CodedGround (GroundCondition κ)) (M : GroundModelZF C)
    (top : GroundCondition κ) (hκ : κ.ord.toZFSet∈C.ground) (hP : forcingCode κ∈C.ground) :
    coordinateSet (literalStage (κ := κ))∈C.ground := by
  let reason (a : ZFSet.{u}) := StageAppears (forcingCode κ) a
  have hDef : DefinableOn C κ.ord.toZFSet reason :=
    ⟨1,stageProjectFormula,extend ⟨_,hP⟩ Fin.elim0,fun a _ => (realize_stageProject C M ⟨_,hP⟩ a).symm⟩
  have hSet : κ.ord.toZFSet.sep reason∈C.ground := sep_ground_of_definable C M hκ hDef
  have exactStages : κ.ord.toZFSet.sep reason=coordinateSet (literalStage (κ := κ)) := by
    ext z
    rw [ZFSet.mem_sep,coordinateSet,ZFSet.mem_range]
    constructor
    · rintro ⟨_,p,s,hp,hs⟩
      obtain ⟨q,rfl⟩ := ZFSet.mem_range.mp hp
      obtain ⟨a,n,i,d,b,_,he⟩ := mem_conditionCode.mp hs
      exact ⟨a,(ZFSet.pair_injective he).1⟩
    · rintro ⟨a,rfl⟩
      have hm : stageCode literalStage a∈κ.ord.toZFSet :=
        Ordinal.toZFSet_mem_toZFSet_iff.mpr (Cardinal.ord_lt_ord.mpr (stageCard_mem a).1)
      let j := literalZeroSelector a
      obtain ⟨p,hp⟩ := literal_write_some_true top a 0 j j
      exact ⟨hm,conditionCode p,_,ZFSet.mem_range_self p,(literalTuple_mem_iff p a 0 j j true).mpr hp⟩
  exact exactStages ▸ hSet

theorem literalGlobalFamily_and_zeroSelectedBits_of_groundPoset
    (C : CodedGround (GroundCondition κ)) (M : GroundModelZF C) (DC : RootCoding C)
    (top : GroundCondition κ) (hEnc : C.condCode=conditionCode (κ := κ))
    (hP : forcingCode κ∈C.ground) (hκ : κ.ord.toZFSet∈C.ground) (hω : ωSet∈C.ground) :
    C.arena.admits (globalFamily top ordinalColumn) ∧
    Nonempty (SelectedOneBits C ordinalColumn (literalZeroSelector (κ := κ))) :=
  literalGlobalFamily_and_zeroSelectedBits C M DC top hEnc hP hκ hω
    (literalStageSet_ground_of_forcingCode C M top hκ hP)

#print axioms KYGroundModel.GroundOrbit.literalGlobalFamily_and_zeroSelectedBits_of_groundPoset


end KYGroundModel.GroundOrbit

