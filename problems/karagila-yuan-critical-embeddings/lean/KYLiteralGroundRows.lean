
import KYLiteralSelectedBits
import KYGroundPartialImages

/-! Uniform ground coding of every literal Cohen row. Arbitrary check
names and the bit tuple as an actual member of the condition are used,
not an assumed family of coded row names. -/
namespace KYGroundModel.GroundOrbit
open KYForcingNames GroundDischarge GroundHS GroundCheck KaragilaYuan.InternalLos
open KYFinalRank KYEastonCohen KYCohenNames
open KaragilaYuan.GroundUltrapower.Actual.GroundConditions
open scoped Classical
universe u

def literalRowTest : Formula 8 :=
  .ex (.ex (.ex (.and (pairAt 3 1 0) (.and (.mem 2 9)
    (.and (relabel ![0,2,7] checkCodeFormula) (literalBitAt 1 5 6 4 2 8))))))

def literalRowOut : Formula 8 := cutOutput 5 literalRowTest

def literalRowEnv {P : Type u} (C : CodedGround P)
    (a k q one columns bound : GroundType C) : Fin 6 → GroundType C :=
  ![a,k,q,one,columns,bound]

def LiteralRowTest {P : Type u} (C : CodedGround P)
    (a k q one columns i e : GroundType C) : Prop :=
  ∃ d p b : GroundType C,
    e.val=ZFSet.pair p.val b.val ∧ d.val∈columns.val ∧
    b.val=checkCode q.val d.val ∧ bitTuple a.val k.val i.val d.val one.val∈p.val

set_option maxHeartbeats 650000 in
theorem realize_literalRowTest {P : Type u} (C : CodedGround P) (M : GroundModelZF C)
    (a k q one columns bound i e : GroundType C) :
    realize GroundMem literalRowTest (extend e (extend i (literalRowEnv C a k q one columns bound))) ↔
      LiteralRowTest C a k q one columns i e := by
  simp only [literalRowTest,realize,ground_realize_pairAt C M,realize_relabel,realize_literalBitAt C M]
  apply exists_congr; intro d
  apply exists_congr; intro p
  apply exists_congr; intro b
  have hρ : extend b (extend p (extend d (extend e (extend i (literalRowEnv C a k q one columns bound))))) ∘
      (![0,2,7] : Fin 3 → Fin 11) = extend b (extend d (extend q Fin.elim0)) := by
    funext j
    refine Fin.cases ?_ ?_ j
    · rfl
    · intro j
      refine Fin.cases ?_ ?_ j
      · rfl
      · intro j
        refine Fin.cases ?_ ?_ j
        · rfl
        · intro j; exact Fin.elim0 j
  rw [hρ]
  exact Iff.rfl.and (Iff.rfl.and ((realize_checkCodeFormula C M q d b).and Iff.rfl))

theorem literalRowOut_exists {P : Type u} (C : CodedGround P) (M : GroundModelZF C)
    (a k q one columns bound i : GroundType C) :
    ∃ e : GroundType C,
      realize GroundMem literalRowOut (extend e (extend i (literalRowEnv C a k q one columns bound))) := by
  let R := literalRowEnv C a k q one columns bound
  let e : GroundType C := ⟨_,cutValue_ground C M R 5 literalRowTest i⟩
  exact ⟨e,(realize_cutOutput C R 5 literalRowTest i e).mpr rfl⟩

theorem literalRowOut_unique {P : Type u} (C : CodedGround P)
    (a k q one columns bound i x y : GroundType C)
    (hx : realize GroundMem literalRowOut (extend x (extend i (literalRowEnv C a k q one columns bound))))
    (hy : realize GroundMem literalRowOut (extend y (extend i (literalRowEnv C a k q one columns bound)))) :
    x=y := by
  apply Subtype.ext
  exact ((realize_cutOutput C _ 5 literalRowTest i x).mp hx).trans
    (((realize_cutOutput C _ 5 literalRowTest i y).mp hy).symm)

theorem literalRowOut_mem {P : Type u} (C : CodedGround P) (M : GroundModelZF C)
    (a k q one columns bound i r z : GroundType C)
    (hr : realize GroundMem literalRowOut (extend r (extend i (literalRowEnv C a k q one columns bound)))) :
    z.val∈r.val ↔ z.val∈bound.val ∧ LiteralRowTest C a k q one columns i z := by
  have hm := (realize_cutOutput C _ 5 literalRowTest i r).mp hr
  rw [hm]
  change z.val∈bound.val.sep _ ↔ _
  rw [ZFSet.mem_sep]
  apply Iff.rfl.and
  constructor
  · rintro ⟨_,h⟩
    exact (realize_literalRowTest C M a k q one columns bound i z).mp h
  · intro h
    exact ⟨z.property,(realize_literalRowTest C M a k q one columns bound i z).mpr h⟩

theorem groundCheckedRange {P : Type u} (C : CodedGround P) (M : GroundModelZF C)
    (q cols : GroundType C) :
    ∃ R : GroundType C, ∀ a : GroundType C, a.val∈R.val ↔
      ∃ b : GroundType C, b.val∈cols.val ∧ a.val=checkCode q.val b.val := by
  obtain ⟨R,hR⟩ := imageOutput_exists C M checkCodeFormula (extend q Fin.elim0) cols (by
    intro b _ a a' h h'
    exact Subtype.ext (((realize_checkCodeFormula C M q b a).mp h).trans
      (((realize_checkCodeFormula C M q b a').mp h').symm)))
  exact ⟨R,fun a => ((realize_imageOutput C checkCodeFormula (extend q Fin.elim0) cols R).mp hR a).trans
    (exists_congr fun b => Iff.rfl.and (realize_checkCodeFormula C M q b a))⟩

variable {κ : Cardinal.{u}}

structure LiteralRowData (C : CodedGround (GroundCondition κ)) (top : GroundCondition κ) where
  enc : C.condCode=conditionCode (κ := κ)
  q : GroundType C
  one : GroundType C
  cols : GroundType C
  forcing : GroundType C
  bound : GroundType C
  q_eq : q.val=C.condCode top
  one_eq : one.val=natSet 1
  cols_eq : cols.val=κ.ord.toZFSet
  forcing_eq : forcing.val=forcingCode κ
  boundHas : ∀ p d, d∈cols.val → ZFSet.pair (C.condCode p) (checkCode q.val d)∈bound.val
  boundCondition : ∀ p d, ZFSet.pair p d∈bound.val → p∈forcing.val

theorem literalRowData_of_ground (C : CodedGround (GroundCondition κ)) (M : GroundModelZF C)
    (top : GroundCondition κ) (hEnc : C.condCode=conditionCode (κ := κ))
    (hP : forcingCode κ∈C.ground) (hκ : κ.ord.toZFSet∈C.ground) (hω : ωSet∈C.ground) :
    Nonempty (LiteralRowData C top) := by
  have hq : C.condCode top∈forcingCode κ := by rw [hEnc,forcingCode]; exact ZFSet.mem_range_self top
  let q : GroundType C := ⟨_,C.transitive hq hP⟩
  let one : GroundType C := ⟨natSet 1,C.transitive ((mem_ωSet _).mpr ⟨1,rfl⟩) hω⟩
  let cols : GroundType C := ⟨_,hκ⟩
  obtain ⟨R,hR⟩ := groundCheckedRange C M q cols
  let B : GroundType C := ⟨ZFSet.prod (forcingCode κ) R.val,prod_ground C M hP R.property⟩
  refine ⟨⟨hEnc,q,one,cols,⟨_,hP⟩,B,rfl,rfl,rfl,rfl,?_,?_⟩⟩
  · intro p d hd
    let x : GroundType C := ⟨d,C.transitive hd hκ⟩
    let y : GroundType C := ⟨checkCode q.val d,checkCode_ground C M q x⟩
    have hp : C.condCode p∈forcingCode κ := by rw [hEnc,forcingCode]; exact ZFSet.mem_range_self p
    exact ZFSet.mem_prod.mpr ⟨_,hp,_,(hR y).mpr ⟨x,hd,rfl⟩,rfl⟩
  · intro p d h
    obtain ⟨x,hx,y,_,he⟩ := ZFSet.mem_prod.mp h
    exact (ZFSet.pair_injective he).1 ▸ hx

theorem literalRowOut_decodes
    (C : CodedGround (GroundCondition κ)) (M : GroundModelZF C) (DC : RootCoding C)
    {top : GroundCondition κ} (S : LiteralRowData C top)
    (a k i r : GroundType C) (a₀ : Active κ) (n : ℕ) (i₀ : LocalIx a₀)
    (ha : a.val=stageCode literalStage a₀) (hk : k.val=natSet n)
    (hi : i.val=ordinalColumn a₀ i₀)
    (hr : realize GroundMem literalRowOut (extend r (extend i (literalRowEnv C a k S.q S.one S.cols S.bound)))) :
    C.decode r.val=some (rowName top a₀ n i₀ (ordinalColumn a₀)) := by
  have raw (z : GroundType C) (hz : z.val∈r.val) :
      ∃ (p : GroundCondition κ) (d : LocalIx a₀), z.val=ZFSet.pair (C.condCode p) (checkCode S.q.val (ordinalColumn a₀ d)) ∧
        (p.localCondition a₀).val (n,i₀,d)=some true := by
    obtain ⟨hB,d,p,b,he,hd,hb,hbit⟩ := (literalRowOut_mem C M a k S.q S.one S.cols S.bound i r z hr).mp hz
    obtain ⟨p₀,hp⟩ := ZFSet.mem_range.mp (S.forcing_eq ▸ S.boundCondition p.val b.val (he ▸ hB))
    have htuple : ∃ d₀ : LocalIx a₀, d.val=ordinalColumn a₀ d₀ ∧ (p₀.localCondition a₀).val (n,i₀,d₀)=some true := by
      rw [ha,hk,hi,S.one_eq,←hp] at hbit
      obtain ⟨a',n',i',d',b',h',heq⟩ := mem_conditionCode.mp hbit
      have hstage : a'=a₀ := stageCard_injective (Cardinal.ord_injective (Ordinal.toZFSet_injective
        (ZFSet.pair_injective heq).1))
      subst a'
      obtain ⟨hn,hrest⟩ := ZFSet.pair_injective (ZFSet.pair_injective heq).2
      have hnat : n'=n := natSet_inj hn
      subst n'
      obtain ⟨hi',hbody⟩ := ZFSet.pair_injective hrest
      have hieq : i'=i₀ := Ordinal.ToType.mk.symm.injective (Subtype.ext (Ordinal.toZFSet_injective hi'))
      subst i'
      obtain ⟨hd',hb'⟩ := ZFSet.pair_injective hbody
      have ht : b'=true := by
        cases b' with
        | true => rfl
        | false =>
          have bad : (0 : Ordinal.{u})=1 := by
            apply Ordinal.toZFSet_injective
            simpa [bitOrd,natSet] using hb'
          exact (zero_ne_one bad).elim
      exact ⟨d',hd'.symm,ht ▸ h'⟩
    obtain ⟨d₀,hd₀,hb₀⟩ := htuple
    exact ⟨p₀,d₀,by rw [he,hb,hd₀,←hp,S.enc],hb₀⟩
  have cd (d : LocalIx a₀) :
      C.decode (checkCode S.q.val (ordinalColumn a₀ d))=some (Name.check top (ordinalColumn a₀ d)) := by
    let d' : GroundType C := ⟨_,C.transitive (S.cols_eq.symm ▸ ordinalColumn_mem_bound a₀ d) S.cols.property⟩
    rw [S.q_eq]
    exact checkCode_decodes C M DC top d'
  apply decode_literal_root C DC r.property
  · intro z hz
    obtain ⟨p,d,hz',_⟩ := raw ⟨z,C.transitive hz r.property⟩ hz
    exact ⟨p,_,_,hz',cd d⟩
  · intro p x
    constructor
    · intro h
      obtain ⟨d,hd,rfl⟩ := mem_entries_rowName.mp h
      let v : GroundType C := ⟨_,C.transitive (S.cols_eq.symm ▸ ordinalColumn_mem_bound a₀ d) S.cols.property⟩
      let b : GroundType C := ⟨_,checkCode_ground C M S.q v⟩
      have hB := S.boundHas p v.val (S.cols_eq.symm ▸ ordinalColumn_mem_bound a₀ d)
      let z : GroundType C := ⟨_,C.transitive hB S.bound.property⟩
      let p' : GroundType C := ⟨C.condCode p,C.transitive (DC.conditionMem p) DC.conditionGround⟩
      have hbit : bitTuple a.val k.val i.val v.val S.one.val∈p'.val := by
        change _∈C.condCode p
        rw [ha,hk,hi,S.one_eq,S.enc]
        change bitTuple (stageCode literalStage a₀) (natSet n) (ordinalColumn a₀ i₀)
          (ordinalColumn a₀ d) (natSet 1)∈conditionCode p
        simpa only [bitTuple,stageCode,literalStage,natSet,ordinalColumn,bitOrd,tupleCode,
          ite_true,Nat.cast_one] using (literalTuple_mem_iff p a₀ n i₀ d true).mpr hd
      exact ⟨b.val,(literalRowOut_mem C M a k S.q S.one S.cols S.bound i r z hr).mpr
        ⟨hB,v,p',b,rfl,(S.cols_eq.symm ▸ ordinalColumn_mem_bound a₀ d),rfl,hbit⟩,cd d⟩
    · rintro ⟨b,hb,hdec⟩
      obtain ⟨q,d,he,hbit⟩ := raw ⟨_,C.transitive hb r.property⟩ hb
      obtain ⟨hp,hval⟩ := ZFSet.pair_injective he
      have hpq : p=q := DC.conditionInjective hp
      subst q
      exact mem_entries_rowName.mpr ⟨d,hbit,Option.some.inj (hdec.symm.trans (hval.symm ▸ cd d))⟩

#print axioms KYGroundModel.GroundOrbit.literalRowData_of_ground
#print axioms KYGroundModel.GroundOrbit.literalRowOut_decodes
end KYGroundModel.GroundOrbit

