
import KYGroundSelectorRawBits

/-! The raw selected-one-bit relation is allowed to contain ordinary
column values, not check codes. The checked incidence table is
constructed by ground Replacement and Separation. -/
namespace KYGroundModel.GroundOrbit

open KYForcingNames GroundDischarge GroundHS GroundCheck
open KaragilaYuan.InternalLos KYFinalRank KYEastonCohen
open scoped Classical

universe u
variable {A : Type u} {I D : A → Type u}
variable {ν : A → Cardinal.{u}} {stage : A → Ordinal.{u}} {cutoffs : Set Ordinal.{u}}
local notation "ℙ" => EastonCondition I D ν stage cutoffs

structure SelectedOneBits (C : CodedGround ℙ)
    (codes : ∀ a, D a → ZFSet.{u}) (sel : ∀ a, I a) where
  columns : GroundType C
  colMem : ∀ a d, codes a d∈columns.val
  trueBits : GroundType C
  exactBit : ∀ (n : ℕ) (a : A) (p : ℙ) (c : ZFSet.{u}), c∈columns.val →
    (ZFSet.pair (natSet n) (ZFSet.pair (stageCode stage a) (ZFSet.pair (C.condCode p) c))∈trueBits.val ↔
      ∃ d, c=codes a d ∧ (p.localCondition a).val (n,sel a,d)=some true)

section
variable {P : Type u}

private def mappedBitFormula : Formula 4 :=
  .ex (.ex (.ex (.ex (.ex (.ex (.ex (.ex
    (.and (pairAt 8 6 2)
    (.and (pairAt 2 5 1)
    (.and (pairAt 1 4 3)
    (.and (.mem 7 9)
    (.and (pairAt 0 4 7)
    (.and (tripleMemAt 10 6 5 0)
      (relabel ![3,7,11] checkCodeFormula))))))))))))))

private def bitEnv (C : CodedGround P) (col R top : GroundType C) : Fin 3 → GroundType C :=
  ![col,R,top]

private def MappedBit (C : CodedGround P) (col R top t : GroundType C) : Prop :=
    ∃ c n a p b : GroundType C,
      t.val=ZFSet.pair n.val (ZFSet.pair a.val (ZFSet.pair p.val b.val)) ∧
      c.val∈col.val ∧
      ZFSet.pair n.val (ZFSet.pair a.val (ZFSet.pair p.val c.val))∈R.val ∧
      b.val=checkCode top.val c.val

set_option maxHeartbeats 1000000 in
private theorem realize_mappedBitFormula (C : CodedGround P) (M : GroundModelZF C)
    (col R top t : GroundType C) :
    realize GroundMem mappedBitFormula (extend t (bitEnv C col R top)) ↔
      MappedBit C col R top t := by
  have shape :
      realize GroundMem mappedBitFormula (extend t (bitEnv C col R top)) ↔
      ∃ c n a p b i j v : GroundType C,
        t.val=ZFSet.pair n.val i.val ∧ i.val=ZFSet.pair a.val j.val ∧ j.val=ZFSet.pair p.val b.val ∧
        c.val∈col.val ∧ v.val=ZFSet.pair p.val c.val ∧
        ZFSet.pair n.val (ZFSet.pair a.val v.val)∈R.val ∧
        b.val=checkCode top.val c.val := by
    simp only [mappedBitFormula,realize,ground_realize_pairAt C M,realize_tripleMemAt C M,realize_relabel]
    apply exists_congr; intro c
    apply exists_congr; intro n
    apply exists_congr; intro a
    apply exists_congr; intro p
    apply exists_congr; intro b
    apply exists_congr; intro i
    apply exists_congr; intro j
    apply exists_congr; intro v
    have he : extend v (extend j (extend i (extend b (extend p (extend a (extend n (extend c
      (extend t (bitEnv C col R top))))))))) ∘ (![3,7,11] : Fin 3 → Fin 12) =
        extend b (extend c (extend top Fin.elim0)) := by
      funext k
      refine Fin.cases ?_ ?_ k
      · rfl
      · intro k'
        refine Fin.cases ?_ ?_ k'
        · rfl
        · intro k''
          refine Fin.cases ?_ ?_ k''
          · rfl
          · intro z; exact Fin.elim0 z
    rw [he]
    exact Iff.rfl.and (Iff.rfl.and (Iff.rfl.and (Iff.rfl.and
      (Iff.rfl.and (Iff.rfl.and (realize_checkCodeFormula C M top c b))))))
  rw [shape]
  constructor
  · rintro ⟨c,n,a,p,b,i,j,v,h₁,h₂,h₃,hc,hv,hbit,hb⟩
    exact ⟨c,n,a,p,b,by rw [h₁,h₂,h₃],hc,by rwa [hv] at hbit,hb⟩
  · rintro ⟨c,n,a,p,b,ht,hc,hbit,hb⟩
    let j : GroundType C := ⟨_,rawPair_ground C M p.property b.property⟩
    let i : GroundType C := ⟨_,rawPair_ground C M a.property j.property⟩
    let v : GroundType C := ⟨_,rawPair_ground C M p.property c.property⟩
    exact ⟨c,n,a,p,b,i,j,v,ht,rfl,rfl,hc,rfl,hbit,hb⟩

private theorem checkedRange (C : CodedGround P) (M : GroundModelZF C) (top col : GroundType C) :
    ∃ R : GroundType C, ∀ b : GroundType C, b.val∈R.val ↔
      ∃ a : GroundType C, a.val∈col.val ∧ b.val=checkCode top.val a.val := by
  obtain ⟨R,hR,hm⟩ := replace_ground_range C M col checkCodeFormula (extend top Fin.elim0) (by
    intro a _
    let b : GroundType C := ⟨checkCode top.val a.val,checkCode_ground C M top a⟩
    exact ⟨b,(realize_checkCodeFormula C M top a b).mpr rfl,
      fun z hz => Subtype.ext ((realize_checkCodeFormula C M top a z).mp hz)⟩)
  exact ⟨⟨R,hR⟩,fun b => (hm b).trans (exists_congr fun a =>
    Iff.rfl.and (realize_checkCodeFormula C M top a b))⟩
end

/-- The incidence relation need only encode the original condition
bits with original column values; check-coded columns are derived. -/
theorem selectorRawBits_of_selectedOneBits
    (C : CodedGround ℙ) (M : GroundModelZF C) (DC : RootCoding C)
    (top : ℙ) {codes : ∀ a, D a → ZFSet.{u}} {sel : ∀ a, I a}
    (raw : SelectedOneBits C codes sel)
    (hstage : coordinateSet stage∈C.ground) (hω : ωSet∈C.ground)
    (hCond : ∀ p∈DC.conditionSet, ∃ q : ℙ, C.condCode q=p) :
    Nonempty (SelectorRawBits C top codes sel) := by
  let q : GroundType C := ⟨_,C.transitive (DC.conditionMem top) DC.conditionGround⟩
  obtain ⟨checkValues,hv⟩ := checkedRange C M q raw.columns
  let B : GroundType C := ⟨ZFSet.prod DC.conditionSet checkValues.val,
    prod_ground C M DC.conditionGround checkValues.property⟩
  let W : GroundType C := ⟨ZFSet.prod ωSet (ZFSet.prod (coordinateSet stage) B.val),
    prod_ground C M hω (prod_ground C M hstage B.property)⟩
  let Test (t : ZFSet.{u}) : Prop := ∃ h : t∈C.ground, MappedBit C raw.columns raw.trueBits q ⟨t,h⟩
  have hTest : DefinableOn C W.val Test := by
    refine ⟨3,mappedBitFormula,bitEnv C raw.columns raw.trueBits q,?_⟩
    intro t _
    exact ⟨fun ⟨_,h⟩ => (realize_mappedBitFormula C M _ _ _ t).mpr h,
      fun h => ⟨t.property,(realize_mappedBitFormula C M _ _ _ t).mp h⟩⟩
  let E : GroundType C := ⟨W.val.sep Test,sep_ground_of_definable C M W.property hTest⟩
  refine ⟨⟨B,E,?_,?_⟩⟩
  · intro n a z hzB hz
    obtain ⟨_,_,c,m,s,r,b,he,hc,htrue,hb⟩ := ZFSet.mem_sep.mp hz
    change ZFSet.pair (natSet n) (ZFSet.pair (stageCode stage a) z)=
      ZFSet.pair m.val (ZFSet.pair s.val (ZFSet.pair r.val b.val)) at he
    obtain ⟨hm,he'⟩ := ZFSet.pair_injective he
    obtain ⟨hs,hz'⟩ := ZFSet.pair_injective he'
    obtain ⟨v,hv',_,_,hr⟩ := ZFSet.mem_prod.mp (hz' ▸ hzB)
    have hRC : r.val∈DC.conditionSet := (ZFSet.pair_injective hr).1.symm ▸ hv'
    obtain ⟨p,hp⟩ := hCond r.val hRC
    have htrue' : ZFSet.pair (natSet n) (ZFSet.pair (stageCode stage a)
        (ZFSet.pair (C.condCode p) c.val))∈raw.trueBits.val := by
      rwa [hm,hs,hp]
    obtain ⟨d,hd,hbit⟩ := (raw.exactBit n a p c.val hc).mp htrue'
    refine ⟨p,b.val,d,by rw [hz',hp],hbit,?_⟩
    rw [hb,←hd]
    exact checkCode_decodes C M DC top c
  · intro n a p d hbit
    let c : GroundType C := ⟨codes a d,C.transitive (raw.colMem a d) raw.columns.property⟩
    let b : GroundType C := ⟨checkCode q.val c.val,checkCode_ground C M q c⟩
    have hb := (hv b).mpr ⟨c,raw.colMem a d,rfl⟩
    let p' : GroundType C := ⟨C.condCode p,C.transitive (DC.conditionMem p) DC.conditionGround⟩
    have ha : stageCode stage a∈coordinateSet stage := ZFSet.mem_range_self a
    let a' : GroundType C := ⟨stageCode stage a,C.transitive ha hstage⟩
    have hn : natSet n∈ωSet := (mem_ωSet _).mpr ⟨n,rfl⟩
    let n' : GroundType C := ⟨natSet n,C.transitive hn hω⟩
    have hr : ZFSet.pair p'.val b.val∈B.val :=
      ZFSet.mem_prod.mpr ⟨p'.val,DC.conditionMem p,b.val,hb,rfl⟩
    have ht : ZFSet.pair n'.val (ZFSet.pair a'.val (ZFSet.pair p'.val b.val))∈W.val :=
      ZFSet.mem_prod.mpr ⟨_,hn,_,ZFSet.mem_prod.mpr ⟨_,ha,_,hr,rfl⟩,rfl⟩
    exact ⟨b.val,hr,ZFSet.mem_sep.mpr ⟨ht,C.transitive ht W.property,
      ⟨c,n',a',p',b,rfl,raw.colMem a d,(raw.exactBit n a p (codes a d) (raw.colMem a d)).mpr
        ⟨d,rfl,hbit⟩,rfl⟩⟩,checkCode_decodes C M DC top c⟩

theorem canonicalSelectorCodes_from_valueIncidence
    (C : CodedGround ℙ) (M : GroundModelZF C) (DC : RootCoding C)
    (top : ℙ) {codes : ∀ a, D a → ZFSet.{u}} {sel : ∀ a, I a}
    (raw : SelectedOneBits C codes sel)
    (hstage : coordinateSet stage∈C.ground) (hω : ωSet∈C.ground)
    (hCond : ∀ p∈DC.conditionSet, ∃ q : ℙ, C.condCode q=p) :
    Nonempty (FamilyCodeTable C (canonicalPick top codes sel)) := by
  obtain ⟨bits⟩ := selectorRawBits_of_selectedOneBits C M DC top raw hstage hω hCond
  exact canonicalSelectorCodes_fromRawBits C M DC bits hstage hω

#print axioms KYGroundModel.GroundOrbit.selectorRawBits_of_selectedOneBits
#print axioms KYGroundModel.GroundOrbit.canonicalSelectorCodes_from_valueIncidence
end KYGroundModel.GroundOrbit

