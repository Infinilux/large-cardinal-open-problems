
import KYActualGroundConditionCodes
import KYGroundSelectorIncidence

/-! The actual selected-one-bit relation as a ground Separation
subset of a product of the four literal ground domains. -/
namespace KYGroundModel.GroundOrbit
open KYForcingNames GroundDischarge GroundHS KaragilaYuan.InternalLos
open KYFinalRank KYEastonCohen
open KaragilaYuan.GroundUltrapower.Actual.GroundConditions
open scoped Classical
universe u

/-- Membership of the literal coded bit tuple in a condition code. -/
def literalBitAt {n : ℕ} (p a k i d v : Fin n) : Formula n :=
  .ex (.ex (.ex (.and (pairAt 2 d.succ.succ.succ v.succ.succ.succ)
    (.and (pairAt 1 i.succ.succ.succ 2) (.and (pairAt 0 k.succ.succ.succ 1)
      (pairMemAt p.succ.succ.succ a.succ.succ.succ 0))))))

def bitTuple (a k i d v : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.pair a (ZFSet.pair k (ZFSet.pair i (ZFSet.pair d v)))

theorem realize_literalBitAt {P : Type u} (C : CodedGround P) (M : GroundModelZF C)
    {n : ℕ} (p a k i d v : Fin n) (ρ : Fin n → GroundType C) :
    realize GroundMem (literalBitAt p a k i d v) ρ ↔
      bitTuple (ρ a).val (ρ k).val (ρ i).val (ρ d).val (ρ v).val∈(ρ p).val := by
  simp only [literalBitAt,realize,ground_realize_pairAt C M,realize_pairMemAt C M]
  change (∃ s t e : GroundType C,
    s.val=ZFSet.pair (ρ d).val (ρ v).val ∧ t.val=ZFSet.pair (ρ i).val s.val ∧
    e.val=ZFSet.pair (ρ k).val t.val ∧ ZFSet.pair (ρ a).val e.val∈(ρ p).val) ↔ _
  constructor
  · rintro ⟨s,t,e,hs,ht,he,hm⟩
    simpa only [bitTuple,he,ht,hs] using hm
  · intro h
    let s : GroundType C := ⟨_,rawPair_ground C M (ρ d).property (ρ v).property⟩
    let t : GroundType C := ⟨_,rawPair_ground C M (ρ i).property s.property⟩
    let e : GroundType C := ⟨_,rawPair_ground C M (ρ k).property t.property⟩
    exact ⟨s,t,e,rfl,rfl,rfl,h⟩

private def selectedBitFormula : Formula 3 :=
  .ex (.ex (.ex (.ex (.ex (.ex
    (.and (pairAt 6 5 0) (.and (pairAt 0 4 1) (.and (pairAt 1 3 2)
      (literalBitAt 3 4 5 7 2 8)))))))))

private def selectedBitEnv {P : Type u} (C : CodedGround P) (i v : GroundType C) :
    Fin 2 → GroundType C := ![i,v]

private def SelectedBit {P : Type u} (C : CodedGround P)
    (sel one t : GroundType C) : Prop :=
  ∃ k a p d : GroundType C,
    t.val=ZFSet.pair k.val (ZFSet.pair a.val (ZFSet.pair p.val d.val)) ∧
    bitTuple a.val k.val sel.val d.val one.val∈p.val

private theorem realize_selectedBit {P : Type u} (C : CodedGround P) (M : GroundModelZF C)
    (sel one t : GroundType C) :
    realize GroundMem selectedBitFormula (extend t (selectedBitEnv C sel one)) ↔
      SelectedBit C sel one t := by
  simp only [selectedBitFormula,realize,ground_realize_pairAt C M,realize_literalBitAt C M]
  change (∃ k a p d r s : GroundType C,
    t.val=ZFSet.pair k.val s.val ∧ s.val=ZFSet.pair a.val r.val ∧
    r.val=ZFSet.pair p.val d.val ∧ bitTuple a.val k.val sel.val d.val one.val∈p.val) ↔ _
  constructor
  · rintro ⟨k,a,p,d,r,s,ht,hs,hr,hbit⟩
    exact ⟨k,a,p,d,by rw [ht,hs,hr],hbit⟩
  · rintro ⟨k,a,p,d,ht,hbit⟩
    let r : GroundType C := ⟨_,rawPair_ground C M p.property d.property⟩
    let s : GroundType C := ⟨_,rawPair_ground C M a.property r.property⟩
    exact ⟨k,a,p,d,r,s,ht,rfl,rfl,hbit⟩

variable {κ : Cardinal.{u}}

noncomputable def ordinalColumn (a : Active κ) (d : LocalIx a) : ZFSet.{u} :=
  d.toOrd.val.toZFSet

noncomputable abbrev literalStage (a : Active κ) : Ordinal.{u} := (stageCard a).ord

theorem ordinalColumn_mem_bound (a : Active κ) (d : LocalIx a) :
    ordinalColumn a d∈κ.ord.toZFSet := by
  apply Ordinal.toZFSet_mem_toZFSet_iff.mpr
  exact d.toOrd.property.trans_le
    (Cardinal.ord_le_ord.mpr (Order.succ_le_iff.mpr (stageCard_mem a).1))

theorem literalTuple_mem_iff (p : GroundCondition κ) (a : Active κ) (n : ℕ)
    (i d : LocalIx a) (b : Bool) :
    tupleCode a n i d b∈conditionCode p ↔ (p.localCondition a).val (n,i,d)=some b := by
  constructor
  · intro h
    obtain ⟨a',n',i',d',b',hbit,he⟩ := mem_conditionCode.mp h
    have ha := tupleCode_stage he
    subst a'
    obtain ⟨rfl,rfl,rfl,rfl⟩ := tupleCode_body he
    exact hbit
  · exact fun h => mem_conditionCode.mpr ⟨a,n,i,d,b,h,rfl⟩

/-- Every canonical selector choosing the same ordinal row at each
stage obtains its actual one-bit input directly from the literal
condition codes. No supplied graph of bits or check names is used. -/
theorem selectedOneBits_of_literalConditionCodes
    (C : CodedGround (GroundCondition κ)) (M : GroundModelZF C)
    (hEnc : C.condCode=conditionCode (κ := κ))
    (hP : forcingCode κ∈C.ground) (hκ : κ.ord.toZFSet∈C.ground)
    (hω : ωSet∈C.ground) (hstage : coordinateSet (literalStage (κ := κ))∈C.ground)
    (sel : ∀ a : Active κ, LocalIx a) (i : GroundType C)
    (hsel : ∀ a, ordinalColumn a (sel a)=i.val) :
    Nonempty (SelectedOneBits C ordinalColumn sel) := by
  have h1 : natSet 1∈ωSet := (mem_ωSet _).mpr ⟨1,rfl⟩
  let one : GroundType C := ⟨natSet 1,C.transitive h1 hω⟩
  let cols : GroundType C := ⟨κ.ord.toZFSet,hκ⟩
  let W : GroundType C := ⟨ZFSet.prod ωSet
    (ZFSet.prod (coordinateSet (literalStage (κ := κ))) (ZFSet.prod (forcingCode κ) cols.val)),
    prod_ground C M hω (prod_ground C M hstage (prod_ground C M hP hκ))⟩
  let test (z : ZFSet.{u}) : Prop := ∃ hz : z∈C.ground, SelectedBit C i one ⟨z,hz⟩
  have hDef : DefinableOn C W.val test := by
    refine ⟨2,selectedBitFormula,selectedBitEnv C i one,?_⟩
    intro z _
    exact ⟨fun ⟨_,h⟩ => (realize_selectedBit C M i one z).mpr h,
      fun h => ⟨z.property,(realize_selectedBit C M i one z).mp h⟩⟩
  let R : GroundType C := ⟨W.val.sep test,sep_ground_of_definable C M W.property hDef⟩
  refine ⟨⟨cols,ordinalColumn_mem_bound,R,?_⟩⟩
  intro n a p d hd
  constructor
  · intro hm
    change ZFSet.pair (natSet n) (ZFSet.pair (stageCode literalStage a)
      (ZFSet.pair (C.condCode p) d))∈W.val.sep test at hm
    obtain ⟨_,_,k,a',p',d',he,hbit⟩ := ZFSet.mem_sep.mp hm
    change ZFSet.pair (natSet n) (ZFSet.pair (stageCode literalStage a) (ZFSet.pair (C.condCode p) d)) =
      ZFSet.pair k.val (ZFSet.pair a'.val (ZFSet.pair p'.val d'.val)) at he
    obtain ⟨hk,hr⟩ := ZFSet.pair_injective he
    obtain ⟨ha,hr⟩ := ZFSet.pair_injective hr
    obtain ⟨hp,hd'⟩ := ZFSet.pair_injective hr
    rw [←hk,←ha,←hp,←hd',hEnc] at hbit
    obtain ⟨a₀,k₀,i₀,d₀,b₀,h₀,heq⟩ := mem_conditionCode.mp hbit
    have ha₀ : a₀=a := stageCard_injective (Cardinal.ord_injective
      (Ordinal.toZFSet_injective ((ZFSet.pair_injective heq).1)))
    subst a₀
    have hk₀ : k₀=n := natSet_inj ((ZFSet.pair_injective (ZFSet.pair_injective heq).2).1)
    subst k₀
    have hi₀ : ordinalColumn a i₀=i.val :=
      (ZFSet.pair_injective ((ZFSet.pair_injective (ZFSet.pair_injective heq).2).2)).1
    have hi' : i₀=sel a := Ordinal.ToType.mk.symm.injective
      (Subtype.ext (Ordinal.toZFSet_injective (hi₀.trans (hsel a).symm)))
    subst i₀
    obtain ⟨hd₀,hb₀⟩ :=
      ZFSet.pair_injective (ZFSet.pair_injective ((ZFSet.pair_injective (ZFSet.pair_injective heq).2).2)).2
    have hb' : b₀=true := by
      cases b₀ with
      | true => rfl
      | false =>
        have bad : (0 : Ordinal.{u})=1 := by
          apply Ordinal.toZFSet_injective
          change (bitOrd false).toZFSet=natSet 1 at hb₀
          simpa [bitOrd,natSet] using hb₀
        exact (zero_ne_one bad).elim
    exact ⟨d₀,hd₀.symm,hb' ▸ h₀⟩
  · rintro ⟨d₀,rfl,hbit⟩
    have hk : natSet n∈ωSet := (mem_ωSet _).mpr ⟨n,rfl⟩
    have ha : stageCode literalStage a∈coordinateSet literalStage := ZFSet.mem_range_self a
    have hp : C.condCode p∈forcingCode κ := by rw [hEnc,forcingCode]; exact ZFSet.mem_range_self p
    let k : GroundType C := ⟨natSet n,C.transitive hk hω⟩
    let a' : GroundType C := ⟨stageCode literalStage a,C.transitive ha hstage⟩
    let p' : GroundType C := ⟨C.condCode p,C.transitive hp hP⟩
    let d : GroundType C := ⟨ordinalColumn a d₀,C.transitive hd hκ⟩
    have hW : ZFSet.pair k.val (ZFSet.pair a'.val (ZFSet.pair p'.val d.val))∈W.val :=
      ZFSet.mem_prod.mpr ⟨_,hk,_,ZFSet.mem_prod.mpr ⟨_,ha,_,
        ZFSet.mem_prod.mpr ⟨_,hp,_,hd,rfl⟩,rfl⟩,rfl⟩
    have hTuple : bitTuple a'.val k.val i.val d.val one.val∈p'.val := by
      change bitTuple (stageCode literalStage a) (natSet n) i.val (ordinalColumn a d₀) (natSet 1)∈C.condCode p
      rw [←hsel a,hEnc]
      simpa only [bitTuple,stageCode,literalStage,natSet,ordinalColumn,bitOrd,tupleCode,
        ite_true,Nat.cast_one] using (literalTuple_mem_iff p a n (sel a) d₀ true).mpr hbit
    exact ZFSet.mem_sep.mpr ⟨hW,C.transitive hW W.property,k,a',p',d,rfl,hTuple⟩

#print axioms KYGroundModel.GroundOrbit.selectedOneBits_of_literalConditionCodes
end KYGroundModel.GroundOrbit

