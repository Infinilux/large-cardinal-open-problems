import KYGroundMatchedTail
import KYActualGroundSize
import KYGroundConditionCut
import KYMahloReflection

/-! The abstract coded tail is instantiated using the literal ground
condition tuples and ground tail restriction, not a surrogate coding. -/
namespace KaragilaYuan.GroundUltrapower.Actual.HighTailGlue

open Filter Cardinal Ordinal Set
open KaragilaYuan.GroundUltrapower
open GroundConditions GroundConditionCut KYEastonCohen
open scoped Classical
set_option maxHeartbeats 200000

universe u
variable {κ : Cardinal.{u}} (V : Ultrafilter κ.ord.ToType)
variable (hκ : ℵ₀ < κ) (hc : CompleteBelow V κ)

abbrev STail (a : κ.ord.ToType) :=
  DirectTail.EachTail (Row := fun d : Active κ => LocalIx d) (Col := fun d : Active κ => LocalIx d)
    (stageCard (κ := κ)) (regularCutoffsThrough κ) a

private def zeroLocal (b : Active κ) :
    KYLocalCohen.Condition (Order.succ (stageCard b)) (LocalIx b) (LocalIx b) := by
  refine ⟨fun _ => none,?_⟩
  have he : KYLocalCohen.support (fun _ : KYLocalCohen.Key (LocalIx b) (LocalIx b) => none) =
      ∅ := by ext x; simp [KYLocalCohen.support]
  rw [KYLocalCohen.Small,he]
  simp

noncomputable def zeroGround : GroundCondition κ := by
  refine ⟨zeroLocal,?_⟩
  intro δ hδ
  obtain ⟨d,hd,_,rfl⟩ := hδ
  refine ⟨0,hd.ord_pos,?_⟩
  intro b hb _
  obtain ⟨x,z,hxz⟩ := hb
  change (none : Option Bool) = some z at hxz
  cases hxz

noncomputable instance : Nonempty ↥(forcingCode κ) :=
  ⟨forcingCode_equiv (zeroGround (κ := κ))⟩

noncomputable def strictRestriction (a : κ.ord.ToType) (p : ↥(forcingCode κ)) : ZFSet.{u} :=
  conditionCode (restrictWhere (fun b => a.toOrd.val < (stageCard b).ord) (forcingCode_equiv.symm p))

abbrev CutLocals (κ : Cardinal.{u}) :=
  LocalFamily (A := Active κ) (fun b => LocalIx b) (fun b => LocalIx b)
    (fun b => Order.succ (stageCard b))

noncomputable def extendTailLocal (a : κ.ord.ToType) (q : STail a) : CutLocals κ :=
  fun b => if hb : a.toOrd.val < (stageCard b).ord then q.localCondition ⟨b,hb⟩
    else zeroLocal b

theorem extendTailLocal_true (a : κ.ord.ToType) (q : STail a) (b : Active κ)
    (hb : a.toOrd.val < (stageCard b).ord) :
    extendTailLocal a q b = q.localCondition ⟨b,hb⟩ :=
  dite_eq_left hb

theorem extendTailLocal_false (a : κ.ord.ToType) (q : STail a) (b : Active κ)
    (hb : ¬ a.toOrd.val < (stageCard b).ord) :
    extendTailLocal a q b = zeroLocal b :=
  dite_eq_right hb

/-- Write one actual typed tail as a ground condition with exactly those
bits and empty earlier/boundary coordinates. This works even if the
boundary occurs in the ground active stage set. -/
noncomputable def extendStrictTail (a : κ.ord.ToType) (q : STail a) : GroundCondition κ where
  localCondition := extendTailLocal a q
  bounded δ hδ := by
    have hnone (b : Active κ) (hb : ¬ a.toOrd.val < (stageCard b).ord) :
        b ∉ activeSupport (extendTailLocal a q) := by
      rintro ⟨k,v,hv⟩
      change (extendTailLocal a q b).val k = some v at hv
      rw [extendTailLocal_false _ _ _ hb] at hv
      change (none : Option Bool) = some v at hv
      cases hv
    by_cases hδα : a.toOrd.val < δ
    · obtain ⟨β,hβ,hb⟩ := q.bounded δ ⟨hδ,hδα⟩
      refine ⟨β,hβ,?_⟩
      intro b hbs hbd
      have h : a.toOrd.val < (stageCard b).ord := by
        by_contra h
        exact hnone b h hbs
      obtain ⟨key,v,hkey⟩ := hbs
      change (extendTailLocal a q b).val key = some v at hkey
      rw [extendTailLocal_true _ _ _ h] at hkey
      let t : TailIndex (fun b : Active κ => (stageCard b).ord) a.toOrd.val := ⟨b,h⟩
      have hact : t ∈ activeSupport q.localCondition := ⟨key,v,hkey⟩
      exact hb (a := t) hact hbd
    · obtain ⟨d,hd,_,rfl⟩ := hδ
      refine ⟨0,hd.ord_pos,?_⟩
      intro b hbs hbd
      exact (hnone b (fun h => hδα (h.trans hbd)) hbs).elim

theorem extendStrictTail_local (a : κ.ord.ToType) (q : STail a) (b : Active κ)
    (hb : a.toOrd.val < (stageCard b).ord) :
    (extendStrictTail a q).localCondition b = q.localCondition ⟨b,hb⟩ :=
  extendTailLocal_true a q b hb

theorem extendStrictTail_local_low (a : κ.ord.ToType) (q : STail a) (b : Active κ)
    (hb : ¬ a.toOrd.val < (stageCard b).ord) :
    (extendStrictTail a q).localCondition b = zeroLocal b :=
  extendTailLocal_false a q b hb

theorem splitTail_extendStrictTail (a : κ.ord.ToType) (q : STail a) :
    splitTail (η := a.toOrd.val) (extendStrictTail a q) = q := by
  apply EastonCondition.ext
  funext b
  rw [splitTail_local,extendStrictTail_local a q b.val b.property]

theorem extendStrictTail_splitTail (a : κ.ord.ToType) (p : GroundCondition κ) :
    extendStrictTail a (splitTail (η := a.toOrd.val) p) =
      restrictWhere (fun b => a.toOrd.val < (stageCard b).ord) p := by
  apply EastonCondition.ext
  funext b
  by_cases hb : a.toOrd.val < (stageCard b).ord
  · rw [extendStrictTail_local _ _ _ hb,restrict_local_true _ p hb,splitTail_local]
  · apply Subtype.ext
    rw [extendStrictTail_local_low _ _ _ hb,restrict_local_false _ p hb]
    rfl

/-- The coordinate equivalence is now proved for the exact literal
projection range; hence no coordinate coding/bijection is supplied. -/
noncomputable def strictCoordinateEquiv (a : κ.ord.ToType) :
    STail a ≃ ↥(coordinateRange (forcingCode κ) strictRestriction a) :=
  Equiv.ofBijective
    (fun q => ⟨conditionCode (extendStrictTail a q), ZFSet.mem_range.2
      ⟨forcingCode_equiv (extendStrictTail a q), by
        rw [strictRestriction,forcingCode_equiv.symm_apply_apply,← extendStrictTail_splitTail,
          splitTail_extendStrictTail]⟩⟩)
    ⟨fun q r h => by
       have e := conditionCode_injective (congrArg Subtype.val h)
       exact (splitTail_extendStrictTail a q).symm.trans
         ((congrArg (splitTail (η := a.toOrd.val)) e).trans (splitTail_extendStrictTail a r)),
     fun x => by
       obtain ⟨p,hp⟩ := ZFSet.mem_range.1 x.property
       refine ⟨splitTail (η := a.toOrd.val) (forcingCode_equiv.symm p),Subtype.ext ?_⟩
       exact (congrArg conditionCode (extendStrictTail_splitTail a _)).trans hp⟩

theorem strictCoordinate_order (a : κ.ord.ToType) (p q : STail a) :
    p ≤ q ↔ (strictCoordinateEquiv a q).val ⊆ (strictCoordinateEquiv a p).val := by
  change Extends p q ↔ conditionCode (extendStrictTail a q) ⊆ conditionCode (extendStrictTail a p)
  rw [← extends_iff_code_subset]
  constructor
  · intro h b k v hv
    by_cases hb : a.toOrd.val < (stageCard b).ord
    · rw [extendStrictTail_local _ _ _ hb] at hv ⊢
      exact h ⟨b,hb⟩ hv
    · rw [extendStrictTail_local_low _ _ _ hb] at hv
      change (none : Option Bool) = some v at hv
      cases hv
  · intro h b k v hv
    have hh : ((extendStrictTail a q).localCondition b.val).val k = some v :=
      (extendStrictTail_local _ _ _ b.property).symm ▸ hv
    have hh' := h b.val hh
    rwa [extendStrictTail_local _ _ _ b.property] at hh'

#print axioms strictCoordinateEquiv
#print axioms strictCoordinate_order

end KaragilaYuan.GroundUltrapower.Actual.HighTailGlue
