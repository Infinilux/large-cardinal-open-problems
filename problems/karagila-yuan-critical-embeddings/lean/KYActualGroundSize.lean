import KYActualGroundConditionCodes

/-! Ground condition rank < κ gives exactly the cardinal upper bound
used in the collapsed model dense-set count. -/
namespace KaragilaYuan.GroundUltrapower.Actual.GroundConditions

open Cardinal Ordinal Set
open scoped Classical
universe u

variable {κ : Cardinal.{u}}

theorem forcingCode_card_le (hκ : κ.IsInaccessible) :
    (forcingCode κ).card ≤ κ := by
  have hsub : forcingCode κ ⊆ ZFSet.vonNeumann κ.ord := by
    intro p hp
    obtain ⟨q,rfl⟩ := ZFSet.mem_range.1 hp
    exact ZFSet.mem_vonNeumann.2 (conditionCode_rank_lt hκ q)
  exact (ZFSet.card_mono hsub).trans (by rw [ZFSet.card_vonNeumann,hκ.preBeth_ord])

noncomputable def forcingCode_equiv : GroundCondition κ ≃ ↥(forcingCode κ) :=
  Equiv.ofBijective
    (fun p => ⟨conditionCode p,ZFSet.mem_range.2 ⟨p,rfl⟩⟩)
    ⟨fun _ _ h => conditionCode_injective (congrArg Subtype.val h),
      fun ⟨p,hp⟩ => by
        obtain ⟨q,hq⟩ := ZFSet.mem_range.1 hp
        exact ⟨q,Subtype.ext hq⟩⟩

theorem groundCondition_card_le (hκ : κ.IsInaccessible) :
    Cardinal.mk (GroundCondition κ) ≤ κ := by
  exact (Cardinal.mk_congr
    (forcingCode_equiv.trans (equivShrink.{u} (↥(forcingCode κ))))).trans_le
    (forcingCode_card_le hκ)

#print axioms forcingCode_card_le
#print axioms groundCondition_card_le

end KaragilaYuan.GroundUltrapower.Actual.GroundConditions
