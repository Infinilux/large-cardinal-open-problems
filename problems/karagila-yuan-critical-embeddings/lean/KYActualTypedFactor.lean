import KYActualTopCodes

/-! The actual lifted factorization in universe u, via the already
proved exact head and high-tail codes. This is the typed product used
by symmetric forcing; it has the literal empty tail. -/
namespace KaragilaYuan.GroundUltrapower.Actual.PosetPresentation

open Cardinal Filter
open KaragilaYuan.GroundUltrapower GroundConditions LiftedFactorization
open scoped Classical

universe u
variable {κ : Cardinal.{u}} (U : Ultrafilter κ.ord.ToType)
  (hκ : ℵ₀ < κ) (hc : CompleteBelow U κ)

abbrev TypedHigh := {p : ConditionGerm U // GermIsHigh U p}

noncomputable def typedHighTop : TypedHigh U :=
  ⟨liftedTop U,by
    rw [GermIsHigh,liftedTop,Germ.const,Germ.liftRel_coe]
    exact Filter.Eventually.of_forall (fun _ x hx _ ↦ ZFSet.notMem_empty x (sourceTop_code ▸ hx))⟩

theorem typedHighTop_greatest (p : TypedHigh U) : p ≤ typedHighTop U :=
  liftedTop_greatest U p.1

/-- Actual typed relabeling of the high×head pair into a lifted condition,
with the high factor represented by genuine condition germs. -/
noncomputable def typedFactor
    (tails : ContainsTails U) (normal : PressingDown U)
    (nonnull : ∀ i : κ.ord.ToType, ({i} : Set κ.ord.ToType) ∉ (U : Filter κ.ord.ToType))
    (i₀ : κ.ord.ToType) :
    (GroundCondition κ × TypedHigh U) ≃o ConditionGerm U :=
  ((OrderIso.refl (GroundCondition κ)).prodCongr (germHighOrderIso U hκ hc tails normal i₀)).trans
    ((splitOrderIso U hκ hc tails normal nonnull i₀).symm.trans (germOrderIso U hκ hc).symm)

theorem typedFactor_code
    (tails : ContainsTails U) (normal : PressingDown U)
    (nonnull : ∀ i : κ.ord.ToType, ({i} : Set κ.ord.ToType) ∉ (U : Filter κ.ord.ToType))
    (i₀ : κ.ord.ToType) (p : GroundCondition κ) (t : TypedHigh U) :
    liftedConditionCode U hκ hc (typedFactor U hκ hc tails normal nonnull i₀ (p,t)) =
      conditionCode p ∪ liftedConditionCode U hκ hc t.1 := by
  let hi := germHighOrderIso U hκ hc tails normal i₀
  let split := splitOrderIso U hκ hc tails normal nonnull i₀
  let e := germOrderIso U hκ hc
  have he : e (typedFactor U hκ hc tails normal nonnull i₀ (p,t)) = split.symm (p,hi t) :=
    e.apply_symm_apply _
  change (e (typedFactor U hκ hc tails normal nonnull i₀ (p,t))).1 = _
  rw [he]
  exact splitOrderIso_symm_value U hκ hc tails normal nonnull i₀ p (hi t)

/-- Ground p is paired with the fixed actual tail top, not an
existentially chosen tail condition. -/
theorem typedFactor_ground_top
    (tails : ContainsTails U) (normal : PressingDown U)
    (nonnull : ∀ i : κ.ord.ToType, ({i} : Set κ.ord.ToType) ∉ (U : Filter κ.ord.ToType))
    (i₀ : κ.ord.ToType) (p : GroundCondition κ) :
    typedFactor U hκ hc tails normal nonnull i₀ (p,typedHighTop U) = Germ.const p := by
  apply liftedConditionCode_injective U hκ hc
  rw [typedFactor_code,j_condition_code_literal U hκ hc nonnull p]
  have ht : liftedConditionCode U hκ hc (typedHighTop U).1 = ∅ :=
    liftedTop_code U hκ hc nonnull
  rw [ht]
  ext x
  simp [ZFSet.mem_union]

#print axioms typedFactor_code
#print axioms typedFactor_ground_top

end KaragilaYuan.GroundUltrapower.Actual.PosetPresentation
