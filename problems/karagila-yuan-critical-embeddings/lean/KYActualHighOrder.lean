import KYActualHighProjection
import KYActualLiftedFactorization
import KYMahloReflection

namespace KaragilaYuan.GroundUltrapower.Actual.HighTailGlue
open Filter Cardinal Ordinal Set
open KaragilaYuan.GroundUltrapower
open GroundConditions GroundConditionCut KYEastonCohen
open scoped Classical
set_option maxHeartbeats 250000
universe u
variable {κ : Cardinal.{u}} (V : Ultrafilter κ.ord.ToType)
variable (hκ : ℵ₀ < κ) (hc : CompleteBelow V κ)

section HighOrder

open LiftedFactorization
open KaragilaYuan.MahloReflection

abbrev NativeTail := TailCarrier V hκ hc (forcingCode κ) strictRestriction

noncomputable def tailDefault (a : κ.ord.ToType) : STail a :=
  splitTail (η := a.toOrd.val) (zeroGround (κ := κ))

@[instance_reducible] noncomputable def nativeOrder : Preorder (NativeTail V hκ hc) :=
  codedTailPreorder V hκ hc strictCoordinateEquiv tailDefault

theorem extendStrictTail_isHigh (q : ∀ a : κ.ord.ToType, STail a) :
    GermIsHigh V (Germ.ofFun (fun a => extendStrictTail a (q a))) := by
  rw [GermIsHigh,Germ.liftRel_coe]
  refine Eventually.of_forall (fun a x hx hlow => ?_)
  obtain ⟨b,n,i,d,v,hbit,rfl⟩ := mem_conditionCode.1 hx
  have hlt := (stageBelow_tuple a.toOrd.val b n i d v).1 hlow
  have hab := not_lt_of_ge hlt.le
  rw [extendStrictTail_local_low _ _ _ hab] at hbit
  change (none : Option Bool) = some v at hbit
  cases hbit

include hκ hc in
theorem strictRestriction_agrees_high (hnorm : PressingDown V)
    (hn : ∀ i : κ.ord.ToType, ({i} : Set κ.ord.ToType) ∉ (V : Filter κ.ord.ToType))
    (p : κ.ord.ToType → GroundCondition κ) :
    ∀ᶠ a in (V : Filter κ.ord.ToType),
      extendStrictTail a (splitTail (η := a.toOrd.val) (p a)) = atOrAbove a.toOrd.val (p a) := by
  filter_upwards [eventually_avoids_active_ord V hκ hc hn hnorm] with a ha
  rw [extendStrictTail_splitTail,atOrAbove]
  have eqPred : (fun b : Active κ => a.toOrd.val < (stageCard b).ord) =
      (fun b : Active κ => ¬ (stageCard b).ord < a.toOrd.val) := by
    funext b
    apply propext
    refine ⟨fun h => not_lt_of_ge h.le,fun h => lt_of_le_of_ne (le_of_not_gt h) ?_⟩
    exact ha (stageCard b) (stageCard_mem b)
  exact congrArg (fun pred => restrictWhere pred (p a)) eqPred

theorem nativeTail_eq_high_on_val (tails : ContainsTails V) (normal : PressingDown V)
    (i₀ : κ.ord.ToType) (x : NativeTail V hκ hc) :
    ((germHighOrderIso V hκ hc tails normal i₀)
      ⟨Germ.ofFun (fun a => extendStrictTail a
        (decodedTail V hκ hc strictCoordinateEquiv tailDefault x a)),
        extendStrictTail_isHigh V _⟩).val = x.val := by
  change groundCollapse V hκ hc
    (Germ.ofFun (fun a => conditionCode (extendStrictTail a
      (decodedTail V hκ hc strictCoordinateEquiv tailDefault x a)))) = x.val
  exact congrArg Subtype.val (encoded_decodedTail V hκ hc strictCoordinateEquiv tailDefault x)

theorem strictCoordinate_germ_order (q r : ∀ a : κ.ord.ToType, STail a) :
    (Germ.ofFun (fun a => extendStrictTail a (q a)) : ConditionGerm V) ≤
      Germ.ofFun (fun a => extendStrictTail a (r a)) ↔
      ∀ᶠ a in (V : Filter κ.ord.ToType), q a ≤ r a := by
  rw [Germ.coe_le]
  exact Filter.eventually_congr (Eventually.of_forall (fun a =>
    extends_iff_code_subset.trans (strictCoordinate_order a (q a) (r a)).symm))

include hκ hc in
theorem high_germ_normalized (normal : PressingDown V)
    (hn : ∀ i : κ.ord.ToType, ({i} : Set κ.ord.ToType) ∉ (V : Filter κ.ord.ToType))
    (p : κ.ord.ToType → GroundCondition κ) (hp : GermIsHigh V (Germ.ofFun p)) :
    (Germ.ofFun (fun a => extendStrictTail a (splitTail (η := a.toOrd.val) (p a))) :
      ConditionGerm V) = Germ.ofFun p := by
  rw [GermIsHigh,Germ.liftRel_coe] at hp
  apply Germ.coe_eq.2
  filter_upwards [hp,strictRestriction_agrees_high V hκ hc normal hn p] with a ha hh
  rw [hh]
  apply conditionCode_injective
  rw [code_atOrAbove_eq_sep]
  ext z
  exact ZFSet.mem_sep.trans ⟨And.left,fun hz => ⟨hz,ha z hz⟩⟩

/-- Match the literal high factor of splitOrderIso itself. This is an
order isomorphism with the whole collapsed carrier, not a suborder or
a new independent presentation. -/
noncomputable def nativeHighOrderIso (tails : ContainsTails V) (normal : PressingDown V)
    (hn : ∀ i : κ.ord.ToType, ({i} : Set κ.ord.ToType) ∉ (V : Filter κ.ord.ToType))
    (i₀ : κ.ord.ToType) :
    @OrderIso (NativeTail V hκ hc) (LiftedHighOrder V hκ hc)
      (nativeOrder V hκ hc).toLE (by infer_instance) := by
  let e := germHighOrderIso V hκ hc tails normal i₀
  let seq (x : NativeTail V hκ hc) := decodedTail V hκ hc strictCoordinateEquiv tailDefault x
  let code (x : NativeTail V hκ hc) : {g : ConditionGerm V // GermIsHigh V g} :=
    ⟨Germ.ofFun (fun a => extendStrictTail a (seq x a)),extendStrictTail_isHigh V _⟩
  let map (x : NativeTail V hκ hc) := e (code x)
  have map_eq (x : NativeTail V hκ hc) : (map x).val = x.val :=
    nativeTail_eq_high_on_val V hκ hc tails normal i₀ x
  refine ⟨Equiv.ofBijective map ⟨fun x y h => Subtype.ext
      ((map_eq x).symm.trans ((congrArg (fun r : LiftedHighOrder V hκ hc => r.val) h).trans (map_eq y))),
    fun y => ?_⟩,?_⟩
  · let g := e.symm y
    have existsP : ∃ p : κ.ord.ToType → GroundCondition κ,
        (Germ.ofFun p : ConditionGerm V) = g.val :=
      Germ.inductionOn g.val (fun p => ⟨p,rfl⟩)
    obtain ⟨p,he⟩ := existsP
    have hh : GermIsHigh V (Germ.ofFun p) := he.symm ▸ g.property
    let q (a : κ.ord.ToType) : STail a := splitTail (η := a.toOrd.val) (p a)
    let x := encodedTail V hκ hc strictCoordinateEquiv q
    refine ⟨x,?_⟩
    have h₁ : (map x).val = groundCollapse V hκ hc
        (Germ.ofFun (fun a => conditionCode (extendStrictTail a (q a)))) := map_eq x
    have h₂ : groundCollapse V hκ hc
        (Germ.ofFun (fun a => conditionCode (extendStrictTail a (q a)))) = y.val := by
      have hclass : (Germ.ofFun (fun a => extendStrictTail a (q a)) : ConditionGerm V) = g.val :=
        (high_germ_normalized V hκ hc normal hn p hh).trans he
      change (e ⟨Germ.ofFun (fun a => extendStrictTail a (q a)),extendStrictTail_isHigh V q⟩).val = _
      rw [show (⟨Germ.ofFun (fun a => extendStrictTail a (q a)),extendStrictTail_isHigh V q⟩ :
        {g : ConditionGerm V // GermIsHigh V g}) = g from Subtype.ext hclass,
        e.apply_symm_apply]
    exact Subtype.ext (h₁.trans h₂)
  · intro x y
    change e (code x) ≤ e (code y) ↔ _
    rw [e.le_iff_le]
    change ((Germ.ofFun (fun a => extendStrictTail a (seq x a)) : ConditionGerm V) ≤
        Germ.ofFun (fun a => extendStrictTail a (seq y a))) ↔
      ∀ᶠ a in (V : Filter κ.ord.ToType), seq x a ≤ seq y a
    exact strictCoordinate_germ_order V (seq x) (seq y)

theorem nativeHighOrderIso_val (tails : ContainsTails V) (normal : PressingDown V)
    (hn : ∀ i : κ.ord.ToType, ({i} : Set κ.ord.ToType) ∉ (V : Filter κ.ord.ToType))
    (i₀ : κ.ord.ToType) (x : NativeTail V hκ hc) :
    (nativeHighOrderIso V hκ hc tails normal hn i₀ x).val = x.val :=
  nativeTail_eq_high_on_val V hκ hc tails normal i₀ x

end HighOrder

#print axioms nativeHighOrderIso

end KaragilaYuan.GroundUltrapower.Actual.HighTailGlue
