import KYActualHighOrder

namespace KaragilaYuan.GroundUltrapower.Actual.HighTailGlue
open Filter Cardinal Ordinal Set
open KaragilaYuan.GroundUltrapower
open GroundConditions GroundConditionCut KYEastonCohen
open scoped Classical
universe u
variable {κ : Cardinal.{u}} (V : Ultrafilter κ.ord.ToType)
variable (hκ : ℵ₀ < κ) (hc : CompleteBelow V κ)

section Generic

open LiftedFactorization KYGroundModel.BoundedUltrapower
open KaragilaYuan.Tail (DenseBelow IsForcingFilter)
open KaragilaYuan.NormalMeasureMahlo (inaccessible_of_complete_nonprincipal)

theorem actualHigh_generic (normal : PressingDown V)
    (hn : ∀ i : κ.ord.ToType, ({i} : Set κ.ord.ToType) ∉ (V : Filter κ.ord.ToType))
    (hGCH : (2 : Cardinal.{u}) ^ κ = Order.succ κ) (p₀ : LiftedHighOrder V hκ hc) :
    ∃ F : Set (LiftedHighOrder V hκ hc), IsForcingFilter F ∧ p₀ ∈ F ∧
      ∀ D : ZFSet.{u}, D ∈ Set.range (groundCollapse V hκ hc) →
        (∀ z ∈ D, z ∈ liftedP V hκ hc ∧ ∀ x ∈ z, ¬ StageBelow κ.ord.toZFSet x) →
        DenseBelow p₀ {p : LiftedHighOrder V hκ hc | p.val ∈ D} →
        (F ∩ {p : LiftedHighOrder V hκ hc | p.val ∈ D}).Nonempty := by
  let _ : Preorder (NativeTail V hκ hc) := nativeOrder V hκ hc
  let _ : LE (NativeTail V hκ hc) := (nativeOrder V hκ hc).toLE
  let tails := containsTails_of_completeBelow hκ.le V hc hn
  let i₀ := Ordinal.ToType.mk (⟨0,Cardinal.ord_pos.2 (aleph0_pos.trans hκ)⟩ : Set.Iio κ.ord)
  let e := nativeHighOrderIso V hκ hc tails normal hn i₀
  let p := e.symm p₀
  have hinacc := inaccessible_of_complete_nonprincipal V hκ hc hn
  have hSize : Cardinal.mk (Shrink.{u} ↥(forcingCode κ)) ≤ κ := forcingCode_card_le hinacc
  have hr (δ : Ordinal.{u}) (hd : δ ∈ regularCutoffsThrough κ) :
      ∃ d : Cardinal.{u}, d.IsRegular ∧ δ = d.ord := by
    obtain ⟨d,hr,_,h⟩ := hd
    exact ⟨d,hr,h⟩
  have hh (b : Active κ) : ℵ₀ < stageCard b := (stageCard_mem b).2.1.aleph0_lt
  obtain ⟨F,hF,hFp,hmeet⟩ := codedEastonTail_generic
    (V := V) (hκ := hκ) (hcomp := hc) (height := stageCard (κ := κ))
    (cutoffs := regularCutoffsThrough κ) (code := strictCoordinateEquiv) (fallback := tailDefault)
    hSize hGCH normal hn hh hr p
  let F' : Set (LiftedHighOrder V hκ hc) := {q | e.symm q ∈ F}
  refine ⟨F',⟨⟨p₀,hFp⟩,?_,?_⟩,hFp,?_⟩
  · intro x y hx hxy
    exact hF.upward hx (e.symm.monotone hxy)
  · intro x y hx hy
    obtain ⟨r,hrf,hrx,hry⟩ := hF.directed hx hy
    refine ⟨e r,?_ ,?_ ,?_⟩
    · change e.symm (e r) ∈ F
      rwa [e.symm_apply_apply]
    · have h := e.monotone hrx
      rwa [e.apply_symm_apply] at h
    · have h := e.monotone hry
      rwa [e.apply_symm_apply] at h
  · intro D hD hdom hd
    have hSub : D ⊆ (liftedTail V hκ hc (forcingCode κ) strictRestriction).val := by
      intro z hz
      let y : LiftedHighOrder V hκ hc := ⟨z,hdom z hz⟩
      let x : NativeTail V hκ hc := e.symm y
      have hex : (e x).val = x.val := nativeHighOrderIso_val V hκ hc tails normal hn i₀ x
      have hv : x.val = z := hex.symm.trans (congrArg
        (fun y : LiftedHighOrder V hκ hc => y.val) (e.apply_symm_apply y))
      exact hv ▸ x.property
    have hDenseNative : DenseBelow p {z : NativeTail V hκ hc | z.val ∈ D} := by
      intro x hx
      have hxp : e x ≤ p₀ := by
        have h := e.monotone hx
        rwa [e.apply_symm_apply] at h
      obtain ⟨y,hy,hyx⟩ := hd (e x) hxp
      refine ⟨e.symm y,?_,?_⟩
      · have hv := nativeHighOrderIso_val V hκ hc tails normal hn i₀ (e.symm y)
        rw [show e (e.symm y) = y from e.apply_symm_apply y] at hv
        change (e.symm y).val ∈ D
        exact hv ▸ (show y.val ∈ D from hy)
      · have he := e.symm.monotone hyx
        rwa [e.symm_apply_apply] at he
    let d : ActualDense (V := V) (hκ := hκ) (hcomp := hc)
        (forcingCode κ) strictRestriction (Equiv.refl (NativeTail V hκ hc)) p :=
      ⟨⟨D,hD,hSub⟩,hDenseNative⟩
    obtain ⟨x,hxF,hxD⟩ := hmeet d
    refine ⟨e x,?_,?_⟩
    · change e.symm (e x) ∈ F
      rwa [e.symm_apply_apply]
    · have hx := nativeHighOrderIso_val V hκ hc tails normal hn i₀ x
      change (e x).val ∈ D
      exact hx.symm ▸ hxD

end Generic

#print axioms actualHigh_generic

end KaragilaYuan.GroundUltrapower.Actual.HighTailGlue
