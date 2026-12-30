import LowerPair
import CycleConcentration

namespace Granular
attribute [local instance] Classical.propDecidable

def FixedFirst {n : Nat} (b : Bool) (P : Bits n→Prop) (s : Bits (n+1)) : Prop :=
  s (zeroIndex n)=b ∧ P (dropFirst s)

theorem fixed_slice_same {n : Nat} (b : Bool) (P : Bits n→Prop) :
    sliceP (FixedFirst b P) b=P := by
  funext s
  apply propext
  unfold sliceP FixedFirst
  rw [prepend_zero,drop_prepend]
  simp

theorem fixed_opposite_empty {n : Nat} {b c : Bool} (h : c≠b) (P : Bits n→Prop) :
    ∀ s, ¬sliceP (FixedFirst b P) c s := by
  intro s hs
  exact h (by have hh := hs.1; rwa [prepend_zero] at hh)

theorem fixed_first_concentration {K : Type} [Coeff K] {n : Nat}
    (b : Bool) (P : Bits n→Prop) (h : Concentrated K P) :
    Concentrated K (FixedFirst b P) := by
  obtain ⟨j,hj⟩ := h
  refine ⟨j+bitNat b,?_⟩
  intro d hd x hx hg hc
  cases b with
  | false =>
    have he0 : sliceP (FixedFirst false P) false=P := fixed_slice_same _ _
    have hS : Supported P (sliceVec x false) := by rw [←he0]; exact slice_supported hx false
    have hC : cubeD P (sliceVec x false)=vzero := by rw [←he0,←slice_diff_false,hc]; rfl
    obtain ⟨z,hz,hzd⟩ := hj d (by simpa [bitNat] using hd) _ hS (slice_grade hg) hC
    have hz' : Supported (sliceP (FixedFirst false P) false) z := by rwa [he0]
    let w := liftSlice false z
    have hw := liftSlice_supported hz'
    refine ⟨w,hw,slices_inj ?_ ?_⟩
    · rw [slice_diff_false]
      change cubeD (sliceP (FixedFirst false P) false) (sliceVec (liftSlice false z) false)=_
      rw [slice_lift_same,he0,hzd]
    · funext s
      have hn := fixed_opposite_empty (by decide : true≠false) P s
      exact (d_supported _ w _ hn).trans (hx _ hn).symm
  | true =>
    have he1 : sliceP (FixedFirst true P) true=P := fixed_slice_same _ _
    by_cases hd0 : d=0
    · subst d
      have hx0 : x=vzero := by
        funext s
        by_cases hs : FixedFirst true P s
        · have he := prepend_drop s
          rw [hs.1] at he
          have hdeg := prepend_degree true (dropFirst s)
          rw [he] at hdeg
          simp [bitNat] at hdeg
          exact hg s (by omega)
        · exact hx s hs
      exact ⟨vzero,by intro s hs; rfl,by rw [hx0]; exact (cubeLinear _).mapZero⟩
    · let e := d-1
      have hde : d=e+1 := by omega
      have hej : e≠j := by simp [bitNat] at hd; omega
      have hS : Supported P (sliceVec x true) := by rw [←he1]; exact slice_supported hx true
      have hx0 : sliceVec x false=vzero := by
        funext s; exact hx _ (fixed_opposite_empty (by decide : false≠true) P s)
      have hC : cubeD P (sliceVec x true)=vzero := by
        have hh := slice_diff_true_zero (FixedFirst true P) hx0
        rw [hc,he1] at hh
        have he := congrArg vneg hh
        rw [vneg_neg] at he
        exact he.symm.trans (by funext s; exact Coeff.negZero)
      have hg' : Homogeneous (e+1) x := hde ▸ hg
      obtain ⟨z,hz,hzd⟩ := hj e hej _ hS (slice_true_grade hg') hC
      have hz' : Supported (sliceP (FixedFirst true P) true) (vneg z) := by
        rw [he1]
        intro s hs; simp [vneg,hz s hs,Coeff.negZero]
      let w := liftSlice true (vneg z)
      have hw := liftSlice_supported hz'
      have hw0 : sliceVec w false=vzero := slice_lift_other (by decide : false≠true) _
      refine ⟨w,hw,slices_inj ?_ ?_⟩
      · rw [slice_diff_false,hw0,hx0]
        exact (cubeLinear _).mapZero
      · rw [slice_diff_true_zero _ hw0]
        change vneg (cubeD (sliceP (FixedFirst true P) true) (sliceVec (liftSlice true (vneg z)) true))=_
        rw [slice_lift_same,he1]
        change vneg ((cubeLinear P : MapLin K _ _) (vneg z))=_
        rw [MapLin.mapNeg,vneg_neg]
        exact hzd

theorem empty_pred_concentrated {K : Type} [Coeff K] {n : Nat} {P : Bits n→Prop}
    (h : ∀ s, ¬P s) : Concentrated K P := by
  refine ⟨0,fun d hd x hx hg hc => ?_⟩
  have he : x=vzero := by funext s; exact hx s (h s)
  exact ⟨vzero,by intro s hs; rfl,by rw [he]; exact (cubeLinear _).mapZero⟩

#print axioms fixed_first_concentration
end Granular
