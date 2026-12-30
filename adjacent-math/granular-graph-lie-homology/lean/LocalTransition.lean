import CollapseDifferential

namespace Granular

attribute [local instance] Classical.propDecidable

theorem set_true_self {m : Nat} (s : Bits m) {i : Fin m} (hs : s i=true) :
    setBit s i true=s := by
  funext j; by_cases h : j=i
  · subst j; rw [set_same,hs]
  · rw [set_other _ h]

theorem set_false_clear {m : Nat} (s : Bits m) (i : Fin m) : setBit s i false=clear s i := rfl

theorem first_before_zero {m : Nat} (s : Bits (m+3)) : beforeCount s (firstBit m)=0 := by
  apply countBeforeOn_zero
  intro i hi hlt
  change i.val<0 at hlt
  omega

theorem A_first_L {m : Nat} (s : Bits (m+1)) (hs : s (smallZero m)=true) :
    patL (clear (expandBits s) (firstBit m)) := by
  refine ⟨clear_same _ _,?_,?_⟩
  · rw [clear_other _ (Ne.symm (first_ne_middle m)),expand_middle,hs]; rfl
  · have hn : thirdBit m≠firstBit m := by intro h; have he := congrArg Fin.val h; change 2=0 at he; omega
    rw [clear_other _ hn,expand_third,hs]

theorem A_first_valid {m : Nat} {R : List (Constraint (m+3))} (hR : OutsideMiddle m R)
    {s : Bits (m+1)} (hs : s (smallZero m)=true)
    (hA : WeightValid (R.map collapseConstraint) s)
    (hB : WeightValid (R.map collapseConstraint) (clear s (smallZero m))) :
    WeightValid (mixedConstraints m R) (clear (expandBits s) (firstBit m)) := by
  have hU := mixed_between_valid R hR (s := s)
    (by rwa [set_false_clear]) (by rwa [set_true_self s hs])
  let u := setBit (expandBits (setBit s (smallZero m) false)) (thirdBit m) true
  have huV : WeightValid (mixedConstraints m R) u := hU
  have he : u=setBit (clear (expandBits s) (firstBit m)) (middleBit m) true := by
    funext i
    by_cases h1 : i=firstBit m
    · subst i
      have hn : firstBit m≠thirdBit m := by intro h; have hh:=congrArg Fin.val h; change 0=2 at hh; omega
      rw [show u (firstBit m)=false by simp [u,set_other _ hn,expand_first,set_same],set_other _ (first_ne_middle m),clear_same]
    · by_cases h2 : i=middleBit m
      · subst i; simp [u,set_other _ (Ne.symm (third_ne_middle m)),expand_middle,set_same]
      · by_cases h3 : i=thirdBit m
        · subst i; simp [u,set_same,set_other _ (third_ne_middle m),clear_other _ h1,expand_third,hs]
        · unfold u
          rw [set_other _ h3,set_other _ h2,clear_other _ h1]
          simp only [expandBits,ite_eq_right h2]
          have hn : collapseIndex i≠smallZero m := by
            have hi : 2<i.val := by
              have a : i.val≠0 := fun h => h1 (Fin.ext h)
              have b : i.val≠1 := fun h => h2 (Fin.ext h)
              have c : i.val≠2 := fun h => h3 (Fin.ext h)
              omega
            unfold collapseIndex
            rw [dite_eq_right (by omega : ¬i.val≤2)]
            intro h
            have hh := congrArg Fin.val h
            change i.val-2=0 at hh; omega
          rw [set_other _ hn]
  have hu : patU u := by
    rw [he]
    have hL := A_first_L s hs
    exact ⟨by rw [set_other _ (first_ne_middle m),hL.1],set_same _ _ _,
      by rw [set_other _ (third_ne_middle m),hL.2.2]⟩
  have hl := mixed_lower_valid m R hR hu huV
  rwa [he,clear_set_true _ (A_first_L s hs).2.1] at hl

theorem first_term_reduced {K : Type} [Coeff K] (m : Nat) (R : List (Constraint (m+3)))
    (hR : OutsideMiddle m R) {x : ModuleVec K (Bits (m+3))}
    (hx : (mixedCancellation m R hR).Reduced x) (s : Bits (m+1)) :
    term (WeightValid (mixedConstraints m R)) x (expandBits s) (firstBit m)=
      term (WeightValid (R.map collapseConstraint)) (pullReduced x) s (smallZero m) := by
  unfold term
  rw [expand_first,first_before_zero]
  have hzero : beforeCount s (smallZero m)=0 := by
    apply countBeforeOn_zero
    intro i hi hh
    change i.val<0 at hh; omega
  rw [hzero]
  by_cases hA : WeightValid (R.map collapseConstraint) s
  · have hV := (collapse_valid R hR s).mpr hA
    by_cases hs : s (smallZero m)=true
    · by_cases hB : WeightValid (R.map collapseConstraint) (clear s (smallZero m))
      · have hL := A_first_valid hR hs hA hB
        rw [ite_eq_left ⟨hV,hs,hL⟩,ite_eq_left ⟨hA,hs,hB⟩,
          reduced_L_formula m R hR hx (A_first_L s hs) hL,local_clear_to_B s hs]
        simp [collapse_valid R hR,hB,signAct,pullReduced]
      · have hBg : ¬(WeightValid (R.map collapseConstraint) s ∧ s (smallZero m)=true ∧ WeightValid (R.map collapseConstraint) (clear s (smallZero m))) := fun h => hB h.2.2
        rw [ite_eq_right hBg]
        by_cases hL : WeightValid (mixedConstraints m R) (clear (expandBits s) (firstBit m))
        · rw [ite_eq_left ⟨hV,hs,hL⟩,reduced_L_formula m R hR hx (A_first_L s hs) hL,
            local_clear_to_B s hs]
          simp [collapse_valid R hR,hB,signAct]
        · have hLg : ¬(WeightValid (mixedConstraints m R) (expandBits s) ∧ s (smallZero m)=true ∧ WeightValid (mixedConstraints m R) (clear (expandBits s) (firstBit m))) := fun h => hL h.2.2
          rw [ite_eq_right hLg]
    · simp [hs]
  · have hn : ¬WeightValid (mixedConstraints m R) (expandBits s) := fun h => hA ((collapse_valid R hR s).mp h)
    simp [hA,hn]

#print axioms first_term_reduced
end Granular
