import Grading

namespace Granular

attribute [local instance] Classical.propDecidable

theorem clearU_pattern {m : Nat} {s : Bits (m+3)} (h : patU s) :
    patL (clear s (middleBit m)) := by
  exact ⟨by rw [clear_other s (first_ne_middle m),h.1],
    clear_same _ _,by rw [clear_other s (third_ne_middle m),h.2.2]⟩

theorem set_clear_true {n : Nat} (s : Bits n) {i : Fin n} (h : s i=true) :
    setBit (clear s i) i true=s := by
  funext j
  by_cases hj : j=i
  · subst j; rw [set_same,h]
  · rw [set_other _ hj,clear_other _ hj]

theorem mixed_lower_valid (m : Nat) (R : List (Constraint (m+3))) (hR : OutsideMiddle m R)
    {s : Bits (m+3)} (hU : patU s) (h : WeightValid (mixedConstraints m R) s) :
    WeightValid (mixedConstraints m R) (clear s (middleBit m)) := by
  intro c hc
  rcases List.mem_cons.mp hc with he | hc
  · subst c
    apply (admissible_one _ _ _).mpr
    rw [clear_same]; simp
  rcases List.mem_cons.mp hc with he | hc
  · subst c
    apply (admissible_two _ _ _).mpr
    rw [clear_other _ (third_ne_middle m),hU.2.2]; simp
  · have hh := hR c hc
    have h' := h c (by simp [mixedConstraints,hc])
    unfold Admissible incident at *
    simpa only [clear_other s hh.1,clear_other s hh.2] using h'

theorem h_zero_implies_U_zero {K : Type} [Coeff K] (m : Nat) (R : List (Constraint (m+3)))
    (hR : OutsideMiddle m R) {x : ModuleVec K (Bits (m+3))}
    (hx : mixedH m R x=vzero) {s : Bits (m+3)} (hs : patU s)
    (hV : WeightValid (mixedConstraints m R) s) : x s=0 := by
  have he := congrFun hx (clear s (middleBit m))
  change (if patL (clear s (middleBit m)) ∧ WeightValid (mixedConstraints m R) (clear s (middleBit m))
    then x (setBit (clear s (middleBit m)) (middleBit m) true) else 0)=0 at he
  rw [ite_eq_left ⟨clearU_pattern hs,mixed_lower_valid m R hR hs hV⟩,set_clear_true s hs.2.1] at he
  exact he

theorem before_third_zero_L {m : Nat} (s : Bits (m+3)) (hs : patL s) :
    beforeCount s (thirdBit m)=0 := by
  apply countBeforeOn_zero
  intro i hi hlt
  change i.val<2 at hlt
  by_cases h : i.val=0
  · have he : i=firstBit m := Fin.ext h
    rw [he,hs.1]
  · have he : i=middleBit m := Fin.ext (by change i.val=1; omega)
    rw [he,hs.2.1]

theorem before_third_one_U {m : Nat} (s : Bits (m+3)) (hs : patU s) :
    beforeCount s (thirdBit m)=1 := by
  have h := before_clear s (middleBit m) (thirdBit m) hs.2.1
  rw [before_third_zero_L _ (clearU_pattern hs)] at h
  exact h

theorem sumK_two {K X : Type} [Coeff K] [DecidableEq X] (L : List X)
    (f : X → K) (hL : L.Nodup) {a b : X} (ha : a∈L) (hb : b∈L) (hne : a≠b)
    (h : ∀ c∈L, c≠a → c≠b → f c=0) : sumK f L=f a+f b := by
  let g := fun x => if x=a then f a else 0
  let j := fun x => if x=b then f b else 0
  have he : ∀ x∈L, f x=g x+j x := by
    intro x hx
    by_cases hxa : x=a
    · subst x
      simp [g,j,hne,Coeff.add_zero]
    · by_cases hxb : x=b
      · subst x
        simp [g,j,hxa,Coeff.zeroAdd]
      · simp [g,j,hxa,hxb,h x hx hxa hxb,Coeff.zeroAdd]
  have h1 : sumK g L=f a := by
    rw [sumK_single L g hL ha (fun x hx hne => by simp [g,hne])]
    simp [g]
  have h2 : sumK j L=f b := by
    rw [sumK_single L j hL hb (fun x hx hne => by simp [j,hne])]
    simp [j]
  rw [sumK_congr L he,sumK_add,h1,h2]

theorem clear_third_U_pattern {m : Nat} {s : Bits (m+3)} (hs : patU s) :
    patB (clear s (thirdBit m)) := by
  refine ⟨?_,?_,clear_same _ _⟩
  · rw [clear_other _ (by intro h; have hh := congrArg Fin.val h; change 0=2 at hh; omega),hs.1]
  · rw [clear_other _ (Ne.symm (third_ne_middle m)),hs.2.1]

theorem cube_U_formula {K : Type} [Coeff K] (m : Nat) (R : List (Constraint (m+3)))
    (hR : OutsideMiddle m R) {x : ModuleVec K (Bits (m+3))}
    (hx : mixedH m R x=vzero) {s : Bits (m+3)} (hs : patU s)
    (hV : WeightValid (mixedConstraints m R) s) :
    cubeD (WeightValid (mixedConstraints m R)) x s =
      Coeff.minus (x (clear s (middleBit m)))
        (if WeightValid (mixedConstraints m R) (clear s (thirdBit m))
          then x (clear s (thirdBit m)) else 0) := by
  unfold cubeD
  rw [sumK_two _ _ (List.nodup_finRange _) (List.mem_finRange (middleBit m))
    (List.mem_finRange (thirdBit m)) (Ne.symm (third_ne_middle m))]
  · have hL := mixed_lower_valid m R hR hs hV
    have h0 : beforeCount s (middleBit m)=0 := before_middle_zero s hs.1
    have h1 := before_third_one_U s hs
    unfold term
    rw [ite_eq_left ⟨hV,hs.2.1,hL⟩,h0,h1]
    by_cases hB : WeightValid (mixedConstraints m R) (clear s (thirdBit m))
    · simp [hs.2.2,hV,hB,signAct,Coeff.minus]
    · simp [hB,signAct,Coeff.minus_zero,Coeff.add_zero]
  · intro j hj hmid hthird
    by_cases hfirst : j=firstBit m
    · subst j; simp [term,hs.1]
    · unfold term
      split
      · rename_i hjV
        have hU : patU (clear s j) := by
          exact ⟨by rw [clear_other _ (Ne.symm hfirst),hs.1],
            by rw [clear_other _ (Ne.symm hmid),hs.2.1],
            by rw [clear_other _ (Ne.symm hthird),hs.2.2]⟩
        rw [h_zero_implies_U_zero m R hR hx hU hjV.2.2,sign_zero]
      · rfl

theorem Coeff.minus_eq_zero_iff {K : Type} [Coeff K] (a b : K) :
    Coeff.minus a b=0 ↔ a=b := by
  constructor
  · intro h
    have h' := congrArg (fun x => x+b) h
    unfold Coeff.minus at h'
    rw [Coeff.assoc,Coeff.comm (-b) b,Coeff.addNeg,Coeff.add_zero,Coeff.zeroAdd] at h'
    exact h'
  · rintro rfl; exact Coeff.minus_self _

theorem reduced_L_formula {K : Type} [Coeff K] (m : Nat) (R : List (Constraint (m+3)))
    (hR : OutsideMiddle m R) {x : ModuleVec K (Bits (m+3))}
    (hx : (mixedCancellation m R hR).Reduced x) {s : Bits (m+3)} (hs : patL s)
    (hV : WeightValid (mixedConstraints m R) s) :
    x s=(if WeightValid (mixedConstraints m R) (clear (setBit s (middleBit m) true) (thirdBit m))
      then x (clear (setBit s (middleBit m) true) (thirdBit m)) else 0) := by
  let u := setBit s (middleBit m) true
  have hu : patU u := by
    refine ⟨?_,set_same _ _ _,?_⟩
    · change setBit s (middleBit m) true (firstBit m)=false
      rw [set_other _ (first_ne_middle m),hs.1]
    · change setBit s (middleBit m) true (thirdBit m)=true
      rw [set_other _ (third_ne_middle m),hs.2.2]
  have huV := mixed_raise_valid m R hR hs hV
  have h1 : mixedH m R x=vzero := hx.1
  have h2 : mixedH m R (cubeD (WeightValid (mixedConstraints m R)) x)=vzero := hx.2
  have he := congrFun h2 s
  change (if patL s ∧ WeightValid (mixedConstraints m R) s then
    cubeD (WeightValid (mixedConstraints m R)) x u else 0)=0 at he
  rw [ite_eq_left ⟨hs,hV⟩,cube_U_formula m R hR h1 hu huV,clear_set_true s hs.2.1] at he
  exact (Coeff.minus_eq_zero_iff _ _).mp he

-- A reduced, supported vector is determined by the surviving A,B
-- coordinates. The paired U coordinates vanish and L are reconstructed
-- from B on the same exterior state, or zero if B is inadmissible.
theorem reduced_AB_injective {K : Type} [Coeff K] (m : Nat) (R : List (Constraint (m+3)))
    (hR : OutsideMiddle m R) {x y : ModuleVec K (Bits (m+3))}
    (hx : (mixedCancellation m R hR).Reduced x) (hy : (mixedCancellation m R hR).Reduced y)
    (hxS : Supported (WeightValid (mixedConstraints m R)) x)
    (hyS : Supported (WeightValid (mixedConstraints m R)) y)
    (hAB : ∀ s, (patA s ∨ patB s) → x s=y s) : x=y := by
  funext s
  by_cases hV : WeightValid (mixedConstraints m R) s
  · rcases local_patterns m R s hV with hL | hU | hB | hA
    · rw [reduced_L_formula m R hR hx hL hV,reduced_L_formula m R hR hy hL hV]
      split
      · apply hAB
        apply Or.inr
        apply clear_third_U_pattern
        exact ⟨by rw [set_other _ (first_ne_middle m),hL.1],
          set_same _ _ _,by rw [set_other _ (third_ne_middle m),hL.2.2]⟩
      · rfl
    · rw [h_zero_implies_U_zero m R hR hx.1 hU hV,h_zero_implies_U_zero m R hR hy.1 hU hV]
    · exact hAB s (Or.inr hB)
    · exact hAB s (Or.inl hA)
  · rw [hxS s hV,hyS s hV]

#print axioms reduced_L_formula
#print axioms reduced_AB_injective
end Granular
