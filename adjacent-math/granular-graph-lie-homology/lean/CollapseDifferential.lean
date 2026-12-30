import CollapseDegree

namespace Granular

attribute [local instance] Classical.propDecidable

def pullReduced {K : Type} [Coeff K] {m : Nat} (x : ModuleVec K (Bits (m+3))) :
    ModuleVec K (Bits (m+1)) := fun s => x (expandBits s)

-- Every exterior addition differs from the shorter cube's addition
-- by exactly one exterior sign, as in the paper.
theorem exterior_term {K : Type} [Coeff K] (m : Nat) (R : List (Constraint (m+3)))
    (hR : OutsideMiddle m R) (x : ModuleVec K (Bits (m+3)))
    (s : Bits (m+1)) (i : Fin m) :
    term (WeightValid (mixedConstraints m R)) x (expandBits s) (oldExt i)=
      -(term (WeightValid (R.map collapseConstraint)) (pullReduced x) s (newExt i)) := by
  unfold term
  rw [expand_ext,clear_expand_ext,before_expand_ext]
  have he : (WeightValid (mixedConstraints m R) (expandBits s) ∧
    s (newExt i)=true ∧ WeightValid (mixedConstraints m R) (expandBits (clear s (newExt i)))) ↔
    (WeightValid (R.map collapseConstraint) s ∧ s (newExt i)=true ∧
      WeightValid (R.map collapseConstraint) (clear s (newExt i))) := by
    simp [collapse_valid R hR]
  by_cases h : WeightValid (R.map collapseConstraint) s ∧ s (newExt i)=true ∧
      WeightValid (R.map collapseConstraint) (clear s (newExt i))
  · rw [ite_eq_left h,ite_eq_left (he.mpr h),sign_flip]; rfl
  · rw [ite_eq_right h,ite_eq_right (fun hh => h (he.mp hh)),Coeff.negZero]

theorem sumK_map {K X Y : Type} [Coeff K] (L : List X) (g : X → Y) (f : Y → K) :
    sumK f (L.map g)=sumK (fun x => f (g x)) L := by
  induction L with
  | nil => rfl
  | cons a L ih => simp only [List.map_cons,sumK,ih]

theorem middle_term_zero {K : Type} [Coeff K] (m : Nat) (R : List (Constraint (m+3)))
    (x : ModuleVec K (Bits (m+3))) (s : Bits (m+1)) :
    term (WeightValid (mixedConstraints m R)) x (expandBits s) (middleBit m)=0 := by
  unfold term
  split
  · rename_i h
    have hmid := h.2.1
    rw [expand_middle] at hmid
    have hz : s (smallZero m)=false := by cases he : s (smallZero m) <;> simp_all
    have hV := h.2.2
    have h2 := (admissible_two (middleBit m) (thirdBit m) _).mp
      (hV ⟨middleBit m,thirdBit m,2⟩ (by simp [mixedConstraints]))
    exact False.elim (h2 ⟨clear_same _ _,by rw [clear_other _ (third_ne_middle m),expand_third,hz]⟩)
  · rfl

theorem third_term_zero {K : Type} [Coeff K] (m : Nat) (R : List (Constraint (m+3)))
    (x : ModuleVec K (Bits (m+3))) (s : Bits (m+1)) :
    term (WeightValid (mixedConstraints m R)) x (expandBits s) (thirdBit m)=0 := by
  unfold term
  split
  · rename_i h
    have hthird := h.2.1
    rw [expand_third] at hthird
    have hV := h.2.2
    have h2 := (admissible_two (middleBit m) (thirdBit m) _).mp
      (hV ⟨middleBit m,thirdBit m,2⟩ (by simp [mixedConstraints]))
    exact False.elim (h2 ⟨by rw [clear_other _ (Ne.symm (third_ne_middle m)),expand_middle,hthird]; rfl,
      clear_same _ _⟩)
  · rfl

-- Exact formula for the compressed differential, with the remaining
-- local transition still expressed in the original cube.
theorem compressed_formula {K : Type} [Coeff K] (m : Nat) (R : List (Constraint (m+3)))
    (hR : OutsideMiddle m R) (x : ModuleVec K (Bits (m+3))) (s : Bits (m+1)) :
    pullReduced (cubeD (WeightValid (mixedConstraints m R)) x) s =
      Coeff.minus (term (WeightValid (mixedConstraints m R)) x (expandBits s) (firstBit m))
        (sumK (fun i => term (WeightValid (R.map collapseConstraint)) (pullReduced x) s (newExt i))
          (List.finRange m)) := by
  unfold pullReduced cubeD
  rw [old_range]
  simp only [sumK,middle_term_zero,third_term_zero,Coeff.zeroAdd,sumK_map]
  rw [sumK_congr (g := fun i => -(term (WeightValid (R.map collapseConstraint))
      (pullReduced x) s (newExt i))) _ (fun i _ => exterior_term m R hR x s i),sumK_neg]
  rfl

#print axioms compressed_formula
end Granular
