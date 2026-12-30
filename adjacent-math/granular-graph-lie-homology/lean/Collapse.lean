import ReducedCoordinates

namespace Granular

attribute [local instance] Classical.propDecidable

def smallZero (m : Nat) : Fin (m+1) := ⟨0,by omega⟩

def collapseIndex {m : Nat} (i : Fin (m+3)) : Fin (m+1) :=
  if h : i.val≤2 then smallZero m else ⟨i.val-2,by have := i.isLt; omega⟩

def expandBits {m : Nat} (s : Bits (m+1)) : Bits (m+3) :=
  fun i => if i=middleBit m then !(s (smallZero m)) else s (collapseIndex i)

def collapseBits {m : Nat} (s : Bits (m+3)) : Bits (m+1) :=
  fun i => if h : i.val=0 then s (firstBit m) else s ⟨i.val+2,by have := i.isLt; omega⟩

theorem collapse_first (m : Nat) : collapseIndex (firstBit m)=smallZero m := by
  unfold collapseIndex; rw [dite_eq_left (by change 0≤2; decide : (firstBit m).val≤2)]

theorem collapse_third (m : Nat) : collapseIndex (thirdBit m)=smallZero m := by
  unfold collapseIndex; rw [dite_eq_left (by change 2≤2; decide : (thirdBit m).val≤2)]

theorem expand_first {m : Nat} (s : Bits (m+1)) :
    expandBits s (firstBit m)=s (smallZero m) := by
  simp [expandBits,first_ne_middle,collapse_first]

theorem expand_middle {m : Nat} (s : Bits (m+1)) :
    expandBits s (middleBit m)=!(s (smallZero m)) := by simp [expandBits]

theorem expand_third {m : Nat} (s : Bits (m+1)) :
    expandBits s (thirdBit m)=s (smallZero m) := by
  simp [expandBits,third_ne_middle,collapse_third]

theorem expand_pattern {m : Nat} (s : Bits (m+1)) :
    patA (expandBits s) ∨ patB (expandBits s) := by
  unfold patA patB
  rw [expand_first,expand_middle,expand_third]
  cases s (smallZero m) <;> simp

theorem collapse_expand {m : Nat} (s : Bits (m+1)) : collapseBits (expandBits s)=s := by
  funext i
  unfold collapseBits
  by_cases h : i.val=0
  · rw [dite_eq_left h,expand_first]
    have he : i=smallZero m := Fin.ext h
    rw [he]
  · rw [dite_eq_right h]
    let j : Fin (m+3) := ⟨i.val+2,by have := i.isLt; omega⟩
    have hn : j≠middleBit m := by intro he; have hh := congrArg Fin.val he; change i.val+2=1 at hh; omega
    have hj : collapseIndex j=i := by
      unfold collapseIndex
      rw [dite_eq_right (by change ¬i.val+2≤2; omega)]
      apply Fin.ext
      change i.val+2-2=i.val
      omega
    change expandBits s j=s i
    simp [expandBits,hn,hj]

theorem collapse_zero {m : Nat} (s : Bits (m+3)) :
    collapseBits s (smallZero m)=s (firstBit m) := by
  unfold collapseBits; rw [dite_eq_left (show (smallZero m).val=0 from rfl)]

theorem expand_collapse {m : Nat} {s : Bits (m+3)} (h : patA s ∨ patB s) :
    expandBits (collapseBits s)=s := by
  funext i
  by_cases hmid : i=middleBit m
  · subst i
    rw [expand_middle,collapse_zero]
    rcases h with h | h <;> simp [h.1,h.2.1]
  · by_cases hfirst : i=firstBit m
    · subst i; rw [expand_first,collapse_zero]
    · by_cases hthird : i=thirdBit m
      · subst i
        rw [expand_third,collapse_zero]
        rcases h with h | h <;> simp [h.1,h.2.2]
      · have hi : 2<i.val := by
          have h1 : i.val≠0 := fun h => hfirst (Fin.ext h)
          have h2 : i.val≠1 := fun h => hmid (Fin.ext h)
          have h3 : i.val≠2 := fun h => hthird (Fin.ext h)
          omega
        unfold expandBits collapseIndex
        rw [ite_eq_right hmid,dite_eq_right (by omega : ¬i.val≤2)]
        unfold collapseBits
        rw [dite_eq_right (by change i.val-2≠0; omega)]
        congr 1
        apply Fin.ext
        change i.val-2+2=i.val
        omega

def collapseConstraint {m : Nat} (c : Constraint (m+3)) : Constraint (m+1) :=
  ⟨collapseIndex c.a,collapseIndex c.b,c.weight⟩

theorem collapse_constraint_valid {m : Nat} (c : Constraint (m+3))
    (ha : c.a≠middleBit m) (hb : c.b≠middleBit m) (s : Bits (m+1)) :
    Admissible c (expandBits s) ↔ Admissible (collapseConstraint c) s := by
  unfold Admissible incident collapseConstraint
  simp [expandBits,ha,hb]

theorem collapse_valid {m : Nat} (R : List (Constraint (m+3))) (hR : OutsideMiddle m R)
    (s : Bits (m+1)) :
    WeightValid (mixedConstraints m R) (expandBits s) ↔ WeightValid (R.map collapseConstraint) s := by
  constructor
  · intro h c hc
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
    have he := hR d hd
    exact (collapse_constraint_valid d he.1 he.2 s).mp (h d (by simp [mixedConstraints,hd]))
  · intro h c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · apply (admissible_one _ _ _).mpr
      rw [expand_first,expand_middle]
      cases s (smallZero m) <;> simp
    rcases List.mem_cons.mp hc with rfl | hc
    · apply (admissible_two _ _ _).mpr
      rw [expand_middle,expand_third]
      cases s (smallZero m) <;> simp
    · have he := hR c hc
      exact (collapse_constraint_valid c he.1 he.2 s).mpr (h _ (List.mem_map.mpr ⟨c,hc,rfl⟩))

-- The remaining L/U boundary (0,1) is coordinatewise between the
-- surviving B=(0,0), A=(1,1) boundaries. If both are admissible
-- for the same exterior choice, then the pivot is also admissible.
theorem between_constraint {n : Nat} (c : Constraint n) (x y z : Bits n)
    (h1 : ∀ i, i=c.a ∨ i=c.b → bitNat (x i)≤bitNat (z i))
    (h2 : ∀ i, i=c.a ∨ i=c.b → bitNat (z i)≤bitNat (y i))
    (hx : Admissible c x) (hy : Admissible c y) : Admissible c z := by
  have he1 : incident c x≤incident c z := Nat.add_le_add (h1 _ (Or.inl rfl)) (h1 _ (Or.inr rfl))
  have he2 : incident c z≤incident c y := Nat.add_le_add (h2 _ (Or.inl rfl)) (h2 _ (Or.inr rfl))
  exact ⟨by have := hy.1; omega,by have := hx.2; omega⟩

theorem mixed_between_valid {m : Nat} (R : List (Constraint (m+3))) (hR : OutsideMiddle m R)
    {s : Bits (m+1)}
    (h0 : WeightValid (R.map collapseConstraint) (setBit s (smallZero m) false))
    (h1 : WeightValid (R.map collapseConstraint) (setBit s (smallZero m) true)) :
    WeightValid (mixedConstraints m R)
      (setBit (expandBits (setBit s (smallZero m) false)) (thirdBit m) true) := by
  let B := expandBits (setBit s (smallZero m) false)
  let A := expandBits (setBit s (smallZero m) true)
  let U := setBit B (thirdBit m) true
  have hB := (collapse_valid R hR _).mpr h0
  have hA := (collapse_valid R hR _).mpr h1
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · apply (admissible_one _ _ _).mpr
    have hne : firstBit m≠thirdBit m := by
      intro h; have hh := congrArg Fin.val h; change 0=2 at hh; omega
    change ¬(U (firstBit m)=true ∧ U (middleBit m)=true)
    have he : U (firstBit m)=false := by
      change setBit B _ _ _=_
      rw [set_other _ hne]
      change expandBits (setBit s (smallZero m) false) (firstBit m)=false
      rw [expand_first,set_same]
    simp [he]
  rcases List.mem_cons.mp hc with rfl | hc
  · apply (admissible_two _ _ _).mpr
    change ¬(U (middleBit m)=false ∧ U (thirdBit m)=false)
    have he : U (thirdBit m)=true := set_same B _ _
    simp [he]
  · have hcB : Admissible c B := hB c (by simp [mixedConstraints,hc])
    have hcA : Admissible c A := hA c (by simp [mixedConstraints,hc])
    have hRB := hR c hc
    apply between_constraint c B A U _ _ hcB hcA
    · intro i hi
      change bitNat (B i)≤bitNat (setBit B (thirdBit m) true i)
      by_cases he : i=thirdBit m
      · subst i; rw [set_same]; exact bitNat_le_one _
      · rw [set_other _ he]; exact Nat.le_refl _
    · intro i hi
      have hn : i≠middleBit m := hi.elim (fun he => he ▸ hRB.1) (fun he => he ▸ hRB.2)
      change bitNat (setBit B (thirdBit m) true i)≤bitNat (A i)
      by_cases he : i=thirdBit m
      · subst i; rw [set_same]
        change bitNat true≤bitNat (expandBits (setBit s (smallZero m) true) (thirdBit m))
        rw [expand_third,set_same]; exact Nat.le_refl _
      · rw [set_other _ he]
        change bitNat (expandBits (setBit s (smallZero m) false) i)≤
          bitNat (expandBits (setBit s (smallZero m) true) i)
        simp only [expandBits,ite_eq_right hn]
        by_cases hh : collapseIndex i=smallZero m
        · rw [hh,set_same,set_same]; exact Nat.zero_le _
        · rw [set_other _ hh,set_other _ hh]; exact Nat.le_refl _

#print axioms collapse_valid
#print axioms mixed_between_valid
end Granular
