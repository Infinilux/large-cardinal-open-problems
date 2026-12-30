import Collapse

namespace Granular

attribute [local instance] Classical.propDecidable

def oldExt {m : Nat} (i : Fin m) : Fin (m+3) := i.succ.succ.succ
def newExt {m : Nat} (i : Fin m) : Fin (m+1) := i.succ

theorem ext_ne_middle {m : Nat} (i : Fin m) : oldExt i≠middleBit m := by
  intro h; have he := congrArg Fin.val h
  change i.val+1+1+1=1 at he; omega

theorem collapse_ext {m : Nat} (i : Fin m) : collapseIndex (oldExt i)=newExt i := by
  unfold collapseIndex
  rw [dite_eq_right (by change ¬i.val+1+1+1≤2; omega)]
  apply Fin.ext
  change i.val+1+1+1-2=i.val+1; omega

theorem expand_ext {m : Nat} (s : Bits (m+1)) (i : Fin m) :
    expandBits s (oldExt i)=s (newExt i) := by
  simp [expandBits,ext_ne_middle,collapse_ext]

theorem old_range (m : Nat) : List.finRange (m+3)=
    firstBit m::middleBit m::thirdBit m::(List.finRange m).map oldExt := by
  rw [List.finRange_succ (n := m+2),List.finRange_succ (n := m+1),List.finRange_succ (n := m)]
  simp only [List.map_cons,List.map_map]
  rfl

theorem new_range (m : Nat) : List.finRange (m+1)=smallZero m::(List.finRange m).map newExt := by
  rw [List.finRange_succ]
  rfl

theorem ones_ext {m : Nat} (s : Bits (m+1)) (L : List (Fin m)) :
    onesOn (expandBits s) (L.map oldExt)=onesOn s (L.map newExt) := by
  induction L with
  | nil => rfl
  | cons i L ih => simp only [List.map_cons,onesOn,expand_ext,ih]

theorem degree_expand {m : Nat} (s : Bits (m+1)) :
    edgeDegree (expandBits s)=edgeDegree s+1 := by
  unfold edgeDegree
  rw [old_range,new_range]
  simp only [onesOn,expand_first,expand_middle,expand_third,ones_ext]
  cases h : s (smallZero m) <;> simp [bitNat] <;> omega

theorem before_ext_count {m : Nat} (s : Bits (m+1)) (i : Fin m) (L : List (Fin m)) :
    countBeforeOn (expandBits s) (oldExt i) (L.map oldExt)=
      countBeforeOn s (newExt i) (L.map newExt) := by
  induction L with
  | nil => rfl
  | cons j L ih =>
    simp only [List.map_cons,countBeforeOn,expand_ext,ih]
    have he : oldExt j<oldExt i ↔ newExt j<newExt i := by
      change j.val+1+1+1<i.val+1+1+1 ↔ j.val+1<i.val+1; omega
    simp [he]

theorem before_expand_ext {m : Nat} (s : Bits (m+1)) (i : Fin m) :
    beforeCount (expandBits s) (oldExt i)=beforeCount s (newExt i)+1 := by
  unfold beforeCount
  rw [old_range,new_range]
  simp only [countBeforeOn,expand_first,expand_middle,expand_third,before_ext_count]
  have h1 : firstBit m<oldExt i := by change 0<i.val+1+1+1; omega
  have h2 : middleBit m<oldExt i := by change 1<i.val+1+1+1; omega
  have h3 : thirdBit m<oldExt i := by change 2<i.val+1+1+1; omega
  have h4 : smallZero m<newExt i := by change 0<i.val+1; omega
  simp only [h1,h2,h3,h4,true_and]
  cases s (smallZero m) <;> simp <;> omega

theorem collapse_eq_ext {m : Nat} (j : Fin (m+3)) (i : Fin m) :
    collapseIndex j=newExt i ↔ j=oldExt i := by
  constructor
  · intro h
    by_cases hj : j.val≤2
    · unfold collapseIndex at h
      rw [dite_eq_left hj] at h
      have he := congrArg Fin.val h
      change 0=i.val+1 at he; omega
    · unfold collapseIndex at h
      rw [dite_eq_right hj] at h
      have he := congrArg Fin.val h
      apply Fin.ext
      change j.val=i.val+1+1+1
      change j.val-2=i.val+1 at he
      omega
  · rintro rfl; exact collapse_ext i

theorem clear_expand_ext {m : Nat} (s : Bits (m+1)) (i : Fin m) :
    clear (expandBits s) (oldExt i)=expandBits (clear s (newExt i)) := by
  funext j
  by_cases h : j=middleBit m
  · subst j
    rw [clear_other _ (Ne.symm (ext_ne_middle i)),expand_middle,expand_middle]
    have hn : smallZero m≠newExt i := by
      intro h; have hh := congrArg Fin.val h; change 0=i.val+1 at hh; omega
    rw [clear_other _ hn]
  · simp only [clear,expandBits,ite_eq_right h]
    simp [collapse_eq_ext]

theorem local_clear_to_B {m : Nat} (s : Bits (m+1)) (_hs : s (smallZero m)=true) :
    clear (setBit (clear (expandBits s) (firstBit m)) (middleBit m) true) (thirdBit m)=
      expandBits (clear s (smallZero m)) := by
  funext i
  by_cases h1 : i=firstBit m
  · subst i
    have hn : firstBit m≠thirdBit m := by intro h; have he := congrArg Fin.val h; change 0=2 at he; omega
    rw [clear_other _ hn,set_other _ (first_ne_middle m),clear_same,expand_first,clear_same]
  · by_cases h2 : i=middleBit m
    · subst i
      rw [clear_other _ (Ne.symm (third_ne_middle m)),set_same,expand_middle,clear_same]
      rfl
    · by_cases h3 : i=thirdBit m
      · subst i
        rw [clear_same,expand_third,clear_same]
      · rw [clear_other _ h3,set_other _ h2,clear_other _ h1]
        have hi : 2<i.val := by
          have q1 : i.val≠0 := fun h => h1 (Fin.ext h)
          have q2 : i.val≠1 := fun h => h2 (Fin.ext h)
          have q3 : i.val≠2 := fun h => h3 (Fin.ext h)
          omega
        simp only [expandBits,ite_eq_right h2]
        have hn : collapseIndex i≠smallZero m := by
          unfold collapseIndex
          rw [dite_eq_right (by omega : ¬i.val≤2)]
          intro h
          have he := congrArg Fin.val h
          change i.val-2=0 at he; omega
        rw [clear_other _ hn]

#print axioms degree_expand
#print axioms clear_expand_ext
end Granular
