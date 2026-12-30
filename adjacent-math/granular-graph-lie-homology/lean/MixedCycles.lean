import CycleStructure

namespace Granular
attribute [local instance] Classical.propDecidable

def tailIndex {m : Nat} (j : Fin (m+1)) : Fin (m+3) := j.succ.succ

def remainingConstraints {m : Nat} (mu : Fin (m+3)→Nat) : List (Constraint (m+3)) :=
  (List.finRange (m+1)).map (fun j => ⟨tailIndex j,nextIndex (tailIndex j),mu (tailIndex j)⟩)

def shortWeight {m : Nat} (mu : Fin (m+3)→Nat) : Fin (m+1)→Nat := fun j => mu (tailIndex j)

theorem tail_outside_middle {m : Nat} (j : Fin (m+1)) :
    tailIndex j≠middleBit m ∧ nextIndex (tailIndex j)≠middleBit m := by
  constructor
  · intro h; have hh := congrArg Fin.val h; change j.val+1+1=1 at hh; omega
  · unfold nextIndex
    split
    · intro h; have hh := congrArg Fin.val h; change j.val+1+1+1=1 at hh; omega
    · intro h; have hh := congrArg Fin.val h; change 0=1 at hh; omega

theorem remaining_outside {m : Nat} (mu : Fin (m+3)→Nat) :
    OutsideMiddle m (remainingConstraints mu) := by
  intro c hc
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hc
  exact tail_outside_middle j

theorem mixed_cycle_constraints {m : Nat} (mu : Fin (m+3)→Nat)
    (h0 : mu (firstBit m)=1) (h1 : mu (middleBit m)=2) :
    CyclicValid mu=WeightValid (mixedConstraints m (remainingConstraints mu)) := by
  funext s
  apply propext
  constructor
  · intro h c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · have hh := h (firstBit m)
      change Admissible ⟨firstBit m,middleBit m,mu (firstBit m)⟩ s at hh
      rwa [h0] at hh
    rcases List.mem_cons.mp hc with rfl | hc
    · have hh := h (middleBit m)
      change Admissible ⟨middleBit m,thirdBit m,mu (middleBit m)⟩ s at hh
      rwa [h1] at hh
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hc
      exact h (tailIndex j)
  · intro h i
    by_cases ha : i.val=0
    · have he : i=firstBit m := Fin.ext ha
      subst i
      change Admissible ⟨firstBit m,middleBit m,mu (firstBit m)⟩ s
      rw [h0]; exact h _ (by simp [mixedConstraints])
    · by_cases hb : i.val=1
      · have he : i=middleBit m := Fin.ext hb
        subst i
        change Admissible ⟨middleBit m,thirdBit m,mu (middleBit m)⟩ s
        rw [h1]; exact h _ (by simp [mixedConstraints])
      · let j : Fin (m+1) := ⟨i.val-2,by have := i.isLt; omega⟩
        have he : tailIndex j=i := Fin.ext (by change i.val-2+1+1=i.val; omega)
        rw [←he]
        exact h _ (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_map.mpr ⟨j,List.mem_finRange j,rfl⟩)))))

theorem collapse_tail {m : Nat} (j : Fin (m+1)) : collapseIndex (tailIndex j)=j := by
  by_cases h : j.val=0
  · have he : j=smallZero m := Fin.ext h
    subst j
    exact collapse_third m
  · unfold collapseIndex
    rw [dite_eq_right (by change ¬j.val+1+1≤2; omega)]
    apply Fin.ext; rfl

theorem collapse_tail_next {m : Nat} (j : Fin (m+1)) :
    collapseIndex (nextIndex (tailIndex j))=nextIndex j := by
  by_cases h : j.val<m
  · unfold nextIndex
    rw [dite_eq_left (by change j.val+1+1<m+2; omega),dite_eq_left h]
    unfold collapseIndex
    rw [dite_eq_right (by change ¬j.val+1+1+1≤2; omega)]
    apply Fin.ext; rfl
  · unfold nextIndex
    rw [dite_eq_right (by change ¬j.val+1+1<m+2; omega),dite_eq_right h]
    exact collapse_first m

theorem remaining_collapse {m : Nat} (mu : Fin (m+3)→Nat) :
    WeightValid ((remainingConstraints mu).map collapseConstraint)=CyclicValid (shortWeight mu) := by
  funext s; apply propext
  constructor
  · intro h j
    have hh := h (collapseConstraint ⟨tailIndex j,nextIndex (tailIndex j),mu (tailIndex j)⟩)
      (List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨j,List.mem_finRange j,rfl⟩,rfl⟩)
    unfold collapseConstraint at hh
    rw [collapse_tail,collapse_tail_next] at hh
    exact hh
  · intro h c hc
    obtain ⟨a,ha,he⟩ := List.mem_map.mp hc
    rw [←he]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ha
    unfold collapseConstraint
    rw [collapse_tail,collapse_tail_next]
    exact h j

theorem mixed_cycle_shift {K : Type} [Coeff K] {m d : Nat} (mu : Fin (m+3)→Nat)
    (h0 : mu (firstBit m)=1) (h1 : mu (middleBit m)=2) :
    @Vanishes K _ (m+3) (CyclicValid mu) (d+1) ↔
      @Vanishes K _ (m+1) (CyclicValid (shortWeight mu)) d := by
  rw [mixed_cycle_constraints mu h0 h1,←remaining_collapse mu]
  exact shortened_vanishing_iff m d _ (remaining_outside mu)

theorem uniform_one_cycle {m : Nat} (mu : Fin (m+3)→Nat) (hmu : ∀ i, mu i=1) :
    CyclicValid mu=UniformCycleOne := by
  funext s; apply propext
  constructor
  · intro h
    constructor
    · intro i j he
      have hi : i.val<m+2 := by have := j.isLt; omega
      have hnext : nextIndex i=j := by unfold nextIndex; rw [dite_eq_left hi]; exact Fin.ext he.symm
      have hh := h i
      rw [hmu i,hnext] at hh
      exact (admissible_one _ _ _).mp hh
    · have hh := h (Fin.last (m+2))
      rw [hmu] at hh
      have he : nextIndex (Fin.last (m+2))=0 := by unfold nextIndex; rw [dite_eq_right (by simp)]
      rw [he] at hh
      exact fun h' => (admissible_one _ _ _).mp hh ⟨h'.2,h'.1⟩
  · intro h i
    rw [hmu i]
    apply (admissible_one _ _ _).mpr
    by_cases hi : i.val<m+2
    · apply h.1 i (nextIndex i)
      unfold nextIndex; rw [dite_eq_left hi]
    · have he : i=Fin.last (m+2) := Fin.ext (by change i.val=m+2; have := i.isLt; omega)
      subst i
      intro hh
      have he : nextIndex (Fin.last (m+2))=0 := by unfold nextIndex; rw [dite_eq_right (by simp)]
      rw [he] at hh
      exact h.2 ⟨hh.2,hh.1⟩

theorem uniform_two_cycle {m : Nat} (mu : Fin (m+3)→Nat) (hmu : ∀ i, mu i=2) :
    CyclicValid mu=UniformCycleTwo := by
  funext s; apply propext
  have he := congrFun (uniform_one_cycle (fun _ : Fin (m+3) => 1) (fun _ => rfl)) (flipBits s)
  change CyclicValid mu s ↔ UniformCycleOne (flipBits s)
  rw [←he]
  unfold CyclicValid
  constructor
  · intro h i
    have hh := h i
    rw [hmu i] at hh
    have hh' := (admissible_two _ _ _).mp hh
    apply (admissible_one _ _ _).mpr
    intro hc
    exact hh' ⟨by have h := hc.1; unfold flipBits at h; cases hs : s i <;> simp_all,
      by have h := hc.2; unfold flipBits at h; cases hs : s (nextIndex i) <;> simp_all⟩
  · intro h i
    rw [hmu i]
    apply (admissible_two _ _ _).mpr
    intro hc
    exact (admissible_one _ _ _).mp (h i) ⟨by simp [flipBits,hc.1],by simp [flipBits,hc.2]⟩

#print axioms mixed_cycle_shift
end Granular
