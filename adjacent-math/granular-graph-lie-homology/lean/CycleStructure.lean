import Rotation

namespace Granular
attribute [local instance] Classical.propDecidable

def nextIndex {n : Nat} (i : Fin (n+1)) : Fin (n+1) :=
  if h : i.val<n then ⟨i.val+1,by omega⟩ else 0

def prevIndex {n : Nat} (i : Fin (n+1)) : Fin (n+1) :=
  if h : i.val=0 then Fin.last n else ⟨i.val-1,by have := i.isLt; omega⟩

theorem next_prev {n : Nat} (i : Fin (n+1)) : nextIndex (prevIndex i)=i := by
  unfold prevIndex nextIndex
  by_cases h : i.val=0
  · rw [dite_eq_left h]
    have hn : ¬(Fin.last n).val<n := by simp
    rw [dite_eq_right hn]
    exact Fin.ext h.symm
  · rw [dite_eq_right h]
    have hn : i.val-1<n := by have := i.isLt; omega
    rw [dite_eq_left hn]
    apply Fin.ext
    change i.val-1+1=i.val
    omega

theorem prev_next {n : Nat} (i : Fin (n+1)) : prevIndex (nextIndex i)=i := by
  unfold nextIndex prevIndex
  by_cases h : i.val<n
  · rw [dite_eq_left h,dite_eq_right (by change i.val+1≠0; omega)]
    apply Fin.ext; rfl
  · rw [dite_eq_right h,dite_eq_left (show (0:Fin (n+1)).val=0 from rfl)]
    apply Fin.ext
    change n=i.val
    have := i.isLt
    omega

theorem unrotate_next {n : Nat} (s : Bits (n+1)) (i : Fin (n+1)) :
    unrotate s (nextIndex i)=s i := by
  unfold nextIndex
  by_cases h : i.val<n
  · rw [dite_eq_left h]
    change prependBit (s (Fin.last n)) (stripLast s) (⟨i.val,h⟩ : Fin n).succ=s i
    rw [prepend_succ]
    rfl
  · rw [dite_eq_right h]
    have he : i=Fin.last n := Fin.ext (by change i.val=n; have := i.isLt; omega)
    subst i; rfl

def CyclicValid {n : Nat} (mu : Fin (n+1)→Nat) (s : Bits (n+1)) : Prop :=
  ∀ i, Admissible ⟨i,nextIndex i,mu i⟩ s

def shiftWeight {n : Nat} (mu : Fin (n+1)→Nat) : Fin (n+1)→Nat :=
  fun i => mu (nextIndex i)

theorem rotated_cycle {n : Nat} (mu : Fin (n+1)→Nat) :
    rotatedP (CyclicValid mu)=CyclicValid (shiftWeight mu) := by
  funext s; apply propext
  constructor
  · intro h i
    have hh := h (nextIndex i)
    unfold Admissible incident at *
    rw [unrotate_next,unrotate_next] at hh
    exact hh
  · intro h j
    have h' := h (prevIndex j)
    unfold Admissible incident shiftWeight at h'
    unfold Admissible incident
    rw [next_prev] at h'
    have h1 := unrotate_next s (prevIndex j)
    rw [next_prev] at h1
    rw [h1,unrotate_next]
    exact h'

theorem cycle_rotation_vanishing {K : Type} [Coeff K] {n d : Nat} (mu : Fin (n+1)→Nat) :
    @Vanishes K _ (n+1) (CyclicValid mu) d ↔ @Vanishes K _ (n+1) (CyclicValid (shiftWeight mu)) d := by
  rw [←rotated_cycle]
  exact rotation_vanishing _

def shiftIter {n : Nat} : Nat → (Fin (n+1)→Nat) → Fin (n+1)→Nat
  | 0,mu => mu
  | k+1,mu => shiftWeight (shiftIter k mu)

theorem shift_iter_vanishing {K : Type} [Coeff K] {n d : Nat} (mu : Fin (n+1)→Nat) (k : Nat) :
    @Vanishes K _ (n+1) (CyclicValid mu) d ↔ @Vanishes K _ (n+1) (CyclicValid (shiftIter k mu)) d := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih.trans (cycle_rotation_vanishing (shiftIter k mu))

theorem shifted_no_wrap {n : Nat} (mu : Fin (n+1)→Nat) (k : Nat) (i : Fin (n+1))
    (h : i.val+k≤n) : shiftIter k mu i=mu ⟨i.val+k,by omega⟩ := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    have hi : i.val<n := by omega
    have he : nextIndex i = ⟨i.val+1,by omega⟩ := by unfold nextIndex; rw [dite_eq_left hi]
    rw [shiftIter,shiftWeight,he,ih _ (by change i.val+1+k≤n; omega)]
    congr 1
    apply Fin.ext
    change i.val+1+k=i.val+(k+1)
    omega

-- Every chosen cyclic position can be moved to zero, and its
-- successor then occupies position one.
theorem shift_pair {n : Nat} (hn : 1≤n) (mu : Fin (n+1)→Nat) (i : Fin (n+1)) :
    ∃ k, shiftIter k mu (zeroIndex n)=mu i ∧
      shiftIter k mu ⟨1,by omega⟩=mu (nextIndex i) := by
  have h := i.isLt
  refine ⟨i.val,?_,?_⟩
  · rw [shifted_no_wrap mu i.val (zeroIndex n) (by change 0+i.val≤n; omega)]
    congr 1; apply Fin.ext; change 0+i.val=i.val; omega
  · by_cases hi : i.val<n
    · rw [shifted_no_wrap mu i.val ⟨1,by omega⟩ (by change 1+i.val≤n; omega)]
      unfold nextIndex
      rw [dite_eq_left hi]
      congr 1; apply Fin.ext; change 1+i.val=i.val+1; omega
    · have hi' : i.val=n := by omega
      have hn' : i.val=(n-1)+1 := by omega
      have hcomm : ∀ k, shiftIter (k+1) mu=shiftIter k (shiftWeight mu) := by
        intro k; induction k with
        | zero => rfl
        | succ k ih => rw [shiftIter,ih,shiftIter]
      rw [hn',hcomm]
      rw [shifted_no_wrap (shiftWeight mu) (n-1) ⟨1,by omega⟩ (by change 1+(n-1)≤n; omega)]
      unfold shiftWeight nextIndex
      rw [dite_eq_right (by change ¬1+(n-1)<n; omega),dite_eq_right hi]

#print axioms cycle_rotation_vanishing
end Granular
