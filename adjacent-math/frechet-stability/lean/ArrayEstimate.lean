import Cosets

namespace Frechet
open Lean.Grind Std
variable {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

def within (E y : R) : Prop := -E≤y ∧ y≤E

theorem count_nonneg (j : Nat) : 0≤countR (R := R) j := by
  cases j with
  | zero => simp [countR]
  | succ j => have := count_pos (R := R) j; grind

def amp : Nat → Nat → R
  | _,0 => 1
  | L,m+1 => countR L * amp (L-1) m

theorem amp_nonneg (L m : Nat) : 0≤amp (R := R) L m := by
  induction m generalizing L with
  | zero => simp [amp]; grind
  | succ m ih => exact OrderedRing.mul_nonneg (count_nonneg L) (ih (L-1))

/-- Telescoping bounded first differences on a finite array. -/
theorem telescope_bound (z : Nat → R) (B : R) (_hB : 0≤B) (L : Nat)
    (h0 : z 0=0) (hd : ∀ i,i<L → within B (diff z i)) :
    ∀ j,j≤L → within (countR j*B) (z j) := by
  intro j hj
  induction j with
  | zero => simp [countR,h0,within]; grind
  | succ j ih =>
    have h₁ := ih (by omega)
    have h₂ := hd j (by omega)
    unfold within diff at *
    simp only [countR]
    have hh : (countR (R := R) j+1)*B=countR j*B+B := by grind
    rw [hh]
    grind

/-- A finite array with m initial zeros and uniformly bounded consecutive
m-th differences has an explicit uniform error bound. No norm equivalence
or finite-dimensional approximation theorem is a premise. -/
theorem zero_initial_bound (m L : Nat) (z : Nat → R) (E : R) (hE : 0≤E)
    (h0 : ∀ i,i<m → z i=0)
    (hd : ∀ j,j+m≤L → within E (diffN m z j)) :
    ∀ j,j≤L → within (amp L m*E) (z j) := by
  induction m generalizing L z with
  | zero =>
    intro j hj
    have hh := hd j (by omega)
    change within (1*E) (z j)
    have he : (1:R)*E=E := by grind
    rwa [he]
  | succ m ih =>
    have hzero : z 0=0 := h0 0 (by omega)
    let B := amp (R := R) (L-1) m*E
    have hB : 0≤B := OrderedRing.mul_nonneg (amp_nonneg _ _) hE
    have hD : ∀ i,i<L → within B (diff z i) := by
      intro i hi
      apply ih (L-1) (diff z) ?_ ?_ i (by omega)
      · intro j hj; unfold diff
        rw [h0 j (by omega),h0 (j+1) (by omega)]; grind
      · intro j hj
        exact hd j (by omega)
    intro j hj
    have h := telescope_bound z B hB L hzero hD j hj
    have hm := OrderedRing.mul_le_mul_of_nonneg_right (count_mono (R := R) hj) hB
    have he : countR L*B=amp L (m+1)*E := by simp only [B,amp]; grind
    unfold within at *
    rw [he] at hm
    grind

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem pure_shift (m : Nat) (h k : R) (u : R → R) :
    pureDiff m h (fun x => u (x+k))=fun x => pureDiff m h u (x+k) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pure_succ,ih,pure_succ]
    funext x; unfold delta
    have he : x+h+k=x+k+h := by grind
    change pureDiff m h u (x+h+k)-pureDiff m h u (x+k)=
      pureDiff m h u (x+k+h)-pureDiff m h u (x+k)
    rw [he]

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem mul_linear_zero (m : Nat) (a h : R) (u : R → R)
    (hu : ∀ x,pureDiff m h u x=0) :
    ∀ x,pureDiff (m+1) h (fun x => (x-a)*u x) x=0 := by
  induction m generalizing u with
  | zero =>
    have he : u=(fun _ => (0:R)) := funext hu
    rw [he]
    have hh : (fun x : R => (x-a)*(0:R))=(fun _ => (0:R)) := by funext x; grind
    rw [hh,pureDiff,mixed_zero]; intro x; rfl
  | succ m ih =>
    have hd : ∀ x,pureDiff m h (delta h u) x=0 := by
      intro x; rw [← pure_succ_right]; exact hu x
    have hl : delta h (fun x => (x-a)*u x)=
        fun x => (x-a)*delta h u x+h*u (x+h) := by
      funext x; unfold delta; grind
    intro x
    rw [pure_succ_right,hl]
    change mixed (List.replicate (m+1) h) (fun x => (x-a)*delta h u x+h*u (x+h)) x=0
    rw [mixed_add,mixed_mul]
    have h₁ := ih (delta h u) hd x
    have h₂ := congrFun (pure_shift (m+1) h h u) x
    change mixed (List.replicate (m+1) h) (fun x => (x-a)*delta h u x) x=0 at h₁
    change mixed (List.replicate (m+1) h) (fun x => u (x+h)) x=pureDiff (m+1) h u (x+h) at h₂
    have h₃ := hu (x+h)
    change mixed (List.replicate (m+1) h) (fun x => (x-a)*delta h u x) x+
      h*mixed (List.replicate (m+1) h) (fun x => u (x+h)) x=0
    rw [h₁,h₂,h₃]
    grind

def linProduct : List R → R → R
  | [] => fun _ => 1
  | a::as => fun x => (x-a)*linProduct as x

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem linProduct_zero (as : List R) (h : R) :
    ∀ x,pureDiff (as.length+1) h (linProduct as) x=0 := by
  induction as with
  | nil => intro x; simp [linProduct,pureDiff,mixed,delta]; grind
  | cons a as ih =>
    exact mul_linear_zero (as.length+1) a h (linProduct as) ih

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem higher_zero {m n : Nat} (hm : m≤n) (h : R) (u : R → R)
    (hu : ∀ x,pureDiff m h u x=0) : ∀ x,pureDiff n h u x=0 := by
  induction n with
  | zero => have he : m=0 := by omega
            subst m; exact hu
  | succ n ih =>
    by_cases h' : m≤n
    · have hh := ih h'
      intro x; rw [pure_succ]
      unfold delta; rw [hh,hh]; grind
    · have he : m=n+1 := by omega
      subst m; exact hu

#print axioms zero_initial_bound
#print axioms linProduct_zero
end Frechet
