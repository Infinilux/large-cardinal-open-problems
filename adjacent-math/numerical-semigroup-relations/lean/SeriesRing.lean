import Graded

namespace TangentCone
open Lean.Grind Std
variable {R : Type} [Semiring R]

theorem list_sum_add (l : List Nat) (f g : Nat → R) :
    (l.map (fun j => f j+g j)).sum=(l.map f).sum+(l.map g).sum := by
  induction l with
  | nil => simp only [List.map_nil,List.sum_nil]; grind
  | cons j l ih => simp only [List.map_cons,List.sum_cons,ih]; grind

theorem list_sum_mul (l : List Nat) (a : R) (f : Nat → R) :
    (l.map (fun j => a*f j)).sum=a*(l.map f).sum := by
  induction l with
  | nil => simp only [List.map_nil,List.sum_nil,Semiring.mul_zero]
  | cons j l ih =>
    simp only [List.map_cons,List.sum_cons,ih,Semiring.left_distrib]

theorem list_sum_append (l m : List R) : (l++m).sum=l.sum+m.sum := by
  induction l with
  | nil => simp only [List.nil_append,List.sum_nil]; grind
  | cons a l ih => simp only [List.cons_append,List.sum_cons,ih]; grind

theorem coeffSum_add (n : Nat) (f g : Nat → R) :
    coeffSum n (fun j => f j+g j)=coeffSum n f+coeffSum n g :=
  list_sum_add _ _ _

theorem coeffSum_mul (n : Nat) (a : R) (f : Nat → R) :
    coeffSum n (fun j => a*f j)=a*coeffSum n f :=
  list_sum_mul _ _ _

theorem coeffSum_cons (n : Nat) (f : Nat → R) :
    coeffSum (n+1) f=f 0+coeffSum n (fun j => f (j+1)) := by
  unfold coeffSum
  rw [List.range_succ_eq_map]
  simp [List.map_map,Function.comp_def,Nat.succ_eq_add_one]

theorem coeffSum_snoc (n : Nat) (f : Nat → R) :
    coeffSum (n+1) f=coeffSum n f+f n := by
  unfold coeffSum
  rw [List.range_succ,List.map_append,list_sum_append]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  grind

theorem coeffSum_reverse (n : Nat) (f : Nat → R) :
    coeffSum (n+1) (fun j => f (n-j))=coeffSum (n+1) f := by
  induction n generalizing f with
  | zero => simp [coeffSum]
  | succ n ih =>
    rw [coeffSum_cons]
    conv => rhs; rw [coeffSum_snoc]
    have he : coeffSum (n+1) (fun j => f (n+1-(j+1)))=
        coeffSum (n+1) (fun j => f (n-j)) := by
      apply coeffSum_congr
      intro j hj
      congr 1
      omega
    rw [he,ih]
    grind

namespace Generators
abbrev tail (a : Series R) : Series R := fun n => a (n+1)

theorem convolution_zero_at (a b : Series R) :
    convolution a b 0=a 0*b 0 := by
  simp [convolution,coeffSum,Semiring.add_zero]

theorem convolution_succ (a b : Series R) (n : Nat) :
    convolution a b (n+1)=a 0*b (n+1)+convolution (tail a) b n := by
  unfold convolution
  rw [coeffSum_cons]
  congr 1
  apply coeffSum_congr
  intro j hj
  have he : n+1-(j+1)=n-j := by omega
  simp [he]

theorem convolution_add (a b c : Series R) :
    convolution (fun j => a j+b j) c=
      fun n => convolution a c n+convolution b c n := by
  funext n
  simp only [convolution,Semiring.right_distrib,coeffSum_add]

theorem convolution_add_right (a b c : Series R) :
    convolution a (fun j => b j+c j)=
      fun n => convolution a b n+convolution a c n := by
  funext n
  simp only [convolution,Semiring.left_distrib,coeffSum_add]

theorem convolution_scalar (r : R) (a b : Series R) :
    convolution (fun j => r*a j) b=fun n => r*convolution a b n := by
  funext n
  simp only [convolution,Semiring.mul_assoc,coeffSum_mul]

theorem convolution_assoc (a b c : Series R) :
    convolution (convolution a b) c=convolution a (convolution b c) := by
  funext n
  induction n generalizing a b c with
  | zero => simp only [convolution_zero_at,Semiring.mul_assoc]
  | succ n ih =>
    rw [convolution_succ,convolution_zero_at]
    have he : tail (convolution a b)=fun j => a 0*tail b j+convolution (tail a) b j :=
      funext (convolution_succ a b)
    rw [he,convolution_add,convolution_scalar]
    dsimp only
    rw [ih (tail a) b c,convolution_succ a,convolution_succ b]
    simp only [Semiring.left_distrib,Semiring.mul_assoc]
    grind

theorem convolution_comm {K : Type} [CommSemiring K] (a b : Series K) :
    convolution a b=convolution b a := by
  funext n
  unfold convolution
  rw [← coeffSum_reverse n (fun j => b j*a (n-j))]
  apply coeffSum_congr
  intro j hj
  have h : n-(n-j)=j := by omega
  rw [h,CommSemiring.mul_comm]

theorem convolution_unit (a : Series R) :
    convolution (monomial 0 1) a=a := by
  rw [monomial_shift]
  funext n
  simp [shift]

theorem convolution_zero (a : Series R) :
    convolution (fun _ => 0) a=fun _ => 0 := by
  funext n
  simp [convolution,Semiring.zero_mul,coeffSum_zero]

theorem convolution_unit_right {K : Type} [CommSemiring K] (a : Series K) :
    convolution a (monomial 0 1)=a := by
  rw [convolution_comm,convolution_unit]

variable {e : Nat} (S : Generators e)

theorem filtered_add {d : Nat} {a b : Series R} (ha : S.Filtered d a) (hb : S.Filtered d b) :
    S.Filtered d (fun n => a n+b n) := by
  intro n h
  by_cases ha' : a n=0
  · exact hb n (fun hb' => h (by dsimp; rw [ha',hb']; grind))
  · exact ha n ha'

theorem filtered_one : S.Filtered 0 (monomial 0 (1:R)) :=
  S.exact_filtered (S.monomial_degree S.rep_zero S.ord_zero 1)

theorem filtered_zero (d : Nat) : S.Filtered d (fun _ => (0:R)) :=
  fun _ h => False.elim (h rfl)

theorem filtered_neg {K : Type} [Ring K] {d : Nat} {a : Series K}
    (ha : S.Filtered d a) : S.Filtered d (fun n => -a n) := by
  intro n hn
  exact ha n (fun h => hn (by dsimp; rw [h]; grind))

#print axioms convolution_assoc
#print axioms convolution_comm
#print axioms filtered_neg
end Generators
end TangentCone
