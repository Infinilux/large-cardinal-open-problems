import GlobalPolynomial

namespace Frechet
open Lean.Grind Std
variable {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

/-- A two-parameter finite difference operator, used to implement the
Djoković polarization identity without binomial-coefficient bookkeeping. -/
def mixed2 : List (R×R) → (R → R → R) → R → R → R
  | [],f => f
  | p::ps,f => fun a b => mixed2 ps f (a+p.1) (b+p.2)-mixed2 ps f a b

def polarPairs : Nat → List R → List (R×R)
  | _,[] => []
  | i,h::hs => ((-h/countR i),h)::polarPairs (i+1) hs

def polarSteps (n : Nat) (ps : List (R×R)) : List R :=
  ps.map fun p => countR n*p.1+p.2

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem mixed2_eval (ps : List (R×R)) (n : Nat) (x a b : R) (f : R → R) :
    mixed2 ps (fun a b => f (x+countR n*a+b)) a b=
      mixed (polarSteps n ps) f (x+countR n*a+b) := by
  induction ps generalizing a b with
  | nil => rfl
  | cons p ps ih =>
    simp only [mixed2,ih,polarSteps,List.map_cons,mixed,delta]
    have he : x+countR n*(a+p.1)+(b+p.2)=x+countR n*a+b+(countR n*p.1+p.2) := by grind
    rw [he]

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem mixed2_commute (m : Nat) (ps : List (R×R)) (f : Nat → R → R → R) (a b : R) (n : Nat) :
    diffN m (fun k => mixed2 ps (f k) a b) n=
      mixed2 ps (fun a b => diffN m (fun k => f k a b) n) a b := by
  induction ps generalizing a b with
  | nil => rfl
  | cons p ps ih =>
    simp only [mixed2,diffN_sub,ih]

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem mixed2_zero (ps : List (R×R)) (a b : R) :
    mixed2 ps (fun _ _ => 0) a b=0 := by
  induction ps generalizing a b with
  | nil => rfl
  | cons p ps ih => simp only [mixed2,ih]; grind

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem polarSteps_zero (i : Nat) (hs : List R) :
    polarSteps 0 (polarPairs i hs)=hs := by
  induction hs generalizing i with
  | nil => rfl
  | cons h hs ih =>
    simp only [polarPairs,polarSteps,List.map_cons,countR]
    have he : (0:R)*(-h/countR i)+h=h := by grind
    rw [he]
    exact congrArg (List.cons h) (ih (i+1))

theorem zero_mem_polarSteps (hs : List R) (i n : Nat) (hi : 0<i)
    (hn : i≤n) (hl : n<i+hs.length) : (0:R)∈polarSteps n (polarPairs i hs) := by
  induction hs generalizing i with
  | nil => simp at hl; omega
  | cons h hs ih =>
    simp only [polarPairs,polarSteps,List.map_cons,List.mem_cons]
    by_cases he : n=i
    · left
      subst n
      have hc : 0<countR (R := R) i := by
        cases i with
        | zero => omega
        | succ k => exact count_pos k
      grind
    · right
      exact ih (i+1) (by omega) (by omega) (by simp at hl; omega)

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem mixed_zero_mem (hs : List R) (f : R → R) (h : (0:R)∈hs) : mixed hs f=fun _ => 0 := by
  induction hs with
  | nil => simp at h
  | cons a as ih =>
    rcases List.mem_cons.mp h with rfl | ha
    · funext x
      unfold mixed delta
      have he : x+0=x := by grind
      rw [he]; grind
    · simp only [mixed,ih ha,delta_zero]

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem diffN_zero_tail (m : Nat) (f : Nat → R)
    (ht : ∀ j,0<j → j≤m → f j=0) (hz : diffN m f 0=0) : f 0=0 := by
  induction m generalizing f with
  | zero => exact hz
  | succ m ih =>
    have hd : ∀ j,0<j → j≤m → diff f j=0 := by
      intro j hp hj
      unfold diff
      rw [ht j hp (by omega),ht (j+1) (by omega) (by omega)]
      grind
    have hh := ih (diff f) hd hz
    unfold diff at hh
    have h₁ := ht 1 (by omega) (by omega)
    rw [h₁] at hh
    grind

/-- Explicit Djoković-type identity proof: for each k=1,...,m, the
k-th shift in the polarized expression is zero, leaving only its k=0
value. Thus globally vanishing pure m-th differences imply vanishing
mixed m-th differences. No division by an integer zero is used. -/
theorem pure_to_mixed (m : Nat) (f : R → R) (hz : ∀ h x,pureDiff m h f x=0)
    (hs : List R) (hL : hs.length=m) (x : R) : mixed hs f x=0 := by
  let ps := polarPairs 1 hs
  let F := fun n => mixed2 ps (fun a b => f (x+countR n*a+b)) 0 0
  have hF : diffN m F 0=0 := by
    dsimp [F]
    rw [mixed2_commute]
    have hh : (fun a b => diffN m (fun k => f (x+countR k*a+b)) 0)=(fun _ _ => 0) := by
      funext a b
      have he : (fun k => f (x+countR k*a+b))=fun k => f ((x+b)+a*countR k) := by
        funext n; congr 1; grind
      rw [he]
      exact (affine_samples f m (x+b) a 0).trans (hz _ _)
    rw [hh,mixed2_zero]
  have htail : ∀ n,0<n → n≤m → F n=0 := by
    intro n hn hn'
    dsimp [F]
    rw [mixed2_eval]
    have hmem : (0:R)∈polarSteps n ps := zero_mem_polarSteps hs 1 n (by omega) (by omega) (by omega)
    rw [mixed_zero_mem _ f hmem]
  have hzero := diffN_zero_tail m F htail hF
  dsimp [F] at hzero
  rw [mixed2_eval,show polarSteps 0 ps=hs from polarSteps_zero 1 hs] at hzero
  have he : x+countR (R := R) 0*0+0=x := by simp [countR]; grind
  rwa [he] at hzero

#print axioms pure_to_mixed
end Frechet
