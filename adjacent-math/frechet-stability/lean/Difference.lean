import Discrete

namespace Frechet
open Lean.Grind Std
variable {G X R : Type} [IntModule G] [IntModule X] [Field R]

/-- Actual translations and iterated differences on additive groups. -/
def delta (h : G) (f : G → R) (x : G) := f (x+h)-f x

def mixed : List G → (G → R) → G → R
  | [],f => f
  | h::hs,f => delta h (mixed hs f)

def pureDiff (m : Nat) (h : G) (f : G → R) : G → R :=
  mixed (List.replicate m h) f

theorem delta_comm (h k : G) (f : G → R) : delta h (delta k f)=delta k (delta h f) := by
  funext x
  unfold delta
  have he : x+h+k=x+k+h := by grind
  rw [he]
  grind

theorem mixed_append (hs ks : List G) (f : G → R) :
    mixed (hs++ks) f=mixed hs (mixed ks f) := by
  induction hs with
  | nil => rfl
  | cons h hs ih => simp only [List.cons_append,mixed,ih]

theorem mixed_perm {hs ks : List G} (p : hs.Perm ks) (f : G → R) :
    mixed hs f=mixed ks f := by
  induction p with
  | nil => rfl
  | cons h _ ih => simp only [mixed,ih]
  | swap h k ks => exact delta_comm k h _
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem delta_add (h : G) (f g : G → R) :
    delta h (fun x => f x+g x)=fun x => delta h f x+delta h g x := by
  funext x; unfold delta; grind

theorem delta_sub (h : G) (f g : G → R) :
    delta h (fun x => f x-g x)=fun x => delta h f x-delta h g x := by
  funext x; unfold delta; grind

theorem delta_mul (h : G) (c : R) (f : G → R) :
    delta h (fun x => c*f x)=fun x => c*delta h f x := by
  funext x; unfold delta; grind

theorem mixed_add (hs : List G) (f g : G → R) :
    mixed hs (fun x => f x+g x)=fun x => mixed hs f x+mixed hs g x := by
  induction hs with
  | nil => rfl
  | cons h hs ih => simp only [mixed,ih,delta_add]

theorem mixed_sub (hs : List G) (f g : G → R) :
    mixed hs (fun x => f x-g x)=fun x => mixed hs f x-mixed hs g x := by
  induction hs with
  | nil => rfl
  | cons h hs ih => simp only [mixed,ih,delta_sub]

theorem mixed_mul (hs : List G) (c : R) (f : G → R) :
    mixed hs (fun x => c*f x)=fun x => c*mixed hs f x := by
  induction hs with
  | nil => rfl
  | cons h hs ih => simp only [mixed,ih,delta_mul]

theorem delta_zero (h : G) : delta h (fun _ => (0 : R))=fun _ => 0 := by
  funext x; unfold delta; grind

theorem mixed_zero (hs : List G) : mixed hs (fun _ => (0 : R))=fun _ => 0 := by
  induction hs with
  | nil => rfl
  | cons h hs ih => simp only [mixed,ih,delta_zero]

theorem pure_succ (m : Nat) (h : G) (f : G → R) :
    pureDiff (m+1) h f=delta h (pureDiff m h f) := by
  simp only [pureDiff,List.replicate_succ,mixed]

theorem pure_succ_right (m : Nat) (h : G) (f : G → R) :
    pureDiff (m+1) h f=pureDiff m h (delta h f) := by
  rw [pureDiff,List.replicate_succ',mixed_append]
  rfl

/-- Restriction to any arithmetic sequence commutes with pure differences. -/
theorem diffN_along (m : Nat) (h x : G) (f : G → R) :
    diffN m (fun n => f (x+n • h)) = fun n => pureDiff m h f (x+n • h) := by
  induction m generalizing f with
  | zero => rfl
  | succ m ih =>
    have he : diff (fun n => f (x+n • h))=fun n => delta h f (x+n • h) := by
      funext n
      unfold diff delta
      have hx : x+(n+1) • h=(x+n • h)+h := by
        simp only [← IntModule.zsmul_natCast_eq_nsmul,Int.natCast_add,Int.natCast_one,IntModule.add_zsmul,IntModule.one_zsmul]
        grind
      change f (x+(n+1) • h)-f (x+n • h)=f (x+n • h+h)-f (x+n • h)
      rw [hx]
    simp only [diffN,he,ih,pure_succ_right]

theorem diffN_sub (m : Nat) (f g : Nat → R) :
    diffN m (fun n => f n-g n)=fun n => diffN m f n-diffN m g n := by
  induction m generalizing f g with
  | zero => rfl
  | succ m ih =>
    have he : diff (fun n => f n-g n)=fun n => diff f n-diff g n := by
      funext n; unfold diff; grind
    simp only [diffN,he,ih]

/-- Pure differences in the quotient index and mixed differences in the
real position commute when the family is evaluated diagonally. -/
theorem diffN_mixed (m : Nat) (hs : List X) (f : Nat → X → R) (x : X) (n : Nat) :
    diffN m (fun k => mixed hs (f k) x) n=
      mixed hs (fun y => diffN m (fun k => f k y) n) x := by
  induction hs generalizing x with
  | nil => rfl
  | cons h hs ih =>
    simp only [mixed,delta,diffN_sub,ih]

theorem diagonal_zero {m : Nat} (q : X → G) (g : G → X → R)
    (hz : ∀ y c d,pureDiff m d (fun z => g z y) c=0)
    (hs : List X) (x : X) :
    ∀ n, diffN m (fun n => mixed hs (fun y => g (n • q y) y) x) n=0 := by
  have h : ∀ y, diffN m (fun n => g (n • q y) y)=fun _ => 0 := by
    intro y
    funext n
    have h₁ := congrFun (diffN_along m (q y) 0 (fun z => g z y)) n
    change diffN m (fun n => g (0+n • q y) y) n = pureDiff m (q y) (fun z => g z y) (0+n • q y) at h₁
    have he : (fun n : Nat => g (0+n • q y) y)=(fun n => g (n • q y) y) := by
      funext k; have hh : (0 : G)+k • q y=k • q y := by grind
      rw [hh]
    rw [he,hz] at h₁
    exact h₁
  intro n
  -- Commutation is pointwise in the free sequence index.
  have he : diffN m (fun k => mixed hs (fun y => g (k • q y) y) x) n =
      mixed hs (fun y => diffN m (fun k => g (k • q y) y) n) x := by
    exact diffN_mixed m hs _ x n
  rw [he]
  have hn : (fun y => diffN m (fun k => g (k • q y) y) n) = (fun _ => (0 : R)) := by
    funext y; exact congrFun (h y) n
  rw [hn,mixed_zero]

end Frechet

namespace Frechet
open Lean.Grind Std
variable {G X R : Type} [IntModule G] [IntModule X] [Field R]
variable [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

/-- Exact cancellation of the quotient-polynomial component; boundedness
only for the family indexed by natural N is needed. -/
theorem diagonal_cancel (ha : Archimedean (R := R)) {m : Nat}
    (q : X → G) (g : G → X → R)
    (hz : ∀ y c d,pureDiff m d (fun z => g z y) c=0)
    (hs : List X) (x : X)
    (hb : bounded (fun n => mixed hs (fun y => g (n • q y) y) x)) :
    mixed hs (fun y => g (q y) y) x=mixed hs (g 0) x := by
  have hc := bounded_zero_diff_constant ha m
    (fun n => mixed hs (fun y => g (n • q y) y) x) hb (diagonal_zero q g hz hs x) 1
  have h1 : (fun y => g ((1 : Nat) • q y) y)=(fun y => g (q y) y) := by
    funext y
    rw [← IntModule.zsmul_natCast_eq_nsmul]; exact congrArg (fun z => g z y) (IntModule.one_zsmul _)
  have h0 : (fun y => g ((0 : Nat) • q y) y)=g 0 := by
    funext y
    rw [← IntModule.zsmul_natCast_eq_nsmul]; exact congrArg (fun z => g z y) (IntModule.zero_zsmul _)
  simpa only [h1,h0] using hc

#print axioms diagonal_cancel
end Frechet
