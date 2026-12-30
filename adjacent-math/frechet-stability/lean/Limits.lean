import Difference

namespace Frechet
open Lean.Grind Std
variable {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

def near (x y ε : R) : Prop := -ε < x-y ∧ x-y < ε
def converges (u : Nat → R) (x : R) : Prop :=
  ∀ ε : R, 0<ε → ∃ N, ∀ n, N≤n → near (u n) x ε

def continuousAt (f : R → R) (x : R) : Prop :=
  ∀ ε : R, 0<ε → ∃ δ : R, 0<δ ∧ ∀ y, near y x δ → near (f y) (f x) ε

theorem lim_const (x : R) : converges (fun _ => x) x := by
  intro ε hε; refine ⟨0,?_⟩
  intro n hn; unfold near; grind

theorem lim_add {u v : Nat → R} {a b : R} (hu : converges u a) (hv : converges v b) :
    converges (fun n => u n+v n) (a+b) := by
  intro ε hε
  have hh : 0<ε/2 := by
    have h₂ : (0:R)<2 := by grind
    have h₃ : 0< (2:R)⁻¹ := by
      by_cases h : (0:R)<(2:R)⁻¹
      · exact h
      · have he : (2:R)*(2:R)⁻¹=1 := by grind
        have hm := OrderedRing.mul_le_mul_of_nonneg_left (show (2:R)⁻¹≤0 by grind) (show 0≤(2:R) by grind)
        grind
    rw [Field.div_eq_mul_inv]
    exact OrderedRing.mul_pos hε h₃
  obtain ⟨N,hN⟩ := hu (ε/2) hh
  obtain ⟨M,hM⟩ := hv (ε/2) hh
  refine ⟨max N M,?_⟩
  intro n hn
  have h₁ := hN n (by omega)
  have h₂ := hM n (by omega)
  have he : ε/2+ε/2=ε := by grind
  unfold near at *
  grind

theorem lim_neg {u : Nat → R} {a : R} (hu : converges u a) :
    converges (fun n => -u n) (-a) := by
  intro ε hε
  obtain ⟨N,hN⟩ := hu ε hε
  refine ⟨N,?_⟩
  intro n hn
  have hh := hN n hn
  unfold near at *; grind

theorem lim_sub {u v : Nat → R} {a b : R} (hu : converges u a) (hv : converges v b) :
    converges (fun n => u n-v n) (a-b) := by
  have h := lim_add hu (lim_neg hv)
  have hu' : (fun n => u n-v n)=(fun n => u n + -v n) := by funext n; grind
  rw [hu']
  have hb : a-b=a + -b := by grind
  rwa [hb]

theorem lim_upper {u v : Nat → R} {a b : R} (hu : converges u a) (hv : converges v b)
    (h : ∃ N, ∀ n,N≤n → u n≤v n) : a≤b := by
  by_cases hab : a≤b
  · exact hab
  · exfalso
    have hc := lim_sub hu hv
    have hpos : 0<a-b := by grind
    obtain ⟨N,hN⟩ := hc (a-b) hpos
    obtain ⟨M,hM⟩ := h
    have hn := hN (max N M) (Nat.le_max_left _ _)
    have hm := hM (max N M) (Nat.le_max_right _ _)
    unfold near at hn
    grind

theorem lim_unique {u : Nat → R} {a b : R} (ha : converges u a) (hb : converges u b) : a=b := by
  have h₁ := lim_upper ha hb ⟨0,fun _ _ => IsPreorder.le_refl _⟩
  have h₂ := lim_upper hb ha ⟨0,fun _ _ => IsPreorder.le_refl _⟩
  grind

theorem lim_bound {u v : Nat → R} {a b : R} (hu : converges u a) (hv : converges v b)
    (h : ∃ N,∀ n,N≤n → -v n≤u n ∧ u n≤v n) : -b≤a ∧ a≤b := by
  obtain ⟨N,hN⟩ := h
  exact ⟨lim_upper (lim_neg hv) hu ⟨N,fun n hn => (hN n hn).1⟩,
    lim_upper hu hv ⟨N,fun n hn => (hN n hn).2⟩⟩

omit [LE R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem lim_continuous {u : Nat → R} {a : R} {f : R → R}
    (hu : converges u a) (hf : continuousAt f a) :
    converges (fun n => f (u n)) (f a) := by
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := hf ε hε
  obtain ⟨N,hN⟩ := hu δ hδ
  exact ⟨N,fun n hn => hd _ (hN n hn)⟩

/-- A finite number of converging sampled values suffices for convergence
of their actual m-th difference, with no uniform continuity premise. -/
theorem lim_diffN (m : Nat) (f : Nat → Nat → R) (g : Nat → R)
    (h : ∀ j,j≤m → converges (fun n => f n j) (g j)) :
    converges (fun n => diffN m (f n) 0) (diffN m g 0) := by
  induction m generalizing f g with
  | zero => exact h 0 (by omega)
  | succ m ih =>
    apply ih
    intro j hj
    exact lim_sub (h (j+1) (by omega)) (h j (by omega))

def stepPoint (x h : R) : Nat → R
  | 0 => x
  | n+1 => stepPoint x h n+h

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem stepPoint_eq (x h : R) (n : Nat) : stepPoint x h n=x+n • h := by
  induction n with
  | zero =>
    simp only [stepPoint]
    rw [← IntModule.zsmul_natCast_eq_nsmul]
    change x=x+(0:Int) • h
    rw [IntModule.zero_zsmul,AddCommMonoid.add_zero]
  | succ n ih =>
    simp only [stepPoint,ih,← IntModule.zsmul_natCast_eq_nsmul,Int.natCast_add,Int.natCast_one,
      IntModule.add_zsmul,IntModule.one_zsmul]
    grind

theorem lim_stepPoint {u v : Nat → R} {a b : R} (hu : converges u a) (hv : converges v b)
    (j : Nat) : converges (fun n => stepPoint (u n) (v n) j) (stepPoint a b j) := by
  induction j with
  | zero => exact hu
  | succ j ih => exact lim_add ih hv

theorem pure_sample (m : Nat) (x h : R) (f : R → R) :
    diffN m (fun j => f (stepPoint x h j)) 0=pureDiff m h f x := by
  have he : (fun j => f (stepPoint x h j))=fun j => f (x+j • h) := by
    funext j; rw [stepPoint_eq]
  rw [he,diffN_along]
  congr 1; grind

/-- Open interval conditions encoded by convexity and actual neighbourhoods.
This works on bounded or unbounded intervals alike. -/
structure OpenInterval (R : Type) [Field R] [LE R] [LT R] where
  contains : R → Prop
  isOpen : ∀ x, contains x → ∃ ε : R, 0<ε ∧ ∀ y,near y x ε → contains y
  convex : ∀ {x y z}, contains x → contains z → x≤y → y≤z → contains y

omit [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem lim_inside (I : OpenInterval R) {u : Nat → R} {a : R}
    (hu : converges u a) (ha : I.contains a) :
    ∃ N,∀ n,N≤n → I.contains (u n) := by
  obtain ⟨ε,hε,hI⟩ := I.isOpen a ha
  obtain ⟨N,hN⟩ := hu ε hε
  exact ⟨N,fun n hn => hI _ (hN n hn)⟩

theorem sample_inside (I : OpenInterval R) {x h : R} (hh : 0≤h) {j m : Nat}
    (hj : j≤m) (h₁ : I.contains x) (h₂ : I.contains (stepPoint x h m)) :
    I.contains (stepPoint x h j) := by
  have hmono : ∀ a b : Nat,a≤b → stepPoint x h a≤stepPoint x h b := by
    intro a b hab
    induction b with
    | zero =>
      have : a=0 := by omega
      subst a; grind
    | succ b ih =>
      by_cases h' : a≤b
      · have hi := ih h'
        simp only [stepPoint]; grind
      · have : a=b+1 := by omega
        subst a; grind
  exact I.convex h₁ h₂ (hmono 0 j (Nat.zero_le _)) (hmono j m hj)

#print axioms lim_diffN
#print axioms lim_bound
end Frechet
