import Refinement

namespace Frechet
open Lean.Grind Std
variable {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]
variable [DecidableEq R] [DecidableRel (α := R) (· ≤ ·)]

omit [DecidableEq R] in
theorem lim_mul {u v : Nat → R} {a b : R} (hu : converges u a) (hv : converges v b) :
    converges (fun n => u n*v n) (a*b) := by
  intro ε he
  let A := magnitude a+1
  let B := magnitude b
  let den : R := A+B+1
  have hA : 0<A := by dsimp [A]; have := mag_nonneg a; grind
  have hB : 0≤B := mag_nonneg b
  have hd : 0<den := by dsimp [den]; grind
  let δ := ε/den
  have hδ : 0<δ := by
    dsimp [δ]
    rw [Field.div_eq_mul_inv]
    exact OrderedRing.mul_pos he (inv_pos hd)
  have hδε : δ*den=ε := by dsimp [δ]; grind
  obtain ⟨N,hN⟩ := hu 1 (OrderedRing.zero_lt_one)
  obtain ⟨M,hM⟩ := hu δ hδ
  obtain ⟨K,hK⟩ := hv δ hδ
  refine ⟨max N (max M K),?_⟩
  intro n hn
  have hp := hN n (by omega)
  have hu' := hM n (by omega)
  have hv' := hK n (by omega)
  have hm := mag_bounds a
  have huB : within A (u n) := by unfold near at hp; unfold within at hm ⊢; dsimp [A]; grind
  have hdu : within δ (u n-a) := by unfold near at hu'; unfold within; grind
  have hdv : within δ (v n-b) := by unfold near at hv'; unfold within; grind
  have h₁ := within_mul huB hdv (show 0≤A by grind)
  have h₂ := within_mul hdu (mag_bounds b) (show 0≤δ by grind)
  change within (A*δ) (u n*(v n-b)) at h₁
  change within (δ*B) ((u n-a)*b) at h₂
  have hh : u n*v n-a*b=u n*(v n-b)+(u n-a)*b := by grind
  have hlt : A*δ+δ*B<ε := by
    have heq : δ*den=A*δ+δ*B+δ := by dsimp [den]; grind
    grind
  unfold near within at *
  rw [hh]
  grind

omit [DecidableEq R] in
theorem linProduct_lim (ns : List R) {u : Nat → R} {x : R} (hu : converges u x) :
    converges (fun n => linProduct ns (u n)) (linProduct ns x) := by
  induction ns with
  | nil => exact lim_const _
  | cons a ns ih => exact lim_mul (lim_sub hu (lim_const a)) ih

theorem basis_lim (ns : List R) (a : R) {u : Nat → R} {x : R} (hu : converges u x) :
    converges (fun n => basis ns a (u n)) (basis ns a x) :=
  lim_mul (lim_const _) (linProduct_lim _ hu)

theorem interpAux_lim (ns as : List R) (f : R → R) {u : Nat → R} {x : R} (hu : converges u x) :
    converges (fun n => interpolateAux ns f as (u n)) (interpolateAux ns f as x) := by
  induction as with
  | nil => exact lim_const _
  | cons a as ih => exact lim_add (lim_mul (lim_const (f a)) (basis_lim ns a hu)) ih

theorem interpolation_lim (ns : List R) (f : R → R) {u : Nat → R} {x : R} (hu : converges u x) :
    converges (fun n => interpolate ns f (u n)) (interpolate ns f x) :=
  interpAux_lim ns ns f hu

omit [DecidableEq R] [DecidableRel (α := R) (· ≤ ·)] in
theorem sequential_continuity (ha : Archimedean (R := R)) (f : R → R) (x : R)
    (h : ∀ u : Nat → R,converges u x → converges (fun n => f (u n)) (f x)) :
    continuousAt f x := by
  classical
  intro ε he
  by_cases h' : ∃ δ : R,0<δ ∧ ∀ y,near y x δ → near (f y) (f x) ε
  · exact h'
  · exfalso
    have hn : ∀ n : Nat,∃ y,near y x (radius n) ∧ ¬ near (f y) (f x) ε := by
      intro n
      by_cases hh : ∃ y,near y x (radius n) ∧ ¬ near (f y) (f x) ε
      · exact hh
      · exfalso
        apply h'
        refine ⟨radius n,radius_pos _,?_⟩
        intro y hy
        by_cases hz : near (f y) (f x) ε
        · exact hz
        · exact False.elim (hh ⟨y,hy,hz⟩)
    let u := fun n => Classical.choose (hn n)
    have hu : ∀ n,near (u n) x (radius n) ∧ ¬ near (f (u n)) (f x) ε :=
      fun n => Classical.choose_spec (hn n)
    have hl : converges u x := by
      intro d hd
      obtain ⟨N,hN⟩ := radius_lim ha d hd
      refine ⟨N,?_⟩
      intro n hn
      have h₁ := (hu n).1
      have h₂ := hN n hn
      unfold near at *; grind
    obtain ⟨N,hN⟩ := h u hl ε he
    exact (hu N).2 (hN N (Nat.le_refl _))

theorem interpolation_continuous (ha : Archimedean (R := R)) (ns : List R) (f : R → R) (x : R) :
    continuousAt (interpolate ns f) x :=
  sequential_continuity ha _ _ (fun _ hu => interpolation_lim ns f hu)

end Frechet
