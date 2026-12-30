import Interpolation

namespace Frechet
open Lean.Grind Std
variable {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem diffN_shift (m k : Nat) (f : Nat → R) :
    diffN m (fun n => f (n+k)) = fun n => diffN m f (n+k) := by
  induction m generalizing f with
  | zero => rfl
  | succ m ih =>
    have h : diff (fun n => f (n+k))=fun n => diff f (n+k) := by
      funext n
      unfold diff
      have he : n+1+k=n+k+1 := by omega
      change f (n+1+k)-f (n+k)=f (n+k+1)-f (n+k)
      rw [he]
    simp only [diffN,h,ih]

variable [DecidableRel (α := R) (· ≤ ·)]
theorem even_zero_unique (ha : Archimedean (R := R)) (m : Nat) (f : Nat → R)
    (hz : ∀ n,diffN m f n=0) (he : ∀ n,f (2*n)=0) : ∀ n,f n=0 := by
  induction m generalizing f with
  | zero => exact hz
  | succ m ih =>
    let d := fun n => f (n+2)-f n
    have hd : d=(fun n => diff f (n+1)+diff f n) := by
      funext n; dsimp [d,diff]; grind
    have hdm : ∀ n,diffN m d n=0 := by
      intro n
      rw [hd,diffN_add,diffN_shift]
      have h₁ := hz (n+1)
      have h₂ := hz n
      change diffN m (diff f) (n+1)=0 at h₁
      change diffN m (diff f) n=0 at h₂
      simp only [h₁,h₂]; grind
    have hde : ∀ n,d (2*n)=0 := by
      intro n; dsimp [d]
      have h' : 2*n+2=2*(n+1) := by omega
      rw [h',he,he]; grind
    have hperiod : ∀ n,f (n+2)=f n := by
      intro n
      have h := ih d hdm hde n
      change f (n+2)-f n=0 at h
      grind
    have hb : bounded f := by
      let C := magnitude (f 0)+magnitude (f 1)
      refine ⟨C,?_⟩
      have h0 := mag_bounds (f 0)
      have h1 := mag_bounds (f 1)
      have hp0 := mag_nonneg (f 0)
      have hp1 := mag_nonneg (f 1)
      intro n
      have hb : f n=f 0 ∨ f n=f 1 := by
        induction n using Nat.strongRecOn with
        | ind n ih =>
          cases n with
          | zero => exact Or.inl rfl
          | succ n =>
            cases n with
            | zero => exact Or.inr rfl
            | succ n => rw [hperiod n]; exact ih n (by omega)
      unfold within at *
      dsimp [C]
      rcases hb with h | h <;> rw [h] <;> grind
    intro n
    exact (bounded_zero_diff_constant ha (m+1) f hb hz n).trans (he 0)


/-- Values of a function with vanishing m-th pure differences on both
meshes are determined on the fine grid by its first m coarse-grid values. -/
theorem grid_zero_unique (ha : Archimedean (R := R)) (m : Nat) (u : R → R)
    (x h : R) (hz1 : ∀ y,pureDiff m h u y=0) (hz2 : ∀ y,pureDiff m (h+h) u y=0)
    (he : ∀ j : Nat,j<m → u (x+(2*j) • h)=0) : ∀ n : Nat,u (x+n • h)=0 := by
  let f := fun n : Nat => u (x+n • h)
  have hf : ∀ n,diffN m f n=0 := by
    intro n
    change diffN m (fun n => u (x+n • h)) n=0
    rw [diffN_along]; exact hz1 _
  have hEven : ∀ j, f (2*j)=u (x+j • (h+h)) := by
    intro j; dsimp [f]
    congr 1
    simp only [← IntModule.zsmul_natCast_eq_nsmul,Int.natCast_mul,
      IntModule.zsmul_add]
    grind
  have hfEven : ∀ n,diffN m (fun j => f (2*j)) n=0 := by
    have hh : (fun j => f (2*j))=(fun j => u (x+j • (h+h))) := funext hEven
    intro n; rw [hh,diffN_along]; exact hz2 _
  have heAll : ∀ n,f (2*n)=0 := by
    intro n
    have hbound := zero_initial_bound m n (fun j => f (2*j)) 0
      (IsPreorder.le_refl _) he (fun j hj => by rw [hfEven]; unfold within; grind) n (Nat.le_refl _)
    unfold within at hbound
    grind
  exact even_zero_unique ha m f hf heAll

#print axioms grid_zero_unique
end Frechet
