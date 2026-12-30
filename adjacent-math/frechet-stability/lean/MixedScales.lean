import DyadicQuotient

namespace Frechet
open Lean.Grind Std
variable {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

def sumN (f : Nat → R) : Nat → R
  | 0 => 0
  | n+1 => sumN f n+f n

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem sumN_split (f : Nat → R) (k n : Nat) :
    sumN f (k+n)=sumN f k+sumN (fun j => f (k+j)) n := by
  induction n with
  | zero => simp [sumN]; grind
  | succ n ih =>
    change sumN f (k+n)+f (k+n)=sumN f k+(sumN (fun j => f (k+j)) n+f (k+n))
    rw [ih]; grind

theorem sumN_mono {f g : Nat → R} (n : Nat) (h : ∀ j,j<n → f j≤g j) : sumN f n≤sumN g n := by
  induction n with
  | zero => exact IsPreorder.le_refl _
  | succ n ih =>
    have h₁ := ih (fun j hj => h j (by omega))
    have h₂ := h n (by omega)
    change sumN f n+f n≤sumN g n+g n
    grind

theorem geom_partial_bound {ρ : R} (hp : 0<ρ) (hl : ρ<1) (n : Nat) :
    sumN (powerBound ρ) n≤1/(1-ρ) := by
  have hh : sumN (powerBound ρ) n=geomTail 1 ρ 0-geomTail 1 ρ n := by
    induction n with
    | zero => simp [sumN]; grind
    | succ n ih =>
      have ht := geomTail_step 1 ρ hl n
      simp only [sumN,ih]
      grind
  rw [hh]
  have h := geomTail_nonneg (C := (1:R)) (by grind) hp hl n
  have he : geomTail 1 ρ 0=1/(1-ρ) := by unfold geomTail; simp [powerBound]; grind
  rw [he]; grind

/-- Uniform summation across a crossover scale. The small-step and
large-step sides decay at possibly different geometric rates. -/
theorem two_tail_bound (w : Nat → R) (K : Nat) {ρ τ : R}
    (hp : 0<ρ) (hl : ρ<1) (ht : 0<τ) (htl : τ<1)
    (_hw : ∀ k,0≤w k)
    (hpre : ∀ k,k<K → w k≤powerBound τ (K-k))
    (hpost : ∀ k,K≤k → w k≤powerBound ρ (k-K)) :
    ∀ n,sumN w n≤1/(1-τ)+1/(1-ρ) := by
  have hpre' : ∀ n,n≤K → sumN w n≤geomTail 1 τ (K-n+1)-geomTail 1 τ (K+1) := by
    intro n hn
    induction n with
    | zero => simp [sumN]; grind
    | succ n ih =>
      have h₁ := ih (by omega)
      have h₂ := hpre n (by omega)
      have hs := geomTail_step 1 τ htl (K-n)
      have he : K-(n+1)+1=K-n := by omega
      rw [he]
      simp only [sumN]
      grind
  have hpreB : ∀ n,n≤K → sumN w n≤1/(1-τ) := by
    intro n hn
    have h := hpre' n hn
    have hx := geomTail_nonneg (C := (1:R)) (by grind) ht htl (K+1)
    have ha := geom_partial_bound ht htl (K-n+1)
    -- every geometric tail is bounded by its initial value
    have hmono : ∀ j,geomTail 1 τ j≤geomTail 1 τ 0 := by
      intro j
      induction j with
      | zero => exact IsPreorder.le_refl _
      | succ j ih =>
        have he := geomTail_step 1 τ htl j
        have hnn := powerBound_nonneg (show 0≤τ by grind) j
        grind
    have hh := hmono (K-n+1)
    have he : geomTail 1 τ 0=1/(1-τ) := by unfold geomTail; simp [powerBound]; grind
    rw [he] at hh
    grind
  intro n
  by_cases hn : n≤K
  · have h := hpreB n hn
    have hh : 0≤1/(1-ρ) := by rw [Field.div_eq_mul_inv]; exact OrderedRing.mul_nonneg (by grind) (show 0≤(1-ρ)⁻¹ by have := inv_pos (show 0<1-ρ by grind); grind)
    grind
  · have hn' : n=K+(n-K) := by omega
    rw [hn',sumN_split]
    have h₁ := hpreB K (Nat.le_refl _)
    have h₂ := sumN_mono (f := fun j => w (K+j)) (g := powerBound ρ) (n-K)
      (fun j hj => by have h := hpost (K+j) (by omega); simpa using h)
    have h₃ := geom_partial_bound hp hl (n-K)
    grind

def prodR : List R → R
  | [] => 1
  | x::xs => x*prodR xs

theorem prodR_unit (xs : List R) (h : ∀ x∈xs,0≤x ∧ x≤1) :
    0≤prodR xs ∧ prodR xs≤1 := by
  induction xs with
  | nil => simp [prodR]; grind
  | cons x xs ih =>
    have hx := h x (by simp)
    have hs := ih (fun a ha => h a (by simp [ha]))
    constructor
    · exact OrderedRing.mul_nonneg hx.1 hs.1
    · have hm := OrderedRing.mul_le_mul_of_nonneg_left hs.2 hx.1
      change x*prodR xs≤1
      grind

theorem prodR_keep (xs : List R) (h : ∀ x∈xs,0≤x ∧ x≤1) {w : R} (hw : w∈xs) :
    prodR xs≤w := by
  induction xs with
  | nil => simp at hw
  | cons x xs ih =>
    have hx := h x (by simp)
    have hs : ∀ a∈xs,0≤a ∧ a≤1 := fun a ha => h a (by simp [ha])
    have hprod := prodR_unit xs hs
    rcases List.mem_cons.mp hw with rfl | hw
    · have hm := OrderedRing.mul_le_mul_of_nonneg_left hprod.2 hx.1
      change w*prodR xs≤w
      grind
    · have hm := OrderedRing.mul_le_mul_of_nonneg_right hx.2 hprod.1
      have hh := ih hs hw
      change x*prodR xs≤w
      grind

/-- The paper's product of factors can be bounded by a single selected
factor provided each lies between zero and one; its crossover tail then
gives the uniform sum bound. -/
theorem normalized_scale_sum (weights : Nat → List R) (w : Nat → R) (K : Nat)
    {ρ τ : R} (hp : 0<ρ) (hl : ρ<1) (ht : 0<τ) (htl : τ<1)
    (hu : ∀ k a,a∈weights k → 0≤a ∧ a≤1) (hw : ∀ k,w k∈weights k)
    (hpre : ∀ k,k<K → w k≤powerBound τ (K-k))
    (hpost : ∀ k,K≤k → w k≤powerBound ρ (k-K)) :
    ∀ n,sumN (fun k => prodR (weights k)) n≤1/(1-τ)+1/(1-ρ) := by
  intro n
  have h₁ := sumN_mono n (fun k _ => prodR_keep (weights k) (hu k) (hw k))
  have h₂ := two_tail_bound w K hp hl ht htl (fun k => (hu k _ (hw k)).1) hpre hpost n
  grind

theorem sumN_within (f g : Nat → R) (n : Nat)
    (h : ∀ k,k<n → within (g k) (f k)) : within (sumN g n) (sumN f n) := by
  induction n with
  | zero => simp [sumN,within]; grind
  | succ n ih =>
    have h₁ := ih (fun k hk => h k (by omega))
    have h₂ := h n (by omega)
    unfold within at *
    simp only [sumN]
    grind

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem sumN_scale (C : R) (f : Nat → R) (n : Nat) :
    sumN (fun k => C*f k) n=C*sumN f n := by
  induction n with
  | zero => simp [sumN]; grind
  | succ n ih => simp only [sumN,ih]; grind

/-- Given the paper's per-scale derivative/product estimate and convergence
of the partial mixed differences, all scale summation is now internalized.
The constant is independent of the crossover index and individual steps.
No smooth approximation or Whitney theorem is assumed proved here. -/
theorem mixed_scale_limit (weights : Nat → List R) (w : Nat → R) (K : Nat)
    {ρ τ : R} (hp : 0<ρ) (hl : ρ<1) (ht : 0<τ) (htl : τ<1)
    (hu : ∀ k a,a∈weights k → 0≤a ∧ a≤1) (hw : ∀ k,w k∈weights k)
    (hpre : ∀ k,k<K → w k≤powerBound τ (K-k))
    (hpost : ∀ k,K≤k → w k≤powerBound ρ (k-K))
    (C : R) (hC : 0≤C) (v : Nat → R) (a : R)
    (hv : ∀ k,within (C*prodR (weights k)) (v k))
    (hlim : converges (sumN v) a) :
    within (C*(1/(1-τ)+1/(1-ρ))) a := by
  have hh : ∀ n, within (C*(1/(1-τ)+1/(1-ρ))) (sumN v n) := by
    intro n
    have h₁ := sumN_within v (fun k => C*prodR (weights k)) n (fun k _ => hv k)
    have h₂ := OrderedRing.mul_le_mul_of_nonneg_left
      (normalized_scale_sum weights w K hp hl ht htl hu hw hpre hpost n) hC
    rw [sumN_scale] at h₁
    unfold within at *; grind
  exact lim_bound hlim (lim_const _) ⟨0,fun n _ => hh n⟩

#print axioms mixed_scale_limit

theorem lim_mixed (hs : List R) (f : Nat → R → R) (g : R → R)
    (hl : ∀ x,converges (fun n => f n x) (g x)) (x : R) :
    converges (fun n => mixed hs (f n) x) (mixed hs g x) := by
  induction hs generalizing x with
  | nil => exact hl x
  | cons h hs ih =>
    simp only [mixed,delta]
    exact lim_sub (ih (x+h)) (ih x)

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem mixed_sumN (hs : List R) (v : Nat → R → R) (n : Nat) (x : R) :
    mixed hs (fun y => sumN (fun j => v j y) n) x=
      sumN (fun j => mixed hs (v j) x) n := by
  induction n with
  | zero => exact congrFun (mixed_zero hs) x
  | succ n ih =>
    change mixed hs (fun y => sumN (fun j => v j y) n+v n y) x=
      sumN (fun j => mixed hs (v j) x) n+mixed hs (v n) x
    rw [mixed_add]
    change mixed hs (fun y => sumN (fun j => v j y) n) x+mixed hs (v n) x=_
    rw [ih]

/-- Connect the normalized-scale series bound to actual mixed differences.
The analytic input is a convergent smoothing expansion and the
per-scale estimate, with its selected geometric weight. -/
theorem mixed_from_smoothing (hs : List R) (x : R) (V : Nat → R → R) (p g : R → R)
    (hl : ∀ y,converges (fun n => p y+sumN (fun j => V j y) n) (g y))
    (hp0 : mixed hs p x=0)
    (weights : Nat → List R) (w : Nat → R) (K : Nat)
    {ρ τ : R} (hp : 0<ρ) (hρ : ρ<1) (ht : 0<τ) (hτ : τ<1)
    (hu : ∀ k a,a∈weights k → 0≤a ∧ a≤1) (hw : ∀ k,w k∈weights k)
    (hpre : ∀ k,k<K → w k≤powerBound τ (K-k))
    (hpost : ∀ k,K≤k → w k≤powerBound ρ (k-K))
    (C : R) (hC : 0≤C)
    (hV : ∀ k,within (C*prodR (weights k)) (mixed hs (V k) x)) :
    within (C*(1/(1-τ)+1/(1-ρ))) (mixed hs g x) := by
  have hh := lim_mixed hs (fun n y => p y+sumN (fun j => V j y) n) g hl x
  have he : (fun n => mixed hs (fun y => p y+sumN (fun j => V j y) n) x)=
      sumN (fun j => mixed hs (V j) x) := by
    funext n
    rw [mixed_add]
    change mixed hs p x+mixed hs (fun y => sumN (fun j => V j y) n) x=_
    rw [hp0,mixed_sumN]; grind
  rw [he] at hh
  exact mixed_scale_limit weights w K hp hρ ht hτ hu hw hpre hpost C hC _ _ hV hh

#print axioms mixed_from_smoothing
end Frechet
