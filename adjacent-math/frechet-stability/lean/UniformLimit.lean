import DyadicGrid

namespace Frechet
open Lean.Grind Std
variable {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

omit [LawfulOrderLT R] in
theorem power_pos {a : R} (ha : 0<a) (n : Nat) : 0<powerBound a n := by
  induction n with
  | zero => exact OrderedRing.zero_lt_one
  | succ n ih => exact OrderedRing.mul_pos ha ih

theorem inv_power_mul {a : R} (ha : a≠0) (n : Nat) :
    powerBound a⁻¹ n*powerBound a n=1 := by
  induction n with
  | zero => simp [powerBound]; grind
  | succ n ih =>
    simp only [powerBound]
    have he := Field.inv_mul_cancel ha
    grind

theorem bernoulli_count {a : R} (ha : 0≤a) (n : Nat) :
    1+countR n*a≤powerBound (1+a) n := by
  induction n with
  | zero => simp [countR,powerBound]; grind
  | succ n ih =>
    have h₁ : 0≤1+a := by grind
    have h₂ := OrderedRing.mul_le_mul_of_nonneg_left ih h₁
    have h₃ := OrderedRing.mul_nonneg (count_nonneg (R := R) n) ha
    have h₄ := OrderedRing.mul_nonneg h₃ ha
    simp only [countR,powerBound]
    have h₅ : (1+a)*(1+countR n*a) = 1+(countR n+1)*a+(countR n*a)*a := by grind
    rw [h₅] at h₂
    grind

/-- Actual geometric convergence over an Archimedean ordered field. -/
theorem power_lim (ha : Archimedean (R := R)) {ρ : R} (hp : 0<ρ) (hl : ρ<1) :
    converges (powerBound ρ) 0 := by
  have hn : ρ≠0 := by grind
  have hi := inv_pos hp
  have hmul := OrderedRing.mul_lt_mul_of_pos_right hl hi
  rw [Field.mul_inv_cancel hn] at hmul
  let a := ρ⁻¹-1
  have hap : 0<a := by dsimp [a]; grind
  have hEq : 1+a=ρ⁻¹ := by dsimp [a]; grind
  intro ε hε
  obtain ⟨N,hN⟩ := ha (ε⁻¹/a)
  refine ⟨N,?_⟩
  intro n hNn
  have hcount := count_mono (R := R) hNn
  have hcnt : ε⁻¹/a<countR n := by grind
  have hm := OrderedRing.mul_lt_mul_of_pos_right hcnt hap
  have heq : ε⁻¹/a*a=ε⁻¹ := by grind
  rw [heq] at hm
  have hber := bernoulli_count (show 0≤a by grind) n
  rw [hEq] at hber
  have hlt : ε⁻¹<powerBound ρ⁻¹ n := by grind
  have hpn := power_pos hp n
  have hmult := OrderedRing.mul_lt_mul_of_pos_right hlt hpn
  rw [inv_power_mul hn] at hmult
  have hmm := OrderedRing.mul_lt_mul_of_pos_left hmult hε
  have he : ε*(ε⁻¹*powerBound ρ n)=powerBound ρ n := by grind
  rw [he] at hmm
  unfold near; grind

theorem lim_const_mul {u : Nat → R} {a c : R} (hu : converges u a) :
    converges (fun n => c*u n) (c*a) := by
  classical
  exact lim_mul (lim_const c) hu

/-- Explicit geometric-tail telescoping control for any 0<ρ<1. -/
def geomTail (C ρ : R) (n : Nat) := C/(1-ρ)*powerBound ρ n

theorem geomTail_nonneg {C ρ : R} (hC : 0≤C) (hp : 0<ρ) (hl : ρ<1) (n : Nat) :
    0≤geomTail C ρ n := by
  unfold geomTail
  have h := inv_pos (show 0<1-ρ by grind)
  rw [Field.div_eq_mul_inv]
  exact OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hC (show 0≤(1-ρ)⁻¹ by grind))
    (show 0≤powerBound ρ n by exact powerBound_nonneg (show 0≤ρ by grind) n)

theorem geomTail_lim (ha : Archimedean (R := R)) (C : R) {ρ : R} (hp : 0<ρ) (hl : ρ<1) :
    converges (geomTail C ρ) 0 := by
  have h := lim_const_mul (c := C/(1-ρ)) (power_lim ha hp hl)
  have he : C/(1-ρ)*0=0 := by grind
  rwa [he] at h

theorem geomTail_step (C ρ : R) (hl : ρ<1) (n : Nat) :
    geomTail C ρ n-geomTail C ρ (n+1)=C*powerBound ρ n := by
  unfold geomTail
  simp only [powerBound]
  have h : 1-ρ≠0 := by grind
  have h' := Field.mul_inv_cancel h
  grind

def cauchy (u : Nat → R) : Prop :=
  ∀ ε : R,0<ε → ∃ N,∀ n m,N≤n → N≤m → near (u n) (u m) ε

/-- Completeness is the sole real-field axiom needed for this limit step;
used as a property of the ordered field, never as an unproved custom axiom. -/
def SequentialComplete : Prop := ∀ u : Nat → R,cauchy u → ∃ x,converges u x

theorem telescoping_tail (u T : Nat → R) (N : Nat)
    (_hT : ∀ n,0≤T n)
    (hstep : ∀ n,N≤n → within (T n-T (n+1)) (u (n+1)-u n)) :
    ∀ i j,N≤i → i≤j → within (T i-T j) (u j-u i) := by
  intro i j hi hij
  induction j with
  | zero =>
    have hz : i=0 := by omega
    subst i; unfold within; grind
  | succ j ih =>
    by_cases hj : i≤j
    · have h₁ := ih hj
      have h₂ := hstep j (by omega)
      unfold within at *; grind
    · have he : i=j+1 := by omega
      subst i; unfold within; grind

theorem cauchy_tail (u T : Nat → R) (N : Nat)
    (hT : ∀ n,0≤T n) (hlim : converges T 0)
    (hstep : ∀ n,N≤n → within (T n-T (n+1)) (u (n+1)-u n)) :
    cauchy u := by
  intro ε hε
  obtain ⟨M,hM⟩ := hlim ε hε
  refine ⟨max M N,?_⟩
  intro i j hi hj
  by_cases hij : i≤j
  · have h := telescoping_tail u T N hT hstep i j (by omega) hij
    have h₁ := hM i (by omega)
    have h₂ := hT j
    unfold within near at *; grind
  · have h := telescoping_tail u T N hT hstep j i (by omega) (by omega)
    have h₁ := hM j (by omega)
    have h₂ := hT i
    unfold within near at *; grind

/-- The limit of a telescoping tail stays within exactly the control T(n).
This is the uniform-in-x estimate used for the dyadic interpolants. -/
theorem limit_tail_bound (u T : Nat → R) (N : Nat) {x : R}
    (hT : ∀ n,0≤T n) (hlim : converges T 0)
    (hstep : ∀ n,N≤n → within (T n-T (n+1)) (u (n+1)-u n))
    (hu : converges u x) (i : Nat) (hi : N≤i) :
    within (T i) (x-u i) := by
  have h := lim_bound (lim_sub hu (lim_const (u i))) (lim_sub (lim_const (T i)) hlim)
    ⟨i,fun j hj => telescoping_tail u T N hT hstep i j hi hj⟩
  unfold within
  grind

/-- Generic uniform convergence of geometrically controlled refinements.
The family may be defined on any domain and need not be bounded globally. -/
theorem geometric_uniform_limit (ha : Archimedean (R := R)) (hc : SequentialComplete (R := R))
    {X : Type} (S : Nat → X → R) (J : X → Prop) (N : Nat) (C ρ : R)
    (hC : 0≤C) (hp : 0<ρ) (hl : ρ<1)
    (hstep : ∀ n,N≤n → ∀ x,J x → within (C*powerBound ρ n) (S (n+1) x-S n x)) :
    ∃ g : X → R, (∀ x,J x → converges (fun n => S n x) (g x)) ∧
      ∀ n,N≤n → ∀ x,J x → within (geomTail C ρ n) (g x-S n x) := by
  classical
  have hT : ∀ n,0≤geomTail C ρ n := geomTail_nonneg hC hp hl
  have htlim := geomTail_lim ha C hp hl
  have hstep' : ∀ x,J x → ∀ n,N≤n →
      within (geomTail C ρ n-geomTail C ρ (n+1)) (S (n+1) x-S n x) := by
    intro x hx n hn
    rw [geomTail_step C ρ hl]
    exact hstep n hn x hx
  have hconv : ∀ x,J x → ∃ y,converges (fun n => S n x) y :=
    fun x hx => hc _ (cauchy_tail _ _ N hT htlim (hstep' x hx))
  let g := fun x => if hx : J x then Classical.choose (hconv x hx) else 0
  have hg : ∀ x,J x → converges (fun n => S n x) (g x) := by
    intro x hx; dsimp [g]; rw [dite_eq_left hx]; exact Classical.choose_spec (hconv x hx)
  exact ⟨g,hg,fun n hn x hx => limit_tail_bound _ _ N hT htlim (hstep' x hx) (hg x hx) n hn⟩

#print axioms power_lim
#print axioms geometric_uniform_limit

variable [DecidableEq R] [DecidableRel (α := R) (· ≤ ·)]

noncomputable def dyadicInterpolants (ha : Archimedean (R := R)) (f : R → R)
    (m : Nat) (b h : R) (k : Nat) (x : R) :=
  gridInterp ha f m b (halfMesh h k) x

/-- The actual grid refinement theorem yields a locally uniform Cauchy
limit whenever the sample windows stay in the given open interval and
the modulus on grid scales decays geometrically. -/
theorem grid_uniform_limit (ha : Archimedean (R := R)) (hc : SequentialComplete (R := R))
    (I : OpenInterval R) (f ω : R → R) (m : Nat) (hm : 2≤m)
    (hf : PureBound I ω f m) (b h : R) (hh : 0<h) (J : R → Prop)
    (hJ : ∀ x,J x → b≤x) (N : Nat) (E ρ : R) (hE : 0≤E) (hp : 0<ρ) (hl : ρ<1)
    (hω : ∀ k,N≤k → 0≤ω (halfMesh h (k+1)) ∧ ω (halfMesh h (k+1))≤E*powerBound ρ k)
    (hwin : ∀ k,N≤k → ∀ x,J x →
      let a := baseAt b (halfMesh h k) (cell ha b (halfMesh h k) x)
      I.contains a ∧ I.contains (a+halfMesh h (k+1)*countR (2*m-1))) :
    ∃ g : R → R,
      (∀ x,J x → converges (fun k => dyadicInterpolants ha f m b h k x) (g x)) ∧
      ∀ k,N≤k → ∀ x,J x →
        within (geomTail (uniformRefinementConstant m*E) ρ k)
          (g x-dyadicInterpolants ha f m b h k x) := by
  apply geometric_uniform_limit ha hc _ J N _ ρ
    (OrderedRing.mul_nonneg (uniformConstant_nonneg _) hE) hp hl
  intro k hk x hx
  have hδ := halfMesh_pos hh (k+1)
  have hmesh := halfMesh_double h k
  obtain ⟨hleft,hright⟩ := hwin k hk x hx
  rw [← hmesh] at hleft hright
  have href := grid_refinement ha m hm I f ω hf b (halfMesh h (k+1)) x hδ (hJ x hx)
    (hω k hk).1 hleft hright
  rw [hmesh] at href
  have hb := OrderedRing.mul_le_mul_of_nonneg_left (hω k hk).2 (uniformConstant_nonneg (R := R) m)
  change within (uniformRefinementConstant m*ω (halfMesh h (k+1)))
    (dyadicInterpolants ha f m b h (k+1) x-dyadicInterpolants ha f m b h k x) at href
  unfold within at *
  have he : uniformRefinementConstant (R := R) m*(E*powerBound ρ k)=
      (uniformRefinementConstant m*E)*powerBound ρ k := by grind
  rw [he] at hb
  grind

theorem grid_node_exact (ha : Archimedean (R := R)) (f : R → R) (m : Nat) (hm : 0<m)
    (b h : R) (hh : 0<h) (k : Nat) :
    gridInterp ha f m b h (baseAt b h k)=f (baseAt b h k) := by
  have hnon := OrderedRing.mul_nonneg (count_nonneg (R := R) k) (show 0≤h by grind)
  have hb : b≤baseAt b h k := by unfold baseAt; grind
  have hcell : IsCell b h (baseAt b h k) k := by
    change baseAt b h k≤baseAt b h k ∧ baseAt b h k<baseAt b h (k+1)
    rw [base_next]; grind
  have he := cell_unique hh (cell_spec ha hh hb) hcell
  unfold gridInterp
  rw [he]
  exact cellInterp_at_grid f hm _ _ (by grind)

theorem dyadic_node_persist (ha : Archimedean (R := R)) (f : R → R) (m : Nat) (hm : 0<m)
    (b h : R) (hh : 0<h) (j n : Nat) (x : R)
    (hx : x=baseAt b (halfMesh h j) n) :
    ∀ k,j≤k → dyadicInterpolants ha f m b h k x=f x := by
  intro k hk
  have hp : ∀ k,j≤k → ∃ l,x=baseAt b (halfMesh h k) l := by
    intro k hk
    induction k with
    | zero =>
      have he : j=0 := by omega
      subst j; exact ⟨n,hx⟩
    | succ k ih =>
      by_cases h' : j≤k
      · obtain ⟨l,hl⟩ := ih h'
        refine ⟨2*l,?_⟩
        rw [base_double,halfMesh_double]
        exact hl
      · have he : j=k+1 := by omega
        subst j; exact ⟨n,hx⟩
  obtain ⟨l,hl⟩ := hp k hk
  rw [hl]
  exact grid_node_exact ha f m hm b _ (halfMesh_pos hh k) l

theorem grid_limit_agrees (ha : Archimedean (R := R)) (f : R → R) (m : Nat) (hm : 0<m)
    (b h : R) (hh : 0<h) (j n : Nat) (x y : R)
    (hx : x=baseAt b (halfMesh h j) n)
    (hy : converges (fun k => dyadicInterpolants ha f m b h k x) y) : y=f x := by
  apply lim_unique hy
  intro ε hε
  refine ⟨j,fun k hk => ?_⟩
  change near (dyadicInterpolants ha f m b h k x) (f x) ε
  rw [dyadic_node_persist ha f m hm b h hh j n x hx k hk]
  unfold near; grind

#print axioms grid_uniform_limit
#print axioms grid_limit_agrees
end Frechet
