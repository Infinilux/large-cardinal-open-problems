import CycleReversal
import Mathlib.Basic.Real.Basic

set_option autoImplicit false
namespace ExcedanceVariance.ActualPermutationsScalar

open Equiv Equiv.Perm
open ExcedanceVariance.ActualPermutations (Supported supported_iff_factors switchFactor
  switchFactor_support switchedFactors switchCycles factors_switchCycles switchEquiv
  switchCycles_support switchCycles_supports switchCycles_cycleType)

variable {V : Type*} [Fintype V] [DecidableEq V]

section Scalar
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
set_option linter.unusedSectionVars false

/-- Arc sign in the vertex order specified by the integer rank. -/
def arcSign (rank : V → Int) (x y : V) : K :=
  if rank x < rank y then 1 else if rank y < rank x then -1 else 0

omit [Fintype V] [DecidableEq V] in
theorem arcSign_self (rank : V → Int) (x : V) : arcSign (K := K) rank x x = 0 := by
  simp [arcSign]

omit [Fintype V] [DecidableEq V] in
theorem arcSign_swap (rank : V → Int) (x y : V) :
    arcSign (K := K) rank y x = -arcSign (K := K) rank x y := by
  rcases lt_trichotomy (rank x) (rank y) with h | h | h
  · simp [arcSign, h, not_lt_of_ge (le_of_lt h)]
  · simp [arcSign, h]
  · simp [arcSign, h, not_lt_of_ge (le_of_lt h)]

def spin (rank : V → Int) (σ : Perm V) : K :=
  ∑ x, arcSign rank x (σ x)

omit [DecidableEq V] in
theorem spin_inv (rank : V → Int) (σ : Perm V) : spin (K := K) rank σ⁻¹ = -spin (K := K) rank σ := by
  unfold spin
  rw [← Finset.sum_neg_distrib]
  refine Fintype.sum_equiv σ.symm (fun x => arcSign (K := K) rank x (σ⁻¹ x))
    (fun x => -arcSign (K := K) rank x (σ x)) ?_
  intro x
  change arcSign (K := K) rank x (σ.symm x) = -arcSign (K := K) rank (σ.symm x) (σ (σ.symm x))
  rw [Equiv.apply_symm_apply]
  exact arcSign_swap rank (σ.symm x) x

omit [DecidableEq V] in
theorem spin_mul (rank : V → Int) {σ τ : Perm V} (hd : Disjoint σ τ) :
    spin (K := K) rank (σ * τ) = spin (K := K) rank σ + spin (K := K) rank τ := by
  unfold spin
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  rcases hd x with hs | ht
  · rw [hd.commute.eq, Perm.mul_apply, hs, arcSign_self, zero_add]
  · rw [Perm.mul_apply, ht, arcSign_self, add_zero]

theorem spin_factors (rank : V → Int) (σ : Perm V) :
    spin (K := K) rank σ = ∑ c ∈ σ.cycleFactorsFinset, spin rank c := by
  classical
  induction σ using cycle_induction_on with
  | base_one => simp [spin, arcSign_self]
  | base_cycles σ h => rw [h.cycleFactorsFinset_eq_singleton, Finset.sum_singleton]
  | induction_disjoint σ τ hd _ hs ht =>
      rw [spin_mul rank hd, hs, ht, hd.cycleFactorsFinset_mul_eq_union,
        Finset.sum_union hd.disjoint_cycleFactorsFinset]

/-- Excedances counted directly from the permutation map. -/
def exc (rank : V → Int) (σ : Perm V) : K :=
  ∑ x, if rank x < rank (σ x) then (1 : K) else 0

/-- Fixed points counted directly from the permutation map. -/
def fix (σ : Perm V) : K :=
  ∑ x, if σ x = x then (1 : K) else 0

theorem twice_exc (rank : V → Int) (hr : Function.Injective rank) (σ : Perm V) :
    2 * exc (K := K) rank σ = (Fintype.card V : K) - fix (K := K) σ + spin (K := K) rank σ := by
  classical
  unfold exc fix spin
  have hcard : (Fintype.card V : K) = ∑ _ : V, (1 : K) := by simp
  rw [Finset.mul_sum, hcard,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  rcases lt_trichotomy (rank x) (rank (σ x)) with h | h | h
  · have hne : σ x ≠ x := fun he => (lt_irrefl _) (he ▸ h)
    simp [arcSign, h, hne]
    norm_num
  · have he : σ x = x := (hr h).symm
    simp [arcSign, h, he]
  · have hne : σ x ≠ x := fun he => (lt_irrefl _) (he ▸ h)
    simp [arcSign, h, not_lt_of_ge (le_of_lt h), hne]

/-- The signed circulation associated with a given support; absent supports
contribute zero. An actual permutation has at most one factor on any support. -/
def spinAt (rank : V → Int) (σ : Perm V) (A : Finset V) : K :=
  ∑ c ∈ σ.cycleFactorsFinset, if c.support = A then spin (K := K) rank c else 0

theorem spinAt_switch (rank : V → Int) (mask : Finset (Finset V))
    (σ : Perm V) (A : Finset V) :
    spinAt (K := K) rank (switchCycles mask σ) A =
      (if A ∈ mask then -1 else 1) * spinAt (K := K) rank σ A := by
  classical
  unfold spinAt
  rw [factors_switchCycles, switchedFactors, Finset.sum_map, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  change (if (switchFactor mask c).support = A then spin (K := K) rank (switchFactor mask c) else 0) =
    (if A ∈ mask then -1 else 1) * (if c.support = A then spin (K := K) rank c else 0)
  rw [switchFactor_support]
  by_cases h : c.support = A
  · by_cases hm : A ∈ mask <;> simp [h, hm, switchFactor, spin_inv]
  · simp [h]

theorem sum_spinAt (rank : V → Int) (σ : Perm V) :
    ∑ A : Finset V, spinAt rank σ A = spin (K := K) rank σ := by
  classical
  rw [spin_factors]
  unfold spinAt
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  simp

theorem fix_switch (mask : Finset (Finset V)) (σ : Perm V) :
    fix (K := K) (switchCycles mask σ) = fix (K := K) σ := by
  unfold fix
  apply Finset.sum_congr rfl
  intro x _
  have h : x ∈ (switchCycles mask σ).support ↔ x ∈ σ.support := by rw [switchCycles_support]
  simp only [mem_support] at h
  simp [not_iff_not.mp h]

/-- Kional expectation on the whole finite permutation space. Unsupported
permutations can be assigned weight zero. -/
def avg (weight g : Perm V → K) : K :=
  ∑ σ, weight σ * g σ

def Stable (weight : Perm V → K) : Prop :=
  ∀ mask σ, weight (switchCycles mask σ) = weight σ

theorem avg_reindex (w : Perm V → K) (hs : Stable w)
    (mask : Finset (Finset V)) (g : Perm V → K) :
    avg w (fun σ => g (switchCycles mask σ)) = avg w g := by
  unfold avg
  apply Fintype.sum_equiv (switchEquiv mask)
  intro σ
  change w σ * g (switchCycles mask σ) = w (switchCycles mask σ) * g (switchCycles mask σ)
  rw [hs]

theorem avg_zero_of_odd (w : Perm V → K) (hs : Stable w)
    (mask : Finset (Finset V)) (g : Perm V → K)
    (hg : ∀ σ, g (switchCycles mask σ) = -g σ) :
    avg w g = 0 := by
  have h := avg_reindex w hs mask g
  simp only [hg, avg, mul_neg, Finset.sum_neg_distrib] at h ⊢
  exact eq_zero_of_neg_eq h

theorem avg_eq_zero_local (w : Perm V → K) (hs : Stable w)
    (rank : V → Int) (A : Finset V) (g : Perm V → K)
    (hg : ∀ σ, g (switchCycles {A} σ) = g σ) :
    avg w (fun σ => g σ * spinAt (K := K) rank σ A) = 0 := by
  apply avg_zero_of_odd w hs {A}
  intro σ
  simp [hg, spinAt_switch]

theorem avg_diag (w : Perm V → K) (hs : Stable w) (rank : V → Int) (A B : Finset V)
    (hAB : A ≠ B) : avg w (fun σ => spinAt (K := K) rank σ A * spinAt (K := K) rank σ B) = 0 := by
  have hh := avg_eq_zero_local w hs rank A (fun σ => spinAt (K := K) rank σ B)
    (fun σ => by simp [spinAt_switch, hAB.symm])
  simpa only [mul_comm] using hh

theorem avg_sum {I : Type*} (w : Perm V → K) (s : Finset I)
    (g : I → Perm V → K) :
    avg w (fun σ => ∑ j ∈ s, g j σ) = ∑ j ∈ s, avg w (g j) := by
  simp only [avg, Finset.mul_sum]
  exact Finset.sum_comm

theorem avg_spin (w : Perm V → K) (hs : Stable w) (rank : V → Int) :
    avg w (spin (K := K) rank) = 0 := by
  classical
  rw [show spin (K := K) rank = (fun σ => ∑ A : Finset V, spinAt rank σ A) from
    funext fun σ => (sum_spinAt rank σ).symm, avg_sum]
  apply Finset.sum_eq_zero
  intro A _
  simpa only [one_mul] using
    (avg_eq_zero_local w hs rank A (fun _ => 1) (fun _ => rfl))

theorem avg_fix_spin (w : Perm V → K) (hs : Stable w) (rank : V → Int) :
    avg w (fun σ => fix (K := K) σ * spin (K := K) rank σ) = 0 := by
  classical
  conv_lhs =>
    arg 2
    ext σ
    rw [← sum_spinAt, Finset.mul_sum]
  rw [avg_sum]
  apply Finset.sum_eq_zero
  intro A _
  exact avg_eq_zero_local w hs rank A fix (K := K) (fix_switch {A})

theorem avg_spin_squared (w : Perm V → K) (hs : Stable w) (rank : V → Int) :
    avg w (fun σ => spin (K := K) rank σ * spin (K := K) rank σ) =
      avg w (fun σ => ∑ A : Finset V, spinAt rank σ A * spinAt (K := K) rank σ A) := by
  classical
  calc
    _ = avg w (fun σ => ∑ A : Finset V, ∑ B : Finset V,
        spinAt (K := K) rank σ A * spinAt (K := K) rank σ B) := by
      apply congrArg (avg w)
      funext σ
      rw [← sum_spinAt, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro A _
      rw [Finset.mul_sum]
    _ = ∑ A : Finset V, ∑ B : Finset V,
        avg w (fun σ => spinAt (K := K) rank σ A * spinAt (K := K) rank σ B) := by
      rw [avg_sum]
      apply Finset.sum_congr rfl
      intro A _
      exact avg_sum w Finset.univ (fun B σ => spinAt (K := K) rank σ A * spinAt (K := K) rank σ B)
    _ = ∑ A : Finset V, avg w (fun σ => spinAt (K := K) rank σ A * spinAt (K := K) rank σ A) := by
      apply Finset.sum_congr rfl
      intro A _
      rw [Finset.sum_eq_single A]
      · intro B _ h
        exact avg_diag w hs rank A B h.symm
      · simp
    _ = _ := (avg_sum w Finset.univ (fun A σ => spinAt (K := K) rank σ A * spinAt (K := K) rank σ A)).symm

theorem support_inj_on_factors (σ : Perm V) :
    Set.InjOn support (σ.cycleFactorsFinset : Set (Perm V)) := by
  intro c hc d hd h
  by_contra hne
  have hD := (cycleFactorsFinset_pairwise_disjoint σ hc hd hne).disjoint_support
  rw [← h, disjoint_self] at hD
  have h1 : c = 1 := support_eq_empty_iff.mp hD
  have hC := (mem_cycleFactorsFinset_iff.mp (Finset.mem_coe.mp hc)).1
  rw [h1] at hC
  exact not_isCycle_one hC

theorem spinAt_support (rank : V → Int) (σ c : Perm V) (hc : c ∈ σ.cycleFactorsFinset) :
    spinAt (K := K) rank σ c.support = spin (K := K) rank c := by
  unfold spinAt
  rw [Finset.sum_eq_single c]
  · simp
  · intro d hd hdc
    have hh : d.support ≠ c.support := fun he => hdc (support_inj_on_factors σ hd hc he)
    simp [hh]
  · exact fun hh => (hh hc).elim

theorem squares_spinAt (rank : V → Int) (σ : Perm V) :
    (∑ A : Finset V, spinAt rank σ A * spinAt (K := K) rank σ A) =
      ∑ c ∈ σ.cycleFactorsFinset, spin rank c * spin (K := K) rank c := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ
    (σ.cycleFactorsFinset.image support)) (f := fun A => spinAt (K := K) rank σ A * spinAt (K := K) rank σ A)]
  · rw [Finset.sum_image (fun c hc d hd h => support_inj_on_factors σ hc hd h)]
    apply Finset.sum_congr rfl
    intro c hc
    rw [spinAt_support _ _ _ hc]
  · intro A _ h
    suffices hz : spinAt (K := K) rank σ A = 0 by simp [hz]
    unfold spinAt
    apply Finset.sum_eq_zero
    intro c hc
    have hh : c.support ≠ A := fun he => h (Finset.mem_image.mpr ⟨c, hc, he⟩)
    simp [hh]

theorem avg_add (w g h : Perm V → K) :
    avg w (fun σ => g σ + h σ) = avg w g + avg w h := by
  simp only [avg, mul_add, Finset.sum_add_distrib]

theorem avg_sub (w g h : Perm V → K) :
    avg w (fun σ => g σ - h σ) = avg w g - avg w h := by
  simp only [avg, mul_sub, Finset.sum_sub_distrib]

theorem avg_scale (w g : Perm V → K) (a : K) :
    avg w (fun σ => a * g σ) = a * avg w g := by
  simp only [avg, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  ring

theorem avg_const (w : Perm V → K) (a : K) :
    avg w (fun _ => a) = a * avg w (fun _ => 1) := by
  simpa only [mul_one] using avg_scale w (fun _ => 1) a

def variance (w g : Perm V → K) : K :=
  avg w (fun σ => g σ * g σ) - avg w g * avg w g

/-- Covariance formula for a normalized probability law on actual
permutations. The only symmetry required is invariance of weights under
cycle reversal; this is a theorem for the source's cycle-count law below. -/
theorem variance_actual (w : Perm V → K) (hs : Stable w)
    (hn : avg w (fun _ => 1) = 1) (rank : V → Int) (hr : Function.Injective rank) :
    4 * variance w (exc (K := K) rank) - variance w fix (K := K) =
      avg w (fun σ => ∑ c ∈ σ.cycleFactorsFinset, spin rank c * spin (K := K) rank c) := by
  let n : K := Fintype.card V
  have hm : 2 * avg w (exc (K := K) rank) = n - avg w fix (K := K) := by
    rw [← avg_scale]
    have he : (fun σ => 2 * exc (K := K) rank σ) = (fun σ => n - fix (K := K) σ + spin (K := K) rank σ) :=
      funext (twice_exc rank hr)
    rw [he, avg_add, avg_sub, avg_const, hn, avg_spin w hs rank]
    ring
  have hq : 4 * avg w (fun σ => exc (K := K) rank σ * exc (K := K) rank σ) =
      n*n - 2*n*avg w fix (K := K) + avg w (fun σ => fix (K := K) σ * fix (K := K) σ) +
        avg w (fun σ => spin (K := K) rank σ * spin (K := K) rank σ) := by
    rw [← avg_scale]
    have he : (fun σ => 4 * (exc (K := K) rank σ * exc (K := K) rank σ)) =
        (fun σ => n*n - (2*n)*fix (K := K) σ + fix (K := K) σ*fix (K := K) σ + (2*n)*spin (K := K) rank σ -
          2 * (fix (K := K) σ*spin (K := K) rank σ) + spin (K := K) rank σ*spin (K := K) rank σ) := by
      funext σ
      calc
        _ = (2*exc (K := K) rank σ)*(2*exc (K := K) rank σ) := by ring
        _ = (n - fix (K := K) σ + spin (K := K) rank σ) * (n - fix (K := K) σ + spin (K := K) rank σ) := by rw [twice_exc rank hr σ]
        _ = _ := by ring
    rw [he]
    simp only [avg_add, avg_sub, avg_scale, avg_const, hn, avg_spin w hs rank, avg_fix_spin w hs rank]
    ring
  have hm2 : 4 * (avg w (exc (K := K) rank) * avg w (exc (K := K) rank)) =
      (n - avg w fix (K := K)) * (n - avg w fix (K := K)) := by
    calc
      _ = (2*avg w (exc (K := K) rank))*(2*avg w (exc (K := K) rank)) := by ring
      _ = _ := by rw [hm]
  unfold variance
  calc
    _ = 4 * avg w (fun σ => exc (K := K) rank σ * exc (K := K) rank σ) -
        4 * (avg w (exc (K := K) rank) * avg w (exc (K := K) rank)) -
        (avg w (fun σ => fix (K := K) σ * fix (K := K) σ) - avg w fix (K := K) * avg w fix (K := K)) := by ring
    _ = avg w (fun σ => spin (K := K) rank σ * spin (K := K) rank σ) := by rw [hq, hm2]; ring
    _ = _ := by
      rw [avg_spin_squared w hs rank]
      exact congrArg (avg w) (funext (squares_spinAt rank))

open scoped Classical in
/-- Give a supported permutation a mass determined by its cycle type and
give any other permutation mass zero. This includes the source's product
weights (after division by the normalizing constant). -/
noncomputable def supportedWeight (E : V → V → Prop) (g : Multiset Nat → K) (σ : Perm V) : K :=
  if Supported E σ then g σ.cycleType else 0

theorem stable_supportedWeight (E : V → V → Prop) (hE : ∀ ⦃x y⦄, E x y → E y x)
    (g : Multiset Nat → K) : Stable (supportedWeight E g) := by
  classical
  intro mask σ
  simp only [supportedWeight, switchCycles_supports hE, switchCycles_cycleType]

section ColorBound

variable (color : V → Int)

noncomputable def differences (c : Perm V) : List Int :=
  c.support.toList.map (fun x => color (c x) - color x)

omit [Fintype V] [DecidableEq V] in
theorem sum_toList_map {M : Type*} [AddCommMonoid M] (s : Finset V) (f : V → M) :
    (s.toList.map f).sum = ∑ x ∈ s, f x := by
  change ((s.toList : Multiset V).map f).sum = (s.val.map f).sum
  rw [Finset.coe_toList]

theorem differences_length (c : Perm V) :
    (differences color c).length = c.support.card := by
  simp [differences, Finset.length_toList]

theorem differences_zero (c : Perm V) : (differences color c).sum = 0 := by
  rw [differences, sum_toList_map, Finset.sum_sub_distrib, sub_eq_zero]
  refine Finset.sum_bij' (fun x _ => c x) (fun x _ => c⁻¹ x)
    (fun _ hx => apply_mem_support.mpr hx) (fun x hx => ?_) (fun x _ => c.symm_apply_apply x)
    (fun x _ => c.apply_symm_apply x) (fun _ _ => rfl)
  rwa [← support_inv c, apply_mem_support, support_inv]

theorem differences_valid {k : Int} {E : V → V → Prop} {c : Perm V}
    (hE : Supported E c) (hproper : ∀ x y, E x y → color x ≠ color y)
    (hrange : ∀ x, 0 ≤ color x ∧ color x < k) : Valid k (differences color c) := by
  intro d hd
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hd
  have hc : c x ≠ x := mem_support.mp (Finset.mem_toList.mp hx)
  have hp := hproper x (c x) (hE x hc)
  have h₁ := hrange x
  have h₂ := hrange (c x)
  omega

def diffSign (z : Int) : K := if 0 < z then 1 else if z < 0 then -1 else 0

theorem rises_falls_eq_signs (xs : List Int) :
    ((rises xs - falls xs : Int) : K) = (xs.map (diffSign (K := K))).sum := by
  induction xs with
  | nil => simp [rises, falls]
  | cons x xs ih =>
    simp only [rises, falls, List.map_cons, List.sum_cons, Int.cast_sub] at ih ⊢
    by_cases h₁ : 0 < x
    · have h₂ : ¬ x < 0 := by omega
      simp [diffSign, h₁, h₂, Int.cast_add, ← ih]
      ring
    · by_cases h₂ : x < 0
      · simp [diffSign, h₁, h₂, Int.cast_add, ← ih]
        ring
      · simp [diffSign, h₁, h₂, ← ih]

theorem spin_eq_diffSigns (rank : V → Int) {E : V → V → Prop} {c : Perm V}
    (hc : Supported E c) (hproper : ∀ x y, E x y → color x ≠ color y)
    (horder : ∀ x y, color x < color y → rank x < rank y) :
    spin (K := K) rank c = ((rises (differences color c) - falls (differences color c) : Int) : K) := by
  rw [rises_falls_eq_signs, differences, List.map_map, sum_toList_map]
  unfold spin
  rw [← Finset.sum_subset (Finset.subset_univ c.support) (f := fun x => arcSign (K := K) rank x (c x))]
  · apply Finset.sum_congr rfl
    intro x hx
    have h := hproper x (c x) (hc x (mem_support.mp hx))
    rcases lt_or_gt_of_ne h with hl | hl
    · have hr := horder x (c x) hl
      simp [arcSign, diffSign, hr, hl]
    · have hr := horder (c x) x hl
      simp [arcSign, diffSign, hr, not_lt_of_ge (le_of_lt hr), hl, not_lt_of_ge (le_of_lt hl)]
  · intro x _ hx
    have h : c x = x := by simpa [mem_support] using hx
    simp only [h, arcSign_self]

def actualCap (k : Int) (m : Nat) : K :=
  let b : Int := (m : Int) - 2 * ceilDiv m k
  (b*b : Int)

theorem spin_square_le (rank : V → Int) {k : Int} {E : V → V → Prop} {c : Perm V}
    (hk : 0 < k) (hE : Supported E c) (hproper : ∀ x y, E x y → color x ≠ color y)
    (hrange : ∀ x, 0 ≤ color x ∧ color x < k)
    (horder : ∀ x y, color x < color y → rank x < rank y) :
    spin (K := K) rank c * spin (K := K) rank c ≤ actualCap (K := K) k c.support.card := by
  rw [spin_eq_diffSigns color rank hE hproper horder, ← Int.cast_mul, actualCap]
  have h := squared_circulation_bound hk (differences_valid color hE hproper hrange)
    (differences_zero color c)
  rw [differences_length] at h
  exact_mod_cast h

/-- The sharpened bound on actual finite permutations of a symmetric graph.
The order respects the proper coloring, the source-form weights are
nonnegative and normalized, and no covariance identity is assumed. -/
theorem chromatic_bound_actual {E : V → V → Prop} (hE : ∀ ⦃x y⦄, E x y → E y x)
    (g : Multiset Nat → K) (hg : ∀ t, 0 ≤ g t)
    (hn : avg (supportedWeight E g) (fun _ => 1) = 1)
    (rank : V → Int) (hr : Function.Injective rank) {k : Int} (hk : 0 < k)
    (hproper : ∀ x y, E x y → color x ≠ color y)
    (hrange : ∀ x, 0 ≤ color x ∧ color x < k)
    (horder : ∀ x y, color x < color y → rank x < rank y) :
    4 * variance (supportedWeight E g) (exc (K := K) rank) - variance (supportedWeight E g) fix (K := K) ≤
      avg (supportedWeight E g) (fun σ => ∑ c ∈ σ.cycleFactorsFinset,
        actualCap (K := K) k c.support.card) := by
  classical
  rw [variance_actual _ (stable_supportedWeight E hE g) hn rank hr]
  unfold avg
  apply Finset.sum_le_sum
  intro σ _
  unfold supportedWeight
  by_cases h : Supported E σ
  · simp only [h, ite_true]
    apply mul_le_mul_of_nonneg_left _ (hg _)
    apply Finset.sum_le_sum
    intro c hc
    exact spin_square_le color rank hk ((supported_iff_factors σ).mp h c hc) hproper hrange horder
  · simp [h]

/-- Tie-break by a fixed enumeration of the vertices to obtain a true total
order from the coloring, without assuming distinct colors for all pairs. -/
noncomputable def colorRank (x : V) : Int :=
  color x * (Fintype.card V : Int) + ((Fintype.equivFin V x).val : Int)

omit [DecidableEq V] in
theorem colorRank_strict (x y : V) (hxy : color x < color y) :
    colorRank color x < colorRank color y := by
  have hm := Int.mul_le_mul_of_nonneg_right (show color x + 1 ≤ color y by omega)
    (show 0 ≤ (Fintype.card V : Int) by omega)
  rw [Int.add_mul, Int.one_mul] at hm
  have hx := (Fintype.equivFin V x).isLt
  unfold colorRank
  omega

omit [DecidableEq V] in
theorem colorRank_injective : Function.Injective (colorRank color) := by
  intro x y h
  rcases lt_trichotomy (color x) (color y) with hlt | he | hgt
  · exact ((colorRank_strict color x y hlt).ne h).elim
  · apply (Fintype.equivFin V).injective
    apply Fin.ext
    unfold colorRank at h
    rw [he] at h
    omega
  · exact ((colorRank_strict color y x hgt).ne h.symm).elim

/-- A proper coloring supplies an actual order satisfying the refined bound. -/
theorem exists_order_with_bound {E : V → V → Prop} (hE : ∀ ⦃x y⦄, E x y → E y x)
    (g : Multiset Nat → K) (hg : ∀ t, 0 ≤ g t)
    (hn : avg (supportedWeight E g) (fun _ => 1) = 1)
    {k : Int} (hk : 0 < k) (hproper : ∀ x y, E x y → color x ≠ color y)
    (hrange : ∀ x, 0 ≤ color x ∧ color x < k) :
    ∃ rank : V → Int, Function.Injective rank ∧
      4 * variance (supportedWeight E g) (exc (K := K) rank) - variance (supportedWeight E g) fix (K := K) ≤
        avg (supportedWeight E g) (fun σ => ∑ c ∈ σ.cycleFactorsFinset, actualCap (K := K) k c.support.card) :=
  ⟨colorRank color, colorRank_injective color,
    chromatic_bound_actual color hE g hg hn _ (colorRank_injective color) hk
      hproper hrange (colorRank_strict color)⟩


/-- For a positive number of colors at least two, a transposition
contributes zero to the refined bound, as it should. -/
theorem actualCap_two {k : Int} (hk : 2 ≤ k) : actualCap (K := K) k 2 = 0 := by
  have h : ceilDiv 2 k = 1 := by
    unfold ceilDiv
    apply (Int.ediv_eq_iff_of_pos (show 0 < k by omega)).2
    omega
  norm_num [actualCap, h]

theorem sum_filter_long (σ : Perm V) {k : Int} (hk : 2 ≤ k) :
    (∑ c ∈ σ.cycleFactorsFinset.filter (fun c => 3 ≤ c.support.card), actualCap (K := K) k c.support.card) =
      ∑ c ∈ σ.cycleFactorsFinset, actualCap (K := K) k c.support.card := by
  classical
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro c hc
  have hm := (mem_cycleFactorsFinset_iff.mp hc).1.two_le_card_support
  by_cases hh : 3 ≤ c.support.card
  · simp [hh]
  · have htwo : c.support.card = 2 := by omega
    simp [htwo, actualCap_two hk]


end ColorBound

/-- The paper's two-parameter unnormalized weight. The cycle type records
only nontrivial cycles, and the other vertices are fixed points. -/
def rawCycleWeight (n : Nat) (x y : K) (t : Multiset Nat) : K :=
  let f := n - t.sum
  x ^ (t.card + f) * y ^ f

noncomputable def normalizer (E : V → V → Prop) (g : Multiset Nat → K) : K :=
  avg (supportedWeight E g) (fun _ => 1)

theorem normalizer_pos {E : V → V → Prop} {g : Multiset Nat → K}
    (hg : ∀ t, 0 ≤ g t) (hg₀ : 0 < g 0) :
    0 < normalizer E g := by
  classical
  unfold normalizer avg
  have he : Supported E (1 : Perm V) := by intro x hx; exact (hx rfl).elim
  have hle := Finset.single_le_sum (s := (Finset.univ : Finset (Perm V)))
    (f := fun σ => supportedWeight E g σ * 1)
    (fun σ _ => by
      unfold supportedWeight
      by_cases hσ : Supported E σ <;> simp [hσ, hg]) (Finset.mem_univ (1 : Perm V))
  apply lt_of_lt_of_le _ hle
  simpa [supportedWeight, he] using hg₀

theorem normalize {E : V → V → Prop} {g : Multiset Nat → K}
    (hg : ∀ t, 0 ≤ g t) (hg₀ : 0 < g 0) :
    avg (supportedWeight E (fun t => g t / normalizer E g)) (fun _ => 1) = 1 := by
  classical
  have hh (σ : Perm V) : supportedWeight E (fun t => g t / normalizer E g) σ =
      supportedWeight E g σ / normalizer E g := by
    unfold supportedWeight
    by_cases h : Supported E σ <;> simp [h]
  simp only [avg, hh, mul_one]
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  have hz : (∑ σ : Perm V, supportedWeight E g σ) = normalizer E g := by
    simp [normalizer, avg]
  rw [hz, mul_inv_cancel₀ (normalizer_pos hg hg₀).ne']

noncomputable def paperWeight (E : V → V → Prop) (x y : K) : Perm V → K :=
  let g := rawCycleWeight (Fintype.card V) x y
  supportedWeight E (fun t => g t / normalizer E g)

/-- End-to-end ordered-field version of the sharpened bound for a proper
coloring. There is no hypothesis supplying the covariance formula,
orientation distribution, normalization, or an order refining the coloring. -/
theorem paper_chromatic_bound (color : V → Int) {E : V → V → Prop}
    (hE : ∀ ⦃x y⦄, E x y → E y x) {x y : K} (hx : 0 < x) (hy : 0 < y)
    {k : Int} (hk : 3 ≤ k) (hproper : ∀ a b, E a b → color a ≠ color b)
    (hrange : ∀ a, 0 ≤ color a ∧ color a < k) :
    ∃ rank : V → Int, Function.Injective rank ∧
      4 * variance (paperWeight E x y) (exc (K := K) rank) - variance (paperWeight E x y) fix (K := K) ≤
        avg (paperWeight E x y) (fun σ => ∑ c ∈ σ.cycleFactorsFinset.filter
          (fun c => 3 ≤ c.support.card), actualCap (K := K) k c.support.card) := by
  classical
  let g := rawCycleWeight (Fintype.card V) x y
  have hpos (t : Multiset Nat) : 0 < g t :=
    mul_pos (pow_pos hx _) (pow_pos hy _)
  unfold paperWeight
  have he := show (fun σ : Perm V => ∑ c ∈ σ.cycleFactorsFinset.filter
      (fun c => 3 ≤ c.support.card), actualCap (K := K) k c.support.card) =
      (fun σ => ∑ c ∈ σ.cycleFactorsFinset, actualCap (K := K) k c.support.card) from
    funext fun σ => sum_filter_long σ (show 2 ≤ k by omega)
  rw [he]
  exact exists_order_with_bound color hE (fun t => g t / normalizer E g)
    (fun t => div_nonneg (hpos t).le (normalizer_pos (fun t => (hpos t).le) (hpos 0)).le)
    (normalize (fun t => (hpos t).le) (hpos 0)) (by omega) hproper hrange

/-- The expected number of nontrivial factors of the specified length. -/
def expectedCycleCount (w : Perm V → K) (m : Nat) : K :=
  avg w (fun σ => ((σ.cycleFactorsFinset.filter (fun c => c.support.card = m)).card : K))

/-- The paper's Bₖ, grouped by length rather than by sampled permutation. -/
def B (w : Perm V → K) (k : Int) : K :=
  ∑ m ∈ Finset.Icc 3 (Fintype.card V), expectedCycleCount w m * actualCap (K := K) k m

theorem sum_group_lengths (σ : Perm V) (k : Int) :
    (∑ c ∈ σ.cycleFactorsFinset.filter (fun c => 3 ≤ c.support.card), actualCap (K := K) k c.support.card) =
      ∑ m ∈ Finset.Icc 3 (Fintype.card V),
        ((σ.cycleFactorsFinset.filter (fun c => c.support.card = m)).card : K) * actualCap (K := K) k m := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.Icc 3 (Fintype.card V))
    (g := fun (c : Perm V) => c.support.card)
    (fun c hc => Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hc).2, Finset.card_le_univ _⟩)]
  apply Finset.sum_congr rfl
  intro m hm
  have hf : (σ.cycleFactorsFinset.filter (fun c => 3 ≤ c.support.card)).filter
      (fun c => c.support.card = m) =
        σ.cycleFactorsFinset.filter (fun c => c.support.card = m) := by
    rw [Finset.filter_filter]
    apply Finset.filter_congr
    intro c _
    have h₃ : 3 ≤ m := (Finset.mem_Icc.mp hm).1
    exact ⟨fun h => h.2, fun h => ⟨h ▸ h₃, h⟩⟩
  rw [hf, ← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_congr rfl
  intro c hc
  rw [(Finset.mem_filter.mp hc).2]

theorem avg_group_lengths (w : Perm V → K) (k : Int) :
    avg w (fun σ => ∑ c ∈ σ.cycleFactorsFinset.filter
      (fun c => 3 ≤ c.support.card), actualCap (K := K) k c.support.card) = B w k := by
  have he := funext (fun σ : Perm V => sum_group_lengths (K := K) σ k)
  rw [he, avg_sum]
  unfold B
  apply Finset.sum_congr rfl
  intro m _
  rw [mul_comm, expectedCycleCount, ← avg_scale]
  exact congrArg (avg w) (funext fun _ => mul_comm _ _)

/-- Finite codes for total orders: the code stores the pairwise strict-order
answers. Only codes realized by an injective integer rank are admitted. -/
abbrev OrderCode (V : Type*) := V → V → Bool

def orderCode (rank : V → Int) : OrderCode V := fun x y => decide (rank x < rank y)

open scoped Classical in
noncomputable def orderCodes (V : Type*) [Fintype V] : Finset (OrderCode V) :=
  Finset.univ.filter (fun s => ∃ rank : V → Int, Function.Injective rank ∧ orderCode rank = s)

theorem mem_orderCodes (s : OrderCode V) :
    s ∈ orderCodes V ↔ ∃ rank : V → Int, Function.Injective rank ∧ orderCode rank = s := by
  classical
  simp [orderCodes]

def excCode (s : OrderCode V) (σ : Perm V) : K := ∑ x, if s x (σ x) then 1 else 0

theorem excCode_rank (rank : V → Int) :
    excCode (K := K) (orderCode rank) = exc (K := K) rank := by
  funext σ
  simp [excCode, orderCode, exc]

noncomputable def orderVarianceValues (w : Perm V → K) : Finset K :=
  (orderCodes V).image (fun s => 4 * variance w (excCode s) - variance w (fix (K := K)))

theorem orderVarianceValues_nonempty (w : Perm V → K) :
    (orderVarianceValues w).Nonempty := by
  classical
  let rank : V → Int := fun x => ((Fintype.equivFin V x).val : Int)
  have h : Function.Injective rank := by
    intro x y he
    apply (Fintype.equivFin V).injective
    apply Fin.ext
    unfold rank at he
    exact_mod_cast he
  exact ⟨_, Finset.mem_image.mpr ⟨orderCode rank, (mem_orderCodes _).mpr ⟨rank, h, rfl⟩, rfl⟩⟩

noncomputable def q (w : Perm V → K) : K :=
  (orderVarianceValues w).min' (orderVarianceValues_nonempty w)

theorem q_le (w : Perm V → K) (rank : V → Int) (h : Function.Injective rank) :
    q w ≤ 4 * variance w (exc rank) - variance w (fix (K := K)) := by
  classical
  apply Finset.min'_le
  exact Finset.mem_image.mpr ⟨orderCode rank, (mem_orderCodes _).mpr ⟨rank, h, rfl⟩,
    by rw [excCode_rank]⟩

theorem q_attained (w : Perm V → K) :
    ∃ rank : V → Int, Function.Injective rank ∧
      q w = 4 * variance w (exc rank) - variance w (fix (K := K)) := by
  classical
  have hm : q w ∈ orderVarianceValues w := Finset.min'_mem _ _
  obtain ⟨s, hs, he⟩ := Finset.mem_image.mp hm
  obtain ⟨rank, hr, rfl⟩ := (mem_orderCodes _).mp hs
  rw [excCode_rank] at he
  exact ⟨rank, hr, he.symm⟩

/-- Exact minimum-variance inequality q(G) ≤ Bₖ, with all ingredients
constructed in Lean and for arbitrary positive ordered-field parameters. -/
theorem paper_min_variance_bound (color : V → Int) {E : V → V → Prop}
    (hE : ∀ ⦃x y⦄, E x y → E y x) {x y : K} (hx : 0 < x) (hy : 0 < y)
    {k : Int} (hk : 3 ≤ k) (hproper : ∀ a b, E a b → color a ≠ color b)
    (hrange : ∀ a, 0 ≤ color a ∧ color a < k) :
    q (paperWeight E x y) ≤ B (paperWeight E x y) k := by
  obtain ⟨rank, hr, hb⟩ := paper_chromatic_bound color hE hx hy hk hproper hrange
  rw [avg_group_lengths] at hb
  exact le_trans (q_le _ rank hr) hb

theorem two_color_spin_zero (color rank : V → Int) {E : V → V → Prop} {c : Perm V}
    (hc : Supported E c) (hproper : ∀ x y, E x y → color x ≠ color y)
    (hrange : ∀ x, 0 ≤ color x ∧ color x < 2)
    (horder : ∀ x y, color x < color y → rank x < rank y) :
    spin (K := K) rank c = 0 := by
  rw [spin_eq_diffSigns color rank hc hproper horder]
  have hd := differences_valid color hc hproper hrange
  have ⟨hl, hu⟩ := sum_bounds hd
  have hs := differences_zero color c
  have he : rises (differences color c) - falls (differences color c) = 0 := by
    simp only [show (2 : Int) - 1 = 1 from rfl, one_mul] at hl hu
    omega
  rw [he, Int.cast_zero]

theorem paperWeight_normalized {E : V → V → Prop} {x y : K}
    (hx : 0 < x) (hy : 0 < y) :
    avg (paperWeight E x y) (fun _ => 1) = 1 := by
  unfold paperWeight
  exact normalize (fun t => mul_nonneg (pow_nonneg hx.le _) (pow_nonneg hy.le _))
    (mul_pos (pow_pos hx _) (pow_pos hy _))

theorem paperWeight_stable {E : V → V → Prop} (hE : ∀ ⦃x y⦄, E x y → E y x)
    (x y : K) : Stable (paperWeight E x y) := by
  unfold paperWeight
  exact stable_supportedWeight E hE _

/-- A proper two-coloring forces q to be nonpositive. In particular q > 0
excludes one and two colors without appealing to the source theorem. -/
theorem q_nonpos_two_color (color : V → Int) {E : V → V → Prop}
    (hE : ∀ ⦃x y⦄, E x y → E y x) {x y : K} (hx : 0 < x) (hy : 0 < y)
    (hproper : ∀ a b, E a b → color a ≠ color b) (hrange : ∀ a, 0 ≤ color a ∧ color a < 2) :
    q (paperWeight E x y) ≤ 0 := by
  classical
  let rank := colorRank color
  have hr : Function.Injective rank := colorRank_injective color
  apply le_trans (q_le _ rank hr)
  rw [variance_actual _ (paperWeight_stable hE x y) (paperWeight_normalized hx hy) _ hr]
  unfold avg
  apply le_of_eq
  apply Finset.sum_eq_zero
  intro σ _
  by_cases hσ : Supported E σ
  · have hsum : (∑ c ∈ σ.cycleFactorsFinset, spin (K := K) rank c * spin (K := K) rank c) = 0 := by
      apply Finset.sum_eq_zero
      intro c hc
      rw [two_color_spin_zero color rank ((supported_iff_factors σ).mp hσ c hc)
        hproper hrange (colorRank_strict color), mul_zero]
    change paperWeight E x y σ * (∑ c ∈ σ.cycleFactorsFinset, spin (K := K) rank c * spin rank c) = 0
    rw [hsum, mul_zero]
  · simp [paperWeight, supportedWeight, hσ]

def Colorable (E : V → V → Prop) (k : Nat) : Prop :=
  ∃ color : V → Int, (∀ a b, E a b → color a ≠ color b) ∧
    ∀ a, 0 ≤ color a ∧ color a < (k : Int)

theorem colorable_exists {E : V → V → Prop} (hloop : ∀ a, ¬ E a a) :
    ∃ k, Colorable E k := by
  refine ⟨Fintype.card V, (fun x => ((Fintype.equivFin V x).val : Int)), ?_, ?_⟩
  · intro a b hab h
    change ((Fintype.equivFin V a).val : Int) = ((Fintype.equivFin V b).val : Int) at h
    have he : a = b := (Fintype.equivFin V).injective (Fin.ext (by exact_mod_cast h))
    exact hloop a (he ▸ hab)
  · intro a
    change 0 ≤ ((Fintype.equivFin V a).val : Int) ∧ ((Fintype.equivFin V a).val : Int) < (Fintype.card V : Int)
    have h := (Fintype.equivFin V a).isLt
    omega

open scoped Classical in
noncomputable def chromaticNumber (E : V → V → Prop) (hloop : ∀ a, ¬ E a a) : Nat :=
  Nat.find (colorable_exists hloop)

/-- The lowest admissible k in the paper's variance test really is a lower
bound on the chromatic number when q is positive. -/
theorem paper_chromatic_threshold {E : V → V → Prop}
    (hE : ∀ ⦃x y⦄, E x y → E y x) (hloop : ∀ a, ¬ E a a)
    {x y : K} (hx : 0 < x) (hy : 0 < y) (hq : 0 < q (paperWeight E x y)) :
    ∃ h : ∃ k : Nat, 3 ≤ k ∧ q (paperWeight E x y) ≤ B (paperWeight E x y) (k : Int),
      @Nat.find _ (Classical.decPred _) h ≤ chromaticNumber E hloop := by
  classical
  let χ := chromaticNumber E hloop
  have hc : Colorable E χ := Nat.find_spec (colorable_exists hloop)
  obtain ⟨col, hp, hr⟩ := hc
  have hχ : 3 ≤ χ := by
    by_contra! hl
    have hr₂ (a : V) : 0 ≤ col a ∧ col a < 2 := by have := hr a; omega
    exact (not_le_of_gt hq) (q_nonpos_two_color col hE hx hy hp hr₂)
  have hb := paper_min_variance_bound col hE hx hy (show (3 : Int) ≤ χ by omega) hp hr
  have he : ∃ k : Nat, 3 ≤ k ∧ q (paperWeight E x y) ≤ B (paperWeight E x y) (k : Int) :=
    ⟨χ, hχ, hb⟩
  exact ⟨he, @Nat.find_min' _ (Classical.decPred _) he χ ⟨hχ, hb⟩⟩

/-- Named specialization of the main quantitative inequality to real
probability parameters. -/
theorem paper_min_variance_bound_real (color : V → Int) {E : V → V → Prop}
    (hE : ∀ ⦃x y⦄, E x y → E y x) {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    {k : Int} (hk : 3 ≤ k) (hproper : ∀ a b, E a b → color a ≠ color b)
    (hrange : ∀ a, 0 ≤ color a ∧ color a < k) :
    q (paperWeight E x y) ≤ B (paperWeight E x y) k :=
  paper_min_variance_bound color hE hx hy hk hproper hrange

#print axioms paper_min_variance_bound_real
#print axioms paper_chromatic_threshold
#print axioms paper_min_variance_bound
#print axioms q_attained
#print axioms paper_chromatic_bound
#print axioms exists_order_with_bound
#print axioms chromatic_bound_actual
#print axioms variance_actual
#print axioms stable_supportedWeight

end Scalar

end ExcedanceVariance.ActualPermutationsScalar
