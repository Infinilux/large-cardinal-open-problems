import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Tactic.Ring
import CirculationBound

set_option autoImplicit false
namespace ExcedanceVariance
namespace ActualPermutations

open Equiv Equiv.Perm

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The permutation obtained by reversing one of its nontrivial cycle factors. -/
def reverseCycle (σ c : Perm V) : Perm V := σ * c⁻¹ * c⁻¹

theorem factors_reverseCycle {σ c : Perm V} (hc : c ∈ σ.cycleFactorsFinset) :
    (reverseCycle σ c).cycleFactorsFinset = insert c⁻¹ (σ.cycleFactorsFinset.erase c) := by
  have hD := (disjoint_mul_inv_of_mem_cycleFactorsFinset hc).inv_right
  have hC := (mem_cycleFactorsFinset_iff.mp hc).1.inv
  rw [reverseCycle, hD.cycleFactorsFinset_mul_eq_union,
    cycleFactorsFinset_mul_inv_mem_eq_sdiff hc, hC.cycleFactorsFinset_eq_singleton,
    Finset.sdiff_singleton_eq_erase, Finset.union_comm, Finset.singleton_union]

theorem inverse_mem_reverseCycle {σ c : Perm V} (hc : c ∈ σ.cycleFactorsFinset) :
    c⁻¹ ∈ (reverseCycle σ c).cycleFactorsFinset := by
  rw [factors_reverseCycle hc]
  exact Finset.mem_insert_self _ _

omit [Fintype V] [DecidableEq V] in
theorem reverseCycle_involutive (σ c : Perm V) :
    reverseCycle (reverseCycle σ c) c⁻¹ = σ := by
  simp [reverseCycle, mul_assoc]

theorem reverseCycle_cycleType {σ c : Perm V} (hc : c ∈ σ.cycleFactorsFinset) :
    (reverseCycle σ c).cycleType = σ.cycleType := by
  have hD := disjoint_mul_inv_of_mem_cycleFactorsFinset hc
  calc
    _ = (σ * c⁻¹).cycleType + c⁻¹.cycleType := hD.inv_right.cycleType_mul
    _ = (σ * c⁻¹).cycleType + c.cycleType := by rw [cycleType_inv]
    _ = σ.cycleType := by rw [← hD.cycleType_mul, inv_mul_cancel_right]

theorem reverseCycle_support {σ c : Perm V} (hc : c ∈ σ.cycleFactorsFinset) :
    (reverseCycle σ c).support = σ.support := by
  have hD := disjoint_mul_inv_of_mem_cycleFactorsFinset hc
  calc
    _ = (σ * c⁻¹).support ∪ c⁻¹.support := hD.inv_right.support_mul
    _ = (σ * c⁻¹).support ∪ c.support := by rw [support_inv]
    _ = σ.support := by rw [← hD.support_mul, inv_mul_cancel_right]

/-- The moved arcs of the permutation must be edges of the given graph. -/
def Supported (E : V → V → Prop) (σ : Perm V) : Prop :=
  ∀ x, σ x ≠ x → E x (σ x)

omit [Fintype V] [DecidableEq V] in
theorem supported_inv {E : V → V → Prop} (hE : ∀ ⦃x y⦄, E x y → E y x) {σ : Perm V}
    (hσ : Supported E σ) : Supported E σ⁻¹ := by
  intro x hx
  have hne : σ (σ⁻¹ x) ≠ σ⁻¹ x := by simpa using Ne.symm hx
  exact hE (by simpa using hσ (σ⁻¹ x) hne)

omit [Fintype V] [DecidableEq V] in
theorem supported_mul {E : V → V → Prop} {σ τ : Perm V}
    (hD : Disjoint σ τ) (hσ : Supported E σ) (hτ : Supported E τ) :
    Supported E (σ * τ) := by
  intro x hx
  rcases hD x with hs | ht
  · have h : (σ * τ) x = τ x := by rw [hD.commute.eq, Perm.mul_apply, hs]
    rw [h] at hx ⊢
    exact hτ x hx
  · simp only [Perm.mul_apply, ht] at hx ⊢
    exact hσ x hx

theorem reverseCycle_supported {E : V → V → Prop} (hE : ∀ ⦃x y⦄, E x y → E y x)
    {σ c : Perm V} (hc : c ∈ σ.cycleFactorsFinset) (hσ : Supported E σ) :
    Supported E (reverseCycle σ c) := by
  have hD := disjoint_mul_inv_of_mem_cycleFactorsFinset hc
  have hfac := (mem_cycleFactorsFinset_iff.mp hc).2
  have hcE : Supported E c := by
    intro x hx
    have he := hfac x (mem_support.mpr hx)
    rw [he] at hx ⊢
    exact hσ x hx
  have hrem : Supported E (σ * c⁻¹) := by
    intro x hx
    have hfix : c x = x := (hD x).resolve_left hx
    have hi : c⁻¹ x = x := by
      change c.symm x = x
      exact (c.symm_apply_eq).mpr hfix.symm
    simp only [Perm.mul_apply, hi] at hx ⊢
    exact hσ x hx
  exact supported_mul hD.inv_right hrem (supported_inv hE hcE)

theorem reverseCycle_preserves {E : V → V → Prop} (hE : ∀ ⦃x y⦄, E x y → E y x)
    {σ c : Perm V} (hc : c ∈ σ.cycleFactorsFinset) :
    Supported E (reverseCycle σ c) ↔ Supported E σ := by
  constructor
  · intro h
    simpa only [reverseCycle_involutive] using
      reverseCycle_supported hE (inverse_mem_reverseCycle hc) h
  · exact reverseCycle_supported hE hc

/-- A switch mask records the supports of the cycle factors to reverse. -/
def switchFactor (mask : Finset (Finset V)) (c : Perm V) : Perm V :=
  if c.support ∈ mask then c⁻¹ else c

@[simp] theorem switchFactor_support (mask : Finset (Finset V)) (c : Perm V) :
    (switchFactor mask c).support = c.support := by
  unfold switchFactor
  split <;> simp

@[simp] theorem switchFactor_twice (mask : Finset (Finset V)) (c : Perm V) :
    switchFactor mask (switchFactor mask c) = c := by
  have hs := switchFactor_support mask c
  rw [switchFactor, hs]
  by_cases h : c.support ∈ mask <;> simp [h, switchFactor]

theorem switchFactor_disjoint (mask : Finset (Finset V)) {c d : Perm V} :
    Disjoint c d → Disjoint (switchFactor mask c) (switchFactor mask d) := by
  simp only [disjoint_iff_disjoint_support, switchFactor_support, imp_self]

theorem switchFactor_embedding (mask : Finset (Finset V)) :
    Function.Injective (switchFactor mask) :=
  (show Function.Involutive (switchFactor mask) from switchFactor_twice mask).injective

def switchedFactors (mask : Finset (Finset V)) (σ : Perm V) : Finset (Perm V) :=
  σ.cycleFactorsFinset.map ⟨switchFactor mask, switchFactor_embedding mask⟩

theorem switchedFactors_pairwise (mask : Finset (Finset V)) (σ : Perm V) :
    (switchedFactors mask σ : Set (Perm V)).Pairwise Disjoint := by
  intro c hc d hd hcd
  rw [Finset.mem_coe, switchedFactors, Finset.mem_map] at hc hd
  obtain ⟨c, hc, rfl⟩ := hc
  obtain ⟨d, hd, rfl⟩ := hd
  exact switchFactor_disjoint mask
    (cycleFactorsFinset_pairwise_disjoint σ hc hd (fun h => hcd (congrArg _ h)))

/-- Independently reverse the selected factors of the actual permutation. -/
def switchCycles (mask : Finset (Finset V)) (σ : Perm V) : Perm V :=
  (switchedFactors mask σ).noncommProd id
    ((switchedFactors_pairwise mask σ).mono' fun _ _ ↦ Perm.Disjoint.commute)

theorem factors_switchCycles (mask : Finset (Finset V)) (σ : Perm V) :
    (switchCycles mask σ).cycleFactorsFinset = switchedFactors mask σ := by
  apply cycleFactorsFinset_eq_finset.mpr
  refine ⟨?_, switchedFactors_pairwise mask σ, rfl⟩
  intro c hc
  rw [switchedFactors, Finset.mem_map] at hc
  obtain ⟨d, hd, rfl⟩ := hc
  change IsCycle (switchFactor mask d)
  have h := (mem_cycleFactorsFinset_iff.mp hd).1
  unfold switchFactor
  split <;> first | exact h.inv | exact h

theorem switchCycles_twice (mask : Finset (Finset V)) (σ : Perm V) :
    switchCycles mask (switchCycles mask σ) = σ := by
  apply cycleFactorsFinset_injective
  rw [factors_switchCycles, switchedFactors, factors_switchCycles, switchedFactors, Finset.map_map]
  ext c
  simp [Finset.mem_map, Function.Embedding.trans]

theorem switchCycles_cycleType (mask : Finset (Finset V)) (σ : Perm V) :
    (switchCycles mask σ).cycleType = σ.cycleType := by
  rw [cycleType_def, cycleType_def, factors_switchCycles, switchedFactors, Finset.map_val,
    Multiset.map_map]
  congr 1
  ext c
  simp [Function.comp_def]

theorem supported_iff_factors {E : V → V → Prop} (σ : Perm V) :
    Supported E σ ↔ ∀ c ∈ σ.cycleFactorsFinset, Supported E c := by
  constructor
  · intro h c hc x hx
    have he := (mem_cycleFactorsFinset_iff.mp hc).2 x (mem_support.mpr hx)
    rw [he] at hx ⊢
    exact h x hx
  · intro h x hx
    obtain ⟨c, hc, hcx⟩ := mem_support_iff_mem_support_of_mem_cycleFactorsFinset.mp (mem_support.mpr hx)
    simpa only [(mem_cycleFactorsFinset_iff.mp hc).2 x hcx] using h c hc x (mem_support.mp hcx)

theorem switchCycles_supports {E : V → V → Prop} (hE : ∀ ⦃x y⦄, E x y → E y x)
    (mask : Finset (Finset V)) (σ : Perm V) :
    Supported E (switchCycles mask σ) ↔ Supported E σ := by
  have step (τ : Perm V) (hτ : Supported E τ) : Supported E (switchCycles mask τ) := by
    rw [supported_iff_factors, factors_switchCycles]
    intro c hc
    rw [switchedFactors, Finset.mem_map] at hc
    obtain ⟨d, hd, rfl⟩ := hc
    change Supported E (switchFactor mask d)
    have h := (supported_iff_factors τ).mp hτ d hd
    unfold switchFactor
    split <;> first | exact supported_inv hE h | exact h
  exact ⟨fun h => by simpa only [switchCycles_twice] using step _ h, step _⟩

/-- The switch action is a genuine equivalence on actual finite permutations. -/
def switchEquiv (mask : Finset (Finset V)) : Perm (Perm V) :=
  ⟨switchCycles mask, switchCycles mask, switchCycles_twice mask, switchCycles_twice mask⟩

/-- Arc sign in the vertex order specified by the integer rank. -/
def arcSign (rank : V → Int) (x y : V) : Rat :=
  if rank x < rank y then 1 else if rank y < rank x then -1 else 0

omit [Fintype V] [DecidableEq V] in
theorem arcSign_self (rank : V → Int) (x : V) : arcSign rank x x = 0 := by
  simp [arcSign]

omit [Fintype V] [DecidableEq V] in
theorem arcSign_swap (rank : V → Int) (x y : V) :
    arcSign rank y x = -arcSign rank x y := by
  rcases lt_trichotomy (rank x) (rank y) with h | h | h
  · simp [arcSign, h, not_lt_of_ge (le_of_lt h)]
  · simp [arcSign, h]
  · simp [arcSign, h, not_lt_of_ge (le_of_lt h)]

def spin (rank : V → Int) (σ : Perm V) : Rat :=
  ∑ x, arcSign rank x (σ x)

omit [DecidableEq V] in
theorem spin_inv (rank : V → Int) (σ : Perm V) : spin rank σ⁻¹ = -spin rank σ := by
  unfold spin
  rw [← Finset.sum_neg_distrib]
  refine Fintype.sum_equiv σ.symm (fun x => arcSign rank x (σ⁻¹ x))
    (fun x => -arcSign rank x (σ x)) ?_
  intro x
  change arcSign rank x (σ.symm x) = -arcSign rank (σ.symm x) (σ (σ.symm x))
  rw [Equiv.apply_symm_apply]
  exact arcSign_swap rank (σ.symm x) x

omit [DecidableEq V] in
theorem spin_mul (rank : V → Int) {σ τ : Perm V} (hd : Disjoint σ τ) :
    spin rank (σ * τ) = spin rank σ + spin rank τ := by
  unfold spin
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  rcases hd x with hs | ht
  · rw [hd.commute.eq, Perm.mul_apply, hs, arcSign_self, zero_add]
  · rw [Perm.mul_apply, ht, arcSign_self, add_zero]

theorem spin_factors (rank : V → Int) (σ : Perm V) :
    spin rank σ = ∑ c ∈ σ.cycleFactorsFinset, spin rank c := by
  classical
  induction σ using cycle_induction_on with
  | base_one => simp [spin, arcSign_self]
  | base_cycles σ h => rw [h.cycleFactorsFinset_eq_singleton, Finset.sum_singleton]
  | induction_disjoint σ τ hd _ hs ht =>
      rw [spin_mul rank hd, hs, ht, hd.cycleFactorsFinset_mul_eq_union,
        Finset.sum_union hd.disjoint_cycleFactorsFinset]

/-- Excedances counted directly from the permutation map. -/
def exc (rank : V → Int) (σ : Perm V) : Rat :=
  ∑ x, if rank x < rank (σ x) then (1 : Rat) else 0

/-- Fixed points counted directly from the permutation map. -/
def fix (σ : Perm V) : Rat :=
  ∑ x, if σ x = x then (1 : Rat) else 0

theorem twice_exc (rank : V → Int) (hr : Function.Injective rank) (σ : Perm V) :
    2 * exc rank σ = (Fintype.card V : Rat) - fix σ + spin rank σ := by
  classical
  unfold exc fix spin
  have hcard : (Fintype.card V : Rat) = ∑ _ : V, (1 : Rat) := by simp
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
def spinAt (rank : V → Int) (σ : Perm V) (A : Finset V) : Rat :=
  ∑ c ∈ σ.cycleFactorsFinset, if c.support = A then spin rank c else 0

theorem spinAt_switch (rank : V → Int) (mask : Finset (Finset V))
    (σ : Perm V) (A : Finset V) :
    spinAt rank (switchCycles mask σ) A =
      (if A ∈ mask then -1 else 1) * spinAt rank σ A := by
  classical
  unfold spinAt
  rw [factors_switchCycles, switchedFactors, Finset.sum_map, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  change (if (switchFactor mask c).support = A then spin rank (switchFactor mask c) else 0) =
    (if A ∈ mask then -1 else 1) * (if c.support = A then spin rank c else 0)
  rw [switchFactor_support]
  by_cases h : c.support = A
  · by_cases hm : A ∈ mask <;> simp [h, hm, switchFactor, spin_inv]
  · simp [h]

theorem sum_spinAt (rank : V → Int) (σ : Perm V) :
    ∑ A : Finset V, spinAt rank σ A = spin rank σ := by
  classical
  rw [spin_factors]
  unfold spinAt
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  simp

theorem switchCycles_support (mask : Finset (Finset V)) (σ : Perm V) :
    (switchCycles mask σ).support = σ.support := by
  ext x
  constructor
  · intro hx
    obtain ⟨c, hc, hxc⟩ := mem_support_iff_mem_support_of_mem_cycleFactorsFinset.mp hx
    rw [factors_switchCycles, switchedFactors, Finset.mem_map] at hc
    obtain ⟨c, hc, rfl⟩ := hc
    exact mem_support_iff_mem_support_of_mem_cycleFactorsFinset.mpr
      ⟨c, hc, by simpa only [Function.Embedding.coeFn_mk, switchFactor_support] using hxc⟩
  · intro hx
    obtain ⟨c, hc, hxc⟩ := mem_support_iff_mem_support_of_mem_cycleFactorsFinset.mp hx
    apply mem_support_iff_mem_support_of_mem_cycleFactorsFinset.mpr
    refine ⟨switchFactor mask c, ?_, by rwa [switchFactor_support]⟩
    rw [factors_switchCycles, switchedFactors, Finset.mem_map]
    exact ⟨c, hc, rfl⟩

theorem fix_switch (mask : Finset (Finset V)) (σ : Perm V) :
    fix (switchCycles mask σ) = fix σ := by
  unfold fix
  apply Finset.sum_congr rfl
  intro x _
  have h : x ∈ (switchCycles mask σ).support ↔ x ∈ σ.support := by rw [switchCycles_support]
  simp only [mem_support] at h
  simp [not_iff_not.mp h]

/-- Rational expectation on the whole finite permutation space. Unsupported
permutations can be assigned weight zero. -/
def avg (weight g : Perm V → Rat) : Rat :=
  ∑ σ, weight σ * g σ

def Stable (weight : Perm V → Rat) : Prop :=
  ∀ mask σ, weight (switchCycles mask σ) = weight σ

theorem avg_reindex (w : Perm V → Rat) (hs : Stable w)
    (mask : Finset (Finset V)) (g : Perm V → Rat) :
    avg w (fun σ => g (switchCycles mask σ)) = avg w g := by
  unfold avg
  apply Fintype.sum_equiv (switchEquiv mask)
  intro σ
  change w σ * g (switchCycles mask σ) = w (switchCycles mask σ) * g (switchCycles mask σ)
  rw [hs]

theorem avg_zero_of_odd (w : Perm V → Rat) (hs : Stable w)
    (mask : Finset (Finset V)) (g : Perm V → Rat)
    (hg : ∀ σ, g (switchCycles mask σ) = -g σ) :
    avg w g = 0 := by
  have h := avg_reindex w hs mask g
  simp only [hg, avg, mul_neg, Finset.sum_neg_distrib] at h ⊢
  exact eq_zero_of_neg_eq h

theorem avg_eq_zero_local (w : Perm V → Rat) (hs : Stable w)
    (rank : V → Int) (A : Finset V) (g : Perm V → Rat)
    (hg : ∀ σ, g (switchCycles {A} σ) = g σ) :
    avg w (fun σ => g σ * spinAt rank σ A) = 0 := by
  apply avg_zero_of_odd w hs {A}
  intro σ
  simp [hg, spinAt_switch]

theorem avg_diag (w : Perm V → Rat) (hs : Stable w) (rank : V → Int) (A B : Finset V)
    (hAB : A ≠ B) : avg w (fun σ => spinAt rank σ A * spinAt rank σ B) = 0 := by
  have hh := avg_eq_zero_local w hs rank A (fun σ => spinAt rank σ B)
    (fun σ => by simp [spinAt_switch, hAB.symm])
  simpa only [mul_comm] using hh

theorem avg_sum {I : Type*} (w : Perm V → Rat) (s : Finset I)
    (g : I → Perm V → Rat) :
    avg w (fun σ => ∑ j ∈ s, g j σ) = ∑ j ∈ s, avg w (g j) := by
  simp only [avg, Finset.mul_sum]
  exact Finset.sum_comm

theorem avg_spin (w : Perm V → Rat) (hs : Stable w) (rank : V → Int) :
    avg w (spin rank) = 0 := by
  classical
  rw [show spin rank = (fun σ => ∑ A : Finset V, spinAt rank σ A) from
    funext fun σ => (sum_spinAt rank σ).symm, avg_sum]
  apply Finset.sum_eq_zero
  intro A _
  simpa only [one_mul] using
    (avg_eq_zero_local w hs rank A (fun _ => 1) (fun _ => rfl))

theorem avg_fix_spin (w : Perm V → Rat) (hs : Stable w) (rank : V → Int) :
    avg w (fun σ => fix σ * spin rank σ) = 0 := by
  classical
  conv_lhs =>
    arg 2
    ext σ
    rw [← sum_spinAt, Finset.mul_sum]
  rw [avg_sum]
  apply Finset.sum_eq_zero
  intro A _
  exact avg_eq_zero_local w hs rank A fix (fix_switch {A})

theorem avg_spin_squared (w : Perm V → Rat) (hs : Stable w) (rank : V → Int) :
    avg w (fun σ => spin rank σ * spin rank σ) =
      avg w (fun σ => ∑ A : Finset V, spinAt rank σ A * spinAt rank σ A) := by
  classical
  calc
    _ = avg w (fun σ => ∑ A : Finset V, ∑ B : Finset V,
        spinAt rank σ A * spinAt rank σ B) := by
      apply congrArg (avg w)
      funext σ
      rw [← sum_spinAt, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro A _
      rw [Finset.mul_sum]
    _ = ∑ A : Finset V, ∑ B : Finset V,
        avg w (fun σ => spinAt rank σ A * spinAt rank σ B) := by
      rw [avg_sum]
      apply Finset.sum_congr rfl
      intro A _
      exact avg_sum w Finset.univ (fun B σ => spinAt rank σ A * spinAt rank σ B)
    _ = ∑ A : Finset V, avg w (fun σ => spinAt rank σ A * spinAt rank σ A) := by
      apply Finset.sum_congr rfl
      intro A _
      rw [Finset.sum_eq_single A]
      · intro B _ h
        exact avg_diag w hs rank A B h.symm
      · simp
    _ = _ := (avg_sum w Finset.univ (fun A σ => spinAt rank σ A * spinAt rank σ A)).symm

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
    spinAt rank σ c.support = spin rank c := by
  unfold spinAt
  rw [Finset.sum_eq_single c]
  · simp
  · intro d hd hdc
    have hh : d.support ≠ c.support := fun he => hdc (support_inj_on_factors σ hd hc he)
    simp [hh]
  · exact fun hh => (hh hc).elim

theorem squares_spinAt (rank : V → Int) (σ : Perm V) :
    (∑ A : Finset V, spinAt rank σ A * spinAt rank σ A) =
      ∑ c ∈ σ.cycleFactorsFinset, spin rank c * spin rank c := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ
    (σ.cycleFactorsFinset.image support)) (f := fun A => spinAt rank σ A * spinAt rank σ A)]
  · rw [Finset.sum_image (fun c hc d hd h => support_inj_on_factors σ hc hd h)]
    apply Finset.sum_congr rfl
    intro c hc
    rw [spinAt_support _ _ _ hc]
  · intro A _ h
    suffices hz : spinAt rank σ A = 0 by simp [hz]
    unfold spinAt
    apply Finset.sum_eq_zero
    intro c hc
    have hh : c.support ≠ A := fun he => h (Finset.mem_image.mpr ⟨c, hc, he⟩)
    simp [hh]

theorem avg_add (w g h : Perm V → Rat) :
    avg w (fun σ => g σ + h σ) = avg w g + avg w h := by
  simp only [avg, mul_add, Finset.sum_add_distrib]

theorem avg_sub (w g h : Perm V → Rat) :
    avg w (fun σ => g σ - h σ) = avg w g - avg w h := by
  simp only [avg, mul_sub, Finset.sum_sub_distrib]

theorem avg_scale (w g : Perm V → Rat) (a : Rat) :
    avg w (fun σ => a * g σ) = a * avg w g := by
  simp only [avg, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  ring

theorem avg_const (w : Perm V → Rat) (a : Rat) :
    avg w (fun _ => a) = a * avg w (fun _ => 1) := by
  simpa only [mul_one] using avg_scale w (fun _ => 1) a

def variance (w g : Perm V → Rat) : Rat :=
  avg w (fun σ => g σ * g σ) - avg w g * avg w g

/-- Covariance formula for a normalized rational probability law on actual
permutations. The only symmetry required is invariance of weights under
cycle reversal; this is a theorem for the source's cycle-count law below. -/
theorem variance_actual (w : Perm V → Rat) (hs : Stable w)
    (hn : avg w (fun _ => 1) = 1) (rank : V → Int) (hr : Function.Injective rank) :
    4 * variance w (exc rank) - variance w fix =
      avg w (fun σ => ∑ c ∈ σ.cycleFactorsFinset, spin rank c * spin rank c) := by
  let n : Rat := Fintype.card V
  have hm : 2 * avg w (exc rank) = n - avg w fix := by
    rw [← avg_scale]
    have he : (fun σ => 2 * exc rank σ) = (fun σ => n - fix σ + spin rank σ) :=
      funext (twice_exc rank hr)
    rw [he, avg_add, avg_sub, avg_const, hn, avg_spin w hs rank]
    ring
  have hq : 4 * avg w (fun σ => exc rank σ * exc rank σ) =
      n*n - 2*n*avg w fix + avg w (fun σ => fix σ * fix σ) +
        avg w (fun σ => spin rank σ * spin rank σ) := by
    rw [← avg_scale]
    have he : (fun σ => 4 * (exc rank σ * exc rank σ)) =
        (fun σ => n*n - (2*n)*fix σ + fix σ*fix σ + (2*n)*spin rank σ -
          2 * (fix σ*spin rank σ) + spin rank σ*spin rank σ) := by
      funext σ
      calc
        _ = (2*exc rank σ)*(2*exc rank σ) := by ring
        _ = (n - fix σ + spin rank σ) * (n - fix σ + spin rank σ) := by rw [twice_exc rank hr σ]
        _ = _ := by ring
    rw [he]
    simp only [avg_add, avg_sub, avg_scale, avg_const, hn, avg_spin w hs rank, avg_fix_spin w hs rank]
    ring
  have hm2 : 4 * (avg w (exc rank) * avg w (exc rank)) =
      (n - avg w fix) * (n - avg w fix) := by
    calc
      _ = (2*avg w (exc rank))*(2*avg w (exc rank)) := by ring
      _ = _ := by rw [hm]
  unfold variance
  calc
    _ = 4 * avg w (fun σ => exc rank σ * exc rank σ) -
        4 * (avg w (exc rank) * avg w (exc rank)) -
        (avg w (fun σ => fix σ * fix σ) - avg w fix * avg w fix) := by ring
    _ = avg w (fun σ => spin rank σ * spin rank σ) := by rw [hq, hm2]; ring
    _ = _ := by
      rw [avg_spin_squared w hs rank]
      exact congrArg (avg w) (funext (squares_spinAt rank))

open scoped Classical in
/-- Give a supported permutation a mass determined by its cycle type and
give any other permutation mass zero. This includes the source's product
weights (after division by the normalizing constant). -/
noncomputable def supportedWeight (E : V → V → Prop) (g : Multiset Nat → Rat) (σ : Perm V) : Rat :=
  if Supported E σ then g σ.cycleType else 0

theorem stable_supportedWeight (E : V → V → Prop) (hE : ∀ ⦃x y⦄, E x y → E y x)
    (g : Multiset Nat → Rat) : Stable (supportedWeight E g) := by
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

def diffSign (z : Int) : Rat := if 0 < z then 1 else if z < 0 then -1 else 0

theorem rises_falls_eq_signs (xs : List Int) :
    ((rises xs - falls xs : Int) : Rat) = (xs.map diffSign).sum := by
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
    spin rank c = ((rises (differences color c) - falls (differences color c) : Int) : Rat) := by
  rw [rises_falls_eq_signs, differences, List.map_map, sum_toList_map]
  unfold spin
  rw [← Finset.sum_subset (Finset.subset_univ c.support) (f := fun x => arcSign rank x (c x))]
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

def actualCap (k : Int) (m : Nat) : Rat :=
  let b : Int := (m : Int) - 2 * ceilDiv m k
  (b*b : Int)

theorem spin_square_le (rank : V → Int) {k : Int} {E : V → V → Prop} {c : Perm V}
    (hk : 0 < k) (hE : Supported E c) (hproper : ∀ x y, E x y → color x ≠ color y)
    (hrange : ∀ x, 0 ≤ color x ∧ color x < k)
    (horder : ∀ x y, color x < color y → rank x < rank y) :
    spin rank c * spin rank c ≤ actualCap k c.support.card := by
  rw [spin_eq_diffSigns color rank hE hproper horder, ← Int.cast_mul, actualCap]
  exact Rat.intCast_le_intCast.mpr (by
    have h := squared_circulation_bound hk (differences_valid color hE hproper hrange)
      (differences_zero color c)
    rwa [differences_length] at h)

/-- The sharpened bound on actual finite permutations of a symmetric graph.
The order respects the proper coloring, the source-form weights are
nonnegative and normalized, and no covariance identity is assumed. -/
theorem chromatic_bound_actual {E : V → V → Prop} (hE : ∀ ⦃x y⦄, E x y → E y x)
    (g : Multiset Nat → Rat) (hg : ∀ t, 0 ≤ g t)
    (hn : avg (supportedWeight E g) (fun _ => 1) = 1)
    (rank : V → Int) (hr : Function.Injective rank) {k : Int} (hk : 0 < k)
    (hproper : ∀ x y, E x y → color x ≠ color y)
    (hrange : ∀ x, 0 ≤ color x ∧ color x < k)
    (horder : ∀ x y, color x < color y → rank x < rank y) :
    4 * variance (supportedWeight E g) (exc rank) - variance (supportedWeight E g) fix ≤
      avg (supportedWeight E g) (fun σ => ∑ c ∈ σ.cycleFactorsFinset,
        actualCap k c.support.card) := by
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
    (g : Multiset Nat → Rat) (hg : ∀ t, 0 ≤ g t)
    (hn : avg (supportedWeight E g) (fun _ => 1) = 1)
    {k : Int} (hk : 0 < k) (hproper : ∀ x y, E x y → color x ≠ color y)
    (hrange : ∀ x, 0 ≤ color x ∧ color x < k) :
    ∃ rank : V → Int, Function.Injective rank ∧
      4 * variance (supportedWeight E g) (exc rank) - variance (supportedWeight E g) fix ≤
        avg (supportedWeight E g) (fun σ => ∑ c ∈ σ.cycleFactorsFinset, actualCap k c.support.card) :=
  ⟨colorRank color, colorRank_injective color,
    chromatic_bound_actual color hE g hg hn _ (colorRank_injective color) hk
      hproper hrange (colorRank_strict color)⟩


/-- For a positive number of colors at least two, a transposition
contributes zero to the refined bound, as it should. -/
theorem actualCap_two {k : Int} (hk : 2 ≤ k) : actualCap k 2 = 0 := by
  have h : ceilDiv 2 k = 1 := by
    unfold ceilDiv
    apply (Int.ediv_eq_iff_of_pos (show 0 < k by omega)).2
    omega
  norm_num [actualCap, h]

theorem sum_filter_long (σ : Perm V) {k : Int} (hk : 2 ≤ k) :
    (∑ c ∈ σ.cycleFactorsFinset.filter (fun c => 3 ≤ c.support.card), actualCap k c.support.card) =
      ∑ c ∈ σ.cycleFactorsFinset, actualCap k c.support.card := by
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
def rawCycleWeight (n : Nat) (x y : Rat) (t : Multiset Nat) : Rat :=
  let f := n - t.sum
  x ^ (t.card + f) * y ^ f

noncomputable def normalizer (E : V → V → Prop) (g : Multiset Nat → Rat) : Rat :=
  avg (supportedWeight E g) (fun _ => 1)

theorem normalizer_pos {E : V → V → Prop} {g : Multiset Nat → Rat}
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

theorem normalize {E : V → V → Prop} {g : Multiset Nat → Rat}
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

noncomputable def paperWeight (E : V → V → Prop) (x y : Rat) : Perm V → Rat :=
  let g := rawCycleWeight (Fintype.card V) x y
  supportedWeight E (fun t => g t / normalizer E g)

/-- End-to-end rational-weight version of the sharpened bound for a proper
coloring. There is no hypothesis supplying the covariance formula,
orientation distribution, normalization, or an order refining the coloring. -/
theorem paper_chromatic_bound (color : V → Int) {E : V → V → Prop}
    (hE : ∀ ⦃x y⦄, E x y → E y x) {x y : Rat} (hx : 0 < x) (hy : 0 < y)
    {k : Int} (hk : 3 ≤ k) (hproper : ∀ a b, E a b → color a ≠ color b)
    (hrange : ∀ a, 0 ≤ color a ∧ color a < k) :
    ∃ rank : V → Int, Function.Injective rank ∧
      4 * variance (paperWeight E x y) (exc rank) - variance (paperWeight E x y) fix ≤
        avg (paperWeight E x y) (fun σ => ∑ c ∈ σ.cycleFactorsFinset.filter
          (fun c => 3 ≤ c.support.card), actualCap k c.support.card) := by
  classical
  let g := rawCycleWeight (Fintype.card V) x y
  have hpos (t : Multiset Nat) : 0 < g t :=
    mul_pos (pow_pos hx _) (pow_pos hy _)
  unfold paperWeight
  have he := show (fun σ : Perm V => ∑ c ∈ σ.cycleFactorsFinset.filter
      (fun c => 3 ≤ c.support.card), actualCap k c.support.card) =
      (fun σ => ∑ c ∈ σ.cycleFactorsFinset, actualCap k c.support.card) from
    funext fun σ => sum_filter_long σ (show 2 ≤ k by omega)
  rw [he]
  exact exists_order_with_bound color hE (fun t => g t / normalizer E g)
    (fun t => div_nonneg (hpos t).le (normalizer_pos (fun t => (hpos t).le) (hpos 0)).le)
    (normalize (fun t => (hpos t).le) (hpos 0)) (by omega) hproper hrange

#print axioms paper_chromatic_bound
#print axioms exists_order_with_bound
#print axioms chromatic_bound_actual
#print axioms variance_actual
#print axioms stable_supportedWeight
#print axioms reverseCycle_preserves
#print axioms reverseCycle_cycleType
#print axioms switchCycles_supports
#print axioms switchCycles_cycleType

end ActualPermutations
end ExcedanceVariance
